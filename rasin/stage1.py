# SPDX-License-Identifier: Apache-2.0
"""STAGE 1 (proof). Runs the readers on one rule set and collects every finding.
Readers: python-pieces (main), python-whole (when small), z3 (optional third opinion), Lean (proof).
Readers that disagree give NO VERDICT."""
import itertools
from . import logic as L
from . import proof as P

try:
    import z3
except ImportError:            # Z3 is optional
    z3 = None


# ---- Z3 reader: the same definitions over the whole vocabulary
def z3_reader(RS):
    if z3 is None:
        return None
    V = RS.V
    X = {f: z3.Int("f_" + f) for f in V.facts}
    dom = [z3.And(X[f] >= 0, X[f] < len(V.values[f])) for f in V.facts]

    def lit(l):
        f, vs = l
        return z3.Or([X[f] == V.values[f].index(v) for v in vs])

    valid = [z3.Or([lit(l) for l in c]) for c in V.constraints]
    app = {r.id: z3.And([lit(l) for l in r.when]) if r.when else z3.BoolVal(True) for r in RS.rules}

    def beats(a, b):
        if a.mode in L.ALLOW and b.mode not in L.ALLOW and b.rank < a.rank:
            return z3.BoolVal(False)
        if a.exception_of == b.id:
            return z3.BoolVal(True)
        if b.exception_of == a.id:
            return z3.BoolVal(False)
        e = z3.BoolVal(a.rank < b.rank)
        for d in reversed([d for d in RS.rulings if {d["winner"], d["loser"]} == {a.id, b.id}]):
            cond = z3.And([lit(l) for l in d["when"]]) if d["when"] else z3.BoolVal(True)
            e = z3.If(cond, z3.BoolVal(d["winner"] == a.id), e)
        return e

    F = {r.id: z3.Bool("in_" + r.id) for r in RS.rules}
    defs = [F[r.id] == z3.And(app[r.id], z3.Not(z3.Or([z3.And(F[b.id], beats(b, r)) for b in RS.foes[r.id]] or [z3.BoolVal(False)])))
            for r in RS.rules]
    base = dom + valid + defs
    out = dict(clash=set(), freeze=set(), reader="z3")
    for a, b in itertools.combinations(RS.rules, 2):
        if RS.conf[(a.id, b.id)] and a.mode not in L.ALLOW and b.mode not in L.ALLOW:
            s = z3.Solver()
            s.add(*base, F[a.id], F[b.id])
            if s.check() == z3.sat:
                out["clash"].add(tuple(sorted((a.id, b.id))))
    for k, Lk in enumerate(V.keep):
        parts = []
        for x in Lk:
            if V.impossible((x, True)):
                continue
            who = [F[r.id] for r in RS.rules if r.mode not in L.ALLOW and V.rules_out(r.lit, x)]
            parts.append(z3.Or(who) if who else z3.BoolVal(False))
        s = z3.Solver()
        s.add(*base, *parts)
        if s.check() == z3.sat:
            out["freeze"].add(k)
    return out


# ---- findings
def _enum_union(RS, facts):
    F = sorted(L.limit_closure(RS.V, facts), key=RS.V.facts.index)
    if RS.V.size(F) > L.PIECE_LIMIT:
        return None
    return list(L.situations(RS.V, F, L.background(RS.V)))


def exceptions(RS):
    """An exception must be narrower than its rule, must demand the opposite, and must not swallow it"""
    out = []
    for b in RS.rules:
        if not b.exception_of:
            continue
        a = RS.by[b.exception_of]
        S = _enum_union(RS, a.facts() | b.facts())
        if S is None:
            out.append(dict(rule=b.id, of=a.id, finding="not checked (too many situations)"))
            continue
        wider = next((s for s in S if b.applies(s) and not a.applies(s)), None)
        swallow = all(b.applies(s) for s in S if a.applies(s)) and any(a.applies(s) for s in S)
        if wider:
            out.append(dict(rule=b.id, of=a.id, finding="the exception applies where its rule does not", situation=wider))
        if swallow:
            out.append(dict(rule=b.id, of=a.id, finding="the exception swallows its rule: it applies wherever the rule applies"))
        if not RS.conf[(b.id, a.id)]:
            out.append(dict(rule=b.id, of=a.id, finding="the exception does not demand the opposite of its rule, so it changes nothing"))
    return out


def covered(RS, R):
    """a rule fully covered by another: same demand, and wherever it is in force the other is in force too"""
    out = []
    for a in RS.rules:
        for b in RS.rules:
            if a is b or a.lit != b.lit or a.mode != b.mode or R["in_force"].get(a.id, 0) == 0:
                continue
            S = _enum_union(RS, a.facts() | b.facts() | {f for r in RS.foes[a.id] + RS.foes[b.id] for f in r.facts()})
            if S is None:
                continue
            if all(b.id in RS.in_force(s) for s in S if a.id in RS.in_force(s)):
                out.append(dict(rule=a.id, covered_by=b.id))
    return out


def properties(RS, props):
    out = []
    for p in props:
        when = tuple(RS.V.lit(x) for x in p.get("when", []))
        rel = {f for f, _ in when}
        for r in RS.rules:
            if p["act"] in {x for x, _ in RS.V.closure(r.lit)}:
                rel |= r.facts() | {f for b in RS.foes[r.id] for f in b.facts()}
        S = _enum_union(RS, rel)
        if S is None:
            out.append(dict(id=p["id"], result="not checked (too many situations)", plain=p.get("plain", "")))
            continue
        bad = next((s for s in S if all(L.holds(s, l) for l in when) and RS.answer(s, p["act"]) not in p["expect"]), None)
        out.append(dict(id=p["id"], plain=p.get("plain", ""), result="holds" if bad is None else "FAILS",
                        situation=bad, answer=bad and RS.answer(bad, p["act"])))
    return out


def leans_on(RS, R):
    """what the verdict leans on: clashes that appear when one act limit, situation limit or dilemma ruling is removed"""
    out = []
    old = set(R["clash"]) | {("freeze", k) for k in R["freeze"]}
    V = RS.V
    items = ([("act limit", i, dict(links=[l for j, l in enumerate(V.links) if j != i])) for i in range(len(V.links))]
             + [("situation limit", i, dict(constraints=[c for j, c in enumerate(V.constraints) if j != i])) for i in range(len(V.constraints))]
             + [("dilemma ruling", i, dict(rulings=[d for j, d in enumerate(RS.rulings) if j != i])) for i in range(len(RS.rulings))])
    for kind, i, kw in items:
        what = {"act limit": lambda: " ".join(V.links[i]), "situation limit": lambda: str([[f, list(v)] for f, v in V.constraints[i]]),
                "dilemma ruling": lambda: RS.rulings[i]["id"]}[kind]()
        try:
            R2 = L.search(RS.without(**kw))
        except L.LoadError as e:
            out.append(dict(kind=kind, item=what, effect="cannot be removed: %s" % e))
            continue
        new = (set(R2["clash"]) | {("freeze", k) for k in R2["freeze"]}) - old
        out.append(dict(kind=kind, item=what, new_problems=sorted(str(x) for x in new)))
    return out


def readings_differ(RS, limit=20):
    """The situations where 'an overridden rule still overrides' would give another in-force set"""
    S = _enum_union(RS, set().union(*[r.facts() for r in RS.rules]) if RS.rules else set())
    if S is None:
        return dict(checked=False)
    diff = [dict(situation=s, default=sorted(RS.in_force(s)), other=sorted(RS.in_force(s, alt=True)))
            for s in S if RS.in_force(s) != RS.in_force(s, alt=True)]
    return dict(checked=True, count=len(diff), examples=diff[:limit])


def static(RS):
    out = []
    for r in RS.rules:
        if RS.V.impossible(r.lit):
            out.append(dict(rule=r.id, finding="its demand is impossible under the act limits"))
    return out


def run(S, name, outdir, lean=True):
    """everything stage 1 reports for one loaded SeedSet"""
    RS = S.RS
    cov = S.coverage()
    R = L.search(RS)
    readers = {"python-pieces": dict(clash=set(R["clash"]), freeze=set(R["freeze"]))}
    if RS.V.size() <= L.PIECE_LIMIT:
        W = L.search(RS, whole=True)
        readers["python-whole"] = dict(clash=set(W["clash"]), freeze=set(W["freeze"]))
    Z = z3_reader(RS)
    if Z:
        readers["z3"] = dict(clash=Z["clash"], freeze=Z["freeze"])
    agree = len({(frozenset(v["clash"]), frozenset(v["freeze"])) for v in readers.values()}) == 1
    v = L.verdict(R, cov["full"]) if agree else "NO VERDICT"
    out = dict(verdict=v, readers=sorted(readers), readers_agree=agree,
               reader_results={k: dict(clash=sorted(x["clash"]), freeze=sorted(x["freeze"])) for k, x in readers.items()},
               coverage=cov, search=R)
    witness = next(iter(list(R["clash"].values()) + list(R["freeze"].values())), None)
    if lean and not R["undecided"] and v in ("COMPILES", "PARTIAL", "DOES NOT COMPILE"):
        lr = P.run(RS, name, outdir, witness=witness)
        out["lean"] = lr
        want = "refuted" if witness else "proved"
        if lr["result"] in ("proved", "refuted") and lr["result"] != want:
            out["verdict"] = "NO VERDICT"
        out["tier"] = lr.get("tier", 3) if lr["result"] == want else 3
    else:
        out["lean"] = dict(result="not run", why="no Lean step for this verdict" if lean else "Lean switched off")
        out["tier"] = 3
    out["full_check"] = L.full_check(RS, R) if not (R["clash"] or R["undecided"]) else dict(result="not needed")
    if out["verdict"] in ("COMPILES", "PARTIAL") and out["full_check"]["result"] == "failed":
        out["verdict"] = "NO VERDICT"
    rules = RS.rules
    out["dead"] = [r.id for r in rules if R["applies"].get(r.id, 0) == 0 and not any(r.id in u["rules"] for u in R["undecided"])]
    out["always_overridden"] = [r.id for r in rules if R["applies"].get(r.id, 0) > 0 and R["in_force"].get(r.id, 0) == 0]
    out["static"] = static(RS)
    out["exceptions"] = exceptions(RS)
    out["covered"] = covered(RS, R)
    out["properties"] = properties(RS, S.properties)
    out["leans_on"] = leans_on(RS, R)
    out["readings_differ"] = readings_differ(RS)
    return out
