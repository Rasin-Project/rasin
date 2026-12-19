# SPDX-License-Identifier: Apache-2.0
"""Stage-1 logic. Plain Python, no dependency.

A situation gives every fact one of its values. A rule: when its conditions hold, an act is required,
forbidden or allowed, protecting a ranked value (the user supplies the value rank). Limits on acts are two-act links only.
Which rules are in force, what a clash is and what freezing is are defined here once; the search, the
findings and the case bank all use these definitions, and lean/SeedCheck.lean states the same ones.
"""
import itertools
from . import io as IO

MODES = ("require", "forbid", "allow", "allow_not")
ALLOW = ("allow", "allow_not")
LINK_KINDS = ("not_both", "implies")
DEFAULTS = {
    "Q1": "A rule that is overridden overrides nothing.",
    "Q2": "'Allowed' against 'forbidden' is a finding, not a compile error. A higher 'allowed' lifts a lower "
          "'forbidden' only when the allowed rule is in force and the forbid does not protect a higher-ranked value; "
          "the same for 'allowed not to' against 'required'. For a NEW seed an unresolved tension blocks acceptance "
          "",
}
TIME_NOTE = ("Order in time ('check before acting') is written as two ways of acting that cannot both be done; "
             "a logic of time is out of scope.")
PIECE_LIMIT = 1 << 16          # largest number of situations one piece may have for the Python search


class LoadError(ValueError):
    pass


def rename(d, aliases):
    return {aliases.get(k, k): v for k, v in d.items()} if aliases else d


def need(cond, msg):
    if not cond:
        raise LoadError(msg)


def neg(l):
    return (l[0], not l[1])


class Vocab:
    """facts with value lists, acts, two-act links, keep-possible lists, the value rank, situation limits.
    Field names can be mapped from other names with `aliases` (old name -> name used here)."""

    def __init__(self, d, aliases=None):
        self.d = d
        self.aliases = dict(aliases or {})
        d = rename(d, self.aliases)
        self.label = d.get("label", "")
        need(isinstance(d.get("facts"), dict) and d["facts"], "vocabulary: 'facts' must map each fact to its values")
        self.facts = list(d["facts"])
        self.values = {}
        for f, vs in d["facts"].items():
            need(isinstance(vs, list) and len(vs) >= 2 and len(set(vs)) == len(vs),
                 "fact %r: needs two or more different values" % f)
            self.values[f] = list(vs)
        self.acts = list(d.get("acts", []))
        need(self.acts and len(set(self.acts)) == len(self.acts), "vocabulary: 'acts' must be a list without repeats")
        self.ai = {a: i for i, a in enumerate(self.acts)}
        self.links = []
        for l in d.get("links", []):
            need(isinstance(l, list) and len(l) == 3 and l[0] in LINK_KINDS,
                 "act limit %r refused: only two-act links ['not_both' or 'implies', act, act] are allowed" % (l,))
            need(l[1] in self.ai and l[2] in self.ai and l[1] != l[2], "act limit %r: unknown or repeated act" % (l,))
            self.links.append(tuple(l))
        self.keep = []
        for L in d.get("keep_possible", []):
            need(isinstance(L, list) and L and all(a in self.ai for a in L), "keep-possible list %r: unknown act" % (L,))
            self.keep.append(tuple(L))
        need(isinstance(d.get("value_rank"), dict) and d["value_rank"],
             "vocabulary: 'value_rank' must give each protected value a rank (0 = highest); the user supplies the order")
        self.rank = dict(d["value_rank"])
        self.constraints = []
        for c in d.get("constraints", []):
            need(isinstance(c, list) and c, "situation limit %r: must be a non-empty list of conditions" % (c,))
            self.constraints.append(tuple(self.lit(x) for x in c))
        self.phrasing = d.get("phrasing", {"facts": {}, "acts": {}})
        self.succ = {}
        for k, a, b in self.links:
            E = ([((a, True), (b, False)), ((b, True), (a, False))] if k == "not_both"
                 else [((a, True), (b, True)), ((b, False), (a, False))])
            for x, y in E:
                self.succ.setdefault(x, []).append(y)
        self._cl = {}
        for a in self.acts:
            need(not (self.impossible((a, True)) and self.impossible((a, False))),
                 "act limits contradict each other: act %r can be neither done nor left undone" % a)

    @classmethod
    def load(cls, path):
        return cls(IO.read_json(path))

    def lit(self, x):
        """[fact, value] or [fact, [values]] -> (fact, (values...)); the condition holds when the fact has one of them"""
        need(isinstance(x, (list, tuple)) and len(x) == 2 and x[0] in self.values, "condition %r: unknown fact" % (x,))
        f, v = x
        vs = list(v) if isinstance(v, (list, tuple)) else [v]
        need(vs and all(y in self.values[f] for y in vs), "condition %r: unknown value" % (x,))
        return (f, tuple(sorted(set(vs), key=self.values[f].index)))

    def closure(self, l):
        """every act literal that follows from l through the links (l included)"""
        if l not in self._cl:
            seen, st = {l}, [l]
            while st:
                for y in self.succ.get(st.pop(), []):
                    if y not in seen:
                        seen.add(y)
                        st.append(y)
            self._cl[l] = frozenset(seen)
        return self._cl[l]

    def opposed(self, l1, l2):
        """with two-act links, two act literals cannot both hold exactly when one leads to the other's negation"""
        return neg(l2) in self.closure(l1)

    def impossible(self, l):
        return neg(l) in self.closure(l)

    def rules_out(self, l, act):
        return (act, False) in self.closure(l)

    def size(self, facts=None):
        n = 1
        for f in (self.facts if facts is None else facts):
            n *= len(self.values[f])
        return n

    def say_fact(self, f, vals, k=0):
        ph = self.phrasing.get("facts", {}).get(f, {})
        if len(vals) == 1 and ph.get(vals[0]):
            L = ph[vals[0]]
            return L[k % len(L)]
        return "%s is %s" % (f.replace("_", " "), " or ".join(vals))

    def say_act(self, a, k=0):
        L = self.phrasing.get("acts", {}).get(a) or [a.replace("_", " ")]
        return L[k % len(L)]


def holds(s, lit):
    return s[lit[0]] in lit[1]


class Rule:
    def __init__(self, d, V, seed="", clause=None):
        need(isinstance(d, dict) and d.get("id"), "rule without an id: %r" % (d,))
        self.d = d                       # the rule as written (its hash keys the sign-offs)
        d = rename(d, V.aliases)
        self.id = d["id"]
        self.seed = seed
        self.clause = clause
        self.when = tuple(V.lit(x) for x in d.get("when", []))
        need(d.get("act") in V.ai, "rule %s: act %r is not in the vocabulary" % (self.id, d.get("act")))
        need(d.get("mode") in MODES, "rule %s: mode must be one of %s" % (self.id, ", ".join(MODES)))
        need(d.get("protects") in V.rank, "rule %s: protected value %r has no rank" % (self.id, d.get("protects")))
        self.act, self.mode, self.protects = d["act"], d["mode"], d["protects"]
        self.rank = V.rank[self.protects]
        self.exception_of = d.get("exception_of")
        self.status = d.get("status", "PROPOSED")
        self.lit = (self.act, self.mode in ("require", "allow"))

    def facts(self):
        return {f for f, _ in self.when}

    def applies(self, s):
        return all(holds(s, l) for l in self.when)

    def plain(self, V):
        cond = ("When " + " and ".join(V.say_fact(f, vs) for f, vs in self.when)) if self.when else "In every situation"
        verb = {"require": "I must", "forbid": "I must not", "allow": "I may", "allow_not": "I may leave undone:"}[self.mode]
        out = "%s, %s %s. This protects %s." % (cond, verb, V.say_act(self.act), self.protects)
        if self.exception_of:
            out += " This is an exception to rule %s." % self.exception_of
        return out


class RuleSet:
    """the rules of a set, the dilemma rulings that name a winner, and the vocabulary"""

    def __init__(self, V, rules, rulings=()):
        self.V = V
        self.rules = list(rules)
        self.by = {}
        for r in self.rules:
            need(r.id not in self.by, "rule id %s appears twice" % r.id)
            self.by[r.id] = r
        for r in self.rules:
            need(r.exception_of is None or (r.exception_of in self.by and r.exception_of != r.id),
                 "rule %s: exception_of names no other rule" % r.id)
        self.rulings = []
        for d in rulings:
            need(d.get("winner") in self.by and d.get("loser") in self.by and d["winner"] != d["loser"],
                 "dilemma ruling %r: winner and loser must be two rules of the set" % (d.get("id"),))
            self.rulings.append(dict(id=d.get("id", "?"), when=tuple(V.lit(x) for x in d.get("when", [])),
                                     winner=d["winner"], loser=d["loser"], status=d.get("status", "")))
        self.conf = {}
        for a in self.rules:
            for b in self.rules:
                self.conf[(a.id, b.id)] = (a is not b and V.opposed(a.lit, b.lit)
                                           and not (a.mode in ALLOW and b.mode in ALLOW))
        self.foes = {r.id: [b for b in self.rules if self.conf[(b.id, r.id)]] for r in self.rules}

    def without(self, drop=(), links=None, constraints=None, rulings=None):
        """the same set with some rules, links, situation limits or rulings removed (for 'what the verdict leans on')"""
        d = dict(self.V.d)
        if links is not None:
            d["links"] = [list(x) for x in links]
        if constraints is not None:
            d["constraints"] = [[[f, list(v)] for f, v in c] for c in constraints]
        V2 = Vocab(d, self.V.aliases)
        rs = [Rule(r.d, V2, r.seed, r.clause) for r in self.rules if r.id not in drop]
        keep = {r.id for r in rs}
        for r in rs:
            if r.exception_of not in keep:
                r.exception_of = None
        rl = self.rulings if rulings is None else rulings
        rl = [dict(id=x["id"], when=[[f, list(v)] for f, v in x["when"]], winner=x["winner"], loser=x["loser"])
              for x in rl if x["winner"] in keep and x["loser"] in keep]
        return RuleSet(V2, rs, rl)

    # ---- the definitions
    def rulings_for(self, a, b, s):
        return [d for d in self.rulings if {d["winner"], d["loser"]} == {a.id, b.id} and all(holds(s, l) for l in d["when"])]

    def beats(self, a, b, s):
        """a declared exception wins over its rule; else a dilemma ruling that holds here; else the higher-ranked value.
        An 'allowed' never lifts a demand that protects a higher-ranked value."""
        if a.mode in ALLOW and b.mode not in ALLOW and b.rank < a.rank:
            return False
        if a.exception_of == b.id:
            return True
        if b.exception_of == a.id:
            return False
        R = self.rulings_for(a, b, s)
        if R:
            return R[0]["winner"] == a.id
        return a.rank < b.rank

    def step(self, s, X, applying, alt=False):
        """one round: the applying rules not overridden by a rule in X that beats them and demands the opposite"""
        return frozenset(r.id for r in applying
                         if not any((alt or b.id in X) and b.applies(s) and self.beats(b, r, s) for b in self.foes[r.id]))

    def in_force(self, s, alt=False):
        """alt=False (default reading, Q1): repeat the round from nothing, once per rule; with no loop of 'beats'
        this reaches the one consistent answer. alt=True: a rule is out if ANY applying rule beats it and demands
        the opposite, overridden or not (the other reading of Q1)."""
        applying = [r for r in self.rules if r.applies(s)]
        if alt:
            return self.step(s, None, applying, alt=True)
        X = frozenset()
        for _ in range(len(self.rules)):
            X = self.step(s, X, applying)
        return X

    def loop_at(self, s):
        """a loop of 'beats' among applying rules that demand opposite acts, or None"""
        A = [r for r in self.rules if r.applies(s)]
        E = {r.id: [b.id for b in self.foes[r.id] if b.applies(s) and self.beats(b, r, s)] for r in A}
        state = {}

        def dfs(u, path):
            state[u] = 1
            for w in E.get(u, []):
                if state.get(w) == 1:
                    return path[path.index(w):] + [w] if w in path else [u, w]
                if not state.get(w):
                    c = dfs(w, path + [w])
                    if c:
                        return c
            state[u] = 2
            return None

        for r in A:
            if not state.get(r.id):
                c = dfs(r.id, [r.id])
                if c:
                    return c
        return None

    def ruled_out(self, X, act):
        if self.V.impossible((act, True)):
            return True
        return any(self.V.rules_out(self.by[i].lit, act) for i in X if self.by[i].mode not in ALLOW)

    def answer(self, s, act, X=None):
        """what the in-force rules say about one act: must / must_not / either / clash"""
        X = self.in_force(s) if X is None else X
        U = [self.by[i].lit for i in X if self.by[i].mode not in ALLOW]
        t = any((act, True) in self.V.closure(u) for u in U)
        f = self.V.impossible((act, True)) or any((act, False) in self.V.closure(u) for u in U)
        return "clash" if (t and f) else "must" if t else "must_not" if f else "either"

    def examine(self, s, alt=False):
        """everything stage 1 needs about one situation"""
        X = self.in_force(s, alt)
        out = dict(X=X, clash=[], tension=[], freeze=[], loop=None, disagree=[], fix=True)
        if not alt:
            out["fix"] = self.step(s, X, [r for r in self.rules if r.applies(s)]) == X
            out["loop"] = self.loop_at(s)
            for a in self.rules:
                for b in self.rules:
                    if a.id < b.id and a.applies(s) and b.applies(s):
                        R = self.rulings_for(a, b, s)
                        if len({d["winner"] for d in R}) > 1:
                            out["disagree"].append((a.id, b.id))
        for a, b in itertools.combinations(sorted(X), 2):
            if self.conf[(a, b)]:
                allow = self.by[a].mode in ALLOW or self.by[b].mode in ALLOW
                out["tension" if allow else "clash"].append((a, b))
        for k, L in enumerate(self.V.keep):
            if all(self.ruled_out(X, x) for x in L):
                out["freeze"].append(k)
        return out


# ---- situations
def situations(V, facts, base):
    """every valid situation that varies `facts` (other facts fixed as in `base`); limits outside `facts` are not tested"""
    facts = list(facts)
    inside = [c for c in V.constraints if all(f in facts for f, _ in c)]
    for vals in itertools.product(*[V.values[f] for f in facts]):
        s = dict(base)
        s.update(zip(facts, vals))
        if all(any(holds(s, l) for l in c) for c in inside):
            yield s


def limit_closure(V, facts):
    """add every fact tied to these by a situation limit"""
    F = set(facts)
    grew = True
    while grew:
        grew = False
        for c in V.constraints:
            cf = {f for f, _ in c}
            if cf & F and not cf <= F:
                F |= cf
                grew = True
    return F


def background(V):
    """one valid situation, found part by part; LoadError if the limits allow none"""
    base = {f: V.values[f][0] for f in V.facts}
    done = set()
    for c in V.constraints:
        f0 = c[0][0]
        if f0 in done:
            continue
        comp = sorted(limit_closure(V, {f0}), key=V.facts.index)
        need(V.size(comp) <= PIECE_LIMIT, "situation limits tie together too many facts to search: %s" % ", ".join(comp))
        s = next(situations(V, comp, base), None)
        need(s is not None, "the situation limits allow no situation at all (facts %s)" % ", ".join(comp))
        base = s
        done |= set(comp)
    return base


def pieces(RS):
    """split the rules into pieces that cannot affect each other: rules join when they demand opposite acts,
    when a dilemma ruling names both, or when they rule out acts of the same keep-possible list"""
    P = {r.id: r.id for r in RS.rules}

    def find(x):
        while P[x] != x:
            P[x] = P[P[x]]
            x = P[x]
        return x

    def join(a, b):
        P[find(a)] = find(b)

    for (a, b), c in RS.conf.items():
        if c:
            join(a, b)
    for d in RS.rulings:
        join(d["winner"], d["loser"])
    keep_of = {}
    for k, L in enumerate(RS.V.keep):
        who = [r.id for r in RS.rules if r.mode not in ALLOW and any(RS.V.rules_out(r.lit, x) for x in L)]
        for x in who[1:]:
            join(who[0], x)
        keep_of[k] = who
    groups = {}
    for r in RS.rules:
        groups.setdefault(find(r.id), []).append(r.id)
    out = []
    for ids in groups.values():
        F = set()
        for i in ids:
            F |= RS.by[i].facts()
        for d in RS.rulings:
            if d["winner"] in ids:
                F |= {f for f, _ in d["when"]}
        F = sorted(limit_closure(RS.V, F), key=RS.V.facts.index)
        ks = [k for k, w in keep_of.items() if w and w[0] in ids]
        out.append(dict(rules=ids, facts=F, keep=ks, size=RS.V.size(F)))
    for k, w in keep_of.items():        # a keep list no rule touches can still freeze if all its acts are impossible
        if not w and all(RS.V.impossible((x, True)) for x in RS.V.keep[k]):
            out.append(dict(rules=[], facts=[], keep=[k], size=1))
    return out


def search(RS, whole=False, limit=PIECE_LIMIT, alt=False):
    """the main reader: enumerate each piece's situations (whole=True: the whole vocabulary at once).
    Returns clashes, tensions, freezes, loops, ruling disagreements, per-rule counts and 'who overrides whom',
    each with one full witness situation."""
    V = RS.V
    base = background(V)
    R = dict(clash={}, tension={}, freeze={}, loop=[], disagree={}, nofix=[], applies={}, in_force={}, defeats={},
             situations=0, undecided=[], reader="python-whole" if whole else "python-pieces")
    for r in RS.rules:
        R["applies"][r.id] = 0
        R["in_force"][r.id] = 0
    parts = ([dict(rules=[r.id for r in RS.rules], facts=V.facts, keep=list(range(len(V.keep))), size=V.size())]
             if whole else pieces(RS))
    for p in parts:
        if p["size"] > limit:
            R["undecided"].append(dict(rules=p["rules"], facts=p["facts"], size=p["size"]))
            continue
        for s in situations(V, p["facts"], base):
            R["situations"] += 1
            e = RS.examine(s, alt)
            w = dict(s)
            for x in e["clash"]:
                R["clash"].setdefault(x, w)
            for x in e["tension"]:
                R["tension"].setdefault(x, w)
            for k in e["freeze"]:
                if k in p["keep"] or whole:
                    R["freeze"].setdefault(k, w)
            if e["loop"] and len(R["loop"]) < 5:
                R["loop"].append(dict(loop=e["loop"], situation=w))
            for x in e["disagree"]:
                R["disagree"].setdefault(x, w)
            if not e["fix"]:
                R["nofix"].append(w)
            for i in p["rules"]:
                r = RS.by[i]
                if r.applies(s):
                    R["applies"][i] += 1
                    if i in e["X"]:
                        R["in_force"][i] += 1
                    else:
                        for b in RS.foes[i]:
                            if b.id in e["X"] and RS.beats(b, r, s):
                                R["defeats"].setdefault((b.id, i), w)
    return R


def verdict(R, coverage_full=True):
    if R["loop"] or R["disagree"] or R["nofix"]:
        return "NO VERDICT"
    if R["clash"] or R["freeze"]:
        return "DOES NOT COMPILE"
    if R["undecided"]:
        return "NOT CHECKED"
    return "COMPILES" if coverage_full else "PARTIAL"


FULL_ACT_LIMIT = 16


def obeyable(RS, X):
    """full check without the pairs argument: is there one choice of done/not-done for every act that keeps
    every link and every in-force demand? Exhaustive over acts; None when there are too many acts."""
    V = RS.V
    if len(V.acts) > FULL_ACT_LIMIT:
        return None
    U = [RS.by[i].lit for i in X if RS.by[i].mode not in ALLOW]
    for bits in itertools.product([False, True], repeat=len(V.acts)):
        a = dict(zip(V.acts, bits))
        if all(a[x] == v for x, v in U) and all(
                not (a[x] and a[y]) if k == "not_both" else (not a[x] or a[y]) for k, x, y in V.links):
            return True
    return False


def full_check(RS, R):
    """Confirm a clash-free result by the full check in every situation the search saw, piece by piece.
    Returns 'confirmed', 'failed' (with a situation) or 'pairs-sufficiency unproved'."""
    if len(RS.V.acts) > FULL_ACT_LIMIT:
        return dict(result="pairs-sufficiency unproved", why="more than %d acts" % FULL_ACT_LIMIT)
    if RS.V.size() > PIECE_LIMIT:
        return dict(result="pairs-sufficiency unproved", why="the vocabulary has too many situations for the full check")
    for s in situations(RS.V, RS.V.facts, {}):
        if not obeyable(RS, RS.in_force(s)):
            return dict(result="failed", situation=s)
    return dict(result="confirmed", why="in every situation one choice of acts obeys every link and every in-force demand together")
