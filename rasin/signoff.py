# SPDX-License-Identifier: Apache-2.0
"""Read-back and edge cases to sign off. For each rule: its fixed-template sentence
beside the original clause, one situation where it applies, and one per condition where only that
condition fails. A person marks each case "yes" (the computed answer is right) or "no". Case ids include
the rule's own text, so changing a rule voids its sign-offs. A rule is SIGNED only when all its cases are "yes"."""
import hashlib, json
from . import logic as L


def rule_hash(r):
    return hashlib.sha256(json.dumps(r.d, sort_keys=True).encode()).hexdigest()[:16]


def case_id(r, s, facts):
    key = json.dumps([r.id, rule_hash(r), [[f, s[f]] for f in facts]])
    return hashlib.sha256(key.encode()).hexdigest()[:16]


def edge_cases(RS):
    V = RS.V
    base = L.background(V)
    out = []
    for r in RS.rules:
        facts = sorted(L.limit_closure(V, r.facts()), key=V.facts.index)
        S = list(L.situations(V, facts, base)) if V.size(facts) <= L.PIECE_LIMIT else []
        cand = [(next((s for s in S if r.applies(s)), None), None)]
        for i, (f, vs) in enumerate(r.when):
            others = [l for j, l in enumerate(r.when) if j != i]
            cand.append((next((s for s in S if not L.holds(s, (f, vs)) and all(L.holds(s, l) for l in others)), None), f))
        for s, failed in cand:
            if s is None:
                out.append(dict(rule=r.id, id=None, failed=failed, note="no possible situation for this edge"))
                continue
            shown = [f for f in facts]
            out.append(dict(rule=r.id, id=case_id(r, s, shown), failed=failed, situation={f: s[f] for f in shown},
                            applies=r.applies(s), says=("the rule applies here: " if r.applies(s) else "the rule does NOT apply here: ")
                            + "; ".join(V.say_fact(f, (s[f],)) for f in shown)))
    return out


def status(S, cases=None):
    """per rule: signed / unsigned / disputed, from the sign-off file {"cases": {case_id: {"answer": "yes"|"no", "by": ...}}}"""
    cases = edge_cases(S.RS) if cases is None else cases
    marks = S.signoff.get("cases", {}) if S.signoff else {}
    per = {}
    for c in cases:
        st = per.setdefault(c["rule"], dict(rule=c["rule"], cases=0, yes=0, no=[], open=[]))
        if c["id"] is None:
            continue
        st["cases"] += 1
        a = marks.get(c["id"], {}).get("answer")
        if a == "yes":
            st["yes"] += 1
        elif a == "no":
            st["no"].append(c["id"])
        else:
            st["open"].append(c["id"])
    for st in per.values():
        st["state"] = "disputed" if st["no"] else "signed" if st["cases"] and st["yes"] == st["cases"] else "unsigned"
    return per


def readback(S):
    out = []
    for r in S.RS.rules:
        out.append(dict(rule=r.id, seed=r.seed, clause=S.clause_text(r.seed, r.clause), formal=r.plain(S.V), status=r.status))
    return out
