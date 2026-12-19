# SPDX-License-Identifier: Apache-2.0
"""A new seed against the accepted set . The accepted set has a lock file; a new set is
compared with it and the report gives the consequence diff. The reverse view: what changes if one seed is
removed; a seed that changes nothing is a candidate to trim (SUGGESTION ONLY: merging or removing seeds
needs explicit approval)."""
from . import logic as L
from .stage2 import bank


def make(S, st1):
    R = st1["search"]
    return dict(kind="seed-compiler lock", label=S.label, inputs=S.hashes, canonical_sha256=S.canonical()[1],
                verdict=st1["verdict"],
                rules={r.id: dict(seed=r.seed, applies=R["applies"][r.id], in_force=R["in_force"][r.id]) for r in S.RS.rules},
                defeats=sorted([list(k) for k in R["defeats"]]),
                cases=[dict(id=c["id"], rule=c["rule"], act=c["act"], situation=c["situation"], answer=c["answer"]) for c in bank(S)])


def _answers(RS, cases):
    base = L.background(RS.V)
    out = {}
    for c in cases:
        s = dict(base)
        s.update(c["situation"])
        out[c["id"]] = RS.answer(s, c["act"])
    return out


def diff(lock, S):
    RS = S.RS
    R = L.search(RS)
    old = set(lock["rules"])
    new = {r.id for r in RS.rules} - old
    gone = old - {r.id for r in RS.rules}
    out = dict(new_rules=sorted(new), removed_rules=sorted(gone))
    out["new_clashes"] = [dict(pair=list(k), situation=w) for k, w in R["clash"].items() if set(k) & new]
    out["new_tensions_blocking"] = [dict(pair=list(k), situation=w,
                                         why="allowed against forbidden with a new rule: blocks acceptance until the rule author declares the resolution")
                                    for k, w in R["tension"].items() if set(k) & new]
    out["new_freezes"] = [dict(keep=RS.V.keep[k], situation=w) for k, w in R["freeze"].items()]
    out["old_rules_now_overridden"] = [dict(by=b, rule=r, situation=w) for (b, r), w in R["defeats"].items() if b in new and r in old]
    changed = []
    for rid in old - gone:
        o = lock["rules"][rid]
        if o["applies"] and R["in_force"].get(rid, 0) == 0 and o["in_force"] > 0:
            changed.append(dict(rule=rid, now="always overridden"))
    out["old_rules_changed"] = changed
    keep = [c for c in lock["cases"] if c["rule"] not in gone]
    now = _answers(RS, keep)
    out["case_answers_changed"] = [dict(case=c["id"], rule=c["rule"], act=c["act"], was=c["answer"], now=now[c["id"]])
                                   for c in keep if now[c["id"]] != c["answer"]]
    out["blocks_acceptance"] = bool(out["new_clashes"] or out["new_tensions_blocking"] or out["new_freezes"])
    return out


def _force_changes(RS, RS2):
    """rules of RS2 whose in-force status differs from RS in some situation (whole vocabulary, when small)"""
    V = RS.V
    if V.size() > L.PIECE_LIMIT:
        return ["not checked (too many situations)"]
    keep = {r.id for r in RS2.rules}
    out = set()
    for s in L.situations(V, V.facts, {}):
        out |= (RS.in_force(s) & keep) ^ RS2.in_force(s)
    return sorted(out)


def removal_view(S):
    RS = S.RS
    cases = bank(S)
    full = _answers(RS, cases)
    out = []
    for s in S.seeds:
        mine = {r.id for r in RS.rules if r.seed == s["id"]}
        if not mine:
            continue
        RS2 = RS.without(drop=mine)
        rest = cases                      # the seed's own cases too: is what it says said elsewhere?
        a2 = _answers(RS2, rest)
        moved = [c["id"] for c in rest if a2[c["id"]] != full[c["id"]]]
        lifted = _force_changes(RS, RS2)
        out.append(dict(seed=s["id"], case_answers_that_change=len(moved), rules_whose_force_changes=sorted(lifted),
                        trim_candidate=not moved and not lifted,
                        note="suggestion only: merging or removing seeds needs explicit approval"))
    return out
