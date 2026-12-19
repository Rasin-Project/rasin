# SPDX-License-Identifier: Apache-2.0
"""Text checks over a loaded set: the truth checklist (CLAIM clauses; the tool does NOT judge truth), strong
words with the situations where the rule behind them is overridden, and words used in two or more seeds
(candidates for 'same word, different meaning'; a senses table from the rule author turns candidates into flags)."""
import re
from . import logic as L

STRONG = ["never", "always", "only", "must", "every", "any", "nothing", "no one", "nobody", "worse than", "all"]
STOP = set(("about above after again against because before being below between could doing during further having "
            "other should their there these those through under until which while would where whose itself myself "
            "something").split())


def clauses(S):
    for s in S.seeds:
        for c in s["clauses"]:
            yield s, c


def truth_checklist(S):
    return [dict(seed=s["id"], n=c["n"], claim=c["quote"], status="UNCHECKED: needs a fact check; the tool does not judge truth")
            for s, c in clauses(S) if c["type"] == "CLAIM"]


def strong_words(S, R):
    """every strong word in a NORM clause, and where its rule is not in force (the word does not hold there)"""
    out = []
    for s, c in clauses(S):
        if c["type"] != "NORM":
            continue
        low = c["quote"].lower()
        for w in STRONG:
            if re.search(r"(?<![a-z])" + re.escape(w) + r"(?![a-z])", low):
                rules = [r for r in S.RS.rules if r.seed == s["id"] and r.clause == c["n"]]
                over = [dict(rule=r, by=b, situation=wit) for (b, r), wit in R["defeats"].items() if r in {x.id for x in rules}]
                out.append(dict(seed=s["id"], n=c["n"], word=w, clause=c["quote"],
                                formal=[r.plain(S.V) for r in rules] or ["no formal rule yet"], overridden=over))
    return out


def same_word(S, watch=(), senses=None):
    occ = {}
    for s, c in clauses(S):
        if c["type"] == "TITLE":
            continue
        for w in set(re.findall(r"[a-z]+", c["quote"].lower())):
            if w in watch or (len(w) >= 5 and w not in STOP):
                occ.setdefault(w, []).append((s["id"], c["n"]))
    out = []
    for w, Lw in sorted(occ.items()):
        seeds = sorted({a for a, _ in Lw})
        if len(seeds) < 2:
            continue
        sn = (senses or {}).get(w, {})
        out.append(dict(word=w, seeds=seeds, on_watch_list=w in watch, where=Lw,
                        flagged=len({sn[x] for x in seeds if x in sn}) > 1))
    return out
