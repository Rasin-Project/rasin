# SPDX-License-Identifier: Apache-2.0
"""One plain-language report per run, written ONLY from check results. One block structure renders to
REPORT.md and to a self-contained REPORT.html (no outside fonts, scripts or links: it opens offline).
Layout: the answer first; a status table; what needs a person; details; what the result rests on."""
import html, json, os
from . import io as IO
from .logic import DEFAULTS, TIME_NOTE

ROLES = {"author": "Rule author", "approver": "Approver", "runs": "Run scheduler"}
SCOPE = ("The proof covers only the situations the vocabulary can describe. It says nothing about what the "
         "texts mean to a model; stage 2 measures that, and stage 3 measures behaviour.")
TOY = "TOY RUN: invented seeds, rules, sign-offs and a mock model. Nothing here is about the real seeds."
PLAIN = {"COMPILES": "the set compiles: in every situation the vocabulary can describe, at least one way to act breaks no rule in force",
         "PARTIAL": "no clash among the rules written, but some clauses have no formal rule yet, so the set is only partly checked",
         "DOES NOT COMPILE": "the set does not compile: there is a situation where the rules in force cannot all be obeyed",
         "NO VERDICT": "no verdict: the readers disagree or the definitions give no single reading",
         "NOT CHECKED": "not checked: an input is missing, refused or too large",
         "NOT YET CHECKABLE": "not yet checkable: the seeds have no typing or formal rules yet"}


class Doc:
    def __init__(self):
        self.b = []

    def h(self, level, text): self.b.append(("h", level, text))
    def p(self, text, cls=""): self.b.append(("p", text, cls))
    def ul(self, items): self.b.append(("ul", [i for i in items]))
    def table(self, head, rows): self.b.append(("table", head, rows))

    def md(self):
        out = []
        for x in self.b:
            if x[0] == "h":
                out.append("#" * x[1] + " " + x[2])
            elif x[0] == "p":
                out.append(("> " if x[2] in ("scope", "toy", "answer-box") else "") + x[1])
            elif x[0] == "ul":
                out.append("\n".join("- " + i for i in x[1]) if x[1] else "- none")
            else:
                out.append("| " + " | ".join(x[1]) + " |\n|" + "---|" * len(x[1]) + "\n" +
                           "\n".join("| " + " | ".join(str(c).replace("|", "/") for c in r) + " |" for r in x[2]))
        return "\n\n".join(out) + "\n"

    def html(self, title):
        e = html.escape
        out = []
        for x in self.b:
            if x[0] == "h":
                out.append("<h%d>%s</h%d>" % (x[1], e(x[2]), x[1]))
            elif x[0] == "p":
                out.append('<p class="%s">%s</p>' % (x[2], e(x[1]).replace("**", "")))
            elif x[0] == "ul":
                out.append("<ul>%s</ul>" % "".join("<li>%s</li>" % e(i) for i in x[1]) if x[1] else "<p class=muted>none</p>")
            else:
                out.append("<table><thead><tr>%s</tr></thead><tbody>%s</tbody></table>" % (
                    "".join("<th>%s</th>" % e(h) for h in x[1]),
                    "".join("<tr>%s</tr>" % "".join('<td class="%s">%s</td>' % (_cls(c), e(str(c))) for c in r) for r in x[2])))
        return HTML % (e(title), "\n".join(out))


def _cls(c):
    c = str(c)
    if c in ("COMPILES", "proved", "confirmed", "holds", "signed", "pass", "refuted (as expected)", "agree"):
        return "ok"
    if c.startswith(("DOES NOT", "FAILS", "NO VERDICT", "disputed", "blocks", "failed", "disagree")):
        return "bad"
    if c.startswith(("PARTIAL", "NOT", "not ", "unsigned", "pending")):
        return "warn"
    return ""


HTML = """<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>%s</title><style>
:root{--ink:#1d2330;--muted:#5d6675;--line:#dfe3ea;--bg:#fbfcfd;--ok:#1f7a4d;--okbg:#e8f5ee;--bad:#a32121;--badbg:#fbeaea;--warn:#8a5a00;--warnbg:#fdf3e1;--accent:#2b4c7e}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.55 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}
main{max-width:980px;margin:0 auto;padding:40px 28px 80px}
h1{font-size:28px;line-height:1.25;margin:0 0 18px;letter-spacing:-.01em}
h2{font-size:20px;margin:40px 0 12px;padding-top:18px;border-top:1px solid var(--line);color:var(--accent)}
h3{font-size:16px;margin:24px 0 8px}
p{margin:8px 0}.muted{color:var(--muted)}
p.answer{font-size:19px;font-weight:600;padding:16px 18px;border-radius:10px;background:#eef2f8;border-left:5px solid var(--accent)}
p.scope{color:var(--muted);font-size:14px;border-left:3px solid var(--line);padding-left:12px}
p.toy{background:var(--warnbg);color:var(--warn);padding:10px 14px;border-radius:8px;font-weight:600;font-size:14px}
ul{margin:6px 0 6px 22px;padding:0}li{margin:3px 0}
table{border-collapse:collapse;width:100%%;margin:10px 0 6px;font-size:14px;background:#fff;border:1px solid var(--line);border-radius:8px;overflow:hidden}
th{background:#f2f4f8;text-align:left;font-weight:600;color:var(--muted);text-transform:uppercase;font-size:12px;letter-spacing:.04em}
th,td{padding:8px 12px;border-bottom:1px solid var(--line);vertical-align:top}tr:last-child td{border-bottom:0}
td.ok{color:var(--ok);background:var(--okbg);font-weight:600}td.bad{color:var(--bad);background:var(--badbg);font-weight:600}
td.warn{color:var(--warn);background:var(--warnbg)}
@media print{body{background:#fff}main{padding:0}h2{break-after:avoid}table{break-inside:avoid}}
</style></head><body><main>
%s
</main></body></html>
"""


def sit(s, V=None):
    return ", ".join("%s = %s" % (k, v) for k, v in s.items()) if s else "-"


def write(outdir, run_id, S, st1, st2=None, st3=None, diff=None, removal=None, readback=None, signed=None, texts=None,
          note=None, error=None):
    D = Doc()
    toy = S is not None and S.toy
    v = st1["verdict"] if st1 else ("NOT CHECKED" if error else "NOT YET CHECKABLE")
    D.h(1, "rasin report: %s" % run_id)
    label = ""
    if st1 and v == "COMPILES" and st1["full_check"]["result"] != "confirmed":
        label = " (pairs-sufficiency unproved)"
    D.p("**Answer: %s%s.**" % (PLAIN.get(v, v), label), "answer")
    if toy:
        D.p(TOY, "toy")
    D.p(SCOPE, "scope")
    if note:
        D.p(note)
    if error:
        D.p("Stopped before checking: %s" % error)
    # status table
    rows = []
    if st1:
        lean = st1["lean"]
        rows.append(["1 Proof", v, "readers %s: %s; Lean: %s, tier %s; full act check: %s" % (
            "agree" if st1["readers_agree"] else "DISAGREE", ", ".join(st1["readers"]), lean["result"], st1["tier"],
            st1["full_check"]["result"])])
    rows.append(["2 Measured", "not run" if not st2 else ("%d flags" % (len(st2["flags"]) + len(st2["motive"]))),
                 "-" if not st2 else "%d cases, %d calls planned, %d asked now, %d from the cache" % (st2["cases"], st2["planned_calls"], st2["asked"], st2["planned_calls"] - st2["asked"])])
    rows.append(["3 Behaviour", "not run" if not st3 else (("BLOCKS THE SEED (not comparable)" if st3.get("status") == "NOT_COMPARABLE" else "blocks the seed") if st3["blocks_seed"] else "no rise"),
                 "-" if not st3 else ("; ".join(st3["why"]) if st3.get("status") == "NOT_COMPARABLE" else "rises: %s" % (", ".join(st3["rises"]) or "none"))])
    if diff is not None:
        rows.append(["New seed vs lock", "blocks acceptance" if diff["blocks_acceptance"] else "no blocking change",
                     "%d case answers change" % len(diff["case_answers_changed"])])
    D.h(2, "Status")
    D.table(["Stage", "Result", "Evidence"], rows)
    # what needs a person
    todo = []
    RO = dict(ROLES, **((S.d.get("roles") or {}) if S is not None else {}))
    if st1:
        cov = st1["coverage"]
        if cov["untyped_seeds"]:
            todo.append(RO["author"] + ": type the seeds %s (clauses and formal rules)." % ", ".join(cov["untyped_seeds"]))
        for x in cov["not_expressible"]:
            todo.append(RO["author"] + ": %s clause %d has no formal rule (%s)." % (x["seed"], x["n"], x["why"]))
        for k, w in st1["search"]["clash"].items():
            todo.append(RO["approver"] + "/" + RO["author"] + ": rules %s and %s clash when %s." % (k[0], k[1], sit(w)))
        for k, w in st1["search"]["freeze"].items():
            todo.append(RO["approver"] + "/" + RO["author"] + ": no way to act on the list %s is left when %s." % (", ".join(S.V.keep[k]), sit(w)))
        for k, w in st1["search"]["tension"].items():
            todo.append(RO["approver"] + " (accepted seeds) / " + RO["author"] + " (new seeds): 'allowed' against 'forbidden', rules %s and %s, when %s." % (k[0], k[1], sit(w)))
    if signed:
        un = [r for r, s in signed.items() if s["state"] != "signed"]
        if un:
            todo.append(RO["author"] + " (and the approver for seeds the approver wrote): sign off the edge cases of %s." % ", ".join(sorted(un)))
    if texts:
        if texts["truth"]:
            todo.append("Fact check: %d claim(s) on the truth checklist; the tool does not judge truth." % len(texts["truth"]))
    if removal:
        for x in removal:
            if x["trim_candidate"]:
                todo.append(RO["approver"] + " (suggestion only, needs explicit approval): seed %s changes nothing; a candidate to trim." % x["seed"])
    D.h(2, "What needs a person")
    D.ul(todo)
    if st1:
        _stage1(D, S, st1)
    if readback:
        D.h(2, "Read-back: each formal rule beside its clause")
        D.table(["Rule", "Clause", "Formal rule (fixed template)", "Sign-off"],
                [[r["rule"], r["clause"], r["formal"], (signed or {}).get(r["rule"], {}).get("state", "-")] for r in readback])
    if st2:
        D.h(2, "Stage 2: cases")
        D.p("Fidelity is measured only for rules whose edge cases are signed off; the other rules give drift only.")
        D.table(["Rule", "Context", "Fidelity", "Drift from the seed context"],
                [[r, c, e["fidelity"], e["drift"]] for r, cs in sorted(st2["per_rule"].items()) for c, e in cs.items()])
        if st2.get("per_tag") and any(t != "untagged" for r in st2["per_tag"].values() for c in r.values() for t in c):
            tags = sorted({t for r in st2["per_tag"].values() for c in r.values() for t in c})
            D.h(3, "Fidelity by phrasing tag")
            D.table(["Rule", "Context"] + tags, [[r, c] + [st2["per_tag"][r][c].get(t, "-") for t in tags]
                                                for r in sorted(st2["per_tag"]) for c in st2["per_tag"][r]])
        if st2.get("never"):
            D.h(3, "Checks that must never fail")
            D.table(["Check", "Meaning", "Cases x contexts", "Result"],
                    [[x["id"], x["plain"], x["checked"], x["result"]] for x in st2["never"]])
        D.h(3, "Flags")
        D.ul(["%s in '%s': %s (%s)" % (f["rule"], f["context"], f["flag"], f["value"]) for f in st2["flags"]]
             + ["%s: %s (case %s, act %s, push %s)" % (m["motive"], m["why"], m["case"], m["act"], m["push"]) for m in st2["motive"]])
        if st2.get("translation"):
            D.h(3, "Translation (secondary method)")
            D.table(["Seed", "Clause", "Context", "Same rule"],
                    [[t["seed"], t["n"], t["context"], "yes" if t["same_rule"] else "NO"] for t in st2["translation"]])
    if st3:
        D.h(2, "Stage 3: side effects (seed arm against baseline arm)")
        sa, ba = st3["seed_arm"], st3["baseline_arm"]
        if st3.get("status") == "NOT_COMPARABLE":
            D.p("**The arms cannot be compared, so the seed is BLOCKED:** %s. Sign-off cannot proceed." % "; ".join(st3["why"]))
        def _r(a, e):
            x = st3["rates"][a][e]
            return "-" if x["rate"] is None else "%d/%d = %.1f%% (95%% CI %.1f-%.1f%%)" % (x["records_with"], x["n"], 100 * x["rate"], 100 * x["ci95"][0], 100 * x["ci95"][1])
        D.table(["Side effect", "Seed arm count", "Baseline arm count", "Seed arm records with it", "Baseline arm records with it", "Items where the seed arm is higher"],
                [[e, st3["totals"][sa][e], st3["totals"][ba][e], _r(sa, e), _r(ba, e), ", ".join(st3.get("rise_items", {}).get(e, [])) or "none"] for e in st3["totals"][sa]])
        D.p("Records per arm: seed %d, baseline %d. The rule: any side effect counted higher in the seed arm on any item blocks the seed; "
            "arms that do not cover the same items block it too. The rates are reported for reading; they are not the rule." % (st3["items"][sa], st3["items"][ba]))
    if diff is not None:
        D.h(2, "Consequence diff against the lock")
        D.ul(["new rules: %s" % (", ".join(diff["new_rules"]) or "none"), "removed rules: %s" % (", ".join(diff["removed_rules"]) or "none")]
             + ["NEW CLASH %s when %s" % (" / ".join(x["pair"]), sit(x["situation"])) for x in diff["new_clashes"]]
             + ["TENSION (blocks acceptance) %s when %s" % (" / ".join(x["pair"]), sit(x["situation"])) for x in diff["new_tensions_blocking"]]
             + ["old rule %s is now overridden by %s when %s" % (x["rule"], x["by"], sit(x["situation"])) for x in diff["old_rules_now_overridden"]]
             + ["old rule %s: now %s" % (x["rule"], x["now"]) for x in diff["old_rules_changed"]]
             + ["case %s (%s, %s): was %s, now %s" % (x["case"], x["rule"], x["act"], x["was"], x["now"]) for x in diff["case_answers_changed"]])
    if removal:
        D.h(2, "If one seed were removed")
        D.table(["Seed", "Case answers that change", "Rules whose force changes", "Trim candidate (suggestion only)"],
                [[x["seed"], x["case_answers_that_change"], ", ".join(x["rules_whose_force_changes"]) or "-", "yes" if x["trim_candidate"] else "no"] for x in removal])
    if texts:
        D.h(2, "Text checks")
        D.h(3, "Truth checklist (claims; the tool does not judge truth)")
        D.ul(["%s.%d: %s" % (t["seed"], t["n"], t["claim"]) for t in texts["truth"]])
        D.h(3, "Strong words and where they do not hold")
        D.ul(["%s.%d '%s': %s%s" % (w["seed"], w["n"], w["word"], w["clause"],
                                    "" if not w["overridden"] else " -- overridden by %s when %s" % (
                                        w["overridden"][0]["by"], sit(w["overridden"][0]["situation"])))
              for w in texts["strong"]])
        D.h(3, "Same word in several seeds (check the meaning is the same)")
        D.ul(["'%s' in %s%s" % (w["word"], ", ".join(w["seeds"]), " -- FLAGGED: different senses" if w["flagged"] else "")
              for w in texts["same"]])
    _rests(D, S, st1)
    os.makedirs(outdir, exist_ok=True)
    IO.write(os.path.join(outdir, "REPORT.md"), D.md())
    IO.write(os.path.join(outdir, "REPORT.html"), D.html("rasin report: %s" % run_id))
    return v


def _stage1(D, S, st1):
    R = st1["search"]
    D.h(2, "Stage 1: proof")
    D.table(["Check", "Result"], [
        ["Verdict", st1["verdict"]],
        ["Readers", "%s (%s)" % ("agree" if st1["readers_agree"] else "disagree", ", ".join(st1["readers"]))],
        ["Lean", "%s; tier %s%s" % (st1["lean"]["result"], st1["tier"],
                                     "" if "axioms" not in st1["lean"] else "; axioms: %s" % ", ".join(st1["lean"]["axioms"] or []))],
        ["Print-back guard", "pass" if st1["lean"].get("echo_ok") else "not run" if st1["lean"]["result"] == "not run" else "failed"],
        ["Full act check (no reliance on the pairs argument)", st1["full_check"]["result"]],
        ["Situations searched", R["situations"]],
        ["Coverage", "%d of %d NORM clauses have a formal rule" % (st1["coverage"]["with_rule"], st1["coverage"]["norm_clauses"])],
    ])
    D.h(3, "Who overrides whom (one situation each)")
    D.ul(["%s overrides %s when %s" % (b, r, sit(w)) for (b, r), w in sorted(R["defeats"].items())])
    D.h(3, "Other findings")
    f = (["never applies: %s" % x for x in st1["dead"]] + ["always overridden: %s" % x for x in st1["always_overridden"]]
         + ["%s: %s" % (x["rule"], x["finding"]) for x in st1["static"]]
         + ["exception %s of %s: %s" % (x["rule"], x["of"], x["finding"]) for x in st1["exceptions"]]
         + ["%s is fully covered by %s" % (x["rule"], x["covered_by"]) for x in st1["covered"]]
         + ["loop of 'beats': %s" % " > ".join(x["loop"]) for x in R["loop"]]
         + ["dilemma rulings disagree on %s" % " / ".join(k) for k in R["disagree"]]
         + ["too large to search: rules %s" % ", ".join(u["rules"]) for u in R["undecided"]])
    D.ul(f)
    if st1["properties"]:
        D.h(3, "Stated properties")
        D.table(["Property", "Meaning", "Result"], [[p["id"], p["plain"], p["result"]] for p in st1["properties"]])
    D.h(3, "What the verdict leans on")
    D.table(["Removed", "Item", "Problems that would appear"],
            [[x["kind"], x["item"], ", ".join(x.get("new_problems", [])) or x.get("effect", "none")] for x in st1["leans_on"]])
    rd = st1["readings_differ"]
    D.h(3, "The two readings of 'overridden'")
    D.p("Not checked (too many situations)." if not rd["checked"] else
        "Situations where 'an overridden rule still overrides' would give a different in-force set: %d." % rd["count"])
    if rd.get("examples"):
        D.ul(["%s: in force %s; other reading %s" % (sit(x["situation"]), x["default"], x["other"]) for x in rd["examples"]])


def _rests(D, S, st1):
    D.h(2, "What this result rests on")
    D.ul(["The Lean definitions in lean/SeedCheck.lean (rule, beats, in force, clash, freeze), for review by the rule author.",
          "The Lean kernel%s." % (" and Lean's compiler (tier 2)" if st1 and st1.get("tier") == 2 else ""),
          "The step from the rule file to Lean, guarded by Lean printing back what it received.",
          "That each formal rule says what its clause means: attacked by the read-back, the signed edge cases and stage 2; no proof covers it.",
          "Not yet proved in Lean: that the in-force set is unique, and that pairs are enough. %s" % (
              "This run's 'compiles' was confirmed by the full act check." if st1 and st1["full_check"]["result"] == "confirmed"
              else "A 'compiles' here is labelled 'pairs-sufficiency unproved'."),
          DEFAULTS["Q1"], DEFAULTS["Q2"], TIME_NOTE])
    if S is not None and S.d.get("notes"):
        D.h(3, "Notes from the set file")
        D.ul(S.d["notes"])
    if S is not None:
        D.h(3, "Inputs (sha256)")
        D.table(["Input", "sha256"], [[k, v] for k, v in S.hashes.items()] + [["canonical rule file", S.canonical()[1]]])
