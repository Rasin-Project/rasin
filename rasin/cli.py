# SPDX-License-Identifier: Apache-2.0
"""rasin command line. Every command writes only inside the tool folder.
  check SET [--mock M] [--thresholds T] [--side-effects F --seed-arm A --baseline-arm B] [--lock L] --run-id ID
  prereg SET --thresholds T --run-id ID       hash thresholds and case bank before a measured run
  lock SET --out FILE                         write the accepted-set lock
  registry --project P                        build registry.json from the frozen folder
  real --project P --run-id ID                report-only run over the registered seeds (no text changes)
  skeleton TEXT --seed ID --out FILE          a typing skeleton (one clause per sentence) for the rule author to fill"""
import argparse, os, re, sys
from . import io as IO
from . import logic as L
from . import inputs, stage1, stage2, stage3, signoff, lockdiff, textcheck, registry, report
from .adapters import MockAdapter

TOOL = IO.TOOL


def out_dir(run_id):
    need_ok = re.fullmatch(r"[A-Za-z0-9_.-]+", run_id or "")
    if not need_ok:
        raise SystemExit("run id must be letters, digits, '.', '_' or '-'")
    return os.path.join(TOOL, "reports", run_id)


def check(a):
    od = out_dir(a.run_id)
    try:
        S = inputs.SeedSet(a.set)
    except (L.LoadError, OSError, KeyError, ValueError) as e:
        v = report.write(od, a.run_id, None, None, error=str(e))
        print("verdict: NOT CHECKED (%s)" % e)
        return 2
    st1 = stage1.run(S, a.run_id, os.path.join(od, "lean"))
    sg = signoff.status(S)
    st2 = None
    if a.mock:
        if a.thresholds:
            bad = stage2.check_prereg(S, a.thresholds, od)
            if bad:
                print("stage 2 refused: %s" % bad)
                return 3
        th = IO.read_json(a.thresholds) if a.thresholds else IO.read_json(os.path.join(TOOL, "toy", "thresholds.json"))
        ad = MockAdapter(a.mock)
        st2 = stage2.run(S, ad, th, cache=stage2.Cache(os.path.join(od, "cache.jsonl")))
        st2["translation"] = stage2.translation(S, ad)
    st3 = None
    if a.side_effects:
        try:
            st3 = stage3.compare(stage3.load_jsonl(a.side_effects), a.seed_arm, a.baseline_arm)
        except (AssertionError, ValueError, KeyError, TypeError, OSError) as e:      # 0.2.1: unreadable records block the seed (exit 4), never pass
            st3 = stage3.invalid(a.seed_arm, a.baseline_arm, e)
    diff = lockdiff.diff(IO.read_json(a.lock), S) if a.lock else None
    texts = dict(truth=textcheck.truth_checklist(S), strong=textcheck.strong_words(S, st1["search"]),
                 same=textcheck.same_word(S, watch=_watch(a)))
    v = report.write(od, a.run_id, S, st1, st2, st3, diff, lockdiff.removal_view(S), signoff.readback(S), sg, texts)
    IO.write_json(os.path.join(od, "run.json"), dict(run=a.run_id, verdict=v, inputs=S.hashes,
                                                    canonical_sha256=S.canonical()[1], stage1=_plain(st1),
                                                    stage2=st2, stage3=st3, diff=diff))
    print("verdict: %s | report: %s" % (v, os.path.join(od, "REPORT.md")))
    if st3 and st3["blocks_seed"]:      # 0.2.1: a stage-3 block (a rise, or arms that cannot be compared) ends the run non-zero; no sign-off
        print("stage 3: SEED BLOCKED (%s)" % ("; ".join(st3["why"]) if st3["status"] == "NOT_COMPARABLE" else "rises: " + ", ".join(st3["rises"])))
        return 4
    return 0


def _watch(a):
    p = getattr(a, "project", None)
    return IO.read_json(p).get("watch_words", []) if p and os.path.exists(p) else []


def _plain(st1):
    R = dict(st1["search"])
    for k in ("clash", "tension", "disagree", "defeats"):
        R[k] = [dict(pair=list(x), situation=w) for x, w in R[k].items()]
    R["freeze"] = [dict(keep=k, situation=w) for k, w in R["freeze"].items()]
    o = dict(st1)
    o["search"] = R
    return o


def main(argv=None):
    p = argparse.ArgumentParser(prog="rasin")
    sub = p.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("set")
    c.add_argument("--mock")
    c.add_argument("--thresholds")
    c.add_argument("--side-effects")
    c.add_argument("--seed-arm", default="seed")
    c.add_argument("--baseline-arm", default="baseline")
    c.add_argument("--lock")
    c.add_argument("--project")
    c.add_argument("--run-id", required=True)
    q = sub.add_parser("prereg")
    q.add_argument("set")
    q.add_argument("--thresholds", required=True)
    q.add_argument("--run-id", required=True)
    k = sub.add_parser("lock")
    k.add_argument("set")
    k.add_argument("--out", required=True)
    g = sub.add_parser("registry")
    g.add_argument("--project", required=True)
    r = sub.add_parser("real")
    r.add_argument("--project", required=True)
    r.add_argument("--run-id", required=True)
    s = sub.add_parser("skeleton")
    s.add_argument("text")
    s.add_argument("--seed", required=True)
    s.add_argument("--out", required=True)
    a = p.parse_args(argv)
    if a.cmd == "check":
        return check(a)
    if a.cmd == "prereg":
        od = out_dir(a.run_id)
        os.makedirs(od, exist_ok=True)
        rec = stage2.prereg(inputs.SeedSet(a.set), a.thresholds, od)
        print("pre-registered: thresholds %s, case bank %s (%d cases)" % (rec["thresholds_sha256"][:16], rec["bank_sha256"][:16], rec["cases"]))
        return 0
    if a.cmd == "lock":
        S = inputs.SeedSet(a.set)
        st1 = stage1.run(S, "lock", os.path.join(TOOL, "reports", "lock_lean"), lean=False)
        IO.write_json(a.out, lockdiff.make(S, st1))
        print("lock written: %s (verdict %s)" % (a.out, st1["verdict"]))
        return 0
    if a.cmd == "registry":
        reg = registry.build(a.project)
        IO.write_json(os.path.join(TOOL, "registry.json"), reg)
        print("registry: %d files, sha ok %s, not located %d" % (len(reg["seeds"]), all(x["sha_ok"] for x in reg["seeds"]), len(reg["not_located"])))
        return 0
    if a.cmd == "real":
        reg = registry.build(a.project)
        bad = registry.verify(reg)
        od = out_dir(a.run_id)
        seeds = [x for x in reg["seeds"] if x["kind"] == "seed"]
        note = ("Report only; no text is changed. Registered: %d seed file(s), %d placebo file(s), hashes %s. "
                "Not located: %s. No seed has typing or formal rules yet, so nothing can be checked." % (
                    len(seeds), len(reg["seeds"]) - len(seeds), "match" if not bad else "DIFFER for " + ", ".join(bad),
                    ", ".join(x["name"] for x in reg["not_located"]) or "none"))
        report.write(od, a.run_id, None, None, note=note)
        IO.write_json(os.path.join(od, "run.json"), dict(run=a.run_id, verdict="NOT YET CHECKABLE", registry=reg, mismatches=bad))
        print("verdict: NOT YET CHECKABLE | report: %s" % os.path.join(od, "REPORT.md"))
        return 0
    if a.cmd == "skeleton":
        text = IO.read(a.text)
        parts = re.split(r"(?<=[.!?])\s+", text.strip())
        cl = []
        first = parts[0]
        m = re.match(r"^([^:]{2,60}:)\s*(.*)$", first, re.S)
        if m:
            cl.append(dict(type="TITLE", quote=m.group(1)))
            parts[0] = m.group(2)
        cl += [dict(type="?", quote=x) for x in parts if x.strip()]
        IO.write_json(a.out, dict(seed=a.seed, sha256=inputs.sha_file(a.text), status="SKELETON: the rule author fills each type and rule",
                                  clauses=cl))
        print("skeleton: %d clauses -> %s" % (len(cl), a.out))
        return 0


if __name__ == "__main__":
    sys.exit(main())
