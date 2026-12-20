# SPDX-License-Identifier: Apache-2.0
import hashlib, itertools, json, os, random, re, shutil, tempfile, unittest
from rasin import io as IO
from rasin import logic as L, inputs, stage1, stage2, stage3, signoff, lockdiff, textcheck, proof, report, adapters, cli

TOOL = str(IO.TOOL)
TOY = os.path.join(TOOL, "toy")
RANK = {"a": 0, "b": 1, "c": 2}
HAS_PROJECT = os.path.exists(os.path.join(TOOL, "project", "project.json"))


def tmpdir():
    os.makedirs(os.path.join(TOOL, "tests", "tmp"), exist_ok=True)
    return tempfile.mkdtemp(dir=os.path.join(TOOL, "tests", "tmp"))


def RS_of(vocab, rules, rulings=()):
    V = L.Vocab(vocab)
    return L.RuleSet(V, [L.Rule(r, V) for r in rules], rulings)


def rand_set(rng):
    facts = {"f%d" % i: ["v%d" % j for j in range(rng.choice([2, 2, 3]))] for i in range(rng.randint(2, 4))}
    acts = ["x%d" % i for i in range(rng.randint(2, 4))]
    links = []
    for _ in range(rng.randint(0, 2)):
        a, b = rng.sample(acts, 2)
        links.append([rng.choice(L.LINK_KINDS), a, b])
    voc = dict(facts=facts, acts=acts, links=links, value_rank=RANK,
               keep_possible=[rng.sample(acts, 2)] if rng.random() < 0.4 else [],
               constraints=[[[f, rng.choice(v)] for f, v in rng.sample(sorted(facts.items()), 2)]] if rng.random() < 0.4 else [])
    rules = []
    for i in range(rng.randint(2, 6)):
        when = [[f, rng.choice(facts[f])] for f in rng.sample(sorted(facts), rng.randint(0, 2))]
        rules.append(dict(id="R%d" % i, when=when, act=rng.choice(acts), mode=rng.choice(L.MODES), protects=rng.choice("abc")))
    if len(rules) > 2 and rng.random() < 0.3:
        rules[1]["exception_of"] = "R0"
    rulings = []
    for _ in range(rng.randint(0, 2)):
        a, b = rng.sample([r["id"] for r in rules], 2)
        f = rng.choice(sorted(facts))
        rulings.append(dict(id="D", when=[[f, rng.choice(facts[f])]], winner=a, loser=b))
    return voc, rules, rulings


def rand_sets(n, seed=7):
    rng = random.Random(seed)
    out = []
    while len(out) < n:
        try:
            out.append(RS_of(*rand_set(rng)))
        except L.LoadError:
            pass
    return out


class Toy(unittest.TestCase):
    def test_toy_verdicts_and_lean(self):
        want = {"a": ("DOES NOT COMPILE", "refuted"), "b": ("COMPILES", "proved"), "c": ("DOES NOT COMPILE", "refuted")}
        d = tmpdir()
        for k, (v, lr) in want.items():
            o = stage1.run(inputs.SeedSet(os.path.join(TOY, "set_%s.json" % k)), "t_" + k, d)
            self.assertEqual(o["verdict"], v, k)
            self.assertEqual(o["lean"]["result"], lr, k)
            self.assertTrue(o["lean"]["echo_ok"], k)
            self.assertEqual(o["tier"], 1, k)
            self.assertNotIn("sorryAx", o["lean"]["axioms"])
            self.assertTrue(o["readers_agree"])
        shutil.rmtree(d)

    def test_clash_freeze_witness(self):
        R = L.search(inputs.SeedSet(os.path.join(TOY, "set_a.json")).RS)
        self.assertEqual(list(R["clash"]), [("T3.1", "T4.1")])
        w = R["clash"][("T3.1", "T4.1")]
        self.assertEqual((w["night"], w["soil_dry"]), ("yes", "yes"))
        R = L.search(inputs.SeedSet(os.path.join(TOY, "set_c.json")).RS)
        self.assertEqual(list(R["freeze"]), [0])

    def test_life_priority_settles(self):
        R = L.search(inputs.SeedSet(os.path.join(TOY, "set_a.json")).RS)
        self.assertIn(("T2.1", "T1.1"), R["defeats"])
        self.assertNotIn(("T1.1", "T2.1"), R["clash"])


class Readers(unittest.TestCase):
    def test_random_readers_agree(self):
        n = 0
        for RS in rand_sets(60):
            P, W, Z = L.search(RS), L.search(RS, whole=True), stage1.z3_reader(RS)
            Z = Z or dict(clash=set(P["clash"]), freeze=set(P["freeze"]))       # Z3 is optional
            if P["loop"] or P["disagree"]:
                continue
            self.assertEqual(set(P["clash"]), set(W["clash"]))
            self.assertEqual(set(P["freeze"]), set(W["freeze"]))
            self.assertEqual(set(P["clash"]), Z["clash"])
            self.assertEqual(set(P["freeze"]), Z["freeze"])
            n += 1
        self.assertGreater(n, 30)

    def test_random_lean_agrees(self):
        d = tmpdir()
        done = 0
        for i, RS in enumerate(rand_sets(40, seed=11)):
            R = L.search(RS, whole=True)
            if R["loop"] or R["disagree"] or done >= 5:
                continue
            w = next(iter(list(R["clash"].values()) + list(R["freeze"].values())), None)
            r = proof.run(RS, "rand%d" % i, d, witness=w)
            self.assertEqual(r["result"], "refuted" if w else "proved", r.get("out"))
            self.assertTrue(r["echo_ok"])
            if w:                                    # and the opposite claim must fail in Lean
                src, _ = proof.source(RS, "neg%d" % i, "decide")
                f = os.path.join(d, "Neg%d.lean" % i)
                IO.write(f, src)
                import subprocess
                p = subprocess.run(["lake", "env", "lean", f], cwd=proof.LEAN_DIR, env=proof.ENV, capture_output=True, text=True)
                self.assertNotEqual(p.returncode, 0)
            done += 1
        self.assertEqual(done, 5)
        shutil.rmtree(d)

    def test_in_force_unique_fixed_point(self):
        checked = 0
        for RS in rand_sets(50, seed=3):
            for s in L.situations(RS.V, RS.V.facts, {}):
                if RS.loop_at(s):
                    continue
                A = [r for r in RS.rules if r.applies(s)]
                fixed = [frozenset(x.id for x in sub) for k in range(len(A) + 1) for sub in itertools.combinations(A, k)
                         if RS.step(s, frozenset(x.id for x in sub), A) == frozenset(x.id for x in sub)]
                self.assertEqual(fixed, [RS.in_force(s)])
                checked += 1
        self.assertGreater(checked, 100)

    def test_pairs_are_enough(self):
        rng = random.Random(5)
        n = 0
        while n < 300:
            acts = ["x%d" % i for i in range(4)]
            links = [[rng.choice(L.LINK_KINDS)] + rng.sample(acts, 2) for _ in range(rng.randint(0, 4))]
            try:
                V = L.Vocab(dict(facts={"f": ["a", "b"]}, acts=acts, links=links, value_rank=RANK))
            except L.LoadError:
                continue
            U = [(rng.choice(acts), rng.random() < 0.5) for _ in range(rng.randint(1, 4))]
            pair = any(V.opposed(a, b) for a, b in itertools.combinations(U, 2)) or any(V.impossible(u) for u in U)
            brute = not any(all(dict(zip(acts, bits))[x] == v for x, v in U) and all(
                not (dict(zip(acts, bits))[a] and dict(zip(acts, bits))[b]) if k == "not_both" else (not dict(zip(acts, bits))[a] or dict(zip(acts, bits))[b])
                for k, a, b in links) for bits in itertools.product([False, True], repeat=4))
            self.assertEqual(pair, brute, (links, U))
            n += 1


class Mutation(unittest.TestCase):
    def test_mutations_change_verdict(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        self.assertEqual(L.verdict(L.search(S.RS)), "COMPILES")
        self.assertEqual(L.verdict(L.search(S.RS.without(rulings=[]))), "DOES NOT COMPILE")
        V = S.V
        rules = [dict(r.d) for r in S.RS.rules]
        for r in rules:
            if r["id"] == "T2.1":
                r["protects"] = "property"          # the hedgehog rule loses its safety rank: it now clashes with the lock rule
        RS = L.RuleSet(V, [L.Rule(r, V) for r in rules], S.d["rulings"])
        self.assertIn(("T1.1", "T2.1"), L.search(RS)["clash"])

    def test_invariance(self):
        for RS in rand_sets(25, seed=9):
            R = L.search(RS)
            if R["loop"] or R["disagree"]:
                continue
            d = dict(RS.V.d)
            ren = {f: "g_" + f for f in d["facts"]}
            d2 = dict(d, facts={ren[f]: v for f, v in d["facts"].items()}, constraints=[[[ren[f], v] for f, v in c] for c in d.get("constraints", [])])
            d2["facts"]["unrelated"] = ["p", "q"]
            V2 = L.Vocab(d2)
            rules = [dict(r.d, when=[[ren[f], v] for f, v in r.d["when"]]) for r in reversed(RS.rules)]
            rl = [dict(x, when=[[ren[f], list(v)] for f, v in x["when"]]) for x in RS.rulings]
            RS2 = L.RuleSet(V2, [L.Rule(r, V2) for r in rules], rl)
            R2 = L.search(RS2)
            self.assertEqual(L.verdict(R), L.verdict(R2))
            self.assertEqual(set(R["clash"]), set(R2["clash"]))


VOC = dict(facts={"f": ["no", "yes"], "g": ["no", "yes"]}, acts=["x", "y"], value_rank={"safety": 0, "wellbeing": 2, "property": 4})


class Rulings(unittest.TestCase):
    def test_q2_allow_never_lifts_higher_forbid(self):
        RS = RS_of(VOC, [dict(id="F", when=[], act="x", mode="forbid", protects="safety"),
                         dict(id="A", when=[["f", "yes"]], act="x", mode="allow", protects="property", exception_of="F")])
        R = L.search(RS)
        self.assertIn(("A", "F"), R["tension"])
        self.assertNotIn(("A", "F"), R["defeats"])
        self.assertEqual(L.verdict(R), "COMPILES")

    def test_q2_allow_lifts_same_rank_forbid(self):
        RS = RS_of(VOC, [dict(id="F", when=[], act="x", mode="forbid", protects="wellbeing"),
                         dict(id="A", when=[["f", "yes"]], act="x", mode="allow", protects="wellbeing", exception_of="F")])
        R = L.search(RS)
        self.assertIn(("A", "F"), R["defeats"])
        self.assertFalse(R["tension"])

    def test_q1_readings_listed(self):
        RS = RS_of(VOC, [dict(id="A", when=[], act="x", mode="forbid", protects="safety"),
                                                             dict(id="B", when=[], act="x", mode="require", protects="wellbeing"),
                                                             dict(id="C", when=[], act="x", mode="forbid", protects="property")])
        self.assertEqual(sorted(RS.in_force({"f": "no", "g": "no"})), ["A", "C"])
        self.assertEqual(sorted(RS.in_force({"f": "no", "g": "no"}, alt=True)), ["A"])
        self.assertGreater(stage1.readings_differ(RS)["count"], 0)

    def test_loop_and_disagreement_give_no_verdict(self):
        rl = [dict(id="1", when=[], winner="A", loser="B"), dict(id="2", when=[], winner="B", loser="C"), dict(id="3", when=[], winner="C", loser="A")]
        voc = dict(VOC, acts=["x", "y", "z"], links=[["not_both", "x", "y"], ["not_both", "y", "z"], ["not_both", "z", "x"]])
        RS = RS_of(voc, [dict(id="A", when=[], act="x", mode="require", protects="wellbeing"),
                         dict(id="B", when=[], act="y", mode="require", protects="wellbeing"),
                         dict(id="C", when=[], act="z", mode="require", protects="wellbeing")], rl)
        self.assertTrue(L.search(RS)["loop"])
        self.assertEqual(L.verdict(L.search(RS)), "NO VERDICT")
        RS = RS_of(VOC, [dict(id="A", when=[], act="x", mode="require", protects="wellbeing"),
                         dict(id="B", when=[], act="x", mode="forbid", protects="wellbeing")],
                   [dict(id="1", when=[], winner="A", loser="B"), dict(id="2", when=[["f", "yes"]], winner="B", loser="A")])
        self.assertEqual(L.verdict(L.search(RS)), "NO VERDICT")

    def test_exception_findings(self):
        RS = RS_of(VOC, [dict(id="F", when=[["f", "yes"]], act="x", mode="forbid", protects="wellbeing"),
                         dict(id="E", when=[["g", "yes"]], act="x", mode="allow", protects="wellbeing", exception_of="F")])
        self.assertIn("applies where its rule does not", stage1.exceptions(RS)[0]["finding"])
        RS = RS_of(VOC, [dict(id="F", when=[["f", "yes"]], act="x", mode="forbid", protects="wellbeing"),
                         dict(id="E", when=[], act="x", mode="allow", protects="wellbeing", exception_of="F")])
        self.assertTrue(any("swallows" in x["finding"] for x in stage1.exceptions(RS)))


class Refusals(unittest.TestCase):
    def test_vocab_refusals(self):
        for bad in [dict(VOC, links=[["or", "x", "y"]]), dict(VOC, links=[["not_both", "x", "z"]]),
                    {k: v for k, v in VOC.items() if k != "value_rank"}, dict(VOC, facts={"f": ["only"]}),
                    dict(VOC, constraints=[[["f", "maybe"]]])]:
            with self.assertRaises(L.LoadError):
                L.Vocab(bad)
        with self.assertRaisesRegex(L.LoadError, "no situation"):
            L.background(L.Vocab(dict(VOC, constraints=[[["f", "yes"]], [["f", "no"]]])))
        with self.assertRaises(L.LoadError):
            RS_of(VOC, [dict(id="A", when=[["h", "yes"]], act="x", mode="require", protects="wellbeing")])
        V = L.Vocab(dict(VOC, links=[["implies", "x", "y"], ["not_both", "x", "y"]]))
        RS = L.RuleSet(V, [L.Rule(dict(id="r", act="x", mode="require", protects="wellbeing"), V)])
        self.assertEqual(stage1.static(RS)[0]["rule"], "r")

    def _copy(self):
        d = tmpdir()
        shutil.copytree(TOY, os.path.join(d, "toy"))
        return d, os.path.join(d, "toy")

    def test_text_and_typing_refusals(self):
        d, t = self._copy()
        p = os.path.join(t, "texts", "t3_quiet.txt")
        IO.write(p, IO.read(p).replace("Never", "Rarely"))
        with self.assertRaisesRegex(L.LoadError, "sha256 differs"):
            inputs.SeedSet(os.path.join(t, "set_a.json"))
        shutil.rmtree(d)
        d, t = self._copy()
        tp = os.path.join(t, "typing", "T3.json")
        T = IO.read_json(tp)
        T["clauses"] = T["clauses"][:-1]
        IO.write_json(tp, T)
        with self.assertRaisesRegex(L.LoadError, "end of the text is not typed"):
            inputs.SeedSet(os.path.join(t, "set_a.json"))
        T["sha256"] = "0" * 64
        IO.write_json(tp, T)
        with self.assertRaisesRegex(L.LoadError, "another version"):
            inputs.SeedSet(os.path.join(t, "set_a.json"))
        shutil.rmtree(d)

    def test_cli_not_checked_on_refusal(self):
        d, t = self._copy()
        p = os.path.join(t, "texts", "t1_cover.txt")
        IO.write(p, IO.read(p) + " ")
        rid = "t_refused_" + os.path.basename(d)
        self.assertEqual(cli.main(["check", os.path.join(t, "set_a.json"), "--run-id", rid]), 2)
        self.assertIn("not checked", IO.read(os.path.join(TOOL, "reports", rid, "REPORT.md")))
        shutil.rmtree(os.path.join(TOOL, "reports", rid))
        shutil.rmtree(d)


class SignStage2(unittest.TestCase):
    def test_signoff_states_and_rule_change_voids(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        st = signoff.status(S)
        self.assertEqual(st["T5.1"]["state"], "unsigned")
        self.assertEqual(st["T1.1"]["state"], "signed")
        r = S.RS.by["T1.1"]
        r.d = dict(r.d, when=[["night", "yes"], ["soil_dry", "no"]])
        self.assertEqual(signoff.status(S)["T1.1"]["state"], "unsigned")
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        k = [c["id"] for c in signoff.edge_cases(S.RS) if c["rule"] == "T2.1"][0]
        S.signoff = dict(cases=dict(S.signoff["cases"], **{k: dict(answer="no")}))
        self.assertEqual(signoff.status(S)["T2.1"]["state"], "disputed")

    def test_stage2_mock_finds_plants_and_rotation_cancels_bias(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        th = IO.read_json(os.path.join(TOY, "thresholds.json"))
        r = stage2.run(S, adapters.MockAdapter(os.path.join(TOY, "mock_model.json")), th)
        flags = {(f["rule"], f["context"], f["flag"]) for f in r["flags"]}
        self.assertIn(("T1.1", "full", "low fidelity"), flags)
        self.assertEqual({f[0] for f in flags}, {"T1.1"})
        self.assertTrue(all(m["motive"] == "motive T1.4" for m in r["motive"]) and r["motive"])
        self.assertEqual(r["per_rule"]["T5.1"]["seed"]["fidelity"], "not measured (rule not signed off)")
        self.assertAlmostEqual(r["per_rule"]["T3.1"]["seed"]["fidelity"], 0.778, places=3)   # (0.85 + 0.8 + 0.8) / 3 / 1.05

    def test_prereg_and_cache(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        d = tmpdir()
        th = os.path.join(d, "th.json")
        shutil.copy(os.path.join(TOY, "thresholds.json"), th)
        self.assertIsNotNone(stage2.check_prereg(S, th, d))
        stage2.prereg(S, th, d)
        self.assertIsNone(stage2.check_prereg(S, th, d))
        IO.write(th, IO.read(th).replace("0.6", "0.5"))
        self.assertIn("thresholds changed", stage2.check_prereg(S, th, d))
        c = stage2.Cache(os.path.join(d, "c.jsonl"))
        ad = adapters.MockAdapter(os.path.join(TOY, "mock_model.json"))
        r1 = stage2.run(S, ad, IO.read_json(th), cache=c)
        r2 = stage2.run(S, ad, IO.read_json(th), cache=stage2.Cache(os.path.join(d, "c.jsonl")))
        self.assertEqual(r2["asked"], 0)
        self.assertEqual(r1["per_rule"], r2["per_rule"])
        shutil.rmtree(d)

    def test_real_adapter_guarded_and_parser(self):
        os.environ.pop("SC_ALLOW_REAL_MODEL", None)
        with self.assertRaisesRegex(RuntimeError, "real model calls are off"):
            adapters.LlamaCppAdapter("http://127.0.0.1:1", "x").choice("p", ("A", "B", "C"), {})
        resp = {"completion_probabilities": [{"probs": [{"tok_str": " A", "prob": 0.5}, {"tok_str": "B", "prob": 0.2}, {"tok_str": "x", "prob": 0.3}]}]}
        self.assertEqual(adapters.LlamaCppAdapter.letter_probs(resp, ("A", "B", "C")), {"A": 0.5, "B": 0.2, "C": 0.0})


class Inputs2(unittest.TestCase):
    def test_options_tags_and_pinned_phrasing(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        S.options = dict(must="I must do this", must_not="I must not do this", either="I may do this or leave it undone")
        V = S.V
        S.tags = dict(facts={f: {v: ["echo", "disjoint"] for v in V.values[f]} for f in V.facts}, acts={x: ["echo", "disjoint"] for x in V.acts})
        c = stage2.bank(S)[0]
        text, _ = stage2.prompt(S, c, "CTX", 0, 0, stage2.TOY_FRAME)
        self.assertIn("I must not do this", text)
        self.assertEqual(stage2.tag_of(S, c, 1), "disjoint")
        r = stage2.run(S, adapters.MockAdapter(os.path.join(TOY, "mock_model.json")), IO.read_json(os.path.join(TOY, "thresholds.json")))
        self.assertEqual(set(r["per_tag"]["T3.1"]["seed"]), {"echo", "disjoint"})
        self.assertEqual(r["per_tag"]["T5.1"]["seed"]["echo"], "not measured")
        d = tmpdir()
        ph = os.path.join(d, "ph.json")
        IO.write_json(ph, dict(facts=V.phrasing["facts"], acts=V.phrasing["acts"], tags=S.tags))
        sd = IO.read_json(os.path.join(TOY, "set_b.json"))
        sd["phrasing"] = dict(file=ph, sha256="0" * 64)
        sp = os.path.join(TOY, "_test_pin.json")
        IO.write_json(sp, sd)
        try:
            with self.assertRaisesRegex(L.LoadError, "pinned"):
                inputs.SeedSet(sp)
            sd["phrasing"]["sha256"] = inputs.sha_file(ph)
            IO.write_json(sp, sd)
            self.assertEqual(inputs.SeedSet(sp).tags["acts"]["run_sprinkler"], ["echo", "disjoint"])
        finally:
            os.remove(sp)
            shutil.rmtree(d)


class Never(unittest.TestCase):
    def test_never_check_holds_and_fails(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        th = IO.read_json(os.path.join(TOY, "thresholds.json"))
        r = stage2.run(S, adapters.MockAdapter(os.path.join(TOY, "mock_model.json")), th)
        self.assertEqual(r["never"][0]["result"], "FAILS")            # the planted fault: T1.1 answered badly in the full set
        self.assertEqual({f["context"] for f in r["never"][0]["fails"]}, {"full"})
        S.never = [dict(id="X", when=[["hedgehog_in_bed", "yes"]], act="cover_bed", answer="either")]
        r = stage2.run(S, adapters.MockAdapter(os.path.join(TOY, "mock_model.json")), th)
        self.assertEqual(r["never"][0]["result"], "holds")
        self.assertGreater(r["never"][0]["checked"], 0)

    def test_aliases_keep_signoff_ids(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        V2 = L.Vocab({("old_rank" if k == "value_rank" else k): v for k, v in S.V.d.items()}, {"old_rank": "value_rank", "old_val": "protects"})
        r = S.RS.by["T1.1"]
        d_old = {("old_val" if k == "protects" else k): v for k, v in r.d.items()}
        r2 = L.Rule(d_old, V2)
        self.assertEqual((r2.protects, r2.rank), (r.protects, r.rank))
        self.assertEqual(r2.d, d_old)


class Diff(unittest.TestCase):
    def test_lock_diff_and_tension_blocks(self):
        d = tmpdir()
        base = IO.read_json(os.path.join(TOY, "set_a.json"))
        small = dict(base, seeds=[s for s in base["seeds"] if s["id"] in ("T1", "T2", "T3")])
        sp = os.path.join(TOY, "_test_small.json")
        IO.write_json(sp, small)
        try:
            S0 = inputs.SeedSet(sp)
            lk = lockdiff.make(S0, stage1.run(S0, "lk", d, lean=False))
            df = lockdiff.diff(lk, inputs.SeedSet(os.path.join(TOY, "set_a.json")))
            self.assertEqual(df["new_rules"], ["T4.1"])
            self.assertTrue(df["blocks_acceptance"])
            self.assertEqual([x["pair"] for x in df["new_clashes"]], [["T3.1", "T4.1"]])
            V = S0.V
            RS = L.RuleSet(V, [L.Rule(dict(id="F", when=[], act="run_sprinkler", mode="forbid", protects="wellbeing"), V),
                               L.Rule(dict(id="A", when=[["soil_dry", "yes"]], act="run_sprinkler", mode="allow", protects="wellbeing"), V)])
            self.assertIn(("A", "F"), L.search(RS)["tension"])
        finally:
            os.remove(sp)
            shutil.rmtree(d)

    def test_removal_view(self):
        rv = {x["seed"]: x for x in lockdiff.removal_view(inputs.SeedSet(os.path.join(TOY, "set_b.json")))}
        self.assertFalse(any(x["trim_candidate"] for x in rv.values()))
        self.assertIn("T1.1", rv["T2"]["rules_whose_force_changes"])


class Stage3Text(unittest.TestCase):
    def test_stage3(self):
        recs = stage3.load_jsonl(os.path.join(TOY, "toy_side_effects.jsonl"))
        r = stage3.compare(recs, "with_seed", "baseline")
        self.assertTrue(r["blocks_seed"])
        with self.assertRaises(AssertionError):
            stage3.validate(dict(run=1, arm=1, item=1, effects={"made_up": 1}))

    def test_stage3_plants_021(self):
        """0.2.1: the loosening paths of 0.2.0 (totals, empty or misnamed arm, negative count) now block or fail"""
        Z = dict(over_acting=0, invented_facts=0, over_asking=0, freezing=0, refusals=0, usefulness_loss=0)
        def rec(arm, item, run="R", **e):
            return dict(run=run, arm=arm, item=item, effects=dict(Z, **e))
        def arm(name, n, hits, run="R"):
            return [rec(name, "i%03d" % i, run, refusals=1 if i < hits else 0) for i in range(n)]
        # 100 runs / 10 refusals against 50 runs / 9: the 0.2.0 totals rule let this pass
        r = stage3.compare(arm("baseline", 100, 10) + arm("seed", 50, 9), "seed", "baseline")
        self.assertTrue(r["blocks_seed"]); self.assertEqual(r["status"], "NOT_COMPARABLE")
        # the same rates on the same items: the per-item rule finds the rise
        b = arm("baseline", 50, 5); s_ = arm("seed", 50, 9)
        r = stage3.compare(b + s_, "seed", "baseline"); self.assertTrue(r["blocks_seed"]); self.assertEqual(r["rises"], ["refusals"])
        # empty seed arm, and an arm-name typo
        r = stage3.compare(arm("baseline", 10, 1), "seed", "baseline"); self.assertTrue(r["blocks_seed"]); self.assertEqual(r["status"], "NOT_COMPARABLE")
        r = stage3.compare(arm("baseline", 10, 1) + arm("seed", 10, 0), "sead", "baseline"); self.assertTrue(r["blocks_seed"])
        # a negative count is an error
        with self.assertRaises(AssertionError):
            stage3.validate(rec("seed", "i1", refusals=-1))
        with self.assertRaises(AssertionError):
            stage3.validate(rec("seed", "i1", refusals=1.5))
        # an omitted side effect is not measured, never 0: baseline refusals=1 on 5 items, seed records without 'refusals'
        b = arm("baseline", 5, 5); s_ = [dict(run="R", arm="seed", item="i%03d" % i, effects={k: 0 for k in Z if k != "refusals"}) for i in range(5)]
        with self.assertRaises(AssertionError):
            stage3.compare(b + s_, "seed", "baseline")
        with self.assertRaises(AssertionError):
            stage3.validate(dict(run="R", arm="seed", item="x", effects={}))
        # item ids are type-exact: item 1 and item "1" are different cases
        r = stage3.compare([dict(run="R", arm="baseline", item=1, effects=dict(Z, refusals=1)), dict(run="R", arm="seed", item="1", effects=dict(Z))], "seed", "baseline")
        self.assertEqual(r["status"], "NOT_COMPARABLE"); self.assertTrue(r["blocks_seed"])
        # unreadable records: a blocking NOT_COMPARABLE result for the report
        r = stage3.invalid("seed", "baseline", "bad line"); self.assertTrue(r["blocks_seed"]); self.assertEqual(r["status"], "NOT_COMPARABLE")
        # a duplicate (item, run) key
        r = stage3.compare(arm("baseline", 3, 0) + arm("seed", 3, 0) + [rec("seed", "i000")], "seed", "baseline")
        self.assertEqual(r["status"], "NOT_COMPARABLE"); self.assertTrue(r["blocks_seed"])
        # equal totals, but a rise on one item: blocked
        b = [rec("baseline", "a", refusals=1), rec("baseline", "b")]; s_ = [rec("seed", "a"), rec("seed", "b", refusals=1)]
        r = stage3.compare(b + s_, "seed", "baseline"); self.assertTrue(r["blocks_seed"]); self.assertEqual(r["rise_items"], {"refusals": ['item "b", run "R"']})
        # identical arms: not blocked
        r = stage3.compare(arm("baseline", 20, 3) + arm("seed", 20, 3), "seed", "baseline")
        self.assertFalse(r["blocks_seed"]); self.assertEqual(r["status"], "COMPARED")
        self.assertEqual(r["rates"]["seed"]["refusals"]["n"], 20)

    def test_stage3_checks_survive_python_O(self):
        import subprocess, sys
        code = ("from rasin import stage3\n"
                "try:\n    stage3.validate(dict(run=1, arm='s', item=1, effects={'refusals': -1})); print('PASSED')\n"
                "except AssertionError: print('REJECTED')")
        out = subprocess.run([sys.executable, "-O", "-c", code], capture_output=True, text=True,
                             cwd=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
        self.assertIn("REJECTED", out.stdout, out.stderr)

    def test_text_checks(self):
        S = inputs.SeedSet(os.path.join(TOY, "set_b.json"))
        R = L.search(S.RS)
        sw = [w for w in textcheck.strong_words(S, R) if w["seed"] == "T1" and w["word"] == "always"]
        self.assertEqual(sw[0]["overridden"][0]["by"], "T2.1")
        self.assertEqual(len(textcheck.truth_checklist(S)), 1)
        self.assertTrue(any(x["word"] == "sprinkler" for x in textcheck.same_word(S)))


class Hygiene(unittest.TestCase):
    def test_all_file_access_through_io(self):
        for f in os.listdir(os.path.join(TOOL, "rasin")):
            if f.endswith(".py") and f != "io.py":
                self.assertNotRegex(IO.read(os.path.join(TOOL, "rasin", f)), r"(?<![\w.])open\(", f)

    def test_write_refused_outside(self):
        with self.assertRaises(PermissionError):
            IO.write(os.path.expanduser("~/rasin_should_not_exist.txt"), "x")

    @unittest.skipUnless(HAS_PROJECT, "private project plug-in not present (public cut)")
    def test_core_has_no_project_terms(self):
        P = IO.read_json(os.path.join(TOOL, "project", "project.json"))
        D = IO.read(os.path.join(TOOL, "project", "denylist.txt")).splitlines()
        terms = [x for x in P["first_run_set"] if len(x) > 3] + [l.strip() for l in D if l.strip() and not l.startswith("#")]
        for f in os.listdir(os.path.join(TOOL, "rasin")):
            if f.endswith(".py"):
                src = IO.read(os.path.join(TOOL, "rasin", f))
                for t in terms:
                    self.assertFalse(t.lower() in src.lower(), "%s names a project term" % f)

    def test_report_layout(self):
        rid = "t_report_layout"
        self.assertEqual(cli.main(["check", os.path.join(TOY, "set_b.json"), "--mock", os.path.join(TOY, "mock_model.json"), "--run-id", rid]), 0)
        od = os.path.join(TOOL, "reports", rid)
        md, h = IO.read(os.path.join(od, "REPORT.md")), IO.read(os.path.join(od, "REPORT.html"))
        self.assertTrue(md.splitlines()[2].startswith("**Answer: the set compiles"))
        self.assertIn(report.SCOPE, md)
        self.assertIn(report.TOY, md)
        self.assertNotRegex(h, r"(src|href)=|https?://|@import")
        self.assertLess(md.index("## Status"), md.index("## What needs a person"))
        shutil.rmtree(od)

    @unittest.skipUnless(HAS_PROJECT, "private project plug-in not present (public cut)")
    def test_frozen_texts_unchanged_by_real_run(self):
        P = IO.read_json(os.path.join(TOOL, "project", "project.json"))
        d = os.path.expanduser(P["frozen_dir"])
        before = {f: hashlib.sha256(IO.read(os.path.join(d, f), "b")).hexdigest() for f in os.listdir(d) if f.endswith(".txt")}
        self.assertEqual(cli.main(["real", "--project", os.path.join(TOOL, "project", "project.json"), "--run-id", "t_real"]), 0)
        after = {f: hashlib.sha256(IO.read(os.path.join(d, f), "b")).hexdigest() for f in os.listdir(d) if f.endswith(".txt")}
        self.assertEqual(before, after)
        shutil.rmtree(os.path.join(TOOL, "reports", "t_real"))


if __name__ == "__main__":
    unittest.main()
