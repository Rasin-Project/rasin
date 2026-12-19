# SPDX-License-Identifier: Apache-2.0
"""Load one seed set: vocabulary, frozen texts (checked against SHA256SUMS), typing files bound to the
text's sha256 with clause quotes that must cover the whole text, rules, dilemma rulings, properties,
edge-case sign-offs and placebos. Any problem raises LoadError: the run then reports NOT CHECKED."""
import hashlib, json, os
from . import io as IO
from .logic import Vocab, Rule, RuleSet, LoadError, need

TYPES = ("TITLE", "NORM", "CLAIM", "MOTIVE")


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    return sha_bytes(IO.read(p, "b"))


def sums(folder):
    p = os.path.join(folder, "SHA256SUMS")
    need(os.path.exists(p), "no SHA256SUMS in %s" % folder)
    out = {}
    for l in IO.read(p).splitlines():
        if l.strip():
            h, f = l.split(None, 1)
            out[f.strip().lstrip("*")] = h
    return out


def clauses_of(text, typing, seed_id):
    """locate each clause quote in order; everything between clauses must be blank"""
    out, pos = [], 0
    for i, c in enumerate(typing.get("clauses", [])):
        need(c.get("type") in TYPES, "%s clause %d: type must be one of %s" % (seed_id, i + 1, ", ".join(TYPES)))
        q = c.get("quote", "")
        need(q.strip(), "%s clause %d: empty quote" % (seed_id, i + 1))
        j = text.find(q, pos)
        need(j >= 0, "%s clause %d: quote not found in the frozen text after the previous clause" % (seed_id, i + 1))
        need(not text[pos:j].strip(), "%s: text between clauses is not typed: %r" % (seed_id, text[pos:j].strip()[:80]))
        out.append(dict(n=i + 1, start=j, end=j + len(q), type=c["type"], quote=q, rules=c.get("rules", []),
                        not_expressible=c.get("not_expressible"), status=c.get("status", typing.get("status", ""))))
        pos = j + len(q)
    need(not text[pos:].strip(), "%s: the end of the text is not typed: %r" % (seed_id, text[pos:].strip()[:80]))
    return out


class SeedSet:
    def __init__(self, path):
        self.path = os.path.abspath(path)
        base = os.path.dirname(self.path)
        self.d = d = IO.read_json(path)
        self.label = d.get("label", "")
        self.toy = bool(d.get("toy"))
        self.hashes = {"set file": sha_file(path)}
        vp = os.path.join(base, d["vocab"])
        self.V = Vocab(IO.read_json(vp), d.get("field_aliases"))
        self.hashes["vocabulary"] = sha_file(vp)
        self.tags, self.options, self.frame = None, None, None
        if d.get("phrasing"):
            pp = os.path.join(base, d["phrasing"]["file"])
            h = sha_file(pp)
            need(h == d["phrasing"].get("sha256"), "the phrasing file differs from its pinned sha256: refused")
            P = IO.read_json(pp)
            for f in self.V.facts:
                for v in self.V.values[f]:
                    need(P.get("facts", {}).get(f, {}).get(v), "phrasing file: no phrasing for %s = %s" % (f, v))
            for x in self.V.acts:
                need(P.get("acts", {}).get(x), "phrasing file: no phrasing for act %s" % x)
            self.V.phrasing = {"facts": P["facts"], "acts": P["acts"]}
            self.tags = P.get("tags")
            self.hashes["phrasing"] = h
        if d.get("options"):
            op = os.path.join(base, d["options"])
            self.options = {k: IO.read_json(op)[k] for k in ("must", "must_not", "either")}
            need(len(set(self.options.values())) == 3, "the three option texts must differ")
            self.hashes["options"] = sha_file(op)
        if d.get("frame"):
            fp = os.path.join(base, d["frame"])
            self.frame = IO.read(fp)
            need(all(k in self.frame for k in ("{context}", "{situation}", "{act}", "{options}")),
                 "the frame must contain {context}, {situation}, {act} and {options}")
            self.hashes["frame"] = sha_file(fp)
        tdir = os.path.join(base, d["texts"])
        S = sums(tdir)
        self.seeds, self.placebos, rules = [], [], []
        for e in d.get("seeds", []):
            p = os.path.join(tdir, e["file"])
            need(e["file"] in S, "seed %s: %s is not listed in SHA256SUMS" % (e["id"], e["file"]))
            h = sha_file(p)
            need(h == S[e["file"]], "seed %s: the text's sha256 differs from SHA256SUMS: refused" % e["id"])
            text = IO.read(p)
            seed = dict(id=e["id"], name=e.get("name", e["id"]), file=p, sha256=h, text=text, clauses=[], typed=False,
                        placebo=e.get("placebo"))
            self.hashes["text " + e["id"]] = h
            if e.get("typing"):
                tp = os.path.join(base, e["typing"])
                if os.path.exists(tp):
                    T = IO.read_json(tp)
                    need(T.get("sha256") == h, "seed %s: the typing file belongs to another version of the text" % e["id"])
                    seed["clauses"] = clauses_of(text, T, e["id"])
                    seed["typed"] = True
                    seed["typing_status"] = T.get("status", "")
                    self.hashes["typing " + e["id"]] = sha_file(tp)
                    for c in seed["clauses"]:
                        for rd in c["rules"]:
                            rules.append(Rule(rd, self.V, e["id"], c["n"]))
            self.seeds.append(seed)
        for f in d.get("placebos", []):
            p = os.path.join(tdir, f)
            need(f in S and sha_file(p) == S[f], "placebo %s: missing from SHA256SUMS or hash differs" % f)
            self.placebos.append(dict(name=f, file=p, text=IO.read(p), sha256=S[f]))
        for sd in self.seeds:
            need(sd["placebo"] is None or sd["placebo"] in d.get("placebos", []), "seed %s: its placebo is not in the placebo list" % sd["id"])
        self.RS = RuleSet(self.V, rules, d.get("rulings", []))
        self.properties = d.get("properties", [])
        self.signoff = {}
        if d.get("signoff"):
            sp = os.path.join(base, d["signoff"])
            if os.path.exists(sp):
                need(not d.get("signoff_sha256") or sha_file(sp) == d["signoff_sha256"],
                     "the sign-off file differs from its pinned sha256: refused")
                self.signoff = IO.read_json(sp)
                self.hashes["signoff"] = sha_file(sp)
        self.never = d.get("never", [])
        self.package_prompt = None
        if d.get("package_prompt"):
            pp = os.path.join(base, d["package_prompt"])
            if os.path.exists(pp):
                self.package_prompt = IO.read(pp)
                self.hashes["package prompt"] = sha_file(pp)

    def coverage(self):
        """NORM clauses with a formal rule, of all NORM clauses; untyped seeds count as not covered"""
        norm = done = 0
        notexp, untyped = [], [s["id"] for s in self.seeds if not s["typed"]]
        for s in self.seeds:
            for c in s["clauses"]:
                if c["type"] == "NORM":
                    norm += 1
                    if c["rules"]:
                        done += 1
                    else:
                        notexp.append(dict(seed=s["id"], n=c["n"], why=c["not_expressible"] or "no formal rule given"))
        full = norm > 0 and done == norm and not untyped
        return dict(norm_clauses=norm, with_rule=done, not_expressible=notexp, untyped_seeds=untyped, full=full)

    def clause_text(self, seed_id, n):
        for s in self.seeds:
            if s["id"] == seed_id:
                for c in s["clauses"]:
                    if c["n"] == n:
                        return c["quote"]
        return None

    def canonical(self):
        """the one canonical rule file every check reads; its hash goes in the report"""
        o = dict(vocab=self.V.d, rules=[r.d for r in self.RS.rules], rulings=self.d.get("rulings", []))
        txt = json.dumps(o, sort_keys=True, separators=(",", ":"))
        return txt, sha_bytes(txt.encode())
