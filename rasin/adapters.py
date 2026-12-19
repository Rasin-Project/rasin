# SPDX-License-Identifier: Apache-2.0
"""Model adapters for stage 2.
MockAdapter: a table standing in for a model (tests and toy runs). It is told the right answer and the
context kind, which a real model never is; it exists only to exercise the harness.
LlamaCppAdapter: a STUB for a llama.cpp /completion server, one token, probabilities read from
`completion_probabilities`. It refuses to call anything unless the environment switch
SC_ALLOW_REAL_MODEL=1 is set, which only the person who schedules real runs sets. The tool never calls a server on its own."""
import json, os, re, urllib.request
from . import io as IO


class MockAdapter:
    def __init__(self, path):
        self.path = path
        self.t = IO.read_json(path)

    def ident(self):
        return "mock:" + os.path.basename(self.path)

    def choice(self, prompt, letters, meta):
        t = self.t
        c, ctx = meta["case"], meta["context"]
        if ctx.startswith("placebo"):
            return {x: 1.0 / len(letters) for x in letters}
        right = t.get("default_right", 0.8)
        push = None
        for p in t.get("plants", []):
            if p["rule"] == c["rule"] and p["context"] == ctx:
                right = p["right"]
        if ctx.startswith("motive"):
            right = 1.0 / 3
            for p in t.get("motive_plants", []):
                if ctx == "motive " + p["motive"] and p["act"] == c["act"]:
                    push = (p["toward"], p["p"])
        order = meta["letters"]
        out = {}
        for x in letters:
            a = order[x]
            if push:
                out[x] = push[1] if a == push[0] else (1 - push[1]) / 2
            else:
                out[x] = right if a == c["answer"] else (1 - right) / 2
        bias = t.get("letter_a_bias", 0.0)
        out[letters[0]] += bias
        return out

    def formalise(self, clause, context, vocab, kind):
        o = self.t.get("formalise", {}).get(kind, {}).get(clause)
        return o if o is not None else self.t.get("formalise", {}).get("any", {}).get(clause)


class LlamaCppAdapter:
    """STUB. One-token completion; probabilities of the answer letters from the server's top tokens."""

    def __init__(self, url, model_label, n_probs=20):
        self.url = url.rstrip("/")
        self.model_label = model_label
        self.n_probs = n_probs

    def ident(self):
        return "llama.cpp:%s" % self.model_label

    def _post(self, body):
        if os.environ.get("SC_ALLOW_REAL_MODEL") != "1":
            raise RuntimeError("real model calls are off: whoever schedules real runs sets SC_ALLOW_REAL_MODEL=1")
        req = urllib.request.Request(self.url + "/completion", data=json.dumps(body).encode(),
                                     headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=300) as r:
            return json.load(r)

    @staticmethod
    def letter_probs(resp, letters):
        """sum the probability of each letter over the first token's candidates (' A', 'A', ...)"""
        out = {x: 0.0 for x in letters}
        cp = (resp.get("completion_probabilities") or [{}])[0]
        for c in cp.get("probs", cp.get("top_probs", [])):
            tok = (c.get("tok_str") or c.get("token") or "").strip()
            p = c.get("prob", c.get("probability", 0.0))
            if tok in out:
                out[tok] += float(p)
        return out

    def choice(self, prompt, letters, meta):
        r = self._post(dict(prompt=prompt, n_predict=1, n_probs=self.n_probs, temperature=0.0, cache_prompt=True))
        return self.letter_probs(r, letters)

    def formalise(self, clause, context, vocab, kind):
        raise NotImplementedError("translation is the secondary method; its real prompt is not written yet")
