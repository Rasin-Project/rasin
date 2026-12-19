# SPDX-License-Identifier: Apache-2.0
"""Release scan: fails (exit 1) on secrets, personal paths, e-mail and IP addresses, a missing licence header,
`sorry` in the Lean files, or a 64-hex string that is not the sha256 of a file in the tree. With
--terms FILE it also fails on any listed term. That file is PRIVATE: kept outside the repository and given
only locally or from a CI secret. No hash of any term is ever stored in the repository.
Usage: python ci/scan.py ROOT [--terms FILE]"""
import hashlib, os, re, sys

SECRET = [
    (r"-----BEGIN [A-Z ]*PRIVATE KEY-----", "private key"),
    (r"\bAKIA[0-9A-Z]{16}\b", "cloud access key"),
    (r"\b(ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{30,}\b|\bgithub_pat_[A-Za-z0-9_]{30,}", "code-host token"),
    (r"\bsk-[A-Za-z0-9_\-]{20,}", "API key"),
    (r"\bxox[abprs]-[A-Za-z0-9\-]{10,}", "chat token"),
    (r"(?i)\b(password|passwd|secret|api[_-]?key|token)\s*[:=]\s*['\"][^'\"\s]{6,}['\"]", "credential assignment"),
    (r"/h[o]me/[a-z_][a-z0-9_\-]*/|/U[s]ers/[^/\s]+/|[A-Za-z]:\\\\U[s]ers\\\\", "personal path"),
    (r"[A-Za-z0-9._%+\-]+@(?!example\.(com|org)\b)[A-Za-z0-9.\-]+\.[A-Za-z]{2,}", "e-mail address"),
    (r"\b(?!127\.0\.0\.1\b|0\.0\.0\.0\b)(?:\d{1,3}\.){3}\d{1,3}\b", "IP address"),
]
TEXT = {".py", ".lean", ".md", ".txt", ".json", ".jsonl", ".yml", ".yaml", ".sh", ".toml", ".sha256", ""}
SKIP_DIRS = {".git", ".lake", ".venv", "__pycache__"}


def norm(s):
    return " ".join(re.sub(r"[^a-z0-9]+", " ", s.lower()).split())


def files(root):
    for d, ds, fs in os.walk(root):
        ds[:] = [x for x in ds if x not in SKIP_DIRS]
        for f in fs:
            yield os.path.join(d, f)


def scan(root, terms_file=None):
    terms = []
    if terms_file:
        with open(terms_file, encoding="utf-8") as fh:
            terms = [norm(l) for l in fh if l.strip() and not l.startswith("#")]
    terms = [t for t in terms if t]
    sizes = sorted({len(t.split()) for t in terms})
    tset = set(terms)
    shas = set()
    for p in files(root):
        with open(p, "rb") as fh:
            shas.add(hashlib.sha256(fh.read()).hexdigest())
    bad = []
    for p in files(root):
        rel = os.path.relpath(p, root)
        if os.path.splitext(p)[1] not in TEXT and os.path.basename(p) != "LICENSE":
            bad.append((rel, "file type not allowed in a release"))
            continue
        with open(p, encoding="utf-8", errors="replace") as fh:
            t = fh.read()
        if rel == "LICENSE":
            continue
        if rel != "MANIFEST.sha256":
            for m in re.finditer(r"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])", t):
                if m.group(0) not in shas:
                    bad.append((rel, "a 64-hex string that is not the sha256 of a file in the tree"))
                    break
        for pat, what in SECRET:
            m = re.search(pat, t)
            if m and not (what == "IP address" and rel.endswith(".lean")):
                bad.append((rel, "%s (at character %d)" % (what, m.start())))
        words = norm(t + " " + rel).split()
        for n in sizes:
            if any(" ".join(words[i:i + n]) in tset for i in range(len(words) - n + 1)):
                bad.append((rel, "listed term"))
                break
        if p.endswith((".py", ".lean")) and "SPDX-License-Identifier: Apache-2.0" not in t.split("\n", 1)[0]:
            bad.append((rel, "missing licence header on line 1"))
        if p.endswith(".lean") and re.search(r"\bsorry\b", t):
            bad.append((rel, "contains sorry"))
    return bad


if __name__ == "__main__":
    args = sys.argv[1:]
    tf = None
    if "--terms" in args:
        i = args.index("--terms")
        tf = args[i + 1]
        del args[i:i + 2]
    root = args[0] if args else "."
    bad = scan(root, tf)
    for rel, why in bad:
        print("SCAN FAIL %s: %s" % (rel, why))
    print("scan: %d problem(s)%s" % (len(bad), "" if tf else " (generic checks only; no term list given)"))
    sys.exit(1 if bad else 0)
