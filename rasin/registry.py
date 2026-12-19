# SPDX-License-Identifier: Apache-2.0
"""The registry: one file listing every seed, filled from the frozen seed files by sha256. Read only: the
tool never writes, moves or edits a seed text; every load re-hashes and refuses a mismatch.
Where the frozen files are and which seeds a first run needs come from a project plug-in file."""
import datetime, os
from . import io as IO
from .inputs import sha_file, sums

NOT_SUPPLIED = "NOT SUPPLIED (to be filled by the people who own the seed; the tool does not invent it)"


def build(project):
    P = IO.read_json(project)
    d = os.path.expanduser(P["frozen_dir"])
    S = sums(d)
    seeds = []
    for f in sorted(S):
        if not f.endswith(".txt"):
            continue
        p = os.path.join(d, f)
        text = IO.read(p)
        h = sha_file(p)
        kind = "placebo" if f.startswith("placebo") else "seed"
        name = text.split(":", 1)[0].strip() if ":" in text[:60] else f
        seeds.append(dict(id=name.replace(" ", "_"), name=name, file=p, kind=kind, text=text, sha256=h,
                          sha256_listed=S[f], sha_ok=(h == S[f]), frozen="yes (listed in SHA256SUMS of the frozen folder)",
                          target_failure=NOT_SUPPLIED, side_effects=NOT_SUPPLIED))
    names = {s["name"].upper() for s in seeds}
    missing = [n for n in P.get("first_run_set", []) if n.upper() not in names]
    return dict(built=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), frozen_dir=d,
                project_file=os.path.abspath(project), seeds=seeds,
                not_located=[dict(name=n, note="in the first-run set; no file in the frozen folder") for n in missing])


def verify(reg):
    """re-hash every registered file; the list of mismatches (a mismatch stops any run)"""
    return [s["id"] for s in reg["seeds"] if not os.path.exists(s["file"]) or sha_file(s["file"]) != s["sha256"]]
