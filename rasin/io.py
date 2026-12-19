# SPDX-License-Identifier: Apache-2.0
"""ONE place for file reads and writes (every handle is closed). Writes are refused outside the tool folder."""
import json, os
from pathlib import Path
TOOL = Path(__file__).resolve().parent.parent

def read(p, mode="t"): return Path(p).read_bytes() if mode == "b" else Path(p).read_text(encoding="utf-8")
def read_json(p): return json.loads(read(p))
def write(p, s):
    q = Path(p).resolve()
    if TOOL not in q.parents: raise PermissionError("seed compiler writes only inside %s, refused: %s" % (TOOL, q))
    q.write_text(s, encoding="utf-8")
def write_json(p, o): write(p, json.dumps(o, indent=1, default=str))
