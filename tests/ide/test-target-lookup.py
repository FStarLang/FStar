"""Module lookup should pick the same target as dependency resolution."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile


def ask(ide, query, **args):
    request = {"query-id": query, "query": query, "args": args}
    print(json.dumps(request), file=ide.stdin, flush=True)
    for line in ide.stdout:
        msg = json.loads(line)
        if msg["kind"] == "response":
            assert msg["status"] == "success", msg
            return msg["response"]
    raise AssertionError(f"IDE exited during {query}")


with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    source = root / "Client-c.cherry-s2.fst"
    code = "module Client\nopen Layer.First\nlet check : bool = x\n"
    source.write_text(code)
    cmd = [sys.argv[1], "--ext", "fly_deps=false", "--ide", "--silent"]
    # Put the most specific file in the middle, independent of directory traversal.
    for target, value in [("", '"fallback"'), ("-c.cherry", "true"), ("-c", "42")]:
        directory = root / ("lib" + target)
        module = directory / "Layer" / ("First" + target + ".fst")
        module.parent.mkdir(parents=True)
        module.write_text("module Layer.First\nlet x = " + value + "\n")
        cmd.extend(["--include", str(directory)])

    layer = root / "lib/Layer"
    other = layer / "Other-c.fst"
    other.write_text("module Layer.Other\n")
    push = dict(kind="full", code=code, line=1, column=0)
    prefix = {"context": "open", "partial-symbol": "Layer.O"}
    with subprocess.Popen(cmd + [str(source)], cwd=d, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, encoding="utf-8") as ide:
        ask(ide, "push", **push)
        result = ask(ide, "lookup", context="open", symbol="Layer.First",
                     **{"requested-info": []})
        assert result["loaded"] and Path(result["path"]).name == "First-c.cherry.fst", result
        candidates = ask(ide, "autocomplete", **prefix)
        assert [c[2] for c in candidates] == ["Layer.Other"], candidates

        # The second variant makes Other ambiguous. Don't keep the old path.
        ask(ide, "pop")
        (layer / "Other-s2.fst").write_text("module Layer.Other\n")
        ask(ide, "push", **push)
        candidates = ask(ide, "autocomplete", **prefix)
        assert not candidates, candidates
