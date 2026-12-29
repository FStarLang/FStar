"""A failed include scan on a repeated module header must not end the session."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile


def ask(ide, query, status="success", **args):
    request = {"query-id": query, "query": query, "args": args}
    print(json.dumps(request), file=ide.stdin, flush=True)
    for line in ide.stdout:
        msg = json.loads(line)
        if msg["kind"] == "response":
            assert msg["status"] == status, msg
            return msg["response"]
    raise AssertionError(f"IDE exited during {query}")


with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    source = root / "Client.fst"
    header = "module Client\n"
    source.write_text(header)
    original = root / "A/B/C.fst"
    original.parent.mkdir(parents=True)
    original.write_text("module A.B.C\n")
    moved = root / "A.B.C.fst"
    push = dict(kind="full", code=header, line=1, column=0)
    lookup = {"context": "open", "symbol": "A.B.C", "requested-info": []}
    cmd = [sys.argv[1], "--include", d, "--ide", "--silent", str(source)]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          encoding="utf-8") as ide:
        ask(ide, "push", **push)
        ask(ide, "pop")

        # A file move can briefly leave two copies of the same module.
        moved.write_text(original.read_text())
        errors = ask(ide, "push", status="failure", **push)
        assert any(e["number"] == 46 for e in errors), errors
        ask(ide, "pop", status="failure")  # The failed push already rolled back.

        original.unlink()
        ask(ide, "push", **push)
        before = ask(ide, "lookup", **lookup)
        ask(ide, "push", kind="full", code="open A.B.C\n", line=2, column=0)
        after = ask(ide, "lookup", **lookup)
        assert before["kind"] == after["kind"] == "module", (before, after)
        assert Path(before["path"]).name == Path(after["path"]).name == moved.name
        assert before["loaded"] is False, before
        assert after["loaded"] is True, after
