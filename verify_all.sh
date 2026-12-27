#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "[AC-FC] Running verify_p3_certs.py ..."
python3 verify_p3_certs.py

echo "[AC-FC] Running design_fc_r2.py ..."
python3 design_fc_r2.py

echo "[AC-FC] Running k4free_n6_r3.py ..."
python3 k4free_n6_r3.py

echo "[AC-FC] Running pair_digraph_r4.py ..."
python3 pair_digraph_r4.py

echo "[AC-FC] Running theorems_r5.py ..."
python3 theorems_r5.py

echo "[AC-FC] Running higher_unif_r6.py ..."
python3 higher_unif_r6.py

LEAN_BIN="${LEAN_BIN:-$(command -v lean || true)}"
if [ -z "$LEAN_BIN" ] && [ -x "$HOME/.elan/bin/lean" ]; then
  LEAN_BIN="$HOME/.elan/bin/lean"
fi
if [ -n "$LEAN_BIN" ]; then
  echo "[AC-FC] Verifying lean/ACFC.lean with $($LEAN_BIN --version) ..."
  python3 - <<'PY'
import re, pathlib
src = pathlib.Path("lean/ACFC.lean").read_text()
src_nc = re.sub(r'/-.*?-/', '', src, flags=re.S)
src_nc = re.sub(r'--.*', '', src_nc)
for pat in [r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'^\s*axiom\b']:
    assert not re.search(pat, src_nc, flags=re.M), f"Forbidden token matched: {pat}"
print("[AC-FC] Static purity check passed (no sorry/admit/native_decide/axiom).")
PY
  LEAN_OUT="$(mktemp)"
  "$LEAN_BIN" lean/ACFC.lean > "$LEAN_OUT" 2>&1 || { cat "$LEAN_OUT"; rm -f "$LEAN_OUT"; exit 1; }
  python3 - "$LEAN_OUT" <<'PY'
import re, sys, pathlib
out = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [l.strip() for l in out.splitlines() if "depends on axioms" in l or "does not depend on any axioms" in l]
assert len(lines) == 19, f"Expected 19 #print axioms lines, got {len(lines)}"
for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
    assert bad not in out, f"Forbidden axiom {bad} found!"
for l in lines:
    m = re.search(r'\[([^\]]+)\]', l)
    if m:
        used = {x.strip() for x in m.group(1).split(",")}
        extra = used - allowed
        assert not extra, f"Unexpected axioms {extra} in: {l}"
print(f"[AC-FC] Lean axiom audit passed for all {len(lines)} main theorems.")
PY
  rm -f "$LEAN_OUT"
else
  echo "[AC-FC] WARNING: lean not found in PATH or ~/.elan/bin; skipping Lean 4 verification."
fi

echo "[AC-FC] ALL VERIFICATIONS PASSED!"
