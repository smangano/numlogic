"""Single-purpose launcher. The default action only checks the public freeze."""
from pathlib import Path
import sys


if __name__ == "__main__":
    if not (sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode):
        sys.exit("Use python3 -I -B -S model_pilot.py with one explicit mode.")
    # -B prevents writes but still reads stale project bytecode. Always load
    # the source being checked, even after switching branches in this checkout.
    from tempfile import TemporaryDirectory
    with TemporaryDirectory(prefix="oel-import-") as empty:
        sys.pycache_prefix = empty
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from oel.exampilot import main
    sys.exit(main(sys.argv[1:]))
