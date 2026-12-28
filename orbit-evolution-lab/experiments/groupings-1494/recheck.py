"""Portable audit of the committed submissions. No search or benchmark access."""

from fractions import Fraction
import json
import tempfile

from compare import Comparison, eligible
from prove import prove
from report import LOCKED, VERIFIED, collect, load, require


def main():
    collect()
    saved = load(VERIFIED / "comparison.json")
    audit = Comparison(LOCKED, lambda: None)
    finalists = audit.audit()
    require(audit.complete and saved["complete"])
    # Canonical JSON converts integer keys and tuples at the storage boundary.
    regenerated = json.loads(json.dumps(audit.report))
    for field in ("runs", "unique_graphs", "unique_winners"):
        require(saved[field] == regenerated[field])
    for row in regenerated["comparisons"]:
        witness = row["forward"]
        row["eligible_for_review"] = eligible(Fraction(row["rate"]),
            list(map(Fraction, row["direct_rates"])), complete=True,
            witness_verified=witness["status"] == "witness",
            archive_clear=witness.get("shared") == 0)
    require(saved["comparisons"] == regenerated["comparisons"])
    with tempfile.TemporaryDirectory() as tmp:
        evidence = prove(audit.code, finalists, tmp, 1800)
        if not evidence["complete"]:
            print(evidence.get("error"), evidence["commands"][-1:])
        require(evidence["complete"])
        require(json.loads(json.dumps(evidence["certificates"])) == load(VERIFIED / "replay.json")["certificates"])
    print("All archived readers and regenerated finalist proofs checked.")


if __name__ == "__main__":
    main()
