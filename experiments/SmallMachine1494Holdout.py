"""Fixed holdout for machine 1494. Only call seeds() after freezing the score.

The period-21 entries are the candidate rows in claude/machines/cyc1494_b.txt
in file order. The period-24 entries are the least elements in the last
column of the lines beginning with 24 from this replay:

    cd claude/review/checks/structure-1494
    work=$(mktemp -d)
    cc -O3 -o "$work/ring" ring.c
    "$work/ring" 24 512 list > "$work/r24.txt"
    python3 -B verify_ring.py "$work/r24.txt" 24

The cap of 512 suffices to recover the 28 reported cycles. No completeness
claim depends on this run. Validation below uses the forward scanner alone.
"""
from collections import Counter

from SmallMachine1494Pairs import scan


PERIOD_21 = (
    0x1d28a9208b7c4e61dde999a511d3,
    0x3912604eaf17bb5f319ea96f85a1718af451c4b1d951,
    0x26eccbe8dc7a62f8ba35,
    0x1defc43f4ca1ad26a21eb31b506ce6d8aaa6c3cfd,
    0x166d4187f2791bd2a567f769029,
    0x137665f46e3d319a1,
    0x1635b9e28df,
    0x74a55ceac4609be26e7591093024760dec82595e58a25bff5,
    0x1c843dac469dd5b356dcf5a2ae0a97c38c50af,
)

PERIOD_24 = (
    0xb146b5e7bc6fccc6d35b2815216d5e,
    0x2c51ad79ef1bf331b4d6ca2f8b07eeded559,
    0x1628d6bcf78df998da6b6517c583f76f62276,
    0x1628d6bcf78df998da6b6517c583f76f63da37d33,
    0xb146b5e7bc6fccc6d35b28be2c1fbb7b1ed1be8522,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fafde29c,
    0x1628d6bcf78df998da6b6517c583f76f63da37d0a50ab2f,
    0xb146b5e7bc6fccc6d35b28be2c1fbb7b0fe50324c968cca41,
    0x1628d6bcf78df998da6b6517c583f76f63da37d7ef14027a0c,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fa14aea97ba9a,
    0x1628d6bcf78df998da6b6517c583f76f63da37d7ef14027a326,
    0xb146b5e7bc6fccc6d35b28be2c1fbb7b1ed1be8528559c8dee246b4,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fa14aea9bf96032b3852,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fafdfdca1fa2da291ef54,
    0xb146b5e7bc6fccc6d35b28be2c1fbb7b1ed1bebf7f7287e8b68a47bd539,
    0x1628d6bcf78df998da6b6517c583f76f63da37d333a5b0d2ee8331869f10,
    0x1628d6bcf78df998da6b6517c583f76f63da37d0a5754dfcb0939d6965342,
    0x58a35af3de37e66369ad945f160fddbd8f68df5fbfb943f45b4523dea9de3,
    0xb146b5e7bc6fccc6d35b28be2c1fbb7b1ed1bebf7f7287e8b68a47bd53bc6,
    0xb146b5e7bc6fccc6d35b28be2c1fbb7b1ed1bebf7f7287e8b68a47bd539713,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fafdfdca1fa2da291ef54e56668,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fa14a1567237b891ad3aaf7d3f7c,
    0x58a35af3de37e66369ad945f160fddbd8f68df42942ace46f71235a755efa7ef8,
    0xb146b5e7bc6fccc6d35b28be2c1fbb7b1ed1be999d2d869774198c34f884b127d,
    0x58a35af3de37e66369ad945f160fddbd8f68df5fbfb943f45b4523dea9de3369aaa,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fa14a1567237b891ad3aaf7d3f7c38ac,
    0x1628d6bcf78df998da6b6517c583f76f63da37d7efee50fd16d148f7aa778cda26372c7c,
    0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fa14a1567237b891ad3aaf7d3f7c38addc6124779fff54edf10,
)


def seeds():
    """Return a verified list of (exact period, positive seed), one per cycle."""
    result = [(21, x) for x in PERIOD_21] + [(24, x) for x in PERIOD_24]
    if Counter(p for p, _ in result) != {21: 9, 24: 28}:
        raise ValueError("Incomplete holdout list")
    seen = set()
    for period, seed in result:
        x = seed
        for _ in range(period):
            # This also rejects earlier returns and rotations of a listed orbit.
            if x <= 0 or x in seen:
                raise ValueError(f"Nonpositive or repeated row {x:#x}")
            seen.add(x)
            x = scan(0, x) >> 1
        if x != seed:
            raise ValueError(f"{seed:#x} did not return after {period} ticks")
    return result


if __name__ == "__main__":
    verified = seeds()
    print(f"Checked {len(verified)} disjoint cycles, {sum(p for p, _ in verified)} rows")
