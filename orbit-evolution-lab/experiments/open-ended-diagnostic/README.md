# Orbit Evolution Lab · D1

**[Read the 40 questions first](REVIEW.md).** Before opening any answers,
record whether each question deserves a closer look, why, and whether you
already knew it. A signed and dated reply is enough. A statement can be
worth investigating even if it turns out to be false.

[Design](../../OPEN-ENDED-DIAGNOSTIC.md) · [Vocabulary](FREEZE.md) ·
[Run instructions](RUN.md) · [Manifest](manifest.json) ·
[Controls and counts](calibration.json) · [Seals](seals.json)

## What reached the proof stage?

The [first checkpoint](checkpoint.json) covers a single run on ten
anonymous scanners in four development groups. Both forecasts were
committed [before launch](https://github.com/smangano/numlogic/commit/c304e0a).
The first limit was visible in the vocabulary itself. A question requiring
quantification over all times or access to raw states cannot occur here.

| Work completed before the membership check | CPU seconds | Limit |
|---|---:|---:|
| All 5,050,950 typed proposals through cost 21, with fitting where eligible | 45.32 | 1,800 |
| Wider tests for every fitting survivor | 16.54 | 900 |
| Scope classification for every survivor and initial proof checks | 0.45 | 900 |

After equality reversals there were **4,219,245 distinct statements**,
including those excluded before testing. The supervisor used 62.33 CPU
seconds through the checkpoint. A separate membership query used 0.70
seconds, charged to checking. A phase's unused allowance expires. A small
grammar can run out of questions well before the hour runs out.

Checking paused at the first template requiring a [remote membership
check](https://github.com/smangano/numlogic/commit/6402550). A stop is a
request for review. It establishes neither mathematical significance nor
priority. The decisions used for the [blind draw](blind.py) were already
complete. No group depended on the outcome of a proof attempt. One review
group had no eligible entries, so the packet contains 40 questions.

The private logs and sample key remain sealed pending review. The receipt
commits to the full summary, three compressed logs, public packet and
private key. The review packet is reproducible from the sealed checkpoint
with `python3 -B blind.py PRIVATE_RUN_DIR OUTPUT_MD` using fresh output
paths. The proof checker is a Python implementation of finite induction.
The experiment has no evolutionary arm.
