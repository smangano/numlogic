# M04 · Save, resume and reproduce a run

[Roadmap](../ROADMAP.md) · Requires [M03](M03-pairs.md)

**User story.** If a calculation stops overnight, I can resume it. If a result looks surprising, someone else can replay the exact case from the repository.

Add a local SQLite store with a schema version and portable JSON export. Save a manifest with code revision, interpreter version, grammar and evaluator versions, configuration, random stream states, budgets and seed ranges. Store ordered proposal positions, rejection counts, pair identities, edit ancestry, events and witnesses. Keep large integers exact across SQL and JSON. Retain enough information to reconstruct traces without storing every state of every run.

Commit completed batches and their restart positions atomically. Record explicit run status. Reject incompatible resumes with a clear reason. Keep local databases, temporary files and large reports out of Git. Commit tiny examples and expected summaries.

## Acceptance

- [ ] Run a small fixed batch uninterrupted, interrupt a second copy partway through, then resume it. Compare proposal order, identities, witnesses, answers and aggregate counts. Exclude only documented timing and host fields.
- [ ] Resume a completed run without creating duplicate records. Change a grammar weight or deadline and confirm that it cannot silently continue the old run.
- [ ] Export one pair and replay it in an empty directory with no database. Include a state larger than 64 bits. The replay agrees exactly.
- [ ] Show how to inspect a failed or incomplete run and recover its last committed batch.
- [ ] Open an exported pair in the Wolfram Notebook without a database connection. Preserve tick zero, exact states and event provenance. Use the same trace format as M01 inside the versioned run export.

**Stop here.** Single-process local execution is sufficient. Provide the manifest and export contract for [M05](M05-baseline.md).
