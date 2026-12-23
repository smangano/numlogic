# Reproducing the retrieval setup

From the repository root, with Python 3.10 or newer and Git, make a new directory for each reader. Use a different directory for each invocation of the setup. The benchmark uses the source snapshot before the pilot discussion. Using the current checkout would expose the scoring key.

```sh
reader=$(mktemp -d)
mkdir "$reader/source"
git archive 40e86cf49f902dbe0de6776f601df9f08ab65833 | tar -x -C "$reader/source"
cp tools/atlas_reader.py "$reader/read.py"
cp notes/atlas-1494/questions.txt "$reader/"
echo "$reader"
```

For an indexed reader only, add the following before starting.

```sh
python3 -B tools/atlas_index.py "$reader/source" 1494 > "$reader/INDEX.txt"
```

Use a fresh context for each reader. Replace DIRECTORY below with the absolute path. Replace SUPPLEMENT with the applicable sentence from the list.

- A. No index supplement.
- B. An automatically generated supplement `INDEX.txt` is available. Consult it with `read INDEX.txt 1 21` or `search 'regex' -p INDEX` as part of your search.

```text
You are a fresh reader in a documentation retrieval pilot. Work independently, no subagents, internet, new proofs, or live workspace access. Use ONLY functions.exec with tools.exec_command to invoke `python3 -B DIRECTORY/read.py ARGS` to see your assigned frozen materials. Use no other commands and do not read other paths. SUPPLEMENT Start with ARGS `questions` for free. Then up to 32 operations, 48000 characters total, 4000 per operation (budget shown automatically). ARGS can be `files 'path_regex'`, `search 'text_regex' -p 'optional_path_regex'` (case insensitive Python regex, up to 260 characters per matching line, first hits), `read relative/path FIRST_LINE LAST_LINE` (inclusive). You can use `-n N` with any to limit characters. You can do multiple sequential invocations in one tool call. Work efficiently, stop as soon as you have enough evidence, report only your ten ordered answers with original file paths and lines, noting any uncertainties. Aim for at most 650 words. Do not contact others or make changes.
```

The tool writes `reads.jsonl` alongside the reader. Use sequential calls within a reader. The path is not a security boundary. The transcript of questions and the remaining-budget footer are free. The character counter measures the text allowance including any trailing whitespace before terminal rendering. A failed query still uses an operation. Directory listings and searches have a cost but are excluded from the count of distinct files explicitly opened. Raw text search uses Python regular expressions on nonbinary files, in sorted relative-path order with the optional supplement last.

## Index scope

The generator takes a tree and a numeric code. It reads titles and line numbers from Markdown notes, extracts direct references, theorem names and imports from Lean files, suggests possible runners by source mentions, and lists machine references in Python. It points to dated board entries by code or through a script basename. It marks indirect candidates with `via`. A script can mention a machine for reasons unrelated to the entry. The census section flags files not imported by another matching census as tips, with counts taken from their statements. It does not compile them, establish logical recency or infer whether a particular proof succeeded. Readers must consult the original evidence.

## Check the saved logs without another reader

After extracting the archive above, run

```sh
python3 -B notes/atlas-1494/check_logs.py "$reader/source"
```

This regenerates the exact index, checks its SHA256 against the supplement used in both runs, and checks the [preview](INDEX.txt) with end-of-line blanks removed. It repeats the 112 retrievals, checks each returned length and reports the totals. It does not judge answers or prove which passages a reader understood. The search budget and snapshot are reproducible. Reader behavior and grades may vary on a rerun.
