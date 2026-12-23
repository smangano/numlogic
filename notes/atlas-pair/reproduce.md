# Reproducing the 13815 and 40374 retrieval test

Run the commands from the repository root in a full Git clone on a Unix-like system with Python 3.10 or later and tar. The [fixed protocol](protocol.md) specifies which readers received an index. The source tree predates both pilot reports.

## Check the saved run

```sh
python3 -B notes/atlas-pair/check.py
```

The checker extracts the original source and reads the two tools from [the 1494 pilot](https://github.com/smangano/numlogic/tree/f805171/tools), using local tool files only if their digests match. It checks the SHA256 of each tool and both generated supplements, repeats the logged queries and checks their output lengths, access to the index and the two retrieval limits. The logged character counts include trailing whitespace before terminal rendering. An operation is a file listing, search or line read. An explicit open means a distinct file read by line number. Searches have a cost but do not count as opening each file they touch.

The check compares the [13815](13815.txt) and [40374](40374.txt) previews with the regenerated text after stripping trailing blanks for display. The readers saw the exact untrimmed originals. The check cannot determine which lines a reader understood. Grading uses the saved answer sheets and source evidence. New answers and scores may vary.

If the clone lacks the source commit, fetch the history containing 40e86cf. For a shallow GitHub clone, `git fetch --unshallow origin` retrieves history. If the branch containing the original tools is missing, fetch it with `git fetch origin refs/pull/56/head`.

## Set up a fresh reader

Set `code` to 13815 or 40374. Use a new directory for every reader. Omit the last line for the archive-only condition. The [index generator](https://github.com/smangano/numlogic/blob/f805171/tools/atlas_index.py) accepts only a tree and a number. It has no access to the questions through the frozen source tree.

```sh
code=13815
reader=$(mktemp -d)
mkdir "$reader/source"
git archive 40e86cf49f902dbe0de6776f601df9f08ab65833 | tar -x -C "$reader/source"
git show f8051714f777d44cecfd1d83f9d9057ee98d4880:tools/atlas_reader.py > "$reader/read.py"
sed "s/CODE/$code/g" notes/atlas-pair/questions.txt > "$reader/questions.txt"
echo "$reader"
git show f8051714f777d44cecfd1d83f9d9057ee98d4880:tools/atlas_index.py | python3 -B - "$reader/source" "$code" > "$reader/INDEX.txt"
```

Use a fresh context without conversation history. Replace DIRECTORY with that reader's directory. For SUPPLEMENT use one of the following.

- Archive. No index supplement.
- Indexed. An automatically generated supplement INDEX.txt is available. Consult it with `read INDEX.txt 1 21` or `search 'regex' -p INDEX` as part of your search.

```text
Fresh documentation retrieval pilot. Work independently. No subagents, internet, new proofs or live workspace access. Your only directory is DIRECTORY. Use only functions.exec with tools.exec_command calling `python3 -B DIRECTORY/read.py ARGS` to see assigned materials. SUPPLEMENT Begin with `questions` for free. Up to 32 operations and 48000 returned characters total, 4000 per operation. ARGS can be `files 'path_regex'`, `search 'text_regex' -p 'optional_path_regex'` (case-insensitive Python regex, 260 characters per line, first matches), `read relative/path FIRST_LINE LAST_LINE` inclusive. Use `-n N` with any for a smaller character cap. Sequential calls may share a tool call. Stop when sufficient. Only other permitted operation is a single shell heredoc write of your final ten numbered, sourced answers into DIRECTORY/answers.txt using cat and a quoted delimiter. Aim for <=650 words. Include uncertainties. Do not access other files or talk to others. Return only a short confirmation that the answers are saved.
```

The grader receives anonymized sheets, the questions, the key section and the frozen source. Withhold the assignment table and access logs. A separate reader should never see the grade directory.
