# Generate a neighboring rule

Run this from `orbit-lab/` to compare the first pair in [demo.json](demo.json).

```sh
python3 -m orbitlab compare --generate configs/demo.json --index 0 --cutoff 16 --deadline 32
```

The edit at path `[1, 1, 0]` changes `((x + 4) + 7) & x` to
`((x ^ 4) + 7) & x`, where `^` means XOR. Both rules first fail at 4, a
fixed point. At 12 the parent drops to 4 and the child stays at 12. The
report includes both trees, the edit, the configuration and the zero-based
index. You can request any index directly.

## Configure the draw

Copy the demo and retain all fields. Use `orbit-lab.generator.v1` as the
format. All numbers must be unsigned integers at most `2^53 − 1`.

| Field | Meaning |
| --- | --- |
| `seed`, `edit_seed`, `observation_seed` | Independent streams for the parent tree, edit and optional sample of starts. |
| `max_depth` | Maximum operations per root-to-leaf path, from 0 to 10. |
| `literal_range`, `shift_range` | Inclusive `[minimum, maximum]` for ordinary constants and shift counts. Shift counts are capped at 65,536. |
| `weights` | Positive integer weights for enabled primitives. Omit a key to disable it. At least one of `x` and `literal` must remain. The operation keys are `add`, `and`, `or`, `xor`, `shl`, `shr` and `parity`. |
| `edits` | A nonempty list of distinct allowed changes. At least one must be possible. |

The generator draws tokens in proportion to their weights among the
choices available at that node. It reserves one path with room for an
editable site until it finds one. This guarantees a bounded draw and biases
the distribution of trees. Constants and shift counts are uniform within
their ranges. JSON key order has no effect.

The edit is uniform over all legal single substitutions in the original
tree. `operator` swaps among the enabled `add`, `and`, `or` and `xor` tokens.
`shift_direction` switches between enabled `shl` and `shr`. `shift_amount`
or `literal` changes the corresponding number by one within its range.
An edit can leave the computed function unchanged.

## Keep observations independent

The comparison command checks the whole seed range. Python callers can
also sample up to 65,536 distinct starts in `[2, cutoff)`. Sampling and
changing the observation seed leave the generated pair unchanged.

```python
from pathlib import Path
from orbitlab.generator import GeneratorConfig, generate_pair, sample_starts

config = GeneratorConfig.from_json(Path("configs/demo.json").read_text())
starts = sample_starts(config, cutoff=16, count=5, index=0)
parent, child = generate_pair(config, index=0)
```

Each draw uses a fresh Python `random.Random` keyed by format, purpose,
seed and index. Keep the original rule trees for exact replay across
runtime or generator changes. The [historical controls](../CONTROLS.md)
come from a separate generator.
