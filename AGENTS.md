# k3-spherical-twists

A Macaulay2 package, a batch scheduler and Lean proofs for spherical twists on K3 surfaces, with the data of the batches that were run. [README.md](README.md) is the overview and [GUIDE.md](GUIDE.md) the full reference.

## Layout

GUIDE.md's "Layout" section says what each path holds. The root holds three folders, and `.github/check_root.py` keeps it to them and the files it lists:

| Folder | Holds |
| --- | --- |
| `src/` | `macaulay2/` (the `K3Twists` package), `batch/` (the scheduler, one folder per part), `lean/` (a Lake project whose library mirrors Mathlib's folders) |
| `tests/` | `batch/` (mirrors `src/batch/`), `macaulay2/` (runs the package's tests), `test_examples.py`, `test_docs.py` |
| `data/` | `batches/`, `records/`, `claims/`, `examples/` |

Each new file goes in one of these places:

| New file | Place |
| --- | --- |
| Macaulay2 code | the folder of `src/macaulay2/K3Twists/` for its part (`geometry/`, `numerical/`, `sheaves/`, `derived/`, `observations/`, `artifacts/`, `tasks/`), with its tests in that package's `tests/` |
| Scheduler code | the part of `src/batch/` whose `__init__.py` names the job, with its test in the same part under `tests/batch/`. A new part needs a layer in `.github/check_boxes.py` |
| Lean | `src/lean/`, at the path its subject has in Mathlib |
| A batch file | `data/batches/` |
| A record | `data/records/`, copied from a finished run by `python3 -m batch.claims` |
| An example for readers | `data/examples/`, which `tests/test_examples.py` runs |

A new root entry needs the owner's agreement and its reason beside it in `.github/check_root.py`.
