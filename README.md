# nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Nr1414-dev/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Nr1414-dev/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic Node 22 nonogram solver for the make.fun
nonogram-solver-01-run-20261202 bounty: one program answers all 10 puzzles
of a set in a single run of at most 60 seconds. No network, no wall clock,
no randomness, no files outside the repository.

## Method (v3)

- **Line solving** — exact row/column propagation, iterated to a fixed point.
- **Full probing** — every unknown cell is tried both ways; a contradiction
  fixes the cell, agreement on both branches fixes it too.
- **Bounded DFS** — backtracking search over the remaining unknowns with a
  fixed node budget, so the run is deterministic and wall-bounded by work,
  not by the clock.

## Practice-set result (kit practice set, independent checker)

- **6/10 solved — 600,000 / 1,000,000** (house baseline line-guess 1.0.0: 2/10, 200,000)
- Wall time: ~11.7 s for the whole set (limit 60 s)
- Determinism: 3 executions byte-identical

## Run

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row). Falls back to
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` when set.
