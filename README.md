# mkfn-nonogram

[![bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/aditisstillalive/mkfn-nonogram/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/aditisstillalive/mkfn-nonogram/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Nonogram solver for make.fun. RRR (divide and concur, line projections by DP) solves most puzzles; a CDCL SAT solver
over a line-automaton CNF backs up the smaller ones. Work is counted, not timed, so runs are deterministic. `node main.ts` reads `/input`, writes
`/output`.
