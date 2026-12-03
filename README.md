# Nonogram solver

A nonogram solver in one file (`main.ts`, Node 22, no dependencies).

How it works:
1. **Line solving** — a forward/backward dynamic program over each row and column finds which cells
   must be filled or empty given the clue and the cells already known.
2. **Propagation** — rows and columns are re-solved from a queue until nothing changes.
3. **Probing** — every unknown cell is tried both ways; a value that leads to a contradiction is ruled
   out, and cells that come out the same in both tries are fixed.
4. **Search** — depth-first, branching on the cell whose two probes propagate the most.

Search is bounded by a counted work budget (never the clock), so every run gives the same answer.
Smallest puzzles go first; each may use half of the remaining budget, and unused budget flows to the
bigger ones. Every instance always gets a grid in the required format.

Run locally: `MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts`

License: MIT.
