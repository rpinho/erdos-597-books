# Erdős 597: books, K4−e and C4

Status: Lean-checked, and known. The diamond (K4−e) and C4 cases follow in two lines from the ZFC relation ω₁² → (ω₁ω, 3, 3)² of Baumgartner and Hajnal (Contemp. Math. 65, 1987, 157–167; zbMATH Zbl 0635.03042; recorded in Komjáth, Bull. Symb. Logic 31 (2025), Problem 13 commentary): in a blue graph with no K4−e, blue triangles are edge-disjoint, so the blue edges split into two triangle-free colours. The book family B_m is a routine corollary of the neighbourhood theorem (4.3) in Erdős–Hajnal 1971 (p. 182): with no B_m, each blue neighbourhood is a union of m independent sets, so it has order type below ω₁ω, which is what (4.3) needs. So this is not a new mathematical result. What is here is a machine-checked Lean proof against the catalog statement. Three referees (two model families besides the author's) found no gap.

## Result

For every m ≥ 1, ω₁² → (ω₁·ω, B_m)², where B_m is the book graph K_{1,1,m} (an edge with m common neighbours). So in every red/blue colouring of the pairs of ω₁², there is a red clique of order type ω₁·ω or a blue copy of B_m (a subgraph, not necessarily induced).

- m = 1 is the triangle, the Erdős–Hajnal theorem (1971).
- m = 2 is K4 minus an edge.
- C4 is a subgraph of K4−e, so ω₁² → (ω₁·ω, C4)² follows. Likewise K_{2,m} ⊆ B_m (by subgraph monotonicity, only C4 is stated in Lean).

Erdős problem 597 (finite case) asks this for every finite K4-free G. The known result was the triangle; White and Claude (July 2026, unreviewed) cover block graphs and call C4 and K4−e the first open cases. This does not settle the finite case.

## Idea

The Erdős–Hajnal proof uses triangle-freeness in two places, and both only need "every blue neighbourhood is independent". If blue has no B_m, every neighbourhood has maximum degree < m, so it splits into m independent classes (greedy colouring along the well order). Then in the row step one class is uncountable, and in the "many rows" step the pigeonhole over m classes gives one class that is uncountable in infinitely many rows. The rest of the argument is unchanged.

## Lean

`Diamond597.lean` imports the formal-conjectures statement file for 597 and uses its own definition `Erdos597.OrdinalGraphRamsey`. It proves `diamond_rel`, `c4_rel` and `book_rel`. `#print axioms` shows only propext, Classical.choice and Quot.sound. It compiles against formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean v4.33.1). The Erdős–Hajnal part is adapted from the proof filed on Left to Solve.

To check: put the file in a formal-conjectures checkout at that commit, build `FormalConjectures.ErdosProblems.«597»`, then `lake env lean Diamond597.lean`.

Ricardo Pinho (rpinho). Proof and Lean written with Claude; refereed as above.
