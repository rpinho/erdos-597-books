# Erdős 597: books, K4−e and C4

Status: Lean-checked. A second model from a different family (Kimi K3.1) rebuilt the argument, audited the Lean statement against the definition and searched for prior art. It found no gap and no earlier ZFC proof. No set theorist has read it yet. Baumgartner (1989) gives every finite target under MA(ℵ₁); I found no ZFC proof for these cases, but I could not read erdosproblems.com or the full text of Baumgartner and Komjáth, so "new" is not confirmed.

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
