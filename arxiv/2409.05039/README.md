# Distant Digraph Domination (`arXiv:2409.05039v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of:

> **Tung Nguyen, Alex Scott, and Paul Seymour**, *"Distant digraph domination"* (`arXiv:2409.05039v1`, August 2024; arXiv submitted 2024-09-08).

Exported via `Papers/arxiv_2409_05039.lean` (`Papers.arxiv_2409_05039`) on top of Layer 3 reusable digraph kernel infrastructure in `PaperLib.Combinatorics.Digraph.Kernel`.

## Formalization Notes

The notes below record two mathematical misprints in the source preprint, together with compiling standard Lean axioms disproofs of the literal printed statements and sharp amended theorems.

---

### Note 1 — Tournament-Set Misprint $w \in V(T) \setminus \{v\}$ in Section 2, Theorem 2.2

1. **Exact source location**:
   Section 2, Theorem 2.2:
   > Let $(S,T)$ be a split of an oriented graph $G$, and let $v \in V(T)$. Suppose there is no strong $2$-kernel containing $v$. Then there exists $w \in V(T) \setminus \{v\}$ such that $w$ is adjacent to $v$ and every in-neighbour of $w$ is an in-neighbour of $v$; and either $w \in S$ and $w$ is a problem for $v$, or $w \in T$.

2. **Mathematical counterexample**:
   The statement prints $w \in V(T) \setminus \{v\}$ despite immediately continuing *"and either $w \in S$ and $w$ is a problem for $v$, or $w \in T$"* (where $S \cap T = \emptyset$), and despite the proof explicitly writing *"there exists $w \in V(G) \setminus \{v\}$"*.
   Reading $w \in V(T) \setminus \{v\}$ literally makes the existential claim false even on a globally sourceless split digraph: let $G$ be the oriented split digraph on $\mathrm{Fin}\ 4$ with $S = \{2, 3\}$, $T = \{0, 1\}$, and directed arcs
   $$1 \to 0, \quad 0 \to 3, \quad 3 \to 1, \quad 1 \to 2, \quad 2 \to 0.$$
   Every vertex of $G$ has positive in-degree (no sources anywhere in $G$). For $v = 0 \in T$, vertex $2 \in S$ is a split problem for $0$ ($2 \to 0$, $0$ only reaches $\{0, 3, 1\}$ in $\le 2$ steps, and $0$ has no non-neighbors in $S$ since $2 \to 0$ and $0 \to 3$), so $0$ belongs to no $2$-kernel and hence to no strong $2$-kernel of $G$. Yet $T \setminus \{0\} = \{1\}$, and $3 \in N^-_G(1) \setminus N^-_G(0)$ since $3 \to 1$ while $0 \to 3$.

3. **Lean 4 counterexample and formalization**:
   - Carrier: `Papers.arxiv_2409_05039.goodvertCounterexampleDigraph` (`Papers/arxiv_2409_05039/SplitPrelim.lean`)
   - Disproof theorem: `Papers.arxiv_2409_05039.erratum_goodvert_not_exists_mem_tournament` (`Papers/arxiv_2409_05039/SplitPrelim.lean`), certifying split structure, $S \ne \emptyset$, global sourcelessness, $0 \in T$, nonexistence of any $2$-kernel or strong $2$-kernel containing $0$, and $\neg \exists w \in T \setminus \{0\},\ G.\mathrm{Adj}\ w\ 0 \wedge N^-_G(w) \subseteq N^-_G(0)$.

4. **Sharp amended theorem**:
   Replacing $w \in V(T) \setminus \{v\}$ by $w \in V(G) \setminus \{v\}$ ($w \ne v$) yields `Papers.arxiv_2409_05039.IsSplit.exists_adj_inNeighborSet_subset_of_not_isStrongTwoKernel` (`Papers/arxiv_2409_05039/SplitPrelim.lean`), proved unconditionally on arbitrary vertex types `V : Type*` and used directly in Theorem 2.3 and Step (3) of Theorem 2.4.

---

### Note 2 — Omitted Sourcelessness and Open Out-Neighborhood $N^+_G(K)$ in Section 3, Conjecture 3.5

1. **Exact source location**:
   Section 3, Conjecture 3.5:
   > There is a natural refinement of the conjectures 1.1 and 1.3, equivalent to 1.1 and implying 1.3, that:
   > **Conjecture:** In every digraph $G$, and for every map $f : V(G) \to \mathbb{Z}_+$ there is a $2$-kernel $K$ such that $|K| + f(V(G))/2 \le |G|/2 + f(N^+_G(K))$.
   > To deduce this from 1.1, add $f(v)$ out-leaves to each vertex $v$. It implies 1.1 by taking $f(v) = 0$ for all $v$, and it implies 1.3 by scaling $f$ to be very large.

2. **Mathematical counterexamples**:
   Two distinct omissions/misprints render the printed inequality false under standard Lean axioms and break the claimed equivalence with Conjecture 1.1:
   - **Omitted sourcelessness**: Setting $f \equiv 0$ gives $|K| \le |G|/2$, which requires $G$ to have no source (just as in Conjecture 1.1). On the $1$-vertex loopless digraph $G = \bot$ on $\mathrm{Fin}\ 1$ with $f \equiv 0$, vertex $0$ is a source, forcing $K = \{0\}$ and $|K| + 0 = 1 > 1/2 + 0$.
   - **Open $N^+_G(K)$ instead of closed $N^+_G[K]$**: Section 3 defines closed $N^+_G[X]$ immediately after Conjecture 1.3, and in the authors' out-leaf blowup (adding $f(v)$ out-leaves from each vertex $v$), every $v \in K$ already $1$-covers its own $f(v)$ out-leaves, so the out-leaves forced into the blowup $2$-kernel are those attached to $V(G) \setminus N^+_G[K]$ (giving $f(N^+_G[K])$, not $f(N^+_G(K))$). With open $N^+_G(K)$, even on the sourceless directed $3$-cycle `Digraph.cycleFinThree` with $f \equiv 4$, every $2$-kernel is a singleton $K = \{v\}$ with $N^+_G(K) = \{v + 1\}$, so
     $$|K| + \frac{f(V(G))}{2} = 1 + 6 = 7 > \frac{3}{2} + 4 = \frac{|G|}{2} + f(N^+_G(K)).$$

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2409_05039.erratum_mixedconj_source_counterexample` (`Papers/arxiv_2409_05039/LargeKernels.lean`), giving a counterexample to the unguarded statement without sourcelessness on `⊥ : Digraph (Fin 1)` with $f \equiv 0$ (both for `closedOutImage` and `outImage`).
   - `Papers.arxiv_2409_05039.erratum_mixedconj_open_outImage_counterexample` (`Papers/arxiv_2409_05039/LargeKernels.lean`), giving a counterexample to open `outImage` on the sourceless loopless digraph `Digraph.cycleFinThree` with $f \equiv 4$.

4. **Sharp amended statement and equivalence theorems**:
   Restoring sourcelessness (`∀ v, ¬ D.IsSource v`) and closed out-images (`D.closedOutImage K`) defines `Papers.arxiv_2409_05039.MixedQuasiKernelConjecture` (`Papers/arxiv_2409_05039/LargeKernels.lean`), for which both claimed reductions (under standard Lean axioms) hold unconditionally:
   - `Papers.arxiv_2409_05039.mixedQuasiKernelConjecture_iff_smallQuasiKernelConjecture` (`MixedQuasiKernelConjecture ↔ SmallQuasiKernelConjecture`), and
   - `Papers.arxiv_2409_05039.MixedQuasiKernelConjecture.weightedLargeQuasiKernelConjecture` / `Papers.arxiv_2409_05039.MixedQuasiKernelConjecture.largeClosedQuasiKernelConjecture`.

## Source & Attribution

- **Title**: *Distant digraph domination*
- **Author(s)**: Tung Nguyen, Alex Scott, Paul Seymour
- **Copyright**: Copyright © 2024 Tung Nguyen, Alex Scott, Paul Seymour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05039v1 (`arXiv:2409.05039v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open conjectures modeled strictly as `Prop` predicates**:
  - `Digraph.SmallQuasiKernelConjecture` (Section 1, 1.1, Erdős–Székely 1976), `Digraph.LargeClosedQuasiKernelConjecture` (Section 1, 1.3, Spiro 2024), `Digraph.WeightedLargeQuasiKernelConjecture` (Section 3, 3.1, Spiro 2024), and `Digraph.SpiroStrongKernelConjecture` / `Digraph.SpiroStrongKernelConjectureAt` (Section 1, 1.4, Spiro 2024) are defined in `PaperLib.Combinatorics.Digraph.Kernel`.
  - `Papers.arxiv_2409_05039.MixedQuasiKernelConjecture` (Section 3, 3.5, originated in Section 3 of this paper) is defined as a `Prop` in `Papers/arxiv_2409_05039/LargeKernels.lean`, with its equivalence `Papers.arxiv_2409_05039.mixedQuasiKernelConjecture_iff_smallQuasiKernelConjecture` and conditional implications proved under standard Lean axioms.
  - None of the paper's main proved theorems (1.2, 2.1/2.4, 3.2, 3.4, 4.1, 1.6/4.2, 1.5/4.3) assume any open conjecture.

## Module Architecture

| Module | Role |
|:--- |:--- |
| `PaperLib/Combinatorics/Digraph/Kernel.lean` | Layer 3 foundations: `IsStableSet`, `closedOutNeighborhood`, `closedOutImage`, `StepCovers`, `IsStepKernel`, von Neumann–Morgenstern (`IsAcyclic.existsUnique_isStepKernel_one`, `acyclicKernel`), Chvátal–Lovász (`IsLoopless.exists_isStepKernel_two`), spanning arborescences (`IsStronglyConnected.exists_isRootedTree_le`), and canonical open-conjecture `Prop` definitions + reductions (under standard Lean axioms) (`smallQuasiKernelConjecture_iff_isOriented`, `SmallQuasiKernelConjecture.weightedLargeQuasiKernelConjecture`). |
| `Papers/arxiv_2409_05039/SplitPrelim.lean` | Section 2 preliminaries: `IsSplit`, `IsSplitDigraph`, `IsStrongTwoKernel`, `IsSplitProblem`, `IsPureUp`, repaired good-vertex existence (Section 2, 2.2) + Note 1 counterexample, non-vacuous contraction lifting & minimal-counterexample non-domination (Section 2, 2.3), and $S = \emptyset$ sharpness. |
| `Papers/arxiv_2409_05039/SplitMain.lean` | Section 2 main proofs: full fiber/score/auxiliary-graph $H$ proof of Section 2, 2.1 / 2.4 (`IsSplit.exists_isStepKernel_two_ncard_le_half`), deduction of Section 1, 1.2 (`IsSplitDigraph.exists_isStepKernel_two_ncard_le_half`), sourcelessness sharpness, and `Fin 6` joint non-vacuity witness. |
| `Papers/arxiv_2409_05039/LargeKernels.lean` | Section 3: `IsBreak`, `AdmitsBreak`, `nonNeighborSet`, inductive proof of Section 3, 3.4 (`IsBreak.exists_special_isStepKernel_two_half_le_weight`), Section 3, 3.2 (`AdmitsBreak.exists_isStepKernel_two_half_le_weight`), split-digraph & $|S| \le 2$ corollaries, Note 2 counterexamples, `MixedQuasiKernelConjecture` equivalence, and `Fin 5` non-split break witness. |
| `Papers/arxiv_2409_05039/ArborescenceKernels.lean` | Section 4: Section 4, 4.1 (`IsAcyclic.exists_stepCovers_univ_ncard_le`), Section 1, 1.6 / Section 4, 4.2 (`IsAcyclic.exists_isStepKernel_ncard_le`), Figure 1 tightness family `acyclicKernelTightDigraph`, Section 1, 1.5 / Section 4, 4.3 (`exists_isStepKernel_ncard_le_of_isRootedTree_le`), strongly connected corollaries, and `cycleFinThree` witness. |
| `Papers/arxiv_2409_05039.lean` | Top-level umbrella re-exporting all submodules of `Papers.arxiv_2409_05039`. |

## Source-to-Lean Correspondence

| Source item | Lean declaration(s) |
|:--- |:--- |
| Section 1, 1.1 (Small quasi-kernel conjecture) & oriented reduction | `Digraph.SmallQuasiKernelConjecture`, `Digraph.smallQuasiKernelConjecture_iff_isOriented` |
| Section 1, 1.2 (Split digraph 2-kernels) | `Papers.arxiv_2409_05039.IsSplitDigraph.exists_isStepKernel_two_ncard_le_half`, `Papers.arxiv_2409_05039.IsSplitDigraph.exists_isStepKernel_two_two_mul_ncard_le` |
| Section 1, 1.3 (Large quasi-kernel conjecture) & Section 3, 3.1 (Weighted large quasi-kernel conjecture) | `Digraph.LargeClosedQuasiKernelConjecture`, `Digraph.WeightedLargeQuasiKernelConjecture` |
| Spiro's out-leaf blowup reductions (1.1 $\implies$ 3.1 $\implies$ 1.3) | `Digraph.SmallQuasiKernelConjecture.weightedLargeQuasiKernelConjecture`, `Digraph.WeightedLargeQuasiKernelConjecture.largeClosedQuasiKernelConjecture`, `Digraph.SmallQuasiKernelConjecture.largeClosedQuasiKernelConjecture` |
| Section 1, 1.4 (Spiro strong $k$-kernel conjecture) & spanning arborescences | `Digraph.SpiroStrongKernelConjectureAt`, `Digraph.SpiroStrongKernelConjecture`, `Digraph.IsStronglyConnected.exists_isRootedTree_le` |
| Section 1, 1.5 & Section 4, 4.3 (Arborescence $k$-kernels) | `Papers.arxiv_2409_05039.exists_isStepKernel_ncard_le_of_isRootedTree_le`, `Papers.arxiv_2409_05039.IsStronglyConnected.exists_isStepKernel_ncard_le_of_one_lt_card`, `Papers.arxiv_2409_05039.IsStronglyConnected.exists_isStepKernel_ncard_le_div_add_one` |
| Section 1, 1.6 & Section 4, 4.2 (Unique-source acyclic $k$-kernels) | `Papers.arxiv_2409_05039.IsAcyclic.exists_isStepKernel_ncard_le` |
| Figure 1 tightness family | `Papers.arxiv_2409_05039.acyclicKernelTightDigraph`, `Papers.arxiv_2409_05039.le_ncard_of_isStepKernel_acyclicKernelTightDigraph`, `Papers.arxiv_2409_05039.exists_isStepKernel_acyclicKernelTightDigraph_ncard_eq` |
| Section 2, 2.1 & 2.4 (Split 2-kernels with nonempty sourceless $S$) | `Papers.arxiv_2409_05039.IsSplit.exists_isStepKernel_two_ncard_le_half`, `Papers.arxiv_2409_05039.IsSplit.exists_isStepKernel_two_two_mul_ncard_le` |
| Section 2, 2.2 (Good-vertex existence; repaired per Note 1) | `Papers.arxiv_2409_05039.IsSplit.exists_adj_inNeighborSet_subset_of_not_isStrongTwoKernel`, `Papers.arxiv_2409_05039.erratum_goodvert_not_exists_mem_tournament` |
| Section 2, 2.3 (Non-domination in smallest counterexample) | `Papers.arxiv_2409_05039.IsSplit.exists_contracted_split_lifting_twoKernel`, `Papers.arxiv_2409_05039.IsSmallestSplitCounterexample.not_isSplitProblem` |
| Section 3, 3.3 (Von Neumann–Morgenstern theorem) | `Digraph.IsAcyclic.existsUnique_isStepKernel_one` |
| Section 3, 3.2 (Break large 2-kernels), split & $|S| \le 2$ corollaries | `Papers.arxiv_2409_05039.AdmitsBreak.exists_isStepKernel_two_half_le_weight`, `Papers.arxiv_2409_05039.AdmitsBreak.exists_isStepKernel_two_half_le_ncard_closedOutImage`, `Papers.arxiv_2409_05039.IsSplitDigraph.exists_isStepKernel_two_half_le_weight`, `Papers.arxiv_2409_05039.IsSplitDigraph.exists_isStepKernel_two_half_le_ncard_closedOutImage`, `Papers.arxiv_2409_05039.exists_isStepKernel_two_half_le_weight_of_ncard_le_two` |
| Section 3, 3.4 (Strengthened special 2-kernel theorem) | `Papers.arxiv_2409_05039.IsBreak.exists_special_isStepKernel_two_half_le_weight`, `Papers.arxiv_2409_05039.IsBreak.exists_isStepKernel_two_half_le_weight_existsUnique` |
| Section 3, 3.5 (Mixed quasi-kernel conjecture & reductions; repaired per Note 2) | `Papers.arxiv_2409_05039.MixedQuasiKernelConjecture`, `Papers.arxiv_2409_05039.mixedQuasiKernelConjecture_iff_smallQuasiKernelConjecture`, `Papers.arxiv_2409_05039.MixedQuasiKernelConjecture.weightedLargeQuasiKernelConjecture`, `Papers.arxiv_2409_05039.MixedQuasiKernelConjecture.largeClosedQuasiKernelConjecture`, `Papers.arxiv_2409_05039.erratum_mixedconj_source_counterexample`, `Papers.arxiv_2409_05039.erratum_mixedconj_open_outImage_counterexample` |
| Section 4, 4.1 (Unique-source acyclic $k$-covering) | `Papers.arxiv_2409_05039.IsAcyclic.exists_stepCovers_univ_ncard_le` |
