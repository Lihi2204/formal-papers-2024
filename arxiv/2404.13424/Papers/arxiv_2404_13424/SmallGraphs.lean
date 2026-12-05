module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Ashofteh, Moharram N. Iradmusa,
   "Derangement Representation of Graphs", arXiv:2404.13424, https://arxiv.org/abs/2404.13424v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2404_13424.CyclePathBounds
public import Papers.arxiv_2404_13424.Defs
public import Papers.arxiv_2404_13424.GeneralBounds
public import Papers.arxiv_2404_13424.PathsCyclesCliques
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Small-Order Derangement Representations, Computational Benchmarks, and Open Problems

This module formalizes the small-order derangement representation benchmarks, computational tables,
counterexamples and exact repaired values, order-six nearly complete graph witnesses, small-order
Cayley non-embeddability classifications, the order upper-bound conjecture, and upward derangement
representability results from `arXiv:2404.13424v1` under standard Lean axioms.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2404_13424`:

* **Fork graph**:
  `forkGraph`, `forkGraph_def`, `forkGraph_adj`, `instDecidableRelForkGraph`, `forkMatrix`,
  `isDerangementMatrix_forkMatrix`, `derangementRepNum_forkGraph`, `fig2PrintedMatrix`,
  `not_isDerangementMatrix_forkGraph_fig2PrintedMatrix`.
* **Small cycle benchmarks and counterexamples**:
  `derangementRepNum_cycleGraph_three`, `four_le_derangementRepNum_cycleGraph`,
  `derangementRepNum_cycleGraph_five`, `derangementRepNum_cycleGraph_six`, `c8Matrix`,
  `isDerangementMatrix_c8Matrix`, `derangementRepNum_cycleGraph_eight`,
  `derangementRepNum_cycleGraph_eight_ne_five`,
  `five_le_derangementRepNum_cycleGraph_of_fourteen_le`, `c13Matrix`,
  `isDerangementMatrix_c13Matrix`, `derangementRepNum_cycleGraph_thirteen_le`,
  `derangementRepNum_cycleGraph_thirteen`, `derangementRepNum_cycleGraph_thirteen_ne_six`,
  `c14Matrix`, `isDerangementMatrix_c14Matrix`, `derangementRepNum_cycleGraph_fourteen`,
  `c16Matrix`, `isDerangementMatrix_c16Matrix`, `derangementRepNum_cycleGraph_sixteen`.
* **Small path benchmarks and counterexamples**:
  `pathGraphEmbedding`, `derangementRepNum_pathGraph_two`, `p8Matrix`,
  `isDerangementMatrix_p8Matrix`, `derangementRepNum_pathGraph_eq_four`,
  `five_le_derangementRepNum_pathGraph_of_thirteen_le`, `p15Matrix`,
  `isDerangementMatrix_p15Matrix`, `derangementRepNum_pathGraph_eq_five_of_thirteen_le`,
  `derangementRepNum_pathGraph_fifteen`, `derangementRepNum_pathGraph_fifteen_ne_six`.
* **Complete bipartite graph benchmarks and counterexamples**:
  `completeBipartiteGraphEmbedding`, `derangementRepNum_completeBipartiteGraph_comm`,
  `derangementRepNum_completeBipartiteGraph_one_one`,
  `derangementRepNum_completeBipartiteGraph_eq_four`,
  `isDerangementRepresentable_completeBipartiteGraph_five`,
  `five_le_derangementRepNum_completeBipartiteGraph`,
  `derangementRepNum_completeBipartiteGraph_eq_five_of_four_le`,
  `derangementRepNum_completeBipartiteGraph_eq_five`,
  `derangementRepNum_completeBipartiteGraph_three_nine`,
  `derangementRepNum_completeBipartiteGraph_three_nine_ne_six`,
  `derangementRepNum_completeBipartiteGraph_four_nine`,
  `derangementRepNum_completeBipartiteGraph_four_nine_ne_six`,
  `isDerangementRepresentable_completeBipartiteGraph_six`,
  `derangementRepNum_completeBipartiteGraph_le_six`,
  `derangementRepNum_completeBipartiteGraph_ne_seven`.
* **Order-six representations**:
  `fig3K6MinusK3Matrix`, `isDerangementMatrix_fig3K6MinusK3Matrix`, `fig3K6Minus2K2Matrix`,
  `isDerangementMatrix_fig3K6Minus2K2Matrix`, `fig3K6MinusK2Matrix`,
  `isDerangementMatrix_fig3K6MinusK2Matrix`.
* **Exceptional family `\mathcal{F}`, small-order classifications, and open problems**:
  `IsExceptionalOrderGraph`, `isExceptionalOrderGraph_def`, `isExceptionalOrderGraph_iff`,
  `IsExceptionalOrderGraph.congr`, `card_lt_derangementRepNum_of_isExceptionalOrderGraph`,
  `isDerangementRepresentable_one_of_card_eq_one`, `not_isDerangementRepresentable_two_iff`,
  `not_isDerangementRepresentable_three_iff`, `isDerangementRepresentable_four_of_card_eq_four`,
  `DerangementRepOrderConjecture`, `derangementRepOrderConjecture_def`,
  `derangementRepOrderConjecture_iff`, `derangementRepOrderConjecture_iff_forall_fintype`,
  `derangementRepNum_le_card_of_card_le_four`, `IsUpwardDerangementRepresentable`,
  `isUpwardDerangementRepresentable_def`, `isUpwardDerangementRepresentable_iff`,
  `IsUpwardDerangementRepresentable.congr`, `isDerangementMatrix_top_of_isLatinRectangle`,
  `isDerangementRepresentable_top_of_isLatinRectangle`, `isDerangementRepresentable_top_of_card_le`,
  `isUpwardDerangementRepresentable_top`, `isUpwardDerangementRepresentable_bot`.

## Source correspondence

* `arXiv:2404.13424v1`, Section 4, Figure 2:
  `forkGraph`, `forkMatrix`, `isDerangementMatrix_forkMatrix`, `derangementRepNum_forkGraph`,
  `fig2PrintedMatrix`, `not_isDerangementMatrix_forkGraph_fig2PrintedMatrix`.
* `arXiv:2404.13424v1`, Section 4, Table 1 (`\mathrm{drn}(C_n)` for `3 ≤ n ≤ 20`):
  `derangementRepNum_cycleGraph_three`, `derangementRepNum_cycleGraph_five`,
  `derangementRepNum_cycleGraph_six`, `c8Matrix`, `derangementRepNum_cycleGraph_eight`,
  `c13Matrix`, `derangementRepNum_cycleGraph_thirteen`, `c14Matrix`,
  `derangementRepNum_cycleGraph_fourteen`, `c16Matrix`, `derangementRepNum_cycleGraph_sixteen`.
* `arXiv:2404.13424v1`, Section 4, Table 2 (`\mathrm{drn}(P_n)` for `2 ≤ n ≤ 29`):
  `derangementRepNum_pathGraph_two`, `p8Matrix`, `derangementRepNum_pathGraph_eq_four`,
  `p15Matrix`, `derangementRepNum_pathGraph_eq_five_of_thirteen_le`,
  `derangementRepNum_pathGraph_fifteen`.
* `arXiv:2404.13424v1`, Section 4, Table 3 (`\mathrm{drn}(K_{r,s})` for `r, s ∈ [10]`):
  `derangementRepNum_completeBipartiteGraph_one_one`,
  `derangementRepNum_completeBipartiteGraph_eq_four`,
  `isDerangementRepresentable_completeBipartiteGraph_five`,
  `derangementRepNum_completeBipartiteGraph_eq_five_of_four_le`,
  `derangementRepNum_completeBipartiteGraph_eq_five`,
  `isDerangementRepresentable_completeBipartiteGraph_six`,
  `derangementRepNum_completeBipartiteGraph_le_six`.
* `arXiv:2404.13424v1`, Section 4, Table 4 (`\mathrm{Cay}^{\mathrm{not}}(i)` for `i ∈ {1..4}`):
  `isDerangementRepresentable_one_of_card_eq_one`, `not_isDerangementRepresentable_two_iff`,
  `not_isDerangementRepresentable_three_iff`, `isDerangementRepresentable_four_of_card_eq_four`.
* `arXiv:2404.13424v1`, Section 4, Figure 3:
  `fig3K6MinusK3Matrix`, `isDerangementMatrix_fig3K6MinusK3Matrix`,
  `fig3K6Minus2K2Matrix`, `isDerangementMatrix_fig3K6Minus2K2Matrix`,
  `fig3K6MinusK2Matrix`, `isDerangementMatrix_fig3K6MinusK2Matrix`.
* `arXiv:2404.13424v1`, Section 5, Conjecture 27 and Problem 28:
  `IsExceptionalOrderGraph`, `card_lt_derangementRepNum_of_isExceptionalOrderGraph`,
  `DerangementRepOrderConjecture`, `derangementRepNum_le_card_of_card_le_four`,
  `IsUpwardDerangementRepresentable`, `isDerangementRepresentable_top_of_isLatinRectangle`,
  `isUpwardDerangementRepresentable_top`, `isUpwardDerangementRepresentable_bot`.

## Formalization Notes

* In `arXiv:2404.13424v1`, Section 4, Figure 2 (, lines 765--785), the displayed
  `1`-indexed vertex labels `(1, 2, 4, 3)`, `(3, 1, 2, 4)`, `(2, 4, 3, 1)`, `(1, 4, 2, 3)`,
  `(1, 2, 3, 4)` assign symbol `4` in column `2` to both adjacent vertices `(2, 4, 3, 1)` and
  `(1, 4, 2, 3)` while assigning columnwise disjoint permutations to the non-adjacent pair
  `(1, 2, 4, 3)` and `(2, 4, 3, 1)` (`not_isDerangementMatrix_forkGraph_fig2PrintedMatrix`). The
  array `forkMatrix` gives a valid derangement `4`-representation confirming
  `\mathrm{drn}(\text{fork}) = 4` (`derangementRepNum_forkGraph`).
* In `arXiv:2404.13424v1`, Section 4, Table 1 (lines 794--795), line 794 reports
  `\mathrm{drn}(C_8) = 5` and line 795 reports `\mathrm{drn}(C_n) = 6` for `13 ≤ n ≤ 20`. The
  explicit arrays `c8Matrix` (in `S_4`) and `c13Matrix`, `c14Matrix`, `c16Matrix` (in `S_5`) show
  instead that `\mathrm{drn}(C_8) = 4` (`derangementRepNum_cycleGraph_eight`) and
  `\mathrm{drn}(C_{13}) = \mathrm{drn}(C_{14}) = \mathrm{drn}(C_{16}) = 5`
  (`derangementRepNum_cycleGraph_thirteen`, `derangementRepNum_cycleGraph_fourteen`,
  `derangementRepNum_cycleGraph_sixteen`).
* In `arXiv:2404.13424v1`, Section 4, Table 2 (line 810), `\mathrm{drn}(P_{15})` is listed as `6`,
  whereas `p15Matrix` gives a derangement `5`-representation of `P_{15}` and hence
  `\mathrm{drn}(P_{15}) = 5` (`derangementRepNum_pathGraph_fifteen`).
* In `arXiv:2404.13424v1`, Section 4, Table 3 (lines 834, 835, and 838), line 834 lists
  `\mathrm{drn}(K_{r,9}) = 6` for `3 ≤ r ≤ 6`, whereas the explicit `K_{4,9}` representation in
  `S_5` yields `\mathrm{drn}(K_{3,9}) = \mathrm{drn}(K_{4,9}) = 5`
  (`derangementRepNum_completeBipartiteGraph_eq_five`); lines 835 and 838 list
  `\mathrm{drn}(K_{r,9}) = 7` (`7 ≤ r ≤ 9`) and `\mathrm{drn}(K_{r,10}) = 7` (`7 ≤ r ≤ 10`),
  whereas the `K_{12,12}` block construction in `S_6` shows `\mathrm{drn}(K_{r,s}) ≤ 6` for all
  `r, s ≤ 12` (`derangementRepNum_completeBipartiteGraph_le_six`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2404_13424

/-! ### Fork graph and derangement `4`-representations -/

section ForkGraph

/-- The `5`-vertex fork tree on `Fin 5` with undirected edges `{0, 1}`, `{1, 2}`, `{2, 3}`, and
`{2, 4}` (consisting of a path `0 - 1 - 2` with two leaves `3` and `4` attached at `2`). -/
def forkGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩

/-- Unfolding equation for the adjacency relation of `forkGraph`. -/
theorem forkGraph_def :
    forkGraph.Adj = fun u v : Fin 5 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) :=
  rfl

/-- Characterization of adjacency in `forkGraph` by its four undirected edges. -/
@[simp, grind =]
theorem forkGraph_adj {u v : Fin 5} :
    forkGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) :=
  Iff.rfl

/-- Decidability of adjacency in `forkGraph`. -/
instance instDecidableRelForkGraph : DecidableRel forkGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2))

/-- Explicit `5 × 4` derangement representation array for `forkGraph` over `Fin 4`. -/
def forkMatrix : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 2, 1, 3], ![1, 3, 2, 0], ![2, 1, 3, 0]]

/-- `forkMatrix` is a valid derangement `4`-representation array for `forkGraph`. -/
theorem isDerangementMatrix_forkMatrix :
    IsDerangementMatrix forkGraph forkMatrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

private def pathThreeEmbForkGraph : SimpleGraph.pathGraph 3 ↪g forkGraph where
  toEmbedding := Fin.castLEEmb (by omega : 3 ≤ 5)
  map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact derangement representation number of `forkGraph`: `\mathrm{drn}(\text{fork}) = 4`. -/
theorem derangementRepNum_forkGraph :
    derangementRepNum forkGraph = 4 := by
  refine le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      isDerangementMatrix_forkMatrix.isDerangementRepresentable) ?_
  simpa [derangementRepNum_pathGraph_three] using
    derangementRepNum_le_of_embedding pathThreeEmbForkGraph

/-- The `5 × 4` array over `Fin 4` obtained by `0`-indexing the five vertex tuples `(1, 2, 4, 3)`,
`(3, 1, 2, 4)`, `(2, 4, 3, 1)`, `(1, 4, 2, 3)`, and `(1, 2, 3, 4)` printed on the fork diagram. -/
def fig2PrintedMatrix : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 3, 2], ![2, 0, 1, 3], ![1, 3, 2, 0], ![0, 3, 1, 2], ![0, 1, 2, 3]]

/-- `fig2PrintedMatrix` is not a derangement representation array for `forkGraph`, because
adjacent vertices `2` and `3` agree in column `1` (`fig2PrintedMatrix 2 1 = 3 =
fig2PrintedMatrix 3 1`). -/
theorem not_isDerangementMatrix_forkGraph_fig2PrintedMatrix :
    ¬ IsDerangementMatrix forkGraph fig2PrintedMatrix := by
  intro hM
  exact (hM.adj_iff.mp (by decide : forkGraph.Adj 2 3)) 1 (by decide)

end ForkGraph

/-! ### Small cycle benchmarks and counterexamples -/

section SmallCycles

private lemma derangementRepNum_bot_seven :
    derangementRepNum (⊥ : SimpleGraph (Fin 7)) = 5 :=
  derangementRepNum_emptyGraph_fin (k := 4) (by omega) (by decide) (by decide)

/-- Exact derangement representation number of the triangle `C_3`: `\mathrm{drn}(C_3) = 3`. -/
theorem derangementRepNum_cycleGraph_three :
    derangementRepNum (SimpleGraph.cycleGraph 3) = 3 := by
  let iso : SimpleGraph.cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }
  rw [derangementRepNum_congr iso, derangementRepNum_top, Nat.card_fin]

private def pathThreeEmbCycleGraph {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.pathGraph 3 ↪g SimpleGraph.cycleGraph n where
  toEmbedding := Fin.castLEEmb (by omega : 3 ≤ n)
  map_rel_iff' := by
    intro i j
    rw [cycleGraph_adj_val_iff (by omega : 3 ≤ n), SimpleGraph.pathGraph_adj]
    simp only [Fin.castLEEmb_apply, Fin.val_castLE]
    have := i.2; have := j.2
    omega

/-- Every cycle `C_n` of length `n ≥ 4` contains `P_3` as an induced subgraph and therefore
satisfies `4 ≤ \mathrm{drn}(C_n)`. -/
theorem four_le_derangementRepNum_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    4 ≤ derangementRepNum (SimpleGraph.cycleGraph n) := by
  simpa [derangementRepNum_pathGraph_three] using
    derangementRepNum_le_of_embedding (pathThreeEmbCycleGraph hn)

/-- Exact derangement representation number of `C_5`: `\mathrm{drn}(C_5) = 4`. -/
theorem derangementRepNum_cycleGraph_five :
    derangementRepNum (SimpleGraph.cycleGraph 5) = 4 :=
  le_antisymm (derangementRepNum_cycleGraph_le (by omega) (by omega))
    (four_le_derangementRepNum_cycleGraph (by omega))

/-- Exact derangement representation number of `C_6`: `\mathrm{drn}(C_6) = 4`. -/
theorem derangementRepNum_cycleGraph_six :
    derangementRepNum (SimpleGraph.cycleGraph 6) = 4 :=
  le_antisymm (derangementRepNum_cycleGraph_le (by omega) (by omega))
    (four_le_derangementRepNum_cycleGraph (by omega))

/-- Explicit `8 × 4` derangement representation array for `C_8` over `Fin 4`. -/
def c8Matrix : Fin 8 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 2, 1, 3], ![1, 3, 2, 0],
    ![0, 1, 3, 2], ![1, 0, 2, 3], ![0, 3, 1, 2], ![1, 2, 3, 0]]

/-- `c8Matrix` is a valid derangement `4`-representation array for `C_8`. -/
theorem isDerangementMatrix_c8Matrix :
    IsDerangementMatrix (SimpleGraph.cycleGraph 8) c8Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

/-- Exact derangement representation number of `C_8`: `\mathrm{drn}(C_8) = 4`. -/
theorem derangementRepNum_cycleGraph_eight :
    derangementRepNum (SimpleGraph.cycleGraph 8) = 4 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      isDerangementMatrix_c8Matrix.isDerangementRepresentable)
    (four_le_derangementRepNum_cycleGraph (by omega))

/-- Counterexample corollary showing `\mathrm{drn}(C_8) ≠ 5`. -/
theorem derangementRepNum_cycleGraph_eight_ne_five :
    derangementRepNum (SimpleGraph.cycleGraph 8) ≠ 5 := by
  rw [derangementRepNum_cycleGraph_eight]; omega

/-- Every cycle `C_n` of order `n ≥ 14` contains an independent set of size `7` (`\overline{K_7}`)
and therefore satisfies `5 ≤ \mathrm{drn}(C_n)`. -/
theorem five_le_derangementRepNum_cycleGraph_of_fourteen_le {n : ℕ} (hn : 14 ≤ n) :
    5 ≤ derangementRepNum (SimpleGraph.cycleGraph n) := by
  let emb : (⊥ : SimpleGraph (Fin 7)) ↪g SimpleGraph.cycleGraph n :=
    { toEmbedding :=
        ⟨fun i ↦ ⟨2 * i.1, by have := i.2; omega⟩,
          fun i j h ↦ Fin.ext (by have hv := Fin.mk.inj h; omega)⟩
      map_rel_iff' := fun {i j} ↦ by
        rw [cycleGraph_adj_val_iff (by omega : 3 ≤ n), SimpleGraph.bot_adj]
        simp only [iff_false]
        change ¬ (2 * i.1 + 1 = 2 * j.1 ∨ 2 * j.1 + 1 = 2 * i.1 ∨
          2 * i.1 = 0 ∧ 2 * j.1 = n - 1 ∨ 2 * j.1 = 0 ∧ 2 * i.1 = n - 1)
        have := i.2; have := j.2; omega }
  simpa [derangementRepNum_bot_seven] using derangementRepNum_le_of_embedding emb

/-- Action of the normal Klein four-subgroup `V_4` on `Fin 4` used to project `Equiv.Perm (Fin 4)`
onto `S_4 / V_4`. -/
private def v4Act : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- Map assigning each permutation of `Fin 4` to one of the `6` cosets of `V_4` in `S_4`. -/
private def v4CosetIndex (σ : Equiv.Perm (Fin 4)) : Fin 6 :=
  let a := v4Act (σ 0) (σ 1)
  let b := v4Act (σ 0) (σ 2)
  if a = 1 then (if b = 2 then 0 else 1)
  else if a = 2 then (if b = 1 then 2 else 3)
  else if b = 1 then 4 else 5

private lemma v4CosetIndex_disjoint :
    ∀ σ τ : Equiv.Perm (Fin 4),
      v4CosetIndex σ = v4CosetIndex τ → σ ≠ τ → ∀ i : Fin 4, σ i ≠ τ i := by
  intro σ; fin_cases σ <;> decide

private lemma not_isDerangementRepresentable_cycleGraph_thirteen_four :
    ¬ IsDerangementRepresentable (SimpleGraph.cycleGraph 13) 4 := by
  rintro ⟨π, hπ⟩
  let f : Fin 13 → Fin 6 := fun v ↦ v4CosetIndex (π v)
  have hsum : ∑ c : Fin 6, (Finset.univ.filter fun v : Fin 13 ↦ f v = c).card = 13 := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 13))) (t := Finset.univ)
      (fun v _ ↦ Finset.mem_univ (f v))).symm
  have hex : ∃ c : Fin 6, 2 < (Finset.univ.filter fun v : Fin 13 ↦ f v = c).card := by
    by_contra! hle
    have h12 : ∑ c : Fin 6, (Finset.univ.filter fun v : Fin 13 ↦ f v = c).card ≤ 6 * 2 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ 2 (fun c _ ↦ hle c)
    omega
  obtain ⟨c, hc⟩ := hex
  set S := Finset.univ.filter fun v : Fin 13 ↦ f v = c
  obtain ⟨v₁, hv₁, v₂, hv₂, hne₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hv₂E : v₂ ∈ S.erase v₁ := Finset.mem_erase.mpr ⟨hne₁₂.symm, hv₂⟩
  have hpos₃ : 0 < ((S.erase v₁).erase v₂).card := by
    rw [Finset.card_erase_of_mem hv₂E, Finset.card_erase_of_mem hv₁]; omega
  obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp hpos₃
  obtain ⟨hne₃₂, hv₃E⟩ := Finset.mem_erase.mp hv₃
  obtain ⟨hne₃₁, hv₃S⟩ := Finset.mem_erase.mp hv₃E
  have hf₁ : f v₁ = c := (Finset.mem_filter.mp hv₁).2
  have hf₂ : f v₂ = c := (Finset.mem_filter.mp hv₂).2
  have hf₃ : f v₃ = c := (Finset.mem_filter.mp hv₃S).2
  have hadj₁₂ : (SimpleGraph.cycleGraph 13).Adj v₁ v₂ :=
    hπ.adj_iff.mpr (v4CosetIndex_disjoint _ _ (hf₁.trans hf₂.symm) (hπ.injective.ne hne₁₂))
  have hadj₂₃ : (SimpleGraph.cycleGraph 13).Adj v₂ v₃ :=
    hπ.adj_iff.mpr (v4CosetIndex_disjoint _ _ (hf₂.trans hf₃.symm) (hπ.injective.ne hne₃₂.symm))
  have hadj₁₃ : (SimpleGraph.cycleGraph 13).Adj v₁ v₃ :=
    hπ.adj_iff.mpr (v4CosetIndex_disjoint _ _ (hf₁.trans hf₃.symm) (hπ.injective.ne hne₃₁.symm))
  rw [cycleGraph_adj_val_iff (by omega : 3 ≤ 13)] at hadj₁₂ hadj₂₃ hadj₁₃
  have := v₁.2; have := v₂.2; have := v₃.2; omega

/-- Explicit `13 × 5` derangement representation array for `C_{13}` over `Fin 5`. -/
def c13Matrix : Fin 13 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![0, 1, 4, 2, 3], ![1, 0, 2, 3, 4],
    ![0, 2, 1, 4, 3], ![1, 0, 3, 2, 4], ![0, 4, 1, 3, 2], ![4, 0, 2, 1, 3],
    ![1, 2, 4, 3, 0], ![3, 0, 1, 2, 4], ![1, 4, 2, 0, 3], ![0, 2, 3, 1, 4],
    ![1, 4, 0, 2, 3]]

/-- `c13Matrix` is a valid derangement `5`-representation array for `C_{13}`. -/
theorem isDerangementMatrix_c13Matrix :
    IsDerangementMatrix (SimpleGraph.cycleGraph 13) c13Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide)
    (by intro v; fin_cases v <;> decide)

/-- Upper bound `\mathrm{drn}(C_{13}) ≤ 5` induced by `c13Matrix`. -/
theorem derangementRepNum_cycleGraph_thirteen_le :
    derangementRepNum (SimpleGraph.cycleGraph 13) ≤ 5 :=
  derangementRepNum_le_of_isDerangementRepresentable
    isDerangementMatrix_c13Matrix.isDerangementRepresentable

/-- Exact derangement representation number of `C_{13}`: `\mathrm{drn}(C_{13}) = 5`. -/
theorem derangementRepNum_cycleGraph_thirteen :
    derangementRepNum (SimpleGraph.cycleGraph 13) = 5 := by
  have hle := derangementRepNum_cycleGraph_thirteen_le
  have hge4 := four_le_derangementRepNum_cycleGraph (n := 13) (by omega)
  have hne4 : derangementRepNum (SimpleGraph.cycleGraph 13) ≠ 4 := fun hEq ↦
    not_isDerangementRepresentable_cycleGraph_thirteen_four
      (hEq ▸ isDerangementRepresentable_derangementRepNum _)
  omega

/-- Counterexample corollary showing `\mathrm{drn}(C_{13}) ≠ 6`. -/
theorem derangementRepNum_cycleGraph_thirteen_ne_six :
    derangementRepNum (SimpleGraph.cycleGraph 13) ≠ 6 := by
  have hle := derangementRepNum_cycleGraph_thirteen_le; omega

/-- Explicit `14 × 5` derangement representation array for `C_{14}` over `Fin 5`. -/
def c14Matrix : Fin 14 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![0, 1, 4, 2, 3], ![1, 2, 0, 3, 4],
    ![0, 1, 3, 4, 2], ![2, 0, 4, 3, 1], ![3, 1, 0, 4, 2], ![1, 0, 3, 2, 4],
    ![0, 1, 4, 3, 2], ![1, 0, 2, 4, 3], ![2, 1, 3, 0, 4], ![1, 0, 4, 3, 2],
    ![0, 2, 3, 4, 1], ![1, 3, 4, 0, 2]]

/-- `c14Matrix` is a valid derangement `5`-representation array for `C_{14}`. -/
theorem isDerangementMatrix_c14Matrix :
    IsDerangementMatrix (SimpleGraph.cycleGraph 14) c14Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide)
    (by intro v; fin_cases v <;> decide)

/-- Exact derangement representation number of `C_{14}`: `\mathrm{drn}(C_{14}) = 5`. -/
theorem derangementRepNum_cycleGraph_fourteen :
    derangementRepNum (SimpleGraph.cycleGraph 14) = 5 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      isDerangementMatrix_c14Matrix.isDerangementRepresentable)
    (five_le_derangementRepNum_cycleGraph_of_fourteen_le (by omega))

/-- Explicit `16 × 5` derangement representation array for `C_{16}` over `Fin 5`. -/
def c16Matrix : Fin 16 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![0, 2, 1, 3, 4], ![1, 4, 2, 0, 3],
    ![0, 1, 3, 2, 4], ![1, 4, 2, 3, 0], ![2, 1, 3, 0, 4], ![0, 3, 2, 4, 1],
    ![1, 0, 3, 2, 4], ![0, 1, 2, 4, 3], ![1, 3, 0, 2, 4], ![0, 4, 3, 1, 2],
    ![1, 0, 2, 3, 4], ![0, 4, 3, 2, 1], ![3, 0, 2, 1, 4], ![1, 2, 3, 4, 0]]

/-- `c16Matrix` is a valid derangement `5`-representation array for `C_{16}`. -/
theorem isDerangementMatrix_c16Matrix :
    IsDerangementMatrix (SimpleGraph.cycleGraph 16) c16Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide)
    (by intro v; fin_cases v <;> decide)

/-- Exact derangement representation number of `C_{16}`: `\mathrm{drn}(C_{16}) = 5`. -/
theorem derangementRepNum_cycleGraph_sixteen :
    derangementRepNum (SimpleGraph.cycleGraph 16) = 5 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      isDerangementMatrix_c16Matrix.isDerangementRepresentable)
    (five_le_derangementRepNum_cycleGraph_of_fourteen_le (by omega))

end SmallCycles

/-! ### Small path benchmarks and `P_{15}` counterexample -/

section SmallPaths

/-- Induced-subgraph embedding of `SimpleGraph.pathGraph m` into `SimpleGraph.pathGraph n` along the
initial segment `Fin.castLEEmb h` whenever `m ≤ n`. -/
def pathGraphEmbedding {m n : ℕ} (h : m ≤ n) :
    SimpleGraph.pathGraph m ↪g SimpleGraph.pathGraph n where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := by intro i j; simp [SimpleGraph.pathGraph_adj]

/-- Exact derangement representation number of `P_2`: `\mathrm{drn}(P_2) = 2`. -/
theorem derangementRepNum_pathGraph_two :
    derangementRepNum (SimpleGraph.pathGraph 2) = 2 := by
  let iso : SimpleGraph.pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }
  rw [derangementRepNum_congr iso, derangementRepNum_top, Nat.card_fin]

/-- Explicit `8 × 4` derangement representation array for `P_8` over `Fin 4`. -/
def p8Matrix : Fin 8 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 2, 1, 3], ![1, 3, 2, 0],
    ![0, 2, 3, 1], ![1, 0, 2, 3], ![0, 3, 1, 2], ![1, 2, 0, 3]]

/-- `p8Matrix` is a valid derangement `4`-representation array for `P_8`. -/
theorem isDerangementMatrix_p8Matrix :
    IsDerangementMatrix (SimpleGraph.pathGraph 8) p8Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

/-- Every path `P_n` with `3 ≤ n ≤ 8` satisfies `\mathrm{drn}(P_n) = 4`. -/
theorem derangementRepNum_pathGraph_eq_four {n : ℕ} (h3 : 3 ≤ n) (h8 : n ≤ 8) :
    derangementRepNum (SimpleGraph.pathGraph n) = 4 := by
  have hle8 : derangementRepNum (SimpleGraph.pathGraph 8) ≤ 4 :=
    derangementRepNum_le_of_isDerangementRepresentable
      isDerangementMatrix_p8Matrix.isDerangementRepresentable
  have hub := (derangementRepNum_le_of_embedding (pathGraphEmbedding h8)).trans hle8
  have hlb : 4 ≤ derangementRepNum (SimpleGraph.pathGraph n) := by
    simpa [derangementRepNum_pathGraph_three] using
      derangementRepNum_le_of_embedding (pathGraphEmbedding h3)
  exact le_antisymm hub hlb

/-- Every path `P_n` of order `n ≥ 13` contains an independent set of size `7` (`\overline{K_7}`)
on even-indexed vertices and therefore satisfies `5 ≤ \mathrm{drn}(P_n)`. -/
theorem five_le_derangementRepNum_pathGraph_of_thirteen_le {n : ℕ} (hn : 13 ≤ n) :
    5 ≤ derangementRepNum (SimpleGraph.pathGraph n) := by
  let emb : (⊥ : SimpleGraph (Fin 7)) ↪g SimpleGraph.pathGraph n :=
    { toEmbedding :=
        ⟨fun i ↦ ⟨2 * i.1, by have := i.2; omega⟩,
          fun i j h ↦ Fin.ext (by have hv := Fin.mk.inj h; omega)⟩
      map_rel_iff' := fun {i j} ↦ by
        rw [SimpleGraph.pathGraph_adj, SimpleGraph.bot_adj]
        simp only [iff_false]
        change ¬ (2 * i.1 + 1 = 2 * j.1 ∨ 2 * j.1 + 1 = 2 * i.1)
        omega }
  simpa [derangementRepNum_bot_seven] using derangementRepNum_le_of_embedding emb

/-- Explicit `15 × 5` derangement representation array for `P_{15}` over `Fin 5`. -/
def p15Matrix : Fin 15 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![0, 2, 1, 3, 4], ![1, 4, 2, 0, 3],
    ![0, 1, 3, 2, 4], ![1, 4, 2, 3, 0], ![2, 1, 3, 0, 4], ![0, 3, 2, 4, 1],
    ![1, 0, 3, 2, 4], ![0, 1, 2, 4, 3], ![1, 3, 0, 2, 4], ![0, 4, 3, 1, 2],
    ![1, 0, 2, 3, 4], ![0, 4, 3, 2, 1], ![3, 0, 2, 1, 4]]

/-- `p15Matrix` is a valid derangement `5`-representation array for `P_{15}`. -/
theorem isDerangementMatrix_p15Matrix :
    IsDerangementMatrix (SimpleGraph.pathGraph 15) p15Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide)
    (by intro v; fin_cases v <;> decide)

/-- Every path `P_n` with `13 ≤ n ≤ 15` satisfies `\mathrm{drn}(P_n) = 5`. -/
theorem derangementRepNum_pathGraph_eq_five_of_thirteen_le {n : ℕ} (h13 : 13 ≤ n) (h15 : n ≤ 15) :
    derangementRepNum (SimpleGraph.pathGraph n) = 5 := by
  have hle15 : derangementRepNum (SimpleGraph.pathGraph 15) ≤ 5 :=
    derangementRepNum_le_of_isDerangementRepresentable
      isDerangementMatrix_p15Matrix.isDerangementRepresentable
  exact le_antisymm
    ((derangementRepNum_le_of_embedding (pathGraphEmbedding h15)).trans hle15)
    (five_le_derangementRepNum_pathGraph_of_thirteen_le h13)

/-- Exact derangement representation number of `P_{15}`: `\mathrm{drn}(P_{15}) = 5`. -/
theorem derangementRepNum_pathGraph_fifteen :
    derangementRepNum (SimpleGraph.pathGraph 15) = 5 :=
  derangementRepNum_pathGraph_eq_five_of_thirteen_le (by omega) (by omega)

/-- Counterexample corollary showing `\mathrm{drn}(P_{15}) ≠ 6`. -/
theorem derangementRepNum_pathGraph_fifteen_ne_six :
    derangementRepNum (SimpleGraph.pathGraph 15) ≠ 6 := by
  rw [derangementRepNum_pathGraph_fifteen]; omega

end SmallPaths

/-! ### Complete bipartite graph benchmarks and counterexamples -/

section CompleteBipartite

/-- Induced-subgraph embedding between complete bipartite graphs `completeBipartiteGraph (Fin r₁)
(Fin s₁)` and `completeBipartiteGraph (Fin r₂) (Fin s₂)` when `r₁ ≤ r₂` and `s₁ ≤ s₂`. -/
def completeBipartiteGraphEmbedding {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    completeBipartiteGraph (Fin r₁) (Fin s₁) ↪g completeBipartiteGraph (Fin r₂) (Fin s₂) where
  toEmbedding := (Fin.castLEEmb hr).sumMap (Fin.castLEEmb hs)
  map_rel_iff' := by rintro (a₁ | b₁) (a₂ | b₂) <;> simp

/-- Swapping the two partite sets of `completeBipartiteGraph` preserves the derangement
representation number. -/
theorem derangementRepNum_completeBipartiteGraph_comm (r s : ℕ) :
    derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) =
      derangementRepNum (completeBipartiteGraph (Fin s) (Fin r)) := by
  let iso : completeBipartiteGraph (Fin r) (Fin s) ≃g completeBipartiteGraph (Fin s) (Fin r) :=
    { toEquiv := Equiv.sumComm (Fin r) (Fin s)
      map_rel_iff' := by rintro (a₁ | b₁) (a₂ | b₂) <;> simp }
  exact derangementRepNum_congr iso

/-- Exact derangement representation number of `K_{1,1}`: `\mathrm{drn}(K_{1,1}) = 2`. -/
theorem derangementRepNum_completeBipartiteGraph_one_one :
    derangementRepNum (completeBipartiteGraph (Fin 1) (Fin 1)) = 2 := by
  let iso : completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := finSumFinEquiv
      map_rel_iff' := by
        rintro (a₁ | b₁) (a₂ | b₂)
        · fin_cases a₁; fin_cases a₂; simp
        · fin_cases a₁; fin_cases b₂; simp
        · fin_cases b₁; fin_cases a₂; simp
        · fin_cases b₁; fin_cases b₂; simp }
  rw [derangementRepNum_congr iso, derangementRepNum_top, Nat.card_fin]

private def bipartiteFinGraph (r s : ℕ) : SimpleGraph (Fin (r + s)) where
  Adj i j := (i.1 < r ∧ r ≤ j.1) ∨ (r ≤ i.1 ∧ j.1 < r)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun i h ↦ by omega⟩

private instance instDecidableRelBipartiteFinGraph (r s : ℕ) :
    DecidableRel (bipartiteFinGraph r s).Adj := fun i j ↦
  inferInstanceAs <| Decidable ((i.1 < r ∧ r ≤ j.1) ∨ (r ≤ i.1 ∧ j.1 < r))

private def completeBipartiteIsoFin (r s : ℕ) :
    completeBipartiteGraph (Fin r) (Fin s) ≃g bipartiteFinGraph r s where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    rintro (a₁ | b₁) (a₂ | b₂)
    · simp only [bipartiteFinGraph, completeBipartiteGraph_adj, finSumFinEquiv_apply_left,
        Fin.val_castAdd, Sum.isLeft_inl, Sum.isRight_inl]
      have := a₁.2; have := a₂.2
      exact ⟨fun h ↦ by omega, fun h ↦ by simp at h⟩
    · simp only [bipartiteFinGraph, completeBipartiteGraph_adj, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Sum.isLeft_inl,
        Sum.isRight_inr, Sum.isRight_inl]
      exact ⟨fun _ ↦ Or.inl ⟨by trivial, by trivial⟩,
        fun _ ↦ Or.inl ⟨a₁.2, Nat.le_add_right r b₂.1⟩⟩
    · simp only [bipartiteFinGraph, completeBipartiteGraph_adj, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Sum.isLeft_inr,
        Sum.isRight_inr, Sum.isLeft_inl]
      exact ⟨fun _ ↦ Or.inr ⟨by trivial, by trivial⟩,
        fun _ ↦ Or.inr ⟨Nat.le_add_right r b₁.1, a₂.2⟩⟩
    · simp only [bipartiteFinGraph, completeBipartiteGraph_adj, finSumFinEquiv_apply_right,
        Fin.val_natAdd, Sum.isLeft_inr, Sum.isRight_inr]
      exact ⟨fun h ↦ by omega, fun h ↦ by simp at h⟩

private def k23FinMatrix : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 2, 3, 1], ![1, 3, 0, 2], ![2, 3, 1, 0], ![3, 0, 1, 2]]

private lemma isDerangementMatrix_k23FinMatrix :
    IsDerangementMatrix (bipartiteFinGraph 2 3) k23FinMatrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

private def pathThreeEmbK12 :
    SimpleGraph.pathGraph 3 ↪g completeBipartiteGraph (Fin 1) (Fin 2) where
  toEmbedding :=
    ⟨![Sum.inr 0, Sum.inl 0, Sum.inr 1], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  map_rel_iff' := by
    intro i j
    rw [SimpleGraph.pathGraph_adj, completeBipartiteGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

/-- For `1 ≤ r ≤ 2` and `2 ≤ s ≤ 3`, the complete bipartite graph `K_{r,s}` satisfies
`\mathrm{drn}(K_{r,s}) = 4`. -/
theorem derangementRepNum_completeBipartiteGraph_eq_four {r s : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) = 4 := by
  have hk23 : IsDerangementRepresentable (completeBipartiteGraph (Fin 2) (Fin 3)) 4 :=
    (isDerangementRepresentable_congr (completeBipartiteIsoFin 2 3)).mpr
      isDerangementMatrix_k23FinMatrix.isDerangementRepresentable
  have hub : derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) ≤ 4 :=
    derangementRepNum_le_of_isDerangementRepresentable
      (hk23.of_embedding (completeBipartiteGraphEmbedding hr2 hs3))
  have hlb : 4 ≤ derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) := by
    simpa [derangementRepNum_pathGraph_three] using
      derangementRepNum_le_of_embedding
        ((completeBipartiteGraphEmbedding hr1 hs2).comp pathThreeEmbK12)
  exact le_antisymm hub hlb

private def k49FinMatrix : Fin 13 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![0, 1, 3, 4, 2], ![0, 2, 3, 1, 4], ![2, 1, 3, 0, 4],
    ![1, 0, 4, 2, 3], ![1, 3, 4, 2, 0], ![1, 4, 0, 2, 3], ![3, 0, 4, 2, 1],
    ![3, 4, 0, 2, 1], ![3, 4, 1, 2, 0], ![4, 0, 1, 2, 3], ![4, 3, 0, 2, 1],
    ![4, 3, 1, 2, 0]]

private lemma isDerangementMatrix_k49FinMatrix :
    IsDerangementMatrix (bipartiteFinGraph 4 9) k49FinMatrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide)
    (by intro v; fin_cases v <;> decide)

/-- Every complete bipartite graph `K_{r,s}` with `r ≤ 4` and `s ≤ 9` admits a derangement
`5`-representation via induced-subgraph embedding into `K_{4,9}`. -/
theorem isDerangementRepresentable_completeBipartiteGraph_five {r s : ℕ}
    (hr : r ≤ 4) (hs : s ≤ 9) :
    IsDerangementRepresentable (completeBipartiteGraph (Fin r) (Fin s)) 5 := by
  have hk49 : IsDerangementRepresentable (completeBipartiteGraph (Fin 4) (Fin 9)) 5 :=
    (isDerangementRepresentable_congr (completeBipartiteIsoFin 4 9)).mpr
      isDerangementMatrix_k49FinMatrix.isDerangementRepresentable
  exact hk49.of_embedding (completeBipartiteGraphEmbedding hr hs)

/-- Partition of the `9` derangements on `Fin 4` into `3` pairwise columnwise-disjoint triples. -/
private def d4CliqueIndex (δ : Equiv.Perm (Fin 4)) : Fin 3 :=
  if (δ 0 = 1 ∧ δ 1 = 0) ∨ (δ 0 = 2 ∧ δ 1 = 3 ∧ δ 2 = 1) ∨
      (δ 0 = 3 ∧ δ 1 = 2 ∧ δ 2 = 0) then 0
  else if (δ 0 = 1 ∧ δ 1 = 2) ∨ (δ 0 = 2 ∧ δ 1 = 3 ∧ δ 2 = 0) ∨
      (δ 0 = 3 ∧ δ 1 = 0) then 1
  else 2

private lemma d4CliqueIndex_disjoint :
    ∀ δ₁ δ₂ : Equiv.Perm (Fin 4),
      δ₁ ∈ derangements (Fin 4) → δ₂ ∈ derangements (Fin 4) →
      δ₁ ≠ δ₂ → d4CliqueIndex δ₁ = d4CliqueIndex δ₂ →
      ∀ x : Fin 4, δ₁ x ≠ δ₂ x := by
  intro δ₁; fin_cases δ₁ <;> decide

private lemma not_isDerangementRepresentable_completeBipartiteGraph_one_four_four :
    ¬ IsDerangementRepresentable (completeBipartiteGraph (Fin 1) (Fin 4)) 4 := by
  rintro ⟨π, hπ⟩
  let σ (i : Fin 4) : Equiv.Perm (Fin 4) := (π (Sum.inl 0))⁻¹ * π (Sum.inr i)
  have hσ_mem : ∀ i : Fin 4, σ i ∈ derangements (Fin 4) := fun i ↦
    hπ.adj_iff_inv_mul_mem_derangements.mp (by simp)
  have hσ_inj : Function.Injective σ := fun i₁ i₂ hEq ↦
    Sum.inr.inj (hπ.injective (mul_left_cancel hEq))
  obtain ⟨i₁, i₂, hne, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 4 ↦ d4CliqueIndex (σ i)) (by decide)
  have hdisj := d4CliqueIndex_disjoint (σ i₁) (σ i₂) (hσ_mem i₁) (hσ_mem i₂)
    (hσ_inj.ne hne) hidx
  have hadj : (completeBipartiteGraph (Fin 1) (Fin 4)).Adj (Sum.inr i₁) (Sum.inr i₂) :=
    hπ.adj_iff.mpr fun x hEq ↦ hdisj x (congrArg (fun y ↦ (π (Sum.inl 0))⁻¹ y) hEq)
  simp at hadj

/-- Every complete bipartite graph `K_{r,s}` with `1 ≤ r` and `4 ≤ s` contains `K_{1,4}` as an
induced subgraph and therefore satisfies `5 ≤ \mathrm{drn}(K_{r,s})`. -/
theorem five_le_derangementRepNum_completeBipartiteGraph {r s : ℕ}
    (hr1 : 1 ≤ r) (hs4 : 4 ≤ s) :
    5 ≤ derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) := by
  have hge4 : 4 ≤ derangementRepNum (completeBipartiteGraph (Fin 1) (Fin 4)) := by
    simpa [derangementRepNum_pathGraph_three] using
      derangementRepNum_le_of_embedding
        ((completeBipartiteGraphEmbedding (le_refl 1) (by omega : 2 ≤ 4)).comp pathThreeEmbK12)
  have hne4 : derangementRepNum (completeBipartiteGraph (Fin 1) (Fin 4)) ≠ 4 := fun hEq ↦ by
    have hrep := isDerangementRepresentable_derangementRepNum
      (completeBipartiteGraph (Fin 1) (Fin 4))
    rw [hEq] at hrep
    exact not_isDerangementRepresentable_completeBipartiteGraph_one_four_four hrep
  have h5 : 5 ≤ derangementRepNum (completeBipartiteGraph (Fin 1) (Fin 4)) := by omega
  exact h5.trans (derangementRepNum_le_of_embedding (completeBipartiteGraphEmbedding hr1 hs4))

/-- For `1 ≤ r ≤ 4` and `4 ≤ s ≤ 9`, the complete bipartite graph `K_{r,s}` satisfies
`\mathrm{drn}(K_{r,s}) = 5`. -/
theorem derangementRepNum_completeBipartiteGraph_eq_five_of_four_le {r s : ℕ}
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hs4 : 4 ≤ s) (hs9 : s ≤ 9) :
    derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) = 5 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_completeBipartiteGraph_five hr4 hs9))
    (five_le_derangementRepNum_completeBipartiteGraph hr1 hs4)

/-- For `1 ≤ r ≤ 4` and `7 ≤ s ≤ 9`, the complete bipartite graph `K_{r,s}` satisfies
`\mathrm{drn}(K_{r,s}) = 5`. -/
theorem derangementRepNum_completeBipartiteGraph_eq_five {r s : ℕ}
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hs7 : 7 ≤ s) (hs9 : s ≤ 9) :
    derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) = 5 :=
  derangementRepNum_completeBipartiteGraph_eq_five_of_four_le hr1 hr4
    (Nat.le_trans (by decide : 4 ≤ 7) hs7) hs9

/-- Exact derangement representation number of `K_{3,9}`: `\mathrm{drn}(K_{3,9}) = 5`. -/
theorem derangementRepNum_completeBipartiteGraph_three_nine :
    derangementRepNum (completeBipartiteGraph (Fin 3) (Fin 9)) = 5 :=
  derangementRepNum_completeBipartiteGraph_eq_five (by omega) (by omega) (by omega) (by omega)

/-- Counterexample corollary showing `\mathrm{drn}(K_{3,9}) ≠ 6`. -/
theorem derangementRepNum_completeBipartiteGraph_three_nine_ne_six :
    derangementRepNum (completeBipartiteGraph (Fin 3) (Fin 9)) ≠ 6 := by
  rw [derangementRepNum_completeBipartiteGraph_three_nine]; omega

/-- Exact derangement representation number of `K_{4,9}`: `\mathrm{drn}(K_{4,9}) = 5`. -/
theorem derangementRepNum_completeBipartiteGraph_four_nine :
    derangementRepNum (completeBipartiteGraph (Fin 4) (Fin 9)) = 5 :=
  derangementRepNum_completeBipartiteGraph_eq_five (by omega) (by omega) (by omega) (by omega)

/-- Counterexample corollary showing `\mathrm{drn}(K_{4,9}) ≠ 6`. -/
theorem derangementRepNum_completeBipartiteGraph_four_nine_ne_six :
    derangementRepNum (completeBipartiteGraph (Fin 4) (Fin 9)) ≠ 6 := by
  rw [derangementRepNum_completeBipartiteGraph_four_nine]; omega

private def k12LeftVal (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) (j : Fin 6) : ℕ :=
  if hj0 : j.1 = 0 then 0
  else if hj3 : j.1 < 3 then 1 + (p.1 ⟨j.1 - 1, by omega⟩).1
  else 3 + (p.2 ⟨j.1 - 3, by have := j.2; omega⟩).1

private lemma k12LeftVal_lt (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) (j : Fin 6) :
    k12LeftVal p j < 6 := by
  dsimp only [k12LeftVal]
  split_ifs with hj0 hj3
  · omega
  · have := (p.1 ⟨j.1 - 1, by omega⟩).2; omega
  · have := (p.2 ⟨j.1 - 3, by have := j.2; omega⟩).2; omega

private def k12LeftRow (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) (j : Fin 6) : Fin 6 :=
  ⟨k12LeftVal p j, k12LeftVal_lt p j⟩

private def k12RightRow (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) (j : Fin 6) : Fin 6 :=
  k12LeftRow p j + 3

private lemma injective_k12LeftRow (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) :
    Function.Injective (k12LeftRow p) := by
  intro j₁ j₂ hEq
  have hv : k12LeftVal p j₁ = k12LeftVal p j₂ := congrArg Fin.val hEq
  have hj₁ := j₁.2; have hj₂ := j₂.2
  dsimp only [k12LeftVal] at hv
  apply Fin.ext
  split_ifs at hv with a0 a3 b0 b3 b0 b3
  · omega
  · omega
  · omega
  · omega
  · have hp := congrArg Fin.val (p.1.injective (Fin.ext (by omega :
        (p.1 ⟨j₁.1 - 1, by omega⟩).1 = (p.1 ⟨j₂.1 - 1, by omega⟩).1)))
    dsimp only at hp; omega
  · have := (p.1 ⟨j₁.1 - 1, by omega⟩).2; omega
  · omega
  · have := (p.1 ⟨j₂.1 - 1, by omega⟩).2; omega
  · have hp := congrArg Fin.val (p.2.injective (Fin.ext (by omega :
        (p.2 ⟨j₁.1 - 3, by omega⟩).1 = (p.2 ⟨j₂.1 - 3, by omega⟩).1)))
    dsimp only at hp; omega

private lemma k12LeftRow_injective :
    Function.Injective k12LeftRow := by
  intro p q hEq
  refine Prod.ext (Equiv.ext fun x ↦ ?_) (Equiv.ext fun y ↦ ?_)
  · have hx := congrArg Fin.val (congr_fun hEq ⟨1 + x.1, by have := x.2; omega⟩)
    change k12LeftVal p ⟨1 + x.1, _⟩ = k12LeftVal q ⟨1 + x.1, _⟩ at hx
    have hnz : ¬ 1 + x.1 = 0 := by omega
    have hlt : 1 + x.1 < 3 := by have := x.2; omega
    simp only [k12LeftVal, hnz, hlt, ↓reduceDIte] at hx
    have hsub : (⟨1 + x.1 - 1, by omega⟩ : Fin 2) = x := Fin.ext (by dsimp only; omega)
    rw [hsub] at hx
    exact Fin.ext (by omega)
  · have hy := congrArg Fin.val (congr_fun hEq ⟨3 + y.1, by have := y.2; omega⟩)
    change k12LeftVal p ⟨3 + y.1, _⟩ = k12LeftVal q ⟨3 + y.1, _⟩ at hy
    have hnz : ¬ 3 + y.1 = 0 := by omega
    have hlt : ¬ 3 + y.1 < 3 := by omega
    simp only [k12LeftVal, hnz, hlt, ↓reduceDIte] at hy
    have hsub : (⟨3 + y.1 - 3, by omega⟩ : Fin 3) = y := Fin.ext (by dsimp only; omega)
    rw [hsub] at hy
    exact Fin.ext (by omega)

private lemma isDerangementMatrix_k12Block :
    IsDerangementMatrix
      (completeBipartiteGraph (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3))
        (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)))
      (Sum.elim k12LeftRow k12RightRow) := by
  rw [isDerangementMatrix_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (p | p)
    · exact injective_k12LeftRow p
    · exact (Equiv.addRight (3 : Fin 6)).injective.comp (injective_k12LeftRow p)
  · rintro (p | p) (q | q) hEq
    · exact congrArg Sum.inl (k12LeftRow_injective hEq)
    · have h0 : (0 : Fin 6) = 3 := congr_fun hEq 0
      exact absurd h0 (by decide)
    · have h0 : (3 : Fin 6) = 0 := congr_fun hEq 0
      exact absurd h0 (by decide)
    · exact congrArg Sum.inr (k12LeftRow_injective
        (funext fun j ↦ add_right_cancel (congr_fun hEq j)))
  · have hdisj : ∀ (p q : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) (j : Fin 6),
        k12LeftRow p j ≠ k12RightRow q j := fun p q j hEq ↦ by
      have hv : k12LeftVal p j = (k12LeftVal q j + 3) % 6 := by
        simpa [k12LeftRow, k12RightRow, Fin.val_add] using congrArg Fin.val hEq
      dsimp only [k12LeftVal] at hv
      split_ifs at hv with hj0 hj3
      · have := (p.1 ⟨j.1 - 1, by omega⟩).2; have := (q.1 ⟨j.1 - 1, by omega⟩).2; omega
      · have := (p.2 ⟨j.1 - 3, by have := j.2; omega⟩).2
        have := (q.2 ⟨j.1 - 3, by have := j.2; omega⟩).2; omega
    rintro (p | p) (q | q)
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Sum.elim_inl]
      exact ⟨fun h ↦ by simp at h, fun h ↦ (h 0 rfl).elim⟩
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, Sum.isRight_inl,
        Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun _ ↦ hdisj p q, fun _ ↦ Or.inl ⟨by simp, by simp⟩⟩
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Sum.isLeft_inl,
        Sum.elim_inr, Sum.elim_inl]
      exact ⟨fun _ j (hEq : k12RightRow p j = k12LeftRow q j) ↦ hdisj q p j hEq.symm,
        fun _ ↦ Or.inr ⟨by simp, by simp⟩⟩
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Sum.elim_inr]
      exact ⟨fun h ↦ by simp at h, fun h ↦ (h 0 rfl).elim⟩

/-- Every complete bipartite graph `K_{r,s}` with `r ≤ 12` and `s ≤ 12` admits a derangement
`6`-representation via the `(1, 2, 3)` block construction of `K_{12,12}` in `S_6`. -/
theorem isDerangementRepresentable_completeBipartiteGraph_six {r s : ℕ}
    (hr : r ≤ 12) (hs : s ≤ 12) :
    IsDerangementRepresentable (completeBipartiteGraph (Fin r) (Fin s)) 6 := by
  let P12 := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)
  have hcard : Fintype.card P12 = 12 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin]
    rfl
  obtain ⟨fL⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [hcard] using hr : Fintype.card (Fin r) ≤ Fintype.card P12)
  obtain ⟨fR⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [hcard] using hs : Fintype.card (Fin s) ≤ Fintype.card P12)
  let emb : completeBipartiteGraph (Fin r) (Fin s) ↪g completeBipartiteGraph P12 P12 :=
    { toEmbedding := fL.sumMap fR
      map_rel_iff' := by rintro (a₁ | b₁) (a₂ | b₂) <;> simp }
  exact isDerangementMatrix_k12Block.isDerangementRepresentable.of_embedding emb

/-- Every complete bipartite graph `K_{r,s}` with `r ≤ 12` and `s ≤ 12` satisfies
`\mathrm{drn}(K_{r,s}) ≤ 6`. -/
theorem derangementRepNum_completeBipartiteGraph_le_six {r s : ℕ}
    (hr : r ≤ 12) (hs : s ≤ 12) :
    derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) ≤ 6 :=
  derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_completeBipartiteGraph_six hr hs)

/-- Counterexample corollary showing `\mathrm{drn}(K_{r,s}) ≠ 7` for all `r ≤ 12` and `s ≤ 12`
(in particular for `7 ≤ r ≤ 9, s = 9` and `7 ≤ r ≤ 10, s = 10`). -/
theorem derangementRepNum_completeBipartiteGraph_ne_seven {r s : ℕ}
    (hr : r ≤ 12) (hs : s ≤ 12) :
    derangementRepNum (completeBipartiteGraph (Fin r) (Fin s)) ≠ 7 := by
  have hle := derangementRepNum_completeBipartiteGraph_le_six hr hs; omega

end CompleteBipartite

/-! ### Order-six derangement `6`-representations -/

section OrderSixFigures

/-- Explicit `6 × 6` derangement representation array for `K_6 - K_3` over `Fin 6`. -/
def fig3K6MinusK3Matrix : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 5, 3, 4, 2], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 3, 4, 5],
    ![1, 0, 3, 2, 5, 4], ![4, 5, 0, 1, 2, 3], ![2, 3, 4, 5, 0, 1]]

/-- `fig3K6MinusK3Matrix` is a valid derangement `6`-representation array for `K_6 - K_3`. -/
theorem isDerangementMatrix_fig3K6MinusK3Matrix :
    IsDerangementMatrix (completeGraphMinus 6 (⊤ : SimpleGraph (Fin 3))) fig3K6MinusK3Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

/-- Explicit `6 × 6` derangement representation array for `K_6 - 2K_2` over `Fin 6`. -/
def fig3K6Minus2K2Matrix : Fin 6 → Fin 6 → Fin 6 :=
  ![![1, 5, 3, 0, 2, 4], ![1, 0, 3, 2, 5, 4], ![2, 3, 4, 5, 0, 1],
    ![2, 4, 0, 5, 3, 1], ![3, 2, 5, 4, 1, 0], ![0, 1, 2, 3, 4, 5]]

/-- `fig3K6Minus2K2Matrix` is a valid derangement `6`-representation array for `K_6 - 2K_2`. -/
theorem isDerangementMatrix_fig3K6Minus2K2Matrix :
    IsDerangementMatrix
      (completeGraphMinus 6 (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))))
      fig3K6Minus2K2Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

/-- Explicit `6 × 6` derangement representation array for `K_6 - K_2` over `Fin 6`. -/
def fig3K6MinusK2Matrix : Fin 6 → Fin 6 → Fin 6 :=
  ![![1, 4, 3, 0, 5, 2], ![1, 0, 3, 2, 5, 4], ![4, 5, 0, 1, 2, 3],
    ![2, 3, 4, 5, 0, 1], ![0, 1, 2, 3, 4, 5], ![3, 2, 5, 4, 1, 0]]

/-- `fig3K6MinusK2Matrix` is a valid derangement `6`-representation array for `K_6 - K_2`. -/
theorem isDerangementMatrix_fig3K6MinusK2Matrix :
    IsDerangementMatrix (completeGraphMinus 6 (⊤ : SimpleGraph (Fin 2))) fig3K6MinusK2Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

end OrderSixFigures

/-! ### Exceptional family `\mathcal{F}`, small-order classifications, and order conjecture -/

section SmallOrdersAndConjecture

/-- Predicate that `G` belongs up to isomorphism to the three-graph exceptional family
`\mathcal{F} = \{\overline{K_2}, \overline{K_3}, P_3\}` of small graphs whose derangement
representation number strictly exceeds their vertex order. -/
def IsExceptionalOrderGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) ∨
    Nonempty (G ≃g (⊥ : SimpleGraph (Fin 3))) ∨
    Nonempty (G ≃g SimpleGraph.pathGraph 3)

/-- Unfolding equation for `IsExceptionalOrderGraph`. -/
theorem isExceptionalOrderGraph_def {V : Type*} (G : SimpleGraph V) :
    IsExceptionalOrderGraph G =
      (Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) ∨
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin 3))) ∨
        Nonempty (G ≃g SimpleGraph.pathGraph 3)) :=
  rfl

/-- Characterization of `IsExceptionalOrderGraph` as isomorphism to `\overline{K_2}`,
`\overline{K_3}`, or `P_3`. -/
@[simp, grind =]
theorem isExceptionalOrderGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsExceptionalOrderGraph G ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) ∨
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin 3))) ∨
        Nonempty (G ≃g SimpleGraph.pathGraph 3) :=
  Iff.rfl

/-- Graph isomorphism preserves membership in the exceptional family `IsExceptionalOrderGraph`. -/
theorem IsExceptionalOrderGraph.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsExceptionalOrderGraph G ↔ IsExceptionalOrderGraph H := by
  simp only [isExceptionalOrderGraph_iff]
  exact or_congr ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩
    (or_congr ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩
      ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩)

private lemma derangementRepNum_bot_two :
    derangementRepNum (⊥ : SimpleGraph (Fin 2)) = 3 :=
  derangementRepNum_emptyGraph_fin (k := 2) (by omega) (by decide) (by decide)

private lemma derangementRepNum_bot_three :
    derangementRepNum (⊥ : SimpleGraph (Fin 3)) = 4 :=
  derangementRepNum_emptyGraph_fin (k := 3) (by omega) (by decide) (by decide)

/-- Every graph `G` satisfying `IsExceptionalOrderGraph G` has derangement representation number
strictly larger than its vertex order `Fintype.card V`. -/
theorem card_lt_derangementRepNum_of_isExceptionalOrderGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : IsExceptionalOrderGraph G) :
    Fintype.card V < derangementRepNum G := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [Fintype.card_congr e.toEquiv, Fintype.card_fin, derangementRepNum_congr e,
      derangementRepNum_bot_two]; omega
  · rw [Fintype.card_congr e.toEquiv, Fintype.card_fin, derangementRepNum_congr e,
      derangementRepNum_bot_three]; omega
  · rw [Fintype.card_congr e.toEquiv, Fintype.card_fin, derangementRepNum_congr e,
      derangementRepNum_pathGraph_three]; omega

/-- Every `1`-vertex simple graph is derangement `1`-representable (`\mathrm{Cay}^{\mathrm{not}}(1)
= 0`). -/
theorem isDerangementRepresentable_one_of_card_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : Fintype.card V = 1) :
    IsDerangementRepresentable G 1 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h.le
  refine ⟨fun _ ↦ 1, fun v u _ ↦ Subsingleton.elim v u, fun v u ↦ ?_⟩
  obtain rfl : v = u := Subsingleton.elim v u
  simp

/-- A `2`-vertex simple graph fails to be derangement `2`-representable if and only if it is
isomorphic to the edgeless graph `\overline{K_2}` (`\mathrm{Cay}^{\mathrm{not}}(2) = 1`). -/
theorem not_isDerangementRepresentable_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : Fintype.card V = 2) :
    ¬ IsDerangementRepresentable G 2 ↔ Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) := by
  classical
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq h
  let G' : SimpleGraph (Fin 2) := G.comap e.symm
  let iso : G ≃g G' := (SimpleGraph.Iso.comap e.symm G).symm
  rw [isDerangementRepresentable_congr iso]
  have hiso_iff : Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) ↔
      Nonempty (G' ≃g (⊥ : SimpleGraph (Fin 2))) :=
    ⟨fun ⟨φ⟩ ↦ ⟨iso.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨iso.trans φ⟩⟩
  rw [hiso_iff]
  by_cases hadj : G'.Adj 0 1
  · have htop : G' = ⊤ := by
      ext u v; fin_cases u <;> fin_cases v
      · simp
      · simpa using hadj
      · simpa using hadj.symm
      · simp
    rw [htop]
    have hrep : IsDerangementRepresentable (⊤ : SimpleGraph (Fin 2)) 2 :=
      (isDerangementMatrix_top_of_latinSquare (by omega)
        (LatinSquare.add (Fin 2))).isDerangementRepresentable
    refine ⟨fun hnot ↦ (hnot hrep).elim, fun ⟨φ⟩ ↦ ?_⟩
    have hbot_adj : (⊥ : SimpleGraph (Fin 2)).Adj (φ 0) (φ 1) := φ.map_adj_iff.mpr (by decide)
    simp at hbot_adj
  · have hbot : G' = ⊥ := by
      ext u v; fin_cases u <;> fin_cases v
      · simp
      · simpa using hadj
      · simpa using fun h0 : G'.Adj 1 0 ↦ hadj h0.symm
      · simp
    rw [hbot]
    refine ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun _ ↦ ?_⟩
    exact not_isDerangementRepresentable_of_lt_derangementRepNum
      (by rw [derangementRepNum_bot_two]; omega)

private def fin3PairBit (u v : Fin 3) : ℕ :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = 0 then (if b = 1 then 0 else 1) else 2

private def fin3MaskGraph (m : Fin 8) : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v ∧ m.1.testBit (fin3PairBit u v) = true
  symm := ⟨fun u v ⟨hne, hb⟩ ↦ ⟨hne.symm, by
    simpa [fin3PairBit, Nat.min_comm, Nat.max_comm] using hb⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelFin3MaskGraph (m : Fin 8) :
    DecidableRel (fin3MaskGraph m).Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ m.1.testBit (fin3PairBit u v) = true)

private def fin3EncodeMask (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0),
    by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private lemma fin3EncodeMask_adj_checks :
    ∀ (b0 b1 b2 : Bool) (u v : Fin 3),
      decide ((fin3MaskGraph (fin3EncodeMask b0 b1 b2)).Adj u v) =
        if u = 0 then (if v = 1 then b0 else if v = 2 then b1 else false)
        else if u = 1 then (if v = 0 then b0 else if v = 2 then b2 else false)
        else (if v = 0 then b1 else if v = 1 then b2 else false) := by
  decide

private lemma fin3MaskGraph_cases (m : Fin 8) :
    IsDerangementRepresentable (fin3MaskGraph m) 3 ∨
      Nonempty (fin3MaskGraph m ≃g (⊥ : SimpleGraph (Fin 3))) ∨
      Nonempty (fin3MaskGraph m ≃g SimpleGraph.pathGraph 3) := by
  fin_cases m
  · exact Or.inr (Or.inl ⟨{ toEquiv := Equiv.refl (Fin 3), map_rel_iff' := by decide }⟩)
  · exact Or.inl (isDerangementMatrix_of_fin_checks
      (M := ![![0, 1, 2], ![1, 2, 0], ![0, 2, 1]])
      (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact Or.inl (isDerangementMatrix_of_fin_checks
      (M := ![![0, 1, 2], ![0, 2, 1], ![1, 2, 0]])
      (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact Or.inr (Or.inr ⟨{ toEquiv := Equiv.swap 0 1, map_rel_iff' := by decide }⟩)
  · exact Or.inl (isDerangementMatrix_of_fin_checks
      (M := ![![0, 2, 1], ![0, 1, 2], ![1, 2, 0]])
      (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact Or.inr (Or.inr ⟨{ toEquiv := Equiv.refl (Fin 3), map_rel_iff' := by decide }⟩)
  · exact Or.inr (Or.inr ⟨{ toEquiv := Equiv.swap 1 2, map_rel_iff' := by decide }⟩)
  · exact Or.inl (isDerangementMatrix_of_fin_checks
      (M := ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]])
      (by decide) (by decide) (by decide)).isDerangementRepresentable

/-- A `3`-vertex simple graph fails to be derangement `3`-representable if and only if it is
isomorphic to `\overline{K_3}` or `P_3` (`\mathrm{Cay}^{\mathrm{not}}(3) = 2`). -/
theorem not_isDerangementRepresentable_three_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : Fintype.card V = 3) :
    ¬ IsDerangementRepresentable G 3 ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 3))) ∨ Nonempty (G ≃g SimpleGraph.pathGraph 3) := by
  have hrev :
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 3))) ∨ Nonempty (G ≃g SimpleGraph.pathGraph 3) →
        ¬ IsDerangementRepresentable G 3 := by
    rintro (⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩)
    · rw [isDerangementRepresentable_congr φ]
      exact not_isDerangementRepresentable_of_lt_derangementRepNum
        (by rw [derangementRepNum_bot_three]; omega)
    · rw [isDerangementRepresentable_congr φ]
      exact not_isDerangementRepresentable_pathGraph_three_of_lt_four (by omega)
  refine ⟨fun hnot ↦ ?_, hrev⟩
  classical
  let e : V ≃ Fin 3 := Fintype.equivFinOfCardEq h
  let G' : SimpleGraph (Fin 3) := G.comap e.symm
  let iso : G ≃g G' := (SimpleGraph.Iso.comap e.symm G).symm
  let m : Fin 8 := fin3EncodeMask (decide (G'.Adj 0 1)) (decide (G'.Adj 0 2)) (decide (G'.Adj 1 2))
  have hG' : G' = fin3MaskGraph m := by
    ext u v
    have hdec := congrArg (· = true)
      (fin3EncodeMask_adj_checks (decide (G'.Adj 0 1)) (decide (G'.Adj 0 2))
        (decide (G'.Adj 1 2)) u v)
    change _ ↔ (fin3MaskGraph m).Adj u v
    rw [← decide_eq_true_eq (p := (fin3MaskGraph m).Adj u v), hdec]
    fin_cases u <;> fin_cases v
    · simp
    · simp
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
        decide_eq_true_eq]
      exact G'.adj_comm 1 0
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        decide_eq_true_eq]
      exact G'.adj_comm 2 0
    · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_ne_zero, decide_eq_true_eq]
      exact G'.adj_comm 2 1
    · simp
  rcases fin3MaskGraph_cases m with hrep | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · exact (hnot ((isDerangementRepresentable_congr iso).mpr (hG' ▸ hrep))).elim
  · exact Or.inl ⟨iso.trans (hG' ▸ φ)⟩
  · exact Or.inr ⟨iso.trans (hG' ▸ φ)⟩

private def fin4PairBit (u v : Fin 4) : ℕ :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = 0 then (if b = 1 then 0 else if b = 2 then 1 else 2)
  else if a = 1 then (if b = 2 then 3 else 4)
  else 5

private def fin4MaskGraph (m : Fin 64) : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ m.1.testBit (fin4PairBit u v) = true
  symm := ⟨fun u v ⟨hne, hb⟩ ↦ ⟨hne.symm, by
    simpa [fin4PairBit, Nat.min_comm, Nat.max_comm] using hb⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelFin4MaskGraph (m : Fin 64) :
    DecidableRel (fin4MaskGraph m).Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ m.1.testBit (fin4PairBit u v) = true)

private def fin4EncodeMask (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
      8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0),
    by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

private lemma fin4EncodeMask_adj_checks :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool) (u v : Fin 4),
      decide ((fin4MaskGraph (fin4EncodeMask b0 b1 b2 b3 b4 b5)).Adj u v) =
        if u = 0 then (if v = 1 then b0 else if v = 2 then b1 else if v = 3 then b2 else false)
        else if u = 1 then (if v = 0 then b0 else if v = 2 then b3 else if v = 3 then b4 else false)
        else if u = 2 then (if v = 0 then b1 else if v = 1 then b3 else if v = 3 then b5 else false)
        else (if v = 0 then b2 else if v = 1 then b4 else if v = 2 then b5 else false) := by
  decide

private def fin4OrbitMatrix : Fin 11 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![1, 0, 2, 3]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![1, 0, 3, 2]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![2, 3, 0, 1]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![1, 2, 0, 3], ![3, 0, 2, 1]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![1, 0, 2, 3], ![1, 0, 3, 2]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![1, 2, 0, 3], ![2, 0, 3, 1]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![1, 0, 2, 3], ![2, 3, 0, 1]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![2, 3, 0, 1], ![2, 3, 1, 0]],
    ![![0, 1, 2, 3], ![0, 1, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]],
    ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]]

private def fin4PermTable : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1],
    ![0, 3, 1, 2], ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 0, 3, 2],
    ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
    ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0],
    ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 0, 2, 1],
    ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

private def fin4ClsIdx : Fin 64 → Fin 11 :=
  ![0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 4, 5, 6, 6, 7,
    1, 2, 5, 6, 2, 4, 6, 7, 2, 3, 6, 7, 6, 7, 8, 9,
    1, 5, 2, 6, 2, 6, 4, 7, 2, 6, 3, 7, 6, 8, 7, 9,
    2, 6, 6, 8, 3, 7, 7, 9, 4, 7, 7, 9, 7, 9, 9, 10]

private def fin4PermIdx : Fin 64 → Fin 24 :=
  ![0, 10, 7, 19, 6, 18, 20, 18, 1, 5, 3, 9, 0, 16, 13, 21,
    0, 4, 1, 17, 2, 8, 12, 20, 10, 4, 3, 11, 2, 10, 0, 16,
    2, 4, 1, 15, 0, 14, 6, 18, 7, 5, 1, 9, 0, 2, 7, 13,
    6, 4, 1, 3, 0, 8, 6, 12, 0, 4, 1, 3, 0, 2, 0, 0]

private def fin4WitnessMatrix (m : Fin 64) (v j : Fin 4) : Fin 4 :=
  fin4OrbitMatrix (fin4ClsIdx m) (fin4PermTable (fin4PermIdx m) v) j

private lemma fin4WitnessMatrix_row_checks :
    ∀ m : Fin 64, ((List.finRange 4).all fun v ↦ decide (List.ofFn (fin4WitnessMatrix m v)).Nodup)
      = true := by
  decide

private lemma fin4WitnessMatrix_inj_checks :
    ∀ m : Fin 64, (List.ofFn fun v : Fin 4 ↦ List.ofFn (fin4WitnessMatrix m v)).Nodup := by
  decide

private lemma fin4WitnessMatrix_adj_checks :
    ∀ m : Fin 64,
      ((List.finRange 4).all fun v ↦ (List.finRange 4).all fun u ↦
        decide ((fin4MaskGraph m).Adj v u) ==
          ((List.finRange 4).all fun j ↦ fin4WitnessMatrix m v j != fin4WitnessMatrix m u j))
        = true := by
  decide

private lemma isDerangementMatrix_fin4WitnessMatrix (m : Fin 64) :
    IsDerangementMatrix (fin4MaskGraph m) (fin4WitnessMatrix m) := by
  refine isDerangementMatrix_of_fin_checks (fin4WitnessMatrix_row_checks m)
    (fin4WitnessMatrix_inj_checks m) (fun v u ↦ ?_)
  have hv := (List.all_eq_true.mp (fin4WitnessMatrix_adj_checks m)) v (List.mem_finRange v)
  have hu := (List.all_eq_true.mp hv) u (List.mem_finRange u)
  exact beq_iff_eq.mp hu

/-- Every `4`-vertex simple graph is derangement `4`-representable (`\mathrm{Cay}^{\mathrm{not}}(4)
= 0`). -/
theorem isDerangementRepresentable_four_of_card_eq_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : Fintype.card V = 4) :
    IsDerangementRepresentable G 4 := by
  classical
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq h
  let G' : SimpleGraph (Fin 4) := G.comap e.symm
  let iso : G ≃g G' := (SimpleGraph.Iso.comap e.symm G).symm
  let m : Fin 64 := fin4EncodeMask (decide (G'.Adj 0 1)) (decide (G'.Adj 0 2))
    (decide (G'.Adj 0 3)) (decide (G'.Adj 1 2)) (decide (G'.Adj 1 3)) (decide (G'.Adj 2 3))
  have hG' : G' = fin4MaskGraph m := by
    ext u v
    have hdec := congrArg (· = true)
      (fin4EncodeMask_adj_checks (decide (G'.Adj 0 1)) (decide (G'.Adj 0 2))
        (decide (G'.Adj 0 3)) (decide (G'.Adj 1 2)) (decide (G'.Adj 1 3)) (decide (G'.Adj 2 3))
        u v)
    change _ ↔ (fin4MaskGraph m).Adj u v
    rw [← decide_eq_true_eq (p := (fin4MaskGraph m).Adj u v), hdec]
    fin_cases u <;> fin_cases v
    · simp
    · simp
    · simp
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
        decide_eq_true_eq]
      exact G'.adj_comm 1 0
    · simp
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        decide_eq_true_eq]
      exact G'.adj_comm 2 0
    · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_ne_zero, decide_eq_true_eq]
      exact G'.adj_comm 2 1
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        decide_eq_true_eq]
      exact G'.adj_comm 3 0
    · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_ne_zero, decide_eq_true_eq]
      exact G'.adj_comm 3 1
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, decide_eq_true_eq]
      exact G'.adj_comm 3 2
    · simp
  rw [isDerangementRepresentable_congr iso, hG']
  exact (isDerangementMatrix_fin4WitnessMatrix m).isDerangementRepresentable

/-- Statement of the open order upper-bound conjecture: every finite simple graph `G` not belonging
to the exceptional family `\mathcal{F} = \{\overline{K_2}, \overline{K_3}, P_3\}` satisfies
`\mathrm{drn}(G) ≤ |V(G)|`. -/
def DerangementRepOrderConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ IsExceptionalOrderGraph G → derangementRepNum G ≤ n

/-- Unfolding equation for `DerangementRepOrderConjecture`. -/
theorem derangementRepOrderConjecture_def :
    DerangementRepOrderConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ IsExceptionalOrderGraph G → derangementRepNum G ≤ n) :=
  rfl

/-- Equivalence form of `DerangementRepOrderConjecture` on `Fin n`. -/
@[simp, grind =]
theorem derangementRepOrderConjecture_iff :
    DerangementRepOrderConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ IsExceptionalOrderGraph G → derangementRepNum G ≤ n :=
  Iff.rfl

/-- Equivalence between `DerangementRepOrderConjecture` on `Fin n` and the quantification over all
finite vertex types `V : Type u`. -/
theorem derangementRepOrderConjecture_iff_forall_fintype.{u} :
    DerangementRepOrderConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        ¬ IsExceptionalOrderGraph G → derangementRepNum G ≤ Fintype.card V := by
  rw [derangementRepOrderConjecture_iff]
  constructor
  · intro hConj V _ G hG
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let iso : G ≃g G.comap e.symm := (SimpleGraph.Iso.comap e.symm G).symm
    rw [derangementRepNum_congr iso]
    exact hConj (Fintype.card V) (G.comap e.symm)
      (fun hex ↦ hG ((IsExceptionalOrderGraph.congr iso).mpr hex))
  · intro hAll n G hG
    let iso : G ≃g G.comap ULift.down :=
      { toEquiv := Equiv.ulift.{u}.symm
        map_rel_iff' := Iff.rfl }
    rw [derangementRepNum_congr iso]
    simpa [Fintype.card_ulift, Fintype.card_fin] using
      hAll (ULift.{u} (Fin n)) (G.comap ULift.down)
        (fun hex ↦ hG ((IsExceptionalOrderGraph.congr iso).mpr hex))

/-- Unconditional verification of `DerangementRepOrderConjecture` for all finite graphs of vertex
order `Fintype.card V ≤ 4`: if `¬ IsExceptionalOrderGraph G`, then
`\mathrm{drn}(G) ≤ Fintype.card V`. -/
theorem derangementRepNum_le_card_of_card_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V ≤ 4) (hG : ¬ IsExceptionalOrderGraph G) :
    derangementRepNum G ≤ Fintype.card V := by
  rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 ∨
      Fintype.card V = 3 ∨ Fintype.card V = 4) with h0 | h1 | h2 | h3 | h4
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    simp
  · rw [h1]
    exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_one_of_card_eq_one G h1)
  · rw [h2]
    have hrep : IsDerangementRepresentable G 2 := by
      by_contra hnot
      exact hG (Or.inl ((not_isDerangementRepresentable_two_iff h2).mp hnot))
    exact derangementRepNum_le_of_isDerangementRepresentable hrep
  · rw [h3]
    have hrep : IsDerangementRepresentable G 3 := by
      by_contra hnot
      exact hG (Or.inr ((not_isDerangementRepresentable_three_iff h3).mp hnot))
    exact derangementRepNum_le_of_isDerangementRepresentable hrep
  · rw [h4]
    exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_four_of_card_eq_four G h4)

end SmallOrdersAndConjecture

/-! ### Upward derangement representability for `K_n` and `\overline{K_n}` -/

section UpwardRepresentability

/-- Predicate that a simple graph `G` is derangement `k`-representable for every positive integer
`k ≥ \mathrm{drn}(G)`. -/
def IsUpwardDerangementRepresentable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → derangementRepNum G ≤ k → IsDerangementRepresentable G k

/-- Unfolding equation for `IsUpwardDerangementRepresentable`. -/
theorem isUpwardDerangementRepresentable_def {V : Type*} (G : SimpleGraph V) :
    IsUpwardDerangementRepresentable G =
      (∀ k : ℕ, 1 ≤ k → derangementRepNum G ≤ k → IsDerangementRepresentable G k) :=
  rfl

/-- Characterization of `IsUpwardDerangementRepresentable` by derangement `k`-representability for
all `k ≥ \mathrm{drn}(G)` with `1 ≤ k`. -/
@[simp, grind =]
theorem isUpwardDerangementRepresentable_iff {V : Type*} {G : SimpleGraph V} :
    IsUpwardDerangementRepresentable G ↔
      ∀ k : ℕ, 1 ≤ k → derangementRepNum G ≤ k → IsDerangementRepresentable G k :=
  Iff.rfl

/-- Graph isomorphism preserves `IsUpwardDerangementRepresentable`. -/
theorem IsUpwardDerangementRepresentable.congr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsUpwardDerangementRepresentable G ↔ IsUpwardDerangementRepresentable H := by
  simp only [isUpwardDerangementRepresentable_iff, derangementRepNum_congr e,
    isDerangementRepresentable_congr e]

/-- Every Latin rectangle `R : V → Fin k → Fin k` with `1 ≤ k` is a derangement `k`-representation
array of the complete graph `(⊤ : SimpleGraph V)`. -/
theorem isDerangementMatrix_top_of_isLatinRectangle {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {R : V → Fin k → Fin k} (hR : IsLatinRectangle R) :
    IsDerangementMatrix (⊤ : SimpleGraph V) R := by
  let j₀ : Fin k := ⟨0, hk⟩
  rw [isDerangementMatrix_iff]
  refine ⟨hR.row_injective, fun v u hEq ↦ hR.col_injective j₀ (congr_fun hEq j₀), fun v u ↦ ?_⟩
  simp only [SimpleGraph.top_adj]
  exact ⟨fun hne j ↦ (hR.col_injective j).ne hne,
    fun hall hEq ↦ hall j₀ (congrArg (fun x ↦ R x j₀) hEq)⟩

/-- If `1 ≤ k` and `R : V → Fin k → Fin k` is a Latin rectangle, then `(⊤ : SimpleGraph V)` is
derangement `k`-representable. -/
theorem isDerangementRepresentable_top_of_isLatinRectangle {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {R : V → Fin k → Fin k} (hR : IsLatinRectangle R) :
    IsDerangementRepresentable (⊤ : SimpleGraph V) k :=
  (isDerangementMatrix_top_of_isLatinRectangle hk hR).isDerangementRepresentable

/-- Every finite complete graph `(⊤ : SimpleGraph V)` is derangement `k`-representable whenever
`1 ≤ k` and `Fintype.card V ≤ k`. -/
theorem isDerangementRepresentable_top_of_card_le {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hle : Fintype.card V ≤ k) :
    IsDerangementRepresentable (⊤ : SimpleGraph V) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [Fintype.card_fin] using hle : Fintype.card V ≤ Fintype.card (Fin (m + 1)))
  exact isDerangementRepresentable_top_of_isLatinRectangle (Nat.le_add_left 1 m)
    ((LatinSquare.add (Fin (m + 1))).isLatinRectangle.comp_injective emb.injective)

/-- Every finite complete graph `(⊤ : SimpleGraph V)` is upward derangement-representable: it
admits a derangement `k`-representation for all `k ≥ \mathrm{drn}(⊤)` with `1 ≤ k`. -/
theorem isUpwardDerangementRepresentable_top (V : Type*) [Finite V] :
    IsUpwardDerangementRepresentable (⊤ : SimpleGraph V) := by
  cases nonempty_fintype V
  intro k hk hdrn
  rw [derangementRepNum_top, Nat.card_eq_fintype_card] at hdrn
  exact isDerangementRepresentable_top_of_card_le hk hdrn

/-- Every finite edgeless graph `(⊥ : SimpleGraph V)` is upward derangement-representable: it
admits a derangement `k`-representation for all `k ≥ \mathrm{drn}(⊥)` with `1 ≤ k`. -/
theorem isUpwardDerangementRepresentable_bot (V : Type*) [Finite V] :
    IsUpwardDerangementRepresentable (⊥ : SimpleGraph V) := by
  cases nonempty_fintype V
  intro k hk hdrn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine isDerangementRepresentable_bot_succ_of_card_le_factorial ?_
  by_cases h0 : Fintype.card V = 0
  · omega
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hd1 : 1 ≤ derangementRepNum (⊥ : SimpleGraph V) := one_le_derangementRepNum _
    have hcard_le := card_le_factorial_pred_of_isDerangementRepresentable_bot hd1
      (isDerangementRepresentable_derangementRepNum _)
    exact hcard_le.trans (Nat.factorial_le (by omega))

end UpwardRepresentability

end Papers.arxiv_2404_13424
