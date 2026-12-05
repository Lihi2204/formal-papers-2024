module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Huang, Yusuke Kobayashi, Yaping Mao,
   Bo Ning, Xiumin Wang, "On the two problems in Ramsey achievement games", arXiv:2408.01479,
   https://arxiv.org/abs/2408.01479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PositionalGame.DiscrepancyGame
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2408_01479.TreeBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# AKSS Discrepancy Specialization and Tight Bounds for Unbiased Star Achievement

Formalization of Section 2.1's discrepancy-game specialization (`\label{th-Alon}` and
`\label{th-Star-bounds}`) from Huang–Kobayashi–Mao–Ning–Wang,
"On the two problems in Ramsey achievement games" (`arXiv:2408.01479`).

## Main declarations

- `Papers.arxiv_2408_01479.th_alon`, `Papers.arxiv_2408_01479.th_alon_sqrt`,
  `Papers.arxiv_2408_01479.th_alon_hypergraph`,
  `Papers.arxiv_2408_01479.th_alon_hypergraph_sqrt`:
  Theorem `\label{th-Alon}` (Alon–Krivelevich–Spencer–Szabó 2005) on finite boards and Mathlib
  `Hypergraph`s.
- `Papers.arxiv_2408_01479.th_alon_reversed_sqrt_counterexample`,
  `Papers.arxiv_2408_01479.th_alon_hypergraph_reversed_sqrt_counterexample`:
  explicit `Fin 4` counterexamples disproving the reversed inequality
  `b_j ≤ √(2 * ln(2 * m) * |e_j|)` printed in `\label{th-Alon}`.
- `Papers.arxiv_2408_01479.star_not_biasedWeakGraphWins_of_lt_bound`,
  `Papers.arxiv_2408_01479.star_not_biasedStrongGraphWins_of_lt_bound`:
  parity-free Breaker lower bound showing Alice cannot achieve `K_{1, n-1}` on `K_N` when
  `N < 2 * n - 2 - √((4 * n - 8) * ln(4 * n - 4))`.
- `Papers.arxiv_2408_01479.star_achievementNum_le`,
  `Papers.arxiv_2408_01479.star_achievementNum_lt_top`:
  Corollary `\label{cor3-1}` specialization `a(K_{1, n-1}) ≤ 2 * n - 2`.
- `Papers.arxiv_2408_01479.star_tight_bounds_weak_and_strong`,
  `Papers.arxiv_2408_01479.star_tight_bounds`:
  Theorem `\label{th-Star-bounds}`,
  `2 * n - 2 - √((4 * n - 8) * ln(4 * n - 4)) ≤ a*(K_{1, n-1}) ≤ a(K_{1, n-1}) ≤ 2 * n - 2`
  for `n ≥ 3`, in both `EReal`/`ℕ∞` and attained `ℕ`-witness forms.

## Source correspondence

- `main.tex` (`arXiv:2408.01479`, lines 438–482):
  - Theorem `\label{th-Alon}`: `th_alon`, `th_alon_sqrt`, `th_alon_hypergraph`,
    `th_alon_hypergraph_sqrt`, `th_alon_reversed_sqrt_counterexample`,
    `th_alon_hypergraph_reversed_sqrt_counterexample`.
  - Theorem `\label{th-Star-bounds}`: `star_not_biasedWeakGraphWins_of_lt_bound`,
    `star_achievementNum_le`, `star_tight_bounds_weak_and_strong`, `star_tight_bounds`.

## Formalization Notes

- In `\label{th-Alon}` (`main.tex`, lines 452–453), the inequality
  in the second sentence is printed reversed as `b_j ≤ √(2 ln(2m) |e_j|)` instead of
  `b_j ≥ √(2 ln(2m) |e_j|)`. `th_alon_sqrt` and `th_alon_hypergraph_sqrt` formalize the corrected
  lower bound `√(2 ln(2m) |e_j|) ≤ b_j`, while `th_alon_reversed_sqrt_counterexample` and
  `th_alon_hypergraph_reversed_sqrt_counterexample` refute the printed reversed inequality.
- In the proof of `\label{th-Star-bounds}` (lines 468–481), the even-`N.choose 2` parity
  reduction drops two edges `{e, f}` and still invokes Balancer-first `th-Alon` after Alice's
  first move; here we prove the same bound directly without parity case-splitting via the
  one-sided AKSS potential theorem `Combinatorics.balancerLowerWins_of_sum_exp_le_one`.
-/

public section

namespace Papers.arxiv_2408_01479

open Combinatorics SimpleGraph
open scoped ENNReal

/-! ### 1. Alon–Krivelevich–Spencer–Szabó Theorem and Erratum Witnesses -/

section AlonDiscrepancy

/-- **Theorem (`\label{th-Alon}`, exponential-sum form)**: on a finite board `B` of even
cardinality with nonempty intersections `e i ∩ B` and nonnegative targets `b i ≥ 0`, if
`∑ i, Real.exp (-(b i)^2 / (2 * ((e i ∩ B).card : ℝ))) ≤ 1 / 2`, then Balancer wins the
two-sided discrepancy game `(B, e, b)`. -/
theorem th_alon {X : Type*} [DecidableEq X] {ι : Type*} [Fintype ι]
    (B : Finset X) (hEven : Even B.card) (e : ι → Finset X) (b : ι → ℝ)
    (hNonempty : ∀ i, (e i ∩ B).Nonempty) (hb : ∀ i, 0 ≤ b i)
    (hSum : ∑ i, Real.exp (-(b i) ^ 2 / (2 * ((e i ∩ B).card : ℝ))) ≤ 1 / 2) :
    BalancerWins B e b :=
  balancerWins_of_sum_exp_le_half B hEven e b hNonempty hb hSum

/-- **Theorem (`\label{th-Alon}`, corrected logarithmic-threshold form)**: on a finite board `B`
of even cardinality with nonempty intersections `e i ∩ B`, if
`Real.sqrt (2 * Real.log (2 * Fintype.card ι) * ((e i ∩ B).card : ℝ)) ≤ b i` for all `i`, then
Balancer wins `(B, e, b)`. -/
theorem th_alon_sqrt {X : Type*} [DecidableEq X] {ι : Type*} [Fintype ι]
    (B : Finset X) (hEven : Even B.card) (e : ι → Finset X) (b : ι → ℝ)
    (hNonempty : ∀ i, (e i ∩ B).Nonempty)
    (hBound : ∀ i,
      Real.sqrt (2 * Real.log (2 * (Fintype.card ι : ℝ)) * ((e i ∩ B).card : ℝ)) ≤ b i) :
    BalancerWins B e b :=
  balancerWins_of_sqrt_two_mul_log_le B hEven e b hNonempty hBound

/-- **Theorem (`\label{th-Alon}`, hypergraph form)**: for a Mathlib `Hypergraph X` with finite
vertex set of even cardinality and nonempty hyperedges, if
`∑ᶠ e ∈ H.edgeSet, Real.exp (-(b e)^2 / (2 * e.ncard)) ≤ 1 / 2`, then Balancer wins the
discrepancy game on `H`. -/
theorem th_alon_hypergraph {X : Type*} [DecidableEq X]
    {H : Hypergraph X} (hV : H.vertexSet.Finite) (hEven : Even H.vertexSet.ncard)
    (hNonempty : ∀ e ∈ H.edgeSet, e.Nonempty) (b : Set X → ℝ)
    (hb : ∀ e ∈ H.edgeSet, 0 ≤ b e)
    (hSum : (∑ᶠ e ∈ H.edgeSet, Real.exp (-(b e) ^ 2 / (2 * (e.ncard : ℝ)))) ≤ 1 / 2) :
    BalancerWins hV.toFinset
      (fun f : H.edgeSet ↦ (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.2)).toFinset)
      (fun f : H.edgeSet ↦ b f.1) :=
  balancerWins_hypergraph_of_sum_exp_le_half hV hEven hNonempty b hb hSum

/-- **Theorem (`\label{th-Alon}`, corrected hypergraph logarithmic-threshold form)**: for a Mathlib
`Hypergraph X` with finite vertex set of even cardinality and nonempty hyperedges, if
`Real.sqrt (2 * Real.log (2 * H.edgeSet.ncard) * e.ncard) ≤ b e` for every `e ∈ H.edgeSet`, then
Balancer wins the discrepancy game on `H`. -/
theorem th_alon_hypergraph_sqrt {X : Type*} [DecidableEq X]
    {H : Hypergraph X} (hV : H.vertexSet.Finite) (hEven : Even H.vertexSet.ncard)
    (hNonempty : ∀ e ∈ H.edgeSet, e.Nonempty) (b : Set X → ℝ)
    (hBound : ∀ e ∈ H.edgeSet,
      Real.sqrt (2 * Real.log (2 * (H.edgeSet.ncard : ℝ)) * (e.ncard : ℝ)) ≤ b e) :
    BalancerWins hV.toFinset
      (fun f : H.edgeSet ↦ (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.2)).toFinset)
      (fun f : H.edgeSet ↦ b f.1) := by
  classical
  have hE : H.edgeSet.Finite := hV.powerset.subset H.edgeSet_subset_powerset_vertexSet
  let _ : Fintype H.edgeSet := hE.fintype
  have hEven' : Even hV.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card H.vertexSet hV]
  let ef : H.edgeSet → Finset X :=
    fun f ↦ (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.2)).toFinset
  have hInter : ∀ f, ef f ∩ hV.toFinset = ef f := fun f ↦ Finset.inter_eq_left.mpr fun x hx ↦
    (Set.Finite.mem_toFinset _).mpr
      (H.subset_vertexSet_of_mem_edgeSet f.2 ((Set.Finite.mem_toFinset _).mp hx))
  have hCardE : Fintype.card H.edgeSet = H.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card H.edgeSet hE, ← Fintype.card_coe hE.toFinset]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ (Set.Finite.mem_toFinset hE).symm)
  refine th_alon_sqrt hV.toFinset hEven' ef (fun f ↦ b f.1)
    (fun f ↦ by
      rw [hInter f]
      obtain ⟨x, hx⟩ := hNonempty f.1 f.2
      exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩) ?_
  intro f
  have hCardF : (ef f ∩ hV.toFinset).card = f.1.ncard := by
    rw [hInter f, ← Set.ncard_eq_toFinset_card f.1
      (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.2))]
  rw [hCardF, hCardE]
  exact hBound f.1 f.2

/-- **Erratum witness for `\label{th-Alon}`**: disproves the reversed inequality
`b j ≤ Real.sqrt (2 * Real.log (2 * m) * |e j|)` printed in the source (`m = 2` edges `{0, 1}`
and `{0, 2}` on `Fin 4` with `b ≡ 1`). -/
theorem th_alon_reversed_sqrt_counterexample :
    ∃ (e : Fin 2 → Finset (Fin 4)) (b : Fin 2 → ℝ),
      Even (Finset.univ : Finset (Fin 4)).card ∧
      (∀ i, (e i ∩ Finset.univ).Nonempty) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, b i ≤ Real.sqrt (2 * Real.log (2 * (Fintype.card (Fin 2) : ℝ)) *
        ((e i ∩ Finset.univ).card : ℝ))) ∧
      ¬ BalancerWins (Finset.univ : Finset (Fin 4)) e b :=
  not_balancerWins_reversed_sqrt_fin_four

private lemma balancerWinsFrom_reindex {X : Type*} [DecidableEq X] {ι ι' : Type*}
    (σ : ι ≃ ι') {B : Finset X} {e : ι → Finset X} {e' : ι' → Finset X}
    {b : ι → ℝ} {b' : ι' → ℝ} (he : ∀ i, e i = e' (σ i)) (hb : ∀ i, b i = b' (σ i))
    {P N : Finset X} (h : BalancerWinsFrom B e' b' P N) : BalancerWinsFrom B e b P N := by
  induction h with
  | empty hEmp hBound =>
    exact .empty hEmp fun i ↦ by simpa [he i, hb i] using hBound (σ i)
  | step u hu hLast _ ih =>
    exact .step u hu (fun hEmp i ↦ by simpa [he i, hb i] using hLast hEmp (σ i)) ih

private lemma not_balancerWins_fin_four_pair :
    ¬ BalancerWins (Finset.univ : Finset (Fin 4))
      (fun i : Fin 2 ↦ if i = 0 then {0, 1} else {0, 2}) (fun _ ↦ 1) := by
  rw [balancerWins_def]; intro hW; cases hW with
  | empty hEmp _ => exact Finset.notMem_empty (0 : Fin 4) (hEmp ▸ by decide)
  | step u _ _ hNext2 =>
    let opp : Fin 4 → Fin 4 :=
      fun x ↦ if x = 0 then 3 else if x = 1 then 2 else if x = 2 then 1 else 0
    have hPair : opp u ∈ Finset.univ \ (insert u ∅ ∪ ∅) := by fin_cases u <;> decide
    cases hNext2 (opp u) hPair with
    | empty hEmp _ => fin_cases u <;> revert hEmp <;> decide
    | step u' hu' _ hNext4 =>
      have hPair' : opp u' ∈ Finset.univ \ (insert u' {u} ∪ {opp u}) := by
        fin_cases u <;> fin_cases u' <;> simp [opp] at hu' ⊢
      cases hNext4 (opp u') hPair' with
      | empty _ hB =>
        have hNot {P N s : Finset (Fin 4)}
            (h : (P ∩ s).card + 2 ≤ (N ∩ s).card ∨ (N ∩ s).card + 2 ≤ (P ∩ s).card) :
            ¬ (|discrepancy P N s| ≤ 1) := fun hLe ↦ by
          rw [discrepancy_def, abs_le] at hLe
          rcases h with h | h <;> have := Nat.cast_le (α := ℝ).mpr h <;> push_cast at * <;> linarith
        fin_cases u <;> fin_cases u' <;> simp [opp] at hu'
        all_goals first | exact hNot (by decide) (hB 0) | exact hNot (by decide) (hB 1)
      | step v'' hv'' _ _ =>
        fin_cases u <;> fin_cases u' <;> simp [opp] at hu' hv'' <;> fin_cases v'' <;> simp at hv''

/-- **Erratum witness for `\label{th-Alon}` (hypergraph form)**: constructs an explicit
`Hypergraph (Fin 4)` with `4` vertices and `2` edges (`{0, 1}` and `{0, 2}`) and target
`b ≡ 1` satisfying `0 ≤ b e ≤ Real.sqrt (2 * Real.log (2 * H.edgeSet.ncard) * e.ncard)` where
Balancer loses. -/
theorem th_alon_hypergraph_reversed_sqrt_counterexample :
    ∃ (H : Hypergraph (Fin 4)) (hV : H.vertexSet.Finite) (b : Set (Fin 4) → ℝ),
      Even H.vertexSet.ncard ∧
      (∀ e ∈ H.edgeSet, e.Nonempty) ∧ (∀ e ∈ H.edgeSet, 0 ≤ b e) ∧
      (∀ e ∈ H.edgeSet,
        b e ≤ Real.sqrt (2 * Real.log (2 * (H.edgeSet.ncard : ℝ)) * (e.ncard : ℝ))) ∧
      ¬ BalancerWins hV.toFinset
        (fun f : H.edgeSet ↦ (hV.subset (H.subset_vertexSet_of_mem_edgeSet f.2)).toFinset)
        (fun f : H.edgeSet ↦ b f.1) := by
  classical
  let e₀ : Set (Fin 4) := {(0 : Fin 4), 1}
  let e₁ : Set (Fin 4) := {(0 : Fin 4), 2}
  have heNe : e₀ ≠ e₁ := by
    intro hEq
    have hMem : (1 : Fin 4) ∈ e₁ := hEq ▸ (by simp [e₀])
    simp [e₁] at hMem
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {e₀, e₁}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let b : Set (Fin 4) → ℝ := fun _ ↦ 1
  have hV : H.vertexSet.Finite := Set.finite_univ
  have hEven : Even H.vertexSet.ncard := ⟨2, by simp [H]⟩
  have hNe : ∀ e ∈ H.edgeSet, e.Nonempty := by
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | he1
    · exact ⟨0, by simp [e₀]⟩
    · obtain rfl := Set.mem_singleton_iff.mp he1
      exact ⟨0, by simp [e₁]⟩
  have hEdgeCard : H.edgeSet.ncard = 2 := by simpa [H] using Set.ncard_pair heNe
  have hBound : ∀ e ∈ H.edgeSet,
      b e ≤ Real.sqrt (2 * Real.log (2 * (H.edgeSet.ncard : ℝ)) * (e.ncard : ℝ)) := by
    intro e he
    have heCard : e.ncard = 2 := by
      rcases Set.mem_insert_iff.mp he with rfl | he1
      · exact Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)
      · obtain rfl := Set.mem_singleton_iff.mp he1
        exact Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2)
    rw [hEdgeCard, heCard]
    refine Real.le_sqrt_of_sq_le ?_
    have hLog4 : Real.log (2 * ((2 : ℕ) : ℝ)) = 2 * Real.log 2 := by norm_num [← Real.log_four_eq]
    have hGt := Real.log_two_gt_d9
    rw [hLog4]
    norm_num [b]
    nlinarith
  refine ⟨H, hV, b, hEven, hNe, fun _ _ ↦ by norm_num [b], hBound, fun hW ↦ ?_⟩
  let σ : Fin 2 ≃ H.edgeSet :=
    { toFun := fun i ↦ if i = 0 then ⟨e₀, by simp [H]⟩ else ⟨e₁, by simp [H]⟩
      invFun := fun f ↦ if f.1 = e₀ then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [heNe.symm]
      right_inv := fun ⟨f, hf⟩ ↦ by
        rcases Set.mem_insert_iff.mp hf with rfl | hf1
        · simp
        · obtain rfl := Set.mem_singleton_iff.mp hf1
          simp [heNe.symm] }
  have hToUniv : hV.toFinset = (Finset.univ : Finset (Fin 4)) := by ext x; simp [H]
  have hEdgeEq : ∀ i : Fin 2,
      (if i = 0 then ({0, 1} : Finset (Fin 4)) else {0, 2}) =
        (hV.subset (H.subset_vertexSet_of_mem_edgeSet (σ i).2)).toFinset := fun i ↦ by
    fin_cases i <;> ext x <;> simp [σ, e₀, e₁]
  rw [hToUniv] at hW
  exact not_balancerWins_fin_four_pair
    ((balancerWins_def _ _ _).mpr
      (balancerWinsFrom_reindex σ hEdgeEq (fun _ ↦ rfl) ((balancerWins_def _ _ _).mp hW)))

end AlonDiscrepancy

/-! ### 2. Parity-Free AKSS Lower Bound for Stars -/

section StarDiscrepancyLowerBound

private lemma two_lt_sqrt_star_log {n : ℕ} (hn : 3 ≤ n) :
    2 < Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogLe : Real.log 8 ≤ Real.log (4 * (n : ℝ) - 4) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hLog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hLogGt : 2 < Real.log (4 * (n : ℝ) - 4) := by
    linarith [Real.log_two_gt_d9]
  have hProd : (2 : ℝ) ^ 2 < (4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4) := by
    nlinarith
  exact Real.lt_sqrt_of_sq_lt hProd

mutual
private lemma makerWins_erase_of_insert {X : Type*} [DecidableEq X]
    (B : Finset X) (ℱ : Set (Finset X)) (e₁ : X) :
    ∀ k : ℕ, ∀ D S : Finset X, e₁ ∉ D → e₁ ∉ S →
      MakerWins B ℱ k (insert e₁ D) S →
      MakerWins (B.erase e₁) {T : Finset X | insert e₁ T ∈ ℱ} k D S
  | 0, D, S, _, _, h => by
    rw [makerWins_zero_iff] at h ⊢
    exact h
  | k + 1, D, S, he₁D, he₁S, h => by
    rcases makerWins_succ_iff.mp h with hDone | ⟨v, hv, hNext⟩
    · exact MakerWins.done hDone
    · have hvMem := Finset.mem_sdiff.mp hv
      have hvNotU := hvMem.2
      have hvNe : v ≠ e₁ := fun hEq ↦
        hvNotU (Finset.mem_union_left _ (hEq ▸ Finset.mem_insert_self _ _))
      have hvD : v ∉ D := fun hMem ↦
        hvNotU (Finset.mem_union_left _ (Finset.mem_insert_of_mem hMem))
      have hvS : v ∉ S := fun hMem ↦ hvNotU (Finset.mem_union_right _ hMem)
      have hv' : v ∈ B.erase e₁ \ (D ∪ S) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvNe, hvMem.1⟩,
          fun hU ↦ (Finset.mem_union.mp hU).elim hvD hvS⟩
      have he₁VD : e₁ ∉ insert v D := fun hMem ↦
        (Finset.mem_insert.mp hMem).elim (fun hEq ↦ hvNe hEq.symm) he₁D
      rw [Finset.insert_comm v e₁ D] at hNext
      exact MakerWins.step v hv'
        (makerWinsAfterBreaker_erase_of_insert_aux B ℱ e₁ k (insert v D) S he₁VD he₁S hNext)

private lemma makerWinsAfterBreaker_erase_of_insert_aux {X : Type*} [DecidableEq X]
    (B : Finset X) (ℱ : Set (Finset X)) (e₁ : X) :
    ∀ k : ℕ, ∀ D S : Finset X, e₁ ∉ D → e₁ ∉ S →
      MakerWinsAfterBreaker B ℱ k (insert e₁ D) S →
      MakerWinsAfterBreaker (B.erase e₁) {T : Finset X | insert e₁ T ∈ ℱ} k D S
  | k, D, S, he₁D, he₁S, h => by
    rcases makerWinsAfterBreaker_iff.mp h with hDone | ⟨hne, hNext⟩
    · exact MakerWinsAfterBreaker.done hDone
    · have hSdiffEq : B.erase e₁ \ (D ∪ S) = B \ (insert e₁ D ∪ S) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        tauto
      refine MakerWinsAfterBreaker.step (hSdiffEq ▸ hne) fun s hs ↦ ?_
      have hsOld : s ∈ B \ (insert e₁ D ∪ S) := hSdiffEq ▸ hs
      have hsNe : s ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hs).1).1
      have he₁S' : e₁ ∉ insert s S := fun hMem ↦
        (Finset.mem_insert.mp hMem).elim (fun hEq ↦ hsNe hEq.symm) he₁S
      exact makerWins_erase_of_insert B ℱ e₁ k D (insert s S) he₁D he₁S' (hNext s hsOld)
end

private lemma makerWinsAfterBreaker_erase_of_insert {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {m : ℕ} {e₁ : X}
    (h : MakerWinsAfterBreaker B ℱ m {e₁} ∅) :
    IsUpperSet {T : Finset X | insert e₁ T ∈ ℱ} ∧
      MakerWinsAfterBreaker (B.erase e₁) {T : Finset X | insert e₁ T ∈ ℱ} m ∅ ∅ := by
  refine ⟨fun S T hST hS ↦ hℱ (Finset.insert_subset_insert e₁ hST) hS, ?_⟩
  exact makerWinsAfterBreaker_erase_of_insert_aux B ℱ e₁ m ∅ ∅
    (Finset.notMem_empty e₁) (Finset.notMem_empty e₁) (by simpa using h)

private lemma incident_inter_erase_eq {N : ℕ} (e₁ : Sym2 (Fin N)) (v : Fin N) :
    incidentEdgeFinset N v ∩ (completeEdgeBoard N).erase e₁ =
      (incidentEdgeFinset N v).erase e₁ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase]
  exact ⟨fun ⟨hxInc, hNe, _⟩ ↦ ⟨hNe, hxInc⟩,
    fun ⟨hNe, hxInc⟩ ↦ ⟨hxInc, hNe, incidentEdgeFinset_subset_completeEdgeBoard N v hxInc⟩⟩

private lemma card_incident_inter_erase {N : ℕ} (e₁ : Sym2 (Fin N)) (v : Fin N) :
    (incidentEdgeFinset N v ∩ (completeEdgeBoard N).erase e₁).card =
      if e₁ ∈ incidentEdgeFinset N v then N - 2 else N - 1 := by
  rw [incident_inter_erase_eq]
  by_cases hMem : e₁ ∈ incidentEdgeFinset N v
  · simp only [hMem, ↓reduceIte, Finset.card_erase_of_mem hMem, card_incidentEdgeFinset]
    omega
  · simp only [hMem, ↓reduceIte, Finset.erase_eq_of_notMem hMem, card_incidentEdgeFinset]

private lemma discrepancy_sdiff_eq {X : Type*} [DecidableEq X] {B S e : Finset X}
    (hSB : S ⊆ B) :
    discrepancy S (B \ S) e = 2 * ((S ∩ e).card : ℝ) - ((e ∩ B).card : ℝ) := by
  have hDisj : Disjoint (S ∩ e) ((B \ S) ∩ e) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₂).1).2 (Finset.mem_inter.mp hx₁).1
  have hUnion : (S ∩ e) ∪ ((B \ S) ∩ e) = e ∩ B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨fun h ↦ h.elim (fun ⟨hxS, hxe⟩ ↦ ⟨hxe, hSB hxS⟩)
      (fun ⟨⟨hxB, _⟩, hxe⟩ ↦ ⟨hxe, hxB⟩), fun ⟨hxe, hxB⟩ ↦ ?_⟩
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hxS, hxe⟩
    · exact Or.inr ⟨⟨hxB, hxS⟩, hxe⟩
  have hSum : (S ∩ e).card + ((B \ S) ∩ e).card = (e ∩ B).card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hSumR : ((S ∩ e).card : ℝ) + (((B \ S) ∩ e).card : ℝ) = ((e ∩ B).card : ℝ) := by
    exact_mod_cast hSum
  rw [discrepancy_def]
  linarith

/-- Parity-free lower bound (`≤` threshold) via `Combinatorics.balancerLowerWins_of_sum_exp_le_one`:
for `n ≥ 3` and any `N : ℕ` satisfying
`(N : ℝ) ≤ 2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4))`,
Alice cannot win the `(1, 1)` weak achievement game for `K_{1, n-1}` on `K_N`. -/
theorem star_not_biasedWeakGraphWins_of_le_bound {n N : ℕ} (hn : 3 ≤ n)
    (hN : (N : ℝ) ≤
      2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4))) :
    ¬ BiasedWeakGraphWins 1 1 N (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) := by
  by_cases hNSmall : N < n
  · exact not_biasedWeakGraphWins_of_lt_card
      (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) (by simpa [Fintype.card_fin] using hNSmall)
  · have hNGeN : n ≤ N := Nat.le_of_not_lt hNSmall
    have hSqrtGt2 : 2 < Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) :=
      two_lt_sqrt_star_log hn
    have hNLt2n4 : (N : ℝ) < 2 * (n : ℝ) - 4 := by linarith
    have hNLtNat : N + 4 < 2 * n := by exact_mod_cast (by linarith : (N : ℝ) + 4 < 2 * (n : ℝ))
    have hn4 : 4 ≤ n := by omega
    have hN4 : 4 ≤ N := by omega
    have hNLe2n5 : N ≤ 2 * n - 5 := by omega
    intro hWin
    let ℱ : Set (Finset (Sym2 (Fin N))) :=
      graphAchievementFamily N (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n))
    rw [biasedWeakGraphWins_def, ← completeEdgeBoard_def N,
      biasedWeakWins_one_one_iff_exists_makerWins] at hWin
    obtain ⟨k, hk⟩ := hWin
    have hEmptyNotMem : (∅ : Finset (Sym2 (Fin N))) ∉ ℱ := by
      rw [mem_graphAchievementFamily_starGraph_iff (by omega : 2 ≤ n)]
      rintro ⟨v, hv⟩
      simp only [colorDegree_empty] at hv
      omega
    rcases makerWins_iff.mp hk with hEmp | ⟨m, _, e₁, _, hAfter⟩
    · exact hEmptyNotMem hEmp
    · let B : Finset (Sym2 (Fin N)) := (completeEdgeBoard N).erase e₁
      let e : Fin N → Finset (Sym2 (Fin N)) := incidentEdgeFinset N
      let b : Fin N → ℝ :=
        fun v ↦ Real.sqrt (2 * ((e v ∩ B).card : ℝ) * Real.log (2 * (N : ℝ)))
      obtain ⟨hℱ', hMaker'⟩ :=
        makerWinsAfterBreaker_erase_of_insert
          (isUpperSet_graphAchievementFamily N (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)))
          hAfter
      have hCardPos : ∀ v : Fin N, 0 < (e v ∩ B).card := fun v ↦ by
        have hC := card_incident_inter_erase e₁ v
        dsimp [e, B]
        split_ifs at hC <;> omega
      have hNonempty : ∀ v : Fin N, (e v ∩ B).Nonempty :=
        fun v ↦ Finset.card_pos.mp (hCardPos v)
      have hLogPos : 0 < Real.log (2 * (N : ℝ)) := by
        refine Real.log_pos ?_
        have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        linarith
      have hbPos : ∀ v : Fin N, 0 < b v := fun v ↦ by
        refine Real.sqrt_pos.mpr ?_
        have hCR : (0 : ℝ) < ((e v ∩ B).card : ℝ) := Nat.cast_pos.mpr (hCardPos v)
        positivity
      have hSum : ∑ v : Fin N, Real.exp (-(b v) ^ 2 / (2 * ((e v ∩ B).card : ℝ))) ≤ 1 := by
        have hTerm : ∀ v : Fin N,
            Real.exp (-(b v) ^ 2 / (2 * ((e v ∩ B).card : ℝ))) = (2 * (N : ℝ))⁻¹ := fun v ↦ by
          have hCR : (0 : ℝ) < ((e v ∩ B).card : ℝ) := Nat.cast_pos.mpr (hCardPos v)
          have hArg : 0 ≤ 2 * ((e v ∩ B).card : ℝ) * Real.log (2 * (N : ℝ)) := by positivity
          have hSq : (b v) ^ 2 = 2 * ((e v ∩ B).card : ℝ) * Real.log (2 * (N : ℝ)) :=
            Real.sq_sqrt hArg
          rw [hSq]
          have hDiv : -(2 * ((e v ∩ B).card : ℝ) * Real.log (2 * (N : ℝ))) /
              (2 * ((e v ∩ B).card : ℝ)) = -Real.log (2 * (N : ℝ)) := by
            field_simp [hCR.ne']
          rw [hDiv, Real.exp_neg, Real.exp_log (by positivity)]
        rw [Finset.sum_congr rfl fun v _ ↦ hTerm v, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hEqHalf : (N : ℝ) * (2 * (N : ℝ))⁻¹ = 1 / 2 := by
          field_simp [hNR.ne']
        linarith
      have hBal : BalancerLowerWins B e b :=
        balancerLowerWins_of_sum_exp_le_one B e b hNonempty hbPos hSum
      refine hBal.not_makerWinsAfterBreaker hℱ' (fun S hSB hSℱ' ↦ ?_) m hMaker'
      obtain ⟨v, hvDeg⟩ :=
        (mem_graphAchievementFamily_starGraph_iff (N := N) (n := n) (by omega)).mp hSℱ'
      have he₁NotS : e₁ ∉ S := fun hMem ↦ (Finset.mem_erase.mp (hSB hMem)).1 rfl
      have hDiscLower : 2 * (n : ℝ) - 2 - (N : ℝ) ≤ discrepancy S (B \ S) (e v) := by
        rw [discrepancy_sdiff_eq hSB, ← colorDegree_def S v]
        have hCardC := card_incident_inter_erase e₁ v
        by_cases he₁v : e₁ ∈ incidentEdgeFinset N v
        · simp only [he₁v, ↓reduceIte] at hCardC
          have hDegInc := colorDegree_insert_of_mem he₁NotS he₁v
          have hReal : (2 * (n : ℝ) - 2) + ((N : ℝ) - 2) ≤
              2 * (colorDegree S v : ℝ) + (N : ℝ) := by
            have hCast : ((2 * n - 2 + (N - 2) : ℕ) : ℝ) ≤
                ((2 * colorDegree S v + N : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by omega)
            push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * n),
              Nat.cast_sub (by omega : 2 ≤ N)] at hCast
            exact hCast
          have hCardEq : ((e v ∩ B).card : ℝ) = (N : ℝ) - 2 := by
            have hCast : ((e v ∩ B).card : ℝ) = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hCardC
            rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at hCast
          rw [hCardEq]
          linarith
        · simp only [he₁v, ↓reduceIte] at hCardC
          have hDegEq := colorDegree_insert_of_notMem (S := S) he₁v
          have hReal : (2 * (n : ℝ) - 2) + ((N : ℝ) - 1) ≤
              2 * (colorDegree S v : ℝ) + (N : ℝ) := by
            have hCast : ((2 * n - 2 + (N - 1) : ℕ) : ℝ) ≤
                ((2 * colorDegree S v + N : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by omega)
            push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * n),
              Nat.cast_sub (by omega : 1 ≤ N)] at hCast
            exact hCast
          have hCardEq : ((e v ∩ B).card : ℝ) = (N : ℝ) - 1 := by
            have hCast : ((e v ∩ B).card : ℝ) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hCardC
            rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hCast
          rw [hCardEq]
          linarith
      have hbLtSqrt : b v < Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) := by
        have hCardLe : (e v ∩ B).card ≤ N - 1 := by
          have hC := card_incident_inter_erase e₁ v
          dsimp [e, B]
          split_ifs at hC <;> omega
        have hCardLeR : ((e v ∩ B).card : ℝ) ≤ (N : ℝ) - 1 := by
          have hCast : ((e v ∩ B).card : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hCardLe
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hCast
        have hNLeR : (N : ℝ) ≤ 2 * (n : ℝ) - 5 := by
          have hCast : (N : ℝ) ≤ ((2 * n - 5 : ℕ) : ℝ) := Nat.cast_le.mpr hNLe2n5
          rwa [Nat.cast_sub (by omega : 5 ≤ 2 * n), Nat.cast_mul] at hCast
        have hCoeffLt : 2 * ((e v ∩ B).card : ℝ) < 4 * (n : ℝ) - 8 := by linarith
        have hLogLt : Real.log (2 * (N : ℝ)) < Real.log (4 * (n : ℝ) - 4) :=
          Real.log_lt_log (by positivity) (by linarith)
        have hArgLt : 2 * ((e v ∩ B).card : ℝ) * Real.log (2 * (N : ℝ)) <
            (4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4) := by
          have hPosCoeff : 0 < 2 * ((e v ∩ B).card : ℝ) := by
            have := Nat.cast_pos (α := ℝ).mpr (hCardPos v)
            linarith
          have hStep1 : 2 * ((e v ∩ B).card : ℝ) * Real.log (2 * (N : ℝ)) <
              2 * ((e v ∩ B).card : ℝ) * Real.log (4 * (n : ℝ) - 4) :=
            mul_lt_mul_of_pos_left hLogLt hPosCoeff
          have hLogBigPos : 0 < Real.log (4 * (n : ℝ) - 4) := hLogPos.trans hLogLt
          have hStep2 : 2 * ((e v ∩ B).card : ℝ) * Real.log (4 * (n : ℝ) - 4) <
              (4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4) :=
            mul_lt_mul_of_pos_right hCoeffLt hLogBigPos
          exact hStep1.trans hStep2
        exact Real.sqrt_lt_sqrt (by positivity) hArgLt
      refine ⟨v, ?_⟩
      linarith

/-- Parity-free lower bound (`<` threshold) for `BiasedWeakGraphWins 1 1 N (starGraph 0)`. -/
theorem star_not_biasedWeakGraphWins_of_lt_bound {n N : ℕ} (hn : 3 ≤ n)
    (hN : (N : ℝ) <
      2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4))) :
    ¬ BiasedWeakGraphWins 1 1 N (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) :=
  star_not_biasedWeakGraphWins_of_le_bound hn hN.le

/-- Parity-free lower bound for the strong game `BiasedStrongGraphWins 1 1 N (starGraph 0)`. -/
theorem star_not_biasedStrongGraphWins_of_lt_bound {n N : ℕ} (hn : 3 ≤ n)
    (hN : (N : ℝ) <
      2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4))) :
    ¬ BiasedStrongGraphWins 1 1 N (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) :=
  fun hStrong ↦ star_not_biasedWeakGraphWins_of_lt_bound hn hN hStrong.to_biasedWeakGraphWins

end StarDiscrepancyLowerBound

/-! ### 3. Tight Upper and Lower Bounds for Stars -/

section StarTightBounds

/-- Upper bound on the unbiased achievement number of a star: `a(K_{1, n-1}) ≤ 2n - 2` for `n ≥ 2`
(from Corollary `\label{cor3-1}`). -/
theorem star_achievementNum_le {n : ℕ} (hn : 2 ≤ n) :
    achievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ≤ ((2 * n - 2 : ℕ) : ℕ∞) := by
  have h := (tree_achievementNum_bounds (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n))
    (SimpleGraph.isTree_starGraph _) (by simpa [Fintype.card_fin] using hn)).2
  simpa [Fintype.card_fin] using h

/-- Finiteness of the unbiased achievement number of a star `K_{1, n-1}` for `n ≥ 2`. -/
theorem star_achievementNum_lt_top {n : ℕ} (hn : 2 ≤ n) :
    achievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) < ⊤ :=
  (star_achievementNum_le hn).trans_lt (ENat.natCast_lt_top _)

/-- **Theorem (`\label{th-Star-bounds}`, weak and strong form)**: for every `n ≥ 3`,
`2*n - 2 - √((4*n - 8) * ln(4*n - 4)) ≤ a*(K_{1, n-1}) ≤ a(K_{1, n-1}) ≤ 2*n - 2`. -/
theorem star_tight_bounds_weak_and_strong {n : ℕ} (hn : 3 ≤ n) :
    ((2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) : ℝ) :
        EReal) ≤
      ((weakAchievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) : ℝ≥0∞) : EReal) ∧
    weakAchievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ≤
      achievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ∧
    achievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ≤ ((2 * n - 2 : ℕ) : ℕ∞) := by
  let H := SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)
  have hWeakLe : weakAchievementNum H ≤ achievementNum H := obs_weak_le_strong H
  have hUpper : achievementNum H ≤ ((2 * n - 2 : ℕ) : ℕ∞) := star_achievementNum_le (by omega)
  have hEReal :
      ((2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) : ℝ) :
          EReal) ≤
        ((weakAchievementNum H : ℝ≥0∞) : EReal) := by
    cases hVal : weakAchievementNum H with
    | top => rw [ENat.toENNReal_top]; exact le_top
    | coe N =>
      rw [ENat.toENNReal_coe, ENNReal.toEReal_natCast, ← EReal.coe_natCast, EReal.coe_le_coe_iff]
      refine not_lt.mp fun hLt ↦ ?_
      rw [weakAchievementNum_def] at hVal
      exact star_not_biasedWeakGraphWins_of_lt_bound hn hLt
        (biasedWeakAchievementNum_eq_coe_iff.mp hVal).2.1
  exact ⟨hEReal, hWeakLe, hUpper⟩

/-- **Theorem**: for every `n ≥ 3`,
`2 * n - 2 - Real.sqrt ((4 * n - 8) * Real.log (4 * n - 4)) ≤ a(K_{1, n-1}) ≤ 2 * n - 2`,
stated both in `EReal`/`ℕ∞` and via the attained finite natural number `N = a(K_{1, n-1})`. -/
theorem star_tight_bounds {n : ℕ} (hn : 3 ≤ n) :
    ((2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) : ℝ) :
        EReal) ≤
      ((achievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) : ℝ≥0∞) : EReal) ∧
    achievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ≤ ((2 * n - 2 : ℕ) : ℕ∞) ∧
    ∃ N : ℕ,
      achievementNum (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) = N ∧
      2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) ≤ (N : ℝ) ∧
      N ≤ 2 * n - 2 := by
  let H := SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)
  obtain ⟨_, _, hUpper⟩ := star_tight_bounds_weak_and_strong hn
  obtain ⟨N, hNEq⟩ := ENat.ne_top_iff_exists.mp (star_achievementNum_lt_top (by omega : 2 ≤ n)).ne
  have hEq : achievementNum H = N := hNEq.symm
  have hNLower :
      2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) ≤ (N : ℝ) := by
    refine not_lt.mp fun hLt ↦ ?_
    rw [achievementNum_def] at hEq
    exact star_not_biasedStrongGraphWins_of_lt_bound hn hLt
      (biasedAchievementNum_eq_coe_iff.mp hEq).2.1
  have hNUpper : N ≤ 2 * n - 2 := ENat.natCast_le_natCast.mp (hEq ▸ hUpper)
  have hEReal :
      ((2 * (n : ℝ) - 2 - Real.sqrt ((4 * (n : ℝ) - 8) * Real.log (4 * (n : ℝ) - 4)) : ℝ) :
          EReal) ≤
        ((achievementNum H : ℝ≥0∞) : EReal) := by
    rw [hEq, ENat.toENNReal_coe, ENNReal.toEReal_natCast, ← EReal.coe_natCast,
      EReal.coe_le_coe_iff]
    exact hNLower
  exact ⟨hEReal, hUpper, N, hEq, hNLower, hNUpper⟩

end StarTightBounds

end Papers.arxiv_2408_01479
