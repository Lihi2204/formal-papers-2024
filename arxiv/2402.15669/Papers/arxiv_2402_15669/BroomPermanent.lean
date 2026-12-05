module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.LeafMerging

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Laplacian Permanents and Ratios by Diameter (Lemmas 2.7 and 2.10)

Formalizes the monotonicity and product inequality for `per Q_k`, the Brualdi–Goldwasser
minimum-permanent theorem for trees of diameter at least `k` (Lemma 2.10), and the
minimum-Laplacian-ratio theorem for trees of fixed diameter `k` (Lemma 2.7) from Section 2 of
T. Wu, X. Dong, H.-J. Lai, and X. Zeng, *Solution to an open problem on Laplacian ratio*
(`arXiv:2402.15669v1`, CC BY 4.0).

## Main declarations

* `permanent_qMatrix_pos`, `permanent_qMatrix_strictMono`: positivity and strict monotonicity of
  `per Q_k` (`k ≥ 1`).
* `permanent_qMatrix_mul_ge`, `permanent_qMatrix_mul_eq_iff`: sharp product inequality
  `per Q_{k-1} ≤ per Q_j * per Q_{k-j}` (`0 ≤ j ≤ k`, `2 ≤ k`) with equality iff `j = 1` or
  `j = k - 1`.
* `permanent_lapMatrix_broomGraph_le_of_diam_ge`, `permanent_lapMatrix_eq_broomGraph_iff`:
  Lemma 2.10 (`per L(B(n, k)) ≤ per L(T)` for any `n`-vertex tree `T` of diameter `≥ k ≥ 2`,
  with equality iff `T ≃g B(n, k)`).
* `laplacianRatio_pathGraph_le_of_diam_eq`, `laplacianRatio_eq_pathGraph_iff`:
  Lemma 2.7 (`π(P_{k+1}) ≤ π(T)` for any tree `T` of diameter `k ≥ 1`, with equality iff
  `T ≃g P_{k+1}` or `k = 2` and `T` is a star `S_{m+1}` with `m ≥ 2`).

## Source correspondence

* Section 2 (`lines 281-283`): `laplacianRatio_pathGraph_le_of_diam_eq`,
  `laplacianRatio_eq_pathGraph_iff` (Lemma 2.7).
* Section 2 (`lines 663-667`): `permanent_lapMatrix_broomGraph_le_of_diam_ge`,
  `permanent_lapMatrix_eq_broomGraph_iff` (Lemma 2.10).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Matrix Finset Equiv

/-! ### 1. Positivity, Monotonicity, and Product Inequality for `Q_k` -/

section QMatrixProperties

/-- `per Q_k > 0` over `ℝ` for every `k : ℕ`. -/
theorem permanent_qMatrix_pos (k : ℕ) : (0 : ℝ) < (qMatrix ℝ k).permanent := by
  induction k using Nat.twoStepInduction with
  | zero => rw [permanent_qMatrix_zero]; norm_num
  | one => rw [permanent_qMatrix_one]; norm_num
  | more k ih1 ih2 => rw [permanent_qMatrix_succ_succ]; linarith

/-- `k ↦ per Q_{k + 1}` is strictly increasing over `ℝ`. -/
theorem permanent_qMatrix_strictMono : StrictMono fun k ↦ (qMatrix ℝ (k + 1)).permanent := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := permanent_qMatrix_pos k; have h2 := permanent_qMatrix_pos (k + 1)
  rw [permanent_qMatrix_succ_succ]; linarith

private lemma alpha_pow_sub_beta_pow_pos {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < (1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n := by
  have hsq1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα : (1 : ℝ) < 1 + Real.sqrt 2 := by linarith
  have hβ_abs : |1 - Real.sqrt 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hα_pow : (1 : ℝ) < (1 + Real.sqrt 2) ^ n := one_lt_pow₀ hα (by omega)
  have hβ_pow : (1 - Real.sqrt 2) ^ n ≤ 1 := by
    have h1 : |(1 - Real.sqrt 2) ^ n| ≤ 1 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg (1 - Real.sqrt 2)) hβ_abs n).trans (one_pow n).le
    exact (le_abs_self _).trans h1
  linarith

private lemma permanent_qMatrix_mul_gt_of_inner {m r : ℕ} :
    (qMatrix ℝ (m + r + 3)).permanent <
      (qMatrix ℝ (m + 2)).permanent * (qMatrix ℝ (r + 2)).permanent := by
  rw [permanent_qMatrix_real, permanent_qMatrix_real, permanent_qMatrix_real]
  set α : ℝ := 1 + Real.sqrt 2
  set β : ℝ := 1 - Real.sqrt 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : α + β = 2 := by dsimp [α, β]; ring
  have hprod : α * β = -1 := by dsimp [α, β]; linear_combination -hsq
  have hα_step : α ^ (m + 2) * β ^ (r + 2) = -(α ^ (m + 1) * β ^ (r + 1)) := by
    rw [pow_succ, pow_succ]; linear_combination (α ^ (m + 1) * β ^ (r + 1)) * hprod
  have hβ_step : β ^ (m + 2) * α ^ (r + 2) = -(β ^ (m + 1) * α ^ (r + 1)) := by
    rw [pow_succ, pow_succ]; linear_combination (β ^ (m + 1) * α ^ (r + 1)) * hprod
  have hα_tail : α * β ^ (m + r + 3) = -(β ^ (m + r + 2)) := by
    rw [pow_succ]; linear_combination (β ^ (m + r + 2)) * hprod
  have hβ_tail : β * α ^ (m + r + 3) = -(α ^ (m + r + 2)) := by
    rw [pow_succ]; linear_combination (α ^ (m + r + 2)) * hprod
  have hpow_α : α ^ (m + 2) * α ^ (r + 2) = α * α ^ (m + r + 3) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hpow_β : β ^ (m + 2) * β ^ (r + 2) = β * β ^ (m + r + 3) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hpow_m : α ^ (m + r + 2) = α ^ (m + 1) * α ^ (r + 1) := by rw [← pow_add]; congr 1; omega
  have hpow_n : β ^ (m + r + 2) = β ^ (m + 1) * β ^ (r + 1) := by rw [← pow_add]; congr 1; omega
  have hid :
      4 * (((1 / 2 : ℝ) * α ^ (m + 2) + (1 / 2 : ℝ) * β ^ (m + 2)) *
          ((1 / 2 : ℝ) * α ^ (r + 2) + (1 / 2 : ℝ) * β ^ (r + 2)) -
        ((1 / 2 : ℝ) * α ^ (m + r + 3) + (1 / 2 : ℝ) * β ^ (m + r + 3))) =
      (α ^ (m + 1) - β ^ (m + 1)) * (α ^ (r + 1) - β ^ (r + 1)) := by
    calc _ = (α ^ (m + 2) + β ^ (m + 2)) * (α ^ (r + 2) + β ^ (r + 2)) -
            (α + β) * (α ^ (m + r + 3) + β ^ (m + r + 3)) := by rw [hsum]; ring
      _ = (α ^ (m + 2) * α ^ (r + 2) + α ^ (m + 2) * β ^ (r + 2) +
              β ^ (m + 2) * α ^ (r + 2) + β ^ (m + 2) * β ^ (r + 2)) -
            (α * α ^ (m + r + 3) + α * β ^ (m + r + 3) +
              β * α ^ (m + r + 3) + β * β ^ (m + r + 3)) := by ring
      _ = _ := by rw [hpow_α, hpow_β, hα_step, hβ_step, hα_tail, hβ_tail, hpow_m, hpow_n]; ring
  have hpos : (0 : ℝ) < (α ^ (m + 1) - β ^ (m + 1)) * (α ^ (r + 1) - β ^ (r + 1)) :=
    mul_pos (alpha_pow_sub_beta_pow_pos (by omega)) (alpha_pow_sub_beta_pow_pos (by omega))
  linarith

private lemma permanent_qMatrix_lt_succ_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (qMatrix ℝ (k - 1)).permanent < (qMatrix ℝ k).permanent := by
  have hmono := permanent_qMatrix_strictMono (show k - 2 < k - 1 by omega)
  dsimp only at hmono
  rwa [show k - 2 + 1 = k - 1 by omega, show k - 1 + 1 = k by omega] at hmono

/-- Product lower bound `per Q_{k-1} ≤ per Q_j * per Q_{k-j}` for `0 ≤ j ≤ k` and `2 ≤ k`. -/
theorem permanent_qMatrix_mul_ge {k j : ℕ} (hk : 2 ≤ k) (hj : j ≤ k) :
    (qMatrix ℝ (k - 1)).permanent ≤
      (qMatrix ℝ j).permanent * (qMatrix ℝ (k - j)).permanent := by
  by_cases hj0 : j = 0
  · subst hj0; rw [permanent_qMatrix_zero, one_mul, Nat.sub_zero]
    exact (permanent_qMatrix_lt_succ_of_two_le hk).le
  · by_cases hjk : j = k
    · subst hjk; rw [Nat.sub_self, permanent_qMatrix_zero, mul_one]
      exact (permanent_qMatrix_lt_succ_of_two_le hk).le
    · by_cases hj1 : j = 1
      · subst hj1; rw [permanent_qMatrix_one, one_mul]
      · by_cases hjk1 : j = k - 1
        · subst hjk1; rw [show k - (k - 1) = 1 by omega, permanent_qMatrix_one, mul_one]
        · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
          obtain ⟨r, hr⟩ : ∃ r, k - (m + 2) = r + 2 := ⟨k - (m + 2) - 2, by omega⟩
          rw [hr, show k - 1 = m + r + 3 by omega]; exact permanent_qMatrix_mul_gt_of_inner.le

/-- Equality characterization: `per Q_j * per Q_{k-j} = per Q_{k-1}` iff `j = 1` or `j = k - 1`. -/
theorem permanent_qMatrix_mul_eq_iff {k j : ℕ} (hk : 2 ≤ k) (hj : j ≤ k) :
    (qMatrix ℝ j).permanent * (qMatrix ℝ (k - j)).permanent =
      (qMatrix ℝ (k - 1)).permanent ↔ j = 1 ∨ j = k - 1 := by
  constructor
  · intro heq; by_contra hnot; push Not at hnot
    by_cases hj0 : j = 0
    · subst hj0; rw [permanent_qMatrix_zero, one_mul, Nat.sub_zero] at heq
      linarith [permanent_qMatrix_lt_succ_of_two_le hk]
    · by_cases hjk : j = k
      · subst hjk; rw [Nat.sub_self, permanent_qMatrix_zero, mul_one] at heq
        linarith [permanent_qMatrix_lt_succ_of_two_le hk]
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r, k - (m + 2) = r + 2 := ⟨k - (m + 2) - 2, by omega⟩
        rw [hr, show k - 1 = m + r + 3 by omega] at heq
        linarith [permanent_qMatrix_mul_gt_of_inner (m := m) (r := r)]
  · rintro (rfl | rfl)
    · rw [permanent_qMatrix_one, one_mul]
    · rw [show k - (k - 1) = 1 by omega, permanent_qMatrix_one, mul_one]

end QMatrixProperties

/-! ### 2. Principal Minors of Paths and Leaf Deletion Identities -/

section MinorIdentities

private lemma permanent_block_of_zero {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] (M : Matrix (α ⊕ β) (α ⊕ β) R)
    (hzero : ∀ (a : α) (b : β), M (.inr b) (.inl a) = 0) :
    M.permanent = (M.submatrix Sum.inl Sum.inl).permanent *
      (M.submatrix Sum.inr Sum.inr).permanent := by
  classical
  let P_pres := Finset.univ.filter fun σ : Perm (α ⊕ β) ↦ ∀ a : α, (σ (.inl a)).isLeft
  have hsum_pres :
      (∑ σ : Perm (α ⊕ β), ∏ x, M (σ x) x) = ∑ σ ∈ P_pres, ∏ x, M (σ x) x := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hp : ∀ a : α, (σ (.inl a)).isLeft
    · simp [hp]
    · simp only [hp, ↓reduceIte]; push Not at hp; obtain ⟨a, ha⟩ := hp
      refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_
      rcases hσ : σ (.inl a) with a' | b'
      · simp [hσ] at ha
      · exact hzero a b'
  have hL_ex : ∀ (σ : P_pres) (a : α), ∃ a' : α, σ.1 (.inl a) = .inl a' := fun σ a ↦
    match h : σ.1 (.inl a) with
    | .inl a' => ⟨a', rfl⟩
    | .inr _ => by have ha := (Finset.mem_filter.mp σ.2).2 a; rw [h] at ha; simp at ha
  let fL : P_pres → α → α := fun σ a ↦ (hL_ex σ a).choose
  have hfL : ∀ (σ : P_pres) (a : α), σ.1 (.inl a) = .inl (fL σ a) :=
    fun σ a ↦ (hL_ex σ a).choose_spec
  have hbijL : ∀ σ : P_pres, Function.Bijective (fL σ) := fun σ ↦
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ h ↦ Sum.inl.inj
      (σ.1.injective ((hfL σ a₁).trans ((congrArg Sum.inl h).trans (hfL σ a₂).symm))), rfl⟩
  have hR_ex : ∀ (σ : P_pres) (b : β), ∃ b' : β, σ.1 (.inr b) = .inr b' := fun σ b ↦
    match h : σ.1 (.inr b) with
    | .inl a' => let ⟨a, ha⟩ := (hbijL σ).2 a'
      absurd (σ.1.injective ((hfL σ a).trans ((congrArg Sum.inl ha).trans h.symm))) Sum.inl_ne_inr
    | .inr b' => ⟨b', rfl⟩
  let fR : P_pres → β → β := fun σ b ↦ (hR_ex σ b).choose
  have hfR : ∀ (σ : P_pres) (b : β), σ.1 (.inr b) = .inr (fR σ b) :=
    fun σ b ↦ (hR_ex σ b).choose_spec
  have hbijR : ∀ σ : P_pres, Function.Bijective (fR σ) := fun σ ↦
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun b₁ b₂ h ↦ Sum.inr.inj
      (σ.1.injective ((hfR σ b₁).trans ((congrArg Sum.inr h).trans (hfR σ b₂).symm))), rfl⟩
  let eProd : Perm α × Perm β ≃ P_pres :=
    { toFun := fun p ↦ ⟨Equiv.sumCongr p.1 p.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩⟩
      invFun := fun σ ↦ (Equiv.ofBijective (fL σ) (hbijL σ), Equiv.ofBijective (fR σ) (hbijR σ))
      left_inv := fun p ↦ Prod.ext (Equiv.ext fun a ↦ Sum.inl.inj (hfL _ a).symm)
        (Equiv.ext fun b ↦ Sum.inr.inj (hfR _ b).symm)
      right_inv := fun σ ↦ Subtype.ext (Equiv.ext fun
        | .inl a => (hfL σ a).symm | .inr b => (hfR σ b).symm) }
  rw [Matrix.permanent, hsum_pres, ← Finset.sum_coe_sort P_pres,
    ← Fintype.sum_equiv eProd _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
    Matrix.permanent, Matrix.permanent, Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ by
    rw [Fintype.prod_sum_type]; rfl

private lemma degree_pathGraph {n : ℕ} (x : Fin n) :
    (pathGraph n).degree x = (if x.1 = 0 then 0 else 1) + (if x.1 + 1 = n then 0 else 1) := by
  rw [← card_neighborFinset_eq_degree]
  by_cases h0 : x.1 = 0 <;> by_cases hn1 : x.1 + 1 = n
  · have hs : (pathGraph n).neighborFinset x = ∅ := by
      ext y; simp only [mem_neighborFinset, pathGraph_adj, Finset.notMem_empty, iff_false]; omega
    rw [hs, Finset.card_empty]; split_ifs; omega
  · have hs : (pathGraph n).neighborFinset x = {⟨x.1 + 1, by omega⟩} := by
      ext y; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hs, Finset.card_singleton]; split_ifs; omega
  · have hs : (pathGraph n).neighborFinset x = {⟨x.1 - 1, by omega⟩} := by
      ext y; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hs, Finset.card_singleton]; split_ifs; omega
  · have hs : (pathGraph n).neighborFinset x = {⟨x.1 - 1, by omega⟩, ⟨x.1 + 1, by omega⟩} := by
      ext y; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hs, Finset.card_pair (by simp [Fin.ext_iff])]; split_ifs; omega

private lemma lapMinorPerm_pathGraph_singleton (R : Type*) [CommRing R] {k : ℕ}
    (j : Fin (k + 1)) :
    lapMinorPerm R (pathGraph (k + 1)) {j} =
      (qMatrix R j.1).permanent * (qMatrix R (k - j.1)).permanent := by
  classical
  rw [lapMinorPerm_eq_permanent]
  let e : Fin j.1 ⊕ Fin (k - j.1) ≃ {x : Fin (k + 1) // x ∉ ({j} : Set (Fin (k + 1)))} :=
    { toFun := fun | .inl i => ⟨⟨j.1 - 1 - i.1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
                   | .inr i => ⟨⟨j.1 + 1 + i.1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
      invFun := fun x ↦
        have hne : x.1.1 ≠ j.1 := fun h ↦ x.2 (Set.mem_singleton_iff.mpr (Fin.ext h))
        if hlt : x.1.1 < j.1 then .inl ⟨j.1 - 1 - x.1.1, by omega⟩
        else .inr ⟨x.1.1 - j.1 - 1, by omega⟩
      left_inv := fun | .inl i => by simp only [show j.1 - 1 - i.1 < j.1 by omega, ↓reduceDIte];
                                       exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
                      | .inr i => by simp only [show ¬ (j.1 + 1 + i.1 < j.1) by omega, ↓reduceDIte];
                                       exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun x ↦ by
        have hne : x.1.1 ≠ j.1 := fun h ↦ x.2 (Set.mem_singleton_iff.mpr (Fin.ext h))
        by_cases hlt : x.1.1 < j.1 <;>
          simp only [hlt, ↓reduceDIte] <;> exact Subtype.ext (Fin.ext (by dsimp; omega)) }
  let M : Matrix (Fin j.1 ⊕ Fin (k - j.1)) (Fin j.1 ⊕ Fin (k - j.1)) R :=
    (lapMinor R (pathGraph (k + 1)) {j}).submatrix e e
  have hperm_M : (lapMinor R (pathGraph (k + 1)) {j}).permanent = M.permanent :=
    (Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦
      Fintype.prod_equiv e _ _ fun x ↦ by simp [M, Equiv.permCongr_apply]).symm
  have hzero : ∀ (a : Fin j.1) (b : Fin (k - j.1)), M (.inr b) (.inl a) = 0 := by
    intro a b
    simp only [M, Matrix.submatrix_apply, lapMinor_apply, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.of_apply, e]
    have hne : (⟨j.1 + 1 + b.1, by omega⟩ : Fin (k + 1)) ≠ ⟨j.1 - 1 - a.1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hadj : ¬ (pathGraph (k + 1)).Adj ⟨j.1 + 1 + b.1, by omega⟩
        ⟨j.1 - 1 - a.1, by omega⟩ := by simp only [pathGraph_adj]; omega
    simp [hne, hadj]
  have hL : M.submatrix Sum.inl Sum.inl = qMatrix R j.1 := by
    ext a b
    simp only [M, Matrix.submatrix_apply, lapMinor_apply, qMatrix_def, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.of_apply, e]
    by_cases hab : a = b
    · subst hab
      have hdeg : (pathGraph (k + 1)).degree ⟨j.1 - 1 - a.1, by omega⟩ =
          (pathGraph (j.1 + 1)).degree a.succ := by
        rw [degree_pathGraph, degree_pathGraph]; dsimp [Fin.succ]; split_ifs <;> omega
      simp [hdeg]
    · have hne1 : (⟨j.1 - 1 - a.1, by omega⟩ : Fin (k + 1)) ≠ ⟨j.1 - 1 - b.1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; intro h; apply hab; ext; omega
      have hadj : (pathGraph (k + 1)).Adj ⟨j.1 - 1 - a.1, by omega⟩ ⟨j.1 - 1 - b.1, by omega⟩ ↔
          (pathGraph (j.1 + 1)).Adj a.succ b.succ := by
        simp only [pathGraph_adj, Fin.val_succ]; omega
      simp [hne1, Fin.succ_injective _ |>.ne hab, hadj]
  have hR : M.submatrix Sum.inr Sum.inr = qMatrix R (k - j.1) := by
    ext a b
    simp only [M, Matrix.submatrix_apply, lapMinor_apply, qMatrix_def, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.of_apply, e]
    by_cases hab : a = b
    · subst hab
      have hdeg : (pathGraph (k + 1)).degree ⟨j.1 + 1 + a.1, by omega⟩ =
          (pathGraph (k - j.1 + 1)).degree a.succ := by
        rw [degree_pathGraph, degree_pathGraph]; dsimp [Fin.succ]; split_ifs <;> omega
      simp [hdeg]
    · have hne1 : (⟨j.1 + 1 + a.1, by omega⟩ : Fin (k + 1)) ≠ ⟨j.1 + 1 + b.1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; intro h; apply hab; ext; omega
      have hadj : (pathGraph (k + 1)).Adj ⟨j.1 + 1 + a.1, by omega⟩ ⟨j.1 + 1 + b.1, by omega⟩ ↔
          (pathGraph (k - j.1 + 1)).Adj a.succ b.succ := by
        simp only [pathGraph_adj, Fin.val_succ]; omega
      simp [hne1, Fin.succ_injective _ |>.ne hab, hadj]
  rw [hperm_M, permanent_block_of_zero M hzero, hL, hR]

private lemma sym2_map_val_disjoint_iff {V : Type*} {p : V → Prop}
    (e₁ e₂ : Sym2 {x : V | p x}) :
    Disjoint ((e₁.map Subtype.val : Sym2 V) : Set V) (e₂.map Subtype.val : Sym2 V) ↔
      Disjoint (e₁ : Set {x : V | p x}) e₂ := by
  simp only [Set.disjoint_left, SetLike.mem_coe, Sym2.mem_map]
  refine ⟨fun h x hx1 hx2 ↦ h ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩, ?_⟩
  rintro h _ ⟨x₁, hx1, rfl⟩ ⟨x₂, hx2, hval⟩
  exact h hx1 (Subtype.ext hval ▸ hx2)

private lemma lapMinorPerm_insert_of_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    (R : Type*) [CommRing R] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {w z : V} (hw : G.IsLeaf w) (hwz : G.Adj w z) (S : Set V) [Decidable (z ∈ S)] :
    lapMinorPerm R G (insert w S) =
      lapMinorPerm R (G.induce {x : V | x ≠ w}) {x | x.1 ∈ S} +
        if z ∈ S then 0 else
          lapMinorPerm R (G.induce {x : V | x ≠ w})
            (insert ⟨z, G.ne_of_adj hwz.symm⟩ {x | x.1 ∈ S}) := by
  classical
  let G' := G.induce {x : V | x ≠ w}
  let S' : Set {x : V | x ≠ w} := {x | x.1 ∈ S}
  have hG' : G'.IsAcyclic := fun _ c hc ↦
    hG (c.map ⟨Subtype.val, fun h ↦ h⟩) (hc.map (fun _ _ h ↦ Subtype.ext h))
  have hdeg_z : G.degree z = G'.degree ⟨z, G.ne_of_adj hwz.symm⟩ + 1 := by
    have hset : G.neighborFinset z =
        insert w ((G'.neighborFinset ⟨z, G.ne_of_adj hwz.symm⟩).map
          ⟨Subtype.val, Subtype.val_injective⟩) := by
      ext x; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, comap_adj,
        Function.Embedding.coeFn_mk, G']
      exact ⟨fun hzx ↦ if hxw : x = w then Or.inl hxw else Or.inr ⟨⟨x, hxw⟩, hzx, rfl⟩,
        by rintro (rfl | ⟨⟨x, _⟩, hzx, rfl⟩); exacts [hwz.symm, hzx]⟩
    rw [← card_neighborFinset_eq_degree, hset,
      Finset.card_insert_of_notMem (by simp), Finset.card_map, card_neighborFinset_eq_degree]
  have hdeg_ne : ∀ x : {x : V | x ≠ w}, x.1 ≠ z → G.degree x.1 = G'.degree x := by
    intro x hxz
    have hset : G.neighborFinset x.1 =
        (G'.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext y; simp only [mem_neighborFinset, Finset.mem_map, comap_adj,
        Function.Embedding.coeFn_mk, G']
      exact ⟨fun hxy ↦ ⟨⟨y, fun hy ↦ hxz (hw.eq_of_adj (hy ▸ hxy.symm) hwz)⟩, hxy, rfl⟩,
        fun ⟨⟨y, _⟩, hxy, hy_eq⟩ ↦ hy_eq ▸ hxy⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, card_neighborFinset_eq_degree]
  rw [IsAcyclic.lapMinorPerm_eq_sum_matchings hG (insert w S),
    IsAcyclic.lapMinorPerm_eq_sum_matchings hG' S']
  let emb : Sym2 {x : V | x ≠ w} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let M₁ := G.matchingFinsets.filter fun μ ↦
    Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) (insert w S)
  let M₂ := G'.matchingFinsets.filter fun μ' ↦
    Disjoint (⋃ (e : Sym2 {x : V | x ≠ w}) (_ : e ∈ μ'), (e : Set {x : V | x ≠ w})) S'
  have hbij :
      (∑ μ ∈ M₁, ∏ x : {x : V // x ∉ insert w S ∪ ⋃ e ∈ μ, (e : Set V)},
        (G.degree x.1 : R)) =
      ∑ μ' ∈ M₂, ∏ x : {x : {x : V | x ≠ w} // x ∉ S' ∪ ⋃ e ∈ μ', (e : Set {x : V | x ≠ w})},
        (G.degree x.1.1 : R) := by
    refine (Finset.sum_bij (fun μ' _ ↦ μ'.map emb) ?_ ?_ ?_ ?_).symm
    · intro μ' hμ'
      obtain ⟨hm', hdisj'⟩ := Finset.mem_filter.mp hμ'
      rw [mem_matchingFinsets] at hm'
      simp only [M₁, Finset.mem_filter, mem_matchingFinsets]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he; rw [Finset.coe_map, Set.mem_image] at he; obtain ⟨e', he', rfl⟩ := he
        have hsub := hm'.1 he'; induction e' using Sym2.ind with | _ a b => exact hsub
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.coe_map, Set.mem_image] at he₁ he₂
        obtain ⟨e₁', he₁', rfl⟩ := he₁; obtain ⟨e₂', he₂', rfl⟩ := he₂
        exact (sym2_map_val_disjoint_iff e₁' e₂').mpr
          (hm'.2 he₁' he₂' (fun h ↦ hne (congrArg emb h)))
      · rw [Set.disjoint_left]; intro x hx hxS
        obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
        induction e' using Sym2.ind with | _ a b =>
        change x ∈ s(a.1, b.1) at hxe; rw [Sym2.mem_iff] at hxe
        rcases Set.mem_insert_iff.mp hxS with rfl | hxS'
        · rcases hxe with h | h; exacts [a.2 h.symm, b.2 h.symm]
        · rcases hxe with rfl | rfl
          · exact Set.disjoint_left.mp hdisj'
              (Set.mem_iUnion₂.mpr ⟨s(a, b), he', Sym2.mem_mk_left a b⟩) hxS'
          · exact Set.disjoint_left.mp hdisj'
              (Set.mem_iUnion₂.mpr ⟨s(a, b), he', Sym2.mem_mk_right a b⟩) hxS'
    · intro _ _ _ _ h; exact Finset.map_injective emb h
    · intro μ hμ
      obtain ⟨hm, hdisj⟩ := Finset.mem_filter.mp hμ
      rw [mem_matchingFinsets] at hm
      have hrange : ∀ e ∈ μ, e ∈ Set.range emb := by
        intro e he; induction e using Sym2.ind with | _ a b =>
        refine ⟨s(⟨a, fun h ↦ Set.disjoint_left.mp hdisj
            (Set.mem_iUnion₂.mpr ⟨s(a, b), he, Sym2.mem_mk_left a b⟩) (Or.inl h)⟩,
          ⟨b, fun h ↦ Set.disjoint_left.mp hdisj
            (Set.mem_iUnion₂.mpr ⟨s(a, b), he, Sym2.mem_mk_right a b⟩) (Or.inl h)⟩), rfl⟩
      let μ' := μ.preimage emb emb.injective.injOn
      have hmap_eq : μ'.map emb = μ := by
        ext e; simp only [μ', Finset.mem_map, Finset.mem_preimage]
        exact ⟨by rintro ⟨e', he', rfl⟩; exact he', fun he ↦
          let ⟨e', he'⟩ := hrange e he; ⟨e', he' ▸ he, he'⟩⟩
      refine ⟨μ', Finset.mem_filter.mpr ⟨?_, ?_⟩, hmap_eq⟩
      · rw [mem_matchingFinsets]; refine ⟨?_, ?_⟩
        · intro e' he'
          have hsub := hm.1 (hmap_eq ▸ Finset.mem_map_of_mem emb he')
          induction e' using Sym2.ind with | _ a b => exact hsub
        · intro e₁' he₁' e₂' he₂' hne'
          exact (sym2_map_val_disjoint_iff e₁' e₂').mp
            (hm.2 (hmap_eq ▸ Finset.mem_map_of_mem emb he₁')
              (hmap_eq ▸ Finset.mem_map_of_mem emb he₂') (fun h ↦ hne' (emb.injective h)))
      · rw [Set.disjoint_left]; intro x hx hxS'
        obtain ⟨e', he', hxe'⟩ := Set.mem_iUnion₂.mp hx
        have he : emb e' ∈ μ := hmap_eq ▸ Finset.mem_map_of_mem emb he'
        induction e' using Sym2.ind with | _ a b =>
        change x ∈ s(a, b) at hxe'; rw [Sym2.mem_iff] at hxe'
        rcases hxe' with h | h
        · exact Set.disjoint_left.mp hdisj
            (Set.mem_iUnion₂.mpr ⟨emb s(a, b), he, h ▸ Sym2.mem_mk_left a.1 b.1⟩)
            (Set.mem_insert_of_mem w hxS')
        · exact Set.disjoint_left.mp hdisj
            (Set.mem_iUnion₂.mpr ⟨emb s(a, b), he, h ▸ Sym2.mem_mk_right a.1 b.1⟩)
            (Set.mem_insert_of_mem w hxS')
    · intro μ' _
      let φ : {x : {x : V | x ≠ w} // x ∉ S' ∪ ⋃ e ∈ μ', (e : Set {x : V | x ≠ w})} ≃
          {x : V // x ∉ insert w S ∪ ⋃ e ∈ μ'.map emb, (e : Set V)} :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hx := x.2
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion, exists_prop,
              Finset.mem_map, not_or, not_exists, not_and] at hx ⊢
            refine ⟨⟨x.1.2, hx.1⟩, ?_⟩
            rintro _ ⟨e', he', rfl⟩ hmem
            induction e' using Sym2.ind with | _ a b =>
            change x.1.1 ∈ s(a.1, b.1) at hmem; rw [Sym2.mem_iff] at hmem
            rcases hmem with h | h
            · exact hx.2 s(a, b) he' (Subtype.ext h ▸ Sym2.mem_mk_left a b)
            · exact hx.2 s(a, b) he' (Subtype.ext h ▸ Sym2.mem_mk_right a b)⟩
          invFun := fun x ↦
            have hxw : x.1 ≠ w := fun h ↦ x.2 (Or.inl (Set.mem_insert_iff.mpr (Or.inl h)))
            ⟨⟨x.1, hxw⟩, by
              have hx := x.2
              simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion, exists_prop,
                Finset.mem_map, not_or, not_exists, not_and] at hx ⊢
              refine ⟨hx.1.2, ?_⟩
              intro e' he' hmem
              induction e' using Sym2.ind with | _ a b =>
              change (⟨x.1, hxw⟩ : {x : V | x ≠ w}) ∈ s(a, b) at hmem
              rw [Sym2.mem_iff] at hmem
              rcases hmem with h | h
              · exact hx.2 (emb s(a, b)) ⟨s(a, b), he', rfl⟩
                  (congrArg Subtype.val h ▸ Sym2.mem_mk_left a.1 b.1)
              · exact hx.2 (emb s(a, b)) ⟨s(a, b), he', rfl⟩
                  (congrArg Subtype.val h ▸ Sym2.mem_mk_right a.1 b.1)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact Fintype.prod_equiv φ _ _ fun _ ↦ rfl
  change (∑ μ ∈ M₁, _) = (∑ μ' ∈ M₂, _) + _
  suffices h_m2 :
      (∑ μ' ∈ M₂, ∏ x : {x : {x : V | x ≠ w} // x ∉ S' ∪ ⋃ e ∈ μ', (e : Set {x : V | x ≠ w})},
        (G.degree x.1.1 : R)) =
      (∑ μ' ∈ M₂, ∏ x : {x : {x : V | x ≠ w} // x ∉ S' ∪ ⋃ e ∈ μ', (e : Set {x : V | x ≠ w})},
        (G'.degree x.1 : R)) +
        if z ∈ S then 0 else
          lapMinorPerm R (G.induce {x : V | x ≠ w}) (insert ⟨z, G.ne_of_adj hwz.symm⟩ S') by
    convert hbij.trans h_m2
  by_cases hzS : z ∈ S
  · simp only [hzS, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun μ' _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    exact congrArg Nat.cast (hdeg_ne x.1 (fun h ↦
      x.2 (Or.inl (show x.1 ∈ S' from by change x.1.1 ∈ S; rw [h]; exact hzS))))
  · simp only [hzS, ↓reduceIte]
    rw [IsAcyclic.lapMinorPerm_eq_sum_matchings hG']
    let z' : {x : V | x ≠ w} := ⟨z, G.ne_of_adj hwz.symm⟩
    let U_μ (μ' : Finset (Sym2 {x : V | x ≠ w})) : Set {x : V | x ≠ w} :=
      ⋃ e ∈ μ', (e : Set {x : V | x ≠ w})
    let M₂_cov := M₂.filter fun μ' ↦ ¬ (z' ∉ U_μ μ')
    let M₂_uncov := M₂.filter fun μ' ↦ z' ∉ U_μ μ'
    let P_prod (μ' : Finset (Sym2 {x : V | x ≠ w})) (f : {x : V | x ≠ w} → R) : R :=
      ∏ x : {x : {x : V | x ≠ w} // x ∉ S' ∪ U_μ μ'}, f x.1
    have hsplit_lhs : (∑ μ' ∈ M₂, P_prod μ' (fun x ↦ (G.degree x.1 : R))) =
        (∑ μ' ∈ M₂_cov, P_prod μ' (fun x ↦ (G.degree x.1 : R))) +
        ∑ μ' ∈ M₂_uncov, P_prod μ' (fun x ↦ (G.degree x.1 : R)) := by
      rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not M₂ (fun μ' ↦ z' ∉ U_μ μ') _).symm
    have hsplit_rhs : (∑ μ' ∈ M₂, P_prod μ' (fun x ↦ (G'.degree x : R))) =
        (∑ μ' ∈ M₂_cov, P_prod μ' (fun x ↦ (G'.degree x : R))) +
        ∑ μ' ∈ M₂_uncov, P_prod μ' (fun x ↦ (G'.degree x : R)) := by
      rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not M₂ (fun μ' ↦ z' ∉ U_μ μ') _).symm
    have hcov_term : (∑ μ' ∈ M₂_cov, P_prod μ' (fun x ↦ (G.degree x.1 : R))) =
        ∑ μ' ∈ M₂_cov, P_prod μ' (fun x ↦ (G'.degree x : R)) := by
      refine Finset.sum_congr rfl fun μ' hμ' ↦ Finset.prod_congr rfl fun x _ ↦ ?_
      refine congrArg Nat.cast (hdeg_ne x.1 fun h ↦ x.2 (Or.inr ?_))
      have hz'_mem : z' ∈ U_μ μ' := not_not.mp (Finset.mem_filter.mp hμ').2
      exact (show x.1 = z' from Subtype.ext h) ▸ hz'_mem
    have hM₂_uncov_eq : M₂_uncov = G'.matchingFinsets.filter fun μ' ↦
        Disjoint (U_μ μ') (insert z' S') := by
      ext μ'; simp only [M₂_uncov, M₂, U_μ, Finset.mem_filter, Set.disjoint_insert_right]; tauto
    have huncov_term : (∑ μ' ∈ M₂_uncov, P_prod μ' (fun x ↦ (G.degree x.1 : R))) =
        (∑ μ' ∈ M₂_uncov, P_prod μ' (fun x ↦ (G'.degree x : R))) +
        ∑ μ' ∈ G'.matchingFinsets.filter (fun μ' ↦ Disjoint (U_μ μ') (insert z' S')),
          ∏ x : {x : {x : V | x ≠ w} // x ∉ insert z' S' ∪ U_μ μ'}, (G'.degree x.1 : R) := by
      rw [← hM₂_uncov_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ' hμ' ↦ ?_
      have hz_not : z' ∉ S' ∪ U_μ μ' := by
        rintro (h1 | h2); exacts [hzS h1, (Finset.mem_filter.mp hμ').2 h2]
      let z_sub : {x : {x : V | x ≠ w} // x ∉ S' ∪ U_μ μ'} := ⟨z', hz_not⟩
      let eSub : {x : {x : {x : V | x ≠ w} // x ∉ S' ∪ U_μ μ'} // x ≠ z_sub} ≃
          {x : {x : V | x ≠ w} // x ∉ insert z' S' ∪ U_μ μ'} :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hx := x.1.2; simp only [Set.mem_union, Set.mem_insert_iff, not_or] at hx ⊢
            exact ⟨⟨fun h ↦ x.2 (Subtype.ext h), hx.1⟩, hx.2⟩⟩
          invFun := fun x ↦ ⟨⟨x.1, by
            have hx := x.2; simp only [Set.mem_union, Set.mem_insert_iff, not_or] at hx ⊢
            exact ⟨hx.1.2, hx.2⟩⟩,
            fun h ↦ x.2 (Or.inl (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h))))⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      dsimp only [P_prod]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z_sub),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ z_sub)]
      have hrest_eq : (∏ x ∈ Finset.univ.erase z_sub, (G.degree x.1.1 : R)) =
          ∏ x ∈ Finset.univ.erase z_sub, (G'.degree x.1 : R) :=
        Finset.prod_congr rfl fun x hx ↦ congrArg Nat.cast
          (hdeg_ne x.1 fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext (Subtype.ext h)))
      have hprod_sub :
          (∏ x : {x : {x : V | x ≠ w} // x ∉ insert z' S' ∪ U_μ μ'}, (G'.degree x.1 : R)) =
            ∏ x ∈ Finset.univ.erase z_sub, (G'.degree x.1 : R) :=
        Finset.prod_bij (fun x _ ↦ (eSub.symm x).1)
          (fun x _ ↦ Finset.mem_erase.mpr ⟨(eSub.symm x).2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ eSub.symm.injective (Subtype.ext h))
          (fun y hy ↦ ⟨eSub ⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _,
            congrArg Subtype.val (eSub.symm_apply_apply ⟨y, (Finset.mem_erase.mp hy).1⟩)⟩)
          (fun _ _ ↦ rfl)
      rw [hrest_eq, hprod_sub]; dsimp only [z_sub, z']
      rw [hdeg_z, Nat.cast_add, Nat.cast_one]; ring
    dsimp only [U_μ, z'] at huncov_term
    rw [hsplit_lhs, hsplit_rhs, hcov_term, huncov_term, add_assoc]

private lemma lapMinorPerm_singleton_of_isLeaf_other {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {w z u : V}
    (hw : G.IsLeaf w) (hwz : G.Adj w z) (huw : u ≠ w) :
    lapMinorPerm ℝ G {u} =
      lapMinorPerm ℝ (G.induce {x : V | x ≠ w}) {⟨u, huw⟩} +
        if z = u then 0 else
          2 * lapMinorPerm ℝ (G.induce {x : V | x ≠ w})
            {⟨z, G.ne_of_adj hwz.symm⟩, ⟨u, huw⟩} := by
  classical
  have hdeg_w : G.degree w = 1 := (SimpleGraph.isLeaf_iff_degree_eq_one (G := G)).mp hw
  have hnbh_w : G.neighborFinset w = {z} := by
    ext y; simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hwy ↦ hw.eq_of_adj hwy hwz, fun h ↦ h ▸ hwz⟩
  rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hG (R := ℝ) {u}
      (Set.notMem_singleton_iff.mpr huw.symm),
    hdeg_w, Nat.cast_one, one_mul, hnbh_w]
  have hins1 := lapMinorPerm_insert_of_isLeaf ℝ hG hw hwz {u}
  have hset1 : ({x : {x : V | x ≠ w} | x.1 ∈ ({u} : Set V)} : Set {x : V | x ≠ w}) =
      {⟨u, huw⟩} := by ext x; simp [Subtype.ext_iff]
  rw [hset1] at hins1; rw [hins1]
  by_cases hzu : z = u
  · subst hzu; rw [Finset.sum_filter, Finset.sum_singleton]; simp
  · rw [Finset.sum_filter, Finset.sum_singleton]
    have hpair : ({z, w, u} : Set V) = insert w {z, u} := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h1 := lapMinorPerm_insert_of_isLeaf ℝ hG hw hwz {z, u}
    have hset2 : ({x : {x : V | x ≠ w} | x.1 ∈ ({z, u} : Set V)} : Set {x : V | x ≠ w}) =
        {⟨z, G.ne_of_adj hwz.symm⟩, ⟨u, huw⟩} := by ext x; simp [Subtype.ext_iff]
    rw [hpair]; rw [h1, hset2]
    simp only [Set.mem_singleton_iff, hzu, not_false_eq_true, ↓reduceIte,
      Set.mem_insert_iff, true_or, add_zero]; ring

end MinorIdentities

/-! ### 3. Tree Paths, Diameter, and Leaf Pruning Helpers -/

section TreePruning

private def takeWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v), k ≤ p.length → Σ w : V, G.Walk u w
  | 0, u, _, _, _ => ⟨u, .nil⟩
  | k + 1, _, _, .cons h q, hlen =>
    let r := takeWalk k q (by simp at hlen; omega); ⟨r.1, .cons h r.2⟩

private lemma takeWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v) (hlen : k ≤ p.length), (takeWalk k p hlen).2.length = k
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, .cons _ q, hlen => by simp [takeWalk, takeWalk_length k q (by simp at hlen; omega)]

private def dropWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v), k ≤ p.length → G.Walk (p.getVert k) v
  | 0, _, _, p, _ => p.copy p.getVert_zero.symm rfl
  | k + 1, _, _, .cons _ q, hlen => dropWalk k q (by simp at hlen; omega)

private lemma dropWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v) (hlen : k ≤ p.length),
      (dropWalk k p hlen).length = p.length - k
  | 0, _, _, _, _ => by simp [dropWalk]
  | k + 1, _, _, .cons _ q, hlen => by simp [dropWalk, dropWalk_length k q (by simp at hlen; omega)]

private lemma takeWalk_support_subset {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v) (hlen : k ≤ p.length),
      (takeWalk k p hlen).2.support ⊆ p.support
  | 0, u, _, _, _ => by simp [takeWalk]
  | k + 1, _, _, .cons _ q, hlen => by
    intro x hx; simp only [takeWalk, Walk.support_cons, List.mem_cons] at hx ⊢
    exact hx.imp id fun h ↦ takeWalk_support_subset k q (by simp at hlen; omega) h

private lemma takeWalk_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} {p : G.Walk u v}, p.IsPath → (hlen : k ≤ p.length) →
      (takeWalk k p hlen).2.IsPath
  | 0, _, _, _, _, _ => Walk.IsPath.nil
  | k + 1, _, _, .cons _ q, hp, hlen => by
    dsimp only [takeWalk]; rw [Walk.cons_isPath_iff] at hp ⊢
    exact ⟨takeWalk_isPath k hp.1 (by simp at hlen; omega), fun hmem ↦
      hp.2 (takeWalk_support_subset k q (by simp at hlen; omega) hmem)⟩

private lemma exists_isPath_of_le_diam {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : k ≤ T.diam) :
    ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ p.length = k := by
  have : Nonempty V := hT.connected.nonempty; obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  let q := hT.uniquePath u v
  have hq_len : k ≤ q.length := by rw [hT.uniquePath_length_eq_dist, huv]; exact hdiam
  exact ⟨u, (takeWalk k q hq_len).1, (takeWalk k q hq_len).2,
    takeWalk_isPath k (hT.uniquePath_isPath u v) hq_len, takeWalk_length k q hq_len⟩

private def liftWalkAvoid {V : Type*} {G : SimpleGraph V} (w : V) :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ≠ w) →
      Σ' (hx : x ≠ w) (hy : y ≠ w), (G.induce {z : V | z ≠ w}).Walk ⟨x, hx⟩ ⟨y, hy⟩
  | x, _, .nil, hz => ⟨hz x (by simp), hz x (by simp), .nil⟩
  | x, _, .cons hxy q, hz =>
    let r := liftWalkAvoid w q fun z hmem ↦ hz z (List.mem_cons_of_mem _ hmem)
    ⟨hz x (by simp), r.2.1,
      @Walk.cons _ (G.induce {z : V | z ≠ w}) ⟨x, hz x (by simp)⟩ ⟨_, r.1⟩ ⟨_, r.2.1⟩
        (show (G.induce {z : V | z ≠ w}).Adj _ _ from hxy) r.2.2⟩

private lemma liftWalkAvoid_length {V : Type*} {G : SimpleGraph V} (w : V) :
    ∀ {x y : V} (p : G.Walk x y) (hz : ∀ z ∈ p.support, z ≠ w),
      (liftWalkAvoid w p hz).2.2.length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hz => by simp [liftWalkAvoid, liftWalkAvoid_length]

private lemma liftWalkAvoid_isPath {V : Type*} {G : SimpleGraph V} (w : V) :
    ∀ {x y : V} {p : G.Walk x y}, p.IsPath → (hz : ∀ z ∈ p.support, z ≠ w) →
      (liftWalkAvoid w p hz).2.2.IsPath
  | _, _, .nil, _, _ => Walk.IsPath.nil
  | _, _, .cons _ q, hp, hz => by
    dsimp only [liftWalkAvoid]
    rw [Walk.cons_isPath_iff (G := G.induce {z : V | z ≠ w})] at ⊢; rw [Walk.cons_isPath_iff] at hp
    refine ⟨liftWalkAvoid_isPath w hp.1 _, fun hmem ↦ hp.2 ?_⟩
    have hmap : ∀ {a b : V} (r : G.Walk a b) (hzr : ∀ z ∈ r.support, z ≠ w)
        (u : {z : V | z ≠ w}), u ∈ (liftWalkAvoid w r hzr).2.2.support → u.1 ∈ r.support := by
      intro a b r; induction r with
      | nil => intro _ u hu; simp only [liftWalkAvoid, Walk.support_nil, List.mem_singleton] at hu
               exact hu ▸ List.mem_singleton.mpr rfl
      | @cons _ _ _ _ r' ih =>
        intro _ u hu; simp only [liftWalkAvoid, Walk.support_cons, List.mem_cons] at hu ⊢
        exact hu.imp (congrArg Subtype.val) (ih _ u)
    exact hmap q _ _ hmem

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card {x : V | x ≠ w} = Fintype.card V - 1 := by
  have hsub_eq : Fintype.card {x : V | x ≠ w} = Fintype.card {x : V // ¬ x = w} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  rw [hsub_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma isTree_induce_compl_singleton_of_isLeaf {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {w : V} (hw : T.IsLeaf w) :
    (T.induce {x : V | x ≠ w}).IsTree := by
  have hne_w : Nonempty {x : V | x ≠ w} := by
    obtain ⟨v₀⟩ := hT.connected.nonempty
    by_cases hv₀ : v₀ = w
    · subst hv₀; obtain ⟨u, hwu, _⟩ := hw; exact ⟨⟨u, T.ne_of_adj hwu.symm⟩⟩
    · exact ⟨⟨v₀, hv₀⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun v c hc ↦ ?_⟩
  · let p := hT.uniquePath a.1 b.1
    have hw_not : w ∉ p.support := by
      have hwalk : ∀ {x y : V} (q : T.Walk x y), q.IsPath → x ≠ w → y ≠ w → w ∉ q.support := by
        intro x y q hq hx hy; induction q with
        | nil => simp [hx.symm]
        | @cons x₁ x₂ x₃ hx12 q' ih =>
          rw [Walk.cons_isPath_iff] at hq; rw [Walk.support_cons, List.mem_cons]
          rintro (rfl | hmem')
          · exact hx rfl
          · have hx₂w : x₂ ≠ w := by
              rintro rfl; cases q' with
              | nil => exact hy rfl
              | @cons _ x₄ _ hx24 q'' =>
                exact hq.2 (List.mem_cons.mpr (Or.inr
                  (hw.eq_of_adj hx24 hx12.symm ▸ Walk.start_mem_support q'')))
            exact ih hq.1 hx₂w hy hmem'
      exact hwalk p (hT.uniquePath_isPath a.1 b.1) a.2 b.2
    obtain ⟨_, _, q'⟩ := liftWalkAvoid w p fun z hmem hzw ↦ hw_not (hzw ▸ hmem)
    exact ⟨q'⟩
  · exact hT.isAcyclic (c.map ⟨Subtype.val, fun h ↦ h⟩) (hc.map (fun _ _ h ↦ Subtype.ext h))

private lemma isTree_induce_compl_and_le_diam {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : V} (hw : T.IsLeaf w) {k : ℕ} {a b : V} (p : T.Walk a b)
    (hp : p.IsPath) (hlen : p.length = k) (hwp : w ∉ p.support) :
    (T.induce {x : V | x ≠ w}).IsTree ∧ k ≤ (T.induce {x : V | x ≠ w}).diam := by
  have hT' := isTree_induce_compl_singleton_of_isLeaf hT hw
  have havoid : ∀ z ∈ p.support, z ≠ w := fun z hmem hzw ↦ hwp (hzw ▸ hmem)
  let l := liftWalkAvoid w p havoid
  have : Nonempty {x : V | x ≠ w} := ⟨⟨a, l.1⟩⟩
  have hd_le :=
    dist_le_diam (connected_iff_ediam_ne_top.mp hT'.connected) (u := ⟨a, l.1⟩) (v := ⟨b, l.2.1⟩)
  rw [← hT'.uniquePath_length_eq_dist,
    ← hT'.uniquePath_eq_of_isPath (liftWalkAvoid_isPath w hp havoid),
    (liftWalkAvoid_length w p havoid).trans hlen] at hd_le
  exact ⟨hT', hd_le⟩

private lemma exists_isLeaf_notMem_of_pathClosed {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (S : Finset V) (hs₀ : S.Nonempty)
    (hclosed : ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ (hT.uniquePath a b).support, z ∈ S)
    (hcard : S.card < Fintype.card V) :
    ∃ w : V, w ∉ S ∧ T.IsLeaf w := by
  classical
  let U := Finset.univ.filter fun x : V ↦ x ∉ S
  have hU_nonempty : U.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : Finset.univ ⊆ S := fun x _ ↦ by
      by_contra hxS
      exact Finset.notMem_empty x (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS⟩)
    have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
  obtain ⟨s₀, hs₀_mem⟩ := hs₀
  obtain ⟨w, hwU, hw_max⟩ := Finset.exists_max_image U (fun x ↦ T.dist s₀ x) hU_nonempty
  have hwS : w ∉ S := (Finset.mem_filter.mp hwU).2
  generalize hp_eq : hT.uniquePath w s₀ = p
  have hp : p.IsPath := hp_eq ▸ hT.uniquePath_isPath w s₀
  cases p with
  | nil => exact absurd hs₀_mem hwS
  | @cons _ u _ hwu q =>
    refine ⟨w, hwS, u, hwu, fun y hwy ↦ ?_⟩; by_contra hyu
    by_cases hyS : y ∈ S
    · let r := hT.uniquePath y s₀
      have hw_not_r : w ∉ r.support := fun hmem ↦ hwS (hclosed y hyS s₀ hs₀_mem w hmem)
      have heq_p : Walk.cons hwy r = Walk.cons hwu q := (hT.uniquePath_eq_of_isPath
        ((Walk.cons_isPath_iff hwy r).mpr ⟨hT.uniquePath_isPath y s₀, hw_not_r⟩)).trans hp_eq
      injections _ h1; exact hyu h1
    · have hy_not_p : y ∉ (Walk.cons hwu q).support := by
        intro hymem
        have hstep1 : (Walk.cons hwu q).takeUntil y hymem = Walk.cons hwy .nil :=
          (hT.uniquePath_eq_of_isPath (hp.takeUntil hymem)).trans
            (hT.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff hwy .nil).mpr
              ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hwy]⟩)).symm
        have hy_q : y ∈ q.support :=
          (List.mem_cons.mp (Walk.support_cons _ _ ▸ hymem)).resolve_left (T.ne_of_adj hwy.symm)
        rw [Walk.takeUntil_cons] at hstep1
        · injections _ h2; exact hyu h2.symm
        · exact hy_q
        · exact T.ne_of_adj hwy
      have hdist_y : T.dist s₀ y = T.dist s₀ w + 1 := by
        have hpath_ys : (Walk.cons hwy.symm (Walk.cons hwu q)).IsPath :=
          (Walk.cons_isPath_iff hwy.symm _).mpr ⟨hp, hy_not_p⟩
        rw [T.dist_comm (u := s₀) (v := y), ← hT.uniquePath_length_eq_dist y s₀,
          ← hT.uniquePath_eq_of_isPath hpath_ys, Walk.length_cons,
          T.dist_comm (u := s₀) (v := w), ← hT.uniquePath_length_eq_dist w s₀, hp_eq]
      have := hw_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS⟩); omega

private lemma support_toFinset_pathClosed {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath) :
    ∀ x ∈ p.support.toFinset, ∀ y ∈ p.support.toFinset,
      ∀ z ∈ (hT.uniquePath x y).support, z ∈ p.support.toFinset := by
  intro x hx y hy z hz; rw [List.mem_toFinset] at hx hy ⊢
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  suffices hle : ∀ {u v : V} {m n : ℕ}, m ≤ n → n ≤ p.length →
      p.getVert m = u → p.getVert n = v → ∀ w ∈ (hT.uniquePath u v).support, w ∈ p.support by
    by_cases hij : i ≤ j
    · exact hle hij hj_le hi_eq hj_eq z hz
    · rw [← hT.uniquePath_reverse y x, Walk.support_reverse, List.mem_reverse] at hz
      exact hle (by omega) hi_le hj_eq hi_eq z hz
  intro u v m n hmn hn hu hv w hw
  let q2 := (p.take n).drop m
  have hsub : q2.IsSubwalk p := (Walk.isSubwalk_drop _ m).trans (p.isSubwalk_take n)
  let q3 : T.Walk u v := q2.copy (by rw [Walk.take_getVert, Nat.min_eq_right hmn, hu]) hv
  have hq3_path : q3.IsPath := by
    dsimp only [q3]; rw [Walk.isPath_def, Walk.support_copy]
    exact (Walk.isPath_of_isSubwalk hsub hp).support_nodup
  rw [← hT.uniquePath_eq_of_isPath hq3_path, Walk.support_copy] at hw
  exact (Walk.isSubwalk_iff_support_isInfix.mp hsub).subset hw

private lemma path_isomorphism_of_support_eq_univ {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} {a b : V} (p : T.Walk a b)
    (hp : p.IsPath) (hlen : p.length = k) (hcard : Fintype.card V = k + 1) :
    ∃ e : T ≃g pathGraph (k + 1), ∀ i : Fin (k + 1), e (p.getVert i.1) = i := by
  have hinj : Function.Injective fun i : Fin (k + 1) ↦ p.getVert i.1 := fun i j hij ↦
    Fin.ext (hp.getVert_injOn (by simp; omega) (by simp; omega) hij)
  have hbij : Function.Bijective fun i : Fin (k + 1) ↦ p.getVert i.1 :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩
  let f := Equiv.ofBijective (fun i : Fin (k + 1) ↦ p.getVert i.1) hbij
  have hadj_consec : ∀ i j : Fin (k + 1), i.1 + 1 = j.1 → T.Adj (f i) (f j) := by
    intro i j hij; dsimp [f, Equiv.ofBijective]; rw [← hij]; exact p.adj_getVert_succ (by omega)
  have hadj_iff : ∀ i j : Fin (k + 1), (pathGraph (k + 1)).Adj i j ↔ T.Adj (f i) (f j) := by
    intro i j; refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · simp only [pathGraph_adj] at hadj; rcases hadj with h1 | h2
      · exact hadj_consec i j h1
      · exact (hadj_consec j i h2).symm
    · simp only [pathGraph_adj]; by_contra hnot
      have hne : i ≠ j := fun h ↦ T.ne_of_adj hadj (congrArg f h)
      suffices hlt : ∀ {u v : Fin (k + 1)}, u.1 + 2 ≤ v.1 → ¬ T.Adj (f u) (f v) by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
        · exact hlt (by omega) hadj
        · exact hlt (by omega) hadj.symm
      intro u v huv hadj_uv
      have hd_ab : T.dist a b = k := by
        rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp, hlen]
      have hd_au : T.dist a (f u) ≤ u.1 := by
        change T.dist a (p.getVert u.1) ≤ u.1
        have h1 := SimpleGraph.dist_le (p.take u.1); rw [Walk.take_length] at h1; omega
      have hd_uv : T.dist (f u) (f v) ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj_uv .nil)
      have hd_vb : T.dist (f v) b ≤ k - v.1 := by
        change T.dist (p.getVert v.1) b ≤ k - v.1
        have h1 := SimpleGraph.dist_le (dropWalk v.1 p (by omega))
        rw [dropWalk_length, hlen] at h1; exact h1
      have htri1 := hT.connected.dist_triangle (u := a) (v := f u) (w := b)
      have htri2 := hT.connected.dist_triangle (u := f u) (v := f v) (w := b)
      omega
  let e : T ≃g pathGraph (k + 1) :=
    { toEquiv := f.symm, map_rel_iff' := by
        intro x y; obtain ⟨i, rfl⟩ := f.surjective x; obtain ⟨j, rfl⟩ := f.surjective y
        simp only [Equiv.symm_apply_apply]; exact hadj_iff i j }
  exact ⟨e, fun i ↦ f.symm_apply_apply i⟩

private def isoBroomGraphOfCardEq {n₁ n₂ k : ℕ} (h : n₁ = n₂) :
    broomGraph n₁ k ≃g broomGraph n₂ k :=
  { toEquiv := Equiv.sumCongr (Equiv.refl _) (finCongr (by omega))
    map_rel_iff' := by rintro (i | l₁) (j | l₂) <;> simp }

private def isoPathGraphOfCardEq {n₁ n₂ : ℕ} (h : n₁ = n₂) : pathGraph n₁ ≃g pathGraph n₂ :=
  { toEquiv := finCongr h, map_rel_iff' := by intro i j; simp [pathGraph_adj] }

private lemma isoBroomExtendLeaf {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w u : V} (hw : G.IsLeaf w) (hwu : G.Adj w u)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card V)
    (e' : G.induce {x : V | x ≠ w} ≃g broomGraph (Fintype.card V - 1) k)
    (hu' : e' ⟨u, G.ne_of_adj hwu.symm⟩ = .inl ⟨0, by omega⟩) :
    ∃ e : G ≃g broomGraph (Fintype.card V) k, e u = .inl ⟨0, by omega⟩ := by
  classical
  let n := Fintype.card V; let r := n - 1 - k; have hnk : n - k = r + 1 := by omega
  let toF : V → Fin k ⊕ Fin (n - k) := fun x ↦
    if hx : x = w then .inr ⟨r, by omega⟩
    else match e' ⟨x, hx⟩ with | .inl i => .inl i | .inr l => .inr ⟨l.1, by omega⟩
  let invF : Fin k ⊕ Fin (n - k) → V := fun
    | .inl i => (e'.symm (.inl i)).1
    | .inr l => if hl : l.1 = r then w else (e'.symm (.inr ⟨l.1, by omega⟩)).1
  have hleft : ∀ x : V, invF (toF x) = x := by
    intro x; dsimp [toF]; split_ifs with hx
    · subst hx; simp [invF]
    · rcases he : e' ⟨x, hx⟩ with i | l
      · simp only [invF]; exact congrArg Subtype.val (e'.symm_apply_eq.mpr he.symm)
      · have hlr : l.1 ≠ r := by omega
        simp only [invF, hlr, ↓reduceDIte]
        rw [(Fin.ext rfl : (⟨l.1, by omega⟩ : Fin (n - 1 - k)) = l)]
        exact congrArg Subtype.val (e'.symm_apply_eq.mpr he.symm)
  have hright : ∀ y : Fin k ⊕ Fin (n - k), toF (invF y) = y := by
    intro y; rcases y with i | l
    · dsimp [invF, toF]; have hne : (e'.symm (.inl i)).1 ≠ w := (e'.symm (.inl i)).2
      simp only [hne, ↓reduceDIte, Subtype.coe_eta, e'.apply_symm_apply]
    · dsimp [invF]; split_ifs with hl
      · simp only [toF, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext hl.symm)
      · have hne : (e'.symm (.inr ⟨l.1, by omega⟩)).1 ≠ w := (e'.symm (.inr ⟨l.1, by omega⟩)).2
        simp only [toF, hne, ↓reduceDIte, Subtype.coe_eta, e'.apply_symm_apply]
  have hleaf_adj : ∀ {y : V} (hyw : y ≠ w),
      (broomGraph n k).Adj (.inr ⟨r, by omega⟩) (toF y) ↔ y = u := by
    intro y hyw; simp only [toF, hyw, ↓reduceDIte]; rcases he : e' ⟨y, hyw⟩ with i | l
    · simp only [broomGraph_adj_inr_inl]; refine ⟨fun hi0 ↦ ?_, fun hyu ↦ ?_⟩
      · have h1 : e' ⟨u, G.ne_of_adj hwu.symm⟩ = e' ⟨y, hyw⟩ := by
          rw [hu', he, (Fin.ext hi0.symm : (⟨0, by omega⟩ : Fin k) = i)]
        exact (congrArg Subtype.val (e'.injective h1)).symm
      · subst hyu; rw [hu'] at he; cases he; rfl
    · simp only [broomGraph_adj_inr_inr, false_iff]
      intro hyu; subst hyu; rw [hu'] at he; cases he
  have hmap : ∀ x y : V, (broomGraph n k).Adj (toF x) (toF y) ↔ G.Adj x y := by
    intro x y; by_cases hxw : x = w <;> by_cases hyw : y = w
    · subst hxw hyw; simp [toF]
    · subst hxw; simp only [toF, ↓reduceDIte]
      exact (hleaf_adj hyw).trans ⟨fun h ↦ h ▸ hwu, fun h ↦ hw.eq_of_adj h hwu⟩
    · subst hyw; simp only [toF, ↓reduceDIte]; rw [(broomGraph n k).adj_comm]
      exact (hleaf_adj hxw).trans ⟨fun h ↦ h ▸ hwu.symm, fun h ↦ hw.eq_of_adj h.symm hwu⟩
    · simp only [toF, hxw, hyw, ↓reduceDIte]
      change _ ↔ (G.induce {z : V | z ≠ w}).Adj ⟨x, hxw⟩ ⟨y, hyw⟩; rw [← e'.map_rel_iff']
      rcases e' ⟨x, hxw⟩ with i | l₁ <;> rcases e' ⟨y, hyw⟩ with j | l₂ <;> simp
  let e : G ≃g broomGraph n k :=
    { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright, map_rel_iff' := @hmap }
  refine ⟨e, ?_⟩
  change toF u = .inl ⟨0, by omega⟩; simp only [toF, G.ne_of_adj hwu.symm, ↓reduceDIte, hu']

private lemma isoAttachLeavesOneOfIsLeaf {V : Type*}
    {G : SimpleGraph V} {w u : V} (hw : G.IsLeaf w) (hwu : G.Adj w u) :
    Nonempty (G ≃g attachLeaves (G.induce {x : V | x ≠ w}) ⟨u, G.ne_of_adj hwu.symm⟩ 1) := by
  classical
  refine ⟨{
    toFun := fun x ↦ if hx : x = w then .inr 0 else .inl ⟨x, hx⟩
    invFun := fun | .inl a => a.1 | .inr _ => w
    left_inv := fun x ↦ by by_cases hx : x = w <;> simp [hx]
    right_inv := fun y ↦ by
      rcases y with a | l
      · have ha : a.1 ≠ w := a.2; simp [ha]
      · rw [Subsingleton.elim l 0]; simp
    map_rel_iff' := by
      intro x y; by_cases hxw : x = w <;> by_cases hyw : y = w
      · subst hxw hyw; simp
      · simp only [Equiv.coe_fn_mk, hxw, hyw, ↓reduceDIte,
          attachLeaves_adj_inr_inl, Subtype.ext_iff]
        exact ⟨fun h ↦ h ▸ hxw ▸ hwu, fun h ↦ hw.eq_of_adj (hxw ▸ h) hwu⟩
      · simp only [Equiv.coe_fn_mk, hxw, hyw, ↓reduceDIte,
          attachLeaves_adj_inl_inr, Subtype.ext_iff]
        exact ⟨fun h ↦ h ▸ hyw ▸ hwu.symm, fun h ↦ hw.eq_of_adj (hyw ▸ h.symm) hwu⟩
      · simp [hxw, hyw]
  }⟩

end TreePruning

/-! ### 4. Rooted Minor Bound and Lemma 2.10 -/
section Lemma2_10
private lemma exists_median_uniquePath {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (o a b : V) :
    ∃ m : V, m ∈ (hT.uniquePath o a).support ∧ m ∈ (hT.uniquePath o b).support ∧
      m ∈ (hT.uniquePath a b).support := by
  classical
  let p := hT.uniquePath o a
  let q := hT.uniquePath o b
  let I := p.support.toFinset ∩ q.support.toFinset
  have hI : I.Nonempty := ⟨o, Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr p.start_mem_support, List.mem_toFinset.mpr q.start_mem_support⟩⟩
  obtain ⟨m, hmI, hm_max⟩ := Finset.exists_max_image I (fun x ↦ T.dist o x) hI
  have hm1 : m ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmI).1
  have hm2 : m ∈ q.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmI).2
  let p₂ := p.dropUntil m hm1
  let q₂ := q.dropUntil m hm2
  have hp₂_path : p₂.IsPath := (hT.uniquePath_isPath o a).dropUntil hm1
  have hq₂_path : q₂.IsPath := (hT.uniquePath_isPath o b).dropUntil hm2
  have hdisj : ∀ z ∈ p₂.support, z ∈ q₂.support → z = m := by
    intro z hzp hzq; by_contra hzm
    have hz_p : z ∈ p.support := Walk.support_dropUntil_subset_support p hm1 hzp
    have hzI : z ∈ I := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz_p,
      List.mem_toFinset.mpr (Walk.support_dropUntil_subset_support q hm2 hzq)⟩
    have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm1
    have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_p
    have hz_ma : z ∈ (hT.uniquePath m a).support := by
      rw [← hT.uniquePath_eq_of_isPath hp₂_path]; exact hzp
    have hd3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_ma
    have hmz_pos : 0 < T.dist m z := by
      by_contra h0; have hd0 : T.dist m z = 0 := by omega
      exact hzm (hT.connected.dist_eq_zero_iff.mp hd0).symm
    have := hm_max z hzI; omega
  have hwalk_ab : (p₂.reverse.append q₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨by rw [Walk.support_reverse, List.nodup_reverse]; exact hp₂_path.support_nodup,
      hq₂_path.support_nodup.tail, fun x hxp y hyq hxy ↦ ?_⟩
    subst hxy; rw [Walk.support_reverse, List.mem_reverse] at hxp
    obtain rfl := hdisj x hxp (List.mem_of_mem_tail hyq)
    cases hq₂ : q₂ with
    | nil => simp [hq₂] at hyq
    | cons _ _ =>
      rw [hq₂, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hq₂_path
      simp only [hq₂, Walk.support_cons, List.tail_cons] at hyq
      exact hq₂_path.1 hyq
  refine ⟨m, hm1, hm2, ?_⟩
  rw [← hT.uniquePath_eq_of_isPath hwalk_ab, Walk.support_append, List.mem_append]
  exact Or.inl (Walk.end_mem_support p₂.reverse)

private lemma rooted_lapMinorPerm_ge_qMatrix.{u} {V : Type u} [Fintype V]
    {H : SimpleGraph V} (hH : H.IsTree) {k : ℕ} (hk : 2 ≤ k) (hdiam : k ≤ H.diam) (u : V) :
    (qMatrix ℝ (k - 1)).permanent ≤ lapMinorPerm ℝ H {u} ∧
      (lapMinorPerm ℝ H {u} = (qMatrix ℝ (k - 1)).permanent →
        ∃ e : H ≃g broomGraph (Fintype.card V) k, e u = .inl ⟨0, by omega⟩) := by
  classical
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] {G : SimpleGraph W},
      Fintype.card W = n → G.IsTree → k ≤ G.diam → ∀ v : W,
      (qMatrix ℝ (k - 1)).permanent ≤ lapMinorPerm ℝ G {v} ∧
        (lapMinorPerm ℝ G {v} = (qMatrix ℝ (k - 1)).permanent →
          ∃ e : G ≃g broomGraph (Fintype.card W) k, e v = .inl ⟨0, by omega⟩) from
    h (Fintype.card V) rfl hH hdiam u
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ H hn hH hdiam u
    obtain ⟨v₀, vₖ, p, hp, hlen⟩ := exists_isPath_of_le_diam hH hdiam
    let q := hH.uniquePath u v₀
    let S : Finset V := p.support.toFinset ∪ q.support.toFinset
    have hS_nonempty : S.Nonempty :=
      ⟨v₀, Finset.mem_union_left _ (List.mem_toFinset.mpr p.start_mem_support)⟩
    have hS_closed : ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ (hH.uniquePath a b).support, z ∈ S := by
      intro a ha b hb z hz
      have hconv : ∀ x ∈ S, ∀ y ∈ (hH.uniquePath v₀ x).support, y ∈ S := by
        intro x hx y hy; rcases Finset.mem_union.mp hx with hxp | hxq
        · exact Finset.mem_union_left _ (support_toFinset_pathClosed hH p hp v₀
            (List.mem_toFinset.mpr p.start_mem_support) x hxp y hy)
        · exact Finset.mem_union_right _ (support_toFinset_pathClosed hH q
            (hH.uniquePath_isPath u v₀) v₀ (List.mem_toFinset.mpr q.end_mem_support) x hxq y hy)
      obtain ⟨m, hm1, hm2, hm3⟩ := exists_median_uniquePath hH v₀ a b
      rw [← hH.uniquePath_append_of_mem_support hm3, Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hz2
      · have ha_m : m ∈ (hH.uniquePath a v₀).support := by
          rw [← hH.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]; exact hm1
        have hz_av : z ∈ (hH.uniquePath a v₀).support := by
          rw [← hH.uniquePath_append_of_mem_support ha_m, Walk.support_append, List.mem_append]
          exact Or.inl hz1
        rw [← hH.uniquePath_reverse, Walk.support_reverse, List.mem_reverse] at hz_av
        exact hconv a ha z hz_av
      · have hz_vb : z ∈ (hH.uniquePath v₀ b).support := by
          rw [← hH.uniquePath_append_of_mem_support hm2, Walk.support_append, List.mem_append]
          exact Or.inr hz2
        exact hconv b hb z hz_vb
    by_cases hfull : S.card < Fintype.card V
    · obtain ⟨w, hwS, z, hwz, huniq⟩ :=
        exists_isLeaf_notMem_of_pathClosed hH S hS_nonempty hS_closed hfull
      have hw_leaf : H.IsLeaf w := ⟨z, hwz, huniq⟩
      have huw : u ≠ w := fun h ↦ hwS (Finset.mem_union_right _
        (List.mem_toFinset.mpr (h ▸ q.start_mem_support)))
      let H' := H.induce {x : V | x ≠ w}
      obtain ⟨hH', hdiam'⟩ := isTree_induce_compl_and_le_diam hH hw_leaf p hp hlen
        (fun h ↦ hwS (Finset.mem_union_left _ (List.mem_toFinset.mpr h)))
      have hcard' : Fintype.card {x : V | x ≠ w} = n - 1 := by rw [card_compl_singleton, hn]
      have hcard_lt : n - 1 < n := by have : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr ⟨u⟩; omega
      obtain ⟨ih_le, ih_eq⟩ := ih (n - 1) hcard_lt hcard' hH' hdiam' ⟨u, huw⟩
      rw [lapMinorPerm_singleton_of_isLeaf_other hH.isAcyclic hw_leaf hwz huw]
      by_cases hzu : z = u
      · simp only [hzu, ↓reduceIte, add_zero]
        refine ⟨ih_le, fun heq ↦ ?_⟩
        obtain ⟨e', he'⟩ := ih_eq heq
        have hkn : k + 1 ≤ Fintype.card V := by
          have hle := hp.support_nodup.length_le_card; simp only [Walk.length_support] at hle; omega
        subst hzu
        exact isoBroomExtendLeaf hw_leaf hwz hk hkn
          (e'.trans (isoBroomGraphOfCardEq (by omega))) (by simp [isoBroomGraphOfCardEq, he'])
      · simp only [hzu, ↓reduceIte]
        have hpos := IsTree.lapMinorPerm_pos_of_nonempty hH'
          (S := {⟨z, H.ne_of_adj hwz.symm⟩, ⟨u, huw⟩})
          ⟨⟨u, huw⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
        refine ⟨by linarith, fun heq ↦ False.elim (by linarith)⟩
    · push Not at hfull
      have hS_univ : ∀ x : V, x ∈ S := fun x ↦
        Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) hfull) ▸ Finset.mem_univ x
      by_cases hu_in_p : u ∈ p.support
      · have hp_univ : ∀ x : V, x ∈ p.support := by
          intro x; rcases Finset.mem_union.mp (hS_univ x) with hxp | hxq
          · exact List.mem_toFinset.mp hxp
          · exact List.mem_toFinset.mp (support_toFinset_pathClosed hH p hp u
              (List.mem_toFinset.mpr hu_in_p) v₀ (List.mem_toFinset.mpr p.start_mem_support) x
              (List.mem_toFinset.mp hxq))
        have hcard_p : Fintype.card V = k + 1 := by
          have h1 := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr fun x ↦
            List.mem_toFinset.mpr (hp_univ x))
          rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen,
            Finset.card_univ] at h1; exact h1.symm
        obtain ⟨e, he⟩ := path_isomorphism_of_support_eq_univ hH p hp hlen hcard_p
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu_in_p
        let j : Fin (k + 1) := ⟨i, by omega⟩
        have huj : e u = j := by rw [← hi_eq]; exact he j
        rw [Iso.lapMinorPerm_eq ℝ e {u}, Set.image_singleton, huj,
          lapMinorPerm_pathGraph_singleton]
        refine ⟨permanent_qMatrix_mul_ge hk (by omega), fun heq ↦ ?_⟩
        have h2 : (broomGraph_succ_iso_pathGraph k).symm ⟨1, by omega⟩ = .inl ⟨0, by omega⟩ :=
          (broomGraph_succ_iso_pathGraph k).symm_apply_eq.mpr rfl
        rcases (permanent_qMatrix_mul_eq_iff hk (by omega)).mp heq with hj1 | hjk1
        · refine ⟨(e.trans (broomGraph_succ_iso_pathGraph k).symm).trans
            (isoBroomGraphOfCardEq hcard_p.symm), ?_⟩
          simp [isoBroomGraphOfCardEq, huj, (Fin.ext hj1 : j = ⟨1, by omega⟩), h2]
        · have hrev : TauCeti.pathGraphRevIso (k + 1) ⟨k - 1, by omega⟩ = ⟨1, by omega⟩ := by
            simp only [TauCeti.pathGraphRevIso_apply, Fin.ext_iff, Fin.val_rev]; omega
          refine ⟨((e.trans (TauCeti.pathGraphRevIso (k + 1))).trans
            (broomGraph_succ_iso_pathGraph k).symm).trans (isoBroomGraphOfCardEq hcard_p.symm), ?_⟩
          simp [isoBroomGraphOfCardEq, huj, (Fin.ext hjk1 : j = ⟨k - 1, by omega⟩), hrev, h2]
      · generalize hq_eq : hH.uniquePath u v₀ = q0
        have hq0_in_q : ∀ x, x ∈ q0.support ↔ x ∈ q.support := fun x ↦ by dsimp only [q]; rw [hq_eq]
        cases q0 with
        | nil => exact absurd p.start_mem_support hu_in_p
        | @cons _ z _ huz q' =>
          have hu_leaf : H.IsLeaf u := by
            refine ⟨z, huz, fun y huy ↦ ?_⟩; by_contra hyz
            rcases Finset.mem_union.mp (hS_univ y) with hyp | hyq
            · have hu_not_yv : u ∉ (hH.uniquePath y v₀).support := fun hmem ↦
                hu_in_p (List.mem_toFinset.mp (support_toFinset_pathClosed hH p hp y
                  hyp v₀ (List.mem_toFinset.mpr p.start_mem_support) u hmem))
              have heq_q : Walk.cons huy (hH.uniquePath y v₀) = Walk.cons huz q' :=
                (hH.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff huy _).mpr
                  ⟨hH.uniquePath_isPath y v₀, hu_not_yv⟩)).trans hq_eq
              injections _ h1; exact hyz h1
            · have hyq' : y ∈ (Walk.cons huz q').support :=
                (hq0_in_q y).mpr (List.mem_toFinset.mp hyq)
              have hq_path : (Walk.cons huz q').IsPath := hq_eq ▸ hH.uniquePath_isPath u v₀
              simp only [Walk.support_cons, List.mem_cons] at hyq'
              rcases hyq' with rfl | hyq''
              · exact H.ne_of_adj huy rfl
              · rw [Walk.cons_isPath_iff] at hq_path
                let qy := q'.dropUntil y hyq''
                have heq_q : Walk.cons huy qy = Walk.cons huz q' :=
                  (hH.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff huy qy).mpr
                    ⟨hq_path.1.dropUntil hyq'', fun hmem ↦
                      hq_path.2 (Walk.support_dropUntil_subset_support q' hyq'' hmem)⟩)).trans
                    hq_eq
                injections _ h1; exact hyz h1
          let H' := H.induce {x : V | x ≠ u}
          obtain ⟨hH', hdiam'⟩ := isTree_induce_compl_and_le_diam hH hu_leaf p hp hlen hu_in_p
          have hcard' : Fintype.card {x : V | x ≠ u} = n - 1 := by rw [card_compl_singleton, hn]
          have hcard_lt : n - 1 < n := by have : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr ⟨u⟩; omega
          obtain ⟨ih_le, _⟩ := ih (n - 1) hcard_lt hcard' hH' hdiam' ⟨z, H.ne_of_adj huz.symm⟩
          have hdiam'' : k ≤ H'.diam := hdiam'
          have hnt' : Nontrivial {x : V | x ≠ u} := nontrivial_of_diam_ne_zero (G := H') (by omega)
          have hperm_pos : (0 : ℝ) < (H'.lapMatrix ℝ).permanent := by
            convert IsTree.permanent_lapMatrix_pos hH'
          have hemp : ({x : {x : V | x ≠ u} | (x.1 : V) ∈ (∅ : Set V)} :
              Set {x : V | x ≠ u}) = ∅ := by ext; simp
          have hins : lapMinorPerm ℝ H {u} =
              (H'.lapMatrix ℝ).permanent + lapMinorPerm ℝ H' {⟨z, H.ne_of_adj huz.symm⟩} := by
            have h1 := lapMinorPerm_insert_of_isLeaf ℝ hH.isAcyclic hu_leaf huz ∅; rw [hemp] at h1
            simp only [← Set.singleton_def, Set.mem_empty_iff_false, ↓reduceIte] at h1
            rw [h1, lapMinorPerm_empty]
          rw [hins]; refine ⟨by linarith, fun heq ↦ False.elim (by linarith)⟩

private lemma broomGraph_permanent_bound_and_iff.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hdiam : k ≤ T.diam) :
    ((broomGraph (Fintype.card V) k).lapMatrix ℝ).permanent ≤ lapMinorPerm ℝ T ∅ ∧
      (lapMinorPerm ℝ T ∅ = ((broomGraph (Fintype.card V) k).lapMatrix ℝ).permanent ↔
        Nonempty (T ≃g broomGraph (Fintype.card V) k)) := by
  classical
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] {G : SimpleGraph W},
      Fintype.card W = n → G.IsTree → k ≤ G.diam →
      ((broomGraph (Fintype.card W) k).lapMatrix ℝ).permanent ≤ lapMinorPerm ℝ G ∅ ∧
        (lapMinorPerm ℝ G ∅ = ((broomGraph (Fintype.card W) k).lapMatrix ℝ).permanent ↔
          Nonempty (G ≃g broomGraph (Fintype.card W) k)) from h (Fintype.card V) rfl hT hdiam
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hn hT hdiam
    obtain ⟨v₀, vₖ, p, hp, hlen⟩ := exists_isPath_of_le_diam hT hdiam
    have hkn1 : k + 1 ≤ n := by
      have hle := hp.support_nodup.length_le_card; simp only [Walk.length_support] at hle; omega
    by_cases hnk1 : n = k + 1
    · have hcard_p : Fintype.card V = k + 1 := hn.trans hnk1
      obtain ⟨e, _⟩ := path_isomorphism_of_support_eq_univ hT p hp hlen hcard_p
      let eB : T ≃g broomGraph (Fintype.card V) k :=
        (e.trans (broomGraph_succ_iso_pathGraph k).symm).trans (isoBroomGraphOfCardEq hcard_p.symm)
      have heq : lapMinorPerm ℝ T ∅ = ((broomGraph (Fintype.card V) k).lapMatrix ℝ).permanent := by
        rw [lapMinorPerm_empty]; exact Iso.permanent_lapMatrix_eq ℝ eB
      exact ⟨heq.ge, ⟨fun _ ↦ ⟨eB⟩, fun _ ↦ heq⟩⟩
    · have hgt : k + 1 < n := by omega
      let S := p.support.toFinset
      have hS_card : S.card < Fintype.card V := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen, hn]; omega
      obtain ⟨w, hwS, u, hwu, huniq⟩ := exists_isLeaf_notMem_of_pathClosed hT S
        ⟨v₀, List.mem_toFinset.mpr p.start_mem_support⟩
        (support_toFinset_pathClosed hT p hp) hS_card
      have hw_leaf : T.IsLeaf w := ⟨u, hwu, huniq⟩
      let T' := T.induce {x : V | x ≠ w}
      obtain ⟨hT', hdiam'⟩ := isTree_induce_compl_and_le_diam hT hw_leaf p hp hlen
        (fun h ↦ hwS (List.mem_toFinset.mpr h))
      have hcard' : Fintype.card {x : V | x ≠ w} = n - 1 := by rw [card_compl_singleton, hn]
      obtain ⟨ih_le, _⟩ := ih (n - 1) (by omega) hcard' hT' hdiam'
      obtain ⟨hmin_le, hmin_eq⟩ :=
        rooted_lapMinorPerm_ge_qMatrix hT' hk hdiam' ⟨u, T.ne_of_adj hwu.symm⟩
      have hbroom_step : ((broomGraph (Fintype.card V) k).lapMatrix ℝ).permanent =
          ((broomGraph (Fintype.card {x : V | x ≠ w}) k).lapMatrix ℝ).permanent +
            2 * (qMatrix ℝ (k - 1)).permanent := by
        rw [hn, hcard', permanent_lapMatrix_broomGraph ℝ hk (by omega),
          permanent_lapMatrix_broomGraph ℝ hk (by omega)]
        have hsub1 : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - (1 : ℕ) := Nat.cast_sub (by omega : 1 ≤ n)
        push_cast at hsub1; rw [hsub1]; ring
      have hdel : lapMinorPerm ℝ T ∅ =
          lapMinorPerm ℝ T' ∅ + 2 * lapMinorPerm ℝ T' {⟨u, T.ne_of_adj hwu.symm⟩} := by
        rw [lapMinorPerm_empty, lapMinorPerm_empty]
        exact permanent_lapMatrix_eq_of_isLeaf T hw_leaf hwu
      rw [hdel, hbroom_step]
      refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
      · obtain ⟨e', he'⟩ := hmin_eq (by linarith :
          lapMinorPerm ℝ T' {⟨u, T.ne_of_adj hwu.symm⟩} = (qMatrix ℝ (k - 1)).permanent)
        obtain ⟨e, _⟩ := isoBroomExtendLeaf hw_leaf hwu hk (by omega)
          (e'.trans (isoBroomGraphOfCardEq (by omega))) (by simp [isoBroomGraphOfCardEq, he'])
        exact ⟨e⟩
      · have heq : lapMinorPerm ℝ T ∅ =
            ((broomGraph (Fintype.card V) k).lapMatrix ℝ).permanent := by
          rw [lapMinorPerm_empty]; exact Iso.permanent_lapMatrix_eq ℝ e
        rw [hdel, hbroom_step] at heq; exact heq

/-- **Lemma 2.10 (`line 664`, Brualdi–Goldwasser 1984)**: for every tree `T` of order `n` and
diameter at least `k ≥ 2`, `per L(B(n, k)) ≤ per L(T)`. -/
theorem permanent_lapMatrix_broomGraph_le_of_diam_ge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k)
    (hdiam : k ≤ T.diam) :
    ((broomGraph (Fintype.card V) k).lapMatrix ℝ).permanent ≤ (T.lapMatrix ℝ).permanent := by
  classical
  rw [← lapMinorPerm_empty (R := ℝ) (G := T)]
  exact (broomGraph_permanent_bound_and_iff hT hk hdiam).1

/-- Equality characterization in **Lemma 2.10 (`line 666`)**: `per L(T) = per L(B(n, k))` iff
`T ≃g B(n, k)`. -/
theorem permanent_lapMatrix_eq_broomGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k)
    (hdiam : k ≤ T.diam) :
    (T.lapMatrix ℝ).permanent = ((broomGraph (Fintype.card V) k).lapMatrix ℝ).permanent ↔
      Nonempty (T ≃g broomGraph (Fintype.card V) k) := by
  classical
  rw [← lapMinorPerm_empty (R := ℝ) (G := T)]
  exact (broomGraph_permanent_bound_and_iff hT hk hdiam).2

end Lemma2_10

/-! ### 5. Minimum Laplacian Ratio for Trees of Fixed Diameter (Lemma 2.7) -/
section Lemma2_7

private def pathGraphThreeIsoStarGraph :
    pathGraph 3 ≃g starGraph (Sum.inl () : Unit ⊕ Fin 2) where
  toFun | 0 => .inr 0 | 1 => .inl () | 2 => .inr 1
  invFun | .inl () => 1 | .inr 0 => 0 | .inr 1 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun | .inl () => rfl | .inr i => by fin_cases i <;> rfl
  map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

private lemma lapMinorPerm_adj_mul_le {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsTree) {u y : W} (huy : G.Adj u y) {c : ℕ}
    (hc : c ≤ G.degree y) :
    (c : ℝ) * lapMinorPerm ℝ G {y, u} ≤ lapMinorPerm ℝ G {u} := by
  classical
  rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hG.isAcyclic (R := ℝ) {u}
    (Set.notMem_singleton_iff.mpr (G.ne_of_adj huy.symm))]
  have hcR : (c : ℝ) ≤ (G.degree y : ℝ) := by exact_mod_cast hc
  have hm_pos : (0 : ℝ) < lapMinorPerm ℝ G {y, u} :=
    IsTree.lapMinorPerm_pos_of_nonempty hG ⟨y, Set.mem_insert y _⟩
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hcR hm_pos.le)
    (Finset.sum_nonneg fun z _ ↦
      (IsTree.lapMinorPerm_pos_of_nonempty hG ⟨z, Set.mem_insert z _⟩).le)

private lemma laplacianRatio_pathGraph_bound_and_iff.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hdiam : T.diam = k) :
    laplacianRatio (pathGraph (k + 1)) ≤ laplacianRatio T ∧
      (laplacianRatio T = laplacianRatio (pathGraph (k + 1)) ↔
        Nonempty (T ≃g pathGraph (k + 1)) ∨
          (k = 2 ∧ ∃ m ≥ 2, Nonempty (T ≃g starGraph (Sum.inl () : Unit ⊕ Fin m)))) := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have : Nontrivial V := nontrivial_of_diam_ne_zero (by rw [hdiam]; omega)
    have h1lt : 1 < Fintype.card V := Fintype.one_lt_card
    have htop : T = ⊤ := diam_eq_one.mp hdiam
    have hcard_le : Fintype.card V ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨a, _, _⟩ := Fintype.one_lt_card_iff.mp h1lt
      obtain ⟨b', c', hbc'⟩ := Fintype.one_lt_card_iff.mp
        (by rw [card_compl_singleton]; omega : 1 < Fintype.card {x : V | x ≠ a})
      have hbc_ne : b'.1 ≠ c'.1 := fun h ↦ hbc' (Subtype.ext h)
      have hlen_eq := congrArg Walk.length
        ((hT.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff (htop ▸ b'.2.symm : T.Adj a b'.1)
            _).mpr ⟨(Walk.cons_isPath_iff (htop ▸ hbc_ne : T.Adj b'.1 c'.1) .nil).mpr
              ⟨Walk.IsPath.nil, by simp [hbc_ne]⟩, by simp [b'.2.symm, c'.2.symm]⟩)).trans
          (hT.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff (htop ▸ c'.2.symm : T.Adj a c'.1)
            .nil).mpr ⟨Walk.IsPath.nil, by simp [c'.2.symm]⟩)).symm)
      simp at hlen_eq
    obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by
      have := T.degree_lt_card_verts x; omega
    let he : T ≃g pathGraph (1 + 1) := e.trans (isoPathGraphOfCardEq (by omega))
    have heq := Iso.laplacianRatio_eq he
    exact ⟨heq.ge, ⟨fun _ ↦ Or.inl ⟨he⟩, fun _ ↦ heq⟩⟩
  · by_cases hk2 : k = 2
    · subst hk2; have : Nonempty V := hT.connected.nonempty
      obtain ⟨v₀, v₂, p, hp, hlen⟩ := exists_isPath_of_le_diam hT (by omega : 2 ≤ T.diam)
      let c := p.getVert 1; let a := p.getVert 0; let b := p.getVert 2
      have hac : T.Adj a c := p.adj_getVert_succ (by omega)
      have hcb : T.Adj c b := p.adj_getVert_succ (by omega)
      have hab : a ≠ b := fun h ↦ absurd (hp.getVert_injOn (by simp) (by simp [hlen]) h) (by omega)
      have hadj_c : ∀ x : V, x ≠ c → T.Adj c x := by
        intro x hxc; by_contra hnot; generalize hq_eq : hT.uniquePath c x = q
        have hq_len : 2 ≤ q.length := by
          rw [← hq_eq, hT.uniquePath_length_eq_dist]; by_contra hlt; push Not at hlt
          rcases (by omega : T.dist c x = 0 ∨ T.dist c x = 1) with hd0 | hd1
          · exact hxc ((hT.connected.dist_eq_zero_iff.mp hd0).symm)
          · exact hnot (dist_eq_one_iff_adj.mp hd1)
        cases q with
        | nil => simp at hq_len
        | @cons _ w _ hcw q' =>
          let z := if w = a then b else a
          have hzc : T.Adj z c := by dsimp [z]; split_ifs; exacts [hcb.symm, hac]
          have hzw : z ≠ w := by
            dsimp [z]; split_ifs with hwa
            · exact fun h ↦ hab (hwa.symm.trans h.symm)
            · exact Ne.symm hwa
          have hz_not_q : z ∉ (Walk.cons hcw q').support := by
            intro hzmem
            have hstep1 : (Walk.cons hcw q').takeUntil z hzmem = Walk.cons hzc.symm .nil :=
              (hT.uniquePath_eq_of_isPath
                  ((hq_eq ▸ hT.uniquePath_isPath c x).takeUntil hzmem)).trans
                (hT.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff hzc.symm .nil).mpr
                  ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hzc.symm]⟩)).symm
            have hz_q' : z ∈ q'.support :=
              (List.mem_cons.mp (Walk.support_cons _ _ ▸ hzmem)).resolve_left (T.ne_of_adj hzc)
            rw [Walk.takeUntil_cons] at hstep1
            · injections _ h2; exact hzw h2.symm
            · exact hz_q'
            · exact T.ne_of_adj hzc.symm
          have hpath_zx : (Walk.cons hzc (Walk.cons hcw q')).IsPath :=
            (Walk.cons_isPath_iff hzc _).mpr ⟨hq_eq ▸ hT.uniquePath_isPath c x, hz_not_q⟩
          have hd_le := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := z) (v := x)
          rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hpath_zx,
            Walk.length_cons, hdiam] at hd_le; omega
      have hno_edge : ∀ x y : V, x ≠ c → y ≠ c → ¬ T.Adj x y := by
        intro x y hxc hyc hxy
        have hp1 : (Walk.cons (hadj_c y hyc) .nil).IsPath :=
          (Walk.cons_isPath_iff (hadj_c y hyc) .nil).mpr ⟨Walk.IsPath.nil, by simp [hyc.symm]⟩
        have hp2 : (Walk.cons (hadj_c x hxc) (Walk.cons hxy .nil)).IsPath :=
          (Walk.cons_isPath_iff (hadj_c x hxc) _).mpr
            ⟨(Walk.cons_isPath_iff hxy .nil).mpr ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hxy]⟩,
              by simp [hxc.symm, hyc.symm]⟩
        have hlen_eq := congrArg Walk.length
          ((hT.uniquePath_eq_of_isPath hp2).trans (hT.uniquePath_eq_of_isPath hp1).symm)
        simp at hlen_eq
      let m := Fintype.card {x : V | x ≠ c}
      have hm : 2 ≤ m := by
        have hsub : ({⟨a, T.ne_of_adj hac⟩, ⟨b, T.ne_of_adj hcb.symm⟩} :
            Finset {x : V | x ≠ c}).card ≤ m := Finset.card_le_univ _
        rwa [Finset.card_pair (fun h ↦ hab (congrArg Subtype.val h))] at hsub
      let φ : {x : V | x ≠ c} ≃ Fin m := Fintype.equivFin _
      let eStar : T ≃g starGraph (Sum.inl () : Unit ⊕ Fin m) :=
        { toFun := fun x ↦ if hx : x = c then .inl () else .inr (φ ⟨x, hx⟩)
          invFun := fun | .inl () => c | .inr i => (φ.symm i).1
          left_inv := fun x ↦ by by_cases hx : x = c <;> simp [hx]
          right_inv := by
            rintro (_ | i)
            · simp
            · have hne : (φ.symm i).1 ≠ c := (φ.symm i).2; simp [hne]
          map_rel_iff' := by
            intro x y; change (starGraph (Sum.inl () : Unit ⊕ Fin m)).Adj
              (if hx : x = c then .inl () else .inr (φ ⟨x, hx⟩))
              (if hy : y = c then .inl () else .inr (φ ⟨y, hy⟩)) ↔ T.Adj x y
            by_cases hxc : x = c <;> by_cases hyc : y = c
            · subst hxc hyc; simp
            · subst hxc; simp [hyc, hadj_c y hyc]
            · subst hyc; simp [hxc, (hadj_c x hxc).symm]
            · simp [hxc, hyc, hno_edge x y hxc hyc] }
      have heq_both : laplacianRatio T = laplacianRatio (pathGraph (2 + 1)) := by
        rw [Iso.laplacianRatio_eq eStar, laplacianRatio_starGraph hm,
          Iso.laplacianRatio_eq pathGraphThreeIsoStarGraph, laplacianRatio_starGraph (le_refl 2)]
      exact ⟨heq_both.ge, ⟨fun _ ↦ Or.inr ⟨rfl, m, hm, ⟨eStar⟩⟩, fun _ ↦ heq_both⟩⟩
    · suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] {G : SimpleGraph W},
          Fintype.card W = n → G.IsTree → G.diam = k →
          laplacianRatio (pathGraph (k + 1)) ≤ laplacianRatio G ∧
            (laplacianRatio G = laplacianRatio (pathGraph (k + 1)) ↔
              Nonempty (G ≃g pathGraph (k + 1)) ∨
                (k = 2 ∧ ∃ m ≥ 2, Nonempty (G ≃g starGraph (Sum.inl () : Unit ⊕ Fin m)))) from
        h (Fintype.card V) rfl hT hdiam
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro V _ T hn hT hdiam; classical
        obtain ⟨v₀, vₖ, p, hp, hlen⟩ := exists_isPath_of_le_diam hT (by omega : k ≤ T.diam)
        have hkn1 : k + 1 ≤ n := by
          have hle := hp.support_nodup.length_le_card; simp only [Walk.length_support] at hle; omega
        by_cases hnk1 : n = k + 1
        · obtain ⟨e, _⟩ := path_isomorphism_of_support_eq_univ hT p hp hlen (hn.trans hnk1)
          have heq := Iso.laplacianRatio_eq e; exact ⟨heq.ge, ⟨fun _ ↦ Or.inl ⟨e⟩, fun _ ↦ heq⟩⟩
        · have hgt : k + 1 < n := by omega
          let S := p.support.toFinset
          have hS_card : S.card < Fintype.card V := by
            rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen, hn]; omega
          obtain ⟨w, hwS, u, hwu, huniq⟩ := exists_isLeaf_notMem_of_pathClosed hT S
            ⟨v₀, List.mem_toFinset.mpr p.start_mem_support⟩
            (support_toFinset_pathClosed hT p hp) hS_card
          have hw_leaf : T.IsLeaf w := ⟨u, hwu, huniq⟩
          let T' := T.induce {x : V | x ≠ w}
          obtain ⟨hT', hd_ge⟩ := isTree_induce_compl_and_le_diam hT hw_leaf p hp hlen
            (fun h ↦ hwS (List.mem_toFinset.mpr h))
          have hcard' : Fintype.card {x : V | x ≠ w} = n - 1 := by rw [card_compl_singleton, hn]
          have hdiam' : T'.diam = k := by
            have : Nonempty {x : V | x ≠ w} := hT'.connected.nonempty
            have : Nonempty V := hT.connected.nonempty
            obtain ⟨a, b, hab⟩ := T'.exists_dist_eq_diam
            let emb : T' ↪g T := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
            have hmap_path : ((hT'.uniquePath a b).map emb.toRelHom).IsPath :=
              (hT'.uniquePath_isPath a b).map emb.injective
            have hmap_eq : (hT'.uniquePath a b).map emb.toRelHom = hT.uniquePath a.1 b.1 :=
              hT.uniquePath_eq_of_isPath hmap_path
            have hd_T :=
              dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := a.1) (v := b.1)
            rw [← hT.uniquePath_length_eq_dist, ← hmap_eq,
              Walk.length_map, hT'.uniquePath_length_eq_dist, hab] at hd_T
            have hd_ge' : k ≤ T'.diam := hd_ge; omega
          obtain ⟨ih_le, _⟩ := ih (n - 1) (by omega) hcard' hT' hdiam'
          let u' : {x : V | x ≠ w} := ⟨u, T.ne_of_adj hwu.symm⟩
          have hnt' : Nontrivial {x : V | x ≠ w} :=
            nontrivial_of_diam_ne_zero (G := T') (hdiam' ▸ (by omega : k ≠ 0))
          have hPD_rel : (degreeProd T : ℝ) * (T'.degree u' : ℝ) =
              (degreeProd T' : ℝ) * ((T'.degree u' : ℝ) + 1) := by
            obtain ⟨eAtt⟩ := isoAttachLeavesOneOfIsLeaf hw_leaf hwu
            have h1 := degreeProd_attachLeaves T' u' 1 rfl
            rw [← Iso.degreeProd_eq eAtt] at h1
            have h2 : ((degreeProd T * T'.degree u' : ℕ) : ℝ) =
                ((degreeProd T' * (T'.degree u' + 1) : ℕ) : ℝ) := congrArg Nat.cast h1
            push_cast at h2; exact h2
          have hminor_bound : ∀ y ∈ T'.neighborFinset u',
              lapMinorPerm ℝ T' {y, u'} ≤ lapMinorPerm ℝ T' {u'} := by
            intro y hy; have hadj_uy : T'.Adj u' y := (mem_neighborFinset T' u' y).mp hy
            simpa using lapMinorPerm_adj_mul_le hT' hadj_uy
              ((SimpleGraph.degree_pos_iff_exists_adj T' y).mpr ⟨u', hadj_uy.symm⟩)
          have hex_y0 : ∃ y₀ ∈ T'.neighborFinset u', 2 ≤ T'.degree y₀ := by
            by_contra hnot; push Not at hnot
            have hdist1 : ∀ x : {x : V | x ≠ w}, T'.dist u' x ≤ 1 := by
              intro x; rw [← hT'.uniquePath_length_eq_dist]
              generalize hq_eq : hT'.uniquePath u' x = q
              cases q with
              | nil => simp
              | @cons _ y _ huy q' =>
                cases q' with
                | nil => simp
                | @cons _ z _ hyz q'' =>
                  exfalso
                  have hlt2 := hnot y ((mem_neighborFinset T' u' y).mpr huy)
                  have hqp : (Walk.cons huy (Walk.cons hyz q'')).IsPath :=
                    hq_eq ▸ hT'.uniquePath_isPath u' x
                  rw [Walk.cons_isPath_iff, Walk.support_cons, List.mem_cons] at hqp
                  have hzu : z ≠ u' := fun h ↦ hqp.2 (Or.inr (h ▸ Walk.start_mem_support _))
                  have hsub : ({z, u'} : Finset {x : V | x ≠ w}) ⊆ T'.neighborFinset y := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with hvz | hvu
                    · rw [hvz]; exact (mem_neighborFinset T' y z).mpr hyz
                    · rw [hvu]; exact (mem_neighborFinset T' y u').mpr huy.symm
                  have hcard_le := Finset.card_le_card hsub
                  rw [Finset.card_pair hzu, card_neighborFinset_eq_degree] at hcard_le; omega
            have : Nonempty {x : V | x ≠ w} := hT'.connected.nonempty
            obtain ⟨a, b, hab⟩ := T'.exists_dist_eq_diam
            have htri : T'.dist a b ≤
                ((hT'.uniquePath u' a).reverse.append (hT'.uniquePath u' b)).length :=
              SimpleGraph.dist_le _
            simp only [Walk.length_append, Walk.length_reverse,
              hT'.uniquePath_length_eq_dist] at htri
            have ha1 := hdist1 a; have hb1 := hdist1 b
            dsimp only [T'] at htri ha1 hb1 hab hd_ge; omega
          obtain ⟨y₀, hy₀, hdeg_y0⟩ := hex_y0
          have hstrict_y0 : lapMinorPerm ℝ T' {y₀, u'} < lapMinorPerm ℝ T' {u'} := by
            have hle := lapMinorPerm_adj_mul_le hT' ((mem_neighborFinset T' u' y₀).mp hy₀) hdeg_y0
            have hm_pos : (0 : ℝ) < lapMinorPerm ℝ T' {y₀, u'} :=
              IsTree.lapMinorPerm_pos_of_nonempty hT' ⟨y₀, Set.mem_insert y₀ _⟩
            push_cast at hle; linarith
          have hsum_lt : (∑ y ∈ T'.neighborFinset u', lapMinorPerm ℝ T' {y, u'}) <
              (T'.degree u' : ℝ) * lapMinorPerm ℝ T' {u'} := by
            have h1 := Finset.sum_lt_sum hminor_bound ⟨y₀, hy₀, hstrict_y0⟩
            rwa [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] at h1
          have hperm_T' : (T'.lapMatrix ℝ).permanent <
              2 * (T'.degree u' : ℝ) * lapMinorPerm ℝ T' {u'} := by
            rw [IsAcyclic.permanent_lapMatrix_eq_degree_mul_add_sum hT'.isAcyclic (R := ℝ) u']
            change _ + ∑ y ∈ T'.neighborFinset u', lapMinorPerm ℝ T' {y, u'} < _; linarith
          have hdu_pos : (0 : ℝ) < (T'.degree u' : ℝ) := by
            obtain ⟨z, hz⟩ := exists_ne u'; obtain ⟨q⟩ := hT'.connected u' z
            cases q with
            | nil => exact absurd rfl hz
            | @cons _ v _ hadj _ =>
              exact_mod_cast (SimpleGraph.degree_pos_iff_exists_adj T' u').mpr ⟨v, hadj⟩
          have hPD'_pos : (0 : ℝ) < (degreeProd T' : ℝ) :=
            Nat.cast_pos.mpr (degreeProd_pos_of_isTree hT')
          have hPD_pos : (0 : ℝ) < (degreeProd T : ℝ) := by
            have : Nontrivial V := nontrivial_of_diam_ne_zero (G := T) (by omega)
            exact_mod_cast degreeProd_pos_of_isTree hT
          have hratio_lt : laplacianRatio T' < laplacianRatio T := by
            rw [laplacianRatio_def, laplacianRatio_def,
              permanent_lapMatrix_eq_of_isLeaf T hw_leaf hwu, div_lt_div_iff₀ hPD'_pos hPD_pos]
            have hmul : (T'.lapMatrix ℝ).permanent * ((degreeProd T : ℝ) * (T'.degree u' : ℝ)) <
                ((T'.lapMatrix ℝ).permanent + 2 * lapMinorPerm ℝ T' {u'}) *
                  ((degreeProd T' : ℝ) * (T'.degree u' : ℝ)) := by rw [hPD_rel]; nlinarith
            change (T'.lapMatrix ℝ).permanent * (degreeProd T : ℝ) < _; nlinarith
          have hgt_P := lt_of_le_of_lt ih_le hratio_lt
          refine ⟨hgt_P.le, ⟨fun heq ↦ absurd heq hgt_P.ne', fun h ↦ ?_⟩⟩
          rcases h with ⟨⟨e⟩⟩ | ⟨hk2', _⟩
          · exact absurd (Iso.laplacianRatio_eq e) hgt_P.ne'
          · omega

/-- **Lemma 2.7 (`line 282`, Brualdi–Goldwasser 1984)**: for every tree `T` of diameter `k ≥ 1`,
`π(P_{k+1}) ≤ π(T)`. -/
theorem laplacianRatio_pathGraph_le_of_diam_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hdiam : T.diam = k) :
    laplacianRatio (pathGraph (k + 1)) ≤ laplacianRatio T :=
  (laplacianRatio_pathGraph_bound_and_iff hT hk hdiam).1

/-- Equality characterization in **Lemma 2.7 (`line 282`)**: `π(T) = π(P_{k+1})` iff
`T ≃g P_{k+1}` or `k = 2` and `T` is a star `S_{m+1}` (`m ≥ 2`). -/
theorem laplacianRatio_eq_pathGraph_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hdiam : T.diam = k) :
    laplacianRatio T = laplacianRatio (pathGraph (k + 1)) ↔
      Nonempty (T ≃g pathGraph (k + 1)) ∨
        (k = 2 ∧ ∃ m ≥ 2, Nonempty (T ≃g starGraph (Sum.inl () : Unit ⊕ Fin m))) :=
  (laplacianRatio_pathGraph_bound_and_iff hT hk hdiam).2
end Lemma2_7
end Papers.arxiv_2402_15669
