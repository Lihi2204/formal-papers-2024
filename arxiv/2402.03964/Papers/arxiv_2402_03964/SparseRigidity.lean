module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v1),
   https://arxiv.org/abs/2402.03964v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_03964.BiangularWeighing
public import Papers.arxiv_2402_03964.DesignBounds

import Mathlib.Data.Fintype.Prod

/-!
# Sparse APMUB Rigidity and Parallel-Class Forcing

Establishes Cauchy–Schwarz entry-norm and support-intersection rigidity for sparse Almost Perfect
Mutually Unbiased Bases (APMUBs and APRMUBs) and proves parallel-class forcing for real sparse
APRMUBs at $(q, e, d, r) = (5, 1, 20, 6)$ under standard Lean axioms, reducing the non-existence
of $6$ sparse APRMUBs in $\mathbb{R}^{20}$ (proved in `UniformRBDRefutation.lean`) to the
non-existence of a $6$-class uniform resolvable block design with $(k, s, \mu) = (4, 5, 1)$.

## Main declarations

- **Sparse APMUB & APRMUB rigidity**:
  `Papers.arxiv_2402_03964.isComplexWeighingMatrix_of_sparse_isAPMUBFamily`,
  `Papers.arxiv_2402_03964.card_support_inter_le_one_of_sparse_isAPMUBFamily`,
  `Papers.arxiv_2402_03964.isRealWeighingMatrix_of_sparse_isAPRMUBFamily`,
  `Papers.arxiv_2402_03964.card_support_inter_le_one_of_sparse_isAPRMUBFamily`.
- **Parallel-class forcing at $(k, s, \mu, r) = (4, 5, 1, 6)$**:
  `Papers.arxiv_2402_03964.exists_isUniformRBD_of_six_sparse_aprmub_twenty`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v1`):
  - Section 5.1, Corollary 2 (, lines 761–764), Corollary 3
    (, lines 768–771), and Section 5.3 (lines 1171–1172):
    `isComplexWeighingMatrix_of_sparse_isAPMUBFamily`,
    `isRealWeighingMatrix_of_sparse_isAPRMUBFamily`,
    `card_support_inter_le_one_of_sparse_isAPMUBFamily`,
    `card_support_inter_le_one_of_sparse_isAPRMUBFamily`,
    `exists_isUniformRBD_of_six_sparse_aprmub_twenty`.

## Formalization Notes

- Supports the counterexample in `UniformRBDRefutation.lean` to the unedited $q + 1$ count in
  Section 5.1, Corollary 2 (, lines 761–764; see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_03964

open Finset Matrix BlockDesign
open scoped Matrix

/-! ### 1. General Sparse APMUB Cauchy–Schwarz Rigidity -/

section SparseRigidity

private noncomputable def nzInd (z : ℂ) : ℝ := by classical exact if z = 0 then 0 else 1

private lemma nzInd_eq_zero {z : ℂ} (hz : z = 0) : nzInd z = 0 := by unfold nzInd; simp [hz]

private lemma nzInd_eq_one {z : ℂ} (hz : z ≠ 0) : nzInd z = 1 := by unfold nzInd; simp [hz]

private lemma norm_mul_le_half_sq_nzInd (u v : ℂ) :
    ‖u‖ * ‖v‖ ≤ (‖u‖ ^ 2 * nzInd v + nzInd u * ‖v‖ ^ 2) / 2 := by
  by_cases hu : u = 0
  · simp [hu, nzInd_eq_zero]
  · by_cases hv : v = 0
    · simp [hv, nzInd_eq_zero]
    · rw [nzInd_eq_one hu, nzInd_eq_one hv]; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_eq_of_norm_mul_eq_half_sq_nzInd {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ‖u‖ * ‖v‖ = (‖u‖ ^ 2 * nzInd v + nzInd u * ‖v‖ ^ 2) / 2) : ‖u‖ = ‖v‖ := by
  rw [nzInd_eq_one hu, nzInd_eq_one hv] at heq
  linarith [sq_eq_zero_iff.mp (show (‖u‖ - ‖v‖) ^ 2 = 0 by linarith)]

private lemma sum_col_norm_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsComplexOrthonormalBasis M) (x : n) : ∑ i : n, ‖M i x‖ ^ 2 = 1 := by
  have hdiag : (Mᴴ * M) x x = (1 : Matrix n n ℂ) x x := by rw [hM.conjTranspose_mul]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  have hre : (∑ i : n, Mᴴ x i * M i x).re = 1 := by rw [hdiag, Complex.one_re]
  rw [Complex.re_sum] at hre
  rwa [Finset.sum_congr rfl fun i _ ↦ by
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]] at hre

private lemma sum_row_norm_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsComplexOrthonormalBasis M) (i : n) : ∑ x : n, ‖M i x‖ ^ 2 = 1 := by
  simpa using sum_col_norm_sq_eq_one hM.conjTranspose i

private lemma card_row_support_eq_of_hasBasisSparsity {ι n R : Type*} [Fintype n] [Zero R]
    [DecidableEq R] {k s : ℕ} {M : ι → Matrix n n R} (hk : 0 < k) (hs : 0 < s)
    (hd : Fintype.card n = k * s) (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) (l : ι) (i : n) :
    #(Finset.univ.filter (fun x : n ↦ M l i x ≠ 0)) = k := by
  have hsp_i := (hasBasisSparsity_iff.mp hsp) l i
  rw [vectorSparsity_apply, hd] at hsp_i
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hks_ne : ((k * s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hk hs).ne'
  have hmul := congr_arg (· * ((k * s : ℕ) : ℝ)) hsp_i
  rw [div_mul_cancel₀ _ hks_ne, Nat.cast_mul] at hmul
  have hrhs : (1 - 1 / (s : ℝ)) * ((k : ℝ) * (s : ℝ)) = (k : ℝ) * (s : ℝ) - (k : ℝ) := by field_simp
  have hpartR : (#(Finset.univ.filter (fun x : n ↦ M l i x = 0)) : ℝ) +
      (#(Finset.univ.filter (fun x : n ↦ M l i x ≠ 0)) : ℝ) = (k : ℝ) * (s : ℝ) := by
    exact_mod_cast (show #(Finset.univ.filter (fun x : n ↦ M l i x = 0)) +
      #(Finset.univ.filter (fun x : n ↦ M l i x ≠ 0)) = k * s by
      simpa [hd] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
        (p := fun x : n ↦ M l i x = 0))
  exact_mod_cast (show (#(Finset.univ.filter (fun x : n ↦ M l i x ≠ 0)) : ℝ) = k by linarith)

private lemma sum_nzInd_row_eq {ι n : Type*} [Fintype n] {k s : ℕ} {M : ι → Matrix n n ℂ}
    (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) (l : ι) (i : n) :
    ∑ x : n, nzInd (M l i x) = (k : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : n ↦ M l i x ≠ 0),
    Finset.sum_congr rfl fun x hx ↦ nzInd_eq_one (Finset.mem_filter.mp hx).2,
    Finset.sum_eq_zero fun x hx ↦ nzInd_eq_zero (not_not.mp (Finset.mem_filter.mp hx).2),
    add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_row_support_eq_of_hasBasisSparsity hk hs hd hsp l i]

private lemma sparse_beta_div_sqrt_eq {k s d : ℕ} (hk : 0 < k) (hs : 0 < s) (hd : d = k * s) :
    Real.sqrt ((s : ℝ) / (k : ℝ)) / Real.sqrt (d : ℝ) = 1 / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (hd ▸ Nat.mul_pos hk hs)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hdR.le, hd, Nat.cast_mul]; field_simp

private lemma sparse_sum_norm_complexRowInner_eq {ι n : Type*} [Fintype n] [DecidableEq n]
    {k s : ℕ} {M : ι → Matrix n n ℂ} (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hM : IsAPMUBFamily (Real.sqrt ((s : ℝ) / (k : ℝ))) M) {l m : ι} (hlm : l ≠ m) (i : n) :
    ∑ j : n, ‖complexRowInner (M l i) (M m j)‖ = (k : ℝ) := by
  have hangle := hM.card_angle_eq hlm (hd ▸ Nat.mul_pos hk hs) i
  have hval := sparse_beta_div_sqrt_eq hk hs hd
  rw [hval] at hangle
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let S := Finset.univ.filter (fun j : n ↦ ‖complexRowInner (M l i) (M m j)‖ = 1 / (k : ℝ))
  have hcard : (#S : ℝ) = (k : ℝ) ^ 2 := by
    rw [hangle, hd, Nat.cast_mul, Real.sq_sqrt (by positivity)]; field_simp
  have hΔ := (isAPMUBFamily_iff.mp hM).2.2.2 l m hlm i
  have hsum : ∑ j : n, ‖complexRowInner (M l i) (M m j)‖ = ∑ j ∈ S, (1 / (k : ℝ)) := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ (hΔ j).elim id fun h1 ↦
      False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hval ▸ h1⟩))]
    exact Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]; field_simp

private lemma sum_col_norm_sq_mul_nzInd_eq {ι n : Type*} [Fintype n] [DecidableEq n]
    {k s : ℕ} {M : ι → Matrix n n ℂ} {l : ι} (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hONB : IsComplexOrthonormalBasis (M l)) (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) (m : ι) :
    ∑ i : n, ∑ j : n, ∑ x : n, ‖M l i x‖ ^ 2 * nzInd (M m j x) =
      (Fintype.card n : ℝ) * (k : ℝ) := by
  calc ∑ i : n, ∑ j : n, ∑ x : n, ‖M l i x‖ ^ 2 * nzInd (M m j x)
    _ = ∑ x : n, (∑ i : n, ‖M l i x‖ ^ 2) * (∑ j : n, nzInd (M m j x)) := by
        trans ∑ x : n, ∑ i : n, ∑ j : n, ‖M l i x‖ ^ 2 * nzInd (M m j x)
        · symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j : n, ∑ x : n, nzInd (M m j x) := by
        simp_rw [sum_col_norm_sq_eq_one hONB, one_mul]; exact Finset.sum_comm
    _ = (Fintype.card n : ℝ) * (k : ℝ) := by
        rw [Finset.sum_congr rfl fun j _ ↦ sum_nzInd_row_eq hk hs hd hsp m j,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sparse_cross_equality {ι n : Type*} [Fintype n] [DecidableEq n]
    {k s : ℕ} {M : ι → Matrix n n ℂ} (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hM : IsAPMUBFamily (Real.sqrt ((s : ℝ) / (k : ℝ))) M)
    (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) {l m : ι} (hlm : l ≠ m) :
    (∀ i j : n, ‖complexRowInner (M l i) (M m j)‖ = ∑ x : n, ‖M l i x‖ * ‖M m j x‖) ∧
      ∀ i j x : n, M l i x ≠ 0 → M m j x ≠ 0 → ‖M l i x‖ = ‖M m j x‖ := by
  have hONB := (isAPMUBFamily_iff.mp hM).2.2.1
  have htri : ∀ i j : n, ‖complexRowInner (M l i) (M m j)‖ ≤ ∑ x : n, ‖M l i x‖ * ‖M m j x‖ :=
    fun i j ↦ by
      rw [complexRowInner_apply (M l i) (M m j)]
      exact (norm_sum_le Finset.univ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ by simp))
  have hamgm := fun i j x ↦ norm_mul_le_half_sq_nzInd (M l i x) (M m j x)
  have hsum_lhs : ∑ i : n, ∑ j : n, ‖complexRowInner (M l i) (M m j)‖ =
      (Fintype.card n : ℝ) * (k : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ sparse_sum_norm_complexRowInner_eq hk hs hd hM hlm i,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_term1 := sum_col_norm_sq_mul_nzInd_eq hk hs hd (hONB l) hsp m
  have hsum_term2 : ∑ i : n, ∑ j : n, ∑ x : n, nzInd (M l i x) * ‖M m j x‖ ^ 2 =
      (Fintype.card n : ℝ) * (k : ℝ) := by
    rw [Finset.sum_comm]
    simpa only [mul_comm (nzInd _)] using sum_col_norm_sq_mul_nzInd_eq hk hs hd (hONB m) hsp l
  have hsum_rhs : ∑ p : n × n, ∑ x : n,
      (‖M l p.1 x‖ ^ 2 * nzInd (M m p.2 x) + nzInd (M l p.1 x) * ‖M m p.2 x‖ ^ 2) / 2 =
      (Fintype.card n : ℝ) * (k : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ i j : n, ∑ x : n,
        (‖M l i x‖ ^ 2 * nzInd (M m j x) + nzInd (M l i x) * ‖M m j x‖ ^ 2) / 2 =
        ((∑ x : n, ‖M l i x‖ ^ 2 * nzInd (M m j x)) +
          ∑ x : n, nzInd (M l i x) * ‖M m j x‖ ^ 2) / 2 := fun i j ↦ by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ hpt i j, ← Finset.sum_div, Finset.sum_add_distrib],
      ← Finset.sum_div, Finset.sum_add_distrib, hsum_term1, hsum_term2]; ring
  have hmid_le : ∀ p : n × n, ‖complexRowInner (M l p.1) (M m p.2)‖ ≤
      ∑ x : n, ‖M l p.1 x‖ * ‖M m p.2 x‖ := fun p ↦ htri p.1 p.2
  have htop_le : ∀ p : n × n, ∑ x : n, ‖M l p.1 x‖ * ‖M m p.2 x‖ ≤
      ∑ x : n, (‖M l p.1 x‖ ^ 2 * nzInd (M m p.2 x) + nzInd (M l p.1 x) * ‖M m p.2 x‖ ^ 2) / 2 :=
    fun p ↦ Finset.sum_le_sum fun x _ ↦ hamgm p.1 p.2 x
  have htot : ∑ p : n × n, ‖complexRowInner (M l p.1) (M m p.2)‖ = ∑ p : n × n, ∑ x : n,
      (‖M l p.1 x‖ ^ 2 * nzInd (M m p.2 x) + nzInd (M l p.1 x) * ‖M m p.2 x‖ ^ 2) / 2 := by
    rw [Fintype.sum_prod_type, hsum_lhs, hsum_rhs]
  have hmid_top := le_antisymm (Finset.sum_le_sum fun p _ ↦ htop_le p)
    (htot ▸ Finset.sum_le_sum fun p _ ↦ hmid_le p)
  have hp_tri := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun p _ ↦ hmid_le p).mp
    (htot.trans hmid_top.symm)
  have hp_amgm := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun p _ ↦ htop_le p).mp hmid_top
  refine ⟨fun i j ↦ hp_tri (i, j) (Finset.mem_univ _), fun i j x hx₁ hx₂ ↦
    norm_eq_of_norm_mul_eq_half_sq_nzInd hx₁ hx₂ ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      fun y _ ↦ hamgm i j y).mp (hp_amgm (i, j) (Finset.mem_univ _)) x (Finset.mem_univ x))⟩

/-- **Sparse APMUB Weighing-Matrix Rigidity**: in any complex APMUB family `M : ι → Matrix n n ℂ`
of `1 < Fintype.card ι` bases on `Fintype.card n = k * s` coordinates (`0 < k`, `0 < s`) with
parameter `β = Real.sqrt ((s : ℝ) / (k : ℝ))` and basis sparsity `1 - 1 / (s : ℝ)`, every basis
matrix `M l` is automatically a complex weighing matrix of weight `k`. -/
theorem isComplexWeighingMatrix_of_sparse_isAPMUBFamily {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {k s : ℕ} {M : ι → Matrix n n ℂ} (hι : 1 < Fintype.card ι)
    (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hM : IsAPMUBFamily (Real.sqrt ((s : ℝ) / (k : ℝ))) M)
    (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) (l : ι) :
    IsComplexWeighingMatrix (k : ℝ) (M l) := by
  obtain ⟨m, hlm⟩ : ∃ m : ι, l ≠ m := by
    by_contra! hall
    exact absurd (Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).symm.trans (hall b)) (by omega)
  rcases sparse_cross_equality hk hs hd hM hsp hlm with ⟨htri_eq, hnorm_eq⟩
  rcases isAPMUBFamily_iff.mp hM with ⟨_, _, hONB, hΔ⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hval := sparse_beta_div_sqrt_eq hk hs hd
  have hsq_le : ∀ i x : n, M l i x ≠ 0 → ‖M l i x‖ ^ 2 ≤ 1 / (k : ℝ) := by
    intro i x hx
    obtain ⟨j, hj⟩ : ∃ j : n, M m j x ≠ 0 := by
      by_contra! hall0
      have h0 : ∑ j : n, ‖M m j x‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hall0 j]
      linarith [sum_col_norm_sq_eq_one (hONB m) x]
    have hterm_le : ‖M l i x‖ * ‖M m j x‖ ≤ ∑ y : n, ‖M l i y‖ * ‖M m j y‖ :=
      Finset.single_le_sum (f := fun y : n ↦ ‖M l i y‖ * ‖M m j y‖)
        (fun y _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ x)
    rw [← hnorm_eq i j x hx hj, ← sq, ← htri_eq i j] at hterm_le
    have hpos : 0 < ‖M l i x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rcases hΔ l m hlm i j with h0 | h1 <;> [linarith; (rw [hval] at h1; linarith)]
  rw [isComplexWeighingMatrix_iff_norm]
  refine ⟨hkR, (hONB l).conjTranspose_mul, fun i x ↦ ?_⟩
  by_cases hx : M l i x = 0
  · exact Or.inl hx
  · right
    let S := Finset.univ.filter (fun y : n ↦ M l i y ≠ 0)
    have hsumS : ∑ y ∈ S, ‖M l i y‖ ^ 2 = 1 := by
      rw [← sum_row_norm_sq_eq_one (hONB l) i]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
      have hy0 : M l i y = 0 := by
        by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
      simp [hy0]
    have hsum_const : ∑ _y ∈ S, (1 / (k : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, card_row_support_eq_of_hasBasisSparsity hk hs hd hsp l i,
        mul_one_div_cancel hkR.ne']
    have hx_sq : ‖M l i x‖ ^ 2 = 1 / (k : ℝ) :=
      (Finset.sum_eq_sum_iff_of_le (s := S) fun y hy ↦ hsq_le i y (Finset.mem_filter.mp hy).2).mp
        (hsumS.trans hsum_const.symm) x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [hx_sq, div_pow, one_pow, Real.sq_sqrt hkR.le])

/-- **Sparse APMUB Support-Intersection Rigidity**: under the hypotheses of
`isComplexWeighingMatrix_of_sparse_isAPMUBFamily`, any two row supports from distinct bases `l ≠ m`
intersect in at most `1` coordinate. -/
theorem card_support_inter_le_one_of_sparse_isAPMUBFamily {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {k s : ℕ} {M : ι → Matrix n n ℂ} (hι : 1 < Fintype.card ι)
    (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hM : IsAPMUBFamily (Real.sqrt ((s : ℝ) / (k : ℝ))) M)
    (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) {l m : ι} (hlm : l ≠ m) (i j : n) :
    #(Finset.univ.filter (fun x : n ↦ M l i x ≠ 0) ∩
        Finset.univ.filter (fun x : n ↦ M m j x ≠ 0)) ≤ 1 := by
  have hWl := isComplexWeighingMatrix_of_sparse_isAPMUBFamily hι hk hs hd hM hsp l
  have hWm := isComplexWeighingMatrix_of_sparse_isAPMUBFamily hι hk hs hd hM hsp m
  rcases sparse_cross_equality hk hs hd hM hsp hlm with ⟨htri_eq, _⟩
  let I := Finset.univ.filter (fun x : n ↦ M l i x ≠ 0) ∩
    Finset.univ.filter (fun x : n ↦ M m j x ≠ 0)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_I : ∑ x : n, ‖M l i x‖ * ‖M m j x‖ = (#I : ℝ) * (1 / (k : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ I) fun x _ hx ↦ by
      simp only [I, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and_or, not_not] at hx
      rcases hx with hx0 | hx0 <;> simp [hx0]]
    have hcongr : ∀ x ∈ I, ‖M l i x‖ * ‖M m j x‖ = 1 / (k : ℝ) := fun x hx ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hxl, hxm⟩
      rw [(hWl.entry_eq_zero_or_norm_eq i x).resolve_left (Finset.mem_filter.mp hxl).2,
        (hWm.entry_eq_zero_or_norm_eq j x).resolve_left (Finset.mem_filter.mp hxm).2,
        div_mul_div_comm, one_mul, Real.mul_self_sqrt hkR.le]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hub := (isBetaAMUBFamily_iff.mp hM.isBetaAMUBFamily).2 l m hlm i j
  rw [sparse_beta_div_sqrt_eq hk hs hd, htri_eq i j, hsum_I] at hub
  have hmul := mul_le_mul_of_nonneg_right hub hkR.le
  rw [mul_assoc, one_div_mul_cancel hkR.ne', mul_one] at hmul
  exact_mod_cast hmul

/-- Real counterpart of `isComplexWeighingMatrix_of_sparse_isAPMUBFamily` for APRMUB families. -/
theorem isRealWeighingMatrix_of_sparse_isAPRMUBFamily {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {k s : ℕ} {M : ι → Matrix n n ℝ} (hι : 1 < Fintype.card ι)
    (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hM : IsAPRMUBFamily (Real.sqrt ((s : ℝ) / (k : ℝ))) M)
    (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) (l : ι) :
    IsRealWeighingMatrix (k : ℝ) (M l) := by
  have hc := isComplexWeighingMatrix_of_sparse_isAPMUBFamily hι hk hs hd
    hM.toComplex hsp.toComplex l
  rw [isRealWeighingMatrix_iff_abs]
  refine ⟨hc.pos, ((isAPRMUBFamily_iff.mp hM).2.2.1 l).transpose_mul, fun i j ↦ ?_⟩
  rcases hc.entry_eq_zero_or_norm_eq i j with h0 | hnorm
  · exact Or.inl (Complex.ofReal_eq_zero.mp (by simpa using h0))
  · exact Or.inr (by simpa [Complex.norm_real] using hnorm)

/-- Real counterpart of `card_support_inter_le_one_of_sparse_isAPMUBFamily` for APRMUB families. -/
theorem card_support_inter_le_one_of_sparse_isAPRMUBFamily {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {k s : ℕ} {M : ι → Matrix n n ℝ} (hι : 1 < Fintype.card ι)
    (hk : 0 < k) (hs : 0 < s) (hd : Fintype.card n = k * s)
    (hM : IsAPRMUBFamily (Real.sqrt ((s : ℝ) / (k : ℝ))) M)
    (hsp : HasBasisSparsity (1 - 1 / (s : ℝ)) M) {l m : ι} (hlm : l ≠ m) (i j : n) :
    #(Finset.univ.filter (fun x : n ↦ M l i x ≠ 0) ∩
        Finset.univ.filter (fun x : n ↦ M m j x ≠ 0)) ≤ 1 := by
  have hc := card_support_inter_le_one_of_sparse_isAPMUBFamily hι hk hs hd
    hM.toComplex hsp.toComplex hlm i j
  have hf : ∀ r : ι, ∀ a : n,
      Finset.univ.filter (fun x : n ↦ ((M r).map Complex.ofReal) a x ≠ 0) =
        Finset.univ.filter (fun x : n ↦ M r a x ≠ 0) := fun r a ↦ by ext x; simp
  rwa [hf l i, hf m j] at hc

end SparseRigidity

/-! ### 2. Real Parallel-Class Forcing at $(q, e, d, r) = (5, 1, 20, 6)$ -/

section ParallelClassForcing

private lemma card_rowSupp_inter_ne_three {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : IsRealWeighingMatrix 4 W) {i₁ i₂ : n} (hne : i₁ ≠ i₂) :
    #(Finset.univ.filter (fun y : n ↦ W i₁ y ≠ 0) ∩
        Finset.univ.filter (fun y : n ↦ W i₂ y ≠ 0)) ≠ 3 := by
  let I := Finset.univ.filter (fun y : n ↦ W i₁ y ≠ 0) ∩
    Finset.univ.filter (fun y : n ↦ W i₂ y ≠ 0)
  have horth := hW.isRealOrthonormalBasis.realRowInner_eq_zero_of_ne hne
  rw [realRowInner_apply] at horth
  have hsumI : ∑ y ∈ I, W i₁ y * W i₂ y = 0 := by
    rw [← horth]
    refine Finset.sum_subset (Finset.subset_univ I) fun y _ hy ↦ ?_
    by_cases h1 : W i₁ y = 0
    · simp [h1]
    · have h2 : W i₂ y = 0 := by
        by_contra h2
        exact hy (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, h2⟩⟩)
      simp [h2]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpm : ∀ y ∈ I, 4 * (W i₁ y * W i₂ y) = 1 ∨ 4 * (W i₁ y * W i₂ y) = -1 := fun y hy ↦ by
    rcases Finset.mem_inter.mp hy with ⟨hy₁, hy₂⟩
    have e₁ := ((isRealWeighingMatrix_iff.mp hW).2.2 i₁ y).resolve_left (Finset.mem_filter.mp hy₁).2
    have e₂ := ((isRealWeighingMatrix_iff.mp hW).2.2 i₂ y).resolve_left (Finset.mem_filter.mp hy₂).2
    rw [hsqrt4] at e₁ e₂
    rcases e₁ with h1 | h1 <;> rcases e₂ with h2 | h2 <;> rw [h1, h2] <;> norm_num
  let sgn : n → ℤ := fun y ↦ if 0 < W i₁ y * W i₂ y then 1 else -1
  have hsgnR : ∀ y ∈ I, (sgn y : ℝ) = 4 * (W i₁ y * W i₂ y) := fun y hy ↦ by
    rcases hpm y hy with h1 | hm1
    · have hp : 0 < W i₁ y * W i₂ y := by linarith
      simp [sgn, hp, h1]
    · have hnp : ¬ 0 < W i₁ y * W i₂ y := by linarith
      simp [sgn, hnp, hm1]
  have hsumZ : ∑ y ∈ I, sgn y = 0 := by
    exact_mod_cast (show ((∑ y ∈ I, sgn y : ℤ) : ℝ) = 0 by
      rw [Int.cast_sum, Finset.sum_congr rfl hsgnR, ← Finset.mul_sum, hsumI, mul_zero])
  have hdvd : (2 : ℤ) ∣ ∑ y ∈ I, (sgn y + 1) := Finset.dvd_sum fun y _ ↦ by
    dsimp only [sgn]; split_ifs <;> decide
  rw [Finset.sum_add_distrib, hsumZ, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one] at hdvd
  intro hcard3; change #I = 3 at hcard3; rw [hcard3] at hdvd; omega

/-- Any family `M : Fin 6 → Matrix (Fin 20) (Fin 20) ℝ` of `6` real APRMUBs in dimension `20`
with `β = Real.sqrt (5 / 4)` and basis sparsity `1 - 1 / 5` induces a `6`-class uniform resolvable
block design `P : Fin 6 → Finset (Finset (Fin 20))` with `(k, s, μ) = (4, 5, 1)`. -/
theorem exists_isUniformRBD_of_six_sparse_aprmub_twenty
    {M : Fin 6 → Matrix (Fin 20) (Fin 20) ℝ}
    (hM : IsAPRMUBFamily (Real.sqrt (5 / 4)) M) (hsp : HasBasisSparsity (1 - 1 / 5) M) :
    ∃ P : Fin 6 → Finset (Finset (Fin 20)), IsUniformRBD 4 5 1 P := by
  classical
  have hι : 1 < Fintype.card (Fin 6) := by decide
  have hd : Fintype.card (Fin 20) = 4 * 5 := by decide
  have hM' : IsAPRMUBFamily (Real.sqrt (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) M := by
    convert hM using 2
  have hsp' : HasBasisSparsity (1 - 1 / ((5 : ℕ) : ℝ)) M := by
    convert hsp using 2
  have hW : ∀ l : Fin 6, IsRealWeighingMatrix 4 (M l) := fun l ↦ by
    simpa using isRealWeighingMatrix_of_sparse_isAPRMUBFamily hι (by omega) (by omega) hd hM' hsp' l
  let S (l : Fin 6) (i : Fin 20) : Finset (Fin 20) := Finset.univ.filter (fun x ↦ M l i x ≠ 0)
  let C (l : Fin 6) (x : Fin 20) : Finset (Fin 20) := Finset.univ.filter (fun i ↦ M l i x ≠ 0)
  have hS : ∀ l i, #(S l i) = 4 := fun l i ↦ by exact_mod_cast (hW l).card_row_support_eq i
  have hC : ∀ l x, #(C l x) = 4 := fun l x ↦ by exact_mod_cast (hW l).card_col_support_eq x
  have hinter : ∀ {l m : Fin 6}, l ≠ m → ∀ i j, #(S l i ∩ S m j) ≤ 1 := fun hlm i j ↦
    card_support_inter_le_one_of_sparse_isAPRMUBFamily hι (by omega) (by omega) hd hM' hsp' hlm i j
  have hsame : ∀ l x, ∀ i₁ ∈ C l x, ∀ i₂ ∈ C l x, S l i₁ = S l i₂ := by
    intro l x i₁ hi₁ i₂ hi₂; by_contra hneS
    have hne : i₁ ≠ i₂ := fun h ↦ hneS (h ▸ rfl)
    let U : Fin 6 → Finset (Fin 20) := fun r ↦ (C r x).biUnion fun i ↦ (S r i).erase x
    have hU_sub : ∀ r, U r ⊆ Finset.univ.erase x := fun r y hy ↦ by
      rcases Finset.mem_biUnion.mp hy with ⟨_, -, hyi⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyi).1, Finset.mem_univ y⟩
    have hU_ge : ∀ r, 3 ≤ #(U r) := fun r ↦ by
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hC r x]; omega)
      have hx_mem : x ∈ S r i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        (Finset.mem_filter.mp hi₀).2⟩
      have hc3 : #((S r i₀).erase x) = 3 := by rw [Finset.card_erase_of_mem hx_mem, hS r i₀]
      exact hc3 ▸ Finset.card_le_card (Finset.subset_biUnion_of_mem (fun i ↦ (S r i).erase x) hi₀)
    have hU_disj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint U := by
      intro r _ m _ hrm; change Disjoint (U r) (U m); rw [Finset.disjoint_left]; intro y hyr hym
      rcases Finset.mem_biUnion.mp hyr with ⟨i, hi, hyi⟩
      rcases Finset.mem_biUnion.mp hym with ⟨j, hj, hyj⟩
      have hxy : ({x, y} : Finset (Fin 20)) ⊆ S r i ∩ S m j := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with hzx | hz'
        · rw [hzx]
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            (Finset.mem_filter.mp hi).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            (Finset.mem_filter.mp hj).2⟩⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_inter.mpr ⟨Finset.erase_subset _ _ hyi, Finset.erase_subset _ _ hyj⟩
      have hc2 := Finset.card_pair (Finset.mem_erase.mp hyi).1.symm
      have hle1 := (Finset.card_le_card hxy).trans (hinter hrm i j); omega
    have hsumU : ∑ r : Fin 6, #(U r) ≤ 19 := (Finset.card_biUnion hU_disj).symm ▸
      (Finset.card_le_card (Finset.biUnion_subset.mpr fun r _ ↦ hU_sub r)).trans (by simp)
    have hUl_le : #(U l) ≤ 4 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (fun r ↦ #(U r))
        (Finset.mem_univ l)
      have hcr : #((Finset.univ : Finset (Fin 6)).erase l) = 5 := by simp
      have hrest : 15 ≤ ∑ r ∈ (Finset.univ : Finset (Fin 6)).erase l, #(U r) :=
        calc 15 = ∑ _r ∈ (Finset.univ : Finset (Fin 6)).erase l, 3 := by
              rw [Finset.sum_const, hcr]; rfl
          _ ≤ _ := Finset.sum_le_sum fun r _ ↦ hU_ge r
      omega
    have hx_notMem : x ∉ U l := fun hxU ↦ (Finset.mem_erase.mp (hU_sub l hxU)).1 rfl
    have hsubW : ∀ i ∈ C l x, S l i ⊆ insert x (U l) := fun i hi y hy ↦
      if hyx : y = x then hyx ▸ Finset.mem_insert_self x (U l)
      else Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_erase.mpr ⟨hyx, hy⟩⟩)
    have hcard_le5 : #(S l i₁ ∪ S l i₂) ≤ 5 := by
      refine (Finset.card_le_card (Finset.union_subset (hsubW i₁ hi₁) (hsubW i₂ hi₂))).trans ?_
      rw [Finset.card_insert_of_notMem hx_notMem]; omega
    have hcard_gt4 : 4 < #(S l i₁ ∪ S l i₂) := by
      by_contra! hle4
      exact hneS ((Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (hle4.trans_eq (hS l i₁).symm)).trans (Finset.eq_of_subset_of_card_le
        Finset.subset_union_right (hle4.trans_eq (hS l i₂).symm)).symm)
    have hu := Finset.card_union_add_card_inter (S l i₁) (S l i₂)
    rw [hS l i₁, hS l i₂] at hu
    have h3 : #(S l i₁ ∩ S l i₂) = 3 := by omega
    exact card_rowSupp_inter_ne_three (hW l) hne h3
  refine ⟨fun l ↦ Finset.univ.image (S l), ?_⟩
  have hPC : ∀ l : Fin 6, IsParallelClass (Finset.univ.image (S l)) := fun l ↦ by
    rw [isParallelClass_iff_forall]
    refine ⟨?_, ?_, ?_⟩
    · rintro b hb; rcases Finset.mem_image.mp hb with ⟨i, -, rfl⟩
      exact Finset.card_pos.mp (by rw [hS l i]; omega)
    · rintro b₁ hb₁ b₂ hb₂ hne
      rcases Finset.mem_image.mp hb₁ with ⟨i₁, -, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨i₂, -, rfl⟩
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      exact hne (hsame l x i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁,
        (Finset.mem_filter.mp hx₁).2⟩) i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂,
        (Finset.mem_filter.mp hx₂).2⟩))
    · intro x
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hC l x]; omega)
      exact ⟨S l i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hi).2⟩⟩
  rw [isUniformRBD_iff]
  refine ⟨isGeneralRBD_iff.mpr ⟨hPC, fun l m hlm b₁ hb₁ b₂ hb₂ ↦ ?_⟩, fun l ↦ ?_,
    fun l b hb ↦ ?_⟩
  · rcases Finset.mem_image.mp hb₁ with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨j, -, rfl⟩
    exact hinter hlm i j
  · have hmul := (hPC l).card_ground_eq_mul (k := 4) fun b hb ↦ by
      rcases Finset.mem_image.mp hb with ⟨i, -, rfl⟩; exact hS l i
    have hc20 : Fintype.card (Fin 20) = 20 := by decide
    rw [hc20] at hmul; omega
  · rcases Finset.mem_image.mp hb with ⟨i, -, rfl⟩; exact hS l i

end ParallelClassForcing

end Papers.arxiv_2402_03964
