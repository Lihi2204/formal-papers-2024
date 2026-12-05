module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefan Kuhlmann, Timm Oertel, and Robert Weismantel, "Sparse Approximation in Lattices and
Semigroups", arXiv:2410.23990, https://arxiv.org/abs/2410.23990v3 (Mathematical Programming,
DOI: 10.1007/s10107-026-02340-6). Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_23990.Defs
public import Papers.arxiv_2410_23990.SemigroupGeneral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Semigroup Non-Simplicial Lower-Bound Example and Joint Witness

Formalizes Example 3 of Kuhlmann, Oertel, and Weismantel, *Sparse Approximation in Lattices and
Semigroups* (`arXiv:2410.23990`), demonstrating that without the simplicial cone assumption
$a_i \in \mathrm{pos}\{a_1, \dots, a_m\}$, $\mathrm{app}_{B, n-1}(A)$ can grow exponentially
even when $|\det B| = 1$, together with the non-degenerate joint hypothesis witness for
`SemigroupGeneral`.

## Main declarations

* `ex3Matrix`, `ex3Target`: $2 \times 4$ non-simplicial benchmark matrix parameterized by
  $l \ge 3$ and target $b = a_3 + a_4$.
* `ex3Matrix_not_mem_cone`, `ex3Matrix_colMaxNorm`, `ex3Target_mem_intSemigroup`,
  `ex3_bound_eval`, `ex3Target_appBasisAt_ge`, `ex3_lower_bound`, `ex3_bound_le_appBasis`:
  verification that $a_3, a_4 \notin \mathrm{pos}\{a_1, a_2\}$, $\mu = 2^l$, $|\det B| = 1$,
  and $\mathrm{app}_{B, 3}(A) \ge 2^{l - 2}$.
* `semigroup_general_joint_witness`: non-degenerate witness realizing the joint hypotheses of
  `thm_semigroup_approx_n_sub_one`, `thm_semigroup_general_bound`, and
  `cor_semigroup_approx_to_exact` at $m = 2, k = 3, n = 4$.

## Source correspondence

From `sparse_approximation2.tex`:
* Section 4 (Example 3, lines 450–472): `ex3Matrix`, `ex3Target`, `ex3Matrix_not_mem_cone`,
  `ex3Matrix_colMaxNorm`, `ex3_lower_bound`, `ex3_bound_le_appBasis`.
-/

public section

open Matrix Set

namespace Papers.arxiv_2410_23990

section Example3

/-- The $2 \times 4$ non-simplicial benchmark integer matrix parameterized by $l \ge 3$. -/
def ex3Matrix (l : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 ^ (l - 1) | 0, 3 => 2 ^ (l - 1) + 2 ^ (l - 2)
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -(2 ^ (l - 1)) | 1, 3 => -(2 ^ l)

lemma ex3Matrix_def (l : ℕ) :
    ex3Matrix l = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 ^ (l - 1) | 0, 3 => 2 ^ (l - 1) + 2 ^ (l - 2)
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -(2 ^ (l - 1)) | 1, 3 => -(2 ^ l) := Eq.refl _

@[simp] lemma ex3Matrix_apply (l : ℕ) (i : Fin 2) (j : Fin 4) :
    ex3Matrix l i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 ^ (l - 1) | 0, 3 => 2 ^ (l - 1) + 2 ^ (l - 2)
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -(2 ^ (l - 1)) | 1, 3 => -(2 ^ l) := Eq.refl _

/-- The target semigroup vector $b = a_3 + a_4$ for `ex3Matrix l`. -/
def ex3Target (l : ℕ) : Fin 2 → ℝ := realCol (ex3Matrix l) 2 + realCol (ex3Matrix l) 3

lemma ex3Target_def (l : ℕ) :
    ex3Target l = realCol (ex3Matrix l) 2 + realCol (ex3Matrix l) 3 := Eq.refl _

@[simp] lemma ex3Target_apply (l : ℕ) (i : Fin 2) :
    ex3Target l i = realCol (ex3Matrix l) 2 i + realCol (ex3Matrix l) 3 i := Eq.refl _

lemma ex3Matrix_leadingSubmatrix (l : ℕ) :
    leadingSubmatrix (by decide : 2 ≤ 4) (ex3Matrix l) = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [leadingSubmatrix_apply]

lemma ex3Matrix_det (l : ℕ) : (leadingSubmatrix (by decide : 2 ≤ 4) (ex3Matrix l)).det = 1 := by
  rw [ex3Matrix_leadingSubmatrix, Matrix.det_one]

private lemma ex3B_real_eq_one (l : ℕ) :
    intMatCast (leadingSubmatrix (by decide : 2 ≤ 4) (ex3Matrix l)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [ex3Matrix_leadingSubmatrix]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma ex3_pow2 {l : ℕ} (hl : 3 ≤ l) :
    (2 : ℤ) ^ (l - 1) = 2 * 2 ^ (l - 2) ∧ (2 : ℤ) ^ l = 4 * 2 ^ (l - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  simp only [show k + 3 - 1 = (k + 1) + 1 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 = (k + 1) + 2 by omega, pow_succ]
  exact ⟨by ring, by ring⟩

/-- The columns $a_3$ and $a_4$ of `ex3Matrix l` do not lie in $\mathrm{pos}\{a_1, a_2\}$. -/
theorem ex3Matrix_not_mem_cone {l : ℕ} (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    realCol (ex3Matrix l) j ∉ PointedCone.hull ℝ
      (Set.range (intMatCast (leadingSubmatrix (by decide : 2 ≤ 4) (ex3Matrix l))).col) := by
  intro hmem; rw [ex3B_real_eq_one] at hmem
  have hnn := inv_mulVec_nonneg_of_mem_cone (by norm_num : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0)
    hmem 1
  rw [inv_one, Matrix.one_mulVec, realCol_apply] at hnn
  rcases hj with rfl | rfl
  · have : -((2 : ℝ) ^ (l - 1)) ≥ 0 := by simpa using hnn
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (l - 1) by positivity]
  · have : -((2 : ℝ) ^ l) ≥ 0 := by simpa using hnn
    linarith [show (0 : ℝ) < (2 : ℝ) ^ l by positivity]

/-- For $l \ge 3$, `colMaxNorm` of `ex3Matrix l` equals $2^l$. -/
theorem ex3Matrix_colMaxNorm {l : ℕ} (hl : 3 ≤ l) :
    colMaxNorm (by decide : 2 ≤ 4) (ex3Matrix l) = (2 : ℝ) ^ l := by
  have hnorm : ∀ j : Fin 4, parallelepipedNorm
      (intMatCast (leadingSubmatrix (by decide : 2 ≤ 4) (ex3Matrix l)))
      (realCol (ex3Matrix l) j) = ‖realCol (ex3Matrix l) j‖ := fun j ↦ by
    rw [ex3B_real_eq_one, parallelepipedNorm_one]
  obtain ⟨h2l1Z, h2lZ⟩ := ex3_pow2 hl
  have h2l1 : (2 : ℝ) ^ (l - 1) = 2 * (2 : ℝ) ^ (l - 2) := by exact_mod_cast h2l1Z
  have h2l : (2 : ℝ) ^ l = 4 * (2 : ℝ) ^ (l - 2) := by exact_mod_cast h2lZ
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ (l - 2) := by positivity
  have hcol3 : ‖realCol (ex3Matrix l) 3‖ = (2 : ℝ) ^ l := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by positivity), Fin.forall_fin_two]
      simp only [Real.norm_eq_abs, realCol_apply, ex3Matrix_apply]; constructor
      · push_cast; rw [abs_of_nonneg (by positivity), h2l1, h2l]; linarith
      · push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    · simpa [Real.norm_eq_abs, realCol_apply] using
        norm_le_pi_norm (realCol (ex3Matrix l) 3) 1
  refine le_antisymm (colMaxNorm_le_of_forall _ _ (by positivity) fun j ↦ ?_) ?_
  · rw [hnorm]
    fin_cases j <;> rw [pi_norm_le_iff_of_nonneg (by positivity), Fin.forall_fin_two] <;>
      simp only [Real.norm_eq_abs, realCol_apply, ex3Matrix_apply]
    · simp [show (1 : ℝ) ≤ (2 : ℝ) ^ l by norm_cast; exact Nat.one_le_pow _ _ (by norm_num)]
    · simp [show (1 : ℝ) ≤ (2 : ℝ) ^ l by norm_cast; exact Nat.one_le_pow _ _ (by norm_num)]
    · push_cast; constructor
      · rw [abs_of_nonneg (by positivity), h2l1, h2l]; linarith
      · rw [abs_neg, abs_of_nonneg (by positivity), h2l1, h2l]; linarith
    · have h0 : |((2 : ℝ) ^ (l - 1) + (2 : ℝ) ^ (l - 2))| ≤ (2 : ℝ) ^ l := by
        rw [abs_of_nonneg (by positivity), h2l1, h2l]; linarith
      have h1 : |-((2 : ℝ) ^ l)| ≤ (2 : ℝ) ^ l := by rw [abs_neg, abs_of_nonneg (by positivity)]
      push_cast; exact ⟨h0, h1⟩
  · rw [← hcol3, ← hnorm 3]
    exact parallelepipedNorm_col_le_colMaxNorm (by decide : 2 ≤ 4) (ex3Matrix l) 3

/-- The target vector `ex3Target l` belongs to `intSemigroup (ex3Matrix l)`. -/
lemma ex3Target_mem_intSemigroup (l : ℕ) : ex3Target l ∈ intSemigroup (ex3Matrix l) := by
  refine ⟨![0, 0, 1, 1], ?_⟩
  rw [intMatCast_mulVec_eq_sum_realCol]; simp [ex3Target_def, Fin.sum_univ_four]

/-- Closed-form evaluation on `ex3Matrix l`:
$2^{(l - 4)/2} \mu^{1/2} |\det B|^{1/2} = 2^{l - 2}$. -/
theorem ex3_bound_eval {l : ℕ} (hl : 3 ≤ l) :
    (2 : ℝ) ^ (((l : ℝ) - 4) / 2) *
      (colMaxNorm (by decide : 2 ≤ 4) (ex3Matrix l)) ^ (1 / 2 : ℝ) *
      (((leadingSubmatrix (by decide : 2 ≤ 4) (ex3Matrix l)).det.natAbs : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
      (2 : ℝ) ^ (l - 2) := by
  rw [ex3Matrix_colMaxNorm hl, ex3Matrix_det]
  simp only [Int.natAbs_one, Nat.cast_one, Real.one_rpow, mul_one]
  rw [← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
  have hexp : (((l : ℝ) - 4) / 2 + (l : ℝ) * (1 / 2 : ℝ)) = ((l - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ l)]; norm_num; ring
  rw [hexp, Real.rpow_natCast]

private lemma ex3_mulVec_sub {l : ℕ} (hl : 3 ≤ l) (x y : Fin 4 → ℕ) :
    (intMatCast (ex3Matrix l) *ᵥ natVecCast x -
        intMatCast (ex3Matrix l) *ᵥ natVecCast y) 0 =
      (((x 0 : ℤ) - (y 0 : ℤ) + ((x 2 : ℤ) - (y 2 : ℤ)) * (2 * (2 : ℤ) ^ (l - 2)) +
        ((x 3 : ℤ) - (y 3 : ℤ)) * (3 * (2 : ℤ) ^ (l - 2)) : ℤ) : ℝ) ∧
    (intMatCast (ex3Matrix l) *ᵥ natVecCast x -
        intMatCast (ex3Matrix l) *ᵥ natVecCast y) 1 =
      (((x 1 : ℤ) - (y 1 : ℤ) - ((x 2 : ℤ) - (y 2 : ℤ)) * (2 * (2 : ℤ) ^ (l - 2)) -
        ((x 3 : ℤ) - (y 3 : ℤ)) * (4 * (2 : ℤ) ^ (l - 2)) : ℤ) : ℝ) := by
  obtain ⟨h2l1, h2l⟩ := ex3_pow2 hl
  constructor <;>
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intMatCast_apply,
      natVecCast_apply, ex3Matrix_apply]
    push_cast [h2l1, h2l]; ring

/-- Pointwise lower bound $2^{l - 2} \le \mathrm{app}_{B, 3}(A, b)$ for `ex3Matrix l` and
$b = a_3 + a_4$. -/
theorem ex3Target_appBasisAt_ge {l : ℕ} (hl : 3 ≤ l) :
    (2 : ℝ) ^ (l - 2) ≤ appBasisAt (by decide : 2 ≤ 4) 3 (ex3Matrix l) (ex3Target l) := by
  rw [appBasisAt_def]
  refine le_csInf ⟨_, 0, by simp, rfl⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  rw [ex3B_real_eq_one, parallelepipedNorm_one]
  have hzero : x 2 = 0 ∨ x 3 = 0 := by
    by_contra hno; push Not at hno
    have hsub : ({2, 3} : Finset (Fin 4)) ⊆
        Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ i.val ∧ x i ≠ 0 := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [hno]
    have hcard : 2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ i.val ∧ x i ≠ 0).card :=
      (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
    omega
  let t : Fin 4 → ℕ := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
  have htar : ex3Target l = intMatCast (ex3Matrix l) *ᵥ natVecCast t := by
    rw [intMatCast_mulVec_eq_sum_realCol]; simp [ex3Target_def, Fin.sum_univ_four, t]
  rw [htar]
  obtain ⟨hr0, hr1⟩ := ex3_mulVec_sub hl x t; dsimp [t] at hr0 hr1
  let K : ℤ := 2 ^ (l - 2); have hK_pos : 0 < K := by positivity
  let err := intMatCast (ex3Matrix l) *ᵥ natVecCast x -
    intMatCast (ex3Matrix l) *ᵥ natVecCast t
  have hnorm0 : |err 0| ≤ ‖err‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm err 0
  have hnorm1 : |err 1| ≤ ‖err‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm err 1
  rw [show (2 : ℝ) ^ (l - 2) = (K : ℝ) by push_cast [K]; rfl]
  rcases hzero with hx2 | hx3
  · by_cases hle : x 3 ≤ 1
    · refine le_trans ?_ hnorm1; dsimp [err]; rw [hr1, hx2, Nat.cast_zero]
      have hx3' : (x 3 : ℤ) ≤ 1 := by exact_mod_cast hle
      exact (by exact_mod_cast (by nlinarith [show (0 : ℤ) ≤ x 1 from Nat.cast_nonneg _] :
        K ≤ (x 1 : ℤ) - (0 : ℤ) - ((0 : ℤ) - 1) * (2 * K) - ((x 3 : ℤ) - 1) * (4 * K)) :
        (K : ℝ) ≤ _).trans (le_abs_self _)
    · refine le_trans ?_ hnorm0; dsimp [err]; rw [hr0, hx2, Nat.cast_zero]
      have hx3' : (2 : ℤ) ≤ x 3 := by exact_mod_cast Nat.lt_of_not_le hle
      exact (by exact_mod_cast (by nlinarith [show (0 : ℤ) ≤ x 0 from Nat.cast_nonneg _] :
        K ≤ (x 0 : ℤ) - (0 : ℤ) + ((0 : ℤ) - 1) * (2 * K) + ((x 3 : ℤ) - 1) * (3 * K)) :
        (K : ℝ) ≤ _).trans (le_abs_self _)
  · by_cases hle : x 2 ≤ 2
    · refine le_trans ?_ hnorm1; dsimp [err]; rw [hr1, hx3, Nat.cast_zero]
      have hx2' : (x 2 : ℤ) ≤ 2 := by exact_mod_cast hle
      exact (by exact_mod_cast (by nlinarith [show (0 : ℤ) ≤ x 1 from Nat.cast_nonneg _] :
        K ≤ (x 1 : ℤ) - (0 : ℤ) - ((x 2 : ℤ) - 1) * (2 * K) - ((0 : ℤ) - 1) * (4 * K)) :
        (K : ℝ) ≤ _).trans (le_abs_self _)
    · refine le_trans ?_ hnorm0; dsimp [err]; rw [hr0, hx3, Nat.cast_zero]
      have hx2' : (3 : ℤ) ≤ x 2 := by exact_mod_cast Nat.lt_of_not_le hle
      exact (by exact_mod_cast (by nlinarith [show (0 : ℤ) ≤ x 0 from Nat.cast_nonneg _] :
        K ≤ (x 0 : ℤ) - (0 : ℤ) + ((x 2 : ℤ) - 1) * (2 * K) + ((0 : ℤ) - 1) * (3 * K)) :
        (K : ℝ) ≤ _).trans (le_abs_self _)

private lemma ex3_appBasis_bddAbove {l : ℕ} (hl : 3 ≤ l) :
    BddAbove {r : ℝ | ∃ b ∈ intSemigroup (ex3Matrix l),
      r = appBasisAt (by decide : 2 ≤ 4) 3 (ex3Matrix l) b} := by
  refine ⟨(2 : ℝ) ^ (l - 1), ?_⟩
  rintro _ ⟨b, ⟨c, rfl⟩, rfl⟩
  let x : Fin 4 → ℕ := fun i ↦ match i with
    | 0 => (2 * c 2 - 3 * (c 2 / 2)) * 2 ^ (l - 2) + c 0
    | 1 => if 2 * (c 2 % 2) * 2 ^ (l - 2) ≤ c 1 then c 1 - 2 * (c 2 % 2) * 2 ^ (l - 2) else 0
    | 2 => 0 | 3 => c 3 + c 2 / 2
  refine appBasisAt_le_of_exists ⟨x, ?_, ?_⟩
  · have hsub : (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ i.val ∧ x i ≠ 0) ⊆ {3} := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      fin_cases i <;> simp_all [x]
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [ex3B_real_eq_one, parallelepipedNorm_one, pi_norm_le_iff_of_nonneg (by positivity),
      Fin.forall_fin_two]
    obtain ⟨hr0, hr1⟩ := ex3_mulVec_sub hl x c; obtain ⟨h2l1, _⟩ := ex3_pow2 hl
    let K : ℤ := 2 ^ (l - 2); have hK_pos : 0 < K := by positivity
    have hK_real : (2 : ℝ) ^ (l - 1) = ((2 * K : ℤ) : ℝ) := by dsimp [K]; exact_mod_cast h2l1
    have hrem : (c 2 : ℤ) - 2 * ((c 2 / 2 : ℕ) : ℤ) = ((c 2 % 2 : ℕ) : ℤ) := by
      have := Nat.div_add_mod (c 2) 2; omega
    have hx0_eq : (x 0 : ℤ) = (2 * (c 2 : ℤ) - 3 * ((c 2 / 2 : ℕ) : ℤ)) * K + (c 0 : ℤ) := by
      have hle : 3 * (c 2 / 2) ≤ 2 * c 2 := by omega
      simp only [x, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
      rfl
    have hx2_eq : (x 2 : ℤ) = 0 := rfl
    have hx3_eq : (x 3 : ℤ) = (c 3 : ℤ) + ((c 2 / 2 : ℕ) : ℤ) := by simp only [x, Nat.cast_add]
    constructor
    · have hr0' : (intMatCast (ex3Matrix l) *ᵥ natVecCast x -
          intMatCast (ex3Matrix l) *ᵥ natVecCast c) 0 = 0 := by
        rw [hr0, hx0_eq, hx2_eq, hx3_eq]; dsimp [K]; push_cast; ring
      change |(intMatCast (ex3Matrix l) *ᵥ natVecCast x -
        intMatCast (ex3Matrix l) *ᵥ natVecCast c) 0| ≤ _
      rw [hr0', abs_zero]; positivity
    · have hr1' : (intMatCast (ex3Matrix l) *ᵥ natVecCast x -
          intMatCast (ex3Matrix l) *ᵥ natVecCast c) 1 =
          (((x 1 : ℤ) + 2 * ((c 2 % 2 : ℕ) : ℤ) * K - (c 1 : ℤ) : ℤ) : ℝ) := by
        rw [hr1, hx2_eq, hx3_eq, ← hrem]; dsimp [K]; push_cast; ring
      change |(intMatCast (ex3Matrix l) *ᵥ natVecCast x -
        intMatCast (ex3Matrix l) *ᵥ natVecCast c) 1| ≤ _
      rw [hr1', hK_real]
      by_cases hc1 : 2 * (c 2 % 2) * 2 ^ (l - 2) ≤ c 1
      · have hx1_eq : (x 1 : ℤ) = (c 1 : ℤ) - 2 * ((c 2 % 2 : ℕ) : ℤ) * K := by
          simp only [x, hc1, ↓reduceIte, Nat.cast_sub hc1, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]; rfl
        rw [hx1_eq, sub_add_cancel, sub_self, Int.cast_zero, abs_zero]; positivity
      · have hx1_eq : x 1 = 0 := by simp [x, hc1]
        have hc1_lt : (c 1 : ℤ) < 2 * ((c 2 % 2 : ℕ) : ℤ) * K := by
          dsimp [K]; exact_mod_cast Nat.lt_of_not_le hc1
        have hmodZ : ((c 2 % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (by omega : c 2 % 2 ≤ 1)
        have hnn : 0 ≤ (0 : ℤ) + 2 * ((c 2 % 2 : ℕ) : ℤ) * K - (c 1 : ℤ) := by linarith
        have hle2K : (0 : ℤ) + 2 * ((c 2 % 2 : ℕ) : ℤ) * K - (c 1 : ℤ) ≤ 2 * K := by
          nlinarith [show 0 ≤ (c 1 : ℤ) from Nat.cast_nonneg _]
        rw [hx1_eq, Nat.cast_zero, abs_of_nonneg (by exact_mod_cast hnn)]; exact_mod_cast hle2K

/-- Worst-case lower bound $2^{l - 2} \le \mathrm{app}_{B, 3}(A)$ for `ex3Matrix l` ($l \ge 3$). -/
theorem ex3_lower_bound {l : ℕ} (hl : 3 ≤ l) :
    (2 : ℝ) ^ (l - 2) ≤ appBasis (by decide : 2 ≤ 4) 3 (ex3Matrix l) := by
  rw [appBasis_def]
  exact (ex3Target_appBasisAt_ge hl).trans
    (le_csSup (ex3_appBasis_bddAbove hl) ⟨ex3Target l, ex3Target_mem_intSemigroup l, rfl⟩)

/-- For $l \ge 3$ and $A = \mathrm{ex3Matrix}(l)$,
$2^{(l - 4)/2} \mu^{1/2} |\det B|^{1/2} = 2^{l - 2} \le \mathrm{app}_{B, 3}(A)$. -/
theorem ex3_bound_le_appBasis {l : ℕ} (hl : 3 ≤ l) :
    (2 : ℝ) ^ (((l : ℝ) - 4) / 2) *
      (colMaxNorm (by decide : 2 ≤ 4) (ex3Matrix l)) ^ (1 / 2 : ℝ) *
      (((leadingSubmatrix (by decide : 2 ≤ 4) (ex3Matrix l)).det.natAbs : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
      (2 : ℝ) ^ (l - 2) ∧
      (2 : ℝ) ^ (l - 2) ≤ appBasis (by decide : 2 ≤ 4) 3 (ex3Matrix l) :=
  ⟨ex3_bound_eval hl, ex3_lower_bound hl⟩

end Example3

/-- Non-degenerate witness realizing the joint hypotheses of the multi-dimensional simplicial
semigroup approximation and exactness theorems at $m = 2, k = 3, n = 4$. -/
theorem semigroup_general_joint_witness :
    let A : Matrix (Fin 2) (Fin 4) ℤ := Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 1]]
    (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 3 ∧ (3 : ℕ) ≤ 4 ∧ (2 : ℕ) + 1 ≤ 4 ∧
      (leadingSubmatrix (by decide : 2 ≤ 4) A).det ≠ 0 ∧
      (∀ j : Fin 4, realCol A j ∈ PointedCone.hull ℝ
        (Set.range (intMatCast (leadingSubmatrix (by decide : 2 ≤ 4) A)).col)) ∧
      (2 : ℝ) + (2 : ℝ) * Real.logb 2 (2 * (colMaxNorm (by decide : 2 ≤ 4) A) ^
        (((2 - 1 : ℕ) : ℝ) / (2 : ℝ)) *
        (((leadingSubmatrix (by decide : 2 ≤ 4) A).det.natAbs : ℕ) : ℝ) ^
          (((2 * 2 - 1 : ℕ) : ℝ) / (2 : ℝ))) ≤ (4 : ℝ) := by
  intro A
  have hB : leadingSubmatrix (by decide : 2 ≤ 4) A = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [leadingSubmatrix_apply, A]
  have hdet : (leadingSubmatrix (by decide : 2 ≤ 4) A).det ≠ 0 := by
    rw [hB, Matrix.det_one]; norm_num
  have hBr : intMatCast (leadingSubmatrix (by decide : 2 ≤ 4) A) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hB]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmu : colMaxNorm (by decide : 2 ≤ 4) A = 1 := by
    refine le_antisymm (colMaxNorm_le_of_forall _ _ zero_le_one fun j ↦ ?_)
      (one_le_colMaxNorm (by decide) (by decide) hdet)
    rw [hBr, parallelepipedNorm_one, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
    fin_cases j <;> simp [realCol_apply, A]
  have hcol : ∀ (j : Fin 4) (k : Fin 2), realCol A j = (1 : Matrix (Fin 2) (Fin 2) ℝ).col k →
      realCol A j ∈ PointedCone.hull ℝ (Set.range (1 : Matrix (Fin 2) (Fin 2) ℝ).col) :=
    fun _ k hk ↦ Submodule.subset_span ⟨k, hk.symm⟩
  refine ⟨by decide, by decide, by decide, by decide, hdet, fun j ↦ ?_, ?_⟩
  · rw [hBr]; fin_cases j
    · exact hcol 0 0 (by ext i; fin_cases i <;> simp [realCol_apply, A])
    · exact hcol 1 1 (by ext i; fin_cases i <;> simp [realCol_apply, A])
    · have h2 : realCol A 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).col 0 +
          (1 : Matrix (Fin 2) (Fin 2) ℝ).col 1 := by ext i; fin_cases i <;> simp [realCol_apply, A]
      change realCol A 2 ∈ PointedCone.hull ℝ (Set.range (1 : Matrix (Fin 2) (Fin 2) ℝ).col)
      rw [h2]; exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)
    · have h3 : realCol A 3 = (1 : Matrix (Fin 2) (Fin 2) ℝ).col 0 +
          (1 : Matrix (Fin 2) (Fin 2) ℝ).col 1 := by ext i; fin_cases i <;> simp [realCol_apply, A]
      change realCol A 3 ∈ PointedCone.hull ℝ (Set.range (1 : Matrix (Fin 2) (Fin 2) ℝ).col)
      rw [h3]; exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)
  · rw [hmu, hB, Matrix.det_one, Int.natAbs_one, Nat.cast_one, Real.one_rpow, Real.one_rpow,
      mul_one, mul_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num

end Papers.arxiv_2410_23990

end
