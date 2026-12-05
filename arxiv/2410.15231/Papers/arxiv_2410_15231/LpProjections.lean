module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartan Choulakian, "Geometric
   Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional
   Sparse Data", arXiv:2410.15231, https://arxiv.org/abs/2410.15231. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean and Taxicab Projections and Pythagorean Theorems

This module formalizes Sections 2, 3, and 4 of Vartan Choulakian's
"Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of
High-Dimensional Sparse Data" (`arXiv:2410.15231`), under standard Lean axioms.

## Main declarations

* Norms and dual norming functionals on `ι → ℝ` via Mathlib's `PiLp 1`, `PiLp 2`, and `PiLp ⊤`:
  `l1VecNorm`, `l2VecNorm`, `linftyVecNorm`, `l2Dual`, `l1Dual`.
* Rank-one projection matrices and vectors `l2ProjMatrix`, `l1ProjMatrix`, `l2Proj`, `l1Proj`,
  with idempotence and `lemma1_a_l2`, `lemma1_a_l1`, `lemma1_b_l2`, `lemma1_b_l1`.
* General `k`-step `l_p`-conjugate Gram–Schmidt processes `gramSchmidtL2` and `gramSchmidtL1`,
  together with the `k = 3` matrix summaries `example1_l1_lowerTriangular` and
  `example1_l2_diagonal`.
* Euclidean regression and Pythagorean theorem: `l2ProjCoeff`, `l2ProjCoeff_isMin`,
  `l2ProjCoeff_unique_min`, `eq3_l2_pythagorean_iff`, `eq3_l2Proj`,
  `eq4_l2_ne_pythagorean_iff`, `erratum_eq4_counterexample`, `example2_case_a`,
  `example2_case_b`.
* Taxicab Pythagorean theorem: `prop1_taxicab_pythagorean_iff`,
  `prop1_taxicab_pythagorean_ratio_iff`, `prop1_taxicab_pythagorean_strict_iff`.
* Taxicab projection regression and repaired `l1`-projection corollary:
  `l1ProjCoeff`, `l1VecNorm_l1Proj`, `erratum_corollary1_counterexample_nonzero`,
  `erratum_corollary1_counterexample_zero_coord`, `corollary1_repaired_iff`,
  `corollary1_repaired_of_all_ne_zero`.
* `l1`-min distance regression and characterization: `IsL1MinCoeff`, `eq12_l1VecNorm_sub_smul`,
  `exists_isL1MinCoeff`, `exists_isL1MinCoeff_eq_div`, `corollary2_l1min`.

## Source correspondence

* Section 2 (Preliminaries, Lemma 1, Example 1): norms, dual functionals, projections, Gram–Schmidt.
* Section 3 (Pythagorean Theorem, Eq (1)–(4), Example 2): Euclidean projection and Pythagorean.
* Section 4 (Taxicab Pythagorean Theorem, Prop 1, Eq (5)–(13), Cor 1–2): `l1` projection and
  `l1`-min regression.

## Formalization Notes

* Section 3, Eq (4): the source states that two linearly independent non-orthogonal vectors `y`
  and `z` satisfy `‖y‖_2^2 ≠ ‖y - z‖_2^2 + ‖z‖_2^2`. The exact condition is `(y - z) ⬝ᵥ z ≠ 0`,
  not `y ⬝ᵥ z ≠ 0`; `erratum_eq4_counterexample` exhibits `y = ![1, 1]`, `z = ![1, 0]`.
* Section 4.1, Corollary 1: the source states that for any linearly independent `x` and `y`,
  `‖y‖_1 < ‖l1Proj x y‖_1 + ‖y - l1Proj x y‖_1`. This fails both when `l1Dual x ⬝ᵥ y = 0`
  (`erratum_corollary1_counterexample_nonzero`) and when `x` has a zero coordinate
  (`erratum_corollary1_counterexample_zero_coord`). Repaired forms are `corollary1_repaired_iff`
  and `corollary1_repaired_of_all_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2410_15231

open Matrix

noncomputable section

section Section2Norms

variable {ι : Type*}

/-- The `l_1` norming functional `φ(x) = sgn(x)`. -/
def l1Dual (x : ι → ℝ) : ι → ℝ := fun i ↦ Real.sign (x i)

/-- Definitional unfolding of `l1Dual`. -/
lemma l1Dual_def (x : ι → ℝ) : l1Dual x = fun i ↦ Real.sign (x i) := rfl

@[simp, grind =]
lemma l1Dual_apply (x : ι → ℝ) (i : ι) : l1Dual x i = Real.sign (x i) := rfl

variable [Fintype ι]

/-- The `l_1` (Taxicab) norm on `ι → ℝ`, defined via `PiLp 1`. -/
def l1VecNorm (x : ι → ℝ) : ℝ := ‖WithLp.toLp 1 x‖

/-- The `l_2` (Euclidean) norm on `ι → ℝ`, defined via `PiLp 2`. -/
def l2VecNorm (x : ι → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

/-- The `l_∞` norm on `ι → ℝ`, defined via `PiLp ⊤`. -/
def linftyVecNorm (x : ι → ℝ) : ℝ := ‖WithLp.toLp ⊤ x‖

/-- Definitional unfolding of `l1VecNorm`. -/
lemma l1VecNorm_def (x : ι → ℝ) : l1VecNorm x = ‖WithLp.toLp 1 x‖ := rfl

/-- Definitional unfolding of `l2VecNorm`. -/
lemma l2VecNorm_def (x : ι → ℝ) : l2VecNorm x = ‖WithLp.toLp 2 x‖ := rfl

/-- Definitional unfolding of `linftyVecNorm`. -/
lemma linftyVecNorm_def (x : ι → ℝ) : linftyVecNorm x = ‖WithLp.toLp ⊤ x‖ := rfl

/-- Explicit sum formula for `l1VecNorm`. -/
lemma l1VecNorm_eq_sum (x : ι → ℝ) : l1VecNorm x = ∑ i, |x i| := by
  rw [l1VecNorm, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- Explicit square-root formula for `l2VecNorm`. -/
lemma l2VecNorm_eq_sqrt_sum (x : ι → ℝ) : l2VecNorm x = √(∑ i, x i ^ 2) := by
  rw [l2VecNorm, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs]

/-- Explicit squared formula for `l2VecNorm`. -/
lemma l2VecNorm_sq_eq_sum (x : ι → ℝ) : l2VecNorm x ^ 2 = ∑ i, x i ^ 2 := by
  rw [l2VecNorm, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

/-- Explicit `iSup` formula for `linftyVecNorm`. -/
lemma linftyVecNorm_eq_ciSup (x : ι → ℝ) : linftyVecNorm x = ⨆ i, |x i| := by
  rw [linftyVecNorm, PiLp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]

/-- Explicit `Finset.sup'` formula for `linftyVecNorm` on a nonempty index type. -/
lemma linftyVecNorm_eq_sup' [Nonempty ι] (x : ι → ℝ) :
    linftyVecNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  rw [linftyVecNorm_eq_ciSup]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (f := fun i ↦ |x i|) (Finite.bddAbove_range _) i

lemma l1VecNorm_nonneg (x : ι → ℝ) : 0 ≤ l1VecNorm x := norm_nonneg _

lemma l2VecNorm_nonneg (x : ι → ℝ) : 0 ≤ l2VecNorm x := norm_nonneg _

lemma linftyVecNorm_nonneg (x : ι → ℝ) : 0 ≤ linftyVecNorm x := norm_nonneg _

@[simp]
lemma l1VecNorm_eq_zero_iff (x : ι → ℝ) : l1VecNorm x = 0 ↔ x = 0 := by
  rw [l1VecNorm, norm_eq_zero, WithLp.toLp_eq_zero]

@[simp]
lemma l2VecNorm_eq_zero_iff (x : ι → ℝ) : l2VecNorm x = 0 ↔ x = 0 := by
  rw [l2VecNorm, norm_eq_zero, WithLp.toLp_eq_zero]

@[simp]
lemma linftyVecNorm_eq_zero_iff (x : ι → ℝ) : linftyVecNorm x = 0 ↔ x = 0 := by
  rw [linftyVecNorm, norm_eq_zero, WithLp.toLp_eq_zero]

lemma l1VecNorm_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < l1VecNorm x :=
  (l1VecNorm_nonneg x).lt_of_ne' ((l1VecNorm_eq_zero_iff x).not.mpr hx)

lemma l2VecNorm_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < l2VecNorm x :=
  (l2VecNorm_nonneg x).lt_of_ne' ((l2VecNorm_eq_zero_iff x).not.mpr hx)

lemma l1VecNorm_smul (c : ℝ) (x : ι → ℝ) : l1VecNorm (c • x) = |c| * l1VecNorm x := by
  have h : WithLp.toLp 1 (c • x) = c • WithLp.toLp 1 x := rfl
  rw [l1VecNorm, h, norm_smul, Real.norm_eq_abs, l1VecNorm]

lemma l2VecNorm_smul (c : ℝ) (x : ι → ℝ) : l2VecNorm (c • x) = |c| * l2VecNorm x := by
  have h : WithLp.toLp 2 (c • x) = c • WithLp.toLp 2 x := rfl
  rw [l2VecNorm, h, norm_smul, Real.norm_eq_abs, l2VecNorm]

lemma l2VecNorm_sq_eq_dotProduct (x : ι → ℝ) : l2VecNorm x ^ 2 = x ⬝ᵥ x := by
  rw [l2VecNorm_sq_eq_sum, dotProduct]
  simp [sq]

/-- The `l_2` norming functional `φ(x) = x / ‖x‖_2`. -/
def l2Dual (x : ι → ℝ) : ι → ℝ := (1 / l2VecNorm x) • x

/-- Definitional unfolding of `l2Dual`. -/
lemma l2Dual_def (x : ι → ℝ) : l2Dual x = (1 / l2VecNorm x) • x := rfl

@[simp, grind =]
lemma l2Dual_apply (x : ι → ℝ) (i : ι) : l2Dual x i = (1 / l2VecNorm x) * x i := rfl

private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]
    ring

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  obtain hn | hz | hp := Real.sign_apply_eq r
  · rw [hn]; norm_num
  · rw [hz]; norm_num
  · rw [hp]; norm_num

/-- For nonzero `x`, `l2Dual x ⬝ᵥ x = l2VecNorm x`. -/
theorem l2Dual_dotProduct_self {x : ι → ℝ} (hx : x ≠ 0) : l2Dual x ⬝ᵥ x = l2VecNorm x := by
  have hnorm : l2VecNorm x ≠ 0 := (l2VecNorm_pos_of_ne_zero hx).ne'
  rw [l2Dual, smul_dotProduct, smul_eq_mul, ← l2VecNorm_sq_eq_dotProduct]
  field_simp [hnorm]

/-- For nonzero `x`, `l2VecNorm (l2Dual x) = 1`. -/
theorem l2VecNorm_l2Dual {x : ι → ℝ} (hx : x ≠ 0) : l2VecNorm (l2Dual x) = 1 := by
  have hpos : 0 < l2VecNorm x := l2VecNorm_pos_of_ne_zero hx
  rw [l2Dual, l2VecNorm_smul, abs_of_pos (one_div_pos.mpr hpos)]
  field_simp [hpos.ne']

/-- For every `x`, `l1Dual x ⬝ᵥ x = l1VecNorm x`. -/
theorem l1Dual_dotProduct_self (x : ι → ℝ) : l1Dual x ⬝ᵥ x = l1VecNorm x := by
  rw [l1VecNorm_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact real_sign_mul_self (x i)

/-- For nonzero `x`, `linftyVecNorm (l1Dual x) = 1`. -/
theorem linftyVecNorm_l1Dual {x : ι → ℝ} (hx : x ≠ 0) : linftyVecNorm (l1Dual x) = 1 := by
  have hex : ∃ i : ι, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have : Nonempty ι := ⟨i₀⟩
  rw [linftyVecNorm_eq_sup']
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦ abs_real_sign_le_one (x i)
  · have h1 : |Real.sign (x i₀)| = 1 := by
      obtain hlt | hgt := hi₀.lt_or_gt
      · simp [Real.sign_of_neg hlt]
      · simp [Real.sign_of_pos hgt]
    exact h1 ▸ Finset.le_sup' (fun i ↦ |l1Dual x i|) (Finset.mem_univ i₀)

/-- The `l_2` rank-one projection matrix `Q_x = (x / ‖x‖_2) φ(x)ᵀ`. -/
def l2ProjMatrix (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (x i / l2VecNorm x) * l2Dual x j

/-- The `l_1` rank-one projection matrix `Q_x = (x / ‖x‖_1) sgn(x)ᵀ`. -/
def l1ProjMatrix (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (x i / l1VecNorm x) * l1Dual x j

/-- The `l_2` projection vector `Q_x y`. -/
def l2Proj (x y : ι → ℝ) : ι → ℝ := l2ProjMatrix x *ᵥ y

/-- The `l_1` projection vector `Q_x y`. -/
def l1Proj (x y : ι → ℝ) : ι → ℝ := l1ProjMatrix x *ᵥ y

@[simp, grind =]
lemma l2ProjMatrix_apply (x : ι → ℝ) (i j : ι) :
    l2ProjMatrix x i j = (x i / l2VecNorm x) * l2Dual x j := rfl

@[simp, grind =]
lemma l1ProjMatrix_apply (x : ι → ℝ) (i j : ι) :
    l1ProjMatrix x i j = (x i / l1VecNorm x) * l1Dual x j := rfl

/-- Expression of `l2Proj x y` as a scalar multiple of `x`. -/
lemma l2Proj_eq_smul (x y : ι → ℝ) : l2Proj x y = ((x ⬝ᵥ y) / l2VecNorm x ^ 2) • x := by
  ext i
  simp only [l2Proj, mulVec, dotProduct, l2ProjMatrix_apply, l2Dual_apply, Pi.smul_apply,
    smul_eq_mul]
  calc
    ∑ j, (x i / l2VecNorm x * (1 / l2VecNorm x * x j)) * y j
      = ∑ j, (x i / l2VecNorm x ^ 2) * (x j * y j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (x i / l2VecNorm x ^ 2) * ∑ j, x j * y j := (Finset.mul_sum _ _ _).symm
    _ = (∑ j, x j * y j) / l2VecNorm x ^ 2 * x i := by ring

/-- Expression of `l1Proj x y` as a scalar multiple of `x`. -/
lemma l1Proj_eq_smul (x y : ι → ℝ) : l1Proj x y = ((l1Dual x ⬝ᵥ y) / l1VecNorm x) • x := by
  ext i
  simp only [l1Proj, mulVec, dotProduct, l1ProjMatrix_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j, (x i / l1VecNorm x * l1Dual x j) * y j
      = ∑ j, (x i / l1VecNorm x) * (l1Dual x j * y j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (x i / l1VecNorm x) * ∑ j, l1Dual x j * y j := (Finset.mul_sum _ _ _).symm
    _ = (∑ j, l1Dual x j * y j) / l1VecNorm x * x i := by ring

/-- `l2ProjMatrix x` is idempotent for nonzero `x`. -/
theorem l2ProjMatrix_mul_self {x : ι → ℝ} (hx : x ≠ 0) :
    l2ProjMatrix x * l2ProjMatrix x = l2ProjMatrix x := by
  have hnorm : l2VecNorm x ≠ 0 := (l2VecNorm_pos_of_ne_zero hx).ne'
  ext i j
  rw [Matrix.mul_apply]
  calc
    ∑ k, l2ProjMatrix x i k * l2ProjMatrix x k j
      = (x i / l2VecNorm x) * ((l2Dual x ⬝ᵥ x) / l2VecNorm x) * l2Dual x j := by
          simp only [l2ProjMatrix_apply, dotProduct, Finset.sum_div, Finset.sum_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = l2ProjMatrix x i j := by
          rw [l2Dual_dotProduct_self hx, div_self hnorm, mul_one, l2ProjMatrix_apply]

/-- `l1ProjMatrix x` is idempotent for nonzero `x`. -/
theorem l1ProjMatrix_mul_self {x : ι → ℝ} (hx : x ≠ 0) :
    l1ProjMatrix x * l1ProjMatrix x = l1ProjMatrix x := by
  have hnorm : l1VecNorm x ≠ 0 := (l1VecNorm_pos_of_ne_zero hx).ne'
  ext i j
  rw [Matrix.mul_apply]
  calc
    ∑ k, l1ProjMatrix x i k * l1ProjMatrix x k j
      = (x i / l1VecNorm x) * ((l1Dual x ⬝ᵥ x) / l1VecNorm x) * l1Dual x j := by
          simp only [l1ProjMatrix_apply, dotProduct, Finset.sum_div, Finset.sum_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = l1ProjMatrix x i j := by
          rw [l1Dual_dotProduct_self x, div_self hnorm, mul_one, l1ProjMatrix_apply]

/-- Projecting nonzero `x` onto itself via `l2Proj` recovers `x`. -/
theorem l2Proj_self {x : ι → ℝ} (hx : x ≠ 0) : l2Proj x x = x := by
  have hnorm : l2VecNorm x ≠ 0 := (l2VecNorm_pos_of_ne_zero hx).ne'
  rw [l2Proj_eq_smul, ← l2VecNorm_sq_eq_dotProduct, div_self (pow_ne_zero 2 hnorm), one_smul]

/-- Projecting nonzero `x` onto itself via `l1Proj` recovers `x`. -/
theorem l1Proj_self {x : ι → ℝ} (hx : x ≠ 0) : l1Proj x x = x := by
  have hnorm : l1VecNorm x ≠ 0 := (l1VecNorm_pos_of_ne_zero hx).ne'
  rw [l1Proj_eq_smul, l1Dual_dotProduct_self, div_self hnorm, one_smul]

/-- Idempotence of the `l_2` projection operator on vectors. -/
theorem l2Proj_l2Proj {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) :
    l2Proj x (l2Proj x y) = l2Proj x y := by
  rw [l2Proj, l2Proj, Matrix.mulVec_mulVec, l2ProjMatrix_mul_self hx]

/-- Idempotence of the `l_1` projection operator on vectors. -/
theorem l1Proj_l1Proj {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) :
    l1Proj x (l1Proj x y) = l1Proj x y := by
  rw [l1Proj, l1Proj, Matrix.mulVec_mulVec, l1ProjMatrix_mul_self hx]

end Section2Norms

section Section2Lemma1AndExample1

variable {ι : Type*} [Fintype ι]

/-- Lemma 1(a) for `p = 2`: the `l_2` norming functional annihilates the residual `(I - Q_x) y`. -/
theorem lemma1_a_l2 [DecidableEq ι] {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) :
    l2Dual x ⬝ᵥ ((1 - l2ProjMatrix x) *ᵥ y) = 0 := by
  have hnorm : l2VecNorm x ≠ 0 := (l2VecNorm_pos_of_ne_zero hx).ne'
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← l2Proj, l2Proj_eq_smul,
    dotProduct_smul, smul_eq_mul, l2Dual_dotProduct_self hx]
  have hdot : l2Dual x ⬝ᵥ y = (x ⬝ᵥ y) / l2VecNorm x := by
    rw [l2Dual, smul_dotProduct, smul_eq_mul]
    ring
  rw [hdot]
  field_simp [hnorm]
  ring

/-- Lemma 1(a) for `p = 1`: the `l_1` norming functional annihilates the residual `(I - Q_x) y`. -/
theorem lemma1_a_l1 [DecidableEq ι] {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) :
    l1Dual x ⬝ᵥ ((1 - l1ProjMatrix x) *ᵥ y) = 0 := by
  have hnorm : l1VecNorm x ≠ 0 := (l1VecNorm_pos_of_ne_zero hx).ne'
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← l1Proj, l1Proj_eq_smul,
    dotProduct_smul, smul_eq_mul, l1Dual_dotProduct_self x]
  field_simp [hnorm]
  ring

/-- Lemma 1(b) for `p = 2`: `l2Dual x ⬝ᵥ y = 0` iff `l2Dual x ᵥ* l2ProjMatrix y = 0`. -/
theorem lemma1_b_l2 {x y : ι → ℝ} (hy : y ≠ 0) :
    l2Dual x ⬝ᵥ y = 0 ↔ l2Dual x ᵥ* l2ProjMatrix y = 0 := by
  have hnorm : l2VecNorm y ≠ 0 := (l2VecNorm_pos_of_ne_zero hy).ne'
  constructor
  · intro h
    ext j
    simp only [vecMul, dotProduct, l2ProjMatrix_apply, Pi.zero_apply]
    have hsum : ∑ i, l2Dual x i * (y i / l2VecNorm y * l2Dual y j) =
        ((l2Dual x ⬝ᵥ y) / l2VecNorm y) * l2Dual y j := by
      rw [dotProduct, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, h, zero_div, zero_mul]
  · intro h
    have hdot := congrArg (· ⬝ᵥ y) h
    have h1 : (l2Dual x ᵥ* l2ProjMatrix y) ⬝ᵥ y =
        ((l2Dual x ⬝ᵥ y) / l2VecNorm y) * (l2Dual y ⬝ᵥ y) := by
      simp only [vecMul, dotProduct, l2ProjMatrix_apply, Finset.sum_div, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h, zero_dotProduct, l2Dual_dotProduct_self hy] at h1
    have h2 : l2Dual x ⬝ᵥ y = 0 := by
      have h1' := h1.symm
      rw [div_mul_cancel₀ _ hnorm] at h1'
      exact h1'
    exact h2

/-- Lemma 1(b) for `p = 1`: `l1Dual x ⬝ᵥ y = 0` iff `l1Dual x ᵥ* l1ProjMatrix y = 0`. -/
theorem lemma1_b_l1 {x y : ι → ℝ} (hy : y ≠ 0) :
    l1Dual x ⬝ᵥ y = 0 ↔ l1Dual x ᵥ* l1ProjMatrix y = 0 := by
  have hnorm : l1VecNorm y ≠ 0 := (l1VecNorm_pos_of_ne_zero hy).ne'
  constructor
  · intro h
    ext j
    simp only [vecMul, dotProduct, l1ProjMatrix_apply, Pi.zero_apply]
    have hsum : ∑ i, l1Dual x i * (y i / l1VecNorm y * l1Dual y j) =
        ((l1Dual x ⬝ᵥ y) / l1VecNorm y) * l1Dual y j := by
      rw [dotProduct, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, h, zero_div, zero_mul]
  · intro h
    have hdot := congrArg (· ⬝ᵥ y) h
    have h1 : (l1Dual x ᵥ* l1ProjMatrix y) ⬝ᵥ y =
        ((l1Dual x ⬝ᵥ y) / l1VecNorm y) * (l1Dual y ⬝ᵥ y) := by
      simp only [vecMul, dotProduct, l1ProjMatrix_apply, Finset.sum_div, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h, zero_dotProduct, l1Dual_dotProduct_self y] at h1
    have h2 : l1Dual x ⬝ᵥ y = 0 := by
      have h1' := h1.symm
      rw [div_mul_cancel₀ _ hnorm] at h1'
      exact h1'
    exact h2

/-- Sequential residual operator `(I - Q(y_{m-1})) ⋯ (I - Q(y_0)) v`. -/
def applyResidualChain [DecidableEq ι] (Q : (ι → ℝ) → Matrix ι ι ℝ) :
    ∀ {m : ℕ}, (Fin m → ι → ℝ) → (ι → ℝ) → (ι → ℝ)
  | 0, _, v => v
  | m + 1, y, v => (1 - Q (y ⟨m, Nat.lt_succ_self m⟩)) *ᵥ
      applyResidualChain Q (fun i ↦ y i.castSucc) v

/-- Generic `Q`-residual Gram–Schmidt construction on `k` vectors. -/
def gramSchmidtCore [DecidableEq ι] (Q : (ι → ℝ) → Matrix ι ι ℝ) {k : ℕ}
    (x : Fin k → ι → ℝ) (α : Fin k) : ι → ℝ :=
  applyResidualChain Q (fun j : Fin α.val ↦ gramSchmidtCore Q x ⟨j.val, j.isLt.trans α.isLt⟩)
    (x α)
termination_by α.val

private lemma gramSchmidtCore_eq [DecidableEq ι] (Q : (ι → ℝ) → Matrix ι ι ℝ) {k : ℕ}
    (x : Fin k → ι → ℝ) (α : Fin k) :
    gramSchmidtCore Q x α =
      applyResidualChain Q (fun j : Fin α.val ↦ gramSchmidtCore Q x ⟨j.val, j.isLt.trans α.isLt⟩)
        (x α) := by
  rw [gramSchmidtCore]

private lemma gramSchmidtCore_eq_nat [DecidableEq ι] (Q : (ι → ℝ) → Matrix ι ι ℝ) {k : ℕ}
    (x : Fin k → ι → ℝ) (n : ℕ) (hn : n < k) :
    gramSchmidtCore Q x ⟨n, hn⟩ =
      applyResidualChain Q (fun j : Fin n ↦ gramSchmidtCore Q x ⟨j.val, j.isLt.trans hn⟩)
        (x ⟨n, hn⟩) :=
  gramSchmidtCore_eq Q x ⟨n, hn⟩

/-- The `l_2` Gram–Schmidt process on `k` vectors in `ι → ℝ`. -/
def gramSchmidtL2 [DecidableEq ι] {k : ℕ} (x : Fin k → ι → ℝ) : Fin k → ι → ℝ :=
  fun α ↦ gramSchmidtCore l2ProjMatrix x α

/-- The `l_1`-conjugate Gram–Schmidt process on `k` vectors in `ι → ℝ`. -/
def gramSchmidtL1 [DecidableEq ι] {k : ℕ} (x : Fin k → ι → ℝ) : Fin k → ι → ℝ :=
  fun α ↦ gramSchmidtCore l1ProjMatrix x α

private lemma applyResidualChain_sub_mem_span [DecidableEq ι]
    (Q : (ι → ℝ) → Matrix ι ι ℝ)
    (hQ : ∀ y v, ∃ c : ℝ, Q y *ᵥ v = c • y) :
    ∀ {m : ℕ} (y : Fin m → ι → ℝ) (v : ι → ℝ),
      v - applyResidualChain Q y v ∈ Submodule.span ℝ (Set.range y)
  | 0, _, v => by
      simp [applyResidualChain]
  | m + 1, y, v => by
      have ih := applyResidualChain_sub_mem_span Q hQ (fun i : Fin m ↦ y i.castSucc) v
      set w := applyResidualChain Q (fun i : Fin m ↦ y i.castSucc) v
      obtain ⟨c, hc⟩ := hQ (y ⟨m, Nat.lt_succ_self m⟩) w
      have hw : applyResidualChain Q y v = w - c • y ⟨m, Nat.lt_succ_self m⟩ := by
        change (1 - Q (y ⟨m, Nat.lt_succ_self m⟩)) *ᵥ w = w - c • y ⟨m, Nat.lt_succ_self m⟩
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hc]
      have hmem1 : v - w ∈ Submodule.span ℝ (Set.range y) := by
        refine Submodule.span_mono ?_ ih
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, rfl⟩
      have hmem2 : c • y ⟨m, Nat.lt_succ_self m⟩ ∈ Submodule.span ℝ (Set.range y) :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩)
      have heq : v - applyResidualChain Q y v = (v - w) + c • y ⟨m, Nat.lt_succ_self m⟩ := by
        rw [hw]
        abel
      rw [heq]
      exact Submodule.add_mem _ hmem1 hmem2

private lemma gramSchmidtCore_mem_span_nat [DecidableEq ι]
    (Q : (ι → ℝ) → Matrix ι ι ℝ)
    (hQ : ∀ y v, ∃ c : ℝ, Q y *ᵥ v = c • y)
    {k : ℕ} (x : Fin k → ι → ℝ) :
    ∀ (n : ℕ) (hn : n < k),
      gramSchmidtCore Q x ⟨n, hn⟩ ∈
        Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦ x ⟨j.val, by omega⟩) ∧
      x ⟨n, hn⟩ - gramSchmidtCore Q x ⟨n, hn⟩ ∈
        Submodule.span ℝ (Set.range fun j : Fin n ↦ x ⟨j.val, j.isLt.trans hn⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hsub := applyResidualChain_sub_mem_span Q hQ
      (fun j : Fin n ↦ gramSchmidtCore Q x ⟨j.val, j.isLt.trans hn⟩) (x ⟨n, hn⟩)
    rw [← gramSchmidtCore_eq_nat Q x n hn] at hsub
    have hspan :
        Submodule.span ℝ
          (Set.range fun j : Fin n ↦ gramSchmidtCore Q x ⟨j.val, j.isLt.trans hn⟩) ≤
        Submodule.span ℝ (Set.range fun j : Fin n ↦ x ⟨j.val, j.isLt.trans hn⟩) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hj := (ih j.val j.isLt (j.isLt.trans hn)).1
      refine Submodule.span_mono ?_ hj
      rintro _ ⟨r, rfl⟩
      exact ⟨⟨r.val, by omega⟩, rfl⟩
    have hdiff :
        x ⟨n, hn⟩ - gramSchmidtCore Q x ⟨n, hn⟩ ∈
          Submodule.span ℝ (Set.range fun j : Fin n ↦ x ⟨j.val, j.isLt.trans hn⟩) :=
      hspan hsub
    refine ⟨?_, hdiff⟩
    have hdiff' :
        x ⟨n, hn⟩ - gramSchmidtCore Q x ⟨n, hn⟩ ∈
          Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦ x ⟨j.val, by omega⟩) := by
      refine Submodule.span_mono ?_ hdiff
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.val, by omega⟩, rfl⟩
    have hxmem :
        x ⟨n, hn⟩ ∈ Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦ x ⟨j.val, by omega⟩) :=
      Submodule.subset_span ⟨⟨n, Nat.lt_succ_self _⟩, rfl⟩
    have heq : gramSchmidtCore Q x ⟨n, hn⟩ =
        x ⟨n, hn⟩ - (x ⟨n, hn⟩ - gramSchmidtCore Q x ⟨n, hn⟩) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hxmem hdiff'

private lemma gramSchmidtCore_ne_zero [DecidableEq ι]
    (Q : (ι → ℝ) → Matrix ι ι ℝ)
    (hQ : ∀ y v, ∃ c : ℝ, Q y *ᵥ v = c • y)
    {k : ℕ} {x : Fin k → ι → ℝ} (hx : LinearIndependent ℝ x) (α : Fin k) :
    gramSchmidtCore Q x α ≠ 0 := by
  intro h0
  have hdiff := (gramSchmidtCore_mem_span_nat Q hQ x α.val α.isLt).2
  change x α - gramSchmidtCore Q x α ∈ _ at hdiff
  rw [h0, sub_zero] at hdiff
  have hmem : x α ∈ Submodule.span ℝ (x '' {j : Fin k | j ≠ α}) := by
    refine Submodule.span_mono ?_ hdiff
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, j.isLt.trans α.isLt⟩, Fin.ne_of_lt j.isLt, rfl⟩
  have hnotmem : α ∉ {j : Fin k | j ≠ α} := by simp
  exact hx.notMem_span_image hnotmem hmem

private lemma applyResidualChain_conjugate [DecidableEq ι]
    (Q : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ι → ℝ)
    (h1a : ∀ {y : ι → ℝ}, y ≠ 0 → ∀ v, φ y ⬝ᵥ ((1 - Q y) *ᵥ v) = 0)
    (h1b : ∀ {u y : ι → ℝ}, y ≠ 0 → φ u ⬝ᵥ y = 0 → φ u ᵥ* Q y = 0) :
    ∀ {m : ℕ} (y : Fin m → ι → ℝ),
      (∀ i, y i ≠ 0) →
      (∀ {γ δ : Fin m}, γ < δ → φ (y γ) ⬝ᵥ y δ = 0) →
      ∀ (v : ι → ℝ) (β : Fin m), φ (y β) ⬝ᵥ applyResidualChain Q y v = 0
  | 0, _, _, _, _, β => Fin.elim0 β
  | m + 1, y, hy0, hconj, v, β => by
      set y' : Fin m → ι → ℝ := fun i ↦ y i.castSucc
      set w := applyResidualChain Q y' v
      have hrec : applyResidualChain Q y v = (1 - Q (y ⟨m, Nat.lt_succ_self m⟩)) *ᵥ w := rfl
      rw [hrec]
      by_cases hβ : β.val = m
      · have hβeq : β = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hβ
        rw [hβeq]
        exact h1a (hy0 ⟨m, Nat.lt_succ_self m⟩) w
      · have hβlt : β.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp β.isLt) hβ
        let β' : Fin m := ⟨β.val, hβlt⟩
        have hy'0 : ∀ i : Fin m, y' i ≠ 0 := fun i ↦ hy0 i.castSucc
        have hconj' : ∀ {γ δ : Fin m}, γ < δ → φ (y' γ) ⬝ᵥ y' δ = 0 :=
          fun hgd ↦ hconj (Fin.castSucc_lt_castSucc_iff.mpr hgd)
        have hw : φ (y β) ⬝ᵥ w = 0 := by
          change φ (y' β') ⬝ᵥ applyResidualChain Q y' v = 0
          exact applyResidualChain_conjugate Q φ h1a h1b y' hy'0 hconj' v β'
        have hβm : β < ⟨m, Nat.lt_succ_self m⟩ := hβlt
        have hvm : φ (y β) ᵥ* Q (y ⟨m, Nat.lt_succ_self m⟩) = 0 :=
          h1b (hy0 ⟨m, Nat.lt_succ_self m⟩) (hconj hβm)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hw, zero_sub, neg_eq_zero,
          Matrix.dotProduct_mulVec, hvm, zero_dotProduct]

private lemma gramSchmidtCore_conjugate_nat [DecidableEq ι]
    (Q : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ι → ℝ)
    (hQ : ∀ y v, ∃ c : ℝ, Q y *ᵥ v = c • y)
    (h1a : ∀ {y : ι → ℝ}, y ≠ 0 → ∀ v, φ y ⬝ᵥ ((1 - Q y) *ᵥ v) = 0)
    (h1b : ∀ {u y : ι → ℝ}, y ≠ 0 → φ u ⬝ᵥ y = 0 → φ u ᵥ* Q y = 0)
    {k : ℕ} {x : Fin k → ι → ℝ} (hx : LinearIndependent ℝ x) :
    ∀ (n : ℕ) (hn : n < k) {β : Fin k}, β.val < n →
      φ (gramSchmidtCore Q x β) ⬝ᵥ gramSchmidtCore Q x ⟨n, hn⟩ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn β hβn
    let y' : Fin n → ι → ℝ := fun j ↦ gramSchmidtCore Q x ⟨j.val, j.isLt.trans hn⟩
    have hy'0 : ∀ j : Fin n, y' j ≠ 0 :=
      fun j ↦ gramSchmidtCore_ne_zero Q hQ hx ⟨j.val, j.isLt.trans hn⟩
    have hconj' : ∀ {γ δ : Fin n}, γ < δ → φ (y' γ) ⬝ᵥ y' δ = 0 := by
      intro γ δ hgd
      exact ih δ.val δ.isLt (δ.isLt.trans hn) hgd
    have hgoal := applyResidualChain_conjugate Q φ h1a h1b y' hy'0 hconj' (x ⟨n, hn⟩) ⟨β.val, hβn⟩
    rw [← gramSchmidtCore_eq_nat Q x n hn] at hgoal
    exact hgoal

private lemma gramSchmidtCore_conjugate [DecidableEq ι]
    (Q : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ι → ℝ)
    (hQ : ∀ y v, ∃ c : ℝ, Q y *ᵥ v = c • y)
    (h1a : ∀ {y : ι → ℝ}, y ≠ 0 → ∀ v, φ y ⬝ᵥ ((1 - Q y) *ᵥ v) = 0)
    (h1b : ∀ {u y : ι → ℝ}, y ≠ 0 → φ u ⬝ᵥ y = 0 → φ u ᵥ* Q y = 0)
    {k : ℕ} {x : Fin k → ι → ℝ} (hx : LinearIndependent ℝ x)
    {α β : Fin k} (hβα : β < α) :
    φ (gramSchmidtCore Q x β) ⬝ᵥ gramSchmidtCore Q x α = 0 :=
  gramSchmidtCore_conjugate_nat Q φ hQ h1a h1b hx α.val α.isLt hβα

private lemma l2ProjMatrix_mulVec_eq_smul (y v : ι → ℝ) :
    ∃ c : ℝ, l2ProjMatrix y *ᵥ v = c • y :=
  ⟨(y ⬝ᵥ v) / l2VecNorm y ^ 2, l2Proj_eq_smul y v⟩

private lemma l1ProjMatrix_mulVec_eq_smul (y v : ι → ℝ) :
    ∃ c : ℝ, l1ProjMatrix y *ᵥ v = c • y :=
  ⟨(l1Dual y ⬝ᵥ v) / l1VecNorm y, l1Proj_eq_smul y v⟩

/-- Every vector produced by `gramSchmidtL2` from linearly independent vectors is nonzero. -/
theorem gramSchmidtL2_ne_zero [DecidableEq ι] {k : ℕ} {x : Fin k → ι → ℝ}
    (hx : LinearIndependent ℝ x) (α : Fin k) : gramSchmidtL2 x α ≠ 0 :=
  gramSchmidtCore_ne_zero l2ProjMatrix l2ProjMatrix_mulVec_eq_smul hx α

/-- Every vector produced by `gramSchmidtL1` from linearly independent vectors is nonzero. -/
theorem gramSchmidtL1_ne_zero [DecidableEq ι] {k : ℕ} {x : Fin k → ι → ℝ}
    (hx : LinearIndependent ℝ x) (α : Fin k) : gramSchmidtL1 x α ≠ 0 :=
  gramSchmidtCore_ne_zero l1ProjMatrix l1ProjMatrix_mulVec_eq_smul hx α

/-- The `l_2` Gram–Schmidt vectors are `l_2`-conjugate: `l2Dual (y β) ⬝ᵥ y α = 0` for `β < α`. -/
theorem gramSchmidtL2_conjugate [DecidableEq ι] {k : ℕ} {x : Fin k → ι → ℝ}
    (hx : LinearIndependent ℝ x) {α β : Fin k} (hβα : β < α) :
    l2Dual (gramSchmidtL2 x β) ⬝ᵥ gramSchmidtL2 x α = 0 :=
  gramSchmidtCore_conjugate l2ProjMatrix l2Dual l2ProjMatrix_mulVec_eq_smul
    (fun hy v ↦ lemma1_a_l2 hy v) (fun hy h ↦ (lemma1_b_l2 hy).mp h) hx hβα

/-- Distinct `l_2` Gram–Schmidt vectors are orthogonal. -/
theorem gramSchmidtL2_dotProduct_eq_zero [DecidableEq ι] {k : ℕ} {x : Fin k → ι → ℝ}
    (hx : LinearIndependent ℝ x) {α β : Fin k} (hβα : β ≠ α) :
    gramSchmidtL2 x β ⬝ᵥ gramSchmidtL2 x α = 0 := by
  have hlt : ∀ {a b : Fin k}, a < b → gramSchmidtL2 x a ⬝ᵥ gramSchmidtL2 x b = 0 := by
    intro a b hab
    have hc := gramSchmidtL2_conjugate hx hab
    have hnorm : l2VecNorm (gramSchmidtL2 x a) ≠ 0 :=
      (l2VecNorm_pos_of_ne_zero (gramSchmidtL2_ne_zero hx a)).ne'
    rw [l2Dual, smul_dotProduct, smul_eq_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left (one_div_ne_zero hnorm)
  obtain hlt1 | hlt2 := lt_or_gt_of_ne hβα
  · exact hlt hlt1
  · rw [dotProduct_comm]
    exact hlt hlt2

/-- The `l_1` Gram–Schmidt vectors are `l_1`-conjugate: `l1Dual (y β) ⬝ᵥ y α = 0` for `β < α`. -/
theorem gramSchmidtL1_conjugate [DecidableEq ι] {k : ℕ} {x : Fin k → ι → ℝ}
    (hx : LinearIndependent ℝ x) {α β : Fin k} (hβα : β < α) :
    l1Dual (gramSchmidtL1 x β) ⬝ᵥ gramSchmidtL1 x α = 0 :=
  gramSchmidtCore_conjugate l1ProjMatrix l1Dual l1ProjMatrix_mulVec_eq_smul
    (fun hy v ↦ lemma1_a_l1 hy v) (fun hy h ↦ (lemma1_b_l1 hy).mp h) hx hβα

/-- Example 1(a): for `k = 3`, `sgn(Y)ᵀ Y` is lower triangular with diagonal entries `‖y_α‖_1`. -/
theorem example1_l1_lowerTriangular [DecidableEq ι] {x : Fin 3 → ι → ℝ}
    (hx : LinearIndependent ℝ x) :
    (∀ {β α : Fin 3}, β < α →
      ((Matrix.of fun i j ↦ l1Dual (gramSchmidtL1 x j) i)ᵀ *
        Matrix.of fun i j ↦ gramSchmidtL1 x j i) β α = 0) ∧
    (∀ α : Fin 3,
      ((Matrix.of fun i j ↦ l1Dual (gramSchmidtL1 x j) i)ᵀ *
        Matrix.of fun i j ↦ gramSchmidtL1 x j i) α α = l1VecNorm (gramSchmidtL1 x α)) := by
  constructor
  · intro β α hβα
    rw [Matrix.mul_apply]
    simpa [Matrix.transpose_apply, dotProduct] using gramSchmidtL1_conjugate hx hβα
  · intro α
    rw [Matrix.mul_apply]
    simpa [Matrix.transpose_apply, dotProduct] using l1Dual_dotProduct_self (gramSchmidtL1 x α)

/-- Example 1(b): for `k = 3`, `Yᵀ Y` is diagonal with entries `‖y_α‖_2^2`. -/
theorem example1_l2_diagonal [DecidableEq ι] {x : Fin 3 → ι → ℝ}
    (hx : LinearIndependent ℝ x) :
    (Matrix.of (fun i (j : Fin 3) ↦ gramSchmidtL2 x j i))ᵀ *
      Matrix.of (fun i (j : Fin 3) ↦ gramSchmidtL2 x j i) =
    Matrix.diagonal (fun i : Fin 3 ↦ l2VecNorm (gramSchmidtL2 x i) ^ 2) := by
  ext β α
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simpa [Matrix.transpose_apply, dotProduct] using
      (l2VecNorm_sq_eq_dotProduct (gramSchmidtL2 x β)).symm
  · simpa [Matrix.transpose_apply, dotProduct] using gramSchmidtL2_dotProduct_eq_zero hx h

end Section2Lemma1AndExample1

section Section3EuclideanPythagorean

variable {ι : Type*}

private lemma sub_smul_ne_zero_of_linearIndependent {x y : ι → ℝ}
    (hli : LinearIndependent ℝ ![x, y]) (c : ℝ) : y - c • x ≠ 0 := by
  intro h0
  have hlin : (-c) • ![x, y] 0 + (1 : ℝ) • ![x, y] 1 = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    rw [← sub_eq_neg_add]
    exact h0
  have hzero := (Fintype.linearIndependent_iff.mp hli) ![-c, 1] (by simpa using hlin) 1
  simp at hzero

private lemma linearIndependent_fin2_of_det_ne_zero {a b : Fin 2 → ℝ}
    (hdet : a 0 * b 1 - a 1 * b 0 ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hc0 : c 0 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination b 1 * h0 - b 0 * h1
  have hc1 : c 1 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination -a 1 * h0 + a 0 * h1
  have hc0z : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_right hdet
  have hc1z : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hdet
  intro i
  fin_cases i
  · exact hc0z
  · exact hc1z

variable [Fintype ι]

/-- The Euclidean regression coefficient `α_eucl = (x ⬝ᵥ y) / ‖x‖_2^2` of Eq (1). -/
def l2ProjCoeff (x y : ι → ℝ) : ℝ := (x ⬝ᵥ y) / l2VecNorm x ^ 2

/-- Definitional unfolding of `l2ProjCoeff`. -/
lemma l2ProjCoeff_def (x y : ι → ℝ) : l2ProjCoeff x y = (x ⬝ᵥ y) / l2VecNorm x ^ 2 := rfl

private lemma l2VecNorm_sq_sub_smul (x y : ι → ℝ) (α : ℝ) :
    l2VecNorm (y - α • x) ^ 2 =
      l2VecNorm y ^ 2 - 2 * α * (x ⬝ᵥ y) + α ^ 2 * l2VecNorm x ^ 2 := by
  rw [l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm y x]
  ring

private lemma l2VecNorm_sq_sub_smul_decomp {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) (α : ℝ) :
    l2VecNorm (y - α • x) ^ 2 =
      l2VecNorm (y - l2ProjCoeff x y • x) ^ 2 + (α - l2ProjCoeff x y) ^ 2 * l2VecNorm x ^ 2 := by
  have hnorm : l2VecNorm x ≠ 0 := (l2VecNorm_pos_of_ne_zero hx).ne'
  rw [l2VecNorm_sq_sub_smul, l2VecNorm_sq_sub_smul, l2ProjCoeff]
  field_simp [hnorm]
  ring

/-- Eq (2): `l2ProjCoeff x y` minimizes `‖y - α x‖_2^2` over `α : ℝ`. -/
theorem l2ProjCoeff_isMin {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) (α : ℝ) :
    l2VecNorm (y - l2ProjCoeff x y • x) ^ 2 ≤ l2VecNorm (y - α • x) ^ 2 := by
  rw [l2VecNorm_sq_sub_smul_decomp hx y α]
  have hnonneg : 0 ≤ (α - l2ProjCoeff x y) ^ 2 * l2VecNorm x ^ 2 := by positivity
  linarith

/-- Uniqueness of the `l_2` distance-minimizing coefficient when `x ≠ 0`. -/
theorem l2ProjCoeff_unique_min {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) {α : ℝ}
    (hα : ∀ β : ℝ, l2VecNorm (y - α • x) ^ 2 ≤ l2VecNorm (y - β • x) ^ 2) :
    α = l2ProjCoeff x y := by
  have hle := hα (l2ProjCoeff x y)
  rw [l2VecNorm_sq_sub_smul_decomp hx y α] at hle
  have hpos : 0 < l2VecNorm x ^ 2 := sq_pos_of_pos (l2VecNorm_pos_of_ne_zero hx)
  have hsq : (α - l2ProjCoeff x y) ^ 2 ≤ 0 := by nlinarith
  have hzero : α - l2ProjCoeff x y = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  linarith

/-- Linear independence of `x` and `y` implies the `l_2` residual `y - l2Proj x y` is nonzero. -/
theorem residual_l2Proj_ne_zero {x y : ι → ℝ} (hli : LinearIndependent ℝ ![x, y]) :
    y - l2Proj x y ≠ 0 := by
  rw [l2Proj_eq_smul]
  exact sub_smul_ne_zero_of_linearIndependent hli _

/-- Eq (3): the Euclidean Pythagorean identity holds iff `(y - y_hat) ⬝ᵥ y_hat = 0`. -/
theorem eq3_l2_pythagorean_iff (y y_hat : ι → ℝ) :
    l2VecNorm y ^ 2 = l2VecNorm (y - y_hat) ^ 2 + l2VecNorm y_hat ^ 2 ↔
      (y - y_hat) ⬝ᵥ y_hat = 0 := by
  have hy : y = (y - y_hat) + y_hat := (sub_add_cancel y y_hat).symm
  have hexp :
      l2VecNorm y ^ 2 =
        l2VecNorm (y - y_hat) ^ 2 + 2 * ((y - y_hat) ⬝ᵥ y_hat) + l2VecNorm y_hat ^ 2 := by
    conv_lhs => rw [hy]
    rw [l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct,
      add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y_hat (y - y_hat)]
    ring
  rw [hexp]
  constructor <;> intro h <;> linarith

/-- Eq (3) applied to `y_hat = l2Proj x y`. -/
theorem eq3_l2Proj (x y : ι → ℝ) :
    l2VecNorm y ^ 2 = l2VecNorm (y - l2Proj x y) ^ 2 + l2VecNorm (l2Proj x y) ^ 2 := by
  rw [eq3_l2_pythagorean_iff]
  by_cases hx : x = 0
  · simp [hx, l2Proj_eq_smul]
  · have hnorm : l2VecNorm x ≠ 0 := (l2VecNorm_pos_of_ne_zero hx).ne'
    rw [l2Proj_eq_smul, sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm y x, ← l2VecNorm_sq_eq_dotProduct]
    field_simp [hnorm]
    ring

/-- Sharp repaired Eq (4): `‖y‖_2^2 ≠ ‖y - z‖_2^2 + ‖z‖_2^2` iff `(y - z) ⬝ᵥ z ≠ 0`. -/
theorem eq4_l2_ne_pythagorean_iff (y z : ι → ℝ) :
    l2VecNorm y ^ 2 ≠ l2VecNorm (y - z) ^ 2 + l2VecNorm z ^ 2 ↔ (y - z) ⬝ᵥ z ≠ 0 :=
  not_congr (eq3_l2_pythagorean_iff y z)

/-- Counterexample to the unguarded form of Eq (4): `y = ![1, 1]` and `z = ![1, 0]` are linearly
independent and non-orthogonal (`y ⬝ᵥ z ≠ 0`), yet satisfy `‖y‖_2^2 = ‖y - z‖_2^2 + ‖z‖_2^2`. -/
theorem erratum_eq4_counterexample :
    let y : Fin 2 → ℝ := ![1, 1]
    let z : Fin 2 → ℝ := ![1, 0]
    LinearIndependent ℝ ![y, z] ∧
      y ⬝ᵥ z ≠ 0 ∧
      l2VecNorm y ^ 2 = l2VecNorm (y - z) ^ 2 + l2VecNorm z ^ 2 := by
  intro y z
  refine ⟨?_, ?_, ?_⟩
  · exact linearIndependent_fin2_of_det_ne_zero (by norm_num [y, z])
  · simp [dotProduct, Fin.sum_univ_two, y, z]
  · simp only [l2VecNorm_sq_eq_sum, Fin.sum_univ_two, Pi.sub_apply, y, z]
    norm_num

/-- Example 2, Case (a): for `y = ![3, 2]` and `z = ![2, 1]`, `13 > 5 + 2`. -/
theorem example2_case_a :
    let y : Fin 2 → ℝ := ![3, 2]
    let z : Fin 2 → ℝ := ![2, 1]
    l2VecNorm y ^ 2 = 13 ∧
      l2VecNorm z ^ 2 = 5 ∧
      l2VecNorm (y - z) ^ 2 = 2 ∧
      l2VecNorm y ^ 2 > l2VecNorm z ^ 2 + l2VecNorm (y - z) ^ 2 := by
  intro y z
  simp only [l2VecNorm_sq_eq_sum, Fin.sum_univ_two, Pi.sub_apply, y, z]
  norm_num

/-- Example 2, Case (b): for `y = ![3, 2]` and `z = ![-2, -1]`, `13 < 5 + 34`. -/
theorem example2_case_b :
    let y : Fin 2 → ℝ := ![3, 2]
    let z : Fin 2 → ℝ := ![-2, -1]
    l2VecNorm y ^ 2 = 13 ∧
      l2VecNorm z ^ 2 = 5 ∧
      l2VecNorm (y - z) ^ 2 = 34 ∧
      l2VecNorm y ^ 2 < l2VecNorm z ^ 2 + l2VecNorm (y - z) ^ 2 := by
  intro y z
  simp only [l2VecNorm_sq_eq_sum, Fin.sum_univ_two, Pi.sub_apply, y, z]
  norm_num

end Section3EuclideanPythagorean

section Section4TaxicabPythagorean

variable {ι : Type*} [Fintype ι]

private lemma abs_eq_abs_add_abs_sub_iff (a b : ℝ) :
    |a| = |b| + |a - b| ↔ b ∈ Set.uIcc 0 a := by
  rw [Set.mem_uIcc]
  constructor
  · intro h
    by_cases h0 : 0 ≤ a
    · left
      rcases le_total b 0 with hb | hb <;> rcases le_total a b with hab | hba
      · have hsub : a - b ≤ 0 := by linarith
        rw [abs_of_nonneg h0, abs_of_nonpos hb, abs_of_nonpos hsub] at h
        exact ⟨by linarith, by linarith⟩
      · have hsub : 0 ≤ a - b := by linarith
        rw [abs_of_nonneg h0, abs_of_nonpos hb, abs_of_nonneg hsub] at h
        exact ⟨by linarith, by linarith⟩
      · have hsub : a - b ≤ 0 := by linarith
        rw [abs_of_nonneg h0, abs_of_nonneg hb, abs_of_nonpos hsub] at h
        exact ⟨by linarith, by linarith⟩
      · exact ⟨hb, hba⟩
    · right
      have ha : a ≤ 0 := le_of_not_ge h0
      rcases le_total b 0 with hb | hb <;> rcases le_total a b with hab | hba
      · exact ⟨hab, hb⟩
      · have hsub : 0 ≤ a - b := by linarith
        rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hsub] at h
        exact ⟨by linarith, by linarith⟩
      · have hsub : a - b ≤ 0 := by linarith
        rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hsub] at h
        exact ⟨by linarith, by linarith⟩
      · have hsub : 0 ≤ a - b := by linarith
        rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hsub] at h
        exact ⟨by linarith, by linarith⟩
  · rintro (⟨hb0, hba⟩ | ⟨hab, hb0⟩)
    · rw [abs_of_nonneg (hb0.trans hba), abs_of_nonneg hb0, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
    · rw [abs_of_nonpos (hab.trans hb0), abs_of_nonpos hb0, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring

private lemma l1VecNorm_le_add_sub (y y_hat : ι → ℝ) :
    l1VecNorm y ≤ l1VecNorm y_hat + l1VecNorm (y - y_hat) := by
  simp only [l1VecNorm_eq_sum, Pi.sub_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    |y i| = |y_hat i + (y i - y_hat i)| := by ring_nf
    _ ≤ |y_hat i| + |y i - y_hat i| := abs_add_le _ _

/-- Proposition 1 (Eq (5)): the Taxicab Pythagorean equality holds iff every `y_hat i` lies in
the closed interval between `0` and `y i`. -/
theorem prop1_taxicab_pythagorean_iff (y y_hat : ι → ℝ) :
    l1VecNorm y = l1VecNorm y_hat + l1VecNorm (y - y_hat) ↔
      ∀ i, y_hat i ∈ Set.uIcc 0 (y i) := by
  simp only [l1VecNorm_eq_sum, Pi.sub_apply, ← Finset.sum_add_distrib]
  have hle : ∀ i ∈ (Finset.univ : Finset ι), |y i| ≤ |y_hat i| + |y i - y_hat i| := by
    intro i _
    calc
      |y i| = |y_hat i + (y i - y_hat i)| := by ring_nf
      _ ≤ |y_hat i| + |y i - y_hat i| := abs_add_le _ _
  rw [Finset.sum_eq_sum_iff_of_le hle]
  simp [abs_eq_abs_add_abs_sub_iff]

/-- Proposition 1 (ratio form): explicit zero-safe coordinate ratio characterization of Eq (5). -/
theorem prop1_taxicab_pythagorean_ratio_iff (y y_hat : ι → ℝ) :
    l1VecNorm y = l1VecNorm y_hat + l1VecNorm (y - y_hat) ↔
      ∀ i, (y i = 0 → y_hat i = 0) ∧ (y i ≠ 0 → 0 ≤ y_hat i / y i ∧ y_hat i / y i ≤ 1) := by
  rw [prop1_taxicab_pythagorean_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Set.mem_uIcc]
  by_cases hy : y i = 0
  · rw [hy]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨fun _ ↦ by linarith, fun h ↦ (h rfl).elim⟩
      · exact ⟨fun _ ↦ by linarith, fun h ↦ (h rfl).elim⟩
    · intro h
      have hz : y_hat i = 0 := h.1 rfl
      left
      exact ⟨hz.ge, hz.le⟩
  · constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · refine ⟨fun h ↦ (hy h).elim, fun _ ↦ ?_⟩
        have hpos : 0 < y i := lt_of_le_of_ne (h0.trans h1) (Ne.symm hy)
        exact ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr h1⟩
      · refine ⟨fun h ↦ (hy h).elim, fun _ ↦ ?_⟩
        have hneg : y i < 0 := lt_of_le_of_ne (h0.trans h1) hy
        exact ⟨div_nonneg_of_nonpos h1 hneg.le, (div_le_one_of_neg hneg).mpr h0⟩
    · rintro ⟨_, hratio⟩
      obtain ⟨hr0, hr1⟩ := hratio hy
      rcases lt_or_gt_of_ne hy with hneg | hpos
      · right
        refine ⟨(div_le_one_of_neg hneg).mp hr1, ?_⟩
        nlinarith [div_mul_cancel₀ (y_hat i) hy]
      · left
        refine ⟨?_, (div_le_one hpos).mp hr1⟩
        nlinarith [div_mul_cancel₀ (y_hat i) hy]

/-- Proposition 1 (Eq (6)): strict Taxicab triangle inequality holds iff `y_hat` fails the
interval condition of Eq (5) at some coordinate. -/
theorem prop1_taxicab_pythagorean_strict_iff (y y_hat : ι → ℝ) :
    l1VecNorm y < l1VecNorm y_hat + l1VecNorm (y - y_hat) ↔
      ¬ ∀ i, y_hat i ∈ Set.uIcc 0 (y i) := by
  rw [← prop1_taxicab_pythagorean_iff]
  have hle := l1VecNorm_le_add_sub y y_hat
  constructor <;> intro h
  · exact h.ne
  · exact hle.lt_of_ne h

/-- Section 4 Remark (a): Taxicab Pythagorean equality holds iff `y` and `y_hat` share sign at
every coordinate (`0 ≤ y i * y_hat i`) and `|y_hat i| ≤ |y i|`. -/
theorem prop1_taxicab_pythagorean_orthant_iff (y y_hat : ι → ℝ) :
    l1VecNorm y = l1VecNorm y_hat + l1VecNorm (y - y_hat) ↔
      ∀ i, 0 ≤ y i * y_hat i ∧ |y_hat i| ≤ |y i| := by
  rw [prop1_taxicab_pythagorean_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Set.mem_uIcc]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have hy : 0 ≤ y i := h0.trans h1
      exact ⟨mul_nonneg hy h0, by rwa [abs_of_nonneg h0, abs_of_nonneg hy]⟩
    · have hy : y i ≤ 0 := h0.trans h1
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hy h1,
        by rw [abs_of_nonpos h1, abs_of_nonpos hy]; linarith⟩
  · rintro ⟨hmul, habs⟩
    rcases le_total 0 (y i) with hy | hy
    · have hyh : 0 ≤ y_hat i := by
        rcases lt_or_eq_of_le hy with hpos | hy0
        · exact nonneg_of_mul_nonneg_right hmul hpos
        · rw [← hy0] at habs
          exact (abs_nonpos_iff.mp (by simpa using habs)).ge
      left
      rw [abs_of_nonneg hyh, abs_of_nonneg hy] at habs
      exact ⟨hyh, habs⟩
    · have hyh : y_hat i ≤ 0 := by
        rcases lt_or_eq_of_le hy with hneg | hy0
        · exact nonpos_of_mul_nonneg_right hmul hneg
        · rw [hy0] at habs
          exact (abs_nonpos_iff.mp (by simpa using habs)).le
      right
      rw [abs_of_nonpos hyh, abs_of_nonpos hy] at habs
      exact ⟨by linarith, hyh⟩

/-- The `l_1` projection coefficient `α_l1proj = (sgn(x) ⬝ᵥ y) / ‖x‖_1` of Eq (10). -/
def l1ProjCoeff (x y : ι → ℝ) : ℝ := (l1Dual x ⬝ᵥ y) / l1VecNorm x

/-- Definitional unfolding of `l1ProjCoeff`. -/
lemma l1ProjCoeff_def (x y : ι → ℝ) : l1ProjCoeff x y = (l1Dual x ⬝ᵥ y) / l1VecNorm x := rfl

/-- Expression of `l1Proj x y` via `l1ProjCoeff`. -/
lemma l1Proj_eq_smul_coeff (x y : ι → ℝ) : l1Proj x y = l1ProjCoeff x y • x :=
  l1Proj_eq_smul x y

/-- Eq (11): for nonzero `x`, `‖l1Proj x y‖_1 = |sgn(x) ⬝ᵥ y|`. -/
theorem l1VecNorm_l1Proj {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) :
    l1VecNorm (l1Proj x y) = |l1Dual x ⬝ᵥ y| := by
  have hnorm : l1VecNorm x ≠ 0 := (l1VecNorm_pos_of_ne_zero hx).ne'
  rw [l1Proj_eq_smul_coeff, l1VecNorm_smul, l1ProjCoeff, abs_div,
    abs_of_pos (l1VecNorm_pos_of_ne_zero hx)]
  field_simp [hnorm]

/-- Linear independence of `x` and `y` implies the `l_1` projection residual is nonzero. -/
theorem residual_l1Proj_ne_zero {x y : ι → ℝ} (hli : LinearIndependent ℝ ![x, y]) :
    y - l1Proj x y ≠ 0 := by
  rw [l1Proj_eq_smul]
  exact sub_smul_ne_zero_of_linearIndependent hli _

/-- Counterexample 1 to Corollary 1: `x = ![1, 1]` and `y = ![1, -1]` are linearly independent
with all coordinates nonzero, `y - l1Proj x y ≠ 0`, yet equality holds in Eq (5) (`2 = 0 + 2`). -/
theorem erratum_corollary1_counterexample_nonzero :
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, -1]
    LinearIndependent ℝ ![x, y] ∧
      (∀ i, x i ≠ 0) ∧
      (∀ i, y i ≠ 0) ∧
      y - l1Proj x y ≠ 0 ∧
      l1VecNorm y = l1VecNorm (l1Proj x y) + l1VecNorm (y - l1Proj x y) := by
  intro x y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact linearIndependent_fin2_of_det_ne_zero (by norm_num [x, y])
  · intro i; fin_cases i <;> norm_num [x]
  · intro i; fin_cases i <;> norm_num [y]
  · have hproj : l1Proj x y = 0 := by
      rw [l1Proj_eq_smul]
      have hd : l1Dual x ⬝ᵥ y = 0 := by
        simp [dotProduct, Fin.sum_univ_two, l1Dual_apply, x, y]
      simp [hd]
    rw [hproj, sub_zero]
    intro h0
    have := congrFun h0 0
    norm_num [y] at this
  · have hproj : l1Proj x y = 0 := by
      rw [l1Proj_eq_smul]
      have hd : l1Dual x ⬝ᵥ y = 0 := by
        simp [dotProduct, Fin.sum_univ_two, l1Dual_apply, x, y]
      simp [hd]
    rw [hproj]
    simp [l1VecNorm_eq_sum, Fin.sum_univ_two, y]

/-- Counterexample 2 to Corollary 1: `x = ![1, 0]` and `y = ![2, 1]` are linearly independent,
`l1Dual x ⬝ᵥ y ≠ 0`, `y - l1Proj x y ≠ 0`, yet equality holds in Eq (5) (`3 = 2 + 1`). -/
theorem erratum_corollary1_counterexample_zero_coord :
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![2, 1]
    LinearIndependent ℝ ![x, y] ∧
      l1Dual x ⬝ᵥ y ≠ 0 ∧
      y - l1Proj x y ≠ 0 ∧
      l1VecNorm y = l1VecNorm (l1Proj x y) + l1VecNorm (y - l1Proj x y) := by
  intro x y
  have hproj : l1Proj x y = ![2, 0] := by
    rw [l1Proj_eq_smul]
    have hd : l1Dual x ⬝ᵥ y = 2 := by
      simp [dotProduct, Fin.sum_univ_two, l1Dual_apply, x, y]
    have hnorm : l1VecNorm x = 1 := by
      simp [l1VecNorm_eq_sum, Fin.sum_univ_two, x]
    rw [hd, hnorm, div_one]
    ext i
    fin_cases i <;> norm_num [x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact linearIndependent_fin2_of_det_ne_zero (by norm_num [x, y])
  · simp [dotProduct, Fin.sum_univ_two, l1Dual_apply, x, y]
  · rw [hproj]
    intro h0
    have := congrFun h0 1
    norm_num [y] at this
  · rw [hproj]
    simp only [l1VecNorm_eq_sum, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, y]
    norm_num

/-- Sharp repaired Corollary 1: strict inequality holds iff `l1Proj x y` violates the interval
condition of Proposition 1 at some coordinate. -/
theorem corollary1_repaired_iff (x y : ι → ℝ) :
    l1VecNorm y < l1VecNorm (l1Proj x y) + l1VecNorm (y - l1Proj x y) ↔
      ¬ ∀ i, l1Proj x y i ∈ Set.uIcc 0 (y i) :=
  prop1_taxicab_pythagorean_strict_iff y (l1Proj x y)

private lemma sign_eq_sign_of_mul_eq_one {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Real.sign a * Real.sign b = 1) : Real.sign a = Real.sign b := by
  obtain h1 | h2 := Real.sign_apply_eq_of_ne_zero a ha
  · obtain h3 | h4 := Real.sign_apply_eq_of_ne_zero b hb
    · rw [h1, h3]
    · rw [h1, h4] at h; norm_num at h
  · obtain h3 | h4 := Real.sign_apply_eq_of_ne_zero b hb
    · rw [h2, h3] at h; norm_num at h
    · rw [h2, h4]

private lemma sign_eq_neg_sign_of_mul_eq_neg_one {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Real.sign a * Real.sign b = -1) : Real.sign a = -Real.sign b := by
  obtain h1 | h2 := Real.sign_apply_eq_of_ne_zero a ha
  · obtain h3 | h4 := Real.sign_apply_eq_of_ne_zero b hb
    · rw [h1, h3] at h; norm_num at h
    · rw [h1, h4]
  · obtain h3 | h4 := Real.sign_apply_eq_of_ne_zero b hb
    · rw [h2, h3]; norm_num
    · rw [h2, h4] at h; norm_num at h

private lemma sign_mul_sign_cases {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sign a * Real.sign b = 1 ∨ Real.sign a * Real.sign b = -1 := by
  obtain h1 | h2 := Real.sign_apply_eq_of_ne_zero a ha
  · obtain h3 | h4 := Real.sign_apply_eq_of_ne_zero b hb
    · left; rw [h1, h3]; norm_num
    · right; rw [h1, h4]; norm_num
  · obtain h3 | h4 := Real.sign_apply_eq_of_ne_zero b hb
    · right; rw [h2, h3]; norm_num
    · left; rw [h2, h4]; norm_num

/-- Repaired Corollary 1 under full support and nonzero inner product `l1Dual x ⬝ᵥ y ≠ 0`. -/
theorem corollary1_repaired_of_all_ne_zero {x y : ι → ℝ}
    (hli : LinearIndependent ℝ ![x, y])
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ i, y i ≠ 0) (hd : l1Dual x ⬝ᵥ y ≠ 0) :
    l1VecNorm y < l1VecNorm (l1Proj x y) + l1VecNorm (y - l1Proj x y) := by
  have hx : x ≠ 0 := hli.ne_zero 0
  have hres : y - l1Proj x y ≠ 0 := residual_l1Proj_ne_zero hli
  have hres_pos : 0 < l1VecNorm (y - l1Proj x y) := l1VecNorm_pos_of_ne_zero hres
  by_cases hsame : (∀ i, Real.sign (x i) * Real.sign (y i) = 1) ∨
      (∀ i, Real.sign (x i) * Real.sign (y i) = -1)
  · have hnorm_eq : l1VecNorm (l1Proj x y) = l1VecNorm y := by
      rw [l1VecNorm_l1Proj hx y, l1VecNorm_eq_sum]
      rcases hsame with hpos | hneg
      · have hdot : l1Dual x ⬝ᵥ y = ∑ i, |y i| := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hxy : Real.sign (x i) = Real.sign (y i) :=
            sign_eq_sign_of_mul_eq_one (hx0 i) (hy0 i) (hpos i)
          rw [l1Dual_apply, hxy, real_sign_mul_self]
        rw [hdot, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      · have hdot : l1Dual x ⬝ᵥ y = -∑ i, |y i| := by
          rw [dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hxy : Real.sign (x i) = -Real.sign (y i) :=
            sign_eq_neg_sign_of_mul_eq_neg_one (hx0 i) (hy0 i) (hneg i)
          rw [l1Dual_apply, hxy, neg_mul, real_sign_mul_self]
        rw [hdot, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    linarith
  · push Not at hsame
    obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hsame
    have hi₁_neg : Real.sign (x i₁) * Real.sign (y i₁) = -1 :=
      (sign_mul_sign_cases (hx0 i₁) (hy0 i₁)).resolve_left hi₁
    have hi₂_pos : Real.sign (x i₂) * Real.sign (y i₂) = 1 :=
      (sign_mul_sign_cases (hx0 i₂) (hy0 i₂)).resolve_right hi₂
    have hcoeff_ne : l1ProjCoeff x y ≠ 0 :=
      div_ne_zero hd (l1VecNorm_pos_of_ne_zero hx).ne'
    rw [corollary1_repaired_iff]
    intro hmem
    have hratio : ∀ i, 0 ≤ l1Proj x y i / y i := fun i ↦
      (((prop1_taxicab_pythagorean_ratio_iff y (l1Proj x y)).mp
        ((prop1_taxicab_pythagorean_iff y (l1Proj x y)).mpr hmem) i).2 (hy0 i)).1
    rcases hcoeff_ne.lt_or_gt with hc_neg | hc_pos
    · have h0 := hratio i₂
      rw [l1Proj_eq_smul_coeff, Pi.smul_apply, smul_eq_mul, mul_div_assoc] at h0
      have hxy := sign_eq_sign_of_mul_eq_one (hx0 i₂) (hy0 i₂) hi₂_pos
      have hpos_div : 0 < x i₂ / y i₂ := by
        obtain hn | hp := (hx0 i₂).lt_or_gt <;> obtain hn' | hp' := (hy0 i₂).lt_or_gt
        · exact div_pos_of_neg_of_neg hn hn'
        · rw [Real.sign_of_neg hn, Real.sign_of_pos hp'] at hxy; norm_num at hxy
        · rw [Real.sign_of_pos hp, Real.sign_of_neg hn'] at hxy; norm_num at hxy
        · exact div_pos hp hp'
      have : l1ProjCoeff x y * (x i₂ / y i₂) < 0 := mul_neg_of_neg_of_pos hc_neg hpos_div
      linarith
    · have h0 := hratio i₁
      rw [l1Proj_eq_smul_coeff, Pi.smul_apply, smul_eq_mul, mul_div_assoc] at h0
      have hxy := sign_eq_neg_sign_of_mul_eq_neg_one (hx0 i₁) (hy0 i₁) hi₁_neg
      have hneg_div : x i₁ / y i₁ < 0 := by
        obtain hn | hp := (hx0 i₁).lt_or_gt <;> obtain hn' | hp' := (hy0 i₁).lt_or_gt
        · rw [Real.sign_of_neg hn, Real.sign_of_neg hn'] at hxy; norm_num at hxy
        · exact div_neg_of_neg_of_pos hn hp'
        · exact div_neg_of_pos_of_neg hp hn'
        · rw [Real.sign_of_pos hp, Real.sign_of_pos hp'] at hxy; norm_num at hxy
      have : l1ProjCoeff x y * (x i₁ / y i₁) < 0 := mul_neg_of_pos_of_neg hc_pos hneg_div
      linarith

/-- Predicate stating that `α : ℝ` minimizes `‖y - β x‖_1` over all `β : ℝ`. -/
def IsL1MinCoeff (x y : ι → ℝ) (α : ℝ) : Prop :=
  ∀ β : ℝ, l1VecNorm (y - α • x) ≤ l1VecNorm (y - β • x)

/-- Definitional unfolding of `IsL1MinCoeff`. -/
lemma isL1MinCoeff_iff (x y : ι → ℝ) (α : ℝ) :
    IsL1MinCoeff x y α ↔ ∀ β : ℝ, l1VecNorm (y - α • x) ≤ l1VecNorm (y - β • x) := Iff.rfl

/-- Eq (12): coordinatewise weighted-deviation decomposition of `‖y - α x‖_1`. -/
theorem eq12_l1VecNorm_sub_smul (x y : ι → ℝ) (α : ℝ) :
    l1VecNorm (y - α • x) =
      ∑ i, (if x i = 0 then |y i| else |x i| * |y i / x i - α|) := by
  rw [l1VecNorm_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hxi
  · simp [hxi]
  · rw [← abs_mul]
    congr 1
    field_simp [hxi]

private lemma l1Obj_le_of_forall_le {x y : ι → ℝ} {α β : ℝ}
    (h : ∀ i, x i ≠ 0 → β ≤ y i / x i)
    (hba : β ≤ α) (hle : ∀ i, x i ≠ 0 → α ≤ y i / x i) :
    l1VecNorm (y - α • x) ≤ l1VecNorm (y - β • x) := by
  rw [eq12_l1VecNorm_sub_smul, eq12_l1VecNorm_sub_smul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hxi
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have ha : α ≤ y i / x i := hle i hxi
    have hb : β ≤ y i / x i := h i hxi
    rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith

private lemma l1Obj_le_of_forall_ge {x y : ι → ℝ} {α β : ℝ}
    (h : ∀ i, x i ≠ 0 → y i / x i ≤ β)
    (hab : α ≤ β) (hge : ∀ i, x i ≠ 0 → y i / x i ≤ α) :
    l1VecNorm (y - α • x) ≤ l1VecNorm (y - β • x) := by
  rw [eq12_l1VecNorm_sub_smul, eq12_l1VecNorm_sub_smul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hxi
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have ha : y i / x i ≤ α := hge i hxi
    have hb : y i / x i ≤ β := h i hxi
    rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith

/-- Eq (13): when `x ≠ 0`, an `l_1`-minimizing coefficient is attained at a coordinate ratio
`y i / x i` with `x i ≠ 0`. -/
theorem exists_isL1MinCoeff_eq_div {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) :
    ∃ i, x i ≠ 0 ∧ IsL1MinCoeff x y (y i / x i) := by
  let S : Finset ι := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx
    ext i
    by_contra hi
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h] at this
    simp at this
  let R : Finset ℝ := S.image (fun i ↦ y i / x i)
  have hR : R.Nonempty := hS.image _
  let f : ℝ → ℝ := fun α ↦ l1VecNorm (y - α • x)
  obtain ⟨α₀, hα₀R, hα₀min⟩ := Finset.exists_min_image R f hR
  obtain ⟨i₀, hi₀S, hi₀eq⟩ := Finset.mem_image.mp hα₀R
  refine ⟨i₀, (Finset.mem_filter.mp hi₀S).2, fun β ↦ ?_⟩
  rw [hi₀eq]
  change f α₀ ≤ f β
  set m := R.min' hR
  set M := R.max' hR
  have hm_mem : m ∈ R := Finset.min'_mem R hR
  have hM_mem : M ∈ R := Finset.max'_mem R hR
  have hm_le : ∀ i, x i ≠ 0 → m ≤ y i / x i := fun i hi ↦
    Finset.min'_le R _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
      rfl⟩)
  have hM_ge : ∀ i, x i ≠ 0 → y i / x i ≤ M := fun i hi ↦
    Finset.le_max' R _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
      rfl⟩)
  by_cases hbm : β ≤ m
  · exact (hα₀min m hm_mem).trans
      (l1Obj_le_of_forall_le (fun i hi ↦ hbm.trans (hm_le i hi)) hbm hm_le)
  · by_cases hMb : M ≤ β
    · exact (hα₀min M hM_mem).trans
        (l1Obj_le_of_forall_ge (fun i hi ↦ (hM_ge i hi).trans hMb) hMb hM_ge)
    · have hmb : m < β := lt_of_not_ge hbm
      have hbM : β < M := lt_of_not_ge hMb
      let A : Finset ℝ := R.filter (· ≤ β)
      let B : Finset ℝ := R.filter (β ≤ ·)
      have hA : A.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hmb.le⟩⟩
      have hB : B.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hM_mem, hbM.le⟩⟩
      let a := A.max' hA
      let b := B.min' hB
      have haA : a ∈ A := Finset.max'_mem A hA
      have hbB : b ∈ B := Finset.min'_mem B hB
      have haR : a ∈ R := (Finset.mem_filter.mp haA).1
      have hbR : b ∈ R := (Finset.mem_filter.mp hbB).1
      have haβ : a ≤ β := (Finset.mem_filter.mp haA).2
      have hβb : β ≤ b := (Finset.mem_filter.mp hbB).2
      by_cases hab : a = b
      · have hβa : β = a := le_antisymm (hβb.trans (hab ▸ le_rfl)) haβ
        rw [hβa]
        exact hα₀min a haR
      · have hab_lt : a < b := lt_of_le_of_ne (haβ.trans hβb) hab
        have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
        let t : ℝ := (β - a) / (b - a)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr haβ) hba_pos.le
        have ht1 : t ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hβ_eq : β = (1 - t) * a + t * b := by
          dsimp [t]
          field_simp [hba_pos.ne']
          ring
        have hfβ : f β = (1 - t) * f a + t * f b := by
          dsimp [f]
          rw [eq12_l1VecNorm_sub_smul, eq12_l1VecNorm_sub_smul, eq12_l1VecNorm_sub_smul,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hxi
          · ring
          · have hrR : y i / x i ∈ R :=
              Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩, rfl⟩
            rcases le_total (y i / x i) β with hrβ | hβr
            · have hra : y i / x i ≤ a := Finset.le_max' A _ (Finset.mem_filter.mpr ⟨hrR, hrβ⟩)
              have hrb : y i / x i ≤ b := hra.trans hab_lt.le
              rw [abs_of_nonpos (sub_nonpos.mpr hrβ), abs_of_nonpos (sub_nonpos.mpr hra),
                abs_of_nonpos (sub_nonpos.mpr hrb), hβ_eq]
              ring
            · have hbr : b ≤ y i / x i := Finset.min'_le B _ (Finset.mem_filter.mpr ⟨hrR, hβr⟩)
              have har : a ≤ y i / x i := hab_lt.le.trans hbr
              rw [abs_of_nonneg (sub_nonneg.mpr hβr), abs_of_nonneg (sub_nonneg.mpr har),
                abs_of_nonneg (sub_nonneg.mpr hbr), hβ_eq]
              ring
        rw [hfβ]
        have hfa := hα₀min a haR
        have hfb := hα₀min b hbR
        nlinarith

/-- Existence of an `l_1`-minimizing coefficient for any vectors `x, y : ι → ℝ`. -/
theorem exists_isL1MinCoeff (x y : ι → ℝ) : ∃ α : ℝ, IsL1MinCoeff x y α := by
  by_cases hx : x = 0
  · refine ⟨0, fun β ↦ ?_⟩
    simp [hx]
  · obtain ⟨i, _, hi⟩ := exists_isL1MinCoeff_eq_div hx y
    exact ⟨y i / x i, hi⟩

/-- Corollary 2: for linearly independent `x` and `y` and any `l_1`-minimizing coefficient `α`,
the residual `y - α • x` is nonzero, and the Taxicab Pythagorean equality and strict inequality
hold according to the interval condition on `α * x i` and `y i`. -/
theorem corollary2_l1min {x y : ι → ℝ} (hli : LinearIndependent ℝ ![x, y]) {α : ℝ}
    (_hα : IsL1MinCoeff x y α) :
    y - α • x ≠ 0 ∧
      (l1VecNorm y = l1VecNorm (α • x) + l1VecNorm (y - α • x) ↔
        ∀ i, α * x i ∈ Set.uIcc 0 (y i)) ∧
      (l1VecNorm y < l1VecNorm (α • x) + l1VecNorm (y - α • x) ↔
        ¬ ∀ i, α * x i ∈ Set.uIcc 0 (y i)) := by
  refine ⟨sub_smul_ne_zero_of_linearIndependent hli α, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul] using prop1_taxicab_pythagorean_iff y (α • x)
  · simpa [Pi.smul_apply, smul_eq_mul] using prop1_taxicab_pythagorean_strict_iff y (α • x)

end Section4TaxicabPythagorean

end

end Papers.arxiv_2410_15231
