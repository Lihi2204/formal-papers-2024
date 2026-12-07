module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Usman Mushrraf, "Perfect Hermitian rank-metric codes", arXiv:2409.16753 (v2),
https://arxiv.org/abs/2409.16753v2. Original paper copyright (c) 2025 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.AssociationScheme.HermitianEigenvalue
public import PaperLib.Combinatorics.AssociationScheme.HermitianRankCount
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter
public import Papers.arxiv_2409_16753.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sphere and Ball Cardinalities and Bounds in `H_n(q^2)` (`arXiv:2409.16753`)

This module formalizes all results of Section 2 from Usman Mushrraf,
*"Perfect Hermitian rank-metric codes"* (`arXiv:2409.16753v2`):

1. **Gaussian `q^2`-binomial bounds**: for `0 ≤ m ≤ n` and `q ≥ 2`,
   `q ^ (2 * m * (n - m)) ≤ qBinom (q ^ 2) n m ≤ q ^ (2 * m * (n - m) + 2)`
   (`pow_le_qBinom_sq`, `qBinom_sq_le_pow`).
2. **Carlitz–Hodges sphere cardinality formula**: for `0 ≤ t ≤ n`,
   `sphereCard σ n t = qBinom (q^2) n t * q^(t*(t-1)/2) * ∏ s ∈ Finset.Icc 1 t, (q^s + (-1)^s)`
   (`sphereCard_eq_hermitianValency`, `sphereCard_eq_rat`, `sphereCard_eq_int`), plus exact
   small-radius formulas for `t = 0, 1, 2`.
3. **Exponential bounds on spheres and balls**: for `0 ≤ t ≤ n`,
   `q ^ (t * (2 * n - t - 1)) ≤ sphereCard σ n t ≤ q ^ (t * (2 * n - t + 1) + 2)` and
   `q ^ (t * (2 * n - t - 1)) ≤ ballCard σ n t ≤ q ^ (t * (2 * n - t + 1) + 3)`
   (`pow_le_sphereCard`, `sphereCard_le_pow`, `pow_le_ballCard`, `ballCard_le_pow`).

## Main declarations

* `Papers.arxiv_2409_16753.qBinom_eq_prod_Icc`, `Papers.arxiv_2409_16753.pow_le_qBinom`,
  `Papers.arxiv_2409_16753.pow_le_qBinom_sq`, `Papers.arxiv_2409_16753.qBinom_sq_le_pow`:
  Gaussian binomial product formula and two-sided bounds on `qBinom (q ^ 2) n m`.
* `Papers.arxiv_2409_16753.sphereCard_eq_hermitianValency`,
  `Papers.arxiv_2409_16753.sphereCard_eq_rat`, `Papers.arxiv_2409_16753.sphereCard_eq_int`:
  Carlitz–Hodges sphere size formula.
* `Papers.arxiv_2409_16753.sphereCard_zero`, `Papers.arxiv_2409_16753.ballCard_zero`,
  `Papers.arxiv_2409_16753.sphereCard_one_rat`, `Papers.arxiv_2409_16753.ballCard_one_rat`,
  `Papers.arxiv_2409_16753.sphereCard_two_rat`, `Papers.arxiv_2409_16753.ballCard_two_rat`:
  exact sphere and ball formulas for radii `0, 1, 2`.
* `Papers.arxiv_2409_16753.pow_le_sphereCard`, `Papers.arxiv_2409_16753.sphereCard_le_pow`,
  `Papers.arxiv_2409_16753.pow_le_ballCard`, `Papers.arxiv_2409_16753.ballCard_le_pow`:
  exponential upper and lower bounds on `sphereCard` and `ballCard`.

## Source correspondence

* `main.tex` (`arXiv:2409.16753v2`, Section 2):
  * Gaussian binomial product formula (lines 170–171): `qBinom_eq_prod_Icc`.
  * Lemma 2.1 (, lines 173–189): `pow_le_qBinom`, `pow_le_qBinom_sq`,
    `qBinom_sq_le_pow`.
  * Theorem 2.2 (, lines 191–194): `sphereCard_eq_hermitianValency`,
    `sphereCard_eq_rat`, `sphereCard_eq_int`.
  * Proposition 2.3 (, lines 196–201): `pow_le_sphereCard`,
    `sphereCard_le_pow`, `pow_le_ballCard`, `ballCard_le_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16753

open scoped Matrix BigOperators

section QBinomSqBounds

/-- Explicit product formula for Gaussian `q`-binomial coefficients (`main.tex`, line 171):
for `2 ≤ q` and `m ≤ n`,
`qBinom q n m = ∏ i ∈ Finset.Icc 1 m, ((q ^ (n - i + 1) - 1) / (q ^ i - 1))` in `ℚ`. -/
theorem qBinom_eq_prod_Icc {q n m : ℕ} (hq : 2 ≤ q) (hm : m ≤ n) :
    ((qBinom q n m : ℕ) : ℚ) =
      ∏ i ∈ Finset.Icc 1 m,
        (((q : ℚ) ^ (n - i + 1) - 1) / ((q : ℚ) ^ i - 1)) := by
  rw [qBinom_natCast]
  induction m with
  | zero => simp
  | succ m ih =>
    have hmn : m ≤ n := Nat.le_of_succ_le hm
    have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
    have hden : (q : ℚ) ^ (m + 1) - 1 ≠ 0 :=
      (sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero m))).ne'
    have hstep := qBinom_mul_pow_sub_one_ring (q : ℚ) n m
    have hsucc : qBinom (q : ℚ) n (m + 1) =
        qBinom (q : ℚ) n m *
          (((q : ℚ) ^ (n - (m + 1) + 1) - 1) / ((q : ℚ) ^ (m + 1) - 1)) := by
      rw [show n - (m + 1) + 1 = n - m by omega, ← mul_div_assoc]
      exact eq_div_of_mul_eq hden hstep
    rw [hsucc, ih hmn, Finset.prod_Icc_succ_top (Nat.succ_pos m)]

/-- Lower bound on Gaussian `q`-binomial coefficients: for `m ≤ n` and `q ≥ 2`,
`q ^ (m * (n - m)) ≤ qBinom q n m`. -/
theorem pow_le_qBinom {q n m : ℕ} (hq : 2 ≤ q) (hm : m ≤ n) :
    q ^ (m * (n - m)) ≤ qBinom q n m := by
  exact_mod_cast natCast_pow_mul_sub_le_qBinom hq hm

/-- Lower bound on Gaussian `q^2`-binomial coefficients: for `m ≤ n` and `q ≥ 2`,
`q ^ (2 * m * (n - m)) ≤ qBinom (q ^ 2) n m`. -/
theorem pow_le_qBinom_sq {q n m : ℕ} (hq : 2 ≤ q) (hm : m ≤ n) :
    q ^ (2 * m * (n - m)) ≤ qBinom (q ^ 2) n m := by
  calc q ^ (2 * m * (n - m))
      = (q ^ 2) ^ (m * (n - m)) := by rw [← pow_mul, ← mul_assoc]
    _ ≤ qBinom (q ^ 2) n m := pow_le_qBinom (by nlinarith) hm

/-- Upper bound on Gaussian `q^2`-binomial coefficients: for `m ≤ n` and `q ≥ 2`,
`qBinom (q ^ 2) n m ≤ q ^ (2 * m * (n - m) + 2)`. -/
theorem qBinom_sq_le_pow {q n m : ℕ} (hq : 2 ≤ q) (hm : m ≤ n) :
    qBinom (q ^ 2) n m ≤ q ^ (2 * m * (n - m) + 2) := by
  have hq2 : 2 ≤ q ^ 2 := by nlinarith
  have hq1 : (1 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 < q ^ 2)
  have hle := natCast_qBinom_le_qBinomConst_mul_pow hq2 hm
  have hq_real : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2_ge : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < ((q : ℝ) ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hexp_le : (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) ^ 2 ≤ 1 := by
    rw [div_le_one hden_pos]
    nlinarith
  have hconst_le : qBinomConst ((q ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h1 : qBinomConst ((q ^ 2 : ℕ) : ℝ) ≤
        Real.exp ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) ^ 2) := by
      simpa using qBinomConst_le_exp hq1
    have h2 : Real.exp ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) ^ 2) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hexp_le
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  have hpow : (((q ^ 2 : ℕ) : ℝ)) ^ (m * (n - m)) = (q : ℝ) ^ (2 * m * (n - m)) := by
    push_cast
    rw [← pow_mul, ← mul_assoc]
  have hreal : ((qBinom (q ^ 2) n m : ℕ) : ℝ) ≤ ((q ^ (2 * m * (n - m) + 2) : ℕ) : ℝ) := by
    calc ((qBinom (q ^ 2) n m : ℕ) : ℝ)
        ≤ qBinomConst ((q ^ 2 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) ^ (m * (n - m)) := hle
      _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * m * (n - m)) := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ = ((q ^ (2 * m * (n - m) + 2) : ℕ) : ℝ) := by
          push_cast
          rw [← pow_add, add_comm]
  exact_mod_cast hreal

end QBinomSqBounds

section SphereAndBallFormulas

variable {E : Type*} [Field E] [Finite E]

/-- Identification of `sphereCard σ n t` with `AssociationScheme.hermitianValency` for `t ≤ n`. -/
theorem sphereCard_eq_hermitianValency {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n t : ℕ} (ht : t ≤ n) :
    (sphereCard σ n t : ℚ) =
      AssociationScheme.hermitianValency (Matrix.fixedFieldCard σ : ℚ) n t := by
  classical
  let _ : Fintype (Matrix.hermitianSubmodule σ (Fin n)) :=
    Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  let _ : Fintype (Matrix.hermitianAddSubgroup σ (Fin n)) :=
    Fintype.ofFinite (Matrix.hermitianAddSubgroup σ (Fin n))
  rw [← AssociationScheme.card_hermitianRankClass_eq_hermitianValency ht hσ, sphereCard_def]
  congr 1
  refine Finset.card_bij (fun N _ ↦ ⟨N.1, N.2⟩) ?_ ?_ ?_
  · intro N hN
    rw [mem_sphere_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg] at hN
    simpa using hN
  · intro N₁ _ N₂ _ h
    exact Subtype.ext (congr_arg Subtype.val h)
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    refine ⟨⟨X.1, X.2⟩, ?_, rfl⟩
    rw [mem_sphere_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg]
    exact hX

/-- Carlitz–Hodges sphere cardinality formula in `ℚ`: for `0 ≤ t ≤ n`,
`sphereCard σ n t = qBinom (q^2) n t * q^(t*(t-1)/2) * ∏ s ∈ Finset.Icc 1 t, (q^s + (-1)^s)`. -/
theorem sphereCard_eq_rat {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n t : ℕ} (ht : t ≤ n) :
    (sphereCard σ n t : ℚ) =
      ((qBinom (Matrix.fixedFieldCard σ ^ 2) n t : ℕ) : ℚ) *
        (Matrix.fixedFieldCard σ : ℚ) ^ (t * (t - 1) / 2) *
        ∏ s ∈ Finset.Icc 1 t, ((Matrix.fixedFieldCard σ : ℚ) ^ s + (-1 : ℚ) ^ s) := by
  rw [sphereCard_eq_hermitianValency ht, AssociationScheme.hermitianValency_def]
  have hqbin : qBinom ((Matrix.fixedFieldCard σ : ℚ) ^ 2) n t =
      ((qBinom (Matrix.fixedFieldCard σ ^ 2) n t : ℕ) : ℚ) := by
    have hmap := RingHom.map_qBinom (Nat.castRingHom ℚ) (Matrix.fixedFieldCard σ ^ 2) n t
    simpa only [eq_natCast, Nat.cast_pow] using hmap.symm
  rw [hqbin]

/-- Carlitz–Hodges sphere cardinality formula in `ℤ`: for `0 ≤ t ≤ n`,
`sphereCard σ n t = qBinom (q^2) n t * q^(t*(t-1)/2) * ∏ s ∈ Finset.Icc 1 t, (q^s + (-1)^s)`. -/
theorem sphereCard_eq_int {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n t : ℕ} (ht : t ≤ n) :
    (sphereCard σ n t : ℤ) =
      qBinom ((Matrix.fixedFieldCard σ : ℤ) ^ 2) n t *
        (Matrix.fixedFieldCard σ : ℤ) ^ (t * (t - 1) / 2) *
        ∏ s ∈ Finset.Icc 1 t, ((Matrix.fixedFieldCard σ : ℤ) ^ s + (-1 : ℤ) ^ s) := by
  rw [← @Int.cast_inj ℚ]
  push_cast
  have h1 := RingHom.map_qBinom (Nat.castRingHom ℚ) (Matrix.fixedFieldCard σ ^ 2) n t
  simp only [eq_natCast, Nat.cast_pow] at h1
  have h2 := RingHom.map_qBinom (Int.castRingHom ℚ) ((Matrix.fixedFieldCard σ : ℤ) ^ 2) n t
  simp only [eq_intCast, Int.cast_pow, Int.cast_natCast] at h2
  rw [sphereCard_eq_rat ht, h1, h2]

/-- Exact sphere cardinality at radius `0`: `S_0 = 1`. -/
@[simp]
theorem sphereCard_zero {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] (n : ℕ) :
    sphereCard σ n 0 = 1 := by
  have h := sphereCard_eq_rat (σ := σ) (n := n) (t := 0) (Nat.zero_le n)
  simp only [qBinom_zero_right, Nat.cast_one, zero_mul, Nat.zero_div, pow_zero, mul_one,
    Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty] at h
  exact_mod_cast h

/-- Exact ball cardinality at radius `0`: `B_0 = 1`. -/
@[simp]
theorem ballCard_zero {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] (n : ℕ) :
    ballCard σ n 0 = 1 := by
  rw [ballCard_eq_sum_sphereCard, Finset.sum_range_one, sphereCard_zero]

/-- Exact rational formula for `S_1` when `1 ≤ n`: `S_1 = (q^(2n) - 1) / (q + 1)`. -/
theorem sphereCard_one_rat {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n : ℕ} (hn : 1 ≤ n) :
    (sphereCard σ n 1 : ℚ) =
      ((Matrix.fixedFieldCard σ : ℚ) ^ (2 * n) - 1) / ((Matrix.fixedFieldCard σ : ℚ) + 1) := by
  have hq : 2 ≤ Matrix.fixedFieldCard σ :=
    @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  have hne : (Matrix.fixedFieldCard σ : ℚ) ≠ -1 := by
    have : (2 : ℚ) ≤ Matrix.fixedFieldCard σ := by exact_mod_cast hq
    linarith
  rw [sphereCard_eq_hermitianValency hn, AssociationScheme.hermitianValency_one hne]

/-- Exact rational formula for `B_1` when `1 ≤ n`: `B_1 = 1 + (q^(2n) - 1) / (q + 1)`. -/
theorem ballCard_one_rat {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n : ℕ} (hn : 1 ≤ n) :
    (ballCard σ n 1 : ℚ) =
      1 + ((Matrix.fixedFieldCard σ : ℚ) ^ (2 * n) - 1) / ((Matrix.fixedFieldCard σ : ℚ) + 1) := by
  rw [ballCard_eq_sum_sphereCard, Finset.sum_range_succ, Finset.sum_range_one]
  push_cast
  rw [sphereCard_zero, sphereCard_one_rat hn]
  ring

/-- Exact rational formula for `S_2` when `2 ≤ n`:
`S_2 = q * (q^(2n) - 1) * (q^(2n - 2) - 1) / ((q + 1) * (q^2 - 1))`. -/
theorem sphereCard_two_rat {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n : ℕ} (hn : 2 ≤ n) :
    (sphereCard σ n 2 : ℚ) =
      (Matrix.fixedFieldCard σ : ℚ) * ((Matrix.fixedFieldCard σ : ℚ) ^ (2 * n) - 1) *
        ((Matrix.fixedFieldCard σ : ℚ) ^ (2 * n - 2) - 1) /
        (((Matrix.fixedFieldCard σ : ℚ) + 1) * ((Matrix.fixedFieldCard σ : ℚ) ^ 2 - 1)) := by
  set q : ℚ := (Matrix.fixedFieldCard σ : ℚ)
  have hq2 : (2 : ℚ) ≤ q :=
    Nat.cast_le.mpr (@FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ)
  have hq1 : q + 1 ≠ 0 := by linarith
  have hq2_1 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hq4_1 : q ^ 4 - 1 ≠ 0 := by
    have h2 : (4 : ℚ) ≤ q ^ 2 := by nlinarith
    have h4 : (16 : ℚ) ≤ q ^ 4 := by nlinarith
    linarith
  have hqbin1 : qBinom (q ^ 2) n 1 * (q ^ 2 - 1) = q ^ (2 * n) - 1 := by
    have h := qBinom_mul_pow_sub_one_ring (q ^ 2) n 0
    simpa [pow_one, qBinom_zero_right, ← pow_mul] using h
  have hqbin2 : qBinom (q ^ 2) n 2 * (q ^ 4 - 1) =
      qBinom (q ^ 2) n 1 * (q ^ (2 * n - 2) - 1) := by
    have h := qBinom_mul_pow_sub_one_ring (q ^ 2) n 1
    have h1 : (q ^ 2) ^ (1 + 1) = q ^ 4 := by ring
    have h2 : (q ^ 2) ^ (n - 1) = q ^ (2 * n - 2) := by
      rw [← pow_mul, (by omega : 2 * (n - 1) = 2 * n - 2)]
    rwa [h1, h2] at h
  rw [sphereCard_eq_hermitianValency hn, AssociationScheme.hermitianValency_def]
  have hprod : (∏ i ∈ Finset.Icc 1 2, (q ^ i + (-1 : ℚ) ^ i)) = (q - 1) * (q ^ 2 + 1) := by
    rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
    ring
  rw [hprod]
  have hexp : 2 * (2 - 1) / 2 = 1 := by decide
  rw [hexp, pow_one]
  have hqbin1_eq : qBinom (q ^ 2) n 1 = (q ^ (2 * n) - 1) / (q ^ 2 - 1) :=
    eq_div_of_mul_eq hq2_1 hqbin1
  have hqbin2_eq : qBinom (q ^ 2) n 2 =
      (q ^ (2 * n) - 1) * (q ^ (2 * n - 2) - 1) / ((q ^ 2 - 1) * (q ^ 4 - 1)) := by
    rw [hqbin1_eq] at hqbin2
    field_simp [hq2_1] at hqbin2
    apply eq_div_of_mul_eq (mul_ne_zero hq2_1 hq4_1)
    linear_combination hqbin2
  rw [hqbin2_eq]
  have hfac1 : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
  have hfac2 : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
  field_simp [hq1, hq2_1, hq4_1]
  rw [hfac1, hfac2]
  ring

/-- Exact rational formula for `B_2` when `2 ≤ n`:
`B_2 = 1 + (q^(2n) - 1) / (q + 1) + q * (q^(2n) - 1) * (q^(2n - 2) - 1) / ((q + 1) * (q^2 - 1))`. -/
theorem ballCard_two_rat {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n : ℕ} (hn : 2 ≤ n) :
    (ballCard σ n 2 : ℚ) =
      1 + ((Matrix.fixedFieldCard σ : ℚ) ^ (2 * n) - 1) / ((Matrix.fixedFieldCard σ : ℚ) + 1) +
        (Matrix.fixedFieldCard σ : ℚ) * ((Matrix.fixedFieldCard σ : ℚ) ^ (2 * n) - 1) *
          ((Matrix.fixedFieldCard σ : ℚ) ^ (2 * n - 2) - 1) /
          (((Matrix.fixedFieldCard σ : ℚ) + 1) * ((Matrix.fixedFieldCard σ : ℚ) ^ 2 - 1)) := by
  rw [ballCard_eq_sum_sphereCard, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  push_cast
  rw [sphereCard_zero, sphereCard_one_rat (by omega), sphereCard_two_rat hn]
  ring

end SphereAndBallFormulas

section ExponentialBounds

variable {E : Type*} [Field E] [Finite E]

private lemma sum_sub_one_Icc_nat (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, (s - 1) = t * (t - 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), ih, Nat.add_sub_cancel]
    have hdiv : (t + 1) * t = t * (t - 1) + 2 * t := by
      rcases t with _ | t
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    rw [hdiv, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma sum_add_one_Icc_nat (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, (s + 1) = t + t * (t + 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), ih]
    have hdiv : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by ring
    rw [hdiv, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

/-- Exponential lower bound on sphere cardinality: for `t ≤ n`,
`q ^ (t * (2 * n - t - 1)) ≤ sphereCard σ n t`. -/
theorem pow_le_sphereCard {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n t : ℕ} (ht : t ≤ n) :
    Matrix.fixedFieldCard σ ^ (t * (2 * n - t - 1)) ≤ sphereCard σ n t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  set q : ℕ := Matrix.fixedFieldCard σ
  have hq : 2 ≤ q := @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  have hprod_le : (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s - 1)) ≤
      ∏ s ∈ Finset.Icc 1 t, ((q : ℤ) ^ s + (-1 : ℤ) ^ s) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have hle : ∀ s ∈ Finset.Icc 1 t,
        (q : ℤ) ^ (s - 1) ≤ (q : ℤ) ^ s + (-1 : ℤ) ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hpow_le : (q : ℤ) ^ (s - 1) + 1 ≤ (q : ℤ) ^ s := by
        have hmul : (q : ℤ) ^ (s - 1) * 2 ≤ (q : ℤ) ^ (s - 1) * (q : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (pow_nonneg (by positivity) _)
        have h1 : (1 : ℤ) ≤ (q : ℤ) ^ (s - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
        rw [← pow_succ, Nat.sub_add_cancel hs1] at hmul
        linarith
      rcases neg_one_pow_eq_or ℤ s with h | h <;> rw [h] <;> linarith
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by positivity) _) hle
  have hqbin_le : (q : ℤ) ^ (2 * t * (n - t)) ≤ qBinom ((q : ℤ) ^ 2) n t := by
    have hmap := RingHom.map_qBinom (Nat.castRingHom ℤ) (q ^ 2) n t
    simp only [eq_natCast, Nat.cast_pow] at hmap
    rw [← hmap]
    exact_mod_cast pow_le_qBinom_sq hq ht
  have hqbin_nonneg : 0 ≤ qBinom ((q : ℤ) ^ 2) n t :=
    le_trans (pow_nonneg (by positivity) _) hqbin_le
  have hint : (q : ℤ) ^ (t * (2 * n - t - 1)) ≤ (sphereCard σ n t : ℤ) := by
    rw [sphereCard_eq_int ht]
    have hmul1 : (q : ℤ) ^ (2 * t * (n - t)) * (q : ℤ) ^ (t * (t - 1) / 2) ≤
        qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2) :=
      mul_le_mul_of_nonneg_right hqbin_le (pow_nonneg (by positivity) _)
    have hmul2 :
        (qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2)) *
          (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s - 1)) ≤
        (qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2)) *
          ∏ s ∈ Finset.Icc 1 t, ((q : ℤ) ^ s + (-1 : ℤ) ^ s) :=
      mul_le_mul_of_nonneg_left hprod_le
        (mul_nonneg hqbin_nonneg (pow_nonneg (by positivity) _))
    have hexp : 2 * t * (n - t) + t * (t - 1) / 2 + (∑ s ∈ Finset.Icc 1 t, (s - 1)) =
        t * (2 * n - t - 1) := by
      have h2div : t * (t - 1) / 2 + t * (t - 1) / 2 = t * (t - 1) := by
        have hev : 2 ∣ t * (t - 1) := (Nat.even_mul_pred_self t).two_dvd
        omega
      rw [sum_sub_one_Icc_nat, add_assoc, h2div]
      zify [ht, Nat.one_le_iff_ne_zero.mpr ht0, show t ≤ 2 * n by omega,
        show 1 ≤ 2 * n - t by omega]
      ring
    calc (q : ℤ) ^ (t * (2 * n - t - 1))
        = (q : ℤ) ^ (2 * t * (n - t) + t * (t - 1) / 2 + (∑ s ∈ Finset.Icc 1 t, (s - 1))) := by
          rw [hexp]
      _ = ((q : ℤ) ^ (2 * t * (n - t)) * (q : ℤ) ^ (t * (t - 1) / 2)) *
            (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s - 1)) := by
          rw [pow_add, pow_add]
      _ ≤ (qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2)) *
            (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s - 1)) :=
          mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (by positivity) _)
      _ ≤ qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2) *
            ∏ s ∈ Finset.Icc 1 t, ((q : ℤ) ^ s + (-1 : ℤ) ^ s) := hmul2
  exact_mod_cast hint

/-- Exponential upper bound on sphere cardinality: for `t ≤ n`,
`sphereCard σ n t ≤ q ^ (t * (2 * n - t + 1) + 2)`. -/
theorem sphereCard_le_pow {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n t : ℕ} (ht : t ≤ n) :
    sphereCard σ n t ≤ Matrix.fixedFieldCard σ ^ (t * (2 * n - t + 1) + 2) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [Nat.one_le_pow]
  set q : ℕ := Matrix.fixedFieldCard σ
  have hq : 2 ≤ q := @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  have hqbin_le : qBinom ((q : ℤ) ^ 2) n t ≤ (q : ℤ) ^ (2 * t * (n - t) + 2) := by
    have hmap := RingHom.map_qBinom (Nat.castRingHom ℤ) (q ^ 2) n t
    simp only [eq_natCast, Nat.cast_pow] at hmap
    rw [← hmap]
    exact_mod_cast qBinom_sq_le_pow hq ht
  have hqbin_nonneg : 0 ≤ qBinom ((q : ℤ) ^ 2) n t := by
    have hmap := RingHom.map_qBinom (Nat.castRingHom ℤ) (q ^ 2) n t
    simp only [eq_natCast, Nat.cast_pow] at hmap
    rw [← hmap]
    exact Nat.cast_nonneg _
  have hprod_le : ∏ s ∈ Finset.Icc 1 t, ((q : ℤ) ^ s + (-1 : ℤ) ^ s) ≤
      (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s + 1)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have hle : ∀ s ∈ Finset.Icc 1 t,
        (q : ℤ) ^ s + (-1 : ℤ) ^ s ≤ (q : ℤ) ^ (s + 1) := by
      intro s _
      have h1 : (1 : ℤ) ≤ (q : ℤ) ^ s := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
      have hmul : (q : ℤ) ^ s * 2 ≤ (q : ℤ) ^ s * (q : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (pow_nonneg (by positivity) _)
      rw [← pow_succ] at hmul
      rcases neg_one_pow_eq_or ℤ s with h | h <;> rw [h] <;> linarith
    exact Finset.prod_le_prod₀ (fun s hs ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hq1 : (2 : ℤ) ≤ (q : ℤ) ^ s := by
        exact_mod_cast le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs1)
          (Nat.pow_le_pow_left hq s)
      rcases neg_one_pow_eq_or ℤ s with h | h <;> rw [h] <;> linarith) hle
  have hint : (sphereCard σ n t : ℤ) ≤ (q : ℤ) ^ (t * (2 * n - t + 1) + 2) := by
    rw [sphereCard_eq_int ht]
    have hmul1 : qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2) ≤
        (q : ℤ) ^ (2 * t * (n - t) + 2) * (q : ℤ) ^ (t * (t - 1) / 2) :=
      mul_le_mul_of_nonneg_right hqbin_le (pow_nonneg (by positivity) _)
    have hmul2 :
        (qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2)) *
          ∏ s ∈ Finset.Icc 1 t, ((q : ℤ) ^ s + (-1 : ℤ) ^ s) ≤
        (qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2)) *
          (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s + 1)) :=
      mul_le_mul_of_nonneg_left hprod_le
        (mul_nonneg hqbin_nonneg (pow_nonneg (by positivity) _))
    have hexp : 2 * t * (n - t) + 2 + t * (t - 1) / 2 + (∑ s ∈ Finset.Icc 1 t, (s + 1)) =
        t * (2 * n - t + 1) + 2 := by
      have hnat : t * (t - 1) / 2 + (t + t * (t + 1) / 2) = t + t * t := by
        have h1 : 2 ∣ t * (t - 1) := (Nat.even_mul_pred_self t).two_dvd
        have h2 : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
        have hsum : t * (t - 1) + t * (t + 1) = 2 * (t * t) := by
          zify [Nat.one_le_iff_ne_zero.mpr ht0]
          ring
        omega
      rw [sum_add_one_Icc_nat, add_assoc _ (t * (t - 1) / 2), hnat]
      zify [ht, show t ≤ 2 * n by omega]
      ring
    calc qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2) *
          ∏ s ∈ Finset.Icc 1 t, ((q : ℤ) ^ s + (-1 : ℤ) ^ s)
        ≤ (qBinom ((q : ℤ) ^ 2) n t * (q : ℤ) ^ (t * (t - 1) / 2)) *
            (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s + 1)) := hmul2
      _ ≤ ((q : ℤ) ^ (2 * t * (n - t) + 2) * (q : ℤ) ^ (t * (t - 1) / 2)) *
            (q : ℤ) ^ (∑ s ∈ Finset.Icc 1 t, (s + 1)) :=
          mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (by positivity) _)
      _ = (q : ℤ) ^ (2 * t * (n - t) + 2 + t * (t - 1) / 2 +
            (∑ s ∈ Finset.Icc 1 t, (s + 1))) := by
          rw [← pow_add, ← pow_add]
      _ = (q : ℤ) ^ (t * (2 * n - t + 1) + 2) := by rw [hexp]
  exact_mod_cast hint

/-- Exponential lower bound on ball cardinality: for `t ≤ n`,
`q ^ (t * (2 * n - t - 1)) ≤ ballCard σ n t`. -/
theorem pow_le_ballCard {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n t : ℕ} (ht : t ≤ n) :
    Matrix.fixedFieldCard σ ^ (t * (2 * n - t - 1)) ≤ ballCard σ n t := by
  calc Matrix.fixedFieldCard σ ^ (t * (2 * n - t - 1))
      ≤ sphereCard σ n t := pow_le_sphereCard ht
    _ ≤ ∑ r ∈ Finset.range (t + 1), sphereCard σ n r :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self t))
    _ = ballCard σ n t := (ballCard_eq_sum_sphereCard σ n t).symm

/-- Exponential upper bound on ball cardinality: for `t ≤ n`,
`ballCard σ n t ≤ q ^ (t * (2 * n - t + 1) + 3)`. -/
theorem ballCard_le_pow {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n t : ℕ} (ht : t ≤ n) :
    ballCard σ n t ≤ Matrix.fixedFieldCard σ ^ (t * (2 * n - t + 1) + 3) := by
  set q : ℕ := Matrix.fixedFieldCard σ
  have hq : 2 ≤ q := @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  rcases eq_or_lt_of_le ht with rfl | htn
  · rw [ballCard_eq_of_le (le_refl t)]
    refine Nat.pow_le_pow_right (by omega : 0 < q) ?_
    rw [show 2 * t - t = t by omega, sq, Nat.mul_succ]
    omega
  · set E₀ : ℕ := t * (2 * n - t + 1) + 2
    have hq_real : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < q := by linarith
    let x : ℝ := (q : ℝ)⁻¹ ^ (2 * (n - t))
    have hx_nonneg : 0 ≤ x := by positivity
    have hx_le : x ≤ 1 / 4 := by
      have h4 : 4 ≤ q ^ (2 * (n - t)) := by
        have h2 : 2 ^ 2 ≤ 2 ^ (2 * (n - t)) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * (n - t))
        exact le_trans (by norm_num) (le_trans h2 (Nat.pow_le_pow_left hq (2 * (n - t))))
      have hpow4 : (4 : ℝ) ≤ (q : ℝ) ^ (2 * (n - t)) := by exact_mod_cast h4
      dsimp only [x]
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hgeom_le : ∑ j ∈ Finset.range (t + 1), x ^ j ≤ (q : ℝ) := by
      rw [geom_sum_eq (by linarith : x ≠ 1), ← neg_div_neg_eq, neg_sub, neg_sub]
      have hnum : 1 - x ^ (t + 1) ≤ 1 := by linarith [pow_nonneg hx_nonneg (t + 1)]
      have hden_pos : 0 < 1 - x := by linarith
      have hden_ge : (1 : ℝ) / 2 ≤ 1 - x := by linarith
      calc (1 - x ^ (t + 1)) / (1 - x)
          ≤ 1 / (1 - x) := div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ 1 / (1 / 2) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden_ge
        _ = 2 := by norm_num
        _ ≤ q := hq_real
    have hterm : ∀ i ∈ Finset.range (t + 1),
        (sphereCard σ n i : ℝ) ≤ (q : ℝ) ^ E₀ * x ^ (t - i) := by
      intro i hi
      have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hin : i ≤ n := hit.trans ht
      have hsph : (sphereCard σ n i : ℝ) ≤ (q : ℝ) ^ (i * (2 * n - i + 1) + 2) := by
        exact_mod_cast sphereCard_le_pow hin
      have hexp : i * (2 * n - i + 1) + 2 + 2 * (n - t) * (t - i) ≤ E₀ := by
        dsimp only [E₀]
        zify [hit, hin, ht, (by omega : t ≤ 2 * n), (by omega : i ≤ 2 * n)]
        have hti : (0 : ℤ) ≤ (t : ℤ) - i := by omega
        nlinarith [sq_nonneg ((t : ℤ) - i), hti]
      have hpow_le : (q : ℝ) ^ (i * (2 * n - i + 1) + 2) * (q : ℝ) ^ (2 * (n - t) * (t - i)) ≤
          (q : ℝ) ^ E₀ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith) hexp
      have hx_eq : x ^ (t - i) = ((q : ℝ) ^ (2 * (n - t) * (t - i)))⁻¹ := by
        dsimp only [x]
        rw [inv_pow, inv_pow, ← pow_mul]
      rw [hx_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hsph (by positivity)).trans hpow_le
    have hreal : (ballCard σ n t : ℝ) ≤ (q : ℝ) ^ (t * (2 * n - t + 1) + 3) := by
      rw [ballCard_eq_sum_sphereCard]
      push_cast
      calc ∑ i ∈ Finset.range (t + 1), (sphereCard σ n i : ℝ)
          ≤ ∑ i ∈ Finset.range (t + 1), (q : ℝ) ^ E₀ * x ^ (t - i) :=
            Finset.sum_le_sum hterm
        _ = (q : ℝ) ^ E₀ * ∑ i ∈ Finset.range (t + 1), x ^ (t - i) := by
            rw [← Finset.mul_sum]
        _ = (q : ℝ) ^ E₀ * ∑ j ∈ Finset.range (t + 1), x ^ j := by
            congr 1
            exact Finset.sum_range_reflect (fun j ↦ x ^ j) (t + 1)
        _ ≤ (q : ℝ) ^ E₀ * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hgeom_le (by positivity)
        _ = (q : ℝ) ^ (t * (2 * n - t + 1) + 3) := by
            rw [← pow_succ]
    exact_mod_cast hreal

end ExponentialBounds

end Papers.arxiv_2409_16753
