module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Knapp, Chi Hoi Yip, "Upper Bounds on
   Polynomial Root Separation", arXiv:2410.01126, https://arxiv.org/abs/2410.01126, DOI:
   https://doi.org/10.1017/S0004972724001199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01126.CubicSeparation
public import Papers.arxiv_2410_01126.Defs
public import Papers.arxiv_2410_01126.OptimalExponent
public import Papers.arxiv_2410_01126.TotallyReal

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Quartic Signature `(0, 2)` Bound, Theorem 1.3, and Non-Vacuity Checks

Formalization of Proposition 3.3, Theorem 1.3, and joint intended-domain non-vacuity checks for
`arXiv:2410.01126v1` (Knapp and Yip, *Upper Bounds on Polynomial Root Separation*).

## Main declarations

* `Papers.«arxiv-2410.01126».quarticSig02Separation_of_sig_zero_two`,
  `Papers.«arxiv-2410.01126».quarticSig02Separation_of_no_real_roots`,
  `Papers.«arxiv-2410.01126».quarticSig02SharpPoly`,
  `Papers.«arxiv-2410.01126».quarticSig02SharpPoly_def`,
  `Papers.«arxiv-2410.01126».quarticSig02SharpPoly_map_eq`,
  `Papers.«arxiv-2410.01126».quarticSig02Separation_sharp` (`\label{quarticSig02Prop}`).
* `Papers.«arxiv-2410.01126».improvedConstantCoeff`,
  `Papers.«arxiv-2410.01126».improvedConstant`,
  `Papers.«arxiv-2410.01126».improvedConstant_one_one`,
  `Papers.«arxiv-2410.01126».improvedConstant_zero_two`,
  `Papers.«arxiv-2410.01126».tendsto_mul_improvedConstant_zero`,
  `Papers.«arxiv-2410.01126».improvedConstant_bound`,
  `Papers.«arxiv-2410.01126».improvedConstant_uniform_totallyReal` (`\label{thm:improvedConstant}`).
* `Papers.«arxiv-2410.01126».intendedDomain_nonvacuity`.

## Source correspondence

* `upper_bounds_on_polynomial_root_separation.tex`
  (`arXiv:2410.01126v1`):
  - Proposition 3.3 (`\label{quarticSig02Prop}`, lines 237-239, proof lines 355-377):
    `quarticSig02Separation_of_sig_zero_two`, `quarticSig02Separation_of_no_real_roots`,
    `quarticSig02SharpPoly`, `quarticSig02Separation_sharp`.
  - Theorem 1.3 (`\label{thm:improvedConstant}`, lines 107-115, and Section 3 remark at line 241):
    `improvedConstantCoeff`, `improvedConstant`, `improvedConstant_one_one`,
    `improvedConstant_zero_two`, `tendsto_mul_improvedConstant_zero`, `improvedConstant_bound`,
    `improvedConstant_uniform_totallyReal`.
-/

public section

noncomputable section

open Filter Polynomial Topology

namespace Papers.arxiv_2410_01126

private lemma max_one_sq_eq {r : ℝ} (hr : 0 ≤ r) : (max 1 r) ^ 2 = max 1 (r ^ 2) := by
  rcases le_total r 1 with h | h
  · rw [max_eq_left h, one_pow, max_eq_left (by nlinarith)]
  · rw [max_eq_right h, max_eq_right (by nlinarith)]

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma mahlerMeasure_linear_conj_pair (z : ℂ) :
    mahlerMeasure ((X - C z) * (X - C (star z))) = max 1 (z.re ^ 2 + z.im ^ 2) := by
  have hstar : ‖star z‖ = ‖z‖ := by simp
  rw [mahlerMeasure_def, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C,
    hstar, ← sq, max_one_sq_eq (norm_nonneg z), complex_norm_sq_eq]

private lemma isCoprime_X_sub_C_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) :=
  isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (a - b) (sub_ne_zero.mpr hab))

private lemma separable_prod_four {a b c d : ℂ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d)).Separable :=
  ((separable_X_sub_C.mul separable_X_sub_C (isCoprime_X_sub_C_ne hab)).mul separable_X_sub_C
    ((isCoprime_X_sub_C_ne hac).mul_left (isCoprime_X_sub_C_ne hbc))).mul separable_X_sub_C
    (((isCoprime_X_sub_C_ne had).mul_left (isCoprime_X_sub_C_ne hbd)).mul_left
      (isCoprime_X_sub_C_ne hcd))

private lemma norm_sub_conj_eq {z : ℂ} (hz : 0 ≤ z.im) : ‖z - star z‖ = 2 * z.im := by
  have heq : z - star z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

private lemma eval_map_ofReal_iff_isRoot {f : ℝ[X]} (x : ℝ) :
    (f.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) ↔ f.IsRoot x := by
  simpa [Complex.coe_algebraMap] using
    (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective (x := x) (p := f))

/-! ### Proposition 3.3 (`\label{quarticSig02Prop}`): Quartic polynomials of signature `(0, 2)` -/

private lemma quartic_sig02_bound_aux {α β : ℂ} (hα : 0 < α.im) (hβ : 0 < β.im)
    (hnorm : ‖α‖ ≤ ‖β‖) :
    min (2 * α.im) (min (2 * β.im) ‖α - β‖) ≤ Real.sqrt (2 * ‖α‖ * ‖β‖) := by
  set r : ℝ := ‖α‖
  set R : ℝ := ‖β‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦ by simp [h] at hα
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hnorm
  rcases le_or_gt (2 * r) R with hcase1 | hcase2
  · have hα_le : α.im ≤ r := by
      have : α.im ^ 2 ≤ r ^ 2 := by
        dsimp [r]; rw [complex_norm_sq_eq]; nlinarith
      nlinarith
    have hsq : (2 * α.im) ^ 2 ≤ 2 * r * R := by
      calc (2 * α.im) ^ 2 ≤ (2 * r) ^ 2 := by nlinarith
        _ = 2 * r * (2 * r) := by ring
        _ ≤ 2 * r * R := by gcongr
    exact (min_le_left _ _).trans (Real.le_sqrt_of_sq_le hsq)
  · rcases le_or_gt (2 * α.im) (Real.sqrt (2 * r * R)) with hy1 | hy1
    · exact (min_le_left _ _).trans hy1
    rcases le_or_gt (2 * β.im) (Real.sqrt (2 * r * R)) with hy2 | hy2
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans hy2)
    have h2rR_nn : 0 ≤ 2 * r * R := by positivity
    have hy1_sq : r * R / 2 < α.im ^ 2 := by
      have hsq : 2 * r * R < (2 * α.im) ^ 2 := by
        calc 2 * r * R = Real.sqrt (2 * r * R) ^ 2 := (Real.sq_sqrt h2rR_nn).symm
          _ < (2 * α.im) ^ 2 := by gcongr
      linarith
    have hy2_sq : r * R / 2 < β.im ^ 2 := by
      have hsq : 2 * r * R < (2 * β.im) ^ 2 := by
        calc 2 * r * R = Real.sqrt (2 * r * R) ^ 2 := (Real.sq_sqrt h2rR_nn).symm
          _ < (2 * β.im) ^ 2 := by gcongr
      linarith
    have hy_prod : r * R / 2 ≤ α.im * β.im := by
      have hsq : (r * R / 2) ^ 2 ≤ (α.im * β.im) ^ 2 := by
        rw [mul_pow]; nlinarith
      nlinarith
    have hr_sub_nn : 0 ≤ r ^ 2 - r * R / 2 := by nlinarith
    have hR_sub_nn : 0 ≤ R ^ 2 - r * R / 2 := by nlinarith
    have hx1_sq : α.re ^ 2 ≤ r ^ 2 - r * R / 2 := by
      have : r ^ 2 = α.re ^ 2 + α.im ^ 2 := complex_norm_sq_eq α
      linarith
    have hx2_sq : β.re ^ 2 ≤ R ^ 2 - r * R / 2 := by
      have : R ^ 2 = β.re ^ 2 + β.im ^ 2 := complex_norm_sq_eq β
      linarith
    have hx1_abs : |α.re| ≤ Real.sqrt (r ^ 2 - r * R / 2) :=
      Real.abs_le_sqrt hx1_sq
    have hx2_abs : |β.re| ≤ Real.sqrt (R ^ 2 - r * R / 2) :=
      Real.abs_le_sqrt hx2_sq
    have hx_prod : -α.re * β.re ≤
        Real.sqrt (r ^ 2 - r * R / 2) * Real.sqrt (R ^ 2 - r * R / 2) := by
      calc -α.re * β.re ≤ |-α.re * β.re| := le_abs_self _
        _ = |α.re| * |β.re| := by rw [abs_mul, abs_neg]
        _ ≤ Real.sqrt (r ^ 2 - r * R / 2) * Real.sqrt (R ^ 2 - r * R / 2) :=
          mul_le_mul hx1_abs hx2_abs (abs_nonneg _) (Real.sqrt_nonneg _)
    have hdist_sq : ‖α - β‖ ^ 2 ≤
        (Real.sqrt (r ^ 2 - r * R / 2) + Real.sqrt (R ^ 2 - r * R / 2)) ^ 2 := by
      have hnorm_sub : ‖α - β‖ ^ 2 = (α.re - β.re) ^ 2 + (α.im - β.im) ^ 2 := by
        rw [complex_norm_sq_eq]; simp
      have hr_id : α.re ^ 2 + α.im ^ 2 = r ^ 2 := (complex_norm_sq_eq α).symm
      have hR_id : β.re ^ 2 + β.im ^ 2 = R ^ 2 := (complex_norm_sq_eq β).symm
      have hsq_sum : (Real.sqrt (r ^ 2 - r * R / 2) + Real.sqrt (R ^ 2 - r * R / 2)) ^ 2 =
          (r ^ 2 - r * R / 2) + (R ^ 2 - r * R / 2) +
            2 * (Real.sqrt (r ^ 2 - r * R / 2) * Real.sqrt (R ^ 2 - r * R / 2)) := by
        rw [add_sq, Real.sq_sqrt hr_sub_nn, Real.sq_sqrt hR_sub_nn]; ring
      rw [hnorm_sub, hsq_sum]
      linarith [show (α.re - β.re) ^ 2 + (α.im - β.im) ^ 2 =
        (α.re ^ 2 + α.im ^ 2) + (β.re ^ 2 + β.im ^ 2) + 2 * (-α.re * β.re) - 2 * (α.im * β.im)
        by ring]
    have hsum_le : Real.sqrt (r ^ 2 - r * R / 2) + Real.sqrt (R ^ 2 - r * R / 2) ≤
        Real.sqrt (2 * r * R) := by
      have hmid_nn : 0 ≤ 3 * r * R - r ^ 2 - R ^ 2 := by
        have : 3 * r * R - r ^ 2 - R ^ 2 = (2 * r - R) * (R - r) + r ^ 2 := by ring
        nlinarith
      have hmid_sq : (2 * Real.sqrt ((r ^ 2 - r * R / 2) * (R ^ 2 - r * R / 2))) ^ 2 ≤
          (3 * r * R - r ^ 2 - R ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hr_sub_nn hR_sub_nn)]
        have hid : (3 * r * R - r ^ 2 - R ^ 2) ^ 2 -
            2 ^ 2 * ((r ^ 2 - r * R / 2) * (R ^ 2 - r * R / 2)) = (R - r) ^ 4 := by ring
        nlinarith [sq_nonneg ((R - r) ^ 2)]
      have hmid : 2 * Real.sqrt ((r ^ 2 - r * R / 2) * (R ^ 2 - r * R / 2)) ≤
          3 * r * R - r ^ 2 - R ^ 2 := by
        nlinarith [Real.sqrt_nonneg ((r ^ 2 - r * R / 2) * (R ^ 2 - r * R / 2))]
      refine Real.le_sqrt_of_sq_le ?_
      rw [add_sq, Real.sq_sqrt hr_sub_nn, Real.sq_sqrt hR_sub_nn,
        mul_assoc (2 : ℝ), ← Real.sqrt_mul hr_sub_nn]
      linarith
    have hdist_le : ‖α - β‖ ≤ Real.sqrt (2 * r * R) := by
      have : ‖α - β‖ ≤ Real.sqrt (r ^ 2 - r * R / 2) + Real.sqrt (R ^ 2 - r * R / 2) := by
        nlinarith [norm_nonneg (α - β), Real.sqrt_nonneg (r ^ 2 - r * R / 2),
          Real.sqrt_nonneg (R ^ 2 - r * R / 2)]
      exact this.trans hsum_le
    exact (min_le_right _ _).trans ((min_le_right _ _).trans hdist_le)

/-- **Proposition 3.3 (`\label{quarticSig02Prop}`, signature `(0, 2)`)**:
Let `f(x) ∈ ℝ[x]` be monic and separable of degree `4` with signature `(0, 2)`. Then
`sep(f) ≤ √2 * M(f)^(1/4)`. -/
theorem quarticSig02Separation_of_sig_zero_two {f : ℝ[X]} (hf : f.Monic) (_hsep : f.Separable)
    (hdeg : f.natDegree = 4) (hsig : HasSignature f 0 2) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      Real.sqrt 2 * mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ ((1 : ℝ) / 4) := by
  obtain ⟨α, β, hα_im, hβ_im, hnorm, hαβ, hfac⟩ :=
    HasSignature.exists_roots_of_sig_zero_two hf hdeg hsig
  set fC := f.map (algebraMap ℝ ℂ)
  have hfC_ne : fC ≠ 0 := (hf.map (algebraMap ℝ ℂ)).ne_zero
  have hrα : fC.IsRoot α := by rw [hfac]; simp
  have hrαs : fC.IsRoot (star α) := by rw [hfac]; simp
  have hrβ : fC.IsRoot β := by rw [hfac]; simp
  have hrβs : fC.IsRoot (star β) := by rw [hfac]; simp
  have hneα : α ≠ star α := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hneβ : β ≠ star β := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hsep_le1 : sep fC ≤ 2 * α.im := by
    rw [sep_def, ← norm_sub_conj_eq hα_im.le]
    exact rootSeparation_le_norm_sub hfC_ne hrα hrαs hneα
  have hsep_le2 : sep fC ≤ 2 * β.im := by
    rw [sep_def, ← norm_sub_conj_eq hβ_im.le]
    exact rootSeparation_le_norm_sub hfC_ne hrβ hrβs hneβ
  have hsep_le3 : sep fC ≤ ‖α - β‖ := by
    rw [sep_def]
    exact rootSeparation_le_norm_sub hfC_ne hrα hrβ hαβ
  have hM_ge : (‖α‖ * ‖β‖) ^ 2 ≤ mahlerMeasure fC := by
    rw [mahlerMeasure_def, hfac, mul_assoc ((X - C α) * (X - C (star α))), mahlerMeasure_mul,
      ← mahlerMeasure_def, mahlerMeasure_linear_conj_pair α,
      ← mahlerMeasure_def, mahlerMeasure_linear_conj_pair β,
      ← complex_norm_sq_eq α, ← complex_norm_sq_eq β]
    calc (‖α‖ * ‖β‖) ^ 2 = ‖α‖ ^ 2 * ‖β‖ ^ 2 := mul_pow _ _ _
      _ ≤ max 1 (‖α‖ ^ 2) * max 1 (‖β‖ ^ 2) :=
        mul_le_mul (le_max_right 1 _) (le_max_right 1 _) (by positivity) (by positivity)
  have hrpow_ge : Real.sqrt (‖α‖ * ‖β‖) ≤ mahlerMeasure fC ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((‖α‖ * ‖β‖) ^ 2) ^ ((1 : ℝ) / 4) = Real.sqrt (‖α‖ * ‖β‖) := by
      rw [← Real.rpow_natCast (‖α‖ * ‖β‖) 2, ← Real.rpow_mul (by positivity),
        Real.sqrt_eq_rpow]
      norm_num
    linarith
  calc sep fC ≤ min (2 * α.im) (min (2 * β.im) ‖α - β‖) :=
        le_min hsep_le1 (le_min hsep_le2 hsep_le3)
    _ ≤ Real.sqrt (2 * ‖α‖ * ‖β‖) := quartic_sig02_bound_aux hα_im hβ_im hnorm
    _ = Real.sqrt 2 * Real.sqrt (‖α‖ * ‖β‖) := by
        rw [show 2 * ‖α‖ * ‖β‖ = 2 * (‖α‖ * ‖β‖) by ring, Real.sqrt_mul (by norm_num)]
    _ ≤ Real.sqrt 2 * mahlerMeasure fC ^ ((1 : ℝ) / 4) := by gcongr

/-- **Proposition 3.3 (`\label{quarticSig02Prop}`, no real roots)**:
Let `f(x) ∈ ℝ[x]` be monic and separable of degree `4` with `f.rootSet ℝ = ∅`. Then
`sep(f) ≤ √2 * M(f)^(1/4)`. -/
theorem quarticSig02Separation_of_no_real_roots {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hdeg : f.natDegree = 4) (hno : f.rootSet ℝ = ∅) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      Real.sqrt 2 * mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ ((1 : ℝ) / 4) := by
  have h0 : (f.rootSet ℝ).ncard = 0 := by rw [hno, Set.ncard_empty]
  set s := {z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ | 0 < z.im}.ncard
  have hdeg_eq := HasSignature.natDegree_eq (f := f) (t := 0) (s := s)
    ((hasSignature_iff f 0 s).mpr ⟨hf.ne_zero, h0, rfl⟩) hsep
  have hs2 : s = 2 := by omega
  exact quarticSig02Separation_of_sig_zero_two hf hsep hdeg
    ((hasSignature_iff f 0 2).mpr ⟨hf.ne_zero, h0, hs2⟩)

/-- The sharp quartic polynomial family `f_t(X) = X^4 + 4 t^4 ∈ ℝ[X]` from Proposition 3.3
(`arXiv:2410.01126v1`, line 376). -/
@[expose]
def quarticSig02SharpPoly (t : ℝ) : ℝ[X] :=
  X ^ 4 + C (4 * t ^ 4)

/-- Defining formula for `quarticSig02SharpPoly`. -/
theorem quarticSig02SharpPoly_def (t : ℝ) :
    quarticSig02SharpPoly t = X ^ 4 + C (4 * t ^ 4) := rfl

/-- Complex linear factorization
`(f_t)_ℂ(X) = (X - t(1 + i))(X - t(1 - i))(X - t(-1 + i))(X - t(-1 - i))`. -/
theorem quarticSig02SharpPoly_map_eq (t : ℝ) :
    (quarticSig02SharpPoly t).map (algebraMap ℝ ℂ) =
      (X - C ((t : ℂ) * (1 + Complex.I))) * (X - C ((t : ℂ) * (1 - Complex.I))) *
        (X - C ((t : ℂ) * (-1 + Complex.I))) * (X - C ((t : ℂ) * (-1 - Complex.I))) := by
  have hmap : (quarticSig02SharpPoly t).map (algebraMap ℝ ℂ) =
      X ^ 4 + C ((4 : ℂ) * (t : ℂ) ^ 4) := by
    simp [quarticSig02SharpPoly_def]
  have h1 : (X - C ((t : ℂ) * (1 + Complex.I))) * (X - C ((t : ℂ) * (1 - Complex.I))) =
      X ^ 2 - C ((2 : ℂ) * (t : ℂ)) * X + C ((2 : ℂ) * (t : ℂ) ^ 2) := by
    have hs : C ((t : ℂ) * (1 + Complex.I)) + C ((t : ℂ) * (1 - Complex.I)) =
        C ((2 : ℂ) * (t : ℂ)) := by rw [← map_add]; congr 1; ring
    have hp : C ((t : ℂ) * (1 + Complex.I)) * C ((t : ℂ) * (1 - Complex.I)) =
        C ((2 : ℂ) * (t : ℂ) ^ 2) := by
      rw [← map_mul]; congr 1
      calc (t : ℂ) * (1 + Complex.I) * ((t : ℂ) * (1 - Complex.I))
          = (t : ℂ) ^ 2 * (1 - Complex.I ^ 2) := by ring
        _ = (2 : ℂ) * (t : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    calc (X - C ((t : ℂ) * (1 + Complex.I))) * (X - C ((t : ℂ) * (1 - Complex.I)))
        = X ^ 2 - (C ((t : ℂ) * (1 + Complex.I)) + C ((t : ℂ) * (1 - Complex.I))) * X +
            C ((t : ℂ) * (1 + Complex.I)) * C ((t : ℂ) * (1 - Complex.I)) := by ring
      _ = X ^ 2 - C ((2 : ℂ) * (t : ℂ)) * X + C ((2 : ℂ) * (t : ℂ) ^ 2) := by rw [hs, hp]
  have h2 : (X - C ((t : ℂ) * (-1 + Complex.I))) * (X - C ((t : ℂ) * (-1 - Complex.I))) =
      X ^ 2 + C ((2 : ℂ) * (t : ℂ)) * X + C ((2 : ℂ) * (t : ℂ) ^ 2) := by
    have hs : C ((t : ℂ) * (-1 + Complex.I)) + C ((t : ℂ) * (-1 - Complex.I)) =
        -C ((2 : ℂ) * (t : ℂ)) := by rw [← map_add, ← map_neg]; congr 1; ring
    have hp : C ((t : ℂ) * (-1 + Complex.I)) * C ((t : ℂ) * (-1 - Complex.I)) =
        C ((2 : ℂ) * (t : ℂ) ^ 2) := by
      rw [← map_mul]; congr 1
      calc (t : ℂ) * (-1 + Complex.I) * ((t : ℂ) * (-1 - Complex.I))
          = (t : ℂ) ^ 2 * (1 - Complex.I ^ 2) := by ring
        _ = (2 : ℂ) * (t : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    calc (X - C ((t : ℂ) * (-1 + Complex.I))) * (X - C ((t : ℂ) * (-1 - Complex.I)))
        = X ^ 2 - (C ((t : ℂ) * (-1 + Complex.I)) + C ((t : ℂ) * (-1 - Complex.I))) * X +
            C ((t : ℂ) * (-1 + Complex.I)) * C ((t : ℂ) * (-1 - Complex.I)) := by ring
      _ = X ^ 2 + C ((2 : ℂ) * (t : ℂ)) * X + C ((2 : ℂ) * (t : ℂ) ^ 2) := by rw [hs, hp]; ring
  rw [hmap, mul_assoc ((X - C _) * (X - C _)), h1, h2]
  have hsq1 : (C ((2 : ℂ) * (t : ℂ) ^ 2) : ℂ[X]) ^ 2 = C ((4 : ℂ) * (t : ℂ) ^ 4) := by
    rw [← map_pow]; congr 1; ring
  have hsq2 : (C ((2 : ℂ) * (t : ℂ)) * X : ℂ[X]) ^ 2 =
      C ((4 : ℂ) * (t : ℂ) ^ 2) * X ^ 2 := by
    rw [mul_pow, ← map_pow]; congr 2; ring
  have hmid : (2 : ℂ[X]) * X ^ 2 * C ((2 : ℂ) * (t : ℂ) ^ 2) =
      C ((4 : ℂ) * (t : ℂ) ^ 2) * X ^ 2 := by
    have : (2 : ℂ[X]) * C ((2 : ℂ) * (t : ℂ) ^ 2) = C ((4 : ℂ) * (t : ℂ) ^ 2) := by
      rw [show (2 : ℂ[X]) = C 2 by rfl, ← map_mul]; congr 1; ring
    calc (2 : ℂ[X]) * X ^ 2 * C ((2 : ℂ) * (t : ℂ) ^ 2)
        = ((2 : ℂ[X]) * C ((2 : ℂ) * (t : ℂ) ^ 2)) * X ^ 2 := by ring
      _ = C ((4 : ℂ) * (t : ℂ) ^ 2) * X ^ 2 := by rw [this]
  calc X ^ 4 + C ((4 : ℂ) * (t : ℂ) ^ 4)
      = (X ^ 2 + C ((2 : ℂ) * (t : ℂ) ^ 2)) ^ 2 - (C ((2 : ℂ) * (t : ℂ)) * X) ^ 2 := by
        rw [add_sq, hsq1, hsq2, hmid]; ring
    _ = (X ^ 2 - C ((2 : ℂ) * (t : ℂ)) * X + C ((2 : ℂ) * (t : ℂ) ^ 2)) *
          (X ^ 2 + C ((2 : ℂ) * (t : ℂ)) * X + C ((2 : ℂ) * (t : ℂ) ^ 2)) := by ring

/-- **Proposition 3.3 optimality family (`f_t`)**:
For every real `t ≥ 1 / √2`, `f_t = quarticSig02SharpPoly t` is monic and separable of degree `4`
with signature `(0, 2)` and no real roots, and satisfies `sep(f_t) = 2 t`, `M(f_t) = 4 t^4`, and
`sep(f_t) = √2 * M(f_t)^(1/4)`. -/
theorem quarticSig02Separation_sharp {t : ℝ} (ht : 1 / Real.sqrt 2 ≤ t) :
    let fR : ℝ[X] := quarticSig02SharpPoly t
    let fC : ℂ[X] := fR.map (algebraMap ℝ ℂ)
    fR.Monic ∧ fR.Separable ∧ fR.natDegree = 4 ∧ HasSignature fR 0 2 ∧
      fR.rootSet ℝ = ∅ ∧ sep fC = 2 * t ∧ mahlerMeasure fC = 4 * t ^ 4 ∧
      sep fC = Real.sqrt 2 * mahlerMeasure fC ^ ((1 : ℝ) / 4) := by
  intro fR fC
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  let r₁ : ℂ := (t : ℂ) * (1 + Complex.I)
  let r₂ : ℂ := (t : ℂ) * (1 - Complex.I)
  let r₃ : ℂ := (t : ℂ) * (-1 + Complex.I)
  let r₄ : ℂ := (t : ℂ) * (-1 - Complex.I)
  have hfac : fC = (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) :=
    quarticSig02SharpPoly_map_eq t
  have hroot_iff : ∀ z : ℂ, fC.IsRoot z ↔ z = r₁ ∨ z = r₂ ∨ z = r₃ ∨ z = r₄ := fun z ↦ by
    rw [hfac, IsRoot.def, eval_mul, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_sub,
      eval_X, eval_C]
    simp [mul_eq_zero, sub_eq_zero, or_assoc]
  have hfR_monic : fR.Monic := monic_X_pow_add_C (4 * t ^ 4) (by decide)
  have hfR_deg : fR.natDegree = 4 := by
    dsimp [fR, quarticSig02SharpPoly_def]
    exact natDegree_X_pow_add_C
  have hne12 : r₁ ≠ r₂ := fun h ↦ by
    have := congrArg Complex.im h; simp [r₁, r₂] at this; linarith
  have hne13 : r₁ ≠ r₃ := fun h ↦ by
    have := congrArg Complex.re h; simp [r₁, r₃] at this; linarith
  have hne14 : r₁ ≠ r₄ := fun h ↦ by
    have := congrArg Complex.re h; simp [r₁, r₄] at this; linarith
  have hne23 : r₂ ≠ r₃ := fun h ↦ by
    have := congrArg Complex.re h; simp [r₂, r₃] at this; linarith
  have hne24 : r₂ ≠ r₄ := fun h ↦ by
    have := congrArg Complex.re h; simp [r₂, r₄] at this; linarith
  have hne34 : r₃ ≠ r₄ := fun h ↦ by
    have := congrArg Complex.im h; simp [r₃, r₄] at this; linarith
  have hfC_sep : fC.Separable := by
    rw [hfac]; exact separable_prod_four hne12 hne13 hne14 hne23 hne24 hne34
  have hfR_sep : fR.Separable := (separable_map (algebraMap ℝ ℂ)).mp hfC_sep
  have hfR_ne : fR ≠ 0 := hfR_monic.ne_zero
  have hfC_ne : fC ≠ 0 := (hfR_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hrootR : fR.rootSet ℝ = ∅ := by
    ext x
    simp only [mem_rootSet_of_ne hfR_ne, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx' : fR.IsRoot x := by simpa [IsRoot, aeval_def] using hx
    rcases (hroot_iff (x : ℂ)).mp ((eval_map_ofReal_iff_isRoot x).mpr hx') with h | h | h | h
    · have := congrArg Complex.im h; simp [r₁] at this; linarith
    · have := congrArg Complex.im h; simp [r₂] at this; linarith
    · have := congrArg Complex.im h; simp [r₃] at this; linarith
    · have := congrArg Complex.im h; simp [r₄] at this; linarith
  have hZpos : {z ∈ fC.rootSet ℂ | 0 < z.im} = {r₁, r₃} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_rootSet_of_ne hfC_ne, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, him⟩
      have hz' : fC.IsRoot z := by simpa [IsRoot, aeval_def] using hz
      rcases (hroot_iff z).mp hz' with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · simp [r₂] at him; linarith
      · exact Or.inr rfl
      · simp [r₄] at him; linarith
    · rintro (rfl | rfl)
      · exact ⟨by simpa [IsRoot, aeval_def] using (hroot_iff r₁).mpr (Or.inl rfl),
          by simp [r₁, ht_pos]⟩
      · exact ⟨by simpa [IsRoot, aeval_def] using (hroot_iff r₃).mpr (Or.inr (Or.inr (Or.inl rfl))),
          by simp [r₃, ht_pos]⟩
  have hsig : HasSignature fR 0 2 :=
    (hasSignature_iff fR 0 2).mpr
      ⟨hfR_ne, by rw [hrootR, Set.ncard_empty],
        by simpa [fC] using (congrArg Set.ncard hZpos).trans (Set.ncard_pair hne13)⟩
  have hd_eq : ∀ u v : ℂ, (u = r₁ ∨ u = r₂ ∨ u = r₃ ∨ u = r₄) →
      (v = r₁ ∨ v = r₂ ∨ v = r₃ ∨ v = r₄) → u ≠ v → 2 * t ≤ ‖u - v‖ := by
    intro u v hu hv huv
    have h4t : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact (huv rfl).elim
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₁, r₂]; linarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₁, r₃]; linarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [complex_norm_sq_eq]; simp [r₁, r₄]; nlinarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₁, r₂]; linarith
    · exact (huv rfl).elim
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [complex_norm_sq_eq]; simp [r₂, r₃]; nlinarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₂, r₄]; linarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₁, r₃]; linarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [complex_norm_sq_eq]; simp [r₂, r₃]; nlinarith
    · exact (huv rfl).elim
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₃, r₄]; linarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [complex_norm_sq_eq]; simp [r₁, r₄]; nlinarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₂, r₄]; linarith
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4t, complex_norm_sq_eq]; simp [r₃, r₄]; linarith
    · exact (huv rfl).elim
  have hsep_val : sep fC = 2 * t := by
    rw [sep_def]
    have hr1 : fC.IsRoot r₁ := (hroot_iff r₁).mpr (Or.inl rfl)
    have hr2 : fC.IsRoot r₂ := (hroot_iff r₂).mpr (Or.inr (Or.inl rfl))
    have hcard2 : 2 ≤ (fC.rootSet ℂ).ncard := by
      have : Finite (fC.rootSet ℂ) := (fC.rootSet ℂ).toFinite
      by_contra hlt
      have hsub := Set.ncard_le_one_iff_subsingleton.mp (by omega : (fC.rootSet ℂ).ncard ≤ 1)
      exact hne12 (hsub (mem_rootSet.mpr ⟨hfC_ne, hr1⟩) (mem_rootSet.mpr ⟨hfC_ne, hr2⟩))
    refine le_antisymm ?_ ?_
    · refine (rootSeparation_le_norm_sub hfC_ne hr1 hr2 hne12).trans_eq ?_
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [complex_norm_sq_eq]; simp [r₁, r₂]; ring
    · rw [le_rootSeparation_iff hcard2]
      exact fun u v hu hv huv ↦ hd_eq u v ((hroot_iff u).mp hu) ((hroot_iff v).mp hv) huv
  have hM_val : mahlerMeasure fC = 4 * t ^ 4 := by
    have hr2_star : r₂ = star r₁ := by apply Complex.ext <;> simp [r₁, r₂]
    have hr4_star : r₄ = star r₃ := by apply Complex.ext <;> simp [r₃, r₄]
    have h2t2_ge : 1 ≤ 2 * t ^ 2 := by
      have h1 : 1 ≤ t * Real.sqrt 2 := (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp ht
      have hsq : 1 ^ 2 ≤ (t * Real.sqrt 2) ^ 2 := by gcongr
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith
    rw [mahlerMeasure_def, hfac, mul_assoc ((X - C r₁) * (X - C r₂)), mahlerMeasure_mul,
      hr2_star, hr4_star, ← mahlerMeasure_def, mahlerMeasure_linear_conj_pair r₁,
      ← mahlerMeasure_def, mahlerMeasure_linear_conj_pair r₃]
    have h1_eq : r₁.re ^ 2 + r₁.im ^ 2 = 2 * t ^ 2 := by simp [r₁]; ring
    have h3_eq : r₃.re ^ 2 + r₃.im ^ 2 = 2 * t ^ 2 := by simp [r₃]; ring
    rw [h1_eq, h3_eq, max_eq_right h2t2_ge]
    ring
  refine ⟨hfR_monic, hfR_sep, hfR_deg, hsig, hrootR, hsep_val, hM_val, ?_⟩
  rw [hsep_val, hM_val]
  have h4t4 : 4 * t ^ 4 = (t * Real.sqrt 2) ^ 4 := by
    rw [mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  rw [h4t4, ← Real.rpow_natCast (t * Real.sqrt 2) 4, ← Real.rpow_mul (by positivity)]
  norm_num
  calc 2 * t = t * Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
    _ = Real.sqrt 2 * (t * Real.sqrt 2) := by ring

/-! ### Theorem 1.3 (`\label{thm:improvedConstant}`): Signature-dependent optimal constants -/

/-- Numerator sequence for `C_{t,0}` in Theorem 1.3 (`\label{thm:improvedConstant}`):
`2 * t` for `t ≤ 3` (where Theorem 1.2 gives `C_{t,0} = 2`), and `C_real t` for `t ≥ 4`. -/
def improvedConstantCoeff (t : ℕ) : ℝ :=
  if t ≤ 3 then 2 * (t : ℝ) else C_real t

/-- Signature-dependent constant `C_{t,s}` from Theorem 1.3 (`\label{thm:improvedConstant}`). -/
def improvedConstant (t s : ℕ) : ℝ :=
  if s = 0 then improvedConstantCoeff t / (t : ℝ)
  else if t = 1 ∧ s = 1 then Real.sqrt 3
  else if t = 0 ∧ s = 2 then Real.sqrt 2
  else 0

@[simp]
theorem improvedConstant_one_one : improvedConstant 1 1 = Real.sqrt 3 := by
  simp [improvedConstant]

@[simp]
theorem improvedConstant_zero_two : improvedConstant 0 2 = Real.sqrt 2 := by
  simp [improvedConstant]

/-- Asymptotic behavior `C_{t,0} = (2 e + o(1)) / t` as `t → ∞` in Theorem 1.3. -/
theorem tendsto_mul_improvedConstant_zero :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * improvedConstant t 0) atTop (𝓝 (2 * Real.exp 1)) := by
  refine tendsto_C_real.congr' ((eventually_ge_atTop 4).mono fun t ht ↦ ?_)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hnot : ¬ t ≤ 3 := by omega
  simp only [improvedConstant, ↓reduceIte, improvedConstantCoeff, hnot]
  rw [mul_div_cancel₀ _ ht_pos.ne']

/-- **Theorem 1.3 (`\label{thm:improvedConstant}`)**:
Suppose `f(x) ∈ ℝ[x]` is monic and separable of degree `n ≥ 2` and signature `(t, s)` where
`s = 0`, or `(t, s) = (1, 1)`, or `(t, s) = (0, 2)`. Then
`sep(f) ≤ C_{t,s} * M(f) ^ (1 / (n - δ))`, where `δ = 1` if `t ≠ 0` and `0` otherwise. -/
theorem improvedConstant_bound {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) {t s : ℕ} (hsig : HasSignature f t s)
    (hcase : s = 0 ∨ (t = 1 ∧ s = 1) ∨ (t = 0 ∧ s = 2)) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      improvedConstant t s *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^
          (1 / ((f.natDegree : ℝ) - (if t ≠ 0 then 1 else 0))) := by
  set fC := f.map (algebraMap ℝ ℂ)
  have hdeg_eq : f.natDegree = t + 2 * s := HasSignature.natDegree_eq hsig hsep
  rcases hcase with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hnt : f.natDegree = t := by omega
    have ht_ne : t ≠ 0 := by omega
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    simp only [improvedConstant, ↓reduceIte, ne_eq, ht_ne, not_false_eq_true]
    by_cases ht3 : t ≤ 3
    · simp only [improvedConstantCoeff, ht3, ↓reduceIte,
        mul_div_cancel_right₀ _ ht_pos.ne']
      have hdegC : fC.natDegree = f.natDegree :=
        natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective f
      have hopt := optimalExponent_complex (hf.map (algebraMap ℝ ℂ)) hsep.map (hdegC.symm ▸ hn)
      rw [hdegC] at hopt
      exact hopt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (mahlerMeasure_nonneg _) _))
    · simp only [improvedConstantCoeff, ht3, ↓reduceIte]
      have hsig' : HasSignature f f.natDegree 0 := by simpa [hnt] using hsig
      simpa [hnt] using totallyRealSeparation_explicit_asymp hf hsep (by omega) hsig'
  · have hdeg3 : f.natDegree = 3 := by omega
    have hsqrt_eq :
        mahlerMeasure fC ^ ((1 : ℝ) / ((f.natDegree : ℝ) - (if (1 : ℕ) ≠ 0 then 1 else 0))) =
          Real.sqrt (mahlerMeasure fC) := by
      rw [hdeg3]
      norm_num [Real.sqrt_eq_rpow]
    rw [improvedConstant_one_one, hsqrt_eq,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact cubicSeparation_of_sig_one_one hf hsep hdeg3 hsig
  · have hdeg4 : f.natDegree = 4 := by omega
    have hexp_eq : (1 : ℝ) / ((f.natDegree : ℝ) - (if (0 : ℕ) ≠ 0 then 1 else 0)) = 1 / 4 := by
      rw [hdeg4]; norm_num
    rw [improvedConstant_zero_two, hexp_eq]
    exact quarticSig02Separation_of_sig_zero_two hf hsep hdeg4 hsig

/-- Uniform totally real version of Theorem 1.3 for all signatures `(t, 0)` with `t ≥ 2`:
`sep(f) ≤ (6.33 / t) * M(f) ^ (1 / (n - 1))`. -/
theorem improvedConstant_uniform_totallyReal {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    {t : ℕ} (ht : 2 ≤ t) (hsig : HasSignature f t 0) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      (6.33 / (t : ℝ)) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / ((f.natDegree : ℝ) - 1)) := by
  set fC := f.map (algebraMap ℝ ℂ)
  have hdeg_eq : f.natDegree = t := by
    have := HasSignature.natDegree_eq hsig hsep
    omega
  by_cases ht3 : t ≤ 3
  · have hdegC : fC.natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective f
    have hopt := optimalExponent_complex (hf.map (algebraMap ℝ ℂ)) hsep.map
      (by omega : 2 ≤ fC.natDegree)
    rw [hdegC] at hopt
    have h2_le : (2 : ℝ) ≤ 6.33 / (t : ℝ) := by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have ht_le : (t : ℝ) ≤ 3 := Nat.cast_le.mpr ht3
      rw [le_div_iff₀ ht_pos]
      linarith
    exact hopt.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans h2_le)
      (Real.rpow_nonneg (mahlerMeasure_nonneg _) _))
  · have hsig' : HasSignature f f.natDegree 0 := by simpa [hdeg_eq] using hsig
    simpa [hdeg_eq] using totallyRealSeparation_const hf hsep (by omega) hsig'

/-! ### Joint intended-domain non-vacuity checks -/

private lemma monic_X_cube_sub_X_sub_one : (X ^ 3 - X - 1 : ℤ[X]).Monic := by
  have h1 : (X ^ 3 - X : ℤ[X]).Monic := by
    simpa using (monic_X_pow 3).sub_of_left (degree_lt_degree (by simp))
  have hdeg2 : (1 : ℤ[X]).degree < (X ^ 3 - X : ℤ[X]).degree := by
    refine degree_lt_degree ?_
    have : (X ^ 3 - X : ℤ[X]).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    rw [this]; simp
  simpa [sub_eq_add_neg] using h1.sub_of_left hdeg2

private lemma irreducible_X_cube_sub_X_sub_one : Irreducible (X ^ 3 - X - 1 : ℤ[X]) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    monic_X_cube_sub_X_sub_one.isPrimitive]
  let pQ : ℚ[X] := (X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℚ)
  have hpQ_eq : pQ = X ^ 3 - X - 1 := by simp [pQ]
  have hpQ_deg : pQ.natDegree = 3 := by
    rw [hpQ_eq]
    have h1 : (X ^ 3 - X : ℚ[X]).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact h1
    · rw [h1]; simp
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hpQ_deg]; decide) ?_
  intro q hq
  change pQ.IsRoot q at hq
  rw [hpQ_eq, IsRoot.def, eval_sub, eval_sub, eval_pow, eval_X, eval_one] at hq
  have hq_rat : (q.num : ℚ) = q * (q.den : ℚ) := by
    calc (q.num : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) :=
          (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.pos.ne')).symm
      _ = q * (q.den : ℚ) := by rw [Rat.num_div_den q]
  have hcast : ((q.num ^ 3 - q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast
    calc (q.num : ℚ) ^ 3 - (q.num : ℚ) * (q.den : ℚ) ^ 2 - (q.den : ℚ) ^ 3
        = (q * (q.den : ℚ)) ^ 3 - (q * (q.den : ℚ)) * (q.den : ℚ) ^ 2 - (q.den : ℚ) ^ 3 := by
          rw [hq_rat]
      _ = (q ^ 3 - q - 1) * (q.den : ℚ) ^ 3 := by ring
      _ = 0 := by rw [hq, zero_mul]
  have hint : q.num ^ 3 - q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3 = 0 :=
    Int.cast_injective hcast
  have hnum_even : 2 ∣ q.num.natAbs := by
    rcases Int.even_or_odd q.num with ⟨k, hk⟩ | ⟨k, hk⟩
    · omega
    · exfalso
      rcases Nat.even_or_odd q.den with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdenZ : (q.den : ℤ) = 2 * (m : ℤ) := by omega
        rw [hk, hdenZ] at hint
        ring_nf at hint
        omega
      · have hdenZ : (q.den : ℤ) = 2 * (m : ℤ) + 1 := by omega
        rw [hk, hdenZ] at hint
        ring_nf at hint
        omega
  have hden_even : 2 ∣ q.den := by
    rcases Nat.even_or_odd q.den with ⟨m, hm⟩ | ⟨m, hm⟩
    · omega
    · exfalso
      have hdenZ : (q.den : ℤ) = 2 * (m : ℤ) + 1 := by omega
      rcases Int.even_or_odd q.num with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, hdenZ] at hint
        ring_nf at hint
        omega
      · rw [hk, hdenZ] at hint
        ring_nf at hint
        omega
  have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hnum_even hden_even
  rw [q.reduced] at hdvd_gcd
  omega

/-- Joint non-vacuity check on genuine non-degenerate polynomials across all main theorems:
signatures `(1, 1)` (`X^3 - 1`), `(0, 2)` (`X^4 + 4`), `(4, 0)` (`totallyRealSharpPoly 2 4`),
and an irreducible noncyclotomic integer polynomial (`X^3 - X - 1 : ℤ[X]`). -/
theorem intendedDomain_nonvacuity :
    (∃ f : ℝ[X], f.Monic ∧ f.Separable ∧ f.natDegree = 3 ∧ HasSignature f 1 1) ∧
    (∃ f : ℝ[X], f.Monic ∧ f.Separable ∧ f.natDegree = 4 ∧ HasSignature f 0 2) ∧
    (∃ f : ℝ[X], f.Monic ∧ f.Separable ∧ f.natDegree = 4 ∧ HasSignature f 4 0) ∧
    (∃ p : ℤ[X], p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree ∧
      (p.map (Int.castRingHom ℂ)).Separable ∧ ∀ m : ℕ, p ≠ cyclotomic m ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hm, hs, hd, hsig, -⟩ := cubicSeparation_optimal_witness
    exact ⟨X ^ 3 - 1, hm, hs, hd, hsig⟩
  · obtain ⟨hm, hs, hd, hsig, -⟩ := quarticSig02Separation_sharp (t := 1)
      (by have : 1 ≤ Real.sqrt 2 := by
            nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr this)
    exact ⟨quarticSig02SharpPoly 1, hm, hs, hd, hsig⟩
  · obtain ⟨hfor, -⟩ := totallyRealSeparation_asymp_sharp (r := 2) (by norm_num)
    obtain ⟨hm, hs, hd, hsig, -⟩ := hfor 4 le_rfl
    exact ⟨totallyRealSharpPoly 2 4, hm, hs, hd, hsig⟩
  · let p : ℤ[X] := X ^ 3 - X - 1
    have hp_deg : p.natDegree = 3 := by
      dsimp [p]
      have h1 : (X ^ 3 - X : ℤ[X]).natDegree = 3 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact h1
      · rw [h1]; simp
    have hp_irr : Irreducible p := irreducible_X_cube_sub_X_sub_one
    have hp_sep : (p.map (Int.castRingHom ℂ)).Separable := by
      have hirrQ : Irreducible (p.map (Int.castRingHom ℚ)) :=
        (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
          monic_X_cube_sub_X_sub_one.isPrimitive).mp hp_irr
      have hmap : p.map (Int.castRingHom ℂ) = (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]; congr 1
      exact hmap ▸ hirrQ.separable.map
    refine ⟨p, monic_X_cube_sub_X_sub_one, hp_irr, by omega, hp_sep, fun m hcon ↦ ?_⟩
    have hdeg_eq := congrArg Polynomial.natDegree hcon
    rw [hp_deg, Polynomial.natDegree_cyclotomic] at hdeg_eq
    rcases lt_trichotomy m 2 with hm | rfl | hm
    · interval_cases m <;> simp at hdeg_eq
    · simp at hdeg_eq
    · obtain ⟨k, hk⟩ := Nat.totient_even hm
      omega

end Papers.arxiv_2410_01126

end
