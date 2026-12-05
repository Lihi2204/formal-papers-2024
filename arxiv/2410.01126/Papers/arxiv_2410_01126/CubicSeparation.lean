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

public import Papers.arxiv_2410_01126.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Cubic Root Separation Bound (`\label{cubicSeparationProp}`)

Formalization of Proposition 3.2 in `arXiv:2410.01126v1` (Knapp and Yip, *Upper Bounds on
Polynomial Root Separation*): if `f(x) ∈ ℝ[x]` is monic and separable of degree `3` with a single
real root (signature `(1, 1)`), then `sep(f) ≤ √(3 * M(f))`, and `X^3 - 1` achieves equality.

## Main declarations

* `Papers.«arxiv-2410.01126».cubicSeparation_of_sig_one_one`
* `Papers.«arxiv-2410.01126».cubicSeparation_of_one_real_root`
* `Papers.«arxiv-2410.01126».cubicSeparation_optimal_witness`

## Source correspondence

* `upper_bounds_on_polynomial_root_separation.tex`
  (`arXiv:2410.01126v1`):
  - Proposition 3.2 (`\label{cubicSeparationProp}`, lines 233-235, proof lines 321-351):
    `cubicSeparation_of_sig_one_one`, `cubicSeparation_of_one_real_root`,
    `cubicSeparation_optimal_witness`.
-/

public section

noncomputable section

open Polynomial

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

private lemma separable_prod_three {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((X - C a) * (X - C b) * (X - C c)).Separable :=
  (separable_X_sub_C.mul separable_X_sub_C (isCoprime_X_sub_C_ne hab)).mul separable_X_sub_C
    ((isCoprime_X_sub_C_ne hac).mul_left (isCoprime_X_sub_C_ne hbc))

private lemma norm_sub_conj_eq {z : ℂ} (hz : 0 ≤ z.im) : ‖z - star z‖ = 2 * z.im := by
  have heq : z - star z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

private lemma norm_ofReal_sub_eq (α : ℝ) (z : ℂ) :
    ‖(α : ℂ) - z‖ = Real.sqrt ((α - z.re) ^ 2 + z.im ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), complex_norm_sq_eq]
  simp

private lemma eval_map_ofReal_iff_isRoot {f : ℝ[X]} (x : ℝ) :
    (f.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) ↔ f.IsRoot x := by
  simpa [Complex.coe_algebraMap] using
    (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective (x := x) (p := f))

private lemma cubic_qt_large_norm {x y : ℝ} (hy : 0 < y) (hcone : 3 * x ^ 2 < y ^ 2)
    (hy_gt : -x * Real.sqrt 3 < y) (hR : 1 ≤ x ^ 2 + y ^ 2) :
    4 * y ^ 2 ≤ 3 * (Real.sqrt 3 * y + x) * (x ^ 2 + y ^ 2) := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let t : ℝ := Real.sqrt 3 * y + x
  let s : ℝ := y / Real.sqrt 3
  have hs_pos : 0 < s := div_pos hy hsqrt3_pos
  have hy_s : y = Real.sqrt 3 * s := (mul_div_cancel₀ y hsqrt3_pos.ne').symm
  have hx_s : x = t - 3 * s := by
    have : Real.sqrt 3 * y = 3 * s := by
      rw [hy_s, ← mul_assoc, ← sq, hsqrt3_sq]
    dsimp [t]; linarith
  have h2s : 1 < 2 * s := by
    have hsq : 1 < (2 * s) ^ 2 := by
      have h3s : 12 * s ^ 2 = 4 * y ^ 2 := by
        rw [hy_s]; ring_nf; rw [hsqrt3_sq]; ring
      nlinarith
    nlinarith
  have hts : 2 * s < t := by
    have hmul : 0 < Real.sqrt 3 * (t - 2 * s) := by
      calc Real.sqrt 3 * (t - 2 * s)
          = Real.sqrt 3 * t - 2 * y := by rw [hy_s]; ring_nf
        _ = Real.sqrt 3 ^ 2 * y + Real.sqrt 3 * x - 2 * y := by dsimp [t]; ring
        _ = y + x * Real.sqrt 3 := by rw [hsqrt3_sq]; ring
        _ > 0 := by linarith
    linarith [pos_of_mul_pos_right hmul hsqrt3_pos.le]
  have hid : 3 * t * (x ^ 2 + y ^ 2) - 4 * y ^ 2 =
      3 * (t - 2 * s) ^ 3 + 12 * s ^ 2 * (2 * s - 1) := by
    rw [hx_s, hy_s]
    ring_nf
    rw [hsqrt3_sq]
    ring
  have hpos1 : 0 < 3 * (t - 2 * s) ^ 3 := by positivity
  have hpos2 : 0 < 12 * s ^ 2 * (2 * s - 1) := by
    have : 0 < 2 * s - 1 := by linarith
    positivity
  change 4 * y ^ 2 ≤ 3 * t * (x ^ 2 + y ^ 2)
  linarith

private lemma cubic_qt_small_norm {x y : ℝ} (hx : x ≤ 0) (hy : 0 < y)
    (ht1 : 1 < Real.sqrt 3 * y + x) (hR : x ^ 2 + y ^ 2 < 1) :
    4 * y ^ 2 ≤ 3 * (Real.sqrt 3 * y + x) := by
  let t : ℝ := Real.sqrt 3 * y + x
  change 4 * y ^ 2 ≤ 3 * t
  rcases le_or_gt (4 * y ^ 2) 3 with hy3 | hy3
  · linarith
  · have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hy1 : y < 1 := by nlinarith
    have h1my : 0 ≤ 1 - y ^ 2 := by nlinarith
    have hx_ub : -x ≤ Real.sqrt (1 - y ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have h3s3 : 4 < 3 * Real.sqrt 3 := by
      have hsq : 4 ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
        calc 4 ^ 2 = 16 := by norm_num
          _ < 9 * Real.sqrt 3 ^ 2 := by rw [hsqrt3_sq]; norm_num
          _ = (3 * Real.sqrt 3) ^ 2 := by ring
      nlinarith
    have hrhs_nn : 0 ≤ 3 * Real.sqrt 3 * y - 4 * y ^ 2 := by
      have : 0 < 3 * Real.sqrt 3 - 4 * y := by linarith
      have : 0 < y * (3 * Real.sqrt 3 - 4 * y) := mul_pos hy this
      linarith
    let u : ℝ := y - Real.sqrt 3 / 2
    have hu_pos : 0 < u := by
      have hsq : Real.sqrt 3 ^ 2 < (2 * y) ^ 2 := by rw [hsqrt3_sq]; linarith
      have : Real.sqrt 3 < 2 * y := by nlinarith
      dsimp [u]; linarith
    have hid : (3 * Real.sqrt 3 * y - 4 * y ^ 2) ^ 2 - (3 * Real.sqrt (1 - y ^ 2)) ^ 2 =
        2 * u * (3 * Real.sqrt 3 + 4 * Real.sqrt 3 * u ^ 2 + 8 * u ^ 3) := by
      rw [mul_pow, Real.sq_sqrt h1my, show y = u + Real.sqrt 3 / 2 by dsimp [u]; ring]
      ring_nf
      rw [hsqrt3_sq, show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring,
        show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsqrt3_sq]
      ring
    have hdiff_pos : 0 <
        (3 * Real.sqrt 3 * y - 4 * y ^ 2) ^ 2 - (3 * Real.sqrt (1 - y ^ 2)) ^ 2 := by
      rw [hid]; positivity
    have hsqrt_le : 3 * Real.sqrt (1 - y ^ 2) ≤ 3 * Real.sqrt 3 * y - 4 * y ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - y ^ 2)]
    have ht_ge : 3 * Real.sqrt 3 * y - 3 * Real.sqrt (1 - y ^ 2) ≤ 3 * t := by
      dsimp [t]; linarith
    linarith

private lemma cubic_sep_le_sqrt_three_mahler (α x y : ℝ) (hy : 0 < y) :
    min (2 * y) (Real.sqrt ((α - x) ^ 2 + y ^ 2)) ≤
      Real.sqrt (3 * (max 1 |α| * max 1 (x ^ 2 + y ^ 2))) := by
  wlog hα : 0 ≤ α generalizing α x
  · have h := this (-α) (-x) (by linarith)
    rw [abs_neg, show (-α - -x) ^ 2 = (α - x) ^ 2 by ring, show (-x) ^ 2 = x ^ 2 by ring] at h
    exact h
  wlog hx : x ≤ 0 generalizing x
  · have h := this (-x) (by linarith)
    have hle : (α - x) ^ 2 + y ^ 2 ≤ (α - -x) ^ 2 + y ^ 2 := by nlinarith
    have hmin : min (2 * y) (Real.sqrt ((α - x) ^ 2 + y ^ 2)) ≤
        min (2 * y) (Real.sqrt ((α - -x) ^ 2 + y ^ 2)) :=
      min_le_min_left _ (Real.sqrt_le_sqrt hle)
    rw [show (-x) ^ 2 = x ^ 2 by ring] at h
    exact hmin.trans h
  by_cases hcone : y ^ 2 ≤ 3 * x ^ 2
  · have hM1 : 1 ≤ max 1 |α| := le_max_left 1 |α|
    have hM2 : x ^ 2 + y ^ 2 ≤ max 1 (x ^ 2 + y ^ 2) := le_max_right 1 _
    have hM2_nn : 0 ≤ max 1 (x ^ 2 + y ^ 2) := le_trans (by positivity) hM2
    have hsq : (2 * y) ^ 2 ≤ 3 * (max 1 |α| * max 1 (x ^ 2 + y ^ 2)) := by
      calc (2 * y) ^ 2 = 4 * y ^ 2 := by ring
        _ ≤ 3 * (x ^ 2 + y ^ 2) := by linarith
        _ ≤ 3 * (1 * max 1 (x ^ 2 + y ^ 2)) := by linarith
        _ ≤ 3 * (max 1 |α| * max 1 (x ^ 2 + y ^ 2)) := by gcongr
    exact (min_le_left _ _).trans (Real.le_sqrt_of_sq_le hsq)
  push Not at hcone
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy_gt : -x * Real.sqrt 3 < y := by
    have hsq : (-x * Real.sqrt 3) ^ 2 < y ^ 2 := by
      calc (-x * Real.sqrt 3) ^ 2 = x ^ 2 * Real.sqrt 3 ^ 2 := by ring
        _ = 3 * x ^ 2 := by rw [hsqrt3_sq]; ring
        _ < y ^ 2 := hcone
    nlinarith [mul_nonneg (neg_nonneg.mpr hx) hsqrt3_pos.le]
  let t : ℝ := Real.sqrt 3 * y + x
  have ht_pos : 0 < t := by
    have hmul : 0 < Real.sqrt 3 * t := by
      calc Real.sqrt 3 * t = Real.sqrt 3 ^ 2 * y + Real.sqrt 3 * x := by dsimp [t]; ring
        _ = 3 * y + Real.sqrt 3 * x := by rw [hsqrt3_sq]
        _ > 3 * (-x * Real.sqrt 3) + Real.sqrt 3 * x := by linarith
        _ = 2 * ((-x) * Real.sqrt 3) := by ring
        _ ≥ 0 := mul_nonneg (by norm_num) (mul_nonneg (neg_nonneg.mpr hx) hsqrt3_pos.le)
    exact pos_of_mul_pos_right hmul hsqrt3_pos.le
  have h_at_one : (1 - x) ^ 2 + y ^ 2 ≤ 3 * max 1 (x ^ 2 + y ^ 2) := by
    rcases le_total 1 (x ^ 2 + y ^ 2) with hR | hR
    · rw [max_eq_right hR]
      rcases le_or_gt (-1 / 2) x with hx_half | hx_half
      · linarith
      · have hquad : 0 < (2 * x + 1) * (4 * x - 1) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        nlinarith
    · rw [max_eq_left hR]
      have hx_half : -1 / 2 < x := by nlinarith
      linarith
  have h_core : ∀ a : ℝ, 0 ≤ a → a ≤ t →
      (a - x) ^ 2 + y ^ 2 ≤ 3 * (max 1 |a| * max 1 (x ^ 2 + y ^ 2)) := by
    intro a ha0 hat
    rw [abs_of_nonneg ha0]
    rcases le_or_gt a 1 with ha1 | ha1
    · rw [max_eq_left ha1, one_mul]
      have hsq : (a - x) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
      linarith
    · rw [max_eq_right ha1.le]
      have ht1 : 1 < t := ha1.trans_le hat
      let M : ℝ := max 1 (x ^ 2 + y ^ 2)
      let q : ℝ → ℝ := fun z ↦ 3 * z * M - ((z - x) ^ 2 + y ^ 2)
      have hq1 : 0 ≤ q 1 := by dsimp [q]; linarith
      have h_interp : (t - 1) * q a =
          (t - a) * q 1 + (a - 1) * q t + (t - 1) * (a - 1) * (t - a) := by
        dsimp [q]; ring
      have htx_eq : (t - x) ^ 2 + y ^ 2 = 4 * y ^ 2 := by
        calc (t - x) ^ 2 + y ^ 2 = (Real.sqrt 3 * y) ^ 2 + y ^ 2 := by dsimp [t]; ring
          _ = Real.sqrt 3 ^ 2 * y ^ 2 + y ^ 2 := by ring
          _ = 4 * y ^ 2 := by rw [hsqrt3_sq]; ring
      have hqt : 0 ≤ q t := by
        dsimp [q, M]
        rw [htx_eq]
        rcases le_or_gt 1 (x ^ 2 + y ^ 2) with hR | hR
        · rw [max_eq_right hR]
          have := cubic_qt_large_norm hy hcone hy_gt hR
          dsimp [t]; linarith
        · rw [max_eq_left hR.le]
          have := cubic_qt_small_norm hx hy ht1 hR
          dsimp [t]; linarith
      have hprod_nn : 0 ≤ (t - 1) * q a := by
        have h1 : 0 ≤ (t - a) * q 1 := mul_nonneg (by linarith) hq1
        have h2 : 0 ≤ (a - 1) * q t := mul_nonneg (by linarith) hqt
        have h3 : 0 ≤ (t - 1) * (a - 1) * (t - a) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      have hqa : 0 ≤ q a := nonneg_of_mul_nonneg_right hprod_nn (by linarith)
      dsimp [q, M] at hqa
      linarith
  rcases le_or_gt α t with hat | hta
  · exact (min_le_right _ _).trans (Real.sqrt_le_sqrt (h_core α hα hat))
  · have ht_eq : (t - x) ^ 2 + y ^ 2 = 4 * y ^ 2 := by
      calc (t - x) ^ 2 + y ^ 2 = (Real.sqrt 3 * y) ^ 2 + y ^ 2 := by dsimp [t]; ring
        _ = Real.sqrt 3 ^ 2 * y ^ 2 + y ^ 2 := by ring
        _ = 4 * y ^ 2 := by rw [hsqrt3_sq]; ring
    have ht_core := h_core t ht_pos.le le_rfl
    rw [ht_eq] at ht_core
    have habs_le : |t| ≤ |α| := by
      rw [abs_of_pos ht_pos, abs_of_nonneg hα]; exact hta.le
    have hM2_nn : 0 ≤ max 1 (x ^ 2 + y ^ 2) := le_trans zero_le_one (le_max_left 1 _)
    have hsq : (2 * y) ^ 2 ≤ 3 * (max 1 |α| * max 1 (x ^ 2 + y ^ 2)) := by
      calc (2 * y) ^ 2 = 4 * y ^ 2 := by ring
        _ ≤ 3 * (max 1 |t| * max 1 (x ^ 2 + y ^ 2)) := ht_core
        _ ≤ 3 * (max 1 |α| * max 1 (x ^ 2 + y ^ 2)) := by gcongr
    exact (min_le_left _ _).trans (Real.le_sqrt_of_sq_le hsq)

/-- **Proposition 3.2 (`\label{cubicSeparationProp}`, signature `(1, 1)`)**:
Let `f(x) ∈ ℝ[x]` be monic and separable of degree `3` with signature `(1, 1)`. Then
`sep(f) ≤ √(3 * M(f))`. -/
theorem cubicSeparation_of_sig_one_one {f : ℝ[X]} (hf : f.Monic) (_hsep : f.Separable)
    (hdeg : f.natDegree = 3) (hsig : HasSignature f 1 1) :
    sep (f.map (algebraMap ℝ ℂ)) ≤ Real.sqrt (3 * mahlerMeasure (f.map (algebraMap ℝ ℂ))) := by
  obtain ⟨α, β, hβ_im, hfac⟩ := HasSignature.exists_roots_of_sig_one_one hf hdeg hsig
  set fC := f.map (algebraMap ℝ ℂ)
  have hfC_ne : fC ≠ 0 := (hf.map (algebraMap ℝ ℂ)).ne_zero
  have hrα : fC.IsRoot (α : ℂ) := by rw [hfac]; simp
  have hrβ : fC.IsRoot β := by rw [hfac]; simp
  have hrβs : fC.IsRoot (star β) := by rw [hfac]; simp
  have hne1 : (α : ℂ) ≠ β := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne2 : β ≠ star β := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hsep_le1 : sep fC ≤ 2 * β.im := by
    rw [sep_def, ← norm_sub_conj_eq hβ_im.le]
    exact rootSeparation_le_norm_sub hfC_ne hrβ hrβs hne2
  have hsep_le2 : sep fC ≤ Real.sqrt ((α - β.re) ^ 2 + β.im ^ 2) := by
    rw [sep_def, ← norm_ofReal_sub_eq α β]
    exact rootSeparation_le_norm_sub hfC_ne hrα hrβ hne1
  have hM_eq : mahlerMeasure fC = max 1 |α| * max 1 (β.re ^ 2 + β.im ^ 2) := by
    rw [mahlerMeasure_def, hfac, mul_assoc, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
      ← mahlerMeasure_def, mahlerMeasure_linear_conj_pair β]
    simp
  rw [hM_eq]
  exact (le_min hsep_le1 hsep_le2).trans (cubic_sep_le_sqrt_three_mahler α β.re β.im hβ_im)

/-- **Proposition 3.2 (`\label{cubicSeparationProp}`, one real root)**:
Let `f(x) ∈ ℝ[x]` be monic and separable of degree `3` with `(f.rootSet ℝ).ncard = 1`. Then
`sep(f) ≤ √(3 * M(f))`. -/
theorem cubicSeparation_of_one_real_root {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hdeg : f.natDegree = 3) (hreal : (f.rootSet ℝ).ncard = 1) :
    sep (f.map (algebraMap ℝ ℂ)) ≤ Real.sqrt (3 * mahlerMeasure (f.map (algebraMap ℝ ℂ))) := by
  set s := {z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ | 0 < z.im}.ncard
  have hdeg_eq := HasSignature.natDegree_eq (f := f) (t := 1) (s := s)
    ((hasSignature_iff f 1 s).mpr ⟨hf.ne_zero, hreal, rfl⟩) hsep
  have hs1 : s = 1 := by omega
  exact cubicSeparation_of_sig_one_one hf hsep hdeg
    ((hasSignature_iff f 1 1).mpr ⟨hf.ne_zero, hreal, hs1⟩)

/-- **Proposition 3.2 optimality witness (`x^3 - 1`)**:
`f(X) = X^3 - 1 ∈ ℝ[X]` is monic and separable of degree `3` with signature `(1, 1)` and satisfies
`sep(f) = √3`, `M(f) = 1`, and `sep(f) = √(3 * M(f))`. -/
theorem cubicSeparation_optimal_witness :
    let fR : ℝ[X] := X ^ 3 - 1
    let fC : ℂ[X] := fR.map (algebraMap ℝ ℂ)
    fR.Monic ∧ fR.Separable ∧ fR.natDegree = 3 ∧ HasSignature fR 1 1 ∧
      (fR.rootSet ℝ).ncard = 1 ∧ sep fC = Real.sqrt 3 ∧ mahlerMeasure fC = 1 ∧
      sep fC = Real.sqrt (3 * mahlerMeasure fC) := by
  intro fR fC
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hω_im : 0 < ω.im := by dsimp [ω]; positivity
  have hfac : fC = (X - C (1 : ℂ)) * (X - C ω) * (X - C (star ω)) := by
    have hmap : fC = X ^ 3 - 1 := by simp [fC, fR]
    have hquad : (X - C ω) * (X - C (star ω)) = X ^ 2 + X + 1 := by
      have hsum : C ω + C (star ω) = (-1 : ℂ[X]) := by
        rw [← map_add]
        have : ω + star ω = -1 := by
          apply Complex.ext
          · simp [ω]
          · simp [ω]
        rw [this, map_neg, map_one]
      have hmul : C ω * C (star ω) = (1 : ℂ[X]) := by
        rw [← map_mul]
        have : ω * star ω = 1 := by
          apply Complex.ext
          · simp [ω]; ring_nf; rw [hsqrt3_sq]; norm_num
          · simp [ω]; ring
        rw [this, map_one]
      calc (X - C ω) * (X - C (star ω))
          = X ^ 2 - (C ω + C (star ω)) * X + C ω * C (star ω) := by ring
        _ = X ^ 2 + X + 1 := by rw [hsum, hmul]; ring
    rw [hmap, mul_assoc, hquad, map_one]
    ring
  have hroot_iff : ∀ z : ℂ, fC.IsRoot z ↔ z = 1 ∨ z = ω ∨ z = star ω := fun z ↦ by
    rw [hfac, IsRoot.def, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X, eval_C]
    simp [mul_eq_zero, sub_eq_zero, or_assoc]
  have hfR_monic : fR.Monic := monic_X_pow_sub_C 1 (by decide)
  have hfR_deg : fR.natDegree = 3 := by
    dsimp [fR]
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hne1 : (1 : ℂ) ≠ ω := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne2 : (1 : ℂ) ≠ star ω := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne3 : ω ≠ star ω := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hfC_sep : fC.Separable := by
    rw [hfac]; exact separable_prod_three hne1 hne2 hne3
  have hfR_sep : fR.Separable := (separable_map (algebraMap ℝ ℂ)).mp hfC_sep
  have hfR_ne : fR ≠ 0 := hfR_monic.ne_zero
  have hfC_ne : fC ≠ 0 := (hfR_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hrootR : fR.rootSet ℝ = {1} := by
    ext x
    rw [mem_rootSet_of_ne hfR_ne, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hx' : fR.IsRoot x := by simpa [IsRoot, aeval_def] using hx
      rcases (hroot_iff (x : ℂ)).mp ((eval_map_ofReal_iff_isRoot x).mpr hx') with h | h | h
      · exact Complex.ofReal_injective h
      · have := congrArg Complex.im h; simp at this; linarith
      · have := congrArg Complex.im h; simp at this; linarith
    · rintro rfl; simp [fR]
  have hcardR : (fR.rootSet ℝ).ncard = 1 := by rw [hrootR, Set.ncard_singleton]
  have hZpos : {z ∈ fC.rootSet ℂ | 0 < z.im} = {ω} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_rootSet_of_ne hfC_ne, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, him⟩
      have hz' : fC.IsRoot z := by simpa [IsRoot, aeval_def] using hz
      rcases (hroot_iff z).mp hz' with rfl | rfl | rfl
      · simp at him
      · rfl
      · simp at him; linarith
    · rintro rfl
      exact ⟨by simpa [IsRoot, aeval_def] using (hroot_iff ω).mpr (Or.inr (Or.inl rfl)), hω_im⟩
  have hsig : HasSignature fR 1 1 :=
    (hasSignature_iff fR 1 1).mpr
      ⟨hfR_ne, hcardR, by simpa [fC] using congrArg Set.ncard hZpos⟩
  have hd_1_ω : ‖(1 : ℂ) - ω‖ = Real.sqrt 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [hsqrt3_sq, complex_norm_sq_eq]; simp [ω]; ring_nf; rw [hsqrt3_sq]; norm_num
  have hd_1_sω : ‖(1 : ℂ) - star ω‖ = Real.sqrt 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [hsqrt3_sq, complex_norm_sq_eq]; simp [ω]; ring_nf; rw [hsqrt3_sq]; norm_num
  have hd_ω_sω : ‖ω - star ω‖ = Real.sqrt 3 := by
    rw [norm_sub_conj_eq hω_im.le]; dsimp [ω]; ring
  have hsep_val : sep fC = Real.sqrt 3 := by
    rw [sep_def]
    have hr1 : fC.IsRoot 1 := (hroot_iff 1).mpr (Or.inl rfl)
    have hrω : fC.IsRoot ω := (hroot_iff ω).mpr (Or.inr (Or.inl rfl))
    have hcard2 : 2 ≤ (fC.rootSet ℂ).ncard := by
      have : Finite (fC.rootSet ℂ) := (fC.rootSet ℂ).toFinite
      by_contra hlt
      have hsub := Set.ncard_le_one_iff_subsingleton.mp (by omega : (fC.rootSet ℂ).ncard ≤ 1)
      exact hne1 (hsub (mem_rootSet.mpr ⟨hfC_ne, hr1⟩) (mem_rootSet.mpr ⟨hfC_ne, hrω⟩))
    refine le_antisymm ?_ ?_
    · exact (rootSeparation_le_norm_sub hfC_ne hr1 hrω hne1).trans_eq hd_1_ω
    · rw [le_rootSeparation_iff hcard2]
      intro u v hu hv huv
      rcases (hroot_iff u).mp hu with rfl | rfl | rfl <;>
        rcases (hroot_iff v).mp hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact hd_1_ω.symm.le
      · exact hd_1_sω.symm.le
      · rw [norm_sub_rev]; exact hd_1_ω.symm.le
      · exact (huv rfl).elim
      · exact hd_ω_sω.symm.le
      · rw [norm_sub_rev]; exact hd_1_sω.symm.le
      · rw [norm_sub_rev]; exact hd_ω_sω.symm.le
      · exact (huv rfl).elim
  have hM_val : mahlerMeasure fC = 1 := by
    rw [mahlerMeasure_def, hfac, mul_assoc, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
      ← mahlerMeasure_def, mahlerMeasure_linear_conj_pair ω]
    simp [ω]; ring_nf; rw [hsqrt3_sq]; norm_num
  refine ⟨hfR_monic, hfR_sep, hfR_deg, hsig, hcardR, hsep_val, hM_val, ?_⟩
  rw [hsep_val, hM_val, mul_one]

end Papers.arxiv_2410_01126

end
