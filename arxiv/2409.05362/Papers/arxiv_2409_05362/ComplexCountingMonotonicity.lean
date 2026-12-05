module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.ComplexCountingMethod
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Continuity and Monotonicity of the Complex Counting Function

Formalizes cases `(i)` and `(ii)` of Section 10.1 (`arxiv_ver1.tex:1933-1936`) of Imoto and
Deguchi (`arXiv:2409.05362v1`):
- Narrow-pair domain `narrowDomain` ($0 < w < 1, A(w) < 0$) and wide-pair domain `wideDomain`
  ($1 < w < 1/t, A(w) < 0$), with convexity (`convex_narrowDomain`, `convex_wideDomain`).
- Continuity of `complexCountingZ1OfW` across $b = 1$ on both domains
  (`continuousOn_complexCountingZ1OfW_narrow`, `continuousOn_complexCountingZ1OfW_wide`).
- Strict monotonicity on the positive-center branch (`strictAntiOn_complexCountingZ1OfW_narrow`,
  `strictMonoOn_complexCountingZ1OfW_wide`) via Cauchy–Riemann differentiation and hyperbolic
  cotangent bounds, plus sign reversal on the negative-center branch
  (`strictMonoOn_complexCountingZ1OfWNeg_narrow`, `strictAntiOn_complexCountingZ1OfWNeg_wide`).
-/

public section

namespace Papers.arxiv_2409_05362

private lemma sinh_pos_local {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
private lemma sinh_ne_local {u : ℝ} (hu : u ≠ 0) : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
private lemma tanh_strictMono : StrictMono Real.tanh := fun u v h ↦ by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have := sinh_pos_local (sub_pos.mpr h); rw [Real.sinh_sub] at this; linarith
private lemma tanh_mem_Ioo_of_pos {y : ℝ} (hy : 0 < y) : Real.tanh y ∈ Set.Ioo (0 : ℝ) 1 := by
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    tanh_half_mem_Ioo (show 0 < 2 * y by linarith)
private lemma complex_sin_shift_ne_zero {x y : ℝ} (hcos : Real.cos x ≠ 0) (hy : y ≠ 0) :
    Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
  rw [Complex.sin_add, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  intro h0; exact absurd (congrArg Complex.im h0) (by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_sinh,
      Complex.mul_im, hcos, sinh_ne_local hy])

/-! ## Domains, Convexity, and Differentiability of the Reduced Counting Function -/

/-- Narrow-pair parameter domain $\{w \in (0, 1) \mid A(w) < 0\}$ for $t = \tanh(\zeta/2)$. -/
def narrowDomain (N : ℕ) (ζ : ℝ) : Set ℝ :=
  {w | w ∈ Set.Ioo 0 1 ∧ complexQuadA N w (Real.tanh (ζ / 2)) < 0}
/-- Wide-pair parameter domain $\{w \in (1, 1/t) \mid A(w) < 0\}$ for $t = \tanh(\zeta/2)$. -/
def wideDomain (N : ℕ) (ζ : ℝ) : Set ℝ :=
  {w | w ∈ Set.Ioo 1 (1 / Real.tanh (ζ / 2)) ∧ complexQuadA N w (Real.tanh (ζ / 2)) < 0}
/-- Membership characterization of `narrowDomain`. -/
@[simp] lemma mem_narrowDomain_iff {N : ℕ} {ζ w : ℝ} :
    w ∈ narrowDomain N ζ ↔ w ∈ Set.Ioo 0 1 ∧ complexQuadA N w (Real.tanh (ζ / 2)) < 0 := Iff.rfl
/-- Membership characterization of `wideDomain`. -/
@[simp] lemma mem_wideDomain_iff {N : ℕ} {ζ w : ℝ} :
    w ∈ wideDomain N ζ ↔
      w ∈ Set.Ioo 1 (1 / Real.tanh (ζ / 2)) ∧ complexQuadA N w (Real.tanh (ζ / 2)) < 0 := Iff.rfl

private lemma narrow_bounds {N : ℕ} {ζ w : ℝ} (hζ : 0 < ζ) (hw : w ∈ narrowDomain N ζ) :
    0 < w ∧ w * Real.tanh (ζ / 2) < 1 ∧ w ≠ 1 ∧ complexQuadA N w (Real.tanh (ζ / 2)) < 0 :=
  ⟨hw.1.1, by nlinarith [(tanh_half_mem_Ioo hζ).1, (tanh_half_mem_Ioo hζ).2, hw.1.2],
    hw.1.2.ne, hw.2⟩

private lemma wide_bounds {N : ℕ} {ζ w : ℝ} (hζ : 0 < ζ) (hw : w ∈ wideDomain N ζ) :
    0 < w ∧ w * Real.tanh (ζ / 2) < 1 ∧ w ≠ 1 ∧ complexQuadA N w (Real.tanh (ζ / 2)) < 0 :=
  ⟨by linarith [hw.1.1], (lt_div_iff₀ (tanh_half_mem_Ioo hζ).1).mp hw.1.2, hw.1.1.ne', hw.2⟩

private lemma domain_param_pos {N : ℕ} (hN : 2 ≤ N) {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w)
    (hwt : w * Real.tanh (ζ / 2) < 1) (hw1 : w ≠ 1)
    (hA : complexQuadA N w (Real.tanh (ζ / 2)) < 0) :
    let t := Real.tanh (ζ / 2); let x := complexCenterXPos N w t
    0 < complexTanSqX N w t ∧ x ∈ Set.Ioo 0 (Real.pi / 2) ∧
      0 < complexRatioA x w t ∧ 0 < complexRatioBTrue x w t := by
  intro t x; have ht := tanh_half_mem_Ioo hζ
  have hX := (complexTanSqX_pos_iff hN ht.1 ht.2 hw0 hwt hw1 hA.ne).mpr hA
  have h1wt : 0 < 1 - w ^ 2 * t ^ 2 := by
    rw [show w ^ 2 * t ^ 2 = (w * t) ^ 2 by ring]; nlinarith [mul_pos hw0 ht.1]
  refine ⟨hX, ?_, ?_, by rw [complexRatioBTrue_def]; positivity⟩
  · rw [show x = Real.arctan (Real.sqrt (complexTanSqX N w t)) from complexCenterXPos_def N w t]
    exact ⟨Real.arctan_pos.mpr (Real.sqrt_pos.mpr hX), Real.arctan_lt_pi_div_two _⟩
  · rw [complexRatioA_def, show Real.tan x = Real.sqrt (complexTanSqX N w t) by
      rw [show x = _ from complexCenterXPos_def N w t, Real.tan_arctan]]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr hX) h1wt) (mul_pos ht.1 (by positivity))

private noncomputable def domainPotentialF (N : ℕ) (ζ y : ℝ) : ℝ :=
  1 / (N : ℝ) * Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| -
    Real.log (Real.cosh (y + ζ / 2) / Real.cosh (y - ζ / 2))

private lemma complexQuadA_lt_zero_iff_F_pos {N : ℕ} (_hN : 1 ≤ N) {ζ y : ℝ} (hζ : 0 < ζ)
    (hy0 : 0 < y) (hyz : y ≠ ζ / 2) :
    complexQuadA N (Real.tanh y / Real.tanh (ζ / 2)) (Real.tanh (ζ / 2)) < 0 ↔
      0 < domainPotentialF N ζ y := by
  set t := Real.tanh (ζ / 2); set w := Real.tanh y / t
  have ht := tanh_half_mem_Ioo hζ; have hty := tanh_mem_Ioo_of_pos hy0
  have hw0 : 0 < w := div_pos hty.1 ht.1
  have hwt_eq : w * t = Real.tanh y := div_mul_cancel₀ _ ht.1.ne'
  have hw1 : w ≠ 1 := fun h ↦ hyz (tanh_strictMono.injective ((div_eq_one_iff_eq ht.1.ne').mp h))
  have h1p : 0 < 1 + w * t ^ 2 := by positivity
  have h1m : 0 < 1 - w * t ^ 2 := by
    rw [show w * t ^ 2 = (w * t) * t by ring, hwt_eq]; nlinarith [ht.1, ht.2, hty.1, hty.2]
  set E₁ := (-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2
  set E₂ := ((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2
  have hE1 : 0 < E₁ := sq_pos_of_ne_zero (div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw1.symm)) h1m.ne') (by positivity))
  have hE2 : 0 < E₂ := sq_pos_of_ne_zero
    (div_ne_zero (mul_ne_zero (by linarith) h1p.ne') (by positivity))
  set U := E₁ ^ (1 / (N : ℝ)); set V := E₂ ^ (1 / (N : ℝ))
  have hVU_log : Real.log (V / U) =
      2 / (N : ℝ) * Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| := by
    have hsh := div_ne_zero (sinh_pos_local (by linarith : 0 < 2 * y + ζ)).ne'
      (sinh_ne_local (u := 2 * y - ζ) fun h ↦ hyz (by linarith))
    rw [show V / U = (E₂ / E₁) ^ (1 / (N : ℝ)) from by
        dsimp [U, V]; rw [← Real.div_rpow hE2.le hE1.le],
      E_div_eq_sinh_sq ht.1.ne' rfl, Real.log_rpow (sq_pos_of_ne_zero hsh), ← sq_abs,
      Real.log_pow]; push_cast; ring
  have hch_eq : (1 + w * t ^ 2) / (1 - w * t ^ 2) =
      Real.cosh (y + ζ / 2) / Real.cosh (y - ζ / 2) := by
    rw [eq_div_iff (Real.cosh_pos _).ne', Real.cosh_add, Real.cosh_sub,
      show Real.sinh y = w * t * Real.cosh y by
        rw [hwt_eq, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos y).ne'],
      show Real.sinh (ζ / 2) = t * Real.cosh (ζ / 2) by
        dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']]
    field_simp [h1m.ne']
  have hmul : w ^ 2 * (1 + w * t ^ 2) ^ 2 * U < w ^ 2 * (1 - w * t ^ 2) ^ 2 * V ↔
      ((1 + w * t ^ 2) / (1 - w * t ^ 2)) ^ 2 < V / U := by
    rw [div_pow (1 + w * t ^ 2) (1 - w * t ^ 2) 2,
      div_lt_div_iff₀ (sq_pos_of_pos h1m) (Real.rpow_pos_of_pos hE1 (1 / (N : ℝ)))]
    have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw0; constructor <;> intro h <;> nlinarith
  rw [complexQuadA_def]; change w ^ 2 * (1 + w * t ^ 2) ^ 2 * U - _ < 0 ↔ _
  rw [sub_neg, hmul, ← Real.log_lt_log_iff (sq_pos_of_pos (div_pos h1p h1m))
      (div_pos (Real.rpow_pos_of_pos hE2 _) (Real.rpow_pos_of_pos hE1 _)),
    hch_eq, Real.log_pow, hVU_log, domainPotentialF]; push_cast
  rw [show (2 : ℝ) / (N : ℝ) = 2 * (1 / (N : ℝ)) by ring]; constructor <;> intro h <;> linarith

private lemma sinh_double_prod_eq (ζ y : ℝ) :
    Real.sinh (2 * y + ζ) * Real.sinh (2 * y - ζ) =
      (Real.cosh (2 * y) + Real.cosh ζ) * (Real.cosh (2 * y) - Real.cosh ζ) := by
  rw [Real.sinh_add, Real.sinh_sub]
  nlinarith [Real.cosh_sq_sub_sinh_sq (2 * y), Real.cosh_sq_sub_sinh_sq ζ]

private lemma sinh_double_prod_ne_zero {ζ y : ℝ} (hζ : 0 < ζ) (_hy0 : 0 ≤ y) (hyz : y ≠ ζ / 2) :
    (Real.cosh (2 * y) + Real.cosh ζ) * (Real.cosh (2 * y) - Real.cosh ζ) ≠ 0 := by
  rw [← sinh_double_prod_eq]
  exact mul_ne_zero (sinh_pos_local (by linarith)).ne' (sinh_ne_local fun h ↦ hyz (by linarith))

private lemma hasDerivAt_log_sinh_ratio {N : ℕ} (hN : 1 ≤ N) {ζ y : ℝ} (hζ : 0 < ζ)
    (hy0 : 0 ≤ y) (hyz : y ≠ ζ / 2) :
    HasDerivAt (fun u ↦ 1 / (N : ℝ) * Real.log |Real.sinh (2 * u + ζ) / Real.sinh (2 * u - ζ)|)
      (-4 * Real.sinh ζ * Real.cosh ζ / ((N : ℝ) * (Real.cosh (2 * y) + Real.cosh ζ) *
        (Real.cosh (2 * y) - Real.cosh ζ))) y := by
  have hsp := sinh_pos_local (by linarith : 0 < 2 * y + ζ)
  have hsm : Real.sinh (2 * y - ζ) ≠ 0 := sinh_ne_local fun h ↦ hyz (by linarith)
  have hnum : Real.cosh (2 * y + ζ) * Real.sinh (2 * y - ζ) -
      Real.cosh (2 * y - ζ) * Real.sinh (2 * y + ζ) = -2 * Real.sinh ζ * Real.cosh ζ := by
    have hs := Real.sinh_sub (2 * y - ζ) (2 * y + ζ)
    rw [show (2 * y - ζ) - (2 * y + ζ) = -(2 * ζ) by ring, Real.sinh_neg, Real.sinh_two_mul] at hs
    linarith
  have h1 := (((hasDerivAt_id y).const_mul 2).add_const ζ).sinh
  have h2 := (((hasDerivAt_id y).const_mul 2).sub_const ζ).sinh
  have hlog0 := ((h1.div h2 hsm).log (div_ne_zero hsp.ne' hsm)).const_mul (1 / (N : ℝ))
  simp only [id, Pi.div_apply, Real.log_abs, mul_one] at hlog0 ⊢; convert hlog0 using 1
  rw [mul_assoc (N : ℝ), ← sinh_double_prod_eq]
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0), hsp.ne', hsm]
  linear_combination -2 * hnum

private lemma hasDerivAt_domainPotentialF {N : ℕ} (hN : 1 ≤ N) {ζ y : ℝ} (hζ : 0 < ζ)
    (hy0 : 0 ≤ y) (hyz : y ≠ ζ / 2) :
    HasDerivAt (domainPotentialF N ζ)
      (2 * Real.sinh ζ * (((N : ℝ) - 2) * Real.cosh ζ - (N : ℝ) * Real.cosh (2 * y)) /
        ((N : ℝ) * (Real.cosh (2 * y) + Real.cosh ζ) * (Real.cosh (2 * y) - Real.cosh ζ))) y := by
  rcases mul_ne_zero_iff.mp (sinh_double_prod_ne_zero hζ hy0 hyz) with ⟨hd1, hd2⟩
  have hnum : Real.sinh (y + ζ / 2) * Real.cosh (y - ζ / 2) -
      Real.cosh (y + ζ / 2) * Real.sinh (y - ζ / 2) = Real.sinh ζ := by
    linarith [show Real.sinh (y + ζ / 2 - (y - ζ / 2)) = Real.sinh ζ by ring_nf,
      Real.sinh_sub (y + ζ / 2) (y - ζ / 2)]
  have hden : 2 * Real.cosh (y + ζ / 2) * Real.cosh (y - ζ / 2) =
      Real.cosh (2 * y) + Real.cosh ζ := by
    have hcy : Real.cosh (2 * y) = Real.cosh y ^ 2 + Real.sinh y ^ 2 := by
      simpa [two_mul, sq] using Real.cosh_add y y
    have hcz : Real.cosh ζ = Real.cosh (ζ / 2) ^ 2 + Real.sinh (ζ / 2) ^ 2 := by
      simpa [add_halves, sq] using Real.cosh_add (ζ / 2) (ζ / 2)
    rw [Real.cosh_add, Real.cosh_sub, hcy, hcz]
    nlinarith [Real.cosh_sq_sub_sinh_sq y, Real.cosh_sq_sub_sinh_sq (ζ / 2)]
  have h1 := ((hasDerivAt_id y).add_const (ζ / 2)).cosh
  have h2 := ((hasDerivAt_id y).sub_const (ζ / 2)).cosh
  have hbeta := (h1.div h2 (Real.cosh_pos _).ne').log
    (div_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  simp only [id, Pi.div_apply, mul_one] at hbeta
  convert (hasDerivAt_log_sinh_ratio hN hζ hy0 hyz).sub hbeta using 1; · rfl
  rw [hnum, ← hden]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0), hd1, hd2,
    (Real.cosh_pos (y + ζ / 2)).ne', (Real.cosh_pos (y - ζ / 2)).ne']; ring

private lemma yFromW_strictMono {ζ w₁ w₂ : ℝ} (hζ : 0 < ζ) (hw1 : 0 < w₁) (hw12 : w₁ < w₂)
    (hw2t : w₂ * Real.tanh (ζ / 2) < 1) :
    ζ / 2 + complexDeltaOfW ζ w₁ < ζ / 2 + complexDeltaOfW ζ w₂ := by
  have ht := (tanh_half_mem_Ioo hζ).1
  rw [← tanh_strictMono.lt_iff_lt, tanh_half_add_complexDeltaOfW hζ hw1 (by nlinarith),
    tanh_half_add_complexDeltaOfW hζ (by linarith) hw2t]
  exact mul_lt_mul_of_pos_right hw12 ht

private lemma w_tanh_y {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w) (hwt : w * Real.tanh (ζ / 2) < 1) :
    Real.tanh (ζ / 2 + complexDeltaOfW ζ w) / Real.tanh (ζ / 2) = w := by
  rw [tanh_half_add_complexDeltaOfW hζ hw0 hwt,
    mul_div_cancel_right₀ _ (tanh_half_mem_Ioo hζ).1.ne']

private lemma domainPotentialF_mvt {N : ℕ} (hN : 1 ≤ N) {ζ a b : ℝ} (hζ : 0 < ζ)
    (ha : 0 ≤ a) (hab : a < b) (hz : b < ζ / 2 ∨ ζ / 2 < a) : ∃ c ∈ Set.Ioo a b,
    (domainPotentialF N ζ b - domainPotentialF N ζ a) / (b - a) =
      2 * Real.sinh ζ * (((N : ℝ) - 2) * Real.cosh ζ - (N : ℝ) * Real.cosh (2 * c)) /
        ((N : ℝ) * (Real.cosh (2 * c) + Real.cosh ζ) * (Real.cosh (2 * c) - Real.cosh ζ)) :=
  (exists_hasDerivAt_eq_slope (domainPotentialF N ζ) _ hab
    (fun u hu ↦ (hasDerivAt_domainPotentialF hN hζ (by linarith [hu.1])
      (by rcases hz with h | h <;> linarith [hu.1, hu.2])).continuousAt.continuousWithinAt)
    (fun u hu ↦ hasDerivAt_domainPotentialF hN hζ (by linarith [hu.1])
      (by rcases hz with h | h <;> linarith [hu.1, hu.2]))).imp fun c ⟨hc, h⟩ ↦ ⟨hc, h.symm⟩

/-- Convexity of the narrow-pair domain `narrowDomain N ζ`. -/
theorem convex_narrowDomain {N : ℕ} (hN : 1 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    Convex ℝ (narrowDomain N ζ) := by
  rw [convex_iff_ordConnected]; refine ⟨fun w₁ hw1 w₂ hw2 w hw ↦ ?_⟩
  rcases eq_or_lt_of_le hw.1 with rfl | h1w; · exact hw1
  rcases eq_or_lt_of_le hw.2 with rfl | _; · exact hw2
  have hwI : w ∈ Set.Ioo 0 1 := ⟨by linarith [hw1.1.1], by linarith [hw2.1.2]⟩
  refine ⟨hwI, ?_⟩; have ht := tanh_half_mem_Ioo hζ; have hwt1 := (narrow_bounds hζ hw1).2.1
  have hwt : w * Real.tanh (ζ / 2) < 1 := by nlinarith [ht.1, ht.2, hwI.2]
  have hy1p := half_add_complexDeltaOfW_pos hζ hw1.1.1 hwt1
  have hyp := half_add_complexDeltaOfW_pos hζ hwI.1 hwt
  have hy1l : ζ / 2 + complexDeltaOfW ζ w₁ < ζ / 2 := by
    linarith [(complexDeltaOfW_lt_zero_iff hζ hw1.1.1 hwt1).mpr hw1.1.2]
  have hyl : ζ / 2 + complexDeltaOfW ζ w < ζ / 2 := by
    linarith [(complexDeltaOfW_lt_zero_iff hζ hwI.1 hwt).mpr hwI.2]
  have hF1 : 0 < domainPotentialF N ζ (ζ / 2 + complexDeltaOfW ζ w₁) := by
    have h := hw1.2; rw [← w_tanh_y hζ hw1.1.1 hwt1] at h
    exact (complexQuadA_lt_zero_iff_F_pos hN hζ hy1p hy1l.ne).mp h
  rw [← w_tanh_y hζ hwI.1 hwt, complexQuadA_lt_zero_iff_F_pos hN hζ hyp hyl.ne]; by_contra hFy
  rcases domainPotentialF_mvt hN hζ hy1p.le (yFromW_strictMono hζ hw1.1.1 h1w hwt)
    (Or.inl hyl) with ⟨c, hc, hce⟩
  rcases domainPotentialF_mvt hN hζ le_rfl hy1p (Or.inl hy1l) with ⟨d, hd, hde⟩
  have hdn : ∀ u ∈ Set.Ioo 0 (ζ / 2), (N : ℝ) * (Real.cosh (2 * u) + Real.cosh ζ) *
      (Real.cosh (2 * u) - Real.cosh ζ) < 0 := fun u hu ↦ mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr (Real.cosh_strictMonoOn (Set.mem_Ici.mpr (by linarith [hu.1]))
      (Set.mem_Ici.mpr hζ.le) (by linarith [hu.2])))
  have hnc : 0 < ((N : ℝ) - 2) * Real.cosh ζ - (N : ℝ) * Real.cosh (2 * c) := by
    by_contra hle; have h1 := div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 2 * Real.sinh ζ) (not_lt.mp hle))
      (hdn c ⟨by linarith [hc.1, hy1p], by linarith [hc.2, hyl]⟩).le
    rw [← hce] at h1; exact absurd h1 (not_le.mpr (div_neg_of_neg_of_pos (by linarith)
      (sub_pos.mpr (yFromW_strictMono hζ hw1.1.1 h1w hwt))))
  have hnd : ((N : ℝ) - 2) * Real.cosh ζ - (N : ℝ) * Real.cosh (2 * d) < 0 := by
    have hF0 : domainPotentialF N ζ 0 = 0 := by
      simp [domainPotentialF, Real.sinh_neg, Real.cosh_neg, div_neg,
        div_self (sinh_pos_local hζ).ne']
    by_contra hle; have h1 := div_nonpos_of_nonneg_of_nonpos (mul_nonneg
      (by positivity : 0 ≤ 2 * Real.sinh ζ) (not_lt.mp hle))
      (hdn d ⟨hd.1, by linarith [hd.2, hy1l]⟩).le
    rw [← hde, hF0, sub_zero, sub_zero] at h1; exact absurd h1 (not_le.mpr (div_pos hF1 hy1p))
  have hcd : Real.cosh (2 * d) < Real.cosh (2 * c) := Real.cosh_strictMonoOn
    (Set.mem_Ici.mpr (by linarith [hd.1])) (Set.mem_Ici.mpr (by linarith [hc.1, hy1p]))
    (by linarith [hd.2, hc.1])
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; nlinarith

/-- Convexity of the wide-pair domain `wideDomain N ζ`. -/
theorem convex_wideDomain {N : ℕ} (hN : 1 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    Convex ℝ (wideDomain N ζ) := by
  rw [convex_iff_ordConnected]; refine ⟨fun w₁ hw1 w₂ hw2 w hw ↦ ?_⟩
  rcases eq_or_lt_of_le hw.1 with rfl | _; · exact hw1
  rcases eq_or_lt_of_le hw.2 with rfl | hw2'; · exact hw2
  have hwI : w ∈ Set.Ioo 1 (1 / Real.tanh (ζ / 2)) :=
    ⟨by linarith [hw1.1.1], by linarith [hw2.1.2]⟩
  refine ⟨hwI, ?_⟩; have ht := tanh_half_mem_Ioo hζ
  have hwt := (lt_div_iff₀ ht.1).mp hwI.2; have hwt2 := (wide_bounds hζ hw2).2.1
  have hygt : ζ / 2 < ζ / 2 + complexDeltaOfW ζ w := by
    linarith [(complexDeltaOfW_pos_iff hζ (by linarith [hwI.1]) hwt).mpr hwI.1]
  have hy2 := yFromW_strictMono hζ (by linarith [hwI.1]) hw2' hwt2
  have hy2z : ζ / 2 < ζ / 2 + complexDeltaOfW ζ w₂ := by
    linarith [(complexDeltaOfW_pos_iff hζ (by linarith [hw2.1.1]) hwt2).mpr hw2.1.1]
  have hF2 : 0 < domainPotentialF N ζ (ζ / 2 + complexDeltaOfW ζ w₂) := by
    have h := hw2.2; rw [← w_tanh_y hζ (by linarith [hw2.1.1]) hwt2] at h
    exact (complexQuadA_lt_zero_iff_F_pos hN hζ (by linarith) hy2z.ne').mp h
  rw [← w_tanh_y hζ (by linarith [hwI.1]) hwt,
    complexQuadA_lt_zero_iff_F_pos hN hζ (by linarith) hygt.ne']
  rcases domainPotentialF_mvt hN hζ (by linarith) hy2 (Or.inr hygt) with ⟨c, hc, hce⟩
  have hcz : Real.cosh ζ < Real.cosh (2 * c) := Real.cosh_strictMonoOn (Set.mem_Ici.mpr hζ.le)
    (Set.mem_Ici.mpr (by linarith [hc.1, hygt])) (by linarith [hc.1, hygt])
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hdn : 2 * Real.sinh ζ * (((N : ℝ) - 2) * Real.cosh ζ - (N : ℝ) * Real.cosh (2 * c)) /
      ((N : ℝ) * (Real.cosh (2 * c) + Real.cosh ζ) * (Real.cosh (2 * c) - Real.cosh ζ)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos (sinh_pos_local hζ))
      (by nlinarith [Real.cosh_pos ζ])) (mul_pos (by positivity) (sub_pos.mpr hcz))
  rw [← hce] at hdn; by_contra hle
  exact absurd (div_nonneg (by linarith) (sub_pos.mpr hy2).le) (not_le.mpr hdn)

private lemma differentiableAt_complexQuadA_C {N : ℕ} {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w)
    (hwt : w * Real.tanh (ζ / 2) < 1) (hw1 : w ≠ 1) :
    DifferentiableAt ℝ (fun u ↦ complexQuadA N u (Real.tanh (ζ / 2))) w ∧
      DifferentiableAt ℝ (fun u ↦ complexQuadC N u (Real.tanh (ζ / 2))) w := by
  set t := Real.tanh (ζ / 2); have ht := tanh_half_mem_Ioo hζ
  have hwt2 : w * t ^ 2 < 1 := by
    rw [show w * t ^ 2 = (w * t) * t by ring]; nlinarith [ht.1, ht.2]
  have hden : 1 + w ^ 2 * t ^ 2 ≠ 0 := by positivity
  have hfrac : ∀ {g : ℝ → ℝ}, DifferentiableAt ℝ g w → g w ≠ 0 → DifferentiableAt ℝ
      (fun u : ℝ ↦ ((g u / (1 + u ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) w := fun hg hgw ↦
    ((hg.div (by fun_prop) hden).pow 2).rpow_const (Or.inl (pow_ne_zero 2 (div_ne_zero hgw hden)))
  have hU := hfrac (g := fun u ↦ -(1 - u) * (1 - u * t ^ 2)) (by fun_prop)
    (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw1.symm)) (sub_pos.mpr hwt2).ne')
  have hV := hfrac (g := fun u ↦ (1 + u) * (1 + u * t ^ 2)) (by fun_prop) (by positivity)
  refine ⟨?_, ?_⟩
  · simp only [funext fun u ↦ complexQuadA_def N u t]
    exact ((by fun_prop : DifferentiableAt ℝ (fun u ↦ u ^ 2 * (1 + u * t ^ 2) ^ 2) w).mul
      hU).sub ((by fun_prop : DifferentiableAt ℝ (fun u ↦ u ^ 2 * (1 - u * t ^ 2) ^ 2) w).mul hV)
  · simp only [funext fun u ↦ complexQuadC_def N u t]
    exact ((by fun_prop : DifferentiableAt ℝ (fun u ↦ (1 + u) ^ 2) w).mul hU).sub
      ((by fun_prop : DifferentiableAt ℝ (fun u ↦ (1 - u) ^ 2) w).mul hV)

private lemma differentiableAt_complexCenterXPos_and_counting {N : ℕ} (hN : 2 ≤ N) {ζ w : ℝ}
    (hζ : 0 < ζ) (hw0 : 0 < w) (hwt : w * Real.tanh (ζ / 2) < 1) (hw1 : w ≠ 1)
    (hA : complexQuadA N w (Real.tanh (ζ / 2)) < 0) :
    DifferentiableAt ℝ (fun u ↦ complexCenterXPos N u (Real.tanh (ζ / 2))) w ∧
      DifferentiableAt ℝ (complexCountingZ1OfW N ζ) w := by
  set t := Real.tanh (ζ / 2); have ht := tanh_half_mem_Ioo hζ
  rcases differentiableAt_complexQuadA_C (N := N) hζ hw0 hwt hw1 with ⟨hA_d, hC_d⟩
  have hT_d : DifferentiableAt ℝ (fun u ↦ complexTanSqX N u t) w :=
    (((hC_d.neg.mul (differentiableAt_id.pow 2)).mul_const (t ^ 2)).div
      hA_d hA.ne).congr_of_eventuallyEq (by
        filter_upwards [continuousAt_id.eventually (eventually_gt_nhds hw0),
          (continuousAt_id.mul continuousAt_const).eventually (eventually_lt_nhds hwt),
          continuousAt_id.eventually_ne hw1,
          hA_d.continuousAt.eventually (eventually_lt_nhds hA)] with u hu0 hut hu1 huA
        exact complexTanSqX_eq_linear hN ht.1 ht.2 hu0 hut hu1 huA)
  have hp := domain_param_pos hN hζ hw0 hwt hw1 hA; dsimp only at hp
  have hS_d := hT_d.sqrt hp.1.ne'
  refine ⟨by simp only [funext fun u ↦ complexCenterXPos_def N u t]
             exact Real.differentiable_arctan.differentiableAt.comp w hS_d, ?_⟩
  let aw := fun u : ℝ ↦ complexRatioA (complexCenterXPos N u t) u t
  let bw := fun u : ℝ ↦ complexRatioBTrue (complexCenterXPos N u t) u t
  have htan : ∀ u, Real.tan (complexCenterXPos N u t) = Real.sqrt (complexTanSqX N u t) :=
    fun u ↦ by rw [complexCenterXPos_def, Real.tan_arctan]
  have hden2 : DifferentiableAt ℝ
      (fun u ↦ 1 + Real.sqrt (complexTanSqX N u t) ^ 2 * u ^ 2 * t ^ 2) w :=
    (differentiableAt_const _).add (((hS_d.pow 2).mul (differentiableAt_id.pow 2)).mul_const _)
  have ha_d : DifferentiableAt ℝ aw w := by
    simp only [aw, funext fun u ↦ complexRatioA_def _ u t, htan]
    exact (hS_d.mul ((differentiableAt_const _).sub
      ((differentiableAt_id.pow 2).mul_const _))).div (hden2.const_mul t)
      (mul_ne_zero ht.1.ne' (by positivity))
  have hb_d : DifferentiableAt ℝ bw w := by
    simp only [bw, funext fun u ↦ complexRatioBTrue_def _ u t, htan]
    exact (((differentiableAt_const _).add (hS_d.pow 2)).mul differentiableAt_id).div hden2
      (by positivity)
  have hZ_d : DifferentiableAt ℝ (fun u ↦ 1 / (2 * Real.pi) *
      (Real.pi / 2 + Real.arctan ((bw u - 1) / aw u) + Real.arctan (aw u / (1 + bw u))) -
      1 / (2 * (N : ℝ)) * heaviside (complexDeltaOfW ζ w)) w :=
    (((((Real.differentiable_arctan.differentiableAt.comp w ((hb_d.sub_const 1).div ha_d
      hp.2.2.1.ne')).const_add _).add (Real.differentiable_arctan.differentiableAt.comp w
        (ha_d.div ((differentiableAt_const 1).add hb_d) (by
          have hbw : 0 < bw w := hp.2.2.2
          simp only [Pi.add_apply]; linarith)))).const_mul _).sub_const _)
  have hev_δ : ∀ᶠ u in nhds w, u * t < 1 → 0 < u →
      heaviside (complexDeltaOfW ζ u) = heaviside (complexDeltaOfW ζ w) := by
    rcases lt_or_gt_of_ne hw1 with h | h
    · exact (continuousAt_id.eventually (eventually_lt_nhds h)).mono fun u hu hut hu0 ↦ by
        rw [heaviside_of_nonpos ((complexDeltaOfW_lt_zero_iff hζ hu0 hut).mpr hu).le,
          heaviside_of_nonpos ((complexDeltaOfW_lt_zero_iff hζ hw0 hwt).mpr h).le]
    · exact (continuousAt_id.eventually (eventually_gt_nhds h)).mono fun u hu hut hu0 ↦ by
        rw [heaviside_of_pos ((complexDeltaOfW_pos_iff hζ hu0 hut).mpr hu),
          heaviside_of_pos ((complexDeltaOfW_pos_iff hζ hw0 hwt).mpr h)]
  refine hZ_d.congr_of_eventuallyEq ?_
  filter_upwards [ha_d.continuousAt.eventually (eventually_gt_nhds hp.2.2.1), hev_δ,
    continuousAt_id.eventually (eventually_gt_nhds hw0),
    (continuousAt_id.mul continuousAt_const).eventually (eventually_lt_nhds hwt)] with
      u hua huδ hu0 hut
  dsimp only [id, Pi.mul_apply] at hu0 hut
  rw [complexCountingZ1OfW_def, complexCountingZ1_def]; dsimp only
  rw [w_tanh_y hζ hu0 hut, complexPhasePsi_of_pos hua, huδ hut hu0]

/-- Continuity of `complexCountingZ1OfW N ζ` on `narrowDomain N ζ` (including across $b = 1$). -/
theorem continuousOn_complexCountingZ1OfW_narrow {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    ContinuousOn (complexCountingZ1OfW N ζ) (narrowDomain N ζ) := fun _ hw ↦
  let ⟨hw0, hwt, hw1, hAw⟩ := narrow_bounds hζ hw
  (differentiableAt_complexCenterXPos_and_counting hN hζ hw0 hwt hw1
    hAw).2.continuousAt.continuousWithinAt

/-- Continuity of `complexCountingZ1OfW N ζ` on `wideDomain N ζ` (including across $b = 1$). -/
theorem continuousOn_complexCountingZ1OfW_wide {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    ContinuousOn (complexCountingZ1OfW N ζ) (wideDomain N ζ) := fun _ hw ↦
  let ⟨hw0, hwt, hw1, hAw⟩ := wide_bounds hζ hw
  (differentiableAt_complexCenterXPos_and_counting hN hζ hw0 hwt hw1
    hAw).2.continuousAt.continuousWithinAt

private lemma one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  nlinarith [Real.cosh_pos x, Real.cosh_sq_sub_sinh_sq x, sinh_pos_local hx]
private lemma id_lt_sinh {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  rcases exists_hasDerivAt_eq_slope (fun u ↦ Real.sinh u - u) (fun u ↦ Real.cosh u - 1) hx
    (Real.continuous_sinh.sub continuous_id).continuousOn
    (fun u _ ↦ (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)) with ⟨c, hc, hce⟩
  rw [Real.sinh_zero, sub_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at hce
  nlinarith [one_lt_cosh_of_pos hc.1]
private lemma sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : Real.sinh x < x * Real.cosh x := by
  rcases exists_hasDerivAt_eq_slope (fun u ↦ u * Real.cosh u - Real.sinh u)
    (fun u ↦ u * Real.sinh u) hx ((continuous_id.mul Real.continuous_cosh).sub
      Real.continuous_sinh).continuousOn (fun u _ ↦ by
        convert ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
          using 1 <;> [rfl; simp]) with ⟨c, hc, hce⟩
  have := mul_pos hc.1 (sinh_pos_local hc.1)
  rw [zero_mul, Real.sinh_zero, sub_self, sub_zero, sub_zero, eq_div_iff hx.ne'] at hce; nlinarith
private lemma coth_strictAntiOn_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.cosh b / Real.sinh b < Real.cosh a / Real.sinh a := by
  rw [div_lt_div_iff₀ (sinh_pos_local (by linarith)) (sinh_pos_local ha)]
  have h := sinh_pos_local (sub_pos.mpr hab); rw [Real.sinh_sub] at h; linarith

private lemma coth_prod_bound {k u : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hu : 0 < u) :
    1 / Real.sinh u ^ 2 <
      k * (Real.cosh (k * u) / Real.sinh (k * u) * (Real.cosh u / Real.sinh u) - 1) := by
  set c := Real.cosh u / Real.sinh u
  let g : ℝ → ℝ := fun s ↦ s * (Real.cosh (s * u) / Real.sinh (s * u) * c - 1)
  have hg1 : g 1 = 1 / Real.sinh u ^ 2 := by
    dsimp [g, c]; rw [one_mul, one_mul]; field_simp [(sinh_pos_local hu).ne']
    linarith [Real.cosh_sq_sub_sinh_sq u]
  have hd : ∀ s ∈ Set.Icc k 1, HasDerivAt g (((Real.cosh (s * u) * Real.sinh (s * u) - s * u) *
      c - Real.sinh (s * u) ^ 2) / Real.sinh (s * u) ^ 2) s := fun s hs ↦ by
    have hsh := (sinh_pos_local (mul_pos (show 0 < s by linarith [hs.1, hk0]) hu)).ne'
    have hcoth : HasDerivAt (fun r ↦ Real.cosh (r * u) / Real.sinh (r * u))
        (-u / Real.sinh (s * u) ^ 2) s := by
      convert (((hasDerivAt_id' s).mul_const u).cosh).div
        (((hasDerivAt_id' s).mul_const u).sinh) hsh using 1
      congr 1; linear_combination u * Real.cosh_sq_sub_sinh_sq (s * u)
    convert (hasDerivAt_id s).mul ((hcoth.mul_const c).sub_const 1) using 1
    · rfl
    · simp; field_simp [hsh]; ring
  rcases exists_hasDerivAt_eq_slope g _ hk1 (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hd s ⟨hs.1.le, hs.2.le⟩) with ⟨s, hs, hse⟩
  set t := s * u; have ht : 0 < t := mul_pos (by linarith [hs.1, hk0]) hu
  have hsh := sinh_pos_local ht
  have h1 := mul_lt_mul_of_pos_left (coth_strictAntiOn_pos ht (b := u) (by nlinarith [hs.2, hu]))
    (by nlinarith [one_lt_cosh_of_pos ht, id_lt_sinh ht] : 0 < Real.cosh t * Real.sinh t - t)
  have h2 : (Real.cosh t * Real.sinh t - t) * (Real.cosh t / Real.sinh t) - Real.sinh t ^ 2 =
      (Real.sinh t - t * Real.cosh t) / Real.sinh t := by
    field_simp [hsh.ne']; linear_combination Real.sinh t * Real.cosh_sq_sub_sinh_sq t
  have hslope : (g 1 - g k) / (1 - k) < 0 := by
    rw [← hse]; exact div_neg_of_neg_of_pos
      (by linarith [div_neg_of_neg_of_pos (sub_neg.mpr (sinh_lt_mul_cosh ht)) hsh])
      (sq_pos_of_pos hsh)
  have hg_lt : g 1 < g k := by
    by_contra hle; exact absurd hslope (not_lt.mpr (div_nonneg (by linarith) (by linarith)))
  rwa [hg1] at hg_lt

private lemma normSq_sin_shift_eq (x v : ℝ) :
    Complex.normSq (Complex.sin ((x : ℂ) + Complex.I * (v : ℂ))) =
      (Real.cosh (2 * v) - Real.cos (2 * x)) / 2 := by
  rw [Complex.sin_add, mul_comm Complex.I (v : ℂ), Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.normSq_add_mul_I,
    show Real.cosh (2 * v) = Real.cosh v ^ 2 + Real.sinh v ^ 2 from by
      simpa [two_mul, sq] using Real.cosh_add v v,
    show Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 from by
      simpa [two_mul, sq] using Real.cos_add x x]
  simp only [mul_pow]; linear_combination (Real.sin x ^ 2 - 1 / 2) * Real.cosh_sq_sub_sinh_sq v +
    (Real.sinh v ^ 2 + 1 / 2) * Real.sin_sq_add_cos_sq x
private lemma cosh_sub_lt_of_ne {y ζ : ℝ} (hyz : y ≠ ζ / 2) : 1 < Real.cosh (2 * y - ζ) := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr (fun h ↦ hyz (by linarith) : 2 * y ≠ ζ)) with h | h
  · rw [← Real.cosh_neg]; exact one_lt_cosh_of_pos (neg_pos.mpr h)
  · exact one_lt_cosh_of_pos h

private lemma csin_logDeriv_ratio {x y ζ : ℝ} (hζ : 0 < ζ) (hy0 : 0 < y) (hyz : y ≠ ζ / 2)
    (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    let z₁ : ℂ := (x : ℂ) + Complex.I * ((y + ζ / 2 : ℝ) : ℂ)
    let z₂ : ℂ := (x : ℂ) + Complex.I * ((y - ζ / 2 : ℝ) : ℂ)
    let P := Real.cosh ζ - Real.cos (2 * x) * Real.cosh (2 * y)
    let Q := Real.sin (2 * x) * Real.sinh (2 * y)
    let M :=
      (Real.cosh (2 * y + ζ) - Real.cos (2 * x)) * (Real.cosh (2 * y - ζ) - Real.cos (2 * x))
    0 < Q ∧ 0 < M ∧ P ^ 2 + Q ^ 2 = M ∧
      Complex.cos z₁ / Complex.sin z₁ - Complex.cos z₂ / Complex.sin z₂ =
        ((-2 * Real.sinh ζ * Q / M : ℝ) : ℂ) -
          Complex.I * ((2 * Real.sinh ζ * P / M : ℝ) : ℂ) := by
  intro z₁ z₂ P Q M
  have hQ : 0 < Q := mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
    (by linarith [hx.2])) (sinh_pos_local (by linarith))
  have hM1 := one_lt_cosh_of_pos (by linarith : 0 < 2 * y + ζ); have hM2 := cosh_sub_lt_of_ne hyz
  have hM : 0 < M := mul_pos (by linarith [Real.cos_le_one (2 * x)])
    (by linarith [Real.cos_le_one (2 * x)])
  have hprod : 2 * Complex.sin z₁ * Complex.sin z₂ = (P : ℂ) + (Q : ℂ) * Complex.I := by
    rw [show 2 * Complex.sin z₁ * Complex.sin z₂ = Complex.cos (z₁ - z₂) - Complex.cos (z₁ + z₂)
        by rw [Complex.cos_sub z₁ z₂, Complex.cos_add z₁ z₂]; ring,
      show z₁ - z₂ = (ζ : ℂ) * Complex.I by dsimp [z₁, z₂]; push_cast; ring,
      show z₁ + z₂ = ((2 * x : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I by
        dsimp [z₁, z₂]; push_cast; ring,
      Complex.cos_mul_I, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    dsimp [P, Q]; push_cast; ring
  have hPQ : P ^ 2 + Q ^ 2 = M := by
    rw [← Complex.normSq_add_mul_I P Q, ← hprod, mul_assoc, Complex.normSq_mul,
      Complex.normSq_mul, normSq_sin_shift_eq, normSq_sin_shift_eq,
      show Complex.normSq (2 : ℂ) = 4 by norm_num, show 2 * (y + ζ / 2) = 2 * y + ζ by ring,
      show 2 * (y - ζ / 2) = 2 * y - ζ by ring]; dsimp [M]; ring
  have hcos : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).ne'
  have hs₁ : Complex.sin z₁ ≠ 0 := complex_sin_shift_ne_zero hcos (by linarith : y + ζ / 2 ≠ 0)
  have hs₂ : Complex.sin z₂ ≠ 0 := complex_sin_shift_ne_zero hcos (sub_ne_zero.mpr hyz)
  refine ⟨hQ, hM, hPQ, ?_⟩
  have hdiv : Complex.cos z₁ / Complex.sin z₁ - Complex.cos z₂ / Complex.sin z₂ =
      (2 * Complex.sin (z₂ - z₁)) / (2 * Complex.sin z₁ * Complex.sin z₂) := by
    rw [Complex.sin_sub]; field_simp [hs₁, hs₂]
  rw [hdiv, hprod, show z₂ - z₁ = -((ζ : ℂ) * Complex.I) by dsimp [z₁, z₂]; push_cast; ring,
    Complex.sin_neg, Complex.sin_mul_I, ← Complex.ofReal_sinh,
    div_eq_iff (by rw [← hprod]; exact mul_ne_zero (mul_ne_zero two_ne_zero hs₁) hs₂)]
  apply Complex.ext <;> simp <;> field_simp [hM.ne'] <;> [ring; (rw [← hPQ]; ring)]

private noncomputable def wOfY (ζ y : ℝ) : ℝ := Real.tanh y / Real.tanh (ζ / 2)
private noncomputable def xOfY (N : ℕ) (ζ y : ℝ) : ℝ :=
  complexCenterXPos N (wOfY ζ y) (Real.tanh (ζ / 2))
private noncomputable def countingZ1OfY (N : ℕ) (ζ y : ℝ) : ℝ := complexCountingZ1OfW N ζ (wOfY ζ y)
private lemma wOfY_bounds {ζ y : ℝ} (hζ : 0 < ζ) (hy0 : 0 < y) (hyz : y ≠ ζ / 2) :
    0 < wOfY ζ y ∧ wOfY ζ y * Real.tanh (ζ / 2) < 1 ∧ wOfY ζ y ≠ 1 ∧
      complexDeltaOfW ζ (wOfY ζ y) = y - ζ / 2 := by
  have ht := (tanh_half_mem_Ioo hζ).1; have hty := tanh_mem_Ioo_of_pos hy0
  have hw0 : 0 < wOfY ζ y := div_pos hty.1 ht
  have hwt : wOfY ζ y * Real.tanh (ζ / 2) < 1 := by
    rw [wOfY, div_mul_cancel₀ _ ht.ne']; exact hty.2
  have h1 : Real.tanh (ζ / 2 + complexDeltaOfW ζ (wOfY ζ y)) = Real.tanh y := by
    rw [tanh_half_add_complexDeltaOfW hζ hw0 hwt, wOfY, div_mul_cancel₀ _ ht.ne']
  exact ⟨hw0, hwt, fun h ↦ hyz (tanh_strictMono.injective ((div_eq_one_iff_eq ht.ne').mp h)),
    by linarith [tanh_strictMono.injective h1]⟩
private lemma differentiableAt_wOfY {ζ y : ℝ} : DifferentiableAt ℝ (wOfY ζ) y :=
  (((Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y)
    (Real.cosh_pos y).ne').differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall Real.tanh_eq_sinh_div_cosh)).div_const _
private lemma log_abs_sinh_ratio_pos {ζ y : ℝ} (hζ : 0 < ζ) (hy0 : 0 < y) (hyz : y ≠ ζ / 2) :
    0 < Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| := by
  have hsp := sinh_pos_local (by linarith : 0 < 2 * y + ζ)
  have hsm : Real.sinh (2 * y - ζ) ≠ 0 := sinh_ne_local fun h ↦ hyz (by linarith)
  rw [Real.log_pos_iff (abs_nonneg _), abs_div, one_lt_div (abs_pos.mpr hsm), abs_of_pos hsp,
    abs_lt]
  exact ⟨by rw [← Real.sinh_neg]; exact Real.sinh_strictMono (by linarith),
    Real.sinh_strictMono (by linarith)⟩
private lemma coth_eq_exp_two_mul (u : ℝ) :
    Real.cosh u / Real.sinh u = (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1) := by
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, two_mul, Real.exp_add, ← sq]
  field_simp [Real.exp_ne_zero u]
private lemma cosh_prod_eq_sinh_sq_sub (ζ y : ℝ) :
    (Real.cosh (2 * y) + Real.cosh ζ) * (Real.cosh (2 * y) - Real.cosh ζ) =
      Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2 := by
  linear_combination Real.cosh_sq_sub_sinh_sq (2 * y) - Real.cosh_sq_sub_sinh_sq ζ

private lemma sqrt_ratio_eq_exp_log {N : ℕ} (hN : 2 ≤ N) {ζ y : ℝ} (hζ : 0 < ζ) (hy0 : 0 < y)
    (hyz : y ≠ ζ / 2) (hA : complexQuadA N (wOfY ζ y) (Real.tanh (ζ / 2)) < 0) :
    let t := Real.tanh (ζ / 2); let w := wOfY ζ y; let x := xOfY N ζ y
    let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    Real.sqrt ((a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2)) =
      Real.exp (1 / (N : ℝ) * Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)|) := by
  intro t w x a b; rcases wOfY_bounds hζ hy0 hyz with ⟨hw0, hwt, hw1, hδ⟩
  have hp := domain_param_pos hN hζ hw0 hwt hw1 hA
  have hx_sq : Real.tan x ^ 2 = complexTanSqX N w t := by
    dsimp [x, xOfY]; rw [complexCenterXPos_def, Real.tan_arctan, Real.sq_sqrt hp.1.le]
  have hr_pow := r_pow_eq_abs_R_of_root hN hζ hw0 hwt hw1 hA hx_sq; dsimp only at hr_pow
  rw [hδ, show ζ / 2 + (y - ζ / 2) = y by ring] at hr_pow
  have hsp := sinh_pos_local (by linarith : 0 < 2 * y + ζ)
  have hsm : Real.sinh (2 * y - ζ) ≠ 0 := sinh_ne_local fun h ↦ hyz (by linarith)
  refine pow_left_inj₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le (by omega : N ≠ 0) |>.mp ?_
  rw [hr_pow, ← Real.exp_nat_mul, show (N : ℝ) * (1 / (N : ℝ) *
      Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)|) =
      Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| by
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)],
    Real.exp_log (abs_pos.mpr (div_ne_zero hsp.ne' hsm))]

private lemma cos_two_mul_x_eq_coth {N : ℕ} (hN : 2 ≤ N) {ζ y : ℝ} (hζ : 0 < ζ) (hy0 : 0 < y)
    (hyz : y ≠ ζ / 2) (hA : complexQuadA N (wOfY ζ y) (Real.tanh (ζ / 2)) < 0) :
    let α := Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)|
    0 < α ∧ Real.cos (2 * xOfY N ζ y) = Real.cosh (2 * y) * Real.cosh ζ -
      (Real.cosh (α / (N : ℝ)) / Real.sinh (α / (N : ℝ))) * Real.sinh (2 * y) * Real.sinh ζ := by
  intro α; set t := Real.tanh (ζ / 2); set w := wOfY ζ y; set x := xOfY N ζ y
  rcases wOfY_bounds hζ hy0 hyz with ⟨hw0, hwt, hw1, _⟩
  have hp := domain_param_pos hN hζ hw0 hwt hw1 hA; have hα := log_abs_sinh_ratio_pos hζ hy0 hyz
  refine ⟨hα, ?_⟩; set u := α / (N : ℝ); set a := complexRatioA x w t
  set b := complexRatioBTrue x w t; have hu : 0 < u := div_pos hα (Nat.cast_pos.mpr (by omega))
  have hr_exp : Real.sqrt ((a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2)) = Real.exp u := by
    rw [sqrt_ratio_eq_exp_log hN hζ hy0 hyz hA]; congr 1; dsimp [u, α]; ring
  have hcos : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1.1, Real.pi_pos], hp.2.1.2⟩).ne'
  have hnsq := norm_sq_complex_sin_shift_ratio hζ (sub_ne_zero.mpr hyz) hcos
  dsimp only at hnsq
  rw [show ζ / 2 + (y - ζ / 2) = y by ring, show Real.tanh y / Real.tanh (ζ / 2) = w from rfl,
    show (x : ℂ) + Complex.I * (y : ℂ) + Complex.I * ((ζ : ℂ) / 2) = (x : ℂ) + Complex.I *
      ((y + ζ / 2 : ℝ) : ℂ) by push_cast; ring, show (x : ℂ) + Complex.I * (y : ℂ) -
      Complex.I * ((ζ : ℂ) / 2) = (x : ℂ) + Complex.I * ((y - ζ / 2 : ℝ) : ℂ) by push_cast; ring,
    norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    normSq_sin_shift_eq, normSq_sin_shift_eq, show 2 * (y + ζ / 2) = 2 * y + ζ by ring,
    show 2 * (y - ζ / 2) = 2 * y - ζ by ring, div_div_div_cancel_right₀ two_ne_zero] at hnsq
  have ha_pos : 0 < a ^ 2 + (b - 1) ^ 2 := by have ha0 : 0 < a := hp.2.2.1; positivity
  have hL_eq : Real.exp (2 * u) = (Real.cosh (2 * y + ζ) - Real.cos (2 * x)) /
      (Real.cosh (2 * y - ζ) - Real.cos (2 * x)) := by
    rw [two_mul, Real.exp_add, ← sq, ← hr_exp,
      Real.sq_sqrt (div_nonneg (by positivity) ha_pos.le)]; exact hnsq.symm
  have hM2 := cosh_sub_lt_of_ne hyz
  have hden2 : 0 < Real.cosh (2 * y - ζ) - Real.cos (2 * x) := by
    linarith [Real.cos_le_one (2 * x)]
  rw [eq_div_iff hden2.ne', Real.cosh_add, Real.cosh_sub] at hL_eq; rw [coth_eq_exp_two_mul]
  field_simp [(sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * u))).ne']; linarith

private lemma coth_half_log_sinh_ratio {ζ y : ℝ} (hζ : 0 < ζ) (hy0 : 0 < y) (hyz : y ≠ ζ / 2) :
    let u := Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| / 2
    0 < u ∧ (y < ζ / 2 → Real.cosh u / Real.sinh u =
      (Real.cosh (2 * y) * Real.sinh ζ) / (Real.sinh (2 * y) * Real.cosh ζ)) ∧
    (ζ / 2 < y → Real.cosh u / Real.sinh u =
      (Real.sinh (2 * y) * Real.cosh ζ) / (Real.cosh (2 * y) * Real.sinh ζ)) := by
  intro u; have hsp := sinh_pos_local (by linarith : 0 < 2 * y + ζ)
  have hsm : Real.sinh (2 * y - ζ) ≠ 0 := sinh_ne_local fun h ↦ hyz (by linarith)
  have hexp : Real.exp (2 * u) = |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| := by
    rw [show 2 * u = Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| by dsimp [u]; ring,
      Real.exp_log (abs_pos.mpr (div_ne_zero hsp.ne' hsm))]
  have hsh2y := sinh_pos_local (by linarith : 0 < 2 * y); have hshz := sinh_pos_local hζ
  refine ⟨div_pos (log_abs_sinh_ratio_pos hζ hy0 hyz) two_pos, fun hy_lt ↦ ?_, fun hy_gt ↦ ?_⟩
  · have hsm_neg : Real.sinh (2 * y - ζ) < 0 := by
      rw [← neg_pos, ← Real.sinh_neg]; exact sinh_pos_local (by linarith)
    have hden : 0 < Real.sinh (2 * y + ζ) + Real.sinh (2 * y - ζ) := by
      rw [Real.sinh_add, Real.sinh_sub]; linarith [mul_pos hsh2y (Real.cosh_pos ζ)]
    rw [coth_eq_exp_two_mul, hexp, abs_of_neg (div_neg_of_pos_of_neg hsp hsm_neg)]
    field_simp [hsm_neg.ne, hsh2y.ne', (Real.cosh_pos ζ).ne',
      (by linarith : -Real.sinh (2 * y + ζ) - Real.sinh (2 * y - ζ) ≠ 0)]
    rw [Real.sinh_add, Real.sinh_sub]; ring
  · have hsm_pos : 0 < Real.sinh (2 * y - ζ) := sinh_pos_local (by linarith)
    have hden : 0 < Real.sinh (2 * y + ζ) - Real.sinh (2 * y - ζ) := by
      rw [Real.sinh_add, Real.sinh_sub]; linarith [mul_pos (Real.cosh_pos (2 * y)) hshz]
    rw [coth_eq_exp_two_mul, hexp, abs_of_pos (div_pos hsp hsm_pos)]
    field_simp [hsm_pos.ne', (Real.cosh_pos (2 * y)).ne', hshz.ne', hden.ne']
    rw [Real.sinh_add, Real.sinh_sub]; ring


private lemma countingZ1OfY_deriv_eq {N : ℕ} (hN : 2 ≤ N) {ζ y : ℝ} (hζ : 0 < ζ)
    (hy0 : 0 < y) (hyz : y ≠ ζ / 2)
    (hA : complexQuadA N (wOfY ζ y) (Real.tanh (ζ / 2)) < 0) :
    let x := xOfY N ζ y; let P := Real.cosh ζ - Real.cos (2 * x) * Real.cosh (2 * y)
    let Q := Real.sin (2 * x) * Real.sinh (2 * y)
    let M :=
      (Real.cosh (2 * y + ζ) - Real.cos (2 * x)) * (Real.cosh (2 * y - ζ) - Real.cos (2 * x))
    let S := 1 + 2 * Real.cosh ζ * P / ((N : ℝ) * (Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2))
    0 < 4 * Real.pi * Real.sinh ζ * Q / M ∧ 0 < 4 * Real.sinh ζ ^ 2 / M ∧
      (4 * Real.pi * Real.sinh ζ * Q / M) * deriv (countingZ1OfY N ζ) y =
        (4 * Real.sinh ζ ^ 2 / M) * S := by
  intro x P Q M S; set t := Real.tanh (ζ / 2)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases wOfY_bounds hζ hy0 hyz with ⟨hw0, hwt, hw1, _⟩
  have hp := domain_param_pos hN hζ hw0 hwt hw1 hA
  have hdiff := differentiableAt_complexCenterXPos_and_counting hN hζ hw0 hwt hw1 hA
  have hx_diff : DifferentiableAt ℝ (xOfY N ζ) y := hdiff.1.comp y differentiableAt_wOfY
  have hZ_diff : DifferentiableAt ℝ (countingZ1OfY N ζ) y := hdiff.2.comp y differentiableAt_wOfY
  set dx := deriv (xOfY N ζ) y; set dZ := deriv (countingZ1OfY N ζ) y
  let z₁ : ℝ → ℂ := fun u ↦ (xOfY N ζ u : ℂ) + Complex.I * ((u + ζ / 2 : ℝ) : ℂ)
  let z₂ : ℝ → ℂ := fun u ↦ (xOfY N ζ u : ℂ) + Complex.I * ((u - ζ / 2 : ℝ) : ℂ)
  have hdz (c : ℝ) : HasDerivAt (fun u ↦ (xOfY N ζ u : ℂ) + Complex.I * ((u + c : ℝ) : ℂ))
      ((dx : ℂ) + Complex.I) y := by
    convert hx_diff.hasDerivAt.ofReal_comp.add
      (((hasDerivAt_id y).add_const c).ofReal_comp.const_mul Complex.I) using 1
    · funext u; push_cast; rfl
    · simp [dx]
  have hz₁ : HasDerivAt z₁ ((dx : ℂ) + Complex.I) y := hdz (ζ / 2)
  have hz₂ : HasDerivAt z₂ ((dx : ℂ) + Complex.I) y := by
    simpa [z₂, sub_eq_add_neg, neg_div] using hdz (-ζ / 2)
  have hcos : Real.cos x ≠ 0 := by
    rw [show x = Real.arctan _ from complexCenterXPos_def _ _ _]
    exact (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _,
      Real.arctan_lt_pi_div_two _⟩).ne'
  have hs₁ := complex_sin_shift_ne_zero hcos (by linarith : y + ζ / 2 ≠ 0)
  have hs₂ := complex_sin_shift_ne_zero hcos (sub_ne_zero.mpr hyz)
  have hf1 : HasDerivAt (fun u ↦ Complex.sin (z₁ u) / Complex.sin (z₂ u))
      ((Complex.sin (z₁ y) / Complex.sin (z₂ y)) * ((Complex.cos (z₁ y) / Complex.sin (z₁ y) -
        Complex.cos (z₂ y) / Complex.sin (z₂ y)) * ((dx : ℂ) + Complex.I))) y := by
    convert ((Complex.hasDerivAt_sin (z₁ y)).scomp y hz₁).div
      ((Complex.hasDerivAt_sin (z₂ y)).scomp y hz₂) hs₂ using 1
    · funext u; rfl
    · simp only [Function.comp_apply, smul_eq_mul]
      have hs₁' : Complex.sin (z₁ y) ≠ 0 := hs₁; have hs₂' : Complex.sin (z₂ y) ≠ 0 := hs₂
      field_simp [hs₁', hs₂']
  let g : ℝ → ℝ := fun u ↦ 1 / (N : ℝ) * Real.log |Real.sinh (2 * u + ζ) / Real.sinh (2 * u - ζ)|
  let θ : ℝ → ℝ := fun u ↦ Real.pi -
    (2 * Real.pi * countingZ1OfY N ζ u + Real.pi / (N : ℝ) * heaviside (y - ζ / 2))
  have hAw_c := (differentiableAt_complexQuadA_C (N := N) hζ hw0 hwt hw1).1.continuousAt.comp
    differentiableAt_wOfY.continuousAt
  have hev_h : ∀ᶠ u in nhds y, heaviside (u - ζ / 2) = heaviside (y - ζ / 2) := by
    rcases lt_or_gt_of_ne hyz with h | h
    · exact (continuousAt_id.eventually (eventually_lt_nhds h)).mono fun u (hu : u < ζ / 2) ↦ by
        rw [heaviside_of_nonpos (by linarith), heaviside_of_nonpos (by linarith)]
    · exact (continuousAt_id.eventually (eventually_gt_nhds h)).mono fun u (hu : ζ / 2 < u) ↦ by
        rw [heaviside_of_pos (by linarith), heaviside_of_pos (by linarith)]
  have hev : ∀ᶠ u in nhds y, Complex.sin (z₁ u) / Complex.sin (z₂ u) =
      Complex.exp ((g u : ℂ) + Complex.I * (θ u : ℂ)) := by
    filter_upwards [continuousAt_id.eventually (eventually_gt_nhds hy0),
      continuousAt_id.eventually_ne (by simpa using hyz),
      hAw_c.eventually (eventually_lt_nhds hA), hev_h] with
        u (hu0 : 0 < u) (huz : u ≠ ζ / 2) huA huhu
    rcases wOfY_bounds hζ hu0 huz with ⟨_, _, _, huδ⟩
    have hcos_u : Real.cos (xOfY N ζ u) ≠ 0 := by
      rw [show xOfY N ζ u = Real.arctan _ from complexCenterXPos_def _ _ _]
      exact (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _,
        Real.arctan_lt_pi_div_two _⟩).ne'
    have hph := (complexCountingZ1_eq_phase (N := N) (by omega) hζ (δ := u - ζ / 2)
      (by linarith) (sub_ne_zero.mpr huz) hcos_u).2
    rw [show z₁ u = (xOfY N ζ u : ℂ) + Complex.I * ((ζ / 2 + (u - ζ / 2) : ℝ) : ℂ) +
        Complex.I * (ζ / 2 : ℂ) by dsimp [z₁]; push_cast; ring,
      show z₂ u = (xOfY N ζ u : ℂ) + Complex.I * ((ζ / 2 + (u - ζ / 2) : ℝ) : ℂ) -
        Complex.I * (ζ / 2 : ℂ) by dsimp [z₂]; push_cast; ring, hph,
      show ζ / 2 + (u - ζ / 2) = u by ring, show Real.tanh u / Real.tanh (ζ / 2) = wOfY ζ u
        from rfl, sqrt_ratio_eq_exp_log hN hζ hu0 huz huA, Complex.exp_add, Complex.ofReal_exp]
    simp [g, θ, countingZ1OfY, complexCountingZ1OfW_def, xOfY, huδ, huhu]
  set g' := -4 * Real.sinh ζ * Real.cosh ζ /
    ((N : ℝ) * (Real.cosh (2 * y) + Real.cosh ζ) * (Real.cosh (2 * y) - Real.cosh ζ))
  have hg := hasDerivAt_log_sinh_ratio (by omega : 1 ≤ N) hζ hy0.le hyz
  have hθ : HasDerivAt θ (-2 * Real.pi * dZ) y := by
    convert (((hZ_diff.hasDerivAt.const_mul (2 * Real.pi)).add_const
      (Real.pi / (N : ℝ) * heaviside (y - ζ / 2))).const_sub Real.pi) using 1
    dsimp [dZ]; ring
  have hf2 : HasDerivAt (fun u ↦ Complex.exp ((g u : ℂ) + Complex.I * (θ u : ℂ)))
      ((Complex.sin (z₁ y) / Complex.sin (z₂ y)) *
        ((g' : ℂ) + Complex.I * ((-2 * Real.pi * dZ : ℝ) : ℂ))) y := by
    convert (hg.ofReal_comp.add (hθ.ofReal_comp.const_mul Complex.I)).cexp using 1
    change _ = Complex.exp ((g y : ℂ) + Complex.I * (θ y : ℂ)) * _; rw [← hev.self_of_nhds]
  have hcr := mul_left_cancel₀ (div_ne_zero hs₁ hs₂) (hf1.unique (hf2.congr_of_eventuallyEq hev))
  rcases csin_logDeriv_ratio hζ hy0 hyz hp.2.1 with ⟨hQ, hM, hPQ, hlog⟩
  change 0 < Q at hQ; change 0 < M at hM; change P ^ 2 + Q ^ 2 = M at hPQ
  dsimp [z₁, z₂, x, xOfY] at hcr; rw [hlog] at hcr
  have hre := congrArg Complex.re hcr; have him := congrArg Complex.im hcr
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, mul_one, add_zero, zero_add, sub_zero] at hre him
  have hre' : -(2 * Real.sinh ζ * Q / M) * dx + 2 * Real.sinh ζ * P / M = g' := by
    dsimp [P, Q, M, x, xOfY] at hre ⊢; linear_combination hre
  have him' :
      -(2 * Real.sinh ζ * Q / M) - (2 * Real.sinh ζ * P / M) * dx = -(2 * Real.pi * dZ) := by
    dsimp [P, Q, M, x, xOfY] at him ⊢; linear_combination him
  have helim : (4 * Real.pi * Real.sinh ζ * Q / M) * dZ =
      4 * Real.sinh ζ ^ 2 * (P ^ 2 + Q ^ 2) / M ^ 2 - (2 * Real.sinh ζ * P / M) * g' := by
    have h0 : (2 * Real.sinh ζ * Q / M) * (2 * Real.pi * dZ) = (2 * Real.sinh ζ * Q / M) ^ 2 +
        (2 * Real.sinh ζ * P / M) ^ 2 - (2 * Real.sinh ζ * P / M) * g' := by
      linear_combination -(2 * Real.sinh ζ * P / M) * hre' + (2 * Real.sinh ζ * Q / M) * him'
    rw [show (4 * Real.pi * Real.sinh ζ * Q / M) * dZ =
      (2 * Real.sinh ζ * Q / M) * (2 * Real.pi * dZ) by ring, h0]
    field_simp [hM.ne']; ring
  have hshz := sinh_pos_local hζ
  have hdn_eq : (Real.cosh (2 * y) + Real.cosh ζ) * (Real.cosh (2 * y) - Real.cosh ζ) =
      Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq (2 * y) - Real.cosh_sq_sub_sinh_sq ζ
  have hdn2 : Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2 ≠ 0 :=
    hdn_eq ▸ sinh_double_prod_ne_zero hζ hy0.le hyz
  refine ⟨by positivity, by positivity, ?_⟩
  rw [helim, hPQ]; dsimp [g', S]; rw [mul_assoc (N : ℝ), hdn_eq]
  field_simp [hM.ne', hN0, hdn2]; ring

private lemma countingZ1OfY_hasDerivAt_sign {N : ℕ} (hN : 3 ≤ N) {ζ y : ℝ} (hζ : 0 < ζ)
    (hy0 : 0 < y) (hyz : y ≠ ζ / 2)
    (hA : complexQuadA N (wOfY ζ y) (Real.tanh (ζ / 2)) < 0) :
    (y < ζ / 2 → deriv (countingZ1OfY N ζ) y < 0) ∧
      (ζ / 2 < y → 0 < deriv (countingZ1OfY N ζ) y) := by
  rcases countingZ1OfY_deriv_eq (by omega) hζ hy0 hyz hA with ⟨_, hcoeff2, hd_prod⟩
  rcases cos_two_mul_x_eq_coth (by omega) hζ hy0 hyz hA with ⟨_, hcos2⟩
  rcases coth_half_log_sinh_ratio hζ hy0 hyz with ⟨hu, hcoth_lt, hcoth_gt⟩
  set α := Real.log |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)|; set u := α / 2
  set k := 2 / (N : ℝ); set cN := Real.cosh (α / (N : ℝ)) / Real.sinh (α / (N : ℝ))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hk0 : 0 < k := by positivity
  have hk1 : k < 1 := by
    dsimp [k]; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hN
  have hku : k * u = α / (N : ℝ) := by dsimp [k, u]; ring
  have hP_eq : Real.cosh ζ - Real.cos (2 * xOfY N ζ y) * Real.cosh (2 * y) = Real.sinh (2 * y) *
      (cN * Real.cosh (2 * y) * Real.sinh ζ - Real.sinh (2 * y) * Real.cosh ζ) := by
    rw [hcos2]; linear_combination -Real.cosh ζ * Real.cosh_sq_sub_sinh_sq (2 * y)
  have hshz := sinh_pos_local hζ; have hsh2y := sinh_pos_local (by linarith : 0 < 2 * y)
  have hdn2 : Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2 ≠ 0 := by
    rw [show Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2 = (Real.cosh (2 * y) + Real.cosh ζ) *
      (Real.cosh (2 * y) - Real.cosh ζ) by
      linear_combination -Real.cosh_sq_sub_sinh_sq (2 * y) + Real.cosh_sq_sub_sinh_sq ζ]
    exact sinh_double_prod_ne_zero hζ hy0.le hyz
  constructor
  · intro hy_lt; have hcu := hcoth_lt hy_lt
    have hinv_sh : 1 / Real.sinh u ^ 2 = (Real.sinh ζ ^ 2 - Real.sinh (2 * y) ^ 2) /
        (Real.sinh (2 * y) ^ 2 * Real.cosh ζ ^ 2) := by
      rw [show 1 / Real.sinh u ^ 2 = (Real.cosh u / Real.sinh u) ^ 2 - 1 by
          field_simp [(sinh_pos_local hu).ne']; linarith [Real.cosh_sq_sub_sinh_sq u], hcu]
      field_simp [hsh2y.ne', (Real.cosh_pos ζ).ne']
      linear_combination Real.sinh ζ ^ 2 * Real.cosh_sq_sub_sinh_sq (2 * y) -
        Real.sinh (2 * y) ^ 2 * Real.cosh_sq_sub_sinh_sq ζ
    have hS_div : (1 + 2 * Real.cosh ζ * (Real.cosh ζ - Real.cos (2 * xOfY N ζ y) *
        Real.cosh (2 * y)) / ((N : ℝ) * (Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2))) /
        Real.sinh u ^ 2 = 1 / Real.sinh u ^ 2 - k * (cN * (Real.cosh u / Real.sinh u) - 1) := by
      rw [div_eq_mul_inv, inv_eq_one_div, hinv_sh, hP_eq, hcu]; dsimp [k]
      field_simp [hN0, hdn2, hsh2y.ne', (Real.cosh_pos ζ).ne']; ring
    have hS_div_neg : (1 + 2 * Real.cosh ζ * (Real.cosh ζ - Real.cos (2 * xOfY N ζ y) *
        Real.cosh (2 * y)) / ((N : ℝ) * (Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2))) /
        Real.sinh u ^ 2 < 0 := by
      rw [hS_div]; have hcb := coth_prod_bound hk0 hk1 hu; rw [hku] at hcb; linarith
    have hS_neg := mul_neg_of_neg_of_pos hS_div_neg (sq_pos_of_pos (sinh_pos_local hu))
    rw [div_mul_cancel₀ _ (sq_pos_of_pos (sinh_pos_local hu)).ne'] at hS_neg
    nlinarith [mul_neg_of_pos_of_neg hcoeff2 hS_neg]
  · intro hy_gt
    have hc_lt := coth_strictAntiOn_pos (mul_pos hk0 hu) (mul_lt_of_lt_one_left hu hk1)
    rw [hku] at hc_lt
    have hP_pos : 0 < Real.cosh ζ - Real.cos (2 * xOfY N ζ y) * Real.cosh (2 * y) := by
      rw [hP_eq, show cN * Real.cosh (2 * y) * Real.sinh ζ - Real.sinh (2 * y) * Real.cosh ζ =
          Real.cosh (2 * y) * Real.sinh ζ * (cN - Real.cosh u / Real.sinh u) by
          rw [hcoth_gt hy_gt]; field_simp [(Real.cosh_pos (2 * y)).ne', hshz.ne']]
      exact mul_pos hsh2y (mul_pos (mul_pos (Real.cosh_pos _) hshz) (sub_pos.mpr hc_lt))
    have hdn_pos : 0 < Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2 := by
      nlinarith [Real.sinh_strictMono (show ζ < 2 * y by linarith)]
    have hS_pos : 0 < 1 + 2 * Real.cosh ζ * (Real.cosh ζ - Real.cos (2 * xOfY N ζ y) *
        Real.cosh (2 * y)) / ((N : ℝ) * (Real.sinh (2 * y) ^ 2 - Real.sinh ζ ^ 2)) := by
      positivity
    nlinarith [mul_pos hcoeff2 hS_pos]

private lemma countingZ1OfY_slope {N : ℕ} (hN : 3 ≤ N) {ζ y₁ y₂ : ℝ} (hζ : 0 < ζ)
    (hy1 : 0 < y₁) (hy12 : y₁ < y₂) (hz : y₂ < ζ / 2 ∨ ζ / 2 < y₁)
    (hdom : ∀ u ∈ Set.Icc y₁ y₂, complexQuadA N (wOfY ζ u) (Real.tanh (ζ / 2)) < 0) :
    (y₂ < ζ / 2 → countingZ1OfY N ζ y₂ < countingZ1OfY N ζ y₁) ∧
      (ζ / 2 < y₁ → countingZ1OfY N ζ y₁ < countingZ1OfY N ζ y₂) := by
  have hd : ∀ u ∈ Set.Icc y₁ y₂, HasDerivAt (countingZ1OfY N ζ) (deriv (countingZ1OfY N ζ) u) u :=
    fun u hu ↦ by
      have huz : u ≠ ζ / 2 := by rcases hz with h | h <;> linarith [hu.1, hu.2]
      rcases wOfY_bounds hζ (by linarith [hu.1]) huz with ⟨hw0, hwt, hw1, _⟩
      exact ((differentiableAt_complexCenterXPos_and_counting (by omega) hζ hw0 hwt hw1
        (hdom u hu)).2.comp u differentiableAt_wOfY).hasDerivAt
  rcases exists_hasDerivAt_eq_slope (countingZ1OfY N ζ) (deriv (countingZ1OfY N ζ)) hy12
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hd u ⟨hu.1.le, hu.2.le⟩) with ⟨c, hc, hce⟩
  have hcz : c ≠ ζ / 2 := by rcases hz with h | h <;> linarith [hc.1, hc.2]
  have hsign :=
    countingZ1OfY_hasDerivAt_sign hN hζ (by linarith [hc.1]) hcz (hdom c ⟨hc.1.le, hc.2.le⟩)
  constructor <;> intro hside
  · have hdn := hsign.1 (by linarith [hc.2]); rw [hce] at hdn
    rcases div_neg_iff.mp hdn with h | h <;> linarith
  · have hdp := hsign.2 (by linarith [hc.1]); rw [hce] at hdp
    rcases div_pos_iff.mp hdp with h | h <;> linarith

private lemma wOfY_Icc_quad_neg {ζ w₁ w₂ : ℝ} {P : ℝ → Prop} (hζ : 0 < ζ) (hw1_pos : 0 < w₁)
    (hwt1 : w₁ * Real.tanh (ζ / 2) < 1) (hw2_pos : 0 < w₂) (hwt2 : w₂ * Real.tanh (ζ / 2) < 1)
    (hord : ∀ w, w₁ ≤ w → w ≤ w₂ → P w) :
    ∀ u ∈ Set.Icc (ζ / 2 + complexDeltaOfW ζ w₁) (ζ / 2 + complexDeltaOfW ζ w₂), P (wOfY ζ u) :=
  fun u hu ↦ by
    have ht := (tanh_half_mem_Ioo hζ).1.le
    refine hord (wOfY ζ u) ?_ ?_ <;>
      [rw [← w_tanh_y hζ hw1_pos hwt1]; rw [← w_tanh_y hζ hw2_pos hwt2]] <;>
      exact div_le_div_of_nonneg_right
        (tanh_strictMono.monotone (by first | exact hu.1 | exact hu.2)) ht

/-- On the narrow-pair domain ($w < 1$, $N \ge 3$), `complexCountingZ1OfW N ζ` is strictly
decreasing (`arxiv_ver1.tex:1933-1936`). -/
theorem strictAntiOn_complexCountingZ1OfW_narrow {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    StrictAntiOn (complexCountingZ1OfW N ζ) (narrowDomain N ζ) := fun w₁ hw1 w₂ hw2 hw12 ↦ by
  have hwt1 := (narrow_bounds hζ hw1).2.1; have hwt2 := (narrow_bounds hζ hw2).2.1
  have hy2_lt : ζ / 2 + complexDeltaOfW ζ w₂ < ζ / 2 := by
    linarith [(complexDeltaOfW_lt_zero_iff hζ hw2.1.1 hwt2).mpr hw2.1.2]
  have hdom := wOfY_Icc_quad_neg hζ hw1.1.1 hwt1 hw2.1.1 hwt2
    (fun _ h1 h2 ↦ ((convex_narrowDomain (by omega) hζ).ordConnected.out hw1 hw2 ⟨h1, h2⟩).2)
  have hres := (countingZ1OfY_slope hN hζ (half_add_complexDeltaOfW_pos hζ hw1.1.1 hwt1)
    (yFromW_strictMono hζ hw1.1.1 hw12 hwt2) (Or.inl hy2_lt) hdom).1 hy2_lt
  simpa [countingZ1OfY, wOfY, w_tanh_y hζ hw1.1.1 hwt1, w_tanh_y hζ hw2.1.1 hwt2] using hres

/-- On the wide-pair domain ($w > 1$, $N \ge 3$), `complexCountingZ1OfW N ζ` is strictly
increasing (`arxiv_ver1.tex:1933-1936`). -/
theorem strictMonoOn_complexCountingZ1OfW_wide {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (complexCountingZ1OfW N ζ) (wideDomain N ζ) := fun w₁ hw1 w₂ hw2 hw12 ↦ by
  rcases wide_bounds hζ hw1 with ⟨hw1_pos, hwt1, _, _⟩
  rcases wide_bounds hζ hw2 with ⟨hw2_pos, hwt2, _, _⟩
  have hy1_gt : ζ / 2 < ζ / 2 + complexDeltaOfW ζ w₁ := by
    linarith [(complexDeltaOfW_pos_iff hζ hw1_pos hwt1).mpr hw1.1.1]
  have hdom := wOfY_Icc_quad_neg hζ hw1_pos hwt1 hw2_pos hwt2
    (fun _ h1 h2 ↦ ((convex_wideDomain (by omega) hζ).ordConnected.out hw1 hw2 ⟨h1, h2⟩).2)
  have hres := (countingZ1OfY_slope hN hζ (by linarith) (yFromW_strictMono hζ hw1_pos hw12 hwt2)
    (Or.inr hy1_gt) hdom).2 hy1_gt
  simpa [countingZ1OfY, wOfY, w_tanh_y hζ hw1_pos hwt1, w_tanh_y hζ hw2_pos hwt2] using hres

private lemma complexCountingZ1OfWNeg_eq {N : ℕ} (hN : 2 ≤ N) {ζ w : ℝ} (hζ : 0 < ζ)
    (hw0 : 0 < w) (hwt : w * Real.tanh (ζ / 2) < 1) (hw1 : w ≠ 1)
    (hA : complexQuadA N w (Real.tanh (ζ / 2)) < 0) :
    complexCountingZ1OfWNeg N ζ w =
      1 - 1 / (N : ℝ) * heaviside (complexDeltaOfW ζ w) - complexCountingZ1OfW N ζ w := by
  rw [complexCountingZ1OfWNeg_def, complexCountingZ1OfW_def]
  exact complexCountingZ1_neg_x N (by omega) hζ (δ := complexDeltaOfW ζ w)
    (by linarith [half_add_complexDeltaOfW_pos hζ hw0 hwt])
    (domain_param_pos hN hζ hw0 hwt hw1 hA).2.1

/-- On the narrow-pair domain ($w < 1$, $N \ge 3$), the negative-center branch
`complexCountingZ1OfWNeg N ζ` is strictly increasing. -/
theorem strictMonoOn_complexCountingZ1OfWNeg_narrow {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (complexCountingZ1OfWNeg N ζ) (narrowDomain N ζ) := fun w₁ hw1 w₂ hw2 hw12 ↦ by
  have heq : ∀ w ∈ narrowDomain N ζ,
      complexCountingZ1OfWNeg N ζ w = 1 - complexCountingZ1OfW N ζ w := fun w hw ↦ by
    rcases narrow_bounds hζ hw with ⟨hw0, hwt, hw1', hA⟩
    rw [complexCountingZ1OfWNeg_eq (by omega) hζ hw0 hwt hw1' hA,
      heaviside_of_nonpos ((complexDeltaOfW_lt_zero_iff hζ hw0 hwt).mpr hw.1.2).le]; ring
  rw [heq w₁ hw1, heq w₂ hw2]
  linarith [strictAntiOn_complexCountingZ1OfW_narrow hN hζ hw1 hw2 hw12]

/-- On the wide-pair domain ($w > 1$, $N \ge 3$), the negative-center branch
`complexCountingZ1OfWNeg N ζ` is strictly decreasing. -/
theorem strictAntiOn_complexCountingZ1OfWNeg_wide {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    StrictAntiOn (complexCountingZ1OfWNeg N ζ) (wideDomain N ζ) := fun w₁ hw1 w₂ hw2 hw12 ↦ by
  have heq : ∀ w ∈ wideDomain N ζ, complexCountingZ1OfWNeg N ζ w =
      1 - 1 / (N : ℝ) - complexCountingZ1OfW N ζ w := fun w hw ↦ by
    rcases wide_bounds hζ hw with ⟨hw0, hwt, hw1', hA⟩
    rw [complexCountingZ1OfWNeg_eq (by omega) hζ hw0 hwt hw1' hA,
      heaviside_of_pos ((complexDeltaOfW_pos_iff hζ hw0 hwt).mpr hw.1.1)]; ring
  rw [heq w₁ hw1, heq w₂ hw2]
  linarith [strictMonoOn_complexCountingZ1OfW_wide hN hζ hw1 hw2 hw12]


end Papers.arxiv_2409_05362
