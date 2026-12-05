module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Ilyoskhuja Sulaymonov,
   "Determining the order of time and spatial fractional derivatives", arXiv:2404.10403v1,
   https://arxiv.org/abs/2404.10403v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10403.MittagLefflerContour
public import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Arc Derivative Bounds, Monotonicity in $\rho$, and $\sigma$-Derivative Estimates

Continuation of Section 3 of Ravshan Ashurov and Ilyoskhuja Sulaymonov,
*Determining the order of time and spatial fractional derivatives* (`arXiv:2404.10403v1`):
$\rho$-derivative estimates along the circular Hankel arc (Lemma 3.2),
strict monotonicity of $\rho \mapsto E_\rho(-\lambda^\sigma t^\rho)$ on $[\rho_0, 1]$ for
sufficiently large $t$ (Lemma 3.3), and $\sigma$-derivative bounds for the
Hankel remainder $q(\rho, \sigma, t)$ (Lemma 3.4).

## Main declarations

- `Papers.arxiv_2404_10403.norm_deriv_hankelArc_le`,
  `Papers.arxiv_2404_10403.norm_deriv_hankelArc_le_of_two_le`: $\rho$-derivative bounds for
  the circular arc integral $g(\rho)$ (Lemma 3.2).
- `Papers.arxiv_2404_10403.deriv_mlPrincipalPart_le`,
  `Papers.arxiv_2404_10403.norm_deriv_mlRemainderPart_le`,
  `Papers.arxiv_2404_10403.deriv_mittagLefflerOne_rho_neg_of_threshold`,
  `Papers.arxiv_2404_10403.exists_threshold_strictAntiOn_mittagLefflerOne`: positivity and
  strict monotonicity of $\rho \mapsto E_\rho(-\lambda^\sigma t^\rho)$ on $[\rho_0, 1]$ for
  $t \ge T_0$ (Lemma 3.3).
- `Papers.arxiv_2404_10403.norm_deriv_sigma_mlRemainderPart_lt`: $\sigma$-derivative estimate
  for $q(\rho, \sigma, t)$ (Lemma 3.4).

## Source correspondence

- Lemma 3.2 (`main.tex:358-373`): `norm_deriv_hankelArc_le`,
  `norm_deriv_hankelArc_le_of_two_le`.
- Lemma 3.3, Eqs. (3.6)–(3.7) (`main.tex:389-450`):
  `deriv_mlPrincipalPart_le`, `norm_deriv_mlRemainderPart_le`,
  `deriv_mittagLefflerOne_rho_neg_of_threshold`,
  `exists_threshold_strictAntiOn_mittagLefflerOne`.
- Lemma 3.4, Eq. (3.13) (`main.tex:452-470`):
  `norm_deriv_sigma_mlRemainderPart_lt`.
-/

@[expose] public section

open scoped Real Topology Interval
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

section HankelArcEstimates

private noncomputable def arcPrefactor (lam σ : ℝ) : ℂ :=
  (hankelAngle : ℂ) / (2 * (Real.pi : ℂ) * ((lam ^ σ : ℝ) : ℂ))

private noncomputable def arcIntegrand (lam σ t ρ s : ℝ) : ℂ :=
  Complex.exp (Complex.exp (Complex.I * ((hankelAngle * s : ℝ) : ℂ))) *
    Complex.exp (2 * Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) /
    (((t ^ ρ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) +
        ((lam ^ σ * t ^ ρ : ℝ) : ℂ)))

private noncomputable def arcIntegrandDeriv (lam σ t ρ s : ℝ) : ℂ :=
  let a : ℝ := hankelAngle
  let E : ℂ := Complex.exp (Complex.exp (Complex.I * ((a * s : ℝ) : ℂ)))
  let P : ℂ := Complex.exp (2 * Complex.I * ((a * ρ * s : ℝ) : ℂ))
  let B : ℂ := Complex.exp (Complex.I * ((a * ρ * s : ℝ) : ℂ)) + ((lam ^ σ * t ^ ρ : ℝ) : ℂ)
  let P' : ℂ := (2 * Complex.I * ((a * s : ℝ) : ℂ)) * P
  let B' : ℂ := (Complex.I * ((a * s : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((a * ρ * s : ℝ) : ℂ)) +
    ((lam ^ σ * t ^ ρ * Real.log t : ℝ) : ℂ)
  let D : ℂ := ((t ^ ρ : ℝ) : ℂ) * B
  let D' : ℂ := ((t ^ ρ * Real.log t : ℝ) : ℂ) * B + ((t ^ ρ : ℝ) : ℂ) * B'
  (E * P' * D - E * P * D') / D ^ 2

private lemma hankelArc_eq_prefactor_mul_integral {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    hankelArc lam σ t ρ =
      arcPrefactor lam σ * ∫ s in (-1 : ℝ)..(1 : ℝ), arcIntegrand lam σ t ρ s := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hlam_ne : ((lam ^ σ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam σ).ne'
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have ht_ne : ((t ^ ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ρ).ne'
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht ρ)
  rw [hankelArc_def]
  dsimp only
  have hmul_int : (arcPrefactor lam σ) * ∫ s in (-1 : ℝ)..(1 : ℝ), arcIntegrand lam σ t ρ s =
      ∫ s in (-1 : ℝ)..(1 : ℝ), (arcPrefactor lam σ) * arcIntegrand lam σ t ρ s :=
    (intervalIntegral.integral_const_mul (𝕜 := ℂ) (arcPrefactor lam σ)
      (arcIntegrand lam σ t ρ)).symm
  rw [hmul_int]
  dsimp only [arcPrefactor]
  rw [← intervalIntegral.integral_const_mul (𝕜 := ℂ)]
  refine intervalIntegral.integral_congr fun (s : ℝ) hs ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  have hθ_abs := abs_hankelAngle_mul_rho_mul_le hρ0 hρ1.le (abs_le.mpr hs)
  have hθ_gt : -Real.pi < hankelAngle * ρ * s := by
    have := abs_le.mp hθ_abs; linarith [hankelAngle_lt_pi]
  have hθ_le : hankelAngle * ρ * s ≤ Real.pi := by
    have := abs_le.mp hθ_abs; linarith [hankelAngle_lt_pi]
  have hden : Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) +
      ((lam ^ σ * t ^ ρ : ℝ) : ℂ) ≠ 0 := by
    simpa using polar_add_ofReal_ne_zero zero_le_one hX hθ_abs
  have harg : Complex.I * ((hankelAngle * ρ : ℝ) : ℂ) * (s : ℂ) =
      Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ) := by push_cast; ring
  have hcpow : (Complex.exp (Complex.I * ((hankelAngle * ρ : ℝ) : ℂ) * (s : ℂ))) ^
      ((1 / ρ : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((hankelAngle * s : ℝ) : ℂ)) := by
    rw [harg, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [hθ_gt]) (by simp [hθ_le])]
    congr 1; push_cast; field_simp [hρ0.ne']
  rw [hankelAngle_def] at hcpow harg
  rw [hankelKernel_def, hcpow, harg, arcIntegrand,
    show Complex.exp (2 * Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]
  rw [hankelAngle_def] at hden ⊢
  push_cast
  field_simp [h2pi, hlam_ne, hρ_ne, ht_ne, hden]

private lemma hasDerivAt_arcIntegrand {lam σ t ρ s : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun r : ℝ ↦ arcIntegrand lam σ t r s) (arcIntegrandDeriv lam σ t ρ s) ρ := by
  have hθ_abs := abs_hankelAngle_mul_rho_mul_le hρ0 hρ1.le (abs_le.mpr hs)
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht ρ)
  have hdenB : Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) +
      ((lam ^ σ * t ^ ρ : ℝ) : ℂ) ≠ 0 := by
    simpa using polar_add_ofReal_ne_zero zero_le_one hX hθ_abs
  have hP : HasDerivAt (fun r : ℝ ↦ Complex.exp (2 * Complex.I * ((hankelAngle * r * s : ℝ) : ℂ)))
      ((2 * Complex.I * ((hankelAngle * s : ℝ) : ℂ)) *
        Complex.exp (2 * Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ))) ρ := by
    refine (hasDerivAt_cexp_mul_ofReal (2 * Complex.I) (hankelAngle * s) ρ).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
    · dsimp only; congr 2; push_cast; ring
    · push_cast; ring_nf
  have htr := hasDerivAt_ofReal_rpow ht ρ
  have hB1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * ((hankelAngle * r * s : ℝ) : ℂ)))
      ((Complex.I * ((hankelAngle * s : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ))) ρ := by
    refine (hasDerivAt_cexp_mul_ofReal Complex.I (hankelAngle * s) ρ).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
    · dsimp only; congr 2; push_cast; ring
    · push_cast; ring_nf
  have hB := (hB1.add (htr.const_mul ((lam ^ σ : ℝ) : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by dsimp only [Pi.add_apply])
  have hdenD : ((fun r : ℝ ↦ ((t ^ r : ℝ) : ℂ)) *
      fun r : ℝ ↦ Complex.exp (Complex.I * ((hankelAngle * r * s : ℝ) : ℂ)) +
        ((lam ^ σ : ℝ) : ℂ) * ((t ^ r : ℝ) : ℂ)) ρ ≠ 0 := by
    dsimp only [Pi.mul_apply]
    rw [Complex.ofReal_mul (lam ^ σ) (t ^ ρ)] at hdenB
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ρ).ne') hdenB
  refine ((hP.const_mul (Complex.exp (Complex.exp (Complex.I * ((hankelAngle * s : ℝ) : ℂ))))).div
    (htr.mul hB) hdenD).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
  · dsimp only [arcIntegrand, Pi.div_apply, Pi.mul_apply]
    push_cast; ring
  · dsimp only [arcIntegrandDeriv, Pi.mul_apply]
    push_cast; ring

private lemma norm_arcIntegrandDeriv_le {lam σ t ρ s : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ‖arcIntegrandDeriv lam σ t ρ s‖ ≤
      (Real.sqrt 2 * Real.exp 1 *
        ((2 + Real.sqrt 2) * hankelAngle + 1 + Real.sqrt 2)) *
        ((1 + Real.log t) / (lam ^ σ * (t ^ ρ) ^ 2)) := by
  have hθ_abs := abs_hankelAngle_mul_rho_mul_le hρ0 hρ1.le (abs_le.mpr hs)
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ)
  have ht_ne : ((t ^ ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne'
  have hdenB : Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) +
      ((lam ^ σ * t ^ ρ : ℝ) : ℂ) ≠ 0 := by
    simpa using polar_add_ofReal_ne_zero zero_le_one hX hθ_abs
  let E : ℂ := Complex.exp (Complex.exp (Complex.I * ((hankelAngle * s : ℝ) : ℂ)))
  let P : ℂ := Complex.exp (2 * Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ))
  let B : ℂ := Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) +
    ((lam ^ σ * t ^ ρ : ℝ) : ℂ)
  have hB_ne : B ≠ 0 := hdenB
  let B' : ℂ := (Complex.I * ((hankelAngle * s : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) +
    ((lam ^ σ * t ^ ρ * Real.log t : ℝ) : ℂ)
  let M : ℂ := 2 * Complex.I * ((hankelAngle * s : ℝ) : ℂ) - ((Real.log t : ℝ) : ℂ) - B' / B
  have hfac : arcIntegrandDeriv lam σ t ρ s = (E * P / (((t ^ ρ : ℝ) : ℂ) * B)) * M := by
    have : arcIntegrandDeriv lam σ t ρ s =
        (E * ((2 * Complex.I * ((hankelAngle * s : ℝ) : ℂ)) * P) * (((t ^ ρ : ℝ) : ℂ) * B) -
          E * P * (((t ^ ρ * Real.log t : ℝ) : ℂ) * B + ((t ^ ρ : ℝ) : ℂ) * B')) /
        (((t ^ ρ : ℝ) : ℂ) * B) ^ 2 := rfl
    rw [this]
    dsimp only [M]
    field_simp [ht_ne, hB_ne]
    push_cast; ring
  have hE_norm : ‖E‖ ≤ Real.exp 1 := by
    dsimp only [E]
    rw [Complex.norm_exp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    exact Real.exp_le_exp.mpr (Real.cos_le_one _)
  have hB_low1 : lam ^ σ * t ^ ρ / Real.sqrt 2 ≤ ‖B‖ := by
    dsimp only [B]
    simpa [Complex.ofReal_one, one_mul] using
      div_sqrt_two_le_norm_polar_add_ofReal zero_le_one hX hθ_abs
  have hB_low2 : 1 / Real.sqrt 2 ≤ ‖B‖ := inv_sqrt_two_le_norm_exp_add_ofReal hX.le hθ_abs
  have habs_s : |s| ≤ 1 := abs_le.mpr hs
  have hB'_norm : ‖B'‖ ≤ hankelAngle + lam ^ σ * t ^ ρ * Real.log t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hankelAngle_pos, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hX.le (Real.log_nonneg ht.le))]
    nlinarith [hankelAngle_pos]
  have hB'B_norm : ‖B' / B‖ ≤ Real.sqrt 2 * hankelAngle + Real.sqrt 2 * Real.log t := by
    rw [norm_div]
    calc ‖B'‖ / ‖B‖ ≤ (hankelAngle + lam ^ σ * t ^ ρ * Real.log t) / ‖B‖ :=
          div_le_div_of_nonneg_right hB'_norm (norm_nonneg B)
      _ = hankelAngle / ‖B‖ + lam ^ σ * t ^ ρ * Real.log t / ‖B‖ := add_div _ _ _
      _ ≤ hankelAngle / (1 / Real.sqrt 2) +
            lam ^ σ * t ^ ρ * Real.log t / (lam ^ σ * t ^ ρ / Real.sqrt 2) :=
          add_le_add
            (div_le_div_of_nonneg_left hankelAngle_pos.le
              (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)) hB_low2)
            (div_le_div_of_nonneg_left (mul_nonneg hX.le (Real.log_nonneg ht.le))
              (div_pos hX (Real.sqrt_pos.mpr zero_lt_two)) hB_low1)
      _ = Real.sqrt 2 * hankelAngle + Real.sqrt 2 * Real.log t := by
          field_simp [hX.ne', Real.sqrt_ne_zero'.mpr zero_lt_two]
  have hM_norm : ‖M‖ ≤
      ((2 + Real.sqrt 2) * hankelAngle + 1 + Real.sqrt 2) * (1 + Real.log t) := by
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    dsimp only [M]
    have h1 := norm_sub_le
      (2 * Complex.I * ((hankelAngle * s : ℝ) : ℂ) - ((Real.log t : ℝ) : ℂ)) (B' / B)
    have h2 := norm_sub_le (2 * Complex.I * ((hankelAngle * s : ℝ) : ℂ)) ((Real.log t : ℝ) : ℂ)
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hankelAngle_pos, Complex.norm_real,
      Real.norm_of_nonneg hlogt_nn] at h2
    have ha_nn : 0 ≤ (2 + Real.sqrt 2) * hankelAngle :=
      mul_nonneg (by positivity) hankelAngle_pos.le
    nlinarith [hankelAngle_pos, Real.sqrt_nonneg 2]
  have hpre_norm : ‖E * P / (((t ^ ρ : ℝ) : ℂ) * B)‖ ≤
      Real.sqrt 2 * Real.exp 1 / (lam ^ σ * (t ^ ρ) ^ 2) := by
    rw [norm_div, norm_mul, norm_mul, norm_cexp_two_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le ρ)]
    calc ‖E‖ / (t ^ ρ * ‖B‖)
        ≤ Real.exp 1 / (t ^ ρ * (lam ^ σ * t ^ ρ / Real.sqrt 2)) := by gcongr
      _ = Real.sqrt 2 * Real.exp 1 / (lam ^ σ * (t ^ ρ) ^ 2) := by
          field_simp [(Real.rpow_pos_of_pos hlam σ).ne',
            (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne',
            Real.sqrt_ne_zero'.mpr zero_lt_two]
  rw [hfac, norm_mul]
  have hC_nn : 0 ≤ (2 + Real.sqrt 2) * hankelAngle + 1 + Real.sqrt 2 := by
    have := hankelAngle_pos; positivity
  exact (mul_le_mul hpre_norm hM_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_hankelArc {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (hankelArc lam σ t)
      (arcPrefactor lam σ * ∫ s in (-1 : ℝ)..(1 : ℝ), arcIntegrandDeriv lam σ t ρ s) ρ := by
  let U : Set ℝ := Set.Ioo (ρ / 2) ((ρ + 1) / 2)
  have hU_nhds : U ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith) (by linarith)
  have hU_sub : ∀ r ∈ U, 0 < r ∧ r < 1 := fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let rmin : ℝ := ρ / 2
  have hrmin0 : 0 < rmin := by dsimp only [rmin]; linarith
  let C_arc : ℝ := Real.sqrt 2 * Real.exp 1 *
    ((2 + Real.sqrt 2) * hankelAngle + 1 + Real.sqrt 2) *
    ((1 + Real.log t) / (lam ^ σ * (t ^ rmin) ^ 2))
  have hdom : ∀ᵐ s ∂volume, s ∈ Ι (-1 : ℝ) (1 : ℝ) → ∀ r ∈ U,
      ‖arcIntegrandDeriv lam σ t r s‖ ≤ C_arc := by
    filter_upwards with s hs r hr
    obtain ⟨hr0, hr1⟩ := hU_sub r hr
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have htr_lo : t ^ rmin ≤ t ^ r := Real.rpow_le_rpow_of_exponent_le ht.le hr.1.le
    have htrm_pos := Real.rpow_pos_of_pos (zero_lt_one.trans ht) rmin
    have htr_pos := Real.rpow_pos_of_pos (zero_lt_one.trans ht) r
    have hden_lo : lam ^ σ * (t ^ rmin) ^ 2 ≤ lam ^ σ * (t ^ r) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_pos htrm_pos, abs_of_pos htr_pos]; exact htr_lo))
        (Real.rpow_nonneg hlam.le σ)
    have hC0_nn : 0 ≤ Real.sqrt 2 * Real.exp 1 *
        ((2 + Real.sqrt 2) * hankelAngle + 1 + Real.sqrt 2) := by
      have := hankelAngle_pos; positivity
    exact (norm_arcIntegrandDeriv_le hlam ht hr0 hr1 ⟨hs.1.le, hs.2⟩).trans
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by linarith [Real.log_nonneg ht.le]) (by positivity) hden_lo)
        hC0_nn)
  have hint_0 : IntervalIntegrable (arcIntegrand lam σ t ρ) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hθ_abs := abs_hankelAngle_mul_rho_mul_le hρ0 hρ1.le (abs_le.mpr hs)
    have hX : 0 < lam ^ σ * t ^ ρ :=
      mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ)
    have hden : ((t ^ ρ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((hankelAngle * ρ * s : ℝ) : ℂ)) +
          ((lam ^ σ * t ^ ρ : ℝ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne') ?_
      simpa using polar_add_ofReal_ne_zero zero_le_one hX hθ_abs
    exact (((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.exp (Complex.I * ((hankelAngle * x : ℝ) : ℂ))) *
          Complex.exp (2 * Complex.I * ((hankelAngle * ρ * x : ℝ) : ℂ))).continuousAt).div
      ((by fun_prop : Continuous fun x : ℝ ↦
        ((t ^ ρ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((hankelAngle * ρ * x : ℝ) : ℂ)) +
            ((lam ^ σ * t ^ ρ : ℝ) : ℂ))).continuousAt) hden).continuousWithinAt
  have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU_nhds
    (Eventually.of_forall fun _ ↦
      Measurable.aestronglyMeasurable (by unfold arcIntegrand; fun_prop))
    hint_0
    (Measurable.aestronglyMeasurable (by unfold arcIntegrandDeriv; fun_prop))
    hdom (intervalIntegrable_const)
    (by
      filter_upwards with s hs r hr
      obtain ⟨hr0, hr1⟩ := hU_sub r hr
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      exact hasDerivAt_arcIntegrand hlam (zero_lt_one.trans ht) hr0 hr1 ⟨hs.1.le, hs.2⟩)
  have hev_eq : hankelArc lam σ t =ᶠ[𝓝 ρ]
      (fun r ↦ arcPrefactor lam σ * ∫ s in (-1 : ℝ)..(1 : ℝ), arcIntegrand lam σ t r s) := by
    filter_upwards [hU_nhds] with r hr
    obtain ⟨hr0, hr1⟩ := hU_sub r hr
    exact hankelArc_eq_prefactor_mul_integral hlam (zero_lt_one.trans ht) hr0 hr1
  exact (hint_deriv.2.const_mul (arcPrefactor lam σ)).congr_of_eventuallyEq hev_eq

/-- Lemma 3.2 (`main.tex:358-373`), valid for all $t > 1$ with $1 + \ln t$. -/
theorem norm_deriv_hankelArc_le :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      ‖deriv (hankelArc lam σ t) ρ‖ ≤ C * (1 + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2 := by
  have hha := hankelAngle_pos
  let C_arc : ℝ := (hankelAngle / Real.pi) *
    (Real.sqrt 2 * Real.exp 1 * ((2 + Real.sqrt 2) * hankelAngle + 1 + Real.sqrt 2))
  refine ⟨C_arc, by dsimp only [C_arc]; positivity, ?_⟩
  intro lam σ t ρ hlam ht hρ0 hρ1
  rw [(hasDerivAt_hankelArc hlam ht hρ0 hρ1).deriv, norm_mul]
  have hpref_norm : ‖arcPrefactor lam σ‖ = hankelAngle / (2 * Real.pi * lam ^ σ) := by
    dsimp only [arcPrefactor]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hankelAngle_pos.le,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le σ)]
  rw [hpref_norm]
  let M : ℝ := Real.sqrt 2 * Real.exp 1 *
    ((2 + Real.sqrt 2) * hankelAngle + 1 + Real.sqrt 2) *
    ((1 + Real.log t) / (lam ^ σ * (t ^ ρ) ^ 2))
  have hint_le : ‖∫ s in (-1 : ℝ)..(1 : ℝ), arcIntegrandDeriv lam σ t ρ s‖ ≤ M * 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := M) fun s hs ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
        exact norm_arcIntegrandDeriv_le hlam ht hρ0 hρ1 ⟨hs.1.le, hs.2⟩
    rwa [show |(1 : ℝ) - (-1)| = 2 by norm_num] at h
  calc hankelAngle / (2 * Real.pi * lam ^ σ) *
        ‖∫ s in (-1 : ℝ)..(1 : ℝ), arcIntegrandDeriv lam σ t ρ s‖
      ≤ hankelAngle / (2 * Real.pi * lam ^ σ) * (M * 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C_arc * (1 + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2 := by
        dsimp only [C_arc, M]
        field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos hlam σ).ne',
          (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne']

/-- Lemma 3.2 (`main.tex:358-373`), sharp $\ln t$ bound for $t \ge 2$. -/
theorem norm_deriv_hankelArc_le_of_two_le :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 2 ≤ t → 0 < ρ → ρ < 1 →
      ‖deriv (hankelArc lam σ t) ρ‖ ≤ C * Real.log t / (lam ^ σ * t ^ ρ) ^ 2 := by
  obtain ⟨C1, hC1, hbound⟩ := norm_deriv_hankelArc_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C1 * (1 / Real.log 2 + 1), by positivity, fun {lam σ t ρ} hlam ht hρ0 hρ1 ↦ ?_⟩
  have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two ht
  have hfac : 1 + Real.log t ≤ (1 / Real.log 2 + 1) * Real.log t := by
    have : 1 = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
    nlinarith
  calc ‖deriv (hankelArc lam σ t) ρ‖
      ≤ C1 * (1 + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2 := hbound hlam (by linarith) hρ0 hρ1
    _ ≤ C1 * ((1 / Real.log 2 + 1) * Real.log t) / (lam ^ σ * t ^ ρ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC1.le) (sq_nonneg _)
    _ = C1 * (1 / Real.log 2 + 1) * Real.log t / (lam ^ σ * t ^ ρ) ^ 2 := by ring

end HankelArcEstimates

section PrincipalAndRemainderMonotonicity

private lemma hasDerivAt_real_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hreg : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdiff := (Real.differentiableAt_Gamma hreg).hasDerivAt
  have hne : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hdig : Real.digamma x = deriv Real.Gamma x / Real.Gamma x := by
    have h1 := Real.digamma_eq_deriv_log_Gamma hreg
    change Real.digamma x = deriv (fun y ↦ Real.log (Real.Gamma y)) x at h1
    rw [h1, deriv.log (Real.differentiableAt_Gamma hreg) hne]
  have hmul : deriv Real.Gamma x = Real.Gamma x * Real.digamma x := by
    rw [hdig, mul_div_cancel₀ _ hne]
  rwa [← hmul]

/-- Exact $\rho$-derivative of the principal asymptotic term $p(\rho, \sigma, t)$ for
$0 < \rho < 1$ (`main.tex:391-405`). -/
lemma hasDerivAt_mlPrincipalPart {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ1 : ρ < 1) :
    HasDerivAt (mlPrincipalPart lam σ t)
      (-((1 - ρ) * (Real.log t - Real.digamma (2 - ρ)) + 1) /
        (Real.Gamma (2 - ρ) * lam ^ σ * t ^ ρ)) ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hnonpole : ∀ m : ℕ, 1 - ρ ≠ -(m : ℝ) := fun m _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_pos : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos h1ρ
  have hΓ_deriv : HasDerivAt (fun r : ℝ ↦ Real.Gamma (1 - r))
      (-(Real.Gamma (1 - ρ) * Real.digamma (1 - ρ))) ρ := by
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
    simpa [Function.comp_def] using (hasDerivAt_real_Gamma_of_pos h1ρ).comp ρ hsub
  have htr_deriv : HasDerivAt (fun r : ℝ ↦ t ^ r) (t ^ ρ * Real.log t) ρ := by
    simpa [mul_one, mul_comm] using (hasDerivAt_id ρ).const_rpow ht
  have hden_ne : Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ ≠ 0 := by
    have := Real.rpow_pos_of_pos hlam σ
    have := Real.rpow_pos_of_pos ht ρ
    positivity
  have hΓ_rec : Real.Gamma (2 - ρ) = (1 - ρ) * Real.Gamma (1 - ρ) := by
    rw [show (2 - ρ : ℝ) = (1 - ρ) + 1 by ring, Real.Gamma_add_one h1ρ.ne']
  have hψ_rec : Real.digamma (2 - ρ) = Real.digamma (1 - ρ) + 1 / (1 - ρ) := by
    rw [show (2 - ρ : ℝ) = (1 - ρ) + 1 by ring, Real.digamma_apply_add_one hnonpole]
  refine (((hΓ_deriv.mul_const (lam ^ σ)).mul htr_deriv).inv hden_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by rw [mlPrincipalPart_def, one_div]; rfl) |>.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [hΓ_rec, hψ_rec]
  field_simp [h1ρ.ne', hΓ_pos.ne', (Real.rpow_pos_of_pos hlam σ).ne',
    (Real.rpow_pos_of_pos ht ρ).ne']
  ring

/-- Principal part derivative bound (Eqs. (3.6) and (3.10), `main.tex:391-419`). -/
theorem deriv_mlPrincipalPart_le {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 2 ≤ t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (mlPrincipalPart lam σ t) ρ ≤ -(1 / (lam ^ σ * t ^ ρ)) := by
  have ht_pos : 0 < t := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have h2ρ : 0 < 2 - ρ := by linarith
  rw [(hasDerivAt_mlPrincipalPart hlam ht_pos hρ1).deriv]
  have hψ_le : Real.digamma (2 - ρ) ≤ Real.log t :=
    ((Real.strictMonoOn_digamma_Ioi.monotoneOn h2ρ zero_lt_two (by linarith)).trans
      (Real.digamma_le_log_le zero_lt_two).1).trans (Real.log_le_log zero_lt_two ht)
  have hnum_ge : (1 : ℝ) ≤ (1 - ρ) * (Real.log t - Real.digamma (2 - ρ)) + 1 := by
    nlinarith [sub_nonneg.mpr hψ_le]
  have hΓ_pos : 0 < Real.Gamma (2 - ρ) := Real.Gamma_pos_of_pos h2ρ
  have hΓ_le_one : Real.Gamma (2 - ρ) ≤ 1 := by
    have hconv := Real.convexOn_Gamma.2
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      hρ0.le h1ρ.le (by ring : ρ + (1 - ρ) = 1)
    rw [show ρ • (1 : ℝ) + (1 - ρ) • (2 : ℝ) = 2 - ρ by simp; ring,
      smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
    linarith
  have hX_pos : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht_pos ρ)
  have hden_pos : 0 < Real.Gamma (2 - ρ) * lam ^ σ * t ^ ρ := by positivity
  have hden_le : Real.Gamma (2 - ρ) * lam ^ σ * t ^ ρ ≤ lam ^ σ * t ^ ρ := by nlinarith
  have hquot : 1 / (lam ^ σ * t ^ ρ) ≤
      ((1 - ρ) * (Real.log t - Real.digamma (2 - ρ)) + 1) /
        (Real.Gamma (2 - ρ) * lam ^ σ * t ^ ρ) := by
    rw [div_le_div_iff₀ hX_pos hden_pos]; nlinarith
  linarith [neg_div (Real.Gamma (2 - ρ) * lam ^ σ * t ^ ρ)
    ((1 - ρ) * (Real.log t - Real.digamma (2 - ρ)) + 1)]

/-- Real differentiability of $\rho \mapsto q(\rho, \sigma, t)$ on $(0, 1)$ for $t > 1$. -/
lemma differentiableAt_mlRemainderPart {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableAt ℝ (mlRemainderPart lam σ t) ρ := by
  have hp := differentiableAt_hankelRayPlus hlam ht hρ0 hρ1 (σ := σ)
  have hm := differentiableAt_hankelRayMinus hlam ht hρ0 hρ1 (σ := σ)
  have ha := (hasDerivAt_hankelArc (σ := σ) hlam ht hρ0 hρ1).differentiableAt
  rw [show mlRemainderPart lam σ t =
    fun r ↦ hankelRayMinus lam σ t r - hankelRayPlus lam σ t r - hankelArc lam σ t r from
      funext (mlRemainderPart_def lam σ t)]
  exact (hm.sub hp).sub ha

/-- Remainder part $\rho$-derivative bound (Eqs. (3.7) and (3.11), `main.tex:394-431`). -/
theorem norm_deriv_mlRemainderPart_le :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      ‖deriv (mlRemainderPart lam σ t) ρ‖ ≤
        C * ((1 / ρ + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2) := by
  obtain ⟨Cp, hCp, hp⟩ := norm_deriv_hankelRayPlus_le
  obtain ⟨Cm, hCm, hm⟩ := norm_deriv_hankelRayMinus_le
  obtain ⟨Ca, hCa, ha⟩ := norm_deriv_hankelArc_le
  refine ⟨Cm + Cp + Ca, by positivity, fun {lam σ t ρ} hlam ht hρ0 hρ1 ↦ ?_⟩
  have hdiff_p := differentiableAt_hankelRayPlus hlam ht hρ0 hρ1 (σ := σ)
  have hdiff_m := differentiableAt_hankelRayMinus hlam ht hρ0 hρ1 (σ := σ)
  have hdiff_a := (hasDerivAt_hankelArc (σ := σ) hlam ht hρ0 hρ1).differentiableAt
  have hderiv_eq : deriv (mlRemainderPart lam σ t) ρ =
      deriv (hankelRayMinus lam σ t) ρ - deriv (hankelRayPlus lam σ t) ρ -
        deriv (hankelArc lam σ t) ρ := by
    rw [show mlRemainderPart lam σ t =
      ((hankelRayMinus lam σ t - hankelRayPlus lam σ t) - hankelArc lam σ t) from
        funext fun r ↦ mlRemainderPart_def lam σ t r,
      deriv_sub (hdiff_m.sub hdiff_p) hdiff_a, deriv_sub hdiff_m hdiff_p]
  have h1_le_inv : (1 : ℝ) ≤ 1 / ρ := (one_le_div hρ0).mpr hρ1.le
  have h1 := hm (σ := σ) hlam ht hρ0 hρ1
  have h2 := hp (σ := σ) hlam ht hρ0 hρ1
  have h3 : ‖deriv (hankelArc lam σ t) ρ‖ ≤
      Ca * (1 / ρ + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2 :=
    (ha hlam ht hρ0 hρ1).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCa.le) (sq_nonneg _))
  have htri1 : ‖deriv (mlRemainderPart lam σ t) ρ‖ ≤
      ‖deriv (hankelRayMinus lam σ t) ρ - deriv (hankelRayPlus lam σ t) ρ‖ +
        ‖deriv (hankelArc lam σ t) ρ‖ := by rw [hderiv_eq]; exact norm_sub_le _ _
  have htri2 := norm_sub_le (deriv (hankelRayMinus lam σ t) ρ) (deriv (hankelRayPlus lam σ t) ρ)
  linarith [show Cm / (lam ^ σ * t ^ ρ) ^ 2 * (1 / ρ + Real.log t) +
      Cp / (lam ^ σ * t ^ ρ) ^ 2 * (1 / ρ + Real.log t) +
      Ca * (1 / ρ + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2 =
      (Cm + Cp + Ca) * ((1 / ρ + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2) by ring]

private lemma real_Gamma_lower_bound_of_ge_one :
    ∃ m > 0, ∀ {y x : ℝ}, 1 ≤ y → y ≤ x → m * Real.Gamma y ≤ Real.Gamma x := by
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2))
    (fun y (hy : y ∈ Set.Icc (1 : ℝ) 2) ↦
      (hasDerivAt_real_Gamma_of_pos (by linarith [hy.1])).continuousAt.continuousWithinAt)
  let m : ℝ := min (Real.Gamma y₀) 1
  have hm_pos : 0 < m := lt_min (Real.Gamma_pos_of_pos (by linarith [hy₀.1])) zero_lt_one
  have hm_le_one : m ≤ 1 := min_le_right _ _
  have hGamma_le_one_icc : ∀ z ∈ Set.Icc (1 : ℝ) 2, Real.Gamma z ≤ 1 := fun z hz ↦ by
    have hconv := Real.convexOn_Gamma.2
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by linarith [hz.2] : 0 ≤ 2 - z) (by linarith [hz.1] : 0 ≤ z - 1)
      (by ring : (2 - z) + (z - 1) = 1)
    rw [show (2 - z) • (1 : ℝ) + (z - 1) • (2 : ℝ) = z by simp; ring,
      smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
    linarith
  have hmono_two : MonotoneOn Real.Gamma (Set.Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun z (hz : 2 ≤ z) ↦
        (hasDerivAt_real_Gamma_of_pos (by linarith)).continuousAt.continuousWithinAt)
      (fun z hz ↦ ?_)
      (fun z hz ↦ ?_)
    · rw [interior_Ici] at hz
      have hz2 : 2 < z := Set.mem_Ioi.mp hz
      exact (hasDerivAt_real_Gamma_of_pos (by linarith)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hz
      have hz2 : 2 < z := Set.mem_Ioi.mp hz
      rw [(hasDerivAt_real_Gamma_of_pos (by linarith)).deriv]
      have hψ := (Real.digamma_le_log_le (by linarith : 0 < z - 1)).2
      rw [sub_add_cancel] at hψ
      exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        ((Real.log_nonneg (by linarith)).trans hψ)
  refine ⟨m, hm_pos, fun {y x} hy1 hyx ↦ ?_⟩
  rcases le_or_gt 2 y with hy2 | hy2
  · exact (mul_le_mul_of_nonneg_right hm_le_one
      (Real.Gamma_pos_of_pos (by linarith)).le).trans ((one_mul _).trans_le
        (hmono_two hy2 (hy2.trans hyx) hyx))
  · rcases le_or_gt x 2 with hx2 | hx2
    · exact ((mul_le_mul_of_nonneg_left (hGamma_le_one_icc y ⟨hy1, hy2.le⟩)
        hm_pos.le).trans_eq (mul_one _)).trans ((min_le_left _ _).trans (hmin ⟨hy1.trans hyx, hx2⟩))
    · calc m * Real.Gamma y ≤ 1 * Real.Gamma y :=
            mul_le_mul_of_nonneg_right hm_le_one (Real.Gamma_pos_of_pos (by linarith)).le
        _ ≤ 1 := by rw [one_mul]; exact hGamma_le_one_icc y ⟨hy1, hy2.le⟩
        _ = Real.Gamma 2 := Real.Gamma_two.symm
        _ ≤ Real.Gamma x := hmono_two (le_refl 2) hx2.le hx2.le

/-- Real differentiability of $r \mapsto E_r(-\lambda^\sigma t^r)$ at every $r_0 > 0$. -/
lemma differentiableAt_mittagLefflerOne_neg_rpow {lam σ t r₀ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hr₀ : 0 < r₀) :
    DifferentiableAt ℝ (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r)) r₀ := by
  let U : Set ℝ := Set.Ioo (r₀ / 2) (r₀ + 1)
  let rmin : ℝ := r₀ / 2
  let rmax : ℝ := r₀ + 1
  have hrmin_pos : 0 < rmin := by dsimp only [rmin]; linarith
  let R : ℝ := lam ^ σ * max (t ^ rmin) (t ^ rmax)
  have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos hlam σ)
    (lt_max_of_lt_left (Real.rpow_pos_of_pos ht rmin))
  obtain ⟨m, hm_pos, hm_bound⟩ := real_Gamma_lower_bound_of_ge_one
  let g : ℕ → ℝ → ℂ := fun n r ↦
    ((-lam ^ σ * t ^ r : ℝ) : ℂ) ^ n / Complex.Gamma ((r : ℂ) * (n : ℂ) + 1)
  let g' : ℕ → ℝ → ℂ := fun n r ↦
    ((n : ℂ) * ((-lam ^ σ * t ^ r : ℝ) : ℂ) ^ n *
      (((Real.log t : ℝ) : ℂ) - Complex.digamma ((r : ℂ) * (n : ℂ) + 1))) /
      Complex.Gamma ((r : ℂ) * (n : ℂ) + 1)
  let u : ℕ → ℝ := fun n ↦
    ((|Real.log t| + (r₀ + 3)) / m) *
      ((4 * R) ^ n / ‖Complex.Gamma ((rmin : ℂ) * (n : ℂ) + 1)‖)
  have hu_sum : Summable u :=
    (Complex.summable_pow_div_norm_Gamma
      (by simp [hrmin_pos] : 0 < (rmin : ℂ).re) (1 : ℂ)
      (mul_nonneg (by norm_num) hR_pos.le)).mul_left _
  have hg_diff : ∀ n : ℕ, ∀ r ∈ U, HasDerivAt (g n) (g' n r) r := by
    intro n r hr
    have htr : HasDerivAt (fun x : ℝ ↦ ((-lam ^ σ * t ^ x : ℝ) : ℂ))
        ((-lam ^ σ * (t ^ r * Real.log t) : ℝ) : ℂ) r := by
      have h1 := ((hasDerivAt_id r).const_rpow ht).const_mul (-lam ^ σ)
      simpa [Function.comp_def, mul_one, mul_comm] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h1
    have hnum : HasDerivAt (fun x : ℝ ↦ ((-lam ^ σ * t ^ x : ℝ) : ℂ) ^ n)
        ((n : ℂ) * ((-lam ^ σ * t ^ r : ℝ) : ℂ) ^ n * ((Real.log t : ℝ) : ℂ)) r := by
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using hasDerivAt_const r (1 : ℂ)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        refine (htr.pow (k + 1)).congr_deriv ?_
        simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ']
        push_cast; ring
    have hw_real : HasDerivAt (fun x : ℝ ↦ x * (n : ℝ) + 1) (n : ℝ) r := by
      simpa using ((hasDerivAt_id r).mul_const (n : ℝ)).add_const (1 : ℝ)
    have hw_pos : 0 < r * (n : ℝ) + 1 := by
      nlinarith [hr.1, Nat.cast_nonneg (α := ℝ) n]
    have hΓ_real : HasDerivAt (fun x : ℝ ↦ Complex.Gamma ((x : ℂ) * (n : ℂ) + 1))
        (((Real.Gamma (r * (n : ℝ) + 1) * Real.digamma (r * (n : ℝ) + 1) *
          (n : ℝ) : ℝ) : ℂ)) r := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_real_Gamma_of_pos hw_pos).comp r hw_real)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_def, Complex.ofRealCLM_apply]
      rw [show (x : ℂ) * (n : ℂ) + 1 = ((x * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal]
    have hden_ne : Complex.Gamma ((r : ℂ) * (n : ℂ) + 1) ≠ 0 := by
      rw [show (r : ℂ) * (n : ℂ) + 1 = ((r * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hw_pos).ne'
    refine (hnum.div hΓ_real hden_ne).congr_deriv ?_
    dsimp only [g']
    rw [show (r : ℂ) * (n : ℂ) + 1 = ((r * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.digamma_ofReal]
    have hΓ_ne : ((Real.Gamma (r * (n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hw_pos).ne'
    push_cast; field_simp [hΓ_ne]
  have hg'_bound : ∀ n : ℕ, ∀ r ∈ U, ‖g' n r‖ ≤ u n := by
    intro n r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hz_norm : ‖((-lam ^ σ * t ^ r : ℝ) : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos hlam σ), abs_of_pos (Real.rpow_pos_of_pos ht r)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlam.le σ)
      rcases le_or_gt 1 t with ht1 | ht1
      · exact (Real.rpow_le_rpow_of_exponent_le ht1 hr.2.le).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1.le hr.1.le).trans (le_max_left _ _)
    have hx_ge1 : 1 ≤ r * (n : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hψ_bound : ‖((Real.log t : ℝ) : ℂ) - Complex.digamma ((r : ℂ) * (n : ℂ) + 1)‖ ≤
        (|Real.log t| + (r₀ + 3)) * ((n : ℝ) + 1) := by
      rw [show (r : ℂ) * (n : ℂ) + 1 = ((r * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.digamma_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hψ_diff := Real.abs_digamma_sub_log_le (by linarith : 0 < r * (n : ℝ) + 1)
      have hlog_le : 0 ≤ Real.log (r * (n : ℝ) + 1) := Real.log_nonneg hx_ge1
      have hlog_ub : Real.log (r * (n : ℝ) + 1) ≤ r * (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h1 := abs_sub_abs_le_abs_sub (Real.digamma (r * (n : ℝ) + 1))
        (Real.log (r * (n : ℝ) + 1))
      have hinv1 : 1 / (r * (n : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr hx_ge1
      rw [abs_of_nonneg hlog_le] at h1
      have := mul_le_mul_of_nonneg_right hr.2.le (Nat.cast_nonneg (α := ℝ) n)
      have habs_tri := abs_sub (Real.log t) (Real.digamma (r * (n : ℝ) + 1))
      nlinarith [abs_nonneg (Real.log t), Nat.cast_nonneg (α := ℝ) n]
    have hΓ_low : m * ‖Complex.Gamma ((rmin : ℂ) * (n : ℂ) + 1)‖ ≤
        ‖Complex.Gamma ((r : ℂ) * (n : ℂ) + 1)‖ := by
      rw [show (rmin : ℂ) * (n : ℂ) + 1 = ((rmin * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        show (r : ℂ) * (n : ℂ) + 1 = ((r * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
      exact hm_bound (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        (add_le_add_left (mul_le_mul_of_nonneg_right hr.1.le (Nat.cast_nonneg n)) 1)
    have hn_pow : (n : ℝ) * ((n : ℝ) + 1) * R ^ n ≤ (4 * R) ^ n := by
      have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2n : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      calc (n : ℝ) * ((n : ℝ) + 1) * R ^ n
          ≤ (2 ^ n) * (2 ^ n) * R ^ n := by gcongr
        _ = (4 * R) ^ n := by
            rw [mul_pow, mul_pow, ← mul_assoc, ← mul_pow]
            norm_num
            dsimp only [R]; ring
    have hden_pos1 : 0 < m * ‖Complex.Gamma ((rmin : ℂ) * (n : ℂ) + 1)‖ := by
      rw [show (rmin : ℂ) * (n : ℂ) + 1 = ((rmin * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
      exact mul_pos hm_pos (Real.Gamma_pos_of_pos (by positivity))
    dsimp only [g', u]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc (n : ℝ) * ‖((-lam ^ σ * t ^ r : ℝ) : ℂ)‖ ^ n *
          ‖((Real.log t : ℝ) : ℂ) - Complex.digamma ((r : ℂ) * (n : ℂ) + 1)‖ /
          ‖Complex.Gamma ((r : ℂ) * (n : ℂ) + 1)‖
        ≤ (n : ℝ) * R ^ n * ((|Real.log t| + (r₀ + 3)) * ((n : ℝ) + 1)) /
            (m * ‖Complex.Gamma ((rmin : ℂ) * (n : ℂ) + 1)‖) := by gcongr
      _ = ((|Real.log t| + (r₀ + 3)) / m) *
            (((n : ℝ) * ((n : ℝ) + 1) * R ^ n) / ‖Complex.Gamma ((rmin : ℂ) * (n : ℂ) + 1)‖) := by
          ring
      _ ≤ ((|Real.log t| + (r₀ + 3)) / m) *
            ((4 * R) ^ n / ‖Complex.Gamma ((rmin : ℂ) * (n : ℂ) + 1)‖) := by gcongr
  have hg0 : Summable fun n ↦ g n r₀ :=
    (Complex.summable_norm_mittagLeffler_term
      (by simp [hr₀] : 0 < (r₀ : ℂ).re) (1 : ℂ) ((-lam ^ σ * t ^ r₀ : ℝ) : ℂ)).of_norm
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum
    (isOpen_Ioo : IsOpen U) (isPreconnected_Ioo : IsPreconnected U)
    hg_diff hg'_bound ⟨by change r₀ / 2 < r₀; linarith, by change r₀ < r₀ + 1; linarith⟩
    hg0 ⟨by change r₀ / 2 < r₀; linarith, by change r₀ < r₀ + 1; linarith⟩
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r₀ htsum_deriv).differentiableAt
    |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [Real.mittagLefflerOne_def, Real.mittagLeffler_def, Complex.mittagLeffler_def]
  simp only [Complex.ofReal_one]; congr 1 with n

/-- Positivity and strict negativity of the $\rho$-derivative of $E_\rho(-\lambda^\sigma t^\rho)$
for $t \ge T_0$ (Lemma 3.3, `main.tex:389-450`). -/
theorem deriv_mittagLefflerOne_rho_neg_of_threshold {lam₁ σ ρ₀ : ℝ}
    (hlam₁ : 0 < lam₁) (hσ : 0 < σ) (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ < 1) :
    ∃ T₀ ≥ 2, ∀ {lam t ρ : ℝ}, lam₁ ≤ lam → T₀ ≤ t → ρ ∈ Set.Icc ρ₀ 1 →
      0 < Real.mittagLefflerOne ρ (-lam ^ σ * t ^ ρ) ∧
        (ρ < 1 → deriv (fun r ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r)) ρ < 0) := by
  obtain ⟨C, hC, hrem⟩ := norm_deriv_mlRemainderPart_le
  have hρ₀_ne : ρ₀ ≠ 0 := hρ₀0.ne'
  have hlog_lim : Tendsto (fun t : ℝ ↦ Real.log t / t ^ ρ₀) atTop (𝓝 0) := by
    have hhalf_pos : 0 < ρ₀ / 2 := by linarith
    have hlim_rhs : Tendsto (fun t : ℝ ↦ (2 / ρ₀) * t ^ (-(ρ₀ / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := 2 / ρ₀)).mul (tendsto_rpow_neg_atTop hhalf_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg ht.le) (Real.rpow_nonneg (zero_le_one.trans ht.le) ρ₀)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hth_pos : 0 < t ^ (ρ₀ / 2) := Real.rpow_pos_of_pos ht_pos _
      rw [show t ^ ρ₀ = t ^ (ρ₀ / 2) * t ^ (ρ₀ / 2) by
        rw [← Real.rpow_add ht_pos]; congr 1; ring]
      calc Real.log t / (t ^ (ρ₀ / 2) * t ^ (ρ₀ / 2))
          ≤ ((1 / (ρ₀ / 2)) * t ^ (ρ₀ / 2)) / (t ^ (ρ₀ / 2) * t ^ (ρ₀ / 2)) :=
            div_le_div_of_nonneg_right (log_le_mul_rpow ht hhalf_pos)
              (mul_nonneg hth_pos.le hth_pos.le)
        _ = (2 / ρ₀) * t ^ (-(ρ₀ / 2)) := by
            rw [Real.rpow_neg ht_pos.le]; field_simp [hρ₀_ne, hth_pos.ne']
  have hlim : Tendsto (fun t : ℝ ↦ C * (1 / ρ₀ + Real.log t) / t ^ ρ₀) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ C / ρ₀) atTop (𝓝 (C / ρ₀))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hρ₀0))
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ C) atTop (𝓝 C)).mul hlog_lim
    rw [show (fun t : ℝ ↦ C * (1 / ρ₀ + Real.log t) / t ^ ρ₀) =
      fun t : ℝ ↦ (C / ρ₀) * (t ^ ρ₀)⁻¹ + C * (Real.log t / t ^ ρ₀) from by ext t; ring]
    simpa using h1.add h2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (lam₁ ^ σ)
    (Real.rpow_pos_of_pos hlam₁ σ))
  refine ⟨max T₁ 2, le_max_right T₁ 2, fun {lam t ρ} hlam ht hρ ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht2 : 2 ≤ t := (le_max_right T₁ 2).trans ht
  have ht_pos : 0 < t := by linarith
  have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
  have hX_pos : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam_pos σ) (Real.rpow_pos_of_pos ht_pos ρ)
  refine ⟨?_, fun hρ_lt1 ↦ ?_⟩
  · rw [Real.mittagLefflerOne_def, show -lam ^ σ * t ^ ρ = -(lam ^ σ * t ^ ρ) by ring]
    exact Real.mittagLeffler_neg_pos hρ0 hρ.2 hρ.2 hX_pos.le
  · have hdiff_p :=
      (hasDerivAt_mlPrincipalPart (σ := σ) hlam_pos ht_pos hρ_lt1).differentiableAt
    have hrem_diff := differentiableAt_mlRemainderPart (σ := σ) hlam_pos
      (by linarith : (1 : ℝ) < t) hρ0 hρ_lt1
    have hre_hasDeriv : HasDerivAt (fun r ↦ (mlRemainderPart lam σ t r).re)
        (deriv (mlRemainderPart lam σ t) ρ).re ρ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ hrem_diff.hasDerivAt
    have hev : (fun r ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r)) =ᶠ[𝓝 ρ]
        (fun r ↦ mlPrincipalPart lam σ t r + (mlRemainderPart lam σ t r).re) := by
      filter_upwards [Ioo_mem_nhds hρ0 hρ_lt1] with r hr
      exact (mittagLefflerOne_neg_eq_principal_add_remainder hlam_pos ht_pos hr.1 hr.2).1
    rw [hev.deriv_eq]
    change deriv (mlPrincipalPart lam σ t + fun r ↦ (mlRemainderPart lam σ t r).re) ρ < 0
    rw [deriv_add hdiff_p hre_hasDeriv.differentiableAt, hre_hasDeriv.deriv]
    have hre_le := (Complex.re_le_norm _).trans
      (hrem (σ := σ) hlam_pos (by linarith : (1 : ℝ) < t) hρ0 hρ_lt1)
    have hp_bound := deriv_mlPrincipalPart_le (σ := σ) hlam_pos ht2 hρ0 hρ_lt1
    have h1_le : 1 / ρ ≤ 1 / ρ₀ := one_div_le_one_div_of_le hρ₀0 hρ.1
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have ht_mono : t ^ ρ₀ ≤ t ^ ρ := Real.rpow_le_rpow_of_exponent_le (by linarith) hρ.1
    have hlam_mono : lam₁ ^ σ ≤ lam ^ σ := Real.rpow_le_rpow hlam₁.le hlam hσ.le
    have hT₁_bound := hT₁ t ((le_max_left T₁ 2).trans ht)
    have htρ₀_pos : 0 < t ^ ρ₀ := Real.rpow_pos_of_pos ht_pos ρ₀
    rw [div_lt_iff₀ htρ₀_pos] at hT₁_bound
    have hnum_neg : C * (1 / ρ + Real.log t) < lam ^ σ * t ^ ρ := by
      have h1 : C * (1 / ρ + Real.log t) ≤ C * (1 / ρ₀ + Real.log t) := by gcongr
      have h2 : lam₁ ^ σ * t ^ ρ₀ ≤ lam ^ σ * t ^ ρ :=
        mul_le_mul hlam_mono ht_mono htρ₀_pos.le (Real.rpow_nonneg hlam_pos.le σ)
      linarith
    calc deriv (mlPrincipalPart lam σ t) ρ + (deriv (mlRemainderPart lam σ t) ρ).re
        ≤ -(1 / (lam ^ σ * t ^ ρ)) + C * ((1 / ρ + Real.log t) / (lam ^ σ * t ^ ρ) ^ 2) :=
          add_le_add hp_bound hre_le
      _ = (C * (1 / ρ + Real.log t) - lam ^ σ * t ^ ρ) / (lam ^ σ * t ^ ρ) ^ 2 := by
          field_simp [hX_pos.ne']; ring
      _ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hnum_neg) (sq_pos_of_pos hX_pos)

/-- Strict monotonicity of $\rho \mapsto E_\rho(-\lambda^\sigma t^\rho)$ on $[\rho_0, 1]$ for
$t \ge T_0$ (Lemma 3.3, `main.tex:389-397`). -/
theorem exists_threshold_strictAntiOn_mittagLefflerOne {lam₁ σ ρ₀ : ℝ}
    (hlam₁ : 0 < lam₁) (hσ : 0 < σ) (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ < 1) :
    ∃ T₀ ≥ 2, ∀ {lam t : ℝ}, lam₁ ≤ lam → T₀ ≤ t →
      (∀ ρ ∈ Set.Icc ρ₀ 1, 0 < Real.mittagLefflerOne ρ (-lam ^ σ * t ^ ρ)) ∧
        StrictAntiOn (fun r ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r)) (Set.Icc ρ₀ 1) := by
  obtain ⟨T₀, hT₀, hmain⟩ := deriv_mittagLefflerOne_rho_neg_of_threshold hlam₁ hσ hρ₀0 hρ₀1
  refine ⟨T₀, hT₀, fun {lam t} hlam ht ↦ ⟨fun ρ hρ ↦ (hmain hlam ht hρ).1, ?_⟩⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc ρ₀ 1)
    (fun r hr ↦ (differentiableAt_mittagLefflerOne_neg_rpow (hlam₁.trans_le hlam)
      (by linarith) (hρ₀0.trans_le hr.1)).continuousAt.continuousWithinAt)
    fun r hr ↦ ?_
  rw [interior_Icc] at hr
  exact (hmain hlam ht ⟨hr.1.le, hr.2.le⟩).2 hr.2

end PrincipalAndRemainderMonotonicity

section SigmaDerivativeEstimate

private noncomputable def raySigmaIntegrand (ε lam t ρ s r : ℝ) : ℂ :=
  (r : ℂ) *
    Complex.exp (((r ^ (1 / ρ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
    Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) /
    ((ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) * ((lam ^ s : ℝ) : ℂ) *
      ((r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
        ((lam ^ s * t ^ ρ : ℝ) : ℂ)))

private noncomputable def raySigmaIntegrandDeriv (ε lam t ρ s r : ℝ) : ℂ :=
  -((Real.log lam : ℝ) : ℂ) *
    ((r : ℂ) *
      Complex.exp (((r ^ (1 / ρ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
      Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) *
      ((r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
        ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ))) /
    ((ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) * ((lam ^ s : ℝ) : ℂ) *
      ((r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
        ((lam ^ s * t ^ ρ : ℝ) : ℂ)) ^ 2)

private lemma hasDerivAt_raySigmaIntegrand {ε lam t ρ s r : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 1 < r) :
    HasDerivAt (fun x : ℝ ↦ raySigmaIntegrand ε lam t ρ x r)
      (raySigmaIntegrandDeriv ε lam t ρ s r) s := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hθ_abs := ray_sector_abs_le hε hρ0 hρ1.le
  have hX : 0 < lam ^ s * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam s) (Real.rpow_pos_of_pos ht ρ)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have ht_ne : ((t ^ ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ρ).ne'
  have hlams_ne : ((lam ^ s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam s).ne'
  have hdenB := polar_add_ofReal_ne_zero hr_pos.le hX hθ_abs
  have hden_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero hρ_ne ht_ne) hlams_ne) hdenB
  have hlams_deriv := hasDerivAt_ofReal_rpow hlam s
  have hB_deriv : HasDerivAt
      (fun x : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
        ((lam ^ x * t ^ ρ : ℝ) : ℂ))
      ((lam ^ s * Real.log lam * t ^ ρ : ℝ) : ℂ) s := by
    exact ((hlams_deriv.mul_const ((t ^ ρ : ℝ) : ℂ)).const_add
      ((r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only; push_cast; rfl) |>.congr_deriv
      (by push_cast; rfl)
  have hD_deriv := (hlams_deriv.const_mul ((ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ))).mul hB_deriv
  let numC : ℂ := (r : ℂ) *
    Complex.exp (((r ^ (1 / ρ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
    Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ))
  refine ((hasDerivAt_const s numC).div hD_deriv hden_ne).congr_deriv ?_
  dsimp only [raySigmaIntegrandDeriv, numC, Pi.mul_apply]
  push_cast; field_simp [hρ_ne, ht_ne, hlams_ne, hdenB]; ring

private lemma norm_raySigmaIntegrandDeriv_le {ε lam t ρ s r : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 1 < r) :
    ‖raySigmaIntegrandDeriv ε lam t ρ s r‖ ≤
      (Real.sqrt 2 * (1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2)) *
        (|Real.log lam| / (lam ^ s * t ^ ρ) ^ 2) *
        (r * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)) / ρ) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hθ_abs := ray_sector_abs_le hε hρ0 hρ1.le
  have htr_pos : 0 < t ^ ρ := Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ
  have hX : 0 < lam ^ s * t ^ ρ := mul_pos (Real.rpow_pos_of_pos hlam s) htr_pos
  let B : ℂ := (r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
    ((lam ^ s * t ^ ρ : ℝ) : ℂ)
  have hB1 : lam ^ s * t ^ ρ / Real.sqrt 2 ≤ ‖B‖ :=
    div_sqrt_two_le_norm_polar_add_ofReal hr_pos.le hX hθ_abs
  have hB2 : Real.sqrt (1 - 1 / Real.sqrt 2) * r ≤ ‖B‖ :=
    c1_mul_le_norm_polar_add_ofReal hr_pos.le hX.le hθ_abs
  have hc1 : 0 < Real.sqrt (1 - 1 / Real.sqrt 2) := ray_sector_c1_pos
  have hnumB_le : ‖(r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
      ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ)‖ ≤
      (1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2) * ‖B‖ := by
    have htri : ‖(r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
          ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ)‖ ≤ r + 2 * (lam ^ s * t ^ ρ) := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have hr_le : r ≤ (1 / Real.sqrt (1 - 1 / Real.sqrt 2)) * ‖B‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc1]; linarith
    have hX_le : lam ^ s * t ^ ρ ≤ Real.sqrt 2 * ‖B‖ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)] at hB1; linarith
    calc ‖(r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
          ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ)‖
        ≤ r + 2 * (lam ^ s * t ^ ρ) := htri
      _ ≤ (1 / Real.sqrt (1 - 1 / Real.sqrt 2)) * ‖B‖ + 2 * (Real.sqrt 2 * ‖B‖) := by linarith
      _ = (1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2) * ‖B‖ := by ring
  dsimp only [raySigmaIntegrandDeriv]
  rw [norm_div, norm_mul, norm_neg, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    norm_cexp_rpow_polar hε, norm_cexp_two_I_mul_ofReal, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hρ0.le,
    Complex.norm_real, Real.norm_of_nonneg htr_pos.le,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le s)]
  have hB_pos : 0 < ‖B‖ := lt_of_lt_of_le (div_pos hX (Real.sqrt_pos.mpr zero_lt_two)) hB1
  calc |Real.log lam| * (r * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)) *
          ‖(r : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
            ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ)‖) /
        (ρ * t ^ ρ * lam ^ s * ‖B‖ ^ 2)
      ≤ |Real.log lam| * (r * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)) *
          ((1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2) * ‖B‖)) /
        (ρ * t ^ ρ * lam ^ s * ‖B‖ ^ 2) := by gcongr
    _ = |Real.log lam| * (r * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)) *
          (1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2)) /
        (ρ * t ^ ρ * lam ^ s * ‖B‖) := by
          field_simp [hB_pos.ne', hρ0.ne', htr_pos.ne', (Real.rpow_pos_of_pos hlam s).ne']
    _ ≤ |Real.log lam| * (r * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)) *
          (1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2)) /
        (ρ * t ^ ρ * lam ^ s * (lam ^ s * t ^ ρ / Real.sqrt 2)) := by
          gcongr
    _ = (Real.sqrt 2 * (1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2)) *
          (|Real.log lam| / (lam ^ s * t ^ ρ) ^ 2) *
          (r * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)) / ρ) := by
          field_simp [hρ0.ne', htr_pos.ne', (Real.rpow_pos_of_pos hlam s).ne',
            Real.sqrt_ne_zero'.mpr zero_lt_two]

private lemma norm_deriv_sigma_hankelRay_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      DifferentiableAt ℝ (fun s ↦ hankelRay ε lam s t ρ) σ ∧
        ‖deriv (fun s ↦ hankelRay ε lam s t ρ) σ‖ ≤ C * |Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2 := by
  have hc1 : 0 < Real.sqrt (1 - 1 / Real.sqrt 2) := ray_sector_c1_pos
  let C0 : ℝ := Real.sqrt 2 * (1 / Real.sqrt (1 - 1 / Real.sqrt 2) + 2 * Real.sqrt 2)
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  let I_ray : ℝ := ∫ u in Set.Ioi (1 : ℝ), u ^ (1 : ℝ) * Real.exp (-(u / Real.sqrt 2))
  have hI_int := integrableOn_rpow_exp_neg_div_sqrt2 zero_lt_one
  have hI_nn : 0 ≤ I_ray := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
    have : 0 ≤ u := zero_le_one.trans hu.le; positivity
  refine ⟨C0 / (2 * Real.pi) * (I_ray + 1), by positivity, fun {lam σ t ρ} hlam ht hρ0 hρ1 ↦ ?_⟩
  let U : Set ℝ := Set.Ioo (σ - 1) (σ + 1)
  have hU_nhds : U ∈ 𝓝 σ := Ioo_mem_nhds (by linarith) (by linarith)
  let lmin : ℝ := min (lam ^ (σ - 1)) (lam ^ (σ + 1))
  have hlmin_pos : 0 < lmin := lt_min (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos hlam _)
  have htr_pos : 0 < t ^ ρ := Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ
  have hbase_r := integrableOn_rpow_exp_neg_rpow_Ioi (one_div_pos.mpr hρ0) zero_lt_one
  let dom : ℝ → ℝ := fun r : ℝ ↦
    (C0 * (|Real.log lam| / (lmin * t ^ ρ) ^ 2) / ρ) *
      (r ^ (1 : ℝ) * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)))
  have hdom : ∀ᵐ r ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ s ∈ U,
      ‖raySigmaIntegrandDeriv ε lam t ρ s r‖ ≤ dom r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r) s hs
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hlams_ge : lmin ≤ lam ^ s := by
      rcases le_or_gt 1 lam with hlam1 | hlam1
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le hlam1 hs.1.le)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hlam hlam1.le hs.2.le)
    have hX_le : (lmin * t ^ ρ) ^ 2 ≤ (lam ^ s * t ^ ρ) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_pos (mul_pos hlmin_pos htr_pos),
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos hlam s) htr_pos)]
        exact mul_le_mul_of_nonneg_right hlams_ge htr_pos.le)
    have hdiv_le := div_le_div_of_nonneg_left (abs_nonneg (Real.log lam))
      (pow_pos (mul_pos hlmin_pos htr_pos) 2) hX_le
    refine (norm_raySigmaIntegrandDeriv_le hε hlam ht hρ0 hρ1 hr).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv_le hC0_pos.le) (by positivity)).trans_eq ?_
    dsimp only [dom]; rw [Real.rpow_one]; ring
  have hint_s0 : IntegrableOn (raySigmaIntegrand ε lam t ρ σ) (Set.Ioi 1) := by
    refine ((integrableOn_rayIntegrand (σ := σ) hε hlam ht hρ0 hρ1).const_mul
      ((1 / lam ^ σ : ℝ) : ℂ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    rw [rayIntegrand_def]
    dsimp only [raySigmaIntegrand]
    have hlam_ne : ((lam ^ σ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam σ).ne'
    push_cast; field_simp [hlam_ne]
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (1 : ℝ))) hU_nhds
    (Eventually.of_forall fun _ ↦
      Measurable.aestronglyMeasurable (by unfold raySigmaIntegrand; fun_prop))
    hint_s0
    (Measurable.aestronglyMeasurable (by unfold raySigmaIntegrandDeriv; fun_prop))
    hdom (hbase_r.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr _ _
      exact hasDerivAt_raySigmaIntegrand hε hlam (zero_lt_one.trans ht) hρ0 hρ1 hr)
  let pre : ℂ := 1 / (2 * (Real.pi : ℂ) * Complex.I)
  have heq_fn : (fun s ↦ pre * ∫ r in Set.Ioi (1 : ℝ), raySigmaIntegrand ε lam t ρ s r) =
      fun s ↦ hankelRay ε lam s t ρ := by
    ext s
    rw [hankelRay_eq_prefactor_mul_integral hε hlam (zero_lt_one.trans ht) hρ0 hρ1]
    rw [rayPrefactor_def]
    simp_rw [rayIntegrand_def]
    dsimp only [pre, raySigmaIntegrand]
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1 with r
    have hlam_ne : ((lam ^ s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam s).ne'
    field_simp [hlam_ne]
  have hderiv_ray : HasDerivAt (fun s ↦ hankelRay ε lam s t ρ)
      (pre * ∫ r in Set.Ioi (1 : ℝ), raySigmaIntegrandDeriv ε lam t ρ σ r) σ := by
    rw [← heq_fn]; exact hint_deriv.2.const_mul pre
  refine ⟨hderiv_ray.differentiableAt, ?_⟩
  rw [hderiv_ray.deriv, norm_mul]
  have hpre_norm : ‖pre‖ = 1 / (2 * Real.pi) := by
    dsimp only [pre]
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  let g_r : ℝ → ℝ := fun r : ℝ ↦
    C0 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2) *
      (r * Real.exp (-(r ^ (1 / ρ) / Real.sqrt 2)) / ρ)
  have hg_r_int : IntegrableOn g_r (Set.Ioi 1) := by
    refine (hbase_r.const_mul (C0 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2) / ρ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    dsimp only [g_r]; rw [Real.rpow_one]; ring
  have hderiv_int : IntegrableOn (fun r ↦ ‖raySigmaIntegrandDeriv ε lam t ρ σ r‖) (Set.Ioi 1) := by
    refine hg_r_int.mono' (Measurable.aestronglyMeasurable
      (by unfold raySigmaIntegrandDeriv; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_norm]; exact norm_raySigmaIntegrandDeriv_le hε hlam ht hρ0 hρ1 hr
  have hint_le : ‖∫ r in Set.Ioi (1 : ℝ), raySigmaIntegrandDeriv ε lam t ρ σ r‖ ≤
      ∫ r in Set.Ioi (1 : ℝ), g_r r :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hderiv_int hg_r_int measurableSet_Ioi fun r hr ↦
        norm_raySigmaIntegrandDeriv_le hε hlam ht hρ0 hρ1 hr)
  have hrpow_le : ∫ r in Set.Ioi (1 : ℝ), g_r r ≤
      C0 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2) * I_ray := by
    refine (integral_rpow_subst_Ioi_le hρ0 hg_r_int (hI_int.const_mul _)
      fun u (hu : 1 < u) ↦ ?_).trans_eq (integral_const_mul _ _)
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hup_inv : (u ^ ρ) ^ (1 / ρ) = u := by
      rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel hρ0.ne', Real.rpow_one]
    have hcomb : u ^ (ρ - 1) * u ^ ρ = u ^ (2 * ρ - 1) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    have h2ρ1 : u ^ (2 * ρ - 1) ≤ u ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
    dsimp only [g_r]; rw [hup_inv]
    have hsimp : ρ * u ^ (ρ - 1) *
        (C0 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2) *
          (u ^ ρ * Real.exp (-(u / Real.sqrt 2)) / ρ)) =
        C0 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2) *
          (u ^ (2 * ρ - 1) * Real.exp (-(u / Real.sqrt 2))) := by
      rw [← hcomb]; field_simp [hρ0.ne']
    rw [hsimp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2ρ1 (Real.exp_nonneg _)) (by positivity)
  rw [hpre_norm]
  calc 1 / (2 * Real.pi) * ‖∫ r in Set.Ioi (1 : ℝ), raySigmaIntegrandDeriv ε lam t ρ σ r‖
      ≤ 1 / (2 * Real.pi) * (C0 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2) * I_ray) :=
        mul_le_mul_of_nonneg_left (hint_le.trans hrpow_le) (by positivity)
    _ ≤ 1 / (2 * Real.pi) * (C0 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2) * (I_ray + 1)) := by
        gcongr; linarith
    _ = C0 / (2 * Real.pi) * (I_ray + 1) * |Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2 := by ring

private noncomputable def arcSigmaIntegrand (lam t ρ s r : ℝ) : ℂ :=
  Complex.exp (Complex.exp (Complex.I * ((hankelAngle * r : ℝ) : ℂ))) *
    Complex.exp (2 * Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) /
    (((t ^ ρ : ℝ) : ℂ) * ((lam ^ s : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
        ((lam ^ s * t ^ ρ : ℝ) : ℂ)))

private noncomputable def arcSigmaIntegrandDeriv (lam t ρ s r : ℝ) : ℂ :=
  -((Real.log lam : ℝ) : ℂ) *
    (Complex.exp (Complex.exp (Complex.I * ((hankelAngle * r : ℝ) : ℂ))) *
      Complex.exp (2 * Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
        ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ))) /
    (((t ^ ρ : ℝ) : ℂ) * ((lam ^ s : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
        ((lam ^ s * t ^ ρ : ℝ) : ℂ)) ^ 2)

private lemma norm_deriv_sigma_hankelArc_le :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      DifferentiableAt ℝ (fun s ↦ hankelArc lam s t ρ) σ ∧
        ‖deriv (fun s ↦ hankelArc lam s t ρ) σ‖ ≤ C * |Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2 := by
  have hha := hankelAngle_pos
  let C_arc : ℝ := (hankelAngle / Real.pi) * (6 * Real.exp 1)
  refine ⟨C_arc, by dsimp only [C_arc]; positivity, ?_⟩
  intro lam σ t ρ hlam ht hρ0 hρ1
  let U : Set ℝ := Set.Ioo (σ - 1) (σ + 1)
  have hU_nhds : U ∈ 𝓝 σ := Ioo_mem_nhds (by linarith) (by linarith)
  let lmin : ℝ := min (lam ^ (σ - 1)) (lam ^ (σ + 1))
  have hlmin_pos : 0 < lmin := lt_min (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos hlam _)
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have htr_pos : 0 < t ^ ρ := Real.rpow_pos_of_pos ht_pos ρ
  have ht_ne : ((t ^ ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr_pos.ne'
  have hbound_point : ∀ s r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 →
      ‖arcSigmaIntegrandDeriv lam t ρ s r‖ ≤
        6 * Real.exp 1 * (|Real.log lam| / (lam ^ s * t ^ ρ) ^ 2) := by
    intro s r hr
    have hθ_abs := abs_hankelAngle_mul_rho_mul_le hρ0 hρ1.le (abs_le.mpr hr)
    have hX : 0 < lam ^ s * t ^ ρ := mul_pos (Real.rpow_pos_of_pos hlam s) htr_pos
    let B : ℂ := Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
      ((lam ^ s * t ^ ρ : ℝ) : ℂ)
    have hB1 : lam ^ s * t ^ ρ / Real.sqrt 2 ≤ ‖B‖ := by
      dsimp only [B]
      simpa [Complex.ofReal_one, one_mul] using
        div_sqrt_two_le_norm_polar_add_ofReal zero_le_one hX hθ_abs
    have hB2 : 1 / Real.sqrt 2 ≤ ‖B‖ := inv_sqrt_two_le_norm_exp_add_ofReal hX.le hθ_abs
    have hnumB_le : ‖Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
        ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ)‖ ≤ 3 * Real.sqrt 2 * ‖B‖ := by
      have htri : ‖Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
            ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ)‖ ≤ 1 + 2 * (lam ^ s * t ^ ρ) := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        ring
      have h1_le : 1 ≤ Real.sqrt 2 * ‖B‖ := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)] at hB2; linarith
      have hX_le : lam ^ s * t ^ ρ ≤ Real.sqrt 2 * ‖B‖ := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)] at hB1; linarith
      linarith
    have hE_norm : ‖Complex.exp (Complex.exp (Complex.I * ((hankelAngle * r : ℝ) : ℂ)))‖ ≤
        Real.exp 1 := by
      rw [Complex.norm_exp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      exact Real.exp_le_exp.mpr (Real.cos_le_one _)
    dsimp only [arcSigmaIntegrandDeriv]
    rw [norm_div, norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, norm_cexp_two_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_of_nonneg htr_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le s)]
    have hB_pos : 0 < ‖B‖ := lt_of_lt_of_le (div_pos hX (Real.sqrt_pos.mpr zero_lt_two)) hB1
    calc |Real.log lam| * (‖Complex.exp (Complex.exp (Complex.I * ((hankelAngle * r : ℝ) : ℂ)))‖ *
            ‖Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
              ((2 * lam ^ s * t ^ ρ : ℝ) : ℂ)‖) /
          (t ^ ρ * lam ^ s * ‖B‖ ^ 2)
        ≤ |Real.log lam| * (Real.exp 1 * (3 * Real.sqrt 2 * ‖B‖)) /
          (t ^ ρ * lam ^ s * ‖B‖ ^ 2) := by gcongr
      _ = |Real.log lam| * (Real.exp 1 * (3 * Real.sqrt 2)) / (t ^ ρ * lam ^ s * ‖B‖) := by
          field_simp [hB_pos.ne', htr_pos.ne', (Real.rpow_pos_of_pos hlam s).ne']
      _ ≤ |Real.log lam| * (Real.exp 1 * (3 * Real.sqrt 2)) /
          (t ^ ρ * lam ^ s * (lam ^ s * t ^ ρ / Real.sqrt 2)) := by
          gcongr
      _ = 6 * Real.exp 1 * (|Real.log lam| / (lam ^ s * t ^ ρ) ^ 2) := by
          have h1 : Real.sqrt 2 * (3 * Real.sqrt 2) = 6 := by nlinarith [Real.sq_sqrt zero_le_two]
          field_simp [htr_pos.ne', (Real.rpow_pos_of_pos hlam s).ne',
            Real.sqrt_ne_zero'.mpr zero_lt_two]
          nlinarith [abs_nonneg (Real.log lam), Real.exp_nonneg 1]
  have hdiff_point : ∀ s r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun x : ℝ ↦ arcSigmaIntegrand lam t ρ x r)
        (arcSigmaIntegrandDeriv lam t ρ s r) s := by
    intro s r hr
    have hθ_abs := abs_hankelAngle_mul_rho_mul_le hρ0 hρ1.le (abs_le.mpr hr)
    have hX : 0 < lam ^ s * t ^ ρ := mul_pos (Real.rpow_pos_of_pos hlam s) htr_pos
    have hlams_ne : ((lam ^ s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam s).ne'
    have hdenB : Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
        ((lam ^ s * t ^ ρ : ℝ) : ℂ) ≠ 0 := by
      simpa using polar_add_ofReal_ne_zero zero_le_one hX hθ_abs
    have hden_ne := mul_ne_zero (mul_ne_zero ht_ne hlams_ne) hdenB
    have hlams_deriv := hasDerivAt_ofReal_rpow hlam s
    have hB_deriv : HasDerivAt
        (fun x : ℝ ↦ Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
          ((lam ^ x * t ^ ρ : ℝ) : ℂ))
        ((lam ^ s * Real.log lam * t ^ ρ : ℝ) : ℂ) s :=
      ((hlams_deriv.mul_const ((t ^ ρ : ℝ) : ℂ)).const_add
        (Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only; push_cast; rfl) |>.congr_deriv
        (by push_cast; rfl)
    let numC : ℂ := Complex.exp (Complex.exp (Complex.I * ((hankelAngle * r : ℝ) : ℂ))) *
      Complex.exp (2 * Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ))
    refine ((hasDerivAt_const s numC).div
      ((hlams_deriv.const_mul ((t ^ ρ : ℝ) : ℂ)).mul hB_deriv) hden_ne).congr_deriv ?_
    dsimp only [arcSigmaIntegrandDeriv, numC, Pi.mul_apply]
    push_cast; field_simp [ht_ne, hlams_ne, hdenB]; ring
  let M_dom : ℝ := 6 * Real.exp 1 * (|Real.log lam| / (lmin * t ^ ρ) ^ 2)
  have hdom : ∀ᵐ r ∂volume, r ∈ Ι (-1 : ℝ) (1 : ℝ) → ∀ s ∈ U,
      ‖arcSigmaIntegrandDeriv lam t ρ s r‖ ≤ M_dom := by
    filter_upwards with r hr s hs
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
    have hlams_ge : lmin ≤ lam ^ s := by
      rcases le_or_gt 1 lam with hlam1 | hlam1
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le hlam1 hs.1.le)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hlam hlam1.le hs.2.le)
    have hX_le : (lmin * t ^ ρ) ^ 2 ≤ (lam ^ s * t ^ ρ) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_pos (mul_pos hlmin_pos htr_pos),
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos hlam s) htr_pos)]
        exact mul_le_mul_of_nonneg_right hlams_ge htr_pos.le)
    exact (hbound_point s r ⟨hr.1.le, hr.2⟩).trans
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (mul_pos hlmin_pos htr_pos) 2) hX_le)
        (by positivity))
  have hint_0 : IntervalIntegrable (arcSigmaIntegrand lam t ρ σ) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
    have hθ_abs := abs_hankelAngle_mul_rho_mul_le hρ0 hρ1.le (abs_le.mpr hr)
    have hX : 0 < lam ^ σ * t ^ ρ := mul_pos (Real.rpow_pos_of_pos hlam σ) htr_pos
    have hlams_ne : ((lam ^ σ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam σ).ne'
    have hden : ((t ^ ρ : ℝ) : ℂ) * ((lam ^ σ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
          ((lam ^ σ * t ^ ρ : ℝ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ht_ne hlams_ne) ?_
      simpa using polar_add_ofReal_ne_zero zero_le_one hX hθ_abs
    have hnum_c : Continuous (fun r : ℝ ↦
        Complex.exp (Complex.exp (Complex.I * ((hankelAngle * r : ℝ) : ℂ))) *
          Complex.exp (2 * Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ))) := by fun_prop
    have hden_c : Continuous (fun r : ℝ ↦
        ((t ^ ρ : ℝ) : ℂ) * ((lam ^ σ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((hankelAngle * ρ * r : ℝ) : ℂ)) +
            ((lam ^ σ * t ^ ρ : ℝ) : ℂ))) := by fun_prop
    exact (hnum_c.continuousAt.div hden_c.continuousAt hden).continuousWithinAt
  have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU_nhds
    (Eventually.of_forall fun _ ↦
      Measurable.aestronglyMeasurable (by unfold arcSigmaIntegrand; fun_prop))
    hint_0
    (Measurable.aestronglyMeasurable (by unfold arcSigmaIntegrandDeriv; fun_prop))
    hdom (intervalIntegrable_const)
    (by
      filter_upwards with s hs r hr
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      exact hdiff_point r s ⟨hs.1.le, hs.2⟩)
  let pre : ℂ := (hankelAngle : ℂ) / (2 * (Real.pi : ℂ))
  have heq_fn : (fun s ↦ pre * ∫ r in (-1 : ℝ)..(1 : ℝ), arcSigmaIntegrand lam t ρ s r) =
      fun s ↦ hankelArc lam s t ρ := by
    ext s
    rw [hankelArc_eq_prefactor_mul_integral hlam ht_pos hρ0 hρ1]
    dsimp only [pre, arcPrefactor, arcIntegrand, arcSigmaIntegrand]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hlam_ne : ((lam ^ s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam s).ne'
    field_simp [hlam_ne]
  have hderiv_arc : HasDerivAt (fun s ↦ hankelArc lam s t ρ)
      (pre * ∫ r in (-1 : ℝ)..(1 : ℝ), arcSigmaIntegrandDeriv lam t ρ σ r) σ := by
    rw [← heq_fn]; exact hint_deriv.2.const_mul pre
  refine ⟨hderiv_arc.differentiableAt, ?_⟩
  rw [hderiv_arc.deriv, norm_mul]
  have hpre_norm : ‖pre‖ = hankelAngle / (2 * Real.pi) := by
    dsimp only [pre]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hankelAngle_pos.le,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  let M_σ : ℝ := 6 * Real.exp 1 * (|Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2)
  have hint_le : ‖∫ r in (-1 : ℝ)..(1 : ℝ), arcSigmaIntegrandDeriv lam t ρ σ r‖ ≤ M_σ * 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := M_σ) fun r hr ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
        exact hbound_point σ r ⟨hr.1.le, hr.2⟩
    rwa [show |(1 : ℝ) - (-1)| = 2 by norm_num] at h
  rw [hpre_norm]
  calc hankelAngle / (2 * Real.pi) *
        ‖∫ r in (-1 : ℝ)..(1 : ℝ), arcSigmaIntegrandDeriv lam t ρ σ r‖
      ≤ hankelAngle / (2 * Real.pi) * (M_σ * 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C_arc * |Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2 := by
        dsimp only [C_arc, M_σ]; field_simp [Real.pi_ne_zero]

/-- Quadratic-decay $\sigma$-derivative bound for the Hankel remainder $q(\rho, \sigma, t)$
(refining Lemma 3.4, `main.tex:452-470`). -/
lemma norm_deriv_sigma_mlRemainderPart_le_sq :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      ‖deriv (fun s ↦ mlRemainderPart lam s t ρ) σ‖ ≤
        C * |Real.log lam| / (lam ^ (2 * σ) * (t ^ ρ) ^ 2) := by
  obtain ⟨Cr, hCr, hr⟩ := norm_deriv_sigma_hankelRay_le (ε := 1) (Or.inl rfl)
  obtain ⟨Cl, hCl, hl⟩ := norm_deriv_sigma_hankelRay_le (ε := -1) (Or.inr rfl)
  obtain ⟨Ca, hCa, ha⟩ := norm_deriv_sigma_hankelArc_le
  refine ⟨Cl + Cr + Ca, by positivity, fun {lam σ t ρ} hlam ht hρ0 hρ1 ↦ ?_⟩
  obtain ⟨hdiff_r, hbound_r⟩ := hr (σ := σ) hlam ht hρ0 hρ1
  obtain ⟨hdiff_l, hbound_l⟩ := hl (σ := σ) hlam ht hρ0 hρ1
  obtain ⟨hdiff_a, hbound_a⟩ := ha (σ := σ) hlam ht hρ0 hρ1
  have hdiff_p : DifferentiableAt ℝ (fun s ↦ hankelRayPlus lam s t ρ) σ := by
    rwa [show (fun s ↦ hankelRayPlus lam s t ρ) = fun s ↦ hankelRay 1 lam s t ρ from
      funext fun s ↦ congrFun (hankelRayPlus_eq lam s t) ρ]
  have hdiff_m : DifferentiableAt ℝ (fun s ↦ hankelRayMinus lam s t ρ) σ := by
    rwa [show (fun s ↦ hankelRayMinus lam s t ρ) = fun s ↦ hankelRay (-1) lam s t ρ from
      funext fun s ↦ congrFun (hankelRayMinus_eq lam s t) ρ]
  have hderiv_eq : deriv (fun s ↦ mlRemainderPart lam s t ρ) σ =
      deriv (fun s ↦ hankelRayMinus lam s t ρ) σ -
        deriv (fun s ↦ hankelRayPlus lam s t ρ) σ -
        deriv (fun s ↦ hankelArc lam s t ρ) σ := by
    rw [show (fun s ↦ mlRemainderPart lam s t ρ) =
      ((fun s ↦ hankelRayMinus lam s t ρ) - (fun s ↦ hankelRayPlus lam s t ρ)) -
        (fun s ↦ hankelArc lam s t ρ) from
        funext fun s ↦ mlRemainderPart_def lam s t ρ,
      deriv_sub (hdiff_m.sub hdiff_p) hdiff_a, deriv_sub hdiff_m hdiff_p]
  have heq_p : deriv (fun s ↦ hankelRayPlus lam s t ρ) σ =
      deriv (fun s ↦ hankelRay 1 lam s t ρ) σ := by
    congr 1 with s; exact congrFun (hankelRayPlus_eq lam s t) ρ
  have heq_m : deriv (fun s ↦ hankelRayMinus lam s t ρ) σ =
      deriv (fun s ↦ hankelRay (-1) lam s t ρ) σ := by
    congr 1 with s; exact congrFun (hankelRayMinus_eq lam s t) ρ
  have hden_eq : (lam ^ σ * t ^ ρ) ^ 2 = lam ^ (2 * σ) * (t ^ ρ) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (lam ^ σ) 2, ← Real.rpow_mul hlam.le,
      show σ * (2 : ℕ) = 2 * σ by push_cast; ring]
  have htri1 : ‖deriv (fun s ↦ mlRemainderPart lam s t ρ) σ‖ ≤
      ‖deriv (fun s ↦ hankelRayMinus lam s t ρ) σ -
        deriv (fun s ↦ hankelRayPlus lam s t ρ) σ‖ +
        ‖deriv (fun s ↦ hankelArc lam s t ρ) σ‖ := by rw [hderiv_eq]; exact norm_sub_le _ _
  have htri2 := norm_sub_le (deriv (fun s ↦ hankelRayMinus lam s t ρ) σ)
    (deriv (fun s ↦ hankelRayPlus lam s t ρ) σ)
  rw [heq_p, heq_m] at htri1 htri2
  calc ‖deriv (fun s ↦ mlRemainderPart lam s t ρ) σ‖
      ≤ Cl * |Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2 +
          Cr * |Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2 +
          Ca * |Real.log lam| / (lam ^ σ * t ^ ρ) ^ 2 := by linarith
    _ = (Cl + Cr + Ca) * |Real.log lam| / (lam ^ (2 * σ) * (t ^ ρ) ^ 2) := by
        rw [hden_eq]; ring

/-- Remainder part $\sigma$-derivative estimate (Lemma 3.4, Eq. (3.13),
`main.tex:452-470`). -/
theorem norm_deriv_sigma_mlRemainderPart_lt :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → lam ≠ 1 → 1 < t → 0 < ρ → ρ < 1 →
      ‖deriv (fun s ↦ mlRemainderPart lam s t ρ) σ‖ <
        C * |Real.log lam| / (lam ^ (2 * σ) * t ^ ρ) := by
  obtain ⟨C, hC, hsq⟩ := norm_deriv_sigma_mlRemainderPart_le_sq
  refine ⟨C, hC, fun {lam σ t ρ} hlam hlam1 ht hρ0 hρ1 ↦ ?_⟩
  have hlog_pos : 0 < |Real.log lam| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hlam hlam1)
  have htr_gt1 : 1 < t ^ ρ := Real.one_lt_rpow ht hρ0
  have htr_pos : 0 < t ^ ρ := zero_lt_one.trans htr_gt1
  have hlam2σ_pos : 0 < lam ^ (2 * σ) := Real.rpow_pos_of_pos hlam (2 * σ)
  have hden_lt : lam ^ (2 * σ) * t ^ ρ < lam ^ (2 * σ) * (t ^ ρ) ^ 2 :=
    mul_lt_mul_of_pos_left (by nlinarith) hlam2σ_pos
  exact (hsq hlam ht hρ0 hρ1).trans_lt
    (div_lt_div_of_pos_left (by positivity) (mul_pos hlam2σ_pos htr_pos) hden_lt)

/-- Real differentiability of $s \mapsto q(\rho, s, t)$ for $0 < \rho < 1$ and $t > 1$. -/
lemma differentiableAt_sigma_mlRemainderPart {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableAt ℝ (fun s ↦ mlRemainderPart lam s t ρ) σ := by
  obtain ⟨_, _, hr⟩ := norm_deriv_sigma_hankelRay_le (ε := 1) (Or.inl rfl)
  obtain ⟨_, _, hl⟩ := norm_deriv_sigma_hankelRay_le (ε := -1) (Or.inr rfl)
  obtain ⟨_, _, ha⟩ := norm_deriv_sigma_hankelArc_le
  have hdiff_p : DifferentiableAt ℝ (fun s ↦ hankelRayPlus lam s t ρ) σ := by
    have := (hr (σ := σ) hlam ht hρ0 hρ1).1
    rwa [show (fun s ↦ hankelRayPlus lam s t ρ) = fun s ↦ hankelRay 1 lam s t ρ from
      funext fun s ↦ congrFun (hankelRayPlus_eq lam s t) ρ]
  have hdiff_m : DifferentiableAt ℝ (fun s ↦ hankelRayMinus lam s t ρ) σ := by
    have := (hl (σ := σ) hlam ht hρ0 hρ1).1
    rwa [show (fun s ↦ hankelRayMinus lam s t ρ) = fun s ↦ hankelRay (-1) lam s t ρ from
      funext fun s ↦ congrFun (hankelRayMinus_eq lam s t) ρ]
  rw [show (fun s ↦ mlRemainderPart lam s t ρ) =
    fun s ↦ hankelRayMinus lam s t ρ - hankelRayPlus lam s t ρ - hankelArc lam s t ρ from
      funext fun s ↦ mlRemainderPart_def lam s t ρ]
  exact (hdiff_m.sub hdiff_p).sub (ha (σ := σ) hlam ht hρ0 hρ1).1

end SigmaDerivativeEstimate

end Papers.arxiv_2404_10403
