module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.QuadrantRotation
public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FourierCosine
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_00096.Defs

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.KelvinBridge
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Quadrant Contour Rotation and Closed-Form Salpeter Propagators (`arXiv:2407.00096v1`)

Contour rotation, timelike/spacelike integrals, massless limit, `K₁`/`H₁^(1)` closed forms
(`kowalski_besselK_fourier_cosine`, `besselK_to_hankelH1_eq`, `tendsto_besselK_add_I_mul_of_pos`),
and `1 / |x - t|` light-cone asymptotics (`src/appx2_integral_transform.tex`,
`src/03_Salpeter_Hamiltonian.tex` 102–275), verified under standard Lean axioms.

Repairs and refutations of source discrepancies (`src/appx2_integral_transform.tex` missing
`i R exp(i θ)` arc Jacobian and pointwise `Re Φ → -∞` sufficiency; `src/03_Salpeter_Hamiltonian.tex`
`-m t` vs `+i m t` in `eq:Phi_SHamiltonian`, and swapped Q1/Q4 and `p → ±i q` prose labels) are
documented in `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2407_00096
open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

private lemma tendsto_nhdsGT_zero_of_cont {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : Continuous f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds
private lemma real_pi_ne_zero : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
private lemma integral_ofReal_eq {f : ℝ → ℝ} {s : Set ℝ} :
    (∫ q in s, (f q : ℂ)) = ((∫ q in s, f q : ℝ) : ℂ) := by
  rw [← RCLike.ofReal_eq_complex_ofReal, integral_ofReal]

/-! ### Section 1: Quadrant Contour Rotation Theorems and Counterexamples -/

/-- First-quadrant contour rotation for `z ↦ exp (Φ z)` under ray integrability and arc decay. -/
theorem firstQuadrant_cexp_transform {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΦ : DifferentiableOn ℂ Φ U) (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ exp (Φ (p : ℂ))) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ exp (Φ (I * (q : ℂ)))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦ R * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (Φ ((R : ℂ) * exp (I * (θ : ℂ)))).re) atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (p : ℂ)) = I * ∫ q in Ioi (0 : ℝ), exp (Φ (I * (q : ℂ))) := by
  simpa only [zero_add] using Complex.firstQuadrant_cexp_integral_eq hU hΦ (δ := 0)
    (by simpa using h_sub) (by simpa using h_re) (by simpa using h_im) (by simpa using h_arc)

/-- First-quadrant contour rotation for `z ↦ exp (Φ z)` under uniform linear real-part decay. -/
theorem firstQuadrant_cexp_transform_of_re_le {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΦ : DifferentiableOn ℂ Φ U) (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * exp (I * (θ : ℂ)) ∈ U) {C c R₀ : ℝ} (hc : 0 < c) (h_decay : ∀ R : ℝ, R₀ ≤ R →
      ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), (Φ ((R : ℂ) * exp (I * (θ : ℂ)))).re ≤ C - c * R) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (p : ℂ)) = I * ∫ q in Ioi (0 : ℝ), exp (Φ (I * (q : ℂ))) := by
  simpa only [zero_add] using Complex.firstQuadrant_cexp_integral_eq_of_re_le hU hΦ (δ := 0)
    (by simpa using h_sub) hc (by simpa using h_decay)

/-- Fourth-quadrant contour rotation for `z ↦ exp (Φ z)` under ray integrability and arc decay. -/
theorem fourthQuadrant_cexp_transform {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΦ : DifferentiableOn ℂ Φ U) (h_sub : ∀ r : ℝ, 0 ≤ r →
      ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ), (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ exp (Φ (p : ℂ))) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ exp (Φ (-I * (q : ℂ)))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦ R * ∫ θ in (-(Real.pi / 2))..(0 : ℝ),
      Real.exp (Φ ((R : ℂ) * exp (I * (θ : ℂ)))).re) atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (p : ℂ)) = -I * ∫ q in Ioi (0 : ℝ), exp (Φ (-I * (q : ℂ))) := by
  simpa only [zero_add, zero_sub, neg_mul] using Complex.fourthQuadrant_cexp_integral_eq hU hΦ
    (δ := 0) (by simpa using h_sub) (by simpa using h_re)
    (by simpa only [zero_sub, neg_mul] using h_im) (by simpa using h_arc)

/-- Fourth-quadrant contour rotation for `z ↦ exp (Φ z)` under uniform linear real-part decay. -/
theorem fourthQuadrant_cexp_transform_of_re_le {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΦ : DifferentiableOn ℂ Φ U) (h_sub : ∀ r : ℝ, 0 ≤ r →
      ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ), (r : ℂ) * exp (I * (θ : ℂ)) ∈ U) {C c R₀ : ℝ}
    (hc : 0 < c) (h_decay : ∀ R : ℝ, R₀ ≤ R → ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ),
      (Φ ((R : ℂ) * exp (I * (θ : ℂ)))).re ≤ C - c * R) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (p : ℂ)) = -I * ∫ q in Ioi (0 : ℝ), exp (Φ (-I * (q : ℂ))) := by
  simpa only [zero_add, zero_sub, neg_mul] using Complex.fourthQuadrant_cexp_integral_eq_of_re_le
    hU hΦ (δ := 0) (by simpa using h_sub) hc (by simpa using h_decay)

/-- Omitting `i * R * exp (i * θ)` along the Q1 circular arc breaks Cauchy's identity. -/
theorem appx2_firstQuadrant_arc_missing_jacobian_ne_zero :
    (∫ _p in (0 : ℝ)..1, exp (0 : ℂ)) + (∫ _θ in (0 : ℝ)..(Real.pi / 2), exp (0 : ℂ)) +
      (∫ _q in (1 : ℝ)..0, exp (0 : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith [Real.pi_pos]

/-- Omitting `i * R * exp (i * θ)` along the Q4 circular arc breaks Cauchy's identity. -/
theorem appx2_fourthQuadrant_arc_missing_jacobian_ne_zero :
    (∫ _p in (0 : ℝ)..1, exp (0 : ℂ)) + (∫ _θ in (0 : ℝ)..(-(Real.pi / 2)), exp (0 : ℂ)) +
      (∫ _q in (-1 : ℝ)..0, exp (0 : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

/-- Pointwise divergence `(Φ (R * exp (I * θ))).re → -∞` on every ray `θ ∈ [-π/2, π/2]` does
not imply ray integrability or vanishing outer arc integrals. -/
theorem appx2_pointwise_re_tendsto_atBot_counterexample :
    let Φ : ℂ → ℂ := fun z ↦ -Complex.log (z + 1)
    let U : Set ℂ := {z : ℂ | -1 < z.re}
    IsOpen U ∧ DifferentiableOn ℂ Φ U ∧
      (∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        (r : ℂ) * exp (I * (θ : ℂ)) ∈ U) ∧
      (∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        Tendsto (fun R : ℝ ↦ (Φ ((R : ℂ) * exp (I * (θ : ℂ)))).re) atTop atBot) ∧
      (¬ IntegrableOn (fun p : ℝ ↦ exp (Φ (p : ℂ))) (Ioi 0)) ∧
      (¬ IntegrableOn (fun q : ℝ ↦ exp (Φ (I * (q : ℂ)))) (Ioi 0)) ∧
      (¬ IntegrableOn (fun q : ℝ ↦ exp (Φ (-I * (q : ℂ)))) (Ioi 0)) ∧
      Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), (I * (R : ℂ) * exp (I * (θ : ℂ))) *
        exp (Φ ((R : ℂ) * exp (I * (θ : ℂ))))) atTop (𝓝 (I * ((Real.pi / 2 : ℝ) : ℂ))) ∧
      Tendsto (fun R : ℝ ↦ ∫ θ in (-(Real.pi / 2))..(0 : ℝ), (I * (R : ℂ) * exp (I * (θ : ℂ))) *
        exp (Φ ((R : ℂ) * exp (I * (θ : ℂ))))) atTop (𝓝 (I * ((Real.pi / 2 : ℝ) : ℂ))) ∧
      (I * ((Real.pi / 2 : ℝ) : ℂ) ≠ 0) := by
  intro Φ U; let ray (r θ : ℝ) : ℂ := (r : ℂ) * exp (I * (θ : ℂ))
  have hmem {z : ℂ} (hz : z ∈ U) : z + 1 ∈ slitPlane := mem_slitPlane_iff.mpr <|
    Or.inl (by simp only [add_re, one_re]; linarith [show -1 < z.re from hz])
  have hre (r θ : ℝ) : (ray r θ).re = r * Real.cos θ := by
    simp [ray, mul_comm I _, exp_ofReal_mul_I, cos_ofReal_re]
  have h_sub (r : ℝ) (_ : 0 ≤ r) (θ : ℝ) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      ray r θ ∈ U := by change -1 < _; rw [hre]; nlinarith [Real.cos_nonneg_of_mem_Icc hθ]
  have h_norm {R θ : ℝ} (hR : 0 ≤ R) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      R ≤ ‖ray R θ + 1‖ := le_of_sq_le_sq (by
    rw [← normSq_eq_norm_sq, normSq_add, normSq_one, normSq_eq_norm_sq, map_one, mul_one, hre,
      show ‖ray R θ‖ = R by simp [ray, abs_of_nonneg hR]]
    nlinarith [mul_nonneg hR (Real.cos_nonneg_of_mem_Icc hθ)]) (norm_nonneg _)
  have h_exp {z : ℂ} (hz : z ∈ U) : exp (Φ z) = (z + 1)⁻¹ := by
    dsimp [Φ]; rw [exp_neg, exp_log (slitPlane_ne_zero (hmem hz))]
  have hΦ : DifferentiableOn ℂ Φ U := fun z hz ↦
    ((differentiableAt_id.add_const 1).clog (hmem hz)).neg.differentiableWithinAt
  have h_not (s : ℂ) (hs : ‖s‖ = 1) (hsre : 0 ≤ s.re)
      (hint : IntegrableOn (fun q : ℝ ↦ exp (Φ (s * (q : ℂ)))) (Ioi 0)) : False := by
    refine absurd ((integrableOn_Ioi_rpow_iff zero_lt_one).mp (((hint.mono_set (Ioi_subset_Ioi
      zero_le_one)).norm.const_mul 2).mono'
      (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_)) (by norm_num)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 1 < q)
    have hU : s * (q : ℂ) ∈ U := by change -1 < _; simp; nlinarith
    have h1 : ‖s * (q : ℂ) + 1‖ ≤ 2 * q := (norm_add_le _ 1).trans <| by
      simp [hs, abs_of_pos (zero_lt_one.trans hq)]; linarith
    rw [h_exp hU, norm_inv, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    linarith [inv_anti₀ (norm_pos_iff.mpr (slitPlane_ne_zero (hmem hU))) h1,
      show (2 * q)⁻¹ = q⁻¹ / 2 by ring]
  have h_arc (θ₁ θ₂ : ℝ) (hθ : θ₁ ≤ θ₂) (hsub : Icc θ₁ θ₂ ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      Tendsto (fun R : ℝ ↦ ∫ θ in θ₁..θ₂, (I * ray R θ) * exp (Φ (ray R θ))) atTop
        (𝓝 (I * ((θ₂ - θ₁ : ℝ) : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ ((tendsto_const_nhds (x := θ₂ - θ₁)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hray : Continuous (ray R) := by dsimp [ray]; fun_prop
    have hc : ContinuousOn (fun θ ↦ (I * ray R θ) * exp (Φ (ray R θ))) (Icc θ₁ θ₂) :=
      (continuousOn_const.mul hray.continuousOn).mul (hΦ.cexp.continuousOn.comp hray.continuousOn
        fun θ h ↦ h_sub R hR0.le θ (hsub h))
    rw [show I * ((θ₂ - θ₁ : ℝ) : ℂ) = ∫ _θ in θ₁..θ₂, I by simp [mul_comm],
      ← intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc hθ) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R⁻¹) fun θ hθ' ↦ ?_
      ).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hθ), div_eq_inv_mul]; rfl)
    rw [uIoc_of_le hθ] at hθ'; have hU := h_sub R hR0.le θ (hsub (Ioc_subset_Icc_self hθ'))
    rw [h_exp hU, show (I * ray R θ) * (ray R θ + 1)⁻¹ - I = -I * (ray R θ + 1)⁻¹ by
      have := slitPlane_ne_zero (hmem hU); field_simp [this]; ring, norm_mul, norm_neg, norm_I,
      one_mul, norm_inv]; exact inv_anti₀ hR0 (h_norm hR0.le (hsub (Ioc_subset_Icc_self hθ')))
  refine ⟨isOpen_lt continuous_const continuous_re, hΦ, h_sub, fun θ hθ ↦
    tendsto_atBot_mono' atTop (Eventually.mono (eventually_gt_atTop 0) fun R hR ↦ by
      dsimp [Φ]; rw [log_re, neg_le_neg_iff]; exact Real.log_le_log hR (h_norm hR.le hθ))
      (tendsto_neg_atBot_iff.mpr Real.tendsto_log_atTop),
    by simpa using h_not 1 (by simp) (by simp), h_not I norm_I (by simp),
    h_not (-I) (by simp) (by simp), ?_, ?_,
    mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by positivity))⟩
  · simpa [ray, mul_assoc] using h_arc 0 (Real.pi / 2) (by positivity)
      (Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  · simpa [ray, mul_assoc, ofReal_neg] using h_arc (-(Real.pi / 2)) 0
      (neg_nonpos.mpr (by positivity)) (Icc_subset_Icc le_rfl (by positivity))

/-! ### Section 2: Salpeter Complex Phase and Branch-Cut Analyticity -/

/-- Complexified Salpeter exponent `Φ_±^ε(z) = -((ε + i t) * ((m^2 + z^2)^(1/2) - m)) ± i z x`. -/
def salpeterPhase (m eps x t sgn : ℝ) (z : ℂ) : ℂ :=
  -(((eps : ℂ) + I * (t : ℂ)) * (sqrtMassSqAddSq m z - (m : ℂ))) +
    (sgn : ℂ) * I * z * (x : ℂ)
theorem salpeterPhase_def : salpeterPhase = fun (m eps x t sgn : ℝ) (z : ℂ) ↦
    -(((eps : ℂ) + I * (t : ℂ)) * (sqrtMassSqAddSq m z - (m : ℂ))) +
      (sgn : ℂ) * I * z * (x : ℂ) := by rfl
@[simp] theorem salpeterPhase_apply (m eps x t sgn : ℝ) (z : ℂ) : salpeterPhase m eps x t sgn z =
    -(((eps : ℂ) + I * (t : ℂ)) * (sqrtMassSqAddSq m z - (m : ℂ))) +
      (sgn : ℂ) * I * z * (x : ℂ) := by rfl

/-- On real `p : ℝ`, `sqrtMassSqAddSq m p` equals `Real.sqrt (m^2 + p^2)`. -/
theorem sqrtMassSqAddSq_ofReal (m p : ℝ) :
    sqrtMassSqAddSq m (p : ℂ) = (Real.sqrt (m ^ 2 + p ^ 2) : ℂ) := by
  rw [sqrtMassSqAddSq_apply, Real.sqrt_eq_rpow, ← ofReal_pow, ← ofReal_pow, ← ofReal_add,
    ofReal_cpow (by positivity)]; norm_num

/-- On real `p : ℝ`, `salpeterPhase m eps x t sgn p` matches `salpeterHamiltonian m p`. -/
theorem salpeterPhase_ofReal (m eps x t sgn p : ℝ) :
    salpeterPhase m eps x t sgn (p : ℂ) = -(((eps : ℂ) + I * (t : ℂ)) *
      (salpeterHamiltonian m p : ℂ)) + (sgn : ℂ) * I * (p : ℂ) * (x : ℂ) := by
  rw [salpeterPhase_apply, sqrtMassSqAddSq_ofReal, salpeterHamiltonian_apply]; push_cast; ring

/-- At `ε = 0` and `p = 0`, `-i * H_S(p) * t` gives exponent `0`, disagreeing with `-m * t`. -/
theorem salpeterPhase_at_zero_eps_ne_paper_minus_mt {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0)
    (x sgn : ℝ) : exp (salpeterPhase m 0 x t sgn 0) ≠
      exp (-I * (Real.sqrt (m ^ 2 + (0 : ℝ) ^ 2) : ℂ) * (t : ℂ) - (m : ℂ) * (t : ℂ) +
        (sgn : ℂ) * I * 0 * (x : ℂ)) := by
  intro h; have hn := congrArg norm h
  rw [← ofReal_zero, salpeterPhase_ofReal, salpeterHamiltonian_apply, Complex.norm_exp,
    Complex.norm_exp] at hn
  simp only [ofReal_zero, zero_pow two_ne_zero, add_zero, mul_zero, zero_mul, neg_re, mul_re,
    sub_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, neg_im, sub_zero, zero_add,
    Real.exp_injective.eq_iff] at hn; exact mul_ne_zero hm ht (by linarith)

/-- On `{z : ℂ | 0 < z.re}`, `m^2 + z^2` lies in `slitPlane`. -/
theorem sqrtMassSqAddSq_mem_slitPlane (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (m : ℂ) ^ 2 + z ^ 2 ∈ slitPlane :=
  add_comm ((m : ℂ) ^ 2) (z ^ 2) ▸ Complex.sq_add_ofReal_sq_mem_slitPlane hz m

/-- `sqrtMassSqAddSq m` is holomorphic on `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_sqrtMassSqAddSq (m : ℝ) :
    DifferentiableOn ℂ (sqrtMassSqAddSq m) {z : ℂ | 0 < z.re} := fun z hz ↦ by
  rw [sqrtMassSqAddSq_def]; exact (((differentiableAt_pow 2).const_add ((m : ℂ) ^ 2)).cpow_const
    (sqrtMassSqAddSq_mem_slitPlane m hz)).differentiableWithinAt

/-- `salpeterPhase m eps x t sgn` is holomorphic on `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_salpeterPhase (m eps x t sgn : ℝ) :
    DifferentiableOn ℂ (salpeterPhase m eps x t sgn) {z : ℂ | 0 < z.re} := fun z hz ↦ by
  rw [salpeterPhase_def]; exact (((((differentiableOn_sqrtMassSqAddSq m z hz).sub_const
    _).const_mul _).neg).add ((differentiableWithinAt_id.const_mul _).mul_const _))

private lemma sqrt_sub_sq_le {a b : ℝ} (hba : b ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 - b ^ 2) ≤ a :=
  (Real.sqrt_le_sqrt (by linarith [sq_nonneg b])).trans_eq (Real.sqrt_sq (hb.trans hba))
private lemma sub_le_sqrt_sub_sq {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a - b ≤ Real.sqrt (a ^ 2 - b ^ 2) :=
  (Real.sqrt_sq (sub_nonneg.mpr hba)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
private lemma sqrtMassSqAddSq_parts (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    0 < (sqrtMassSqAddSq m z).re ∧
      (sqrtMassSqAddSq m z).re ^ 2 - (sqrtMassSqAddSq m z).im ^ 2 = m ^ 2 + z.re ^ 2 - z.im ^ 2 ∧
      (sqrtMassSqAddSq m z).re * (sqrtMassSqAddSq m z).im = z.re * z.im := by
  have hsq : sqrtMassSqAddSq m z ^ 2 = (m : ℂ) ^ 2 + z ^ 2 := by rw [sqrtMassSqAddSq_apply, sq,
    ← cpow_add _ _ (slitPlane_ne_zero (sqrtMassSqAddSq_mem_slitPlane m hz)), add_halves, cpow_one]
  have hre := congrArg Complex.re hsq; have him := congrArg Complex.im hsq
  simp only [sq, mul_re, add_re, ← ofReal_mul, ofReal_re, mul_im, add_im, ofReal_im,
    zero_add] at hre him
  exact ⟨sqrtMassSqAddSq_apply m z ▸ Complex.re_cpow_half_pos_of_mem_slitPlane
    (sqrtMassSqAddSq_mem_slitPlane m hz), by linarith, by linarith⟩
private lemma re_le_re_sqrtMassSqAddSq (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z.re ≤ (sqrtMassSqAddSq m z).re := by
  set s := sqrtMassSqAddSq m z; obtain ⟨hs, hre, him⟩ := sqrtMassSqAddSq_parts m hz
  have hnn : 0 ≤ (s.re ^ 2 + z.im ^ 2) * (s.re ^ 2 - z.re ^ 2) := by
    rw [show (s.re ^ 2 + z.im ^ 2) * (s.re ^ 2 - z.re ^ 2) = m ^ 2 * s.re ^ 2 by
      linear_combination s.re ^ 2 * hre + (s.re * s.im + z.re * z.im) * him]; positivity
  exact le_of_sq_le_sq (by linarith [nonneg_of_mul_nonneg_right hnn (by positivity)]) hs.le
private lemma im_sqrtMassSqAddSq_bounds (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (0 ≤ z.im → (sqrtMassSqAddSq m z).im ≤ z.im) ∧
      (z.im ≤ 0 → -z.im - |m| ≤ -(sqrtMassSqAddSq m z).im) := by
  set s := sqrtMassSqAddSq m z; obtain ⟨hs, hre, him⟩ := sqrtMassSqAddSq_parts m hz
  have hge := re_le_re_sqrtMassSqAddSq m hz; refine ⟨fun hzi ↦ by_contra fun h ↦ ?_, fun hzi ↦ ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left (not_le.mp h) hs, mul_le_mul_of_nonneg_right hge hzi]
  have hnp : s.im ≤ 0 := by_contra fun h ↦
    by nlinarith [mul_pos hs (not_le.mp h), mul_nonpos_of_nonneg_of_nonpos hz.le hzi]
  have hsq_le : (-z.im) ^ 2 ≤ (-s.im + |m|) ^ 2 := by
    nlinarith [sq_abs m, mul_nonneg (neg_nonneg.mpr hnp) (abs_nonneg m), neg_sq s.im, neg_sq z.im]
  linarith [le_of_sq_le_sq hsq_le (by linarith [neg_nonneg.mpr hnp, abs_nonneg m])]
private lemma re_salpeterPhase_parts {m eps x t sgn : ℝ} (z : ℂ) :
    (salpeterPhase m eps x t sgn z).re = eps * m - eps * (sqrtMassSqAddSq m z).re +
      t * (sqrtMassSqAddSq m z).im - sgn * x * z.im := by
  rw [salpeterPhase_apply]; simp only [add_re, neg_re, mul_re, sub_re, ofReal_re, ofReal_im,
    I_re, I_im, add_im, sub_im, mul_im]; ring
private lemma sector_decay_of_re_im {f : ℂ → ℂ} {δ R θ s C a b : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) (hs : s = 1 ∨ s = -1) (ha : 0 < a) (hb : 0 < b)
    (h_re_im : ∀ z : ℂ, 0 < z.re → 0 ≤ s * z.im →
      (f z).re ≤ C - a * z.re - b * (s * z.im)) :
    (f ((δ : ℂ) + (R : ℂ) * exp (I * ((s * θ : ℝ) : ℂ)))).re ≤ C - min a b * R := by
  set z : ℂ := (δ : ℂ) + (R : ℂ) * exp (I * ((s * θ : ℝ) : ℂ))
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans hθ.1, hθ.2⟩
  have hsin :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self Real.pi_pos.le))
  have hz' : z = ((δ + R * Real.cos θ : ℝ) : ℂ) + ((R * (s * Real.sin θ) : ℝ) : ℂ) * I := by
    dsimp only [z]; rw [mul_comm I _, exp_ofReal_mul_I]
    rcases hs with rfl | rfl <;> simp [Real.cos_neg, Real.sin_neg] <;> ring
  have hre : z.re = δ + R * Real.cos θ := by
    rw [hz']; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have him : s * z.im = R * Real.sin θ := by
    rw [hz']; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
    rcases hs with rfl | rfl <;> ring
  have hsum : 1 ≤ Real.cos θ + Real.sin θ := by
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hcos hsin]
  have hz := h_re_im z (by linarith [mul_nonneg hR hcos]) (by rw [him]; exact mul_nonneg hR hsin)
  rw [hre, him] at hz; nlinarith [min_le_left a b, min_le_right a b, mul_nonneg hR hcos,
    mul_nonneg hR hsin, mul_nonneg (lt_min ha hb).le hR]
private lemma tendsto_sqrtMassSqAddSq_im_axis {m q s : ℝ} (hm : 0 ≤ m) (hq : 0 < q)
    (hs : s = 1 ∨ s = -1) :
    (q < m → Tendsto (fun δ : ℝ ↦ sqrtMassSqAddSq m ((δ : ℂ) + (s : ℂ) * I * (q : ℂ)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (m ^ 2 - q ^ 2) : ℂ))) ∧
    (m < q → Tendsto (fun δ : ℝ ↦ sqrtMassSqAddSq m ((δ : ℂ) + (s : ℂ) * I * (q : ℂ)))
      (𝓝[>] 0) (𝓝 ((s : ℂ) * I * (Real.sqrt (q ^ 2 - m ^ 2) : ℂ)))) := by
  let w (δ : ℝ) : ℂ := (m : ℂ) ^ 2 + ((δ : ℂ) + (s : ℂ) * I * (q : ℂ)) ^ 2
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 ((m ^ 2 - q ^ 2 : ℝ) : ℂ)) :=
    (show w 0 = ((m ^ 2 - q ^ 2 : ℝ) : ℂ) from by
      dsimp [w]; rw [zero_add, mul_pow, mul_pow,
        show (s : ℂ) ^ 2 = 1 from by rcases hs with rfl | rfl <;> norm_num, I_sq]; push_cast; ring)
      ▸ tendsto_nhdsGT_zero_of_cont (by dsimp [w]; fun_prop)
  refine ⟨fun hqm ↦ ?_, fun hmq ↦ ?_⟩
  · have hpos : 0 < m ^ 2 - q ^ 2 := by nlinarith
    rw [Real.sqrt_eq_rpow, ofReal_cpow hpos.le, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num]
    simpa only [Function.comp_def, w, sqrtMassSqAddSq_apply] using (continuousAt_cpow_const
      (b := (1 / 2 : ℂ)) (Or.inl (by rw [ofReal_re]; exact hpos))).tendsto.comp hw_lim
  · have hnorm : Tendsto (fun δ ↦ ‖w δ‖) (𝓝[>] 0) (𝓝 (q ^ 2 - m ^ 2)) :=
      (show ‖((m ^ 2 - q ^ 2 : ℝ) : ℂ)‖ = q ^ 2 - m ^ 2 from by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith)]; ring) ▸ hw_lim.norm
    have hre : Tendsto (fun δ ↦ (w δ).re) (𝓝[>] 0) (𝓝 (m ^ 2 - q ^ 2)) :=
      (ofReal_re (m ^ 2 - q ^ 2)) ▸ continuous_re.continuousAt.tendsto.comp hw_lim
    have him : Tendsto (fun δ : ℝ ↦ ((w δ) ^ (1 / 2 : ℂ)).im) (𝓝[>] 0)
        (𝓝 (s * Real.sqrt (q ^ 2 - m ^ 2))) := by
      refine ((show ((q ^ 2 - m ^ 2) - (m ^ 2 - q ^ 2)) / 2 = q ^ 2 - m ^ 2 from by ring) ▸
        (((hnorm.sub hre).div_const 2).sqrt.const_mul s)).congr'
        (Eventually.mono self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_)
      have hw_im : (w δ).im = 2 * δ * s * q := by
        dsimp [w]; simp [sq, mul_im, add_im, mul_re]; ring
      simp_rw [one_div]; rcases hs with rfl | rfl
      · rw [cpow_inv_two_im_eq_sqrt (by rw [hw_im]; positivity), one_mul]
      · rw [cpow_inv_two_im_eq_neg_sqrt (by rw [hw_im]; nlinarith)]; norm_num
    have hre_part : Tendsto (fun δ : ℝ ↦ ((w δ) ^ (1 / 2 : ℂ)).re) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ((q ^ 2 - m ^ 2) + (m ^ 2 - q ^ 2)) / 2 = 0 := by ring
      have ht := ((hnorm.add hre).div_const 2).sqrt
      rw [h0, Real.sqrt_zero] at ht
      refine ht.congr fun δ ↦ ?_
      rw [one_div, cpow_inv_two_re]
    have htot := (continuous_ofReal.continuousAt.tendsto.comp hre_part).add
      ((continuous_ofReal.continuousAt.tendsto.comp him).mul_const I)
    rw [ofReal_zero, zero_add, show ((s * Real.sqrt (q ^ 2 - m ^ 2) : ℝ) : ℂ) * I =
      (s : ℂ) * I * (Real.sqrt (q ^ 2 - m ^ 2) : ℂ) by push_cast; ring] at htot
    exact htot.congr fun δ ↦ by rw [sqrtMassSqAddSq_apply]; exact Complex.re_add_im _

/-! ### Section 3: Integrability, Splitting, and Timelike (`|x| < t`) Contour Rotation -/

private lemma integrableOn_Ioi_cexp_of_le {m C c : ℝ} (hc : 0 < c) {u : ℝ → ℂ} (hu : Continuous u)
    (hb : ∀ q : ℝ, m < q → (u q).re ≤ C - c * q) : IntegrableOn (fun q ↦ exp (u q)) (Ioi m) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) m).const_mul (Real.exp C)).mono'
    hu.cexp.aestronglyMeasurable (Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun q hq ↦
      by rw [Complex.norm_exp, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hb q hq]))
private lemma salpeterPropagatorPMReg_eq_integral_phase (m eps x t sgn : ℝ) :
    salpeterPropagatorPMReg m eps x t sgn = (1 / (2 * (Real.pi : ℂ))) *
      ∫ p in Ioi (0 : ℝ), exp (salpeterPhase m eps x t sgn (p : ℂ)) := by
  rw [salpeterPropagatorPMReg_apply, propagatorPMReg_apply]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
    rw [salpeterPhase_ofReal]; congr 1; push_cast; ring
private lemma norm_exp_salpeterPhase_ofReal (m eps x t sgn p : ℝ) :
    ‖exp (salpeterPhase m eps x t sgn (p : ℂ))‖ =
      Real.exp (eps * m) * Real.exp (-eps * Real.sqrt (m ^ 2 + p ^ 2)) := by
  rw [salpeterPhase_ofReal, salpeterHamiltonian_apply, Complex.norm_exp, ← Real.exp_add]
  congr 1; simp [add_re, neg_re, mul_re, sub_eq_add_neg, mul_im]; ring
private lemma cont_exp_salpeterPhase_ofReal (m eps x t sgn δ : ℝ) :
    Continuous fun p : ℝ ↦ exp (salpeterPhase m eps x t sgn (((δ + p : ℝ) : ℂ))) := by
  simp_rw [salpeterPhase_ofReal, salpeterHamiltonian_apply]; fun_prop
private lemma integrable_exp_salpeterPhase_ofReal (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (x t sgn : ℝ) : Integrable (fun p : ℝ ↦ exp (salpeterPhase m eps x t sgn (p : ℂ))) := by
  have hpos : IntegrableOn (fun p : ℝ ↦ Real.exp (-eps * |p|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr heps) 0).congr_fun
      (fun p (hp : 0 < p) ↦ by rw [abs_of_pos hp]) measurableSet_Ioi
  have hIic : IntegrableOn (fun p : ℝ ↦ Real.exp (-eps * |p|)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def, abs_neg] using hpos.congr_set_ae Ioi_ae_eq_Ici.symm
  refine ((integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hIic.union hpos)).const_mul
    (Real.exp (eps * m))).mono' ((cont_exp_salpeterPhase_ofReal m eps x t sgn 0).congr fun _ ↦
      by rw [zero_add]).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [norm_exp_salpeterPhase_ofReal]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
    nlinarith [(Real.sqrt_sq_eq_abs p).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg m)))]) (Real.exp_pos _).le
private lemma salpeterPhase_real_tendsto (m : ℝ) {eps : ℝ} (heps : 0 < eps) (x t sgn : ℝ) :
    Tendsto (fun δ : ℝ ↦ ∫ p in Ioi (0 : ℝ),
        exp (salpeterPhase m eps x t sgn ((δ : ℂ) + (p : ℂ)))) (𝓝[>] 0)
      (𝓝 (∫ p in Ioi (0 : ℝ), exp (salpeterPhase m eps x t sgn (p : ℂ)))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ ↦ Real.exp (eps * m) *
      Real.exp (-eps * p)) (Eventually.of_forall fun δ ↦ by simpa [ofReal_add] using
        (cont_exp_salpeterPhase_ofReal m eps x t sgn δ).aestronglyMeasurable)
    ?_ ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr heps) 0).const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
    have hp' : p ≤ Real.sqrt (m ^ 2 + (δ + p) ^ 2) := (Real.sqrt_sq hp.le).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [hδ, sq_nonneg m]))
    rw [← ofReal_add, norm_exp_salpeterPhase_ofReal]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p _
    simpa [← ofReal_add] using tendsto_nhdsGT_zero_of_cont
      (f := fun δ : ℝ ↦ exp (salpeterPhase m eps x t sgn (((δ + p : ℝ) : ℂ))))
      (by simp_rw [salpeterPhase_ofReal, salpeterHamiltonian_apply]; fun_prop)

/-- Decomposition `G^ε = G_+^ε + G_-^ε` of the regularized Salpeter propagator for `ε > 0`. -/
theorem salpeterPropagatorReg_eq_add_pm (m : ℝ) {eps : ℝ} (heps : 0 < eps) (x t : ℝ) :
    salpeterPropagatorReg m eps x t =
      salpeterPropagatorPMReg m eps x t 1 + salpeterPropagatorPMReg m eps x t (-1) := by
  have hint := integrable_exp_salpeterPhase_ofReal m heps x t 1
  rw [salpeterPropagatorReg_apply, propagatorReg_apply, salpeterPropagatorPMReg_eq_integral_phase,
    salpeterPropagatorPMReg_eq_integral_phase, ← mul_add]; congr 1
  trans ∫ p : ℝ, exp (salpeterPhase m eps x t 1 (p : ℂ))
  · exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp; rw [salpeterPhase_ofReal]; congr 1; push_cast; ring)
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union
    (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn, add_comm]
  congr 1; conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg]
  rw [(Homeomorph.neg ℝ).measurableEmbedding.setIntegral_map, show (Homeomorph.neg ℝ) ⁻¹'
      Iic (0 : ℝ) = Ici (0 : ℝ) from by ext; simp, ← setIntegral_congr_set Ioi_ae_eq_Ici]
  exact setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
    change exp (salpeterPhase m eps x t 1 ((-p : ℝ) : ℂ)) = _
    rw [salpeterPhase_ofReal, salpeterPhase_ofReal, salpeterHamiltonian_apply,
      salpeterHamiltonian_apply, neg_sq]; congr 1; push_cast; ring

/-- Fourier cosine integral form of the regularized Salpeter propagator for `ε > 0`. -/
theorem salpeterPropagatorReg_eq_cosine_integral (m : ℝ) {eps : ℝ} (heps : 0 < eps) (x t : ℝ) :
    salpeterPropagatorReg m eps x t =
      (exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)) / (Real.pi : ℂ)) *
        ∫ p in Ioi (0 : ℝ), exp (-(((eps : ℂ) + I * (t : ℂ)) *
          (Real.sqrt (p ^ 2 + m ^ 2) : ℂ))) * (Real.cos (x * p) : ℂ) := by
  have hexp (s p : ℝ) : exp (salpeterPhase m eps x t s (p : ℂ)) =
      exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)) * exp (-(((eps : ℂ) + I * (t : ℂ)) *
        (Real.sqrt (p ^ 2 + m ^ 2) : ℂ))) * exp (((s * (x * p) : ℝ) : ℂ) * I) := by
    rw [salpeterPhase_ofReal, salpeterHamiltonian_apply, ← exp_add, ← exp_add, add_comm (m ^ 2)]
    congr 1; push_cast; ring
  have hsum (p : ℝ) : exp (salpeterPhase m eps x t 1 (p : ℂ)) +
      exp (salpeterPhase m eps x t (-1) (p : ℂ)) =
      (2 * exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ))) * (exp (-(((eps : ℂ) + I * (t : ℂ)) *
        (Real.sqrt (p ^ 2 + m ^ 2) : ℂ))) * (Real.cos (x * p) : ℂ)) := by
    rw [hexp 1, hexp (-1), one_mul, neg_one_mul, ← mul_add, exp_ofReal_mul_I, exp_ofReal_mul_I]
    simp only [ofReal_neg, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [salpeterPropagatorReg_eq_add_pm m heps x t, salpeterPropagatorPMReg_eq_integral_phase,
    salpeterPropagatorPMReg_eq_integral_phase, ← mul_add, ← integral_add
      (integrable_exp_salpeterPhase_ofReal m heps x t 1).integrableOn
      (integrable_exp_salpeterPhase_ofReal m heps x t (-1)).integrableOn]
  simp_rw [hsum, integral_const_mul]; ring

private lemma salpeterPhase_rot_eq {m eps x t sgn s C c : ℝ} (heps : 0 < eps) (hc : 0 < c)
    (hs : s = 1 ∨ s = -1) (h_re_im : ∀ z : ℂ, 0 < z.re → 0 ≤ s * z.im →
      (salpeterPhase m eps x t sgn z).re ≤ eps * m + C - eps * z.re - c * (s * z.im))
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ p in Ioi (0 : ℝ), exp (salpeterPhase m eps x t sgn ((δ : ℂ) + (p : ℂ))) = (s : ℂ) * I *
      ∫ q in Ioi (0 : ℝ),
        exp (salpeterPhase m eps x t sgn ((δ : ℂ) + (s : ℂ) * I * (q : ℂ))) := by
  have hcos {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      0 < ((δ : ℂ) + (r : ℂ) * exp (I * (θ : ℂ))).re := by
    rw [add_re, ofReal_re, mul_comm I _, exp_ofReal_mul_I]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero]
    nlinarith [Real.cos_nonneg_of_mem_Icc hθ]
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hΦ := differentiableOn_salpeterPhase m eps x t sgn
  rcases hs with rfl | rfl
  · simpa using Complex.firstQuadrant_cexp_integral_eq_of_re_le hU hΦ (δ := (δ : ℂ))
      (fun _ hr _ hθ ↦ hcos hr ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) (lt_min heps hc)
      fun _ hR _ hθ ↦ by simpa using sector_decay_of_re_im hδ hR hθ (.inl rfl) heps hc h_re_im
  · simpa [sub_eq_add_neg] using Complex.fourthQuadrant_cexp_integral_eq_of_re_le hU hΦ
      (δ := (δ : ℂ)) (fun _ hr _ hθ ↦ hcos hr ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩)
      (lt_min heps hc) fun _ hR _ hθ ↦ by
        simpa using sector_decay_of_re_im hδ hR ⟨neg_nonneg.mpr hθ.2, neg_le.mp hθ.1⟩
          (.inr rfl) heps hc h_re_im
private lemma re_salpeterRot_Ioi (eps t s m q : ℝ) :
    (((eps : ℂ) + I * (t : ℂ)) * ((s : ℂ) * I * (Real.sqrt (q ^ 2 - m ^ 2) : ℂ))).re =
      -(s * t * Real.sqrt (q ^ 2 - m ^ 2)) := by
  simp only [mul_re, add_im, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_im]; ring
private lemma setIntegral_Ioi_ite_lt {m : ℝ} (hm : 0 ≤ m) {g1 g2 : ℝ → ℂ} (hg1 : Continuous g1)
    (hg2 : IntegrableOn g2 (Ioi m)) : ∫ q in Ioi (0 : ℝ), (if q < m then g1 q else g2 q) =
      (∫ q in (0 : ℝ)..m, g1 q) + ∫ q in Ioi m, g2 q := by
  have h1 : EqOn (fun q ↦ if q < m then g1 q else g2 q) g1 (Ioo 0 m) :=
    fun _ h ↦ ite_eq_left_iff.mpr fun h' ↦ absurd h.2 h'
  have h2 : EqOn (fun q ↦ if q < m then g1 q else g2 q) g2 (Ioi m) :=
    fun _ (h : m < _) ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h.not_gt
  rw [← Ioc_union_Ioi_eq_Ioi hm, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (((hg1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun h1.symm
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm)
    (hg2.congr_fun h2.symm measurableSet_Ioi), ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hm, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo h1, setIntegral_congr_fun measurableSet_Ioi h2]
private lemma salpeterPropagatorPMReg_quadrant_tendsto {m x t sgn s C c : ℝ} (hm : 0 < m)
    (hc : 0 < c) (hs : s = 1 ∨ s = -1) (hsgn : sgn = 1 ∨ sgn = -1)
    (h_re_im : ∀ {eps : ℝ}, 0 < eps → ∀ z : ℂ, 0 < z.re → 0 ≤ s * z.im →
      (salpeterPhase m eps x t sgn z).re ≤ eps * m + C - eps * z.re - c * (s * z.im))
    (h_decay : ∀ q : ℝ, m < q →
      s * t * Real.sqrt (q ^ 2 - m ^ 2) + (-s * sgn * q * x) ≤ C - c * q) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorPMReg m eps x t sgn) (𝓝[>] 0)
      (𝓝 ((-(s : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) *
        ((∫ q in (0 : ℝ)..m, exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ) +
            ((-s * sgn * q * x : ℝ) : ℂ))) + ∫ q in Ioi m, exp ((s : ℂ) *
            (Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) + ((-s * sgn * q * x : ℝ) : ℂ))))) := by
  let b (q : ℝ) : ℂ := ((-s * sgn * q * x : ℝ) : ℂ); let α (eps : ℝ) : ℂ := ↑eps + I * ↑t
  let σ0 (q : ℝ) : ℂ := (Real.sqrt (m ^ 2 - q ^ 2) : ℂ)
  let σ1 (q : ℝ) : ℂ := (Real.sqrt (q ^ 2 - m ^ 2) : ℂ)
  let G (eps q : ℝ) : ℂ := if q < m then exp (-(α eps * (σ0 q - m)) + b q)
    else exp (-(α eps * ((s : ℂ) * I * σ1 q - m)) + b q)
  have hne : ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))), q ≠ m :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have h_rot {eps : ℝ} (heps : 0 < eps) : salpeterPropagatorPMReg m eps x t sgn =
      (-(s : ℂ) / (2 * I * (Real.pi : ℂ))) * ∫ q in Ioi (0 : ℝ), G eps q := by
    have him_lim : Tendsto (fun δ : ℝ ↦ ∫ q in Ioi (0 : ℝ), exp (salpeterPhase m eps x t sgn
        ((δ : ℂ) + (s : ℂ) * I * (q : ℂ)))) (𝓝[>] 0) (𝓝 (∫ q in Ioi (0 : ℝ), G eps q)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun q : ℝ ↦ Real.exp (eps * m + C) * Real.exp (-c * q))
        (Eventually.mono self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦
          ((differentiableOn_salpeterPhase m eps x t sgn).cexp.continuousOn.comp_continuous
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
            fun q ↦ by dsimp; simp [hδ]).aestronglyMeasurable)
        (by filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
            rw [Complex.norm_exp, ← Real.exp_add]; set z : ℂ := (δ : ℂ) + (s : ℂ) * I * (q : ℂ)
            have hz1 : 0 < z.re := by simp [z, hδ]
            have hz2 : 0 ≤ s * z.im := by rcases hs with rfl | rfl <;> simp [z, hq.le]
            have hzr : z.re = δ := by simp [z]
            have hzi : s * z.im = q := by rcases hs with rfl | rfl <;> simp [z]
            have hlim := h_re_im heps z hz1 hz2
            rw [hzr, hzi] at hlim
            exact Real.exp_le_exp.mpr <| by linarith [mul_pos heps hδ])
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with q (hq : 0 < q) hqm
      obtain ⟨w, hw, hGw⟩ : ∃ w, Tendsto (fun δ : ℝ ↦ sqrtMassSqAddSq m ((δ : ℂ) +
          (s : ℂ) * I * (q : ℂ))) (𝓝[>] 0) (𝓝 w) ∧ G eps q = exp (-(α eps * (w - m)) + b q) :=
        (lt_or_gt_of_ne hqm).elim (fun h ↦ ⟨_, (tendsto_sqrtMassSqAddSq_im_axis hm.le hq hs).1 h,
          ite_eq_left_iff.mpr (absurd h)⟩) (fun h ↦ ⟨_, (tendsto_sqrtMassSqAddSq_im_axis hm.le
          hq hs).2 h, ite_eq_right_iff.mpr fun h' ↦ absurd h' h.not_gt⟩)
      rw [hGw, show b q = (sgn : ℂ) * I * ((0 : ℂ) + (s : ℂ) * I * (q : ℂ)) * (x : ℂ) by
        dsimp [b]; push_cast
        linear_combination -((sgn : ℂ) * (s : ℂ) * (q : ℂ) * (x : ℂ)) * I_sq]
      exact Tendsto.cexp <| by
        simpa only [salpeterPhase_apply, α, ofReal_zero] using
          ((hw.sub (tendsto_const_nhds (x := (m : ℂ)))).const_mul (α eps)).neg.add
            (tendsto_nhdsGT_zero_of_cont (f := fun δ : ℝ ↦ (sgn : ℂ) * I *
              ((δ : ℂ) + (s : ℂ) * I * (q : ℂ)) * (x : ℂ)) (by fun_prop))
    have h_eq : ∫ p in Ioi (0 : ℝ), exp (salpeterPhase m eps x t sgn (p : ℂ)) =
        (s : ℂ) * I * ∫ q in Ioi (0 : ℝ), G eps q := tendsto_nhds_unique
      ((salpeterPhase_real_tendsto m heps x t sgn).congr' (Eventually.mono
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun δ hδ ↦
          salpeterPhase_rot_eq heps hc hs (h_re_im heps) hδ)) (him_lim.const_mul _)
    rw [salpeterPropagatorPMReg_eq_integral_phase, h_eq, ← mul_assoc,
      show (1 / (2 * (Real.pi : ℂ))) * ((s : ℂ) * I) = -(s : ℂ) / (2 * I * (Real.pi : ℂ)) by
        field_simp [I_ne_zero, real_pi_ne_zero]; rw [I_sq]; ring]
  have hg_lim : Tendsto (fun eps : ℝ ↦ ∫ q in Ioi (0 : ℝ), G eps q) (𝓝[>] 0)
      (𝓝 (∫ q in Ioi (0 : ℝ), G 0 q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q : ℝ ↦
        Real.exp (m + max ((|x| + c) * m) C) * Real.exp (-c * q))
      (Eventually.of_forall fun eps ↦ (Measurable.ite measurableSet_Iio
        (Continuous.measurable (by dsimp [α, σ0, b]; fun_prop))
        (Continuous.measurable (by dsimp [α, σ1, b]; fun_prop))).aestronglyMeasurable) ?_
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _)
      (Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun q _ ↦ by
        dsimp [G]; split_ifs <;>
          exact tendsto_nhdsGT_zero_of_cont (by dsimp [α, σ0, σ1, b]; fun_prop))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps ⟨heps, heps1⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with q (hq : 0 < q) hqm
    rw [← Real.exp_add]; dsimp [G]; rcases lt_or_gt_of_ne hqm with h | h
    · rw [ite_eq_left_iff.mpr (absurd h), Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      simp only [α, σ0, b, add_re, neg_re, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, I_re,
        I_im, mul_zero, sub_zero]
      rcases hs with rfl | rfl <;> rcases hsgn with rfl | rfl <;> nlinarith [le_max_left
        ((|x| + c) * m) C, le_abs_self x, neg_le_abs x,
        mul_nonneg heps.le (Real.sqrt_nonneg (m ^ 2 - q ^ 2))]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h.not_gt, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      rw [show -(α eps * ((s : ℂ) * I * σ1 q - m)) + b q =
          -(((eps : ℂ) + I * (t : ℂ)) * ((s : ℂ) * I * (Real.sqrt (q ^ 2 - m ^ 2) : ℂ))) +
            (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) + b q) by dsimp [α, σ1]; ring,
        Complex.add_re, Complex.neg_re, re_salpeterRot_Ioi]
      have hb_re : (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) + b q).re =
          eps * m + (-s * sgn * q * x) := by
        dsimp [b]; simp
      rw [hb_re]
      nlinarith [h_decay q h, le_max_right ((|x| + c) * m) C]
  let S : ℂ := (∫ q in (0 : ℝ)..m, exp (-I * σ0 q * (t : ℂ) + b q)) +
    ∫ q in Ioi m, exp ((s : ℂ) * σ1 q * (t : ℂ) + b q)
  have hG0_eq : ∫ q in Ioi (0 : ℝ), G 0 q = exp (I * (m : ℂ) * (t : ℂ)) * S := by
    dsimp [G, S]; rw [setIntegral_Ioi_ite_lt hm.le (by dsimp [α, σ0, b]; fun_prop)
      (integrableOn_Ioi_cexp_of_le (C := m + C) hc (by dsimp [α, σ1, b]; fun_prop) fun q hq ↦ by
        rw [show -(α 0 * ((s : ℂ) * I * σ1 q - m)) + b q =
            -((((0 : ℝ) : ℂ) + I * (t : ℂ)) * ((s : ℂ) * I * (Real.sqrt (q ^ 2 - m ^ 2) : ℂ))) +
              ((((0 : ℝ) : ℂ) + I * (t : ℂ)) * (m : ℂ) + b q) by dsimp [α, σ1]; ring,
          Complex.add_re, Complex.neg_re, re_salpeterRot_Ioi]
        have hb_re : ((((0 : ℝ) : ℂ) + I * (t : ℂ)) * (m : ℂ) + b q).re =
            -s * sgn * q * x := by
          dsimp [b]; simp
        rw [hb_re]; linarith [h_decay q hq]), mul_add, ← intervalIntegral.integral_const_mul,
      ← integral_const_mul]
    congr 1
    · exact intervalIntegral.integral_congr fun q _ ↦ by dsimp [α]; rw [← exp_add]; congr 1; ring
    · exact setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by
        dsimp [α]; rw [← exp_add]; congr 1; ring_nf; rw [I_sq]; ring
  rw [hG0_eq] at hg_lim
  have hlim := hg_lim.const_mul (-(s : ℂ) / (2 * I * (Real.pi : ℂ)))
  rw [show -(s : ℂ) / (2 * I * (Real.pi : ℂ)) * (exp (I * (m : ℂ) * (t : ℂ)) * S) =
      (-(s : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) * S by ring] at hlim
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun eps heps ↦ (h_rot heps).symm)
private lemma salpeterPropagatorPMReg_fourthQuadrant_tendsto {m x t sgn : ℝ} (hm : 0 < m)
    (ht : 0 < t) (hxt : sgn * x < t) (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorPMReg m eps x t sgn) (𝓝[>] 0)
      (𝓝 ((exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) *
        ((∫ q in (0 : ℝ)..m, exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ) +
            ((sgn * q * x : ℝ) : ℂ))) + ∫ q in Ioi m,
          exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) + ((sgn * q * x : ℝ) : ℂ))))) := by
  simpa only [ofReal_neg, ofReal_one, neg_neg, one_mul, neg_mul] using
    salpeterPropagatorPMReg_quadrant_tendsto (m := m) (x := x) (t := t) (sgn := sgn) (s := -1)
      (C := t * m) (c := t - sgn * x) hm (sub_pos.mpr hxt) (Or.inr rfl) hsgn (fun _ z hz _ ↦ by
        rw [re_salpeterPhase_parts]; have h2 := (im_sqrtMassSqAddSq_bounds m hz).2 (by linarith)
        rw [abs_of_nonneg hm.le] at h2; nlinarith [re_le_re_sqrtMassSqAddSq m hz])
      fun q hq ↦ by nlinarith [sub_le_sqrt_sub_sq hm.le hq.le]

/-- Fourth-quadrant contour rotation for `G_±^ε` as `ε → 0⁺` inside the light cone (`|x| < t`). -/
theorem salpeterPropagatorPMReg_fourthQuadrant_limit {m x t sgn : ℝ} (hm : 0 < m)
    (hxt : |x| < t) (hs : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorPMReg m eps x t sgn) (𝓝[>] 0)
      (𝓝 ((exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) *
        ((∫ q in (0 : ℝ)..m,
            exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ) + ((sgn * q * x : ℝ) : ℂ))) +
          ∫ q in Ioi m,
            exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) + ((sgn * q * x : ℝ) : ℂ))))) :=
  salpeterPropagatorPMReg_fourthQuadrant_tendsto hm (lt_of_le_of_lt (abs_nonneg x) hxt)
    (by rcases hs with rfl | rfl <;> linarith [le_abs_self x, neg_le_abs x]) hs

/-- Timelike (`|x| < t`) contour-rotated limit of `salpeterPropagatorReg` as `ε → 0⁺`. -/
theorem salpeterPropagatorReg_inner_tendsto {m x t : ℝ} (hm : 0 < m) (hxt : |x| < t) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorReg m eps x t) (𝓝[>] 0)
      (𝓝 (salpeterInnerIntegral m x t)) := by
  have h_ioi {s : ℝ} (hs : s = 1 ∨ s = -1) : IntegrableOn (fun q : ℝ ↦
      exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) + ((s * q * x : ℝ) : ℂ))) (Ioi m) :=
    integrableOn_Ioi_cexp_of_le (C := t * m) (c := t - s * x)
      (by rcases hs with rfl | rfl <;> linarith [le_abs_self x, neg_le_abs x]) (by fun_prop)
      fun q hq ↦ by simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
                    nlinarith [sub_le_sqrt_sub_sq hm.le hq.le, (abs_nonneg x).trans hxt.le]
  have hcosh (a : ℂ) (q : ℝ) : exp (a + ((1 * q * x : ℝ) : ℂ)) +
      exp (a + ((-1 * q * x : ℝ) : ℂ)) = 2 * (exp a * (Real.cosh (q * x) : ℂ)) := by
    rw [one_mul, neg_one_mul, neg_mul, exp_add, exp_add, ← ofReal_exp, ← ofReal_exp,
      Real.cosh_eq]; push_cast; ring
  have hsum := (salpeterPropagatorPMReg_fourthQuadrant_limit (sgn := 1) hm hxt (.inl rfl)).add
    (salpeterPropagatorPMReg_fourthQuadrant_limit (sgn := -1) hm hxt (.inr rfl))
  rw [← mul_add, add_add_add_comm, ← intervalIntegral.integral_add (Continuous.intervalIntegrable
      (by fun_prop) 0 m) (Continuous.intervalIntegrable (by fun_prop) 0 m),
    ← integral_add (h_ioi (.inl rfl)) (h_ioi (.inr rfl))] at hsum
  simp_rw [hcosh, intervalIntegral.integral_const_mul, integral_const_mul] at hsum
  rw [show (exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) * (2 * _ + 2 * _) =
    salpeterInnerIntegral m x t by rw [salpeterInnerIntegral_apply]; ring] at hsum
  exact hsum.congr'
    (Eventually.mono self_mem_nhdsWithin fun _ h ↦ (salpeterPropagatorReg_eq_add_pm m h x t).symm)
private lemma cpow_half_sub_sq_lt {m q : ℝ} (hm : 0 < m) (hq0 : 0 < q) (hqm : q < m) :
    ((q : ℂ) ^ 2 - (m : ℂ) ^ 2) ^ (1 / 2 : ℂ) = I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) := by
  have hr : 0 < m ^ 2 - q ^ 2 := by nlinarith
  have hlog : Complex.log (-((m ^ 2 - q ^ 2 : ℝ) : ℂ)) =
      (Real.log (m ^ 2 - q ^ 2) : ℂ) + (Real.pi : ℂ) * I := by
    have h1 := Complex.log_ofReal_mul (x := (-1 : ℂ)) hr (by norm_num)
    rw [mul_neg_one] at h1
    rw [h1, Complex.log_neg_one]
  rw [show (q : ℂ) ^ 2 - (m : ℂ) ^ 2 = -((m ^ 2 - q ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hr.ne')), hlog,
    show ((Real.log (m ^ 2 - q ^ 2) : ℂ) + (Real.pi : ℂ) * I) * (1 / 2 : ℂ) =
      ((Real.log (m ^ 2 - q ^ 2) * (1 / 2) : ℝ) : ℂ) + (Real.pi : ℂ) / 2 * I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr, ← Real.sqrt_eq_rpow,
    Complex.exp_pi_div_two_mul_I, mul_comm]

private lemma cpow_half_sub_sq_gt {m q : ℝ} (hm : 0 < m) (hmq : m < q) :
    ((q : ℂ) ^ 2 - (m : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (Real.sqrt (q ^ 2 - m ^ 2) : ℂ) := by
  have hr : 0 < q ^ 2 - m ^ 2 := by nlinarith
  rw [show (q : ℂ) ^ 2 - (m : ℂ) ^ 2 = ((q ^ 2 - m ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hr.le,
    ← Real.sqrt_eq_rpow]

/-- Exact equality between the principal-branch complex square-root integral (`eq:Salpeter_inner`,
`03:134`, under the principal branch `fig:H_Complex`) and `salpeterInnerIntegral m x t` for
`0 < m` and `|x| < t`. -/
theorem salpeterInnerIntegral_eq_complex_integral {m x t : ℝ} (hm : 0 < m) (hxt : |x| < t) :
    (exp (I * (m : ℂ) * (t : ℂ)) / (I * (Real.pi : ℂ))) *
      ∫ q in Ioi (0 : ℝ),
        exp (-(((q : ℂ) ^ 2 - (m : ℂ) ^ 2) ^ (1 / 2 : ℂ)) * (t : ℂ)) *
          (Real.cosh (q * x) : ℂ) =
      salpeterInnerIntegral m x t := by
  let F : ℝ → ℂ := fun q ↦
    exp (-(((q : ℂ) ^ 2 - (m : ℂ) ^ 2) ^ (1 / 2 : ℂ)) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)
  let F₀ : ℝ → ℂ := fun q ↦
    exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)
  let F₁ : ℝ → ℂ := fun q ↦
    exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)
  have h_ioi_pm {s : ℝ} (hs : s = 1 ∨ s = -1) : IntegrableOn (fun q : ℝ ↦
      exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) + ((s * q * x : ℝ) : ℂ))) (Ioi m) :=
    integrableOn_Ioi_cexp_of_le (C := t * m) (c := t - s * x)
      (by rcases hs with rfl | rfl <;> linarith [le_abs_self x, neg_le_abs x]) (by fun_prop)
      fun q hq ↦ by simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
                    nlinarith [sub_le_sqrt_sub_sq hm.le hq.le, (abs_nonneg x).trans hxt.le]
  have hF₁_eq (q : ℝ) : F₁ q = (exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) +
        ((1 * q * x : ℝ) : ℂ)) +
      exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) +
        ((-1 * q * x : ℝ) : ℂ))) / 2 := by
    dsimp [F₁]; rw [Real.cosh_eq]; push_cast
    rw [one_mul, neg_one_mul, neg_mul, exp_add, exp_add]; ring
  have hF₁_int : IntegrableOn F₁ (Ioi m) := by
    rw [show F₁ = fun q ↦ (exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) +
          ((1 * q * x : ℝ) : ℂ)) +
        exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) +
          ((-1 * q * x : ℝ) : ℂ))) / 2 from funext hF₁_eq]
    exact ((h_ioi_pm (.inl rfl)).add (h_ioi_pm (.inr rfl))).div_const 2
  have hF_ioi_eq : EqOn F F₁ (Ioi m) := fun q hq ↦ by
    dsimp [F, F₁]; rw [cpow_half_sub_sq_gt hm hq]
  have hF_ioi : IntegrableOn F (Ioi m) :=
    hF₁_int.congr_fun (fun q hq ↦ (hF_ioi_eq hq).symm) measurableSet_Ioi
  have hF₀_int : IntegrableOn F₀ (Ioc 0 m) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).mp
      (Continuous.intervalIntegrable (by dsimp [F₀]; fun_prop) 0 m)
  have hF_ioc_eq : EqOn F F₀ (Ioc 0 m) := fun q hq ↦ by
    rcases lt_or_eq_of_le hq.2 with hqm | rfl
    · dsimp [F, F₀]; rw [cpow_half_sub_sq_lt hm hq.1 hqm]; ring_nf
    · dsimp [F, F₀]; simp [sub_self]
  have hF_ioc : IntegrableOn F (Ioc 0 m) :=
    hF₀_int.congr_fun (fun q hq ↦ (hF_ioc_eq hq).symm) measurableSet_Ioc
  rw [salpeterInnerIntegral_apply, ← Ioc_union_Ioi_eq_Ioi hm.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hF_ioc hF_ioi,
    setIntegral_congr_fun measurableSet_Ioc hF_ioc_eq,
    ← intervalIntegral.integral_of_le hm.le,
    setIntegral_congr_fun measurableSet_Ioi hF_ioi_eq]

private lemma im_integral_oscillatory_0m_neg {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hmt : m * t ≤ Real.pi) (x : ℝ) : (∫ q in (0 : ℝ)..m,
      exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)).im < 0 := by
  rw [← imCLM_apply, ← imCLM.intervalIntegral_comp_comm
    (Continuous.intervalIntegrable (by fun_prop) 0 m), intervalIntegral.integral_congr
    (g := fun q ↦ -(Real.sin (Real.sqrt (m ^ 2 - q ^ 2) * t) * Real.cosh (q * x))) fun q _ ↦ by
      rw [imCLM_apply, show -I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ) =
          ((-((Real.sqrt (m ^ 2 - q ^ 2) * t) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I]
      simp only [mul_im, ofReal_re, ofReal_im, add_re, add_im, mul_re, I_re, I_im, mul_zero,
        mul_one, add_zero, zero_add, Real.sin_neg]; ring,
    intervalIntegral.integral_neg, neg_lt_zero]
  exact intervalIntegral.integral_pos hm (Continuous.continuousOn (by fun_prop))
    (fun q _ ↦ mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      nlinarith [(Real.sqrt_le_sqrt (by nlinarith : m ^ 2 - q ^ 2 ≤ m ^ 2)).trans_eq
        (Real.sqrt_sq hm.le)])) (Real.cosh_pos _).le)
    ⟨m / 2, ⟨by linarith, by linarith⟩, mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos
      (Real.sqrt_pos.mpr (by nlinarith)) ht) ((mul_lt_mul_of_pos_right ((Real.sqrt_lt_sqrt
        (by nlinarith) (by nlinarith)).trans_eq (Real.sqrt_sq hm.le)) ht).trans_le hmt))
      (Real.cosh_pos _)⟩

private lemma salpeterInner_pre_ne_zero (m t : ℝ) :
    exp (I * (m : ℂ) * (t : ℂ)) / (I * (Real.pi : ℂ)) ≠ 0 :=
  div_ne_zero (exp_ne_zero _) (mul_ne_zero I_ne_zero real_pi_ne_zero)

private lemma im_integral_real_cosh_eq_zero (m x t : ℝ) (s : Set ℝ) : (∫ q in s,
    exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)).im = 0 := by
  rw [show (fun q : ℝ ↦ exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) *
      (Real.cosh (q * x) : ℂ)) = fun q : ℝ ↦ ((Real.exp (-Real.sqrt (q ^ 2 - m ^ 2) * t) *
      Real.cosh (q * x) : ℝ) : ℂ) from funext fun q ↦ by
      rw [ofReal_mul, ofReal_exp]; congr 2; push_cast; ring, integral_ofReal_eq, ofReal_im]

/-- Omitting `[0, m]` from `salpeterInnerIntegral` differs when `0 < m`, `0 < t`, `m * t ≤ π`. -/
theorem salpeterInnerIntegral_ne_omitted {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hmt : m * t ≤ Real.pi) (x : ℝ) :
    salpeterInnerIntegral m x t ≠ (exp (I * (m : ℂ) * (t : ℂ)) / (I * (Real.pi : ℂ))) *
      ∫ q in Ioi m, exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) *
        (Real.cosh (q * x) : ℂ) := by
  intro heq; rw [salpeterInnerIntegral_apply] at heq
  have him := congrArg Complex.im (mul_left_cancel₀ (salpeterInner_pre_ne_zero m t) heq)
  rw [add_im] at him; linarith [im_integral_oscillatory_0m_neg hm ht hmt x]

/-- Using real `Real.sqrt (q^2 - m^2)` on `(0, ∞)` differs from `salpeterInnerIntegral`. -/
theorem salpeterInnerIntegral_ne_realSqrt_Ioi_zero {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hmt : m * t ≤ Real.pi) (x : ℝ) :
    salpeterInnerIntegral m x t ≠ (exp (I * (m : ℂ) * (t : ℂ)) / (I * (Real.pi : ℂ))) *
      ∫ q in Ioi (0 : ℝ), exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) *
        (Real.cosh (q * x) : ℂ) := by
  intro heq; rw [salpeterInnerIntegral_apply] at heq
  have him := congrArg Complex.im (mul_left_cancel₀ (salpeterInner_pre_ne_zero m t) heq)
  rw [add_im, im_integral_real_cosh_eq_zero, im_integral_real_cosh_eq_zero, add_zero] at him
  linarith [im_integral_oscillatory_0m_neg hm ht hmt x]

/-! ### Section 4: Spacelike (`0 < t < x`) Contour Rotation -/

/-- Fourth-quadrant (`p → -i q`) contour rotation for `G_-^ε` (`0 < t < x`). -/
theorem salpeterPropagatorPMReg_minus_limit {m x t : ℝ} (hm : 0 < m) (ht : 0 < t) (hxt : t < x) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorPMReg m eps x t (-1)) (𝓝[>] 0)
      (𝓝 ((exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) *
        ((∫ q in (0 : ℝ)..m,
            exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ) - ((q * x : ℝ) : ℂ))) +
          ∫ q in Ioi m,
            exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) - ((q * x : ℝ) : ℂ))))) := by
  simpa only [neg_one_mul, neg_mul, one_mul, ofReal_neg, ← sub_eq_add_neg] using
    salpeterPropagatorPMReg_fourthQuadrant_tendsto (sgn := -1) hm ht (by linarith) (.inr rfl)

/-- First-quadrant (`p → i q`) contour rotation for `G_+^ε` (`0 < t < x`). -/
theorem salpeterPropagatorPMReg_plus_limit {m x t : ℝ} (hm : 0 < m) (ht : 0 < t) (hxt : t < x) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorPMReg m eps x t 1) (𝓝[>] 0)
      (𝓝 (-(exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) *
        ((∫ q in (0 : ℝ)..m,
            exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ) - ((q * x : ℝ) : ℂ))) +
          ∫ q in Ioi m,
            exp ((Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) - ((q * x : ℝ) : ℂ))))) := by
  simpa only [ofReal_one, one_mul, neg_one_mul, neg_mul, ← neg_div, ofReal_neg,
      ← sub_eq_add_neg] using
    salpeterPropagatorPMReg_quadrant_tendsto (m := m) (x := x) (t := t) (sgn := 1) (s := 1)
      (C := 0) (c := x - t) hm (sub_pos.mpr hxt) (.inl rfl) (.inl rfl)
      (fun _ z hz _ ↦ by rw [re_salpeterPhase_parts]; nlinarith [re_le_re_sqrtMassSqAddSq m hz,
        (im_sqrtMassSqAddSq_bounds m hz).1 (by linarith)])
      fun q hq ↦ by nlinarith [sqrt_sub_sq_le hq.le hm.le]

/-- Spacelike (`0 < t < x`) contour-rotated limit of `salpeterPropagatorReg` as `ε → 0⁺`. -/
theorem salpeterPropagatorReg_outer_tendsto {m x t : ℝ} (hm : 0 < m) (ht : 0 < t) (hxt : t < x) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorReg m eps x t) (𝓝[>] 0)
      (𝓝 (salpeterOuterIntegral m x t)) := by
  have hint_m : IntegrableOn (fun q : ℝ ↦ exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) -
      ((q * x : ℝ) : ℂ))) (Ioi m) :=
    integrableOn_Ioi_cexp_of_le (C := 0) (c := x) (ht.trans hxt) (by fun_prop) fun q _ ↦ by
      simp only [sub_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      nlinarith [mul_nonneg ht.le (Real.sqrt_nonneg (q ^ 2 - m ^ 2))]
  have hint_p : IntegrableOn (fun q : ℝ ↦ exp ((Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) -
      ((q * x : ℝ) : ℂ))) (Ioi m) :=
    integrableOn_Ioi_cexp_of_le (C := 0) (c := x - t) (sub_pos.mpr hxt) (by fun_prop)
      fun q hq ↦ by simp only [sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
                    nlinarith [sqrt_sub_sq_le hq.le hm.le]
  have hsinh (q : ℝ) : exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) - ((q * x : ℝ) : ℂ)) -
      exp ((Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ) - ((q * x : ℝ) : ℂ)) = (-2 : ℂ) *
      ((Real.sinh (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) : ℝ) : ℂ) := by
    rw [Real.sinh_eq]; push_cast
    simp_rw [sub_eq_add_neg, neg_mul, Complex.exp_add, Complex.exp_neg]
    ring
  have h_alg (a b c d : ℂ) : -a * (b + c) + a * (b + d) = a * (d - c) := by ring
  have hsum := (salpeterPropagatorPMReg_plus_limit hm ht hxt).add
    (salpeterPropagatorPMReg_minus_limit hm ht hxt)
  rw [h_alg, ← integral_sub hint_m hint_p] at hsum; simp_rw [hsinh, integral_const_mul] at hsum
  rw [← mul_assoc, show (exp (I * (m : ℂ) * (t : ℂ)) / (2 * I * (Real.pi : ℂ))) * (-2 : ℂ) =
      I * exp (I * (m : ℂ) * (t : ℂ)) / (Real.pi : ℂ) by
      field_simp [I_ne_zero, real_pi_ne_zero]; rw [I_sq], ← salpeterOuterIntegral_apply] at hsum
  exact hsum.congr'
    (Eventually.mono self_mem_nhdsWithin fun _ h ↦ (salpeterPropagatorReg_eq_add_pm m h x t).symm)

/-! ### Section 5: Massless Limit (`m = 0`) -/

private lemma add_I_mul_ofReal_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a : ℂ) + I * (b : ℂ) ≠ 0 := fun h ↦ ha (by simpa using congrArg Complex.re h)

/-- Exact rational evaluation of `salpeterPropagatorPMReg 0 eps x t sgn` for `ε > 0`. -/
theorem salpeterPropagatorPMReg_massless_eq {eps : ℝ} (heps : 0 < eps) (x t sgn : ℝ) :
    salpeterPropagatorPMReg 0 eps x t sgn =
      1 / (2 * (Real.pi : ℂ) * ((eps : ℂ) + I * ((t - sgn * x : ℝ) : ℂ))) := by
  rw [salpeterPropagatorPMReg_eq_integral_phase, setIntegral_congr_fun measurableSet_Ioi
      (g := fun p : ℝ ↦ exp (-((eps : ℂ) + I * ((t - sgn * x : ℝ) : ℂ)) * (p : ℂ)))
      fun p hp ↦ by rw [salpeterPhase_ofReal, salpeterHamiltonian_apply, zero_pow two_ne_zero,
        zero_add, Real.sqrt_sq hp.le, sub_zero]; congr 1; push_cast; ring,
    integral_exp_mul_complex_Ioi (by simp [heps]) 0, ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [add_I_mul_ofReal_ne_zero heps.ne' _, real_pi_ne_zero]

/-- Exact complex rational form `i (t - i ε) / (π (x^2 - (t - i ε)^2))` of
`salpeterPropagatorReg 0 eps x t` for `ε > 0`. -/
theorem salpeterPropagatorReg_massless_eq_complex {eps : ℝ} (heps : 0 < eps) (x t : ℝ) :
    salpeterPropagatorReg 0 eps x t =
      masslessPropagatorComplex ((t : ℂ) - I * (eps : ℂ)) (x : ℂ) := by
  rw [salpeterPropagatorReg_eq_add_pm 0 heps x t, salpeterPropagatorPMReg_massless_eq heps x t 1,
    salpeterPropagatorPMReg_massless_eq heps x t (-1), masslessPropagatorComplex_apply]
  have hne (y : ℝ) : (eps : ℂ) + I * (y : ℂ) ≠ 0 := add_I_mul_ofReal_ne_zero heps.ne' y
  push_cast; simp only [one_mul, neg_one_mul, sub_neg_eq_add]
  rw [show (x : ℂ) ^ 2 - ((t : ℂ) - I * (eps : ℂ)) ^ 2 = ((eps : ℂ) + I * ((t : ℂ) - (x : ℂ))) *
      ((eps : ℂ) + I * ((t : ℂ) + (x : ℂ))) by
    linear_combination -((eps : ℂ) ^ 2 + (t : ℂ) ^ 2 - (x : ℂ) ^ 2) * I_sq]
  field_simp [real_pi_ne_zero, ofReal_sub t x ▸ hne (t - x), ofReal_add t x ▸ hne (t + x)]
  ring_nf; rw [I_sq]; ring

/-- Massless limit `salpeterPropagatorReg 0 eps x t → salpeterPropagator 0 x t` as `ε → 0⁺` via
the complex rational continuation. -/
theorem tendsto_salpeterPropagatorReg_massless_via_complex {x t : ℝ} (hxt : x ^ 2 ≠ t ^ 2) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorReg 0 eps x t) (𝓝[>] 0)
      (𝓝 (salpeterPropagator 0 x t)) := by
  have hlim : ContinuousAt (fun eps : ℝ ↦ masslessPropagatorComplex ((t : ℂ) - I * (eps : ℂ))
      (x : ℂ)) 0 := by
    simp_rw [masslessPropagatorComplex_apply]; exact .div (by fun_prop) (by fun_prop) <| by
      simpa using mul_ne_zero real_pi_ne_zero (sub_ne_zero.mpr fun h ↦ hxt
        (by simpa [← ofReal_pow] using congrArg Complex.re h))
  exact ((show masslessPropagatorComplex ((t : ℂ) - I * ((0 : ℝ) : ℂ)) (x : ℂ) =
      salpeterPropagator 0 x t from by simp [salpeterPropagator_massless]) ▸
    hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ h ↦
      (salpeterPropagatorReg_massless_eq_complex h x t).symm)

private lemma integral_ofReal_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    (∫ q in Ioi (0 : ℝ), (Real.exp (-c * q) : ℂ)) = ((c : ℂ))⁻¹ := by
  rw [integral_ofReal_eq, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]; simp
private lemma integral_exp_add_mul_half {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ q in Ioi (0 : ℝ), ((Real.exp (-a * q) + s * Real.exp (-b * q) : ℝ) : ℂ) / 2) =
      (((a : ℂ))⁻¹ + (s : ℂ) * ((b : ℂ))⁻¹) / 2 := by
  rw [integral_div, integral_ofReal_eq, integral_add (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr
    ha) 0) ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul s), integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0]; simp

/-- Direct evaluation of `salpeterInnerIntegral 0 x t` inside the light cone (`|x| < t`). -/
theorem salpeterInnerIntegral_massless {x t : ℝ} (hxt : |x| < t) :
    salpeterInnerIntegral 0 x t = salpeterPropagator 0 x t := by
  have htm : 0 < t - x := by linarith [le_abs_self x]
  have htp : 0 < t + x := by linarith [neg_le_abs x]
  rw [salpeterInnerIntegral_apply, salpeterPropagator_massless, intervalIntegral.integral_same,
    zero_add, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, setIntegral_congr_fun
      measurableSet_Ioi (g := fun q : ℝ ↦ ((Real.exp (-(t - x) * q) +
        1 * Real.exp (-(t + x) * q) : ℝ) : ℂ) / 2) fun q hq ↦ by
      rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hq.le, Real.cosh_eq]; push_cast
      rw [mul_div_assoc', mul_add, ← exp_add, ← exp_add, one_mul]; congr 3 <;> ring,
    integral_exp_add_mul_half htm htp, show (x : ℂ) ^ 2 - (t : ℂ) ^ 2 =
      -(((t : ℂ) - (x : ℂ)) * ((t : ℂ) + (x : ℂ))) by ring]
  push_cast; field_simp [I_ne_zero, real_pi_ne_zero, ofReal_sub t x ▸ ofReal_ne_zero.mpr htm.ne',
    ofReal_add t x ▸ ofReal_ne_zero.mpr htp.ne']; rw [I_sq]; ring

/-- Direct evaluation of `salpeterOuterIntegral 0 x t` outside the light cone (`0 < t < x`). -/
theorem salpeterOuterIntegral_massless {x t : ℝ} (ht : 0 < t) (hxt : t < x) :
    salpeterOuterIntegral 0 x t = salpeterPropagator 0 x t := by
  have hxm : 0 < x - t := sub_pos.mpr hxt; have hxp : 0 < x + t := by linarith
  rw [salpeterOuterIntegral_apply, salpeterPropagator_massless, ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦
      ((Real.exp (-(x - t) * q) + (-1) * Real.exp (-(x + t) * q) : ℝ) : ℂ) / 2) fun q hq ↦ by
      rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hq.le, Real.sinh_eq]; push_cast
      rw [div_mul_eq_mul_div, sub_mul, ← exp_add, ← exp_add]; congr 2; ring,
    integral_exp_add_mul_half hxm hxp,
    show (x : ℂ) ^ 2 - (t : ℂ) ^ 2 = ((x : ℂ) - (t : ℂ)) * ((x : ℂ) + (t : ℂ)) by ring]
  push_cast; field_simp [real_pi_ne_zero, ofReal_sub x t ▸ ofReal_ne_zero.mpr hxm.ne',
    ofReal_add x t ▸ ofReal_ne_zero.mpr hxp.ne']; ring

/-- Half-line exponential evaluations of the contour-rotated `m = 0` pieces. -/
theorem salpeter_massless_contour_pieces {x t : ℝ} (ht : 0 < t) :
    (|x| < t → ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      (1 / (2 * I * (Real.pi : ℂ))) * ∫ q in Ioi (0 : ℝ), (Real.exp (-(t - sgn * x) * q) : ℂ) =
        1 / (2 * I * (Real.pi : ℂ) * ((t - sgn * x : ℝ) : ℂ))) ∧
    (t < x →
      (1 / (2 * I * (Real.pi : ℂ))) * ∫ q in Ioi (0 : ℝ), (Real.exp (-(x + t) * q) : ℂ) =
        1 / (2 * I * (Real.pi : ℂ) * ((x + t : ℝ) : ℂ)) ∧
      (I / (2 * (Real.pi : ℂ))) * ∫ q in Ioi (0 : ℝ), (Real.exp (-(x - t) * q) : ℂ) =
        I / (2 * (Real.pi : ℂ) * ((x - t : ℝ) : ℂ))) := by
  refine ⟨fun hxt sgn hs ↦ ?_, fun hxt ↦ ⟨?_, ?_⟩⟩
  · have hc : 0 < t - sgn * x := by
      rcases hs with rfl | rfl <;> linarith [le_abs_self x, neg_le_abs x]
    rw [integral_ofReal_exp_neg_mul hc]; field_simp [I_ne_zero, real_pi_ne_zero, hc.ne']
  · rw [integral_ofReal_exp_neg_mul (by linarith)]
    field_simp [I_ne_zero, real_pi_ne_zero, show x + t ≠ 0 by linarith]
  · rw [integral_ofReal_exp_neg_mul (sub_pos.mpr hxt)]
    field_simp [real_pi_ne_zero, (sub_pos.mpr hxt).ne']

/-! ### Section 6: Closed-Form Analytical Solution and Light-Cone Asymptotic -/

/-- Relativistic Yukawa Fourier cosine transform in terms of `Complex.besselK 1`. -/
theorem kowalski_besselK_fourier_cosine {α : ℂ} (hα : 0 < α.re) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    ∫ p in Ioi (0 : ℝ), exp (-α * (Real.sqrt (p ^ 2 + β ^ 2) : ℂ)) * (Real.cos (γ * p) : ℂ) =
      α * (β : ℂ) / (α ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ) *
        Complex.besselK 1 ((β : ℂ) * (α ^ 2 + (γ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) :=
  Complex.integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos hα hβ γ

/-- Exact Macdonald `K₁` evaluation of `salpeterPropagatorReg m eps x t` for `m > 0`, `ε > 0`. -/
theorem salpeterPropagatorReg_eq_besselK {m eps : ℝ} (hm : 0 < m) (heps : 0 < eps) (x t : ℝ) :
    salpeterPropagatorReg m eps x t =
      (exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)) / (Real.pi : ℂ)) *
        ((((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) /
            (((eps : ℂ) + I * (t : ℂ)) ^ 2 + (x : ℂ) ^ 2) ^ (1 / 2 : ℂ)) *
          Complex.besselK 1
            ((m : ℂ) * (((eps : ℂ) + I * (t : ℂ)) ^ 2 + (x : ℂ) ^ 2) ^ (1 / 2 : ℂ))) := by
  rw [salpeterPropagatorReg_eq_cosine_integral m heps x t]; simp_rw [← neg_mul]
  rw [kowalski_besselK_fourier_cosine (by simp [heps]) hm x]

/-- Connection `K_ν(z) = (i π / 2) exp (i π ν / 2) H_ν^(1)(i z)` on `{z : ℂ | 0 < z.re}`. -/
theorem besselK_to_hankelH1_eq (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Complex.besselK ν z = (I * (Real.pi : ℂ) / 2) * exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2) *
      Complex.hankelH1 ν (I * z) := Complex.besselK_eq_hankelH1_of_re_pos ν hz

/-- Limiting absorption boundary limit of `K₁(ε + i y)` as `ε → 0⁺` for `y > 0`. -/
theorem tendsto_besselK_add_I_mul_of_pos {y : ℝ} (hy : 0 < y) :
    Tendsto (fun eps : ℝ ↦ Complex.besselK 1 ((eps : ℂ) + I * (y : ℂ))) (𝓝[>] 0)
      (𝓝 (-(Real.pi / 2 : ℂ) * Complex.hankelH1 1 (-y : ℂ))) :=
  Complex.tendsto_besselK_add_I_mul_nhdsGT_zero hy

private lemma tendsto_salpeterPrefactor (m t : ℝ) :
    Tendsto (fun eps : ℝ ↦ exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)) / (Real.pi : ℂ))
      (𝓝[>] 0) (𝓝 (exp (I * (m : ℂ) * (t : ℂ)) / (Real.pi : ℂ))) := by
  simpa [mul_comm (t : ℂ) (m : ℂ), mul_assoc] using tendsto_nhdsGT_zero_of_cont
    (f := fun eps : ℝ ↦ exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)) / (Real.pi : ℂ)) (by fun_prop)

/-- Closed-form convergence `salpeterPropagatorReg m eps x t → salpeterPropagator m x t` outside
the light cone (`t^2 < x^2`, `m > 0`). -/
theorem tendsto_salpeterPropagatorReg_outer {m x t : ℝ} (hm : 0 < m) (hxt : t ^ 2 < x ^ 2) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorReg m eps x t) (𝓝[>] 0)
      (𝓝 (salpeterPropagator m x t)) := by
  have hlim := (tendsto_salpeterPrefactor m t).mul
    (Complex.tendsto_integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos_outer hm hxt)
  rw [show (exp (I * (m : ℂ) * (t : ℂ)) / (Real.pi : ℂ)) * _ = salpeterPropagator m x t from
    by rw [salpeterPropagator_outer hm.ne' hxt]; ring] at hlim
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun _ h ↦
    (salpeterPropagatorReg_eq_cosine_integral m h x t).symm)

/-- Closed-form convergence `salpeterPropagatorReg m eps x t → salpeterPropagator m x t` inside
the light cone (`x^2 < t^2`, `m > 0`, `t > 0`). -/
theorem tendsto_salpeterPropagatorReg_inner {m x t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hxt : x ^ 2 < t ^ 2) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorReg m eps x t) (𝓝[>] 0)
      (𝓝 (salpeterPropagator m x t)) := by
  have hlim := (tendsto_salpeterPrefactor m t).mul
    (Complex.tendsto_integral_cexp_neg_mul_sqrt_sq_add_sq_mul_cos_inner hm ht hxt)
  rw [show (exp (I * (m : ℂ) * (t : ℂ)) / (Real.pi : ℂ)) * _ = salpeterPropagator m x t from
    by rw [salpeterPropagator_inner hm.ne' hxt]; field_simp [real_pi_ne_zero]] at hlim
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun _ h ↦
    (salpeterPropagatorReg_eq_cosine_integral m h x t).symm)

/-- Agreement of `salpeterOuterIntegral m x t` with `salpeterPropagator m x t` (`0 < t < x`). -/
theorem salpeterOuterIntegral_eq_salpeterPropagator {m x t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hxt : t < x) : salpeterOuterIntegral m x t = salpeterPropagator m x t :=
  tendsto_nhds_unique (salpeterPropagatorReg_outer_tendsto hm ht hxt)
    (tendsto_salpeterPropagatorReg_outer hm (by nlinarith))

/-- Agreement of `salpeterInnerIntegral m x t` with `salpeterPropagator m x t` (`|x| < t`). -/
theorem salpeterInnerIntegral_eq_salpeterPropagator {m x t : ℝ} (hm : 0 < m) (hxt : |x| < t) :
    salpeterInnerIntegral m x t = salpeterPropagator m x t :=
  tendsto_nhds_unique (salpeterPropagatorReg_inner_tendsto hm hxt)
    (tendsto_salpeterPropagatorReg_inner hm (lt_of_le_of_lt (abs_nonneg x) hxt)
      (by nlinarith [sq_abs x, abs_nonneg x]))

private lemma tendsto_I_mul_div_pi_add {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ I * (t : ℂ) / ((Real.pi : ℂ) * ((x + t : ℝ) : ℂ)))
      (𝓝[>] t) (𝓝 (I / (2 * (Real.pi : ℂ)))) :=
  (show I * (t : ℂ) / ((Real.pi : ℂ) * ((t + t : ℝ) : ℂ)) = I / (2 * (Real.pi : ℂ)) by
    push_cast; field_simp [real_pi_ne_zero, ofReal_ne_zero.mpr ht.ne']; ring) ▸
    (continuousAt_const.div (continuousAt_const.mul (continuous_ofReal.continuousAt.comp
      (continuousAt_id.add continuousAt_const))) (mul_ne_zero real_pi_ne_zero
        (ofReal_ne_zero.mpr (by dsimp; linarith)))).tendsto.mono_left nhdsWithin_le_nhds

/-- Light-cone `1 / (x - t)` asymptotic for the massive propagator as `x → t⁺`. -/
theorem tendsto_sub_mul_salpeterPropagator_nhdsGT {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ ((x - t : ℝ) : ℂ) * salpeterPropagator m x t) (𝓝[>] t)
      (𝓝 (I / (2 * (Real.pi : ℂ)) * exp (I * (m : ℂ) * (t : ℂ)))) := by
  let r : ℝ → ℝ := fun x ↦ m * Real.sqrt (x ^ 2 - t ^ 2)
  have hr : Tendsto r (𝓝[>] t) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [r] using ((by fun_prop : Continuous r).tendsto t).mono_left nhdsWithin_le_nhds,
    Eventually.mono self_mem_nhdsWithin fun x (hx : t < x) ↦
      mul_pos hm (Real.sqrt_pos.mpr (by nlinarith))⟩
  have hlim := ((tendsto_I_mul_div_pi_add ht).mul (tendsto_const_nhds (x := exp (I * (m : ℂ) *
    (t : ℂ))))).mul (continuous_ofReal.continuousAt.tendsto.comp ((show Tendsto (fun u : ℝ ↦
      u * Real.besselK 1 u) (𝓝[>] 0) (𝓝 1) from by
        simpa using Real.tendsto_rpow_mul_besselK_nhdsGT_zero zero_lt_one).comp hr))
  rw [ofReal_one, mul_one] at hlim
  refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : t < x) ↦ ?_)
  have hxt : t ^ 2 < x ^ 2 := by nlinarith
  dsimp only; rw [salpeterPropagator_outer hm.ne' hxt]; dsimp [r]; push_cast
  field_simp [real_pi_ne_zero, ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hxt)).ne',
    ofReal_add x t ▸ ofReal_ne_zero.mpr (by linarith)]
  rw [← ofReal_pow, Real.sq_sqrt (sub_pos.mpr hxt).le]; push_cast; ring

/-- Light-cone `1 / (x - t)` asymptotic for the massless propagator as `x → t⁺`. -/
theorem tendsto_sub_mul_salpeterPropagator_massless_nhdsGT {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ ((x - t : ℝ) : ℂ) * salpeterPropagator 0 x t) (𝓝[>] t)
      (𝓝 (I / (2 * (Real.pi : ℂ)))) := by
  refine (tendsto_I_mul_div_pi_add ht).congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_)
  dsimp only; rw [salpeterPropagator_massless, show (x : ℂ) ^ 2 - (t : ℂ) ^ 2 =
    ((x : ℂ) - (t : ℂ)) * ((x : ℂ) + (t : ℂ)) by ring]
  push_cast; field_simp [real_pi_ne_zero, ofReal_sub x t ▸ ofReal_ne_zero.mpr
    (sub_ne_zero.mpr (hx : t < x).ne'), ofReal_add x t ▸ ofReal_ne_zero.mpr (by linarith)]

end Papers.arxiv_2407_00096
end
