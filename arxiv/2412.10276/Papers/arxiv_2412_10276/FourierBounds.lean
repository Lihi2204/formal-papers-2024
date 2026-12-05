module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10276.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fourier Transform Gradient Bound and Characteristic Function Estimate (Section 4)

Formalization of Section 4 of Bobkov and Götze, *Quantified Cramér–Wold Continuity Theorem for
the Kantorovich Transport Distance* (`arXiv:2412.10276`):

- Unnormalized Fourier transform $\widehat{u}(t) = \int_{\mathbb{R}^d} e^{i \langle t, x \rangle}
  u(x) \, dx$ (Equation (4.1)) and its connection to Mathlib's `FourierTransform.fourier` (`𝓕`)
  and `MeasureTheory.charFun`.
- Plancherel pairing identity between Schwartz test functions and $L^1$ functions.
- **Lemma 4.1** (`integral_norm_sq_unnormFourier_mul_norm_sq_le`, Equation (4.2)): for any
  $1$-Lipschitz function $u : \mathbb{R}^d \to \mathbb{R}$ supported on the closed ball $B_r$
  ($r \ge 0$),
  $$\int_{\mathbb{R}^d} |\widehat{u}(t)|^2 \, \|t\|^2 \, dt \le \omega_d (2\pi r)^d.$$
- **Lemma 4.2** (`norm_charFun_sub_le_two_mul_norm_mul_unitSphereMaxSlicedW1`): for probability
  measures $\mu, \nu$ on $\mathbb{R}^d$ with finite first moments and any $t \in \mathbb{R}^d$,
  $$\|\widehat{\mu}(t) - \widehat{\nu}(t)\| \le
    2 \|t\| \sup_{\|\theta\| = 1} W_1(\langle \cdot, \theta \rangle_\# \mu,
      \langle \cdot, \theta \rangle_\# \nu).$$

## Main declarations

- `Papers.arxiv_2412_10276.unitBallVolume`
- `Papers.arxiv_2412_10276.unnormFourier`
- `Papers.arxiv_2412_10276.integral_schwartz_mul_fourier`
- `Papers.arxiv_2412_10276.integral_norm_sq_unnormFourier_mul_norm_sq_le`
- `Papers.arxiv_2412_10276.norm_charFun_sub_le_two_mul_norm_mul_unitSphereMaxSlicedW1`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 4, Equation (4.1), Lemma 4.1 (Equation (4.2)), and Lemma 4.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate FourierTransform LineDeriv
open scoped Topology Convolution SchwartzMap

namespace Papers.arxiv_2412_10276

/-! ### 1. Euclidean Unit Ball Volume $\omega_d$ -/

section UnitBallVolume

/-- Volume $\omega_d$ of the closed unit ball $B_1 = \{x \in \mathbb{R}^d : \|x\| \le 1\}$. -/
def unitBallVolume (d : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Definitional expansion of `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := rfl

/-- The Euclidean unit ball volume $\omega_d$ is strictly positive in every dimension $d$. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def]
  exact ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne

/-- Volume of a closed ball of radius $r \ge 0$ in $\mathbb{R}^d$:
$\mathrm{vol}(B_r) = \omega_d r^d$. -/
theorem volume_real_closedBall_eq (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      unitBallVolume d * r ^ d := by
  rw [unitBallVolume_def, Measure.addHaar_real_closedBall' volume _ hr,
    Measure.addHaar_real_closedBall' volume _ zero_le_one]
  simp [mul_comm]

end UnitBallVolume

/-! ### 2. Unnormalized Fourier Transform and Plancherel Pairing (Equation (4.1)) -/

section UnnormFourier

/-- Unnormalized Fourier transform $\widehat{u}(t) = \int_{\mathbb{R}^d} e^{i \langle t, x \rangle}
u(x) \, dx$ from Equation (4.1). -/
def unnormFourier {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (⟪t, x⟫ * Complex.I) * (u x : ℂ)

/-- Definitional expansion of `unnormFourier`. -/
theorem unnormFourier_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    unnormFourier u t =
      ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (⟪t, x⟫ * Complex.I) * (u x : ℂ) := rfl

/-- Relation between `unnormFourier` and Mathlib's `FourierTransform.fourier` (`𝓕`):
$\widehat{u}(t) = \mathcal{F}(u_{\mathbb{C}})(-(2\pi)^{-1} t)$. -/
theorem unnormFourier_eq_fourier {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    unnormFourier u t =
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (u x : ℂ)) (-(2 * Real.pi)⁻¹ • t) := by
  rw [unnormFourier_def, Real.fourier_eq']
  congr with x
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
    Complex.ofReal_ofNat, inner_smul_right, real_inner_comm t x]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  congr 2
  field_simp [hpi]

/-- Uniform $L^1$ bound $\|\widehat{u}(t)\| \le \int |u(x)| \, dx$. -/
theorem norm_unnormFourier_le_integral_norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖unnormFourier u t‖ ≤ ∫ x : EuclideanSpace ℝ (Fin d), |u x| := by
  rw [unnormFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr with x
  have hexp : ‖Complex.exp (⟪t, x⟫ * Complex.I)‖ = 1 := by
    rw [show (⟪t, x⟫ : ℂ) * Complex.I = (⟪t, x⟫ : ℝ) * Complex.I by simp,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- For a nonnegative measurable density $w$, $\widehat{w}(t)$ equals the characteristic function
`MeasureTheory.charFun` of the measure $w \, dx$. -/
theorem unnormFourier_eq_charFun_withDensity {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (hw_meas : Measurable w)
    (t : EuclideanSpace ℝ (Fin d)) :
    unnormFourier w t =
      MeasureTheory.charFun (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) t := by
  rw [unnormFourier_def, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal hw_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr with x
  rw [ENNReal.toReal_ofReal (hw_nn x), Complex.real_smul, mul_comm, real_inner_comm]

/-- Convolution theorem for `unnormFourier`: if $u, w$ are continuous with compact support, then
$\widehat{u * w}(t) = \widehat{u}(t) \widehat{w}(t)$. -/
theorem unnormFourier_convol {d : ℕ}
    {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hw_cont : Continuous w) (hw_supp : HasCompactSupport w)
    (t : EuclideanSpace ℝ (Fin d)) :
    unnormFourier (fun x ↦ ∫ y, u (x - y) * w y) t =
      unnormFourier u t * unnormFourier w t := by
  classical
  have hu_int : Integrable u := hu_cont.integrable_of_hasCompactSupport hu_supp
  have hw_int : Integrable w := hw_cont.integrable_of_hasCompactSupport hw_supp
  rw [unnormFourier_def]
  have hinner_eq : ∀ x, Complex.exp (⟪t, x⟫ * Complex.I) * ((∫ y, u (x - y) * w y : ℝ) : ℂ) =
      ∫ y, Complex.exp (⟪t, x⟫ * Complex.I) * ((u (x - y) : ℂ) * (w y : ℂ)) := by
    intro x
    have hofReal : ((∫ y, u (x - y) * w y : ℝ) : ℂ) =
        ∫ y, ((u (x - y) * w y : ℝ) : ℂ) := (integral_ofReal).symm
    rw [hofReal, ← integral_const_mul]
    congr with y
    simp [Complex.ofReal_mul]
  simp_rw [hinner_eq]
  have hprod_int : Integrable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪t, x⟫ * Complex.I) * ((u (x - y) : ℂ) * (w y : ℂ))) (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |u (p.1 - p.2)| * |w p.2|) (volume.prod volume) := by
      have h0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |u p.1| * |w p.2|) (volume.prod volume) := hu_int.abs.mul_prod hw_int.abs
      have hmeas_pres : MeasurePreserving
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) := by
        refine ⟨by fun_prop, ?_⟩
        symm
        apply Measure.prod_eq
        intro s₀ t₀ hs₀ ht₀
        rw [Measure.map_apply (by fun_prop) (hs₀.prod ht₀)]
        have hpre : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (p.1 - p.2, p.2)) ⁻¹' (s₀ ×ˢ t₀) =
            {p | p.2 ∈ t₀ ∧ p.1 ∈ (fun x ↦ x + p.2) '' s₀} := by
          ext ⟨x, y⟩
          simp [sub_eq_add_neg, and_comm]
        have hpre_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            p.2 ∈ t₀ ∧ p.1 ∈ (fun x ↦ x + p.2) '' s₀} :=
          hpre ▸ (hs₀.prod ht₀).preimage (by fun_prop)
        rw [hpre, Measure.prod_apply_symm hpre_meas]
        have hsec : ∀ y, (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) ⁻¹'
            {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.2 ∈ t₀ ∧ p.1 ∈ (fun x ↦ x + p.2) '' s₀} =
            if y ∈ t₀ then (fun x ↦ x + y) '' s₀ else ∅ := by
          intro y
          ext x
          by_cases hy : y ∈ t₀ <;> simp [hy]
        simp_rw [hsec]
        have hvol_sec : ∀ y, volume (if y ∈ t₀ then (fun x ↦ x + y) '' s₀ else ∅) =
            t₀.indicator (fun _ ↦ volume s₀) y := by
          intro y
          by_cases hy : y ∈ t₀
          · simp [hy, image_add_right]
          · simp [hy]
        simp_rw [hvol_sec, lintegral_indicator ht₀, setLIntegral_const]
      exact hmeas_pres.integrable_comp_of_integrable h0
    refine Integrable.mono' hdom ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)).mul
          continuous_const)).mul
        ((Complex.continuous_ofReal.comp
          (hu_cont.comp (continuous_fst.sub continuous_snd))).mul
          (Complex.continuous_ofReal.comp (hw_cont.comp continuous_snd)))) |>.aestronglyMeasurable
    · have hexp : ‖Complex.exp (⟪t, p.1⟫ * Complex.I)‖ = 1 := by
        rw [show (⟪t, p.1⟫ : ℂ) * Complex.I = (⟪t, p.1⟫ : ℝ) * Complex.I by simp,
          Complex.norm_exp_ofReal_mul_I]
      simp [Function.uncurry, hexp, Complex.norm_real, Real.norm_eq_abs]
  rw [integral_integral_swap hprod_int]
  have hshift : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ x, Complex.exp (⟪t, x⟫ * Complex.I) * ((u (x - y) : ℂ) * (w y : ℂ)) =
        unnormFourier u t * (Complex.exp (⟪t, y⟫ * Complex.I) * (w y : ℂ)) := by
    intro y
    rw [← integral_add_right_eq_self _ y]
    have hsimp : ∀ x, Complex.exp (⟪t, x + y⟫ * Complex.I) * ((u (x + y - y) : ℂ) * (w y : ℂ)) =
        (Complex.exp (⟪t, x⟫ * Complex.I) * (u x : ℂ)) *
          (Complex.exp (⟪t, y⟫ * Complex.I) * (w y : ℂ)) := by
      intro x
      rw [add_sub_cancel_right, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    simp_rw [hsimp, integral_mul_const, unnormFourier_def]
  simp_rw [hshift, integral_const_mul, unnormFourier_def]

/-- Fubini/Plancherel pairing for a Schwartz function $U \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$
and an integrable function $D \in L^1(\mathbb{R}^d, \mathbb{C})$:
$$\int_{\mathbb{R}^d} U(x) \, D(x) \, dx =
  \int_{\mathbb{R}^d} \mathcal{F}(U)(\xi) \, \mathcal{F}(D)(-\xi) \, d\xi.$$ -/
theorem integral_schwartz_mul_fourier {d : ℕ}
    (U : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {D : EuclideanSpace ℝ (Fin d) → ℂ} (hD : Integrable D) :
    ∫ x : EuclideanSpace ℝ (Fin d), U x * D x =
      ∫ ξ : EuclideanSpace ℝ (Fin d), 𝓕 (U : EuclideanSpace ℝ (Fin d) → ℂ) ξ * 𝓕 D (-ξ) := by
  have hFU_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (𝓕 U) ξ) :=
    (𝓕 U).integrable
  have hprod_int : Integrable (Function.uncurry fun ξ x : EuclideanSpace ℝ (Fin d) ↦
      𝓕 (U : EuclideanSpace ℝ (Fin d) → ℂ) ξ * (𝐞 (-inner ℝ x (-ξ)) • D x))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖(𝓕 U) p.1‖ * ‖D p.2‖) (volume.prod volume) :=
      hFU_int.norm.mul_prod hD.norm
    refine Integrable.mono' hdom ?_ (ae_of_all _ fun p ↦ ?_)
    · have hchar : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (𝐞 (-inner ℝ p.2 (-p.1)) : ℂ)) :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).comp
          (continuous_snd.inner continuous_fst.neg).neg
      exact (((𝓕 U).continuous.comp continuous_fst).mul hchar).aestronglyMeasurable.mul
        hD.aestronglyMeasurable.comp_snd |>.congr (ae_of_all _ fun p ↦ by
          simp [Function.uncurry, Circle.smul_def, SchwartzMap.fourier_coe, mul_assoc])
    · rw [← SchwartzMap.fourier_coe]
      simp [Function.uncurry, Circle.norm_smul]
  have hrhs : ∫ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 (U : EuclideanSpace ℝ (Fin d) → ℂ) ξ * 𝓕 D (-ξ) =
      ∫ ξ : EuclideanSpace ℝ (Fin d), ∫ x : EuclideanSpace ℝ (Fin d),
        𝓕 (U : EuclideanSpace ℝ (Fin d) → ℂ) ξ * (𝐞 (-inner ℝ x (-ξ)) • D x) := by
    congr with ξ
    rw [Real.fourier_eq D (-ξ), ← integral_const_mul]
  rw [hrhs, integral_integral_swap hprod_int]
  congr with x
  have hfactor : ∀ ξ : EuclideanSpace ℝ (Fin d),
      𝓕 (U : EuclideanSpace ℝ (Fin d) → ℂ) ξ * (𝐞 (-inner ℝ x (-ξ)) • D x) =
        (𝐞 (inner ℝ x ξ) • 𝓕 (U : EuclideanSpace ℝ (Fin d) → ℂ) ξ) * D x := by
    intro ξ
    simp only [inner_neg_right, neg_neg, Circle.smul_def]
    ring
  simp_rw [hfactor, integral_mul_const]
  congr 1
  have hinv : 𝓕⁻ (𝓕 U) x = U x := by
    rw [FourierTransform.fourierInv_fourier_eq]
  rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, SchwartzMap.fourier_coe]
  congr with v
  rw [real_inner_comm]

end UnnormFourier

/-! ### 3. Plancherel Gradient Bound (Lemma 4.1, Equation (4.2)) -/

section Lemma4_1

private lemma hasCompactSupport_of_vanish_outside_closedBall {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : ∀ x, r < ‖x‖ → u x = 0) :
    HasCompactSupport u := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) r) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hnot
  exact hx (hsupp x (not_le.1 hnot))

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        (2 * Real.sin (θ / 2)) ^ 2 := by
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul (θ / 2)
        rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_sq'] at this
        linarith
      have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        rwa [mul_div_cancel₀ _ two_ne_zero] at this
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hcos, hsin2]
      nlinarith [sq_nonneg (Real.sin (θ / 2)), sq_nonneg (Real.cos (θ / 2))]
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
      have h0 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h0
    have h2 : |2 * Real.sin (θ / 2)| ≤ |θ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact sq_le_sq.mpr (by rwa [abs_abs])
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma lineDeriv_complex_eq_ofReal {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (v x : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (fun y ↦ (u y : ℂ)) x v =
      ((lineDeriv ℝ u x v : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ u x := (hu.differentiable (by decide)).differentiableAt
  have h1 : HasLineDerivAt ℝ u (fderiv ℝ u x v) x v := hd.hasFDerivAt.hasLineDerivAt v
  have h2 : HasLineDerivAt ℝ (fun y ↦ (u y : ℂ)) ((fderiv ℝ u x v : ℝ) : ℂ) x v :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).hasLineDerivAt v
  rw [h1.lineDeriv, h2.lineDeriv]

private lemma sum_sq_lineDeriv_le_one {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (huLip : LipschitzWith 1 u) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x
      (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 ≤ 1 := by
  have hd : DifferentiableAt ℝ u x := (hu.differentiable (by decide)).differentiableAt
  have hderiv_eq : ∀ k : Fin d,
      ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 =
        (fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))) ^ 2 := by
    intro k
    rw [lineDeriv_complex_eq_ofReal hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 1
    exact (hd.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single k (1 : ℝ))).lineDeriv
  simp_rw [hderiv_eq]
  have hgrad : ∑ k : Fin d, (fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))) ^ 2 =
      ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ u x)‖ ^ 2 := by
    set g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ u x)
    have hcoord : ∀ k : Fin d, fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ)) = g.ofLp k := by
      intro k
      have h1 : fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ)) =
          ⟪g, EuclideanSpace.single k (1 : ℝ)⟫ := by
        simp [g]
      rw [h1, EuclideanSpace.inner_single_right]
      simp
    simp_rw [hcoord]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hgrad]
  have hnorm_le : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ u x)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simpa using norm_fderiv_le_of_lipschitz ℝ huLip (x₀ := x)
  nlinarith [norm_nonneg ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ u x))]

private lemma integrable_finset_sum_of_integrable {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_of_integrable {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ x, ∑ k ∈ s, f k x ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ k ∈ s, f k x) μ :=
      integrable_finset_sum_of_integrable fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add ha_int hs_int, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_norm_sq_unnormFourier_mul_norm_sq_le_of_smooth {d : ℕ}
    {r : ℝ} (hr : 0 < r) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u) (hu_lip : LipschitzWith 1 u)
    (hu_supp : ∀ x, r < ‖x‖ → u x = 0) :
    ∫ t : EuclideanSpace ℝ (Fin d), ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2 ≤
      unitBallVolume d * (2 * Real.pi * r) ^ d := by
  have hcs : HasCompactSupport (fun x ↦ (u x : ℂ)) :=
    (hasCompactSupport_of_vanish_outside_closedBall hu_supp).comp_left Complex.ofReal_zero
  let U : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_smooth)
  have hline_fourier : ∀ (k : Fin d) (ξ : EuclideanSpace ℝ (Fin d)),
      ‖(𝓕 (LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) U)) ξ‖ ^ 2 =
        (2 * Real.pi * ⟪ξ, EuclideanSpace.single k (1 : ℝ)⟫) ^ 2 * ‖(𝓕 U) ξ‖ ^ 2 := by
    intro k ξ
    have htg : (inner ℝ · (EuclideanSpace.single k (1 : ℝ))).HasTemperateGrowth := by fun_prop
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  have hline_apply : ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      (LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) U) x =
        lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ)) := by
    intro k x
    rw [SchwartzMap.lineDerivOp_apply]
    rfl
  have hk_eq : ∀ k : Fin d,
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        (2 * Real.pi * ⟪ξ, EuclideanSpace.single k (1 : ℝ)⟫) ^ 2 * ‖(𝓕 U) ξ‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := by
    intro k
    have hpl := SchwartzMap.integral_norm_sq_fourier
      (LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) U)
    simp_rw [hline_fourier k, hline_apply k] at hpl
    exact hpl
  have hsum_lhs : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin d, (2 * Real.pi * ⟪ξ, EuclideanSpace.single k (1 : ℝ)⟫) ^ 2 * ‖(𝓕 U) ξ‖ ^ 2) =
      fun ξ ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 U) ξ‖ ^ 2 := by
    ext ξ
    rw [← Finset.sum_mul]
    congr 1
    have hterm : ∀ k : Fin d,
        (2 * Real.pi * ⟪ξ, EuclideanSpace.single k (1 : ℝ)⟫) ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ.ofLp k) ^ 2 := by
      intro k
      rw [EuclideanSpace.inner_single_right]
      simp [mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hsq_int : ∀ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖g ξ‖ ^ 2) := by
    intro g
    obtain ⟨C, hC⟩ := g.decay' 0 0
    have hC_nn : 0 ≤ C := by
      have h0 := hC 0
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact (norm_nonneg _).trans h0
    refine Integrable.mono' (g.integrable.norm.const_mul C)
      (g.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, mul_comm]
    have hξ := hC ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ
    exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  have hint_lhs_k : ∀ k : Fin d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * ⟪ξ, EuclideanSpace.single k (1 : ℝ)⟫) ^ 2 * ‖(𝓕 U) ξ‖ ^ 2) := by
    intro k
    simp_rw [← hline_fourier k]
    exact hsq_int _
  have hint_rhs_k : ∀ k : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2) := by
    intro k
    simp_rw [← hline_apply k]
    exact hsq_int (LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) U)
  have hsum_int :
      ∫ ξ : EuclideanSpace ℝ (Fin d), (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 U) ξ‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ∑ k : Fin d, ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x
          (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := by
    calc ∫ ξ, (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 U) ξ‖ ^ 2
        = ∫ ξ, ∑ k : Fin d,
            (2 * Real.pi * ⟪ξ, EuclideanSpace.single k (1 : ℝ)⟫) ^ 2 * ‖(𝓕 U) ξ‖ ^ 2 := by
          rw [hsum_lhs]
      _ = ∑ k : Fin d, ∫ ξ,
            (2 * Real.pi * ⟪ξ, EuclideanSpace.single k (1 : ℝ)⟫) ^ 2 * ‖(𝓕 U) ξ‖ ^ 2 :=
          integral_finset_sum_of_integrable fun k _ ↦ hint_lhs_k k
      _ = ∑ k : Fin d, ∫ x,
            ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ hk_eq k
      _ = ∫ x, ∑ k : Fin d,
            ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 :=
          (integral_finset_sum_of_integrable fun k _ ↦ hint_rhs_k k).symm
  have hgrad_bound :
      ∫ x : EuclideanSpace ℝ (Fin d),
        ∑ k : Fin d, ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x
          (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 ≤
      unitBallVolume d * r ^ d := by
    have h_ind : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ k : Fin d, ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x
          (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 ≤
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      · rw [Set.indicator_of_mem hx]
        exact sum_sq_lineDeriv_le_one hu_smooth hu_lip x
      · rw [Set.indicator_of_notMem hx]
        rw [mem_closedBall_zero_iff, not_le] at hx
        have hvan : ∀ k : Fin d,
            lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ)) = 0 := by
          intro k
          have hev : (fun y ↦ (u y : ℂ)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
            simp [hu_supp y hy]
          rw [hev.lineDeriv_eq]
          exact ((hasFDerivAt_const (0 : ℂ) x).hasLineDerivAt
            (EuclideanSpace.single k (1 : ℝ))).lineDeriv
        simp only [hvan, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, le_refl]
    calc ∫ x, ∑ k : Fin d,
          ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2
        ≤ ∫ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator
            (fun _ ↦ (1 : ℝ)) x :=
          integral_mono (integrable_finset_sum_of_integrable fun k _ ↦ hint_rhs_k k)
            ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
              measurableSet_closedBall) h_ind
      _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
      _ = unitBallVolume d * r ^ d := volume_real_closedBall_eq d hr.le
  have hcov : ∫ t : EuclideanSpace ℝ (Fin d), ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2 =
      (2 * Real.pi) ^ d *
        ∫ ξ : EuclideanSpace ℝ (Fin d), (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 U) ξ‖ ^ 2 := by
    have hcongr : (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) =
        fun t ↦ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 U) ξ‖ ^ 2) (-(2 * Real.pi)⁻¹ • t) := by
      ext t
      dsimp only
      rw [unnormFourier_eq_fourier]
      have hU_apply : (𝓕 U) (-(2 * Real.pi)⁻¹ • t) =
          𝓕 (fun x ↦ (u x : ℂ)) (-(2 * Real.pi)⁻¹ • t) :=
        congrFun (SchwartzMap.fourier_coe U) _
      rw [hU_apply]
      have hnorm_smul : ‖(-(2 * Real.pi)⁻¹) • t‖ = (2 * Real.pi)⁻¹ * ‖t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (inv_pos.2 (mul_pos two_pos Real.pi_pos))]
      rw [hnorm_smul]
      field_simp [Real.pi_ne_zero]
    rw [hcongr]
    have hsmul := Measure.integral_comp_smul volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 U) ξ‖ ^ 2)
      (-(2 * Real.pi)⁻¹)
    rw [hsmul, finrank_euclideanSpace_fin, neg_pow, abs_inv, abs_mul, abs_pow, abs_pow,
      abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.2 (mul_pos two_pos Real.pi_pos)), inv_pow, inv_inv,
      smul_eq_mul]
  rw [hcov, hsum_int]
  calc (2 * Real.pi) ^ d *
        ∫ x, ∑ k : Fin d, ‖lineDeriv ℝ (fun y ↦ (u y : ℂ)) x
          (EuclideanSpace.single k (1 : ℝ))‖ ^ 2
      ≤ (2 * Real.pi) ^ d * (unitBallVolume d * r ^ d) :=
        mul_le_mul_of_nonneg_left hgrad_bound (by positivity)
    _ = unitBallVolume d * (2 * Real.pi * r) ^ d := by
        rw [mul_pow]
        ring

/-- **Lemma 4.1** (Bobkov–Götze, `arXiv:2412.10276`, Section 4, Equation (4.2)):
For any $1$-Lipschitz function $u : \mathbb{R}^d \to \mathbb{R}$ supported on the closed ball
$B_r = \{x \in \mathbb{R}^d : \|x\| \le r\}$ ($r \ge 0$),
$$\int_{\mathbb{R}^d} |\widehat{u}(t)|^2 \, \|t\|^2 \, dt \le \omega_d (2\pi r)^d.$$ -/
theorem integral_norm_sq_unnormFourier_mul_norm_sq_le {d : ℕ}
    {r : ℝ} (hr : 0 ≤ r) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lip : LipschitzWith 1 u) (hu_supp : ∀ x, r < ‖x‖ → u x = 0) :
    ∫ t : EuclideanSpace ℝ (Fin d), ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2 ≤
      unitBallVolume d * (2 * Real.pi * r) ^ d := by
  have hu_cs : HasCompactSupport u := hasCompactSupport_of_vanish_outside_closedBall hu_supp
  have hu_int : Integrable u := hu_lip.continuous.integrable_of_hasCompactSupport hu_cs
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    { rIn := ε n / 2
      rOut := ε n
      rIn_pos := half_pos (hε_pos n)
      rIn_lt_rOut := half_lt_self (hε_pos n) }
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (b n).normed volume
  let u_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ ∫ y, u (x - y) * φ n y
  have hun_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u_n n) := by
    intro n
    have hconv : u_n n = (φ n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) := by
      ext x
      simp [u_n, convolution, mul_comm]
    rw [hconv]
    exact (b n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (b n).contDiff_normed hu_int.locallyIntegrable
  have hun_supp : ∀ n, ∀ x, r + ε n < ‖x‖ → u_n n x = 0 := by
    intro n x hx
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n)
    · rw [mem_ball_zero_iff] at hy
      have hxy : r < ‖x - y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
        linarith
      rw [hu_supp (x - y) hxy, zero_mul]
    · have hφ0 : φ n y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support (φ n) := hne
        rw [(b n).support_normed_eq] at hmem
        exact hy hmem
      rw [hφ0, mul_zero]
  have hu_bound : ∀ x, |u x| ≤ |u 0| + r := by
    intro x
    by_cases hx : r < ‖x‖
    · rw [hu_supp x hx, abs_zero]
      linarith [abs_nonneg (u 0)]
    · have h1 : |u x - u 0| ≤ ‖x‖ := by
        simpa [Real.dist_eq, dist_zero_right] using hu_lip.dist_le_mul x 0
      have h2 : |u x| ≤ |u 0| + |u x - u 0| := by
        have := abs_add_le (u 0) (u x - u 0)
        simpa using this
      linarith [not_lt.1 hx]
  have hint_prod : ∀ n x, Integrable (fun y ↦ u (x - y) * φ n y) := by
    intro n x
    refine Integrable.mono' ((b n).integrable_normed.const_mul (|u 0| + r))
      ((hu_lip.continuous.comp (continuous_const.sub continuous_id)).mul
        (b n).continuous_normed).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b n).nonneg_normed y)]
    exact mul_le_mul_of_nonneg_right (hu_bound (x - y)) ((b n).nonneg_normed y)
  have hun_lip : ∀ n, LipschitzWith 1 (u_n n) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hdiff : u_n n x - u_n n x' = ∫ y, (u (x - y) - u (x' - y)) * φ n y := by
      dsimp only [u_n]
      rw [← integral_sub (hint_prod n x) (hint_prod n x')]
      congr with y
      ring
    have hdiff_int : Integrable (fun y ↦ |(u (x - y) - u (x' - y)) * φ n y|) :=
      ((hint_prod n x).sub (hint_prod n x')).abs.congr (ae_of_all _ fun y ↦ by simp [sub_mul])
    rw [hdiff]
    calc |∫ y, (u (x - y) - u (x' - y)) * φ n y|
        ≤ ∫ y, |(u (x - y) - u (x' - y)) * φ n y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖x - x'‖ * φ n y := by
          refine integral_mono hdiff_int
            ((b n).integrable_normed.const_mul ‖x - x'‖) fun y ↦ ?_
          rw [abs_mul, abs_of_nonneg ((b n).nonneg_normed y)]
          refine mul_le_mul_of_nonneg_right ?_ ((b n).nonneg_normed y)
          have h := hu_lip.dist_le_mul (x - y) (x' - y)
          simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using h
      _ = ‖x - x'‖ * ∫ y, φ n y := integral_const_mul _ _
      _ = ‖x - x'‖ := by rw [(b n).integral_normed, mul_one]
  have hun_fourier : ∀ n t, unnormFourier (u_n n) t = unnormFourier u t * unnormFourier (φ n) t :=
    fun n t ↦ unnormFourier_convol hu_lip.continuous hu_cs (b n).continuous_normed
      (b n).hasCompactSupport_normed t
  have hφ_tendsto : ∀ t, Tendsto (fun n ↦ unnormFourier (φ n) t) atTop (𝓝 1) := by
    intro t
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖unnormFourier (φ n) t - 1‖ ≤ ‖t‖ * ε n := by
      intro n
      have h1 : (1 : ℂ) = ∫ y, (φ n y : ℂ) := by
        rw [← Complex.ofReal_one, ← (b n).integral_normed (μ := volume)]
        exact (integral_ofReal).symm
      have hdiff : unnormFourier (φ n) t - 1 =
          ∫ y, (Complex.exp (⟪t, y⟫ * Complex.I) - 1) * (φ n y : ℂ) := by
        conv_lhs => rw [unnormFourier_def, h1]
        rw [← integral_sub]
        · congr with y; ring
        · refine Integrable.mono' ((b n).integrable_normed) ?_ (ae_of_all _ fun y ↦ ?_)
          · exact ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
                continuous_const)).mul
              (Complex.continuous_ofReal.comp (b n).continuous_normed)).aestronglyMeasurable
          · have hexp : ‖Complex.exp (⟪t, y⟫ * Complex.I)‖ = 1 := by
              rw [show (⟪t, y⟫ : ℂ) * Complex.I = (⟪t, y⟫ : ℝ) * Complex.I by simp,
                Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ((b n).nonneg_normed y)]
        · exact Complex.ofRealCLM.integrable_comp (b n).integrable_normed
      rw [hdiff]
      calc ‖∫ y, (Complex.exp (⟪t, y⟫ * Complex.I) - 1) * (φ n y : ℂ)‖
          ≤ ∫ y, ‖(Complex.exp (⟪t, y⟫ * Complex.I) - 1) * (φ n y : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, (‖t‖ * ε n) * φ n y := by
            refine integral_mono ?_ ((b n).integrable_normed.const_mul (‖t‖ * ε n)) fun y ↦ ?_
            · refine Integrable.mono' ((b n).integrable_normed.const_mul 2) ?_
                (ae_of_all _ fun y ↦ ?_)
              · exact (((Complex.continuous_exp.comp
                  ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
                    continuous_const)).sub continuous_const).mul
                  (Complex.continuous_ofReal.comp
                    (b n).continuous_normed)).norm.aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg ((b n).nonneg_normed y)]
                have hexp1 : ‖Complex.exp (⟪t, y⟫ * Complex.I) - 1‖ ≤ 2 := by
                  calc ‖Complex.exp (⟪t, y⟫ * Complex.I) - 1‖
                      ≤ ‖Complex.exp (⟪t, y⟫ * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                    _ = 2 := by
                        rw [show (⟪t, y⟫ : ℂ) * Complex.I = (⟪t, y⟫ : ℝ) * Complex.I by simp,
                          Complex.norm_exp_ofReal_mul_I, norm_one]
                        norm_num
                exact mul_le_mul_of_nonneg_right hexp1 ((b n).nonneg_normed y)
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ((b n).nonneg_normed y)]
              by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε n)
              · rw [mem_ball_zero_iff] at hy
                have hexp_lip : ‖Complex.exp (⟪t, y⟫ * Complex.I) - 1‖ ≤ |⟪t, y⟫| :=
                  norm_exp_ofReal_mul_I_sub_one_le ⟪t, y⟫
                have hcs_in : |⟪t, y⟫| ≤ ‖t‖ * ε n :=
                  (abs_real_inner_le_norm t y).trans
                    (mul_le_mul_of_nonneg_left hy.le (norm_nonneg t))
                exact mul_le_mul_of_nonneg_right (hexp_lip.trans hcs_in)
                  ((b n).nonneg_normed y)
              · have hφ0 : φ n y = 0 := by
                  by_contra hne
                  have hmem : y ∈ Function.support (φ n) := hne
                  rw [(b n).support_normed_eq] at hmem
                  exact hy hmem
                simp [φ, hφ0]
        _ = ‖t‖ * ε n := by rw [integral_const_mul, (b n).integral_normed, mul_one]
    have hε_lim : Tendsto (fun n : ℕ ↦ ‖t‖ * ε n) atTop (𝓝 0) := by
      have h1 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.const_mul ‖t‖
    exact squeeze_zero (fun n ↦ norm_nonneg _) hbound hε_lim
  have hsmul_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ (-(2 * Real.pi)⁻¹) • t) :=
    continuous_id.const_smul (-(2 * Real.pi)⁻¹)
  have hmeas_u : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) := by
    have hcont_u : Continuous (unnormFourier u) := by
      have h1 : ∀ t, unnormFourier u t =
          𝓕 (fun x ↦ (u x : ℂ)) (-(2 * Real.pi)⁻¹ • t) :=
        unnormFourier_eq_fourier u
      rw [funext h1]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp hu_int)).comp hsmul_cont
    exact ((hcont_u.norm.pow 2).mul (continuous_norm.pow 2)).measurable
  have hmeas_un : ∀ n, Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2) := by
    intro n
    have h1 : (fun t ↦ ‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2) =
        fun t ↦ (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) * ‖unnormFourier (φ n) t‖ ^ 2 := by
      ext t
      rw [hun_fourier, norm_mul, mul_pow]
      ring
    rw [h1]
    have hcont_φ : Continuous (unnormFourier (φ n)) := by
      have h2 : ∀ t, unnormFourier (φ n) t =
          𝓕 (fun x ↦ (φ n x : ℂ)) (-(2 * Real.pi)⁻¹ • t) :=
        unnormFourier_eq_fourier (φ n)
      rw [funext h2]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp (b n).integrable_normed)).comp
        hsmul_cont
    exact hmeas_u.mul (hcont_φ.norm.pow 2).measurable
  have hlim_pt : ∀ t, Tendsto (fun n ↦ ENNReal.ofReal (‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2))) := by
    intro t
    refine ENNReal.tendsto_ofReal ?_
    have h1 : (fun n ↦ ‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2) =
        fun n ↦ (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) * ‖unnormFourier (φ n) t‖ ^ 2 := by
      ext n
      rw [hun_fourier, norm_mul, mul_pow]
      ring
    rw [h1]
    have h2 : Tendsto (fun n ↦ ‖unnormFourier (φ n) t‖ ^ 2) atTop (𝓝 1) := by
      simpa using ((hφ_tendsto t).norm).pow 2
    simpa using h2.const_mul (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2)
  have hstep_n : ∀ n,
      ∫⁻ t, ENNReal.ofReal (‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2) ≤
        ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * (r + ε n)) ^ d) := by
    intro n
    have hrn : 0 < r + ε n := by linarith [hε_pos n]
    have hbound_n := integral_norm_sq_unnormFourier_mul_norm_sq_le_of_smooth
      hrn (hun_smooth n) (hun_lip n) (hun_supp n)
    have hcs_n : HasCompactSupport (fun x ↦ (u_n n x : ℂ)) :=
      (hasCompactSupport_of_vanish_outside_closedBall (hun_supp n)).comp_left Complex.ofReal_zero
    let Un : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      hcs_n.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hun_smooth n))
    have hint_Un : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        ‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2) := by
      have hcongr : (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2) =
          fun t ↦ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2) (-(2 * Real.pi)⁻¹ • t) := by
        ext t
        dsimp only
        rw [unnormFourier_eq_fourier]
        have hU_apply : (𝓕 Un) (-(2 * Real.pi)⁻¹ • t) =
            𝓕 (fun x ↦ (u_n n x : ℂ)) (-(2 * Real.pi)⁻¹ • t) :=
          congrFun (SchwartzMap.fourier_coe Un) _
        rw [hU_apply]
        have hnorm_smul : ‖(-(2 * Real.pi)⁻¹) • t‖ = (2 * Real.pi)⁻¹ * ‖t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (inv_pos.2 (mul_pos two_pos Real.pi_pos))]
        rw [hnorm_smul]
        field_simp [Real.pi_ne_zero]
      rw [hcongr]
      have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 :=
        neg_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
        (Homeomorph.smul (Units.mk0 _ hc)).toMeasurableEquiv
      have hint_ξ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2) := by
        obtain ⟨C, hC⟩ := (𝓕 Un).decay' 0 0
        have hC_nn : 0 ≤ C := by
          have h0 := hC 0
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
          exact (norm_nonneg _).trans h0
        have h_est : ∀ ξ : EuclideanSpace ℝ (Fin d),
            ‖(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2‖ ≤
              (2 * Real.pi) ^ 2 * C * (‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖) := by
          intro ξ
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hξ := hC ξ
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ
          calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2
              = (2 * Real.pi) ^ 2 * ‖(𝓕 Un) ξ‖ * (‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖) := by ring
            _ ≤ (2 * Real.pi) ^ 2 * C * (‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ (by positivity))
                  (by positivity)
        refine Integrable.mono' (((𝓕 Un).integrable_pow_mul volume 2).const_mul _)
          (by fun_prop) (ae_of_all _ h_est)
      have hint_map : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2) (volume.map e) := by
        change Integrable _ (volume.map fun x ↦ (-(2 * Real.pi)⁻¹) • x)
        rw [Measure.map_addHaar_smul volume hc]
        exact hint_ξ.smul_measure ENNReal.ofReal_ne_top
      exact (MeasureTheory.integrable_map_equiv e _).1 hint_map
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Un (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hbound_n
  have hfatou : ∫⁻ t, ENNReal.ofReal (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) ≤
      ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * r) ^ d) := by
    have hliminf_pt : ∀ t, ENNReal.ofReal (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) =
        liminf (fun n ↦ ENNReal.ofReal (‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2)) atTop :=
      fun t ↦ (hlim_pt t).liminf_eq.symm
    simp_rw [hliminf_pt]
    refine (MeasureTheory.lintegral_liminf_le fun n ↦ (hmeas_un n).ennreal_ofReal).trans ?_
    have hrhs_tendsto : Tendsto (fun n ↦
        ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * (r + ε n)) ^ d))
        atTop (𝓝 (ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * r) ^ d))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n : ℕ ↦ r + ε n) atTop (𝓝 r) := by
        simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r
      exact ((h1.const_mul (2 * Real.pi)).pow d).const_mul (unitBallVolume d)
    calc liminf (fun n ↦ ∫⁻ t, ENNReal.ofReal (‖unnormFourier (u_n n) t‖ ^ 2 * ‖t‖ ^ 2)) atTop
        ≤ liminf (fun n ↦ ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * (r + ε n)) ^ d))
            atTop :=
          liminf_le_liminf (Eventually.of_forall hstep_n)
            (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * r) ^ d) := hrhs_tendsto.liminf_eq
  have hint_u : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_u.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by positivity)).1
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hmeas_u.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (unitBallVolume_pos d).le (by positivity)) hfatou

end Lemma4_1

/-! ### 4. Characteristic Function Bound by Max-Sliced $W_1$ (Lemma 4.2) -/

section Lemma4_2

private lemma charFun_map_inner_apply {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasureTheory.charFun (μ.map fun x ↦ ⟪x, θ⟫) r =
      MeasureTheory.charFun μ (r • θ) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr with x
  simp [inner_smul_right, mul_comm]

private lemma abs_re_charFun_real_sub_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {r : ℝ} (hr : 0 < r) :
    |(MeasureTheory.charFun μ r - MeasureTheory.charFun ν r).re| ≤
      r * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hν
  let u : ℝ → ℝ := fun x ↦ r⁻¹ * Real.cos (r * x)
  have huLip : LipschitzWith 1 u := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hcos := Real.lipschitzWith_cos.dist_le_mul (r * x) (r * y)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hcos
    calc |r⁻¹ * Real.cos (r * x) - r⁻¹ * Real.cos (r * y)|
        = r⁻¹ * |Real.cos (r * x) - Real.cos (r * y)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hr)]
      _ ≤ r⁻¹ * |r * x - r * y| := mul_le_mul_of_nonneg_left hcos (inv_nonneg.2 hr.le)
      _ = |x - y| := by
          rw [← mul_sub, abs_mul, abs_of_pos hr, inv_mul_cancel_left₀ hr.ne']
  have huintμ : Integrable u μ := hμ.integrable_of_lipschitzWith huLip
  have huintν : Integrable u ν := hν.integrable_of_lipschitzWith huLip
  have hre : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (MeasureTheory.charFun ρ r).re = r * ∫ x, u x ∂ρ := by
    intro ρ _
    have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)) ρ := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      have harg : (r : ℂ) * (x : ℂ) * Complex.I = ((r * x : ℝ) : ℂ) * Complex.I := by
        simp
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [charFun_apply_real, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_exp,
      integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have harg : (r : ℂ) * (x : ℂ) * Complex.I = ((r * x : ℝ) : ℂ) * Complex.I := by
      simp
    rw [Complex.reCLM_apply, harg, Complex.exp_ofReal_mul_I_re]
  rw [Complex.sub_re, hre μ, hre ν, ← mul_sub, abs_mul, abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [abs_le]
  constructor
  · have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ) (ν := ν) huLip.neg huintμ.neg huintν.neg
    have h2 : ∫ x, (-u) x ∂μ - ∫ x, (-u) x ∂ν = -(∫ x, u x ∂μ - ∫ x, u x ∂ν) := by
      simp [integral_neg]; ring
    rw [h2] at h1
    have h3 := ENNReal.toReal_mono hfin h1
    by_cases hnonneg : 0 ≤ -(∫ x, u x ∂μ - ∫ x, u x ∂ν)
    · rw [ENNReal.toReal_ofReal hnonneg] at h3
      linarith
    · push Not at hnonneg
      linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ ν)]
  · have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ) (ν := ν) huLip huintμ huintν
    have h3 := ENNReal.toReal_mono hfin h1
    by_cases hnonneg : 0 ≤ ∫ x, u x ∂μ - ∫ x, u x ∂ν
    · rwa [ENNReal.toReal_ofReal hnonneg] at h3
    · push Not at hnonneg
      linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ ν)]

private lemma abs_im_charFun_real_sub_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {r : ℝ} (hr : 0 < r) :
    |(MeasureTheory.charFun μ r - MeasureTheory.charFun ν r).im| ≤
      r * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hν
  let u : ℝ → ℝ := fun x ↦ r⁻¹ * Real.sin (r * x)
  have huLip : LipschitzWith 1 u := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hsin := Real.lipschitzWith_sin.dist_le_mul (r * x) (r * y)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hsin
    calc |r⁻¹ * Real.sin (r * x) - r⁻¹ * Real.sin (r * y)|
        = r⁻¹ * |Real.sin (r * x) - Real.sin (r * y)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hr)]
      _ ≤ r⁻¹ * |r * x - r * y| := mul_le_mul_of_nonneg_left hsin (inv_nonneg.2 hr.le)
      _ = |x - y| := by
          rw [← mul_sub, abs_mul, abs_of_pos hr, inv_mul_cancel_left₀ hr.ne']
  have huintμ : Integrable u μ := hμ.integrable_of_lipschitzWith huLip
  have huintν : Integrable u ν := hν.integrable_of_lipschitzWith huLip
  have him : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (MeasureTheory.charFun ρ r).im = r * ∫ x, u x ∂ρ := by
    intro ρ _
    have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)) ρ := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      have harg : (r : ℂ) * (x : ℂ) * Complex.I = ((r * x : ℝ) : ℂ) * Complex.I := by
        simp
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [charFun_apply_real, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_exp,
      integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have harg : (r : ℂ) * (x : ℂ) * Complex.I = ((r * x : ℝ) : ℂ) * Complex.I := by
      simp
    rw [Complex.imCLM_apply, harg, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sub_im, him μ, him ν, ← mul_sub, abs_mul, abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [abs_le]
  constructor
  · have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ) (ν := ν) huLip.neg huintμ.neg huintν.neg
    have h2 : ∫ x, (-u) x ∂μ - ∫ x, (-u) x ∂ν = -(∫ x, u x ∂μ - ∫ x, u x ∂ν) := by
      simp [integral_neg]; ring
    rw [h2] at h1
    have h3 := ENNReal.toReal_mono hfin h1
    by_cases hnonneg : 0 ≤ -(∫ x, u x ∂μ - ∫ x, u x ∂ν)
    · rw [ENNReal.toReal_ofReal hnonneg] at h3
      linarith
    · push Not at hnonneg
      linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ ν)]
  · have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ) (ν := ν) huLip huintμ huintν
    have h3 := ENNReal.toReal_mono hfin h1
    by_cases hnonneg : 0 ≤ ∫ x, u x ∂μ - ∫ x, u x ∂ν
    · rwa [ENNReal.toReal_ofReal hnonneg] at h3
    · push Not at hnonneg
      linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ ν)]

private lemma hasFiniteMoment_map_inner {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : TauCeti.HasFiniteMoment 1 μ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) :
    TauCeti.HasFiniteMoment 1 (μ.map fun x ↦ ⟪x, θ⟫) := by
  have hLip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, θ⟫) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← inner_sub_left]
    exact (abs_real_inner_le_norm (x - y) θ).trans_eq (by rw [hθ, mul_one, dist_eq_norm])
  exact hμ.map (fun _ ↦ measurable_edist_right) hLip.continuous.measurable hLip

/-- **Lemma 4.2** (Bobkov–Götze, `arXiv:2412.10276`, Section 4):
For probability measures $\mu, \nu$ on $\mathbb{R}^d$ with finite first moments and any
$t \in \mathbb{R}^d$,
$$\|\widehat{\mu}(t) - \widehat{\nu}(t)\| \le
  2 \|t\| \sup_{\|\theta\| = 1} W_1(\langle \cdot, \theta \rangle_\# \mu,
    \langle \cdot, \theta \rangle_\# \nu).$$ -/
theorem norm_charFun_sub_le_two_mul_norm_mul_unitSphereMaxSlicedW1 {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖MeasureTheory.charFun μ t - MeasureTheory.charFun ν t‖ ≤
      2 * ‖t‖ * unitSphereMaxSlicedW1 μ ν := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have hr : 0 < ‖t‖ := norm_pos_iff.2 ht
    let θ : EuclideanSpace ℝ (Fin d) := ‖t‖⁻¹ • t
    have hθ : ‖θ‖ = 1 := by
      simp [θ, norm_smul, inv_mul_cancel₀ hr.ne']
    have ht_eq : ‖t‖ • θ = t := by
      simp [θ, smul_smul, mul_inv_cancel₀ hr.ne']
    have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ).mp hν
    have h1d : ‖MeasureTheory.charFun (μ.map fun x ↦ ⟪x, θ⟫) ‖t‖ -
        MeasureTheory.charFun (ν.map fun x ↦ ⟪x, θ⟫) ‖t‖‖ ≤
        2 * ‖t‖ * (TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal := by
      have hre := abs_re_charFun_real_sub_le (hasFiniteMoment_map_inner hμ hθ)
        (hasFiniteMoment_map_inner hν hθ) hr
      have him := abs_im_charFun_real_sub_le (hasFiniteMoment_map_inner hμ hθ)
        (hasFiniteMoment_map_inner hν hθ) hr
      calc ‖MeasureTheory.charFun (μ.map fun x ↦ ⟪x, θ⟫) ‖t‖ -
            MeasureTheory.charFun (ν.map fun x ↦ ⟪x, θ⟫) ‖t‖‖
          ≤ |(MeasureTheory.charFun (μ.map fun x ↦ ⟪x, θ⟫) ‖t‖ -
              MeasureTheory.charFun (ν.map fun x ↦ ⟪x, θ⟫) ‖t‖).re| +
            |(MeasureTheory.charFun (μ.map fun x ↦ ⟪x, θ⟫) ‖t‖ -
              MeasureTheory.charFun (ν.map fun x ↦ ⟪x, θ⟫) ‖t‖).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ ‖t‖ * (TauCeti.wassersteinEDist 1
              (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal +
            ‖t‖ * (TauCeti.wassersteinEDist 1
              (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal :=
            add_le_add hre him
        _ = 2 * ‖t‖ * (TauCeti.wassersteinEDist 1
              (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal := by ring
    rw [charFun_map_inner_apply, charFun_map_inner_apply, ht_eq] at h1d
    exact h1d.trans (mul_le_mul_of_nonneg_left (le_unitSphereMaxSlicedW1 hfin hθ) (by positivity))

end Lemma4_2

end Papers.arxiv_2412_10276
