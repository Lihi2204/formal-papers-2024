module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import Papers.arxiv_2409_01720.GeneratorEstimates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Second-Order Taylor Remainder and Small-Jump Ball Estimate

Formalizes the second-order Taylor integral remainder, the corrected error factors $C_1(x)$ and
$C_2(x)$, and the small-jump ball upper bound for $\mathcal{L}^{ball} V(x)$ from Section 4 of
Victoria Knopova and Yana Mokanu, *On ergodic property of the solution to a Lévy-driven SDE*
(`arXiv:2409.01720`).

## Main declarations

- `Papers.arxiv_2409_01720.taylor_integral_remainder_contDiff2`:
  Second-order Taylor integral remainder for $C^2$ functions on $\mathbb{R}^d$.
- `Papers.arxiv_2409_01720.radialLyapunov_taylor_remainder`:
  Explicit Taylor remainder formula for $V(x) = 1 + \phi^p(x)$ when $\|x + \theta h\| > 1$.
- `Papers.arxiv_2409_01720.ballC1`, `Papers.arxiv_2409_01720.ballC2`,
  `Papers.arxiv_2409_01720.tendsto_ballC1_cobounded`,
  `Papers.arxiv_2409_01720.tendsto_ballC2_cobounded`:
  Corrected asymptotic error factors $C_1(x), C_2(x) \to 1$ as $\|x\| \to \infty$.
- `Papers.arxiv_2409_01720.integrableOn_radialLyapunov_ball_of_sq`,
  `Papers.arxiv_2409_01720.ballGeneratorPart_radialLyapunov_le`:
  Integrability and repaired small-jump ball upper bound with coefficient $\frac{p}{2}$.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter Bornology
open scoped Topology

private lemma radialLyapunovBase_contDiff {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) : ContDiff ℝ 2 φ :=
  ((isSmoothRadialLyapunovBase_def φ).mp hφ).1

private lemma radialLyapunovBase_nonneg {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (x : State d) : 0 ≤ φ x :=
  ((isSmoothRadialLyapunovBase_def φ).mp hφ).2.1 x

private lemma continuous_radialLyapunov_base {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (radialLyapunov φ p) := by
  have heq : radialLyapunov φ p = fun x ↦ 1 + φ x ^ p := funext (radialLyapunov_def φ p)
  rw [heq]
  exact continuous_const.add ((radialLyapunovBase_contDiff hφ).continuous.rpow_const fun _ ↦
    Or.inr hp)

/-- Second-order Taylor remainder with integral form for a function that is $C^2$ along the
line segment $[x, x + h]$:
$$f(x + h) - f(x) - Df(x)(h) = \int_0^1 (1 - \theta) D^2 f(x + \theta h)(h, h)\, d\theta.$$ -/
theorem taylor_integral_remainder_contDiff2 {d : ℕ} {f : State d → ℝ} {x h : State d}
    (hcd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + θ • h)) :
    f (x + h) - f x - fderiv ℝ f x h =
      ∫ θ in (0 : ℝ)..1, (1 - θ) * (iteratedFDeriv ℝ 2 f (x + θ • h) ![h, h]) := by
  let γ : ℝ → State d := fun θ ↦ x + θ • h
  let g : ℝ → ℝ := fun θ ↦ f (γ θ) + (1 - θ) * fderiv ℝ f (γ θ) h
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ h θ := fun θ ↦ by
    have hd := (hasDerivAt_const θ x).add ((hasDerivAt_id θ).smul_const h)
    convert hd using 1
    · ext t; simp [γ]
    · simp
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((1 - θ) * (iteratedFDeriv ℝ 2 f (γ θ) ![h, h])) θ := by
    intro θ hθ
    have hθI : θ ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hθ
    have hcdθ := hcd θ hθI
    have hf1 : HasFDerivAt f (fderiv ℝ f (γ θ)) (γ θ) :=
      (hcdθ.differentiableAt (by decide)).hasFDerivAt
    have hcomp1 : HasDerivAt (fun t ↦ f (γ t)) (fderiv ℝ f (γ θ) h) θ :=
      hf1.comp_hasDerivAt θ (hγ_deriv θ)
    have hf2 : HasFDerivAt (fun y ↦ fderiv ℝ f y h) ((fderiv ℝ (fderiv ℝ f) (γ θ)).flip h) (γ θ) :=
      hcdθ.hasFDerivAt_fderiv_apply (by norm_num) h
    have hcomp2 : HasDerivAt (fun t ↦ fderiv ℝ f (γ t) h)
        (((fderiv ℝ (fderiv ℝ f) (γ θ)).flip h) h) θ :=
      hf2.comp_hasDerivAt θ (hγ_deriv θ)
    have hcoef : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := by
      convert (hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ) using 1
      · ext t; simp
      · norm_num
    have hprod := hcoef.mul hcomp2
    have hflip : ((fderiv ℝ (fderiv ℝ f) (γ θ)).flip h) h = iteratedFDeriv ℝ 2 f (γ θ) ![h, h] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    convert hcomp1.add hprod using 1
    rw [hflip]
    ring
  have hint : IntervalIntegrable
      (fun θ ↦ (1 - θ) * (iteratedFDeriv ℝ 2 f (γ θ) ![h, h])) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    intro θ hθ
    have hcdθ := hcd θ hθ
    have hcont_it : ContinuousAt (iteratedFDeriv ℝ 2 f) (γ θ) :=
      hcdθ.continuousAt_iteratedFDeriv (by decide)
    have hcont_γ : ContinuousAt γ θ :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcomp_it : ContinuousAt (fun t ↦ iteratedFDeriv ℝ 2 f (γ t)) θ :=
      hcont_it.comp hcont_γ
    have happ_cont : ContinuousAt
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ State d) ℝ ![h, h])
        (iteratedFDeriv ℝ 2 f (γ θ)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ State d) ℝ ![h, h]).continuous.continuousAt
    have hcont_eval : ContinuousAt (fun t ↦ iteratedFDeriv ℝ 2 f (γ t) ![h, h]) θ :=
      happ_cont.comp_of_eq hcomp_it rfl
    have hcont_lin : ContinuousAt (fun t : ℝ ↦ 1 - t) θ :=
      (continuous_const.sub continuous_id).continuousAt
    exact (hcont_lin.mul hcont_eval).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg0 : g 0 = f x + fderiv ℝ f x h := by simp [g, γ]
  have hg1 : g 1 = f (x + h) := by simp [g, γ]
  rw [hftc, hg1, hg0]
  ring

private lemma radialLyapunov_eventuallyEq_norm_rpow {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {z : State d} (hz : 1 < ‖z‖) :
    radialLyapunov φ p =ᶠ[𝓝 z] fun y : State d ↦ 1 + ‖y‖ ^ p := by
  have hopen : IsOpen {y : State d | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hz] with y hy
  exact radialLyapunov_eq_of_one_lt_norm hφ p hy

private lemma contDiffAt_radialLyapunov_of_one_lt_norm {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {z : State d} (hz : 1 < ‖z‖) :
    ContDiffAt ℝ 2 (radialLyapunov φ p) z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hcd : ContDiffAt ℝ 2 (fun y : State d ↦ 1 + ‖y‖ ^ p) z :=
    contDiffAt_const.add ((contDiffAt_norm ℝ hz0).rpow_const_of_ne (norm_ne_zero_iff.mpr hz0))
  exact hcd.congr_of_eventuallyEq (radialLyapunov_eventuallyEq_norm_rpow hφ p hz)

private lemma iteratedFDeriv_two_radialLyapunov_apply {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {z : State d} (hz : 1 < ‖z‖) (h : State d) :
    iteratedFDeriv ℝ 2 (radialLyapunov φ p) z ![h, h] =
      p * ‖h‖ ^ 2 * (‖z‖ ^ (p - 2) * (1 + (p - 2) * angleCos z h ^ 2)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have heq := radialLyapunov_eventuallyEq_norm_rpow hφ p hz
  have hfd1 : fderiv ℝ (radialLyapunov φ p) =ᶠ[𝓝 z] fderiv ℝ (fun y : State d ↦ 1 + ‖y‖ ^ p) :=
    heq.fderiv
  have hfd1' : fderiv ℝ (fun y : State d ↦ 1 + ‖y‖ ^ p) =ᶠ[𝓝 z]
      fderiv ℝ (fun y : State d ↦ ‖y‖ ^ p) := by
    have hopen : IsOpen {y : State d | y ≠ 0} := isOpen_ne
    filter_upwards [hopen.mem_nhds hz0] with y _
    ext v
    rw [fderiv_const_add]
  have hit : iteratedFDeriv ℝ 2 (radialLyapunov φ p) z ![h, h] =
      iteratedFDeriv ℝ 2 (fun y : State d ↦ ‖y‖ ^ p) z ![h, h] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, (hfd1.trans hfd1').fderiv_eq]
  rw [hit, TauCeti.iteratedFDeriv_two_norm_rpow_apply p hz0 h h, real_inner_self_eq_norm_sq h]
  by_cases hh : h = 0
  · simp [hh]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hinner : inner ℝ z h = ‖z‖ * ‖h‖ * angleCos z h := by
      rw [angleCos_eq_inner_div hz0 hh]
      field_simp [hz_pos.ne', norm_ne_zero_iff.mpr hh]
    have hpow : ‖z‖ ^ (p - 4) * ‖z‖ ^ 2 = ‖z‖ ^ (p - 2) := by
      calc ‖z‖ ^ (p - 4) * ‖z‖ ^ 2
          = ‖z‖ ^ (p - 4) * ‖z‖ ^ (2 : ℝ) := by norm_cast
        _ = ‖z‖ ^ ((p - 4) + 2) := (Real.rpow_add hz_pos _ _).symm
        _ = ‖z‖ ^ (p - 2) := by ring_nf
    rw [hinner]
    calc p * (p - 2) * ‖z‖ ^ (p - 4) * (‖z‖ * ‖h‖ * angleCos z h) *
          (‖z‖ * ‖h‖ * angleCos z h) + p * ‖z‖ ^ (p - 2) * ‖h‖ ^ 2
        = p * (p - 2) * (‖z‖ ^ (p - 4) * ‖z‖ ^ 2) * ‖h‖ ^ 2 * angleCos z h ^ 2 +
            p * ‖z‖ ^ (p - 2) * ‖h‖ ^ 2 := by ring
      _ = p * (p - 2) * ‖z‖ ^ (p - 2) * ‖h‖ ^ 2 * angleCos z h ^ 2 +
            p * ‖z‖ ^ (p - 2) * ‖h‖ ^ 2 := by rw [hpow]
      _ = p * ‖h‖ ^ 2 * (‖z‖ ^ (p - 2) * (1 + (p - 2) * angleCos z h ^ 2)) := by ring

/-- Exact second-order Taylor remainder for $V(x) = 1 + \phi^p(x)$ along a step $h$ staying
strictly outside the unit ball:
$$V(x + h) - V(x) - \nabla V(x) \cdot h = p \|h\|^2 \int_0^1 (1 - \theta) \|x + \theta h\|^{p-2}
  \left(1 + (p - 2) \gamma_{x + \theta h, h}^2\right) d\theta.$$ -/
theorem radialLyapunov_taylor_remainder {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {x h : State d}
    (hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 1 < ‖x + θ • h‖) :
    radialLyapunov φ p (x + h) - radialLyapunov φ p x - fderiv ℝ (radialLyapunov φ p) x h =
      p * ‖h‖ ^ 2 * ∫ θ in (0 : ℝ)..1,
        (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2) := by
  have hcd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (radialLyapunov φ p) (x + θ • h) :=
    fun θ hθ ↦ contDiffAt_radialLyapunov_of_one_lt_norm hφ p (hseg θ hθ)
  rw [taylor_integral_remainder_contDiff2 hcd, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hθI : θ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hθ
  rw [iteratedFDeriv_two_radialLyapunov_apply hφ p (hseg θ hθI) h]
  ring

/-- Corrected upper error factor $C_1(x)$ for $\phi^{ball}_+(x)$ (eq. (43)), using
$(1 - \|x\|^{\lambda - 1})^{4 - p}$ in the second denominator. -/
noncomputable def ballC1 {d : ℕ} (x : State d) (p lam : ℝ) : ℝ :=
  (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) +
    2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p)

lemma ballC1_def {d : ℕ} (x : State d) (p lam : ℝ) :
    ballC1 x p lam =
      (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) +
        2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p) := by
  rfl

/-- Lower error factor $C_2(x) = (1 + \|x\|^{\lambda - 1})^{p - 4}$ for
$(p - 2)\phi^{ball}_-(x)$ (eq. (43)). -/
noncomputable def ballC2 {d : ℕ} (x : State d) (p lam : ℝ) : ℝ :=
  (1 + ‖x‖ ^ (lam - 1)) ^ (p - 4)

lemma ballC2_def {d : ℕ} (x : State d) (p lam : ℝ) :
    ballC2 x p lam = (1 + ‖x‖ ^ (lam - 1)) ^ (p - 4) := by
  rfl

private lemma tendsto_norm_rpow_lam_sub_one (d : ℕ) {lam : ℝ} (hlam : lam < 1) :
    Tendsto (fun x : State d ↦ ‖x‖ ^ (lam - 1)) (cobounded (State d)) (𝓝 0) := by
  have hneg : 0 < 1 - lam := sub_pos.mpr hlam
  have ht : Tendsto (fun r : ℝ ↦ r ^ (lam - 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, neg_sub] using tendsto_rpow_neg_atTop hneg
  exact ht.comp tendsto_norm_cobounded_atTop

/-- $C_1(x) \to 1$ as $\|x\| \to \infty$ whenever $\lambda < 1$. -/
theorem tendsto_ballC1_cobounded {d : ℕ} (p : ℝ) {lam : ℝ} (hlam : lam < 1) :
    Tendsto (fun x : State d ↦ ballC1 x p lam) (cobounded (State d)) (𝓝 1) := by
  have hr := tendsto_norm_rpow_lam_sub_one d hlam
  have h1mr : Tendsto (fun x : State d ↦ 1 - ‖x‖ ^ (lam - 1)) (cobounded (State d)) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hr
  have hpow1 : Tendsto (fun x : State d ↦ (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2))
      (cobounded (State d)) (𝓝 ((1 : ℝ) ^ (p - 2))) :=
    h1mr.rpow_const (Or.inl one_ne_zero)
  have hpow2 : Tendsto (fun x : State d ↦ (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p))
      (cobounded (State d)) (𝓝 ((1 : ℝ) ^ (4 - p))) :=
    h1mr.rpow_const (Or.inl one_ne_zero)
  have hnum : Tendsto (fun x : State d ↦ 2 * (2 - p) * ‖x‖ ^ (lam - 1))
      (cobounded (State d)) (𝓝 0) := by
    simpa using hr.const_mul (2 * (2 - p))
  have hdiv : Tendsto (fun x : State d ↦
      2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p))
      (cobounded (State d)) (𝓝 (0 / (1 : ℝ) ^ (4 - p))) :=
    hnum.div hpow2 (by simp)
  simpa [ballC1_def] using hpow1.add hdiv

/-- $C_2(x) \to 1$ as $\|x\| \to \infty$ whenever $\lambda < 1$. -/
theorem tendsto_ballC2_cobounded {d : ℕ} (p : ℝ) {lam : ℝ} (hlam : lam < 1) :
    Tendsto (fun x : State d ↦ ballC2 x p lam) (cobounded (State d)) (𝓝 1) := by
  have hr := tendsto_norm_rpow_lam_sub_one d hlam
  have h1pr : Tendsto (fun x : State d ↦ 1 + ‖x‖ ^ (lam - 1)) (cobounded (State d)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hr
  simpa [ballC2_def] using h1pr.rpow_const (Or.inl one_ne_zero)

private lemma norm_mul_rpow_sub_one {d : ℕ} {x : State d} (hx : 0 < ‖x‖) (lam : ℝ) :
    ‖x‖ * ‖x‖ ^ (lam - 1) = ‖x‖ ^ lam := by
  calc ‖x‖ * ‖x‖ ^ (lam - 1)
      = ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (lam - 1) := by rw [Real.rpow_one]
    _ = ‖x‖ ^ (1 + (lam - 1)) := (Real.rpow_add hx _ _).symm
    _ = ‖x‖ ^ lam := by ring_nf

private lemma seg_norm_bounds_of_jumpBall {d : ℕ} {x h : State d} {lam : ℝ}
    (hx : 1 + ‖x‖ ^ lam < ‖x‖) (hh : ‖h‖ ≤ ‖x‖ ^ lam) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    1 < ‖x + θ • h‖ ∧
      ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) ≤ ‖x + θ • h‖ ∧
      ‖x + θ • h‖ ≤ ‖x‖ * (1 + ‖x‖ ^ (lam - 1)) := by
  have hnorm_pos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
  have hlam_eq : ‖x‖ * ‖x‖ ^ (lam - 1) = ‖x‖ ^ lam := norm_mul_rpow_sub_one hnorm_pos lam
  have hθh : ‖θ • h‖ ≤ ‖x‖ ^ lam := by
    rw [norm_smul, Real.norm_of_nonneg hθ.1]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg h) hθ.2) hh
  have hlb1 : ‖x‖ - ‖x‖ ^ lam ≤ ‖x + θ • h‖ := by
    have htri := norm_sub_norm_le x (-(θ • h))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  have hub1 : ‖x + θ • h‖ ≤ ‖x‖ + ‖x‖ ^ lam :=
    le_trans (norm_add_le x (θ • h)) (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [show ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) = ‖x‖ - ‖x‖ ^ lam by linarith]
  · linarith [show ‖x‖ * (1 + ‖x‖ ^ (lam - 1)) = ‖x‖ + ‖x‖ ^ lam by linarith]

private lemma angleCos_add_smul_sq_ge {d : ℕ} {x h : State d} {lam θ : ℝ}
    (hx : 1 + ‖x‖ ^ lam < ‖x‖) (hh : ‖h‖ ≤ ‖x‖ ^ lam) (hh0 : h ≠ 0)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2 -
        2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 ≤
      angleCos (x + θ • h) h ^ 2 := by
  have hseg := seg_norm_bounds_of_jumpBall hx hh hθ
  have hnorm_pos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
  set z := x + θ • h
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hseg.1
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  have h1mr_pos : 0 < 1 - ‖x‖ ^ (lam - 1) := by
    have h1 : ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) = ‖x‖ - ‖x‖ ^ lam := by
      calc ‖x‖ * (1 - ‖x‖ ^ (lam - 1))
          = ‖x‖ - ‖x‖ * ‖x‖ ^ (lam - 1) := by ring
        _ = ‖x‖ - ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (lam - 1) := by rw [Real.rpow_one]
        _ = ‖x‖ - ‖x‖ ^ (1 + (lam - 1)) := by rw [← Real.rpow_add hnorm_pos]
        _ = ‖x‖ - ‖x‖ ^ lam := by ring_nf
    nlinarith [show 1 < ‖x‖ - ‖x‖ ^ lam by linarith]
  have h1pr_pos : 0 < 1 + ‖x‖ ^ (lam - 1) := by positivity
  have hinner_xh : inner ℝ x h = ‖x‖ * ‖h‖ * angleCos x h := by
    rw [angleCos_eq_inner_div hx0 hh0]
    field_simp [hnorm_pos.ne', hh_pos.ne']
  have hcos : angleCos z h = (‖x‖ / ‖z‖) * angleCos x h + θ * ‖h‖ / ‖z‖ := by
    rw [angleCos_eq_inner_div hz0 hh0, show z = x + θ • h from rfl, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq h, hinner_xh]
    field_simp [hz_pos.ne', hh_pos.ne']
  set A := (‖x‖ / ‖z‖) * angleCos x h
  set B := θ * ‖h‖ / ‖z‖
  have hsq : A ^ 2 - 2 * |A| * |B| ≤ (A + B) ^ 2 := by
    have hneg : -(|A| * |B|) ≤ A * B := by
      simpa [← abs_mul] using neg_abs_le (A * B)
    nlinarith [sq_nonneg B]
  have hA2 : angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2 ≤ A ^ 2 := by
    have hinv : 1 / (1 + ‖x‖ ^ (lam - 1)) ≤ ‖x‖ / ‖z‖ := by
      rw [div_le_div_iff₀ h1pr_pos hz_pos]
      linarith [hseg.2.2]
    have hinv2 : (1 / (1 + ‖x‖ ^ (lam - 1))) ^ 2 ≤ (‖x‖ / ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    calc angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2
        = (1 / (1 + ‖x‖ ^ (lam - 1))) ^ 2 * angleCos x h ^ 2 := by
            rw [div_pow, one_pow]
            ring
      _ ≤ (‖x‖ / ‖z‖) ^ 2 * angleCos x h ^ 2 :=
          mul_le_mul_of_nonneg_right hinv2 (sq_nonneg _)
      _ = A ^ 2 := by dsimp [A]; ring
  have hAB : 2 * |A| * |B| ≤ 2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 := by
    have hA_le : |A| ≤ ‖x‖ / (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) := by
      rw [show A = (‖x‖ / ‖z‖) * angleCos x h from rfl, abs_mul,
        abs_of_nonneg (div_nonneg hnorm_pos.le hz_pos.le)]
      calc (‖x‖ / ‖z‖) * |angleCos x h|
          ≤ (‖x‖ / ‖z‖) * 1 := mul_le_mul_of_nonneg_left (abs_angleCos_le_one x h)
            (div_nonneg hnorm_pos.le hz_pos.le)
        _ = ‖x‖ / ‖z‖ := mul_one _
        _ ≤ ‖x‖ / (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) :=
            div_le_div_of_nonneg_left hnorm_pos.le (mul_pos hnorm_pos h1mr_pos) hseg.2.1
    have hB_le : |B| ≤ ‖x‖ ^ lam / (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) := by
      rw [show B = θ * ‖h‖ / ‖z‖ from rfl,
        abs_of_nonneg (div_nonneg (mul_nonneg hθ.1 hh_pos.le) hz_pos.le)]
      calc θ * ‖h‖ / ‖z‖
          ≤ 1 * ‖x‖ ^ lam / ‖z‖ :=
            div_le_div_of_nonneg_right (mul_le_mul hθ.2 hh hh_pos.le zero_le_one) hz_pos.le
        _ = ‖x‖ ^ lam / ‖z‖ := by rw [one_mul]
        _ ≤ ‖x‖ ^ lam / (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hnorm_pos.le _)
              (mul_pos hnorm_pos h1mr_pos) hseg.2.1
    have hlam_eq : ‖x‖ * ‖x‖ ^ (lam - 1) = ‖x‖ ^ lam := norm_mul_rpow_sub_one hnorm_pos lam
    calc 2 * |A| * |B|
        ≤ 2 * (‖x‖ / (‖x‖ * (1 - ‖x‖ ^ (lam - 1)))) *
            (‖x‖ ^ lam / (‖x‖ * (1 - ‖x‖ ^ (lam - 1)))) := by gcongr
      _ = 2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 := by
          rw [← hlam_eq]
          field_simp [hnorm_pos.ne', h1mr_pos.ne']
  rw [hcos]
  linarith

private lemma radialLyapunov_ball_integrand_le {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x h : State d} (hx : 1 + ‖x‖ ^ lam < ‖x‖) (hh : ‖h‖ ≤ ‖x‖ ^ lam) :
    radialLyapunov φ p (x + h) - radialLyapunov φ p x - fderiv ℝ (radialLyapunov φ p) x h ≤
      (p / 2) * ‖x‖ ^ (p - 2) * ‖h‖ ^ 2 *
        (ballC1 x p lam + (p - 2) * ballC2 x p lam * angleCos x h ^ 2) := by
  by_cases hh0 : h = 0
  · simp [hh0]
  · have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 1 < ‖x + θ • h‖ :=
      fun θ hθ ↦ (seg_norm_bounds_of_jumpBall hx hh hθ).1
    rw [radialLyapunov_taylor_remainder hφ p hseg]
    have hnorm_pos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
    have hlam_eq : ‖x‖ * ‖x‖ ^ (lam - 1) = ‖x‖ ^ lam := norm_mul_rpow_sub_one hnorm_pos lam
    have h1mr_pos : 0 < 1 - ‖x‖ ^ (lam - 1) := by nlinarith
    have h1pr_pos : 0 < 1 + ‖x‖ ^ (lam - 1) := by positivity
    have hpm2_neg : p - 2 < 0 := by linarith
    let K : ℝ := ‖x‖ ^ (p - 2) * (ballC1 x p lam + (p - 2) * ballC2 x p lam * angleCos x h ^ 2)
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2) ≤
          (1 - θ) * K := by
      intro θ hθ
      have hbounds := seg_norm_bounds_of_jumpBall hx hh hθ
      have hz_pos : 0 < ‖x + θ • h‖ := lt_trans zero_lt_one hbounds.1
      have hpow_ub : ‖x + θ • h‖ ^ (p - 2) ≤
          ‖x‖ ^ (p - 2) * (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) := by
        calc ‖x + θ • h‖ ^ (p - 2)
            ≤ (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ (p - 2) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hnorm_pos h1mr_pos) hbounds.2.1 hpm2_neg.le
          _ = ‖x‖ ^ (p - 2) * (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) :=
              Real.mul_rpow hnorm_pos.le h1mr_pos.le
      have hpow_lb : ‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2) ≤
          ‖x + θ • h‖ ^ (p - 2) := by
        calc ‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2)
            = (‖x‖ * (1 + ‖x‖ ^ (lam - 1))) ^ (p - 2) :=
              (Real.mul_rpow hnorm_pos.le h1pr_pos.le).symm
          _ ≤ ‖x + θ • h‖ ^ (p - 2) :=
              Real.rpow_le_rpow_of_nonpos hz_pos hbounds.2.2 hpm2_neg.le
      have hcos_lb := angleCos_add_smul_sq_ge hx hh hh0 hθ
      have hpm2_z_neg : (p - 2) * ‖x + θ • h‖ ^ (p - 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hpm2_neg.le (Real.rpow_nonneg hz_pos.le _)
      have hstep1 :
          (p - 2) * ‖x + θ • h‖ ^ (p - 2) * angleCos (x + θ • h) h ^ 2 ≤
            (p - 2) * ‖x + θ • h‖ ^ (p - 2) * (angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2) +
            (2 - p) * ‖x + θ • h‖ ^ (p - 2) *
              (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2) := by
        have hm := mul_le_mul_of_nonpos_left hcos_lb hpm2_z_neg
        linarith
      have hterm1 :
          (p - 2) * ‖x + θ • h‖ ^ (p - 2) * (angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2) ≤
            (p - 2) * ‖x‖ ^ (p - 2) * ballC2 x p lam * angleCos x h ^ 2 := by
        have hfac : (p - 2) * (angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hpm2_neg.le (by positivity)
        have h1 : (p - 2) * ‖x + θ • h‖ ^ (p - 2) *
              (angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2) ≤
            (p - 2) * (‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2)) *
              (angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2) := by
          have := mul_le_mul_of_nonpos_right hpow_lb hfac
          linarith
        have hc2 : (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 + ‖x‖ ^ (lam - 1)) ^ 2 =
            ballC2 x p lam := by
          rw [ballC2_def, div_eq_mul_inv, ← Real.rpow_natCast (1 + ‖x‖ ^ (lam - 1)) 2,
            ← Real.rpow_neg h1pr_pos.le, ← Real.rpow_add h1pr_pos]
          ring_nf
        calc (p - 2) * ‖x + θ • h‖ ^ (p - 2) * (angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2)
            ≤ (p - 2) * (‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2)) *
                (angleCos x h ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2) := h1
          _ = (p - 2) * ‖x‖ ^ (p - 2) *
                ((1 + ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 + ‖x‖ ^ (lam - 1)) ^ 2) *
                angleCos x h ^ 2 := by ring
          _ = (p - 2) * ‖x‖ ^ (p - 2) * ballC2 x p lam * angleCos x h ^ 2 := by rw [hc2]
      have hterm2 :
          (2 - p) * ‖x + θ • h‖ ^ (p - 2) * (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2) ≤
            ‖x‖ ^ (p - 2) *
              (2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p)) := by
        have hfac : 0 ≤ (2 - p) * (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2) := by
          have h2mp : 0 ≤ 2 - p := by linarith
          positivity
        have h1 : (2 - p) * ‖x + θ • h‖ ^ (p - 2) *
              (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2) ≤
            (2 - p) * (‖x‖ ^ (p - 2) * (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2)) *
              (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2) := by
          have := mul_le_mul_of_nonneg_right hpow_ub hfac
          linarith
        have hc1 : (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 =
            ((1 - ‖x‖ ^ (lam - 1)) ^ (4 - p))⁻¹ := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast (1 - ‖x‖ ^ (lam - 1)) 2,
            ← Real.rpow_neg h1mr_pos.le, ← Real.rpow_add h1mr_pos, ← Real.rpow_neg h1mr_pos.le]
          ring_nf
        calc (2 - p) * ‖x + θ • h‖ ^ (p - 2) *
                (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2)
            ≤ (2 - p) * (‖x‖ ^ (p - 2) * (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2)) *
                (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2) := h1
          _ = ‖x‖ ^ (p - 2) * (2 * (2 - p) * ‖x‖ ^ (lam - 1) *
                ((1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 - ‖x‖ ^ (lam - 1)) ^ 2)) := by ring
          _ = ‖x‖ ^ (p - 2) *
                (2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p)) := by
              rw [hc1, div_eq_mul_inv]
      have hcomb :
          ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2) ≤ K := by
        dsimp [K]
        rw [ballC1_def]
        linarith
      have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
      calc (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2)
          = (1 - θ) * (‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2)) := by
            ring
        _ ≤ (1 - θ) * K := mul_le_mul_of_nonneg_left hcomb h1mθ
    have hcont1 : IntervalIntegrable
        (fun θ ↦ (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2))
        volume 0 1 := by
      have hcd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          ContDiffAt ℝ 2 (radialLyapunov φ p) (x + θ • h) :=
        fun θ hθ ↦ contDiffAt_radialLyapunov_of_one_lt_norm hφ p (hseg θ hθ)
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      intro θ hθ
      have hcont_it : ContinuousAt (iteratedFDeriv ℝ 2 (radialLyapunov φ p)) (x + θ • h) :=
        (hcd θ hθ).continuousAt_iteratedFDeriv (by decide)
      have hcont_γ : ContinuousAt (fun t : ℝ ↦ x + t • h) θ :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hcomp_it : ContinuousAt
          (fun t : ℝ ↦ iteratedFDeriv ℝ 2 (radialLyapunov φ p) (x + t • h)) θ :=
        hcont_it.comp_of_eq hcont_γ rfl
      have happ_cont : ContinuousAt
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ State d) ℝ ![h, h])
          (iteratedFDeriv ℝ 2 (radialLyapunov φ p) (x + θ • h)) :=
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin 2 ↦ State d) ℝ ![h, h]).continuous.continuousAt
      have hcont_eval : ContinuousAt
          (fun t ↦ (p * ‖h‖ ^ 2)⁻¹ * ((1 - t) *
            iteratedFDeriv ℝ 2 (radialLyapunov φ p) (x + t • h) ![h, h])) θ :=
        continuousAt_const.mul ((continuous_const.sub continuous_id).continuousAt.mul
          (happ_cont.comp_of_eq hcomp_it rfl))
      refine (hcont_eval.congr_of_eventuallyEq ?_).continuousWithinAt
      have hopen_seg : ∀ᶠ t in 𝓝 θ, 1 < ‖x + t • h‖ :=
        ((continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt).eventually
          (eventually_gt_nhds (hseg θ hθ))
      filter_upwards [hopen_seg] with t ht
      rw [iteratedFDeriv_two_radialLyapunov_apply hφ p ht h]
      have hph2 : p * ‖h‖ ^ 2 ≠ 0 := mul_ne_zero hp0.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hh0))
      field_simp [hph2]
    have hcont2 : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * K) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
    have hint_le : ∫ θ in (0 : ℝ)..1,
        (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2) ≤
        ∫ θ in (0 : ℝ)..1, (1 - θ) * K :=
      intervalIntegral.integral_mono_on zero_le_one hcont1 hcont2 hpt
    have hint_half : ∫ θ in (0 : ℝ)..1, (1 - θ : ℝ) = (1 / 2 : ℝ) := by
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - θ) θ := fun θ _ ↦ by
        convert (hasDerivAt_id θ).sub ((hasDerivAt_pow 2 θ).div_const 2) using 1
        · ext t; simp
        · norm_num
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
      rw [hftc]
      norm_num
    have hint_rhs : ∫ θ in (0 : ℝ)..1, (1 - θ) * K = (1 / 2 : ℝ) * K := by
      rw [intervalIntegral.integral_mul_const, hint_half]
    have hmul := mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_rhs)
      (mul_nonneg hp0.le (sq_nonneg ‖h‖))
    calc p * ‖h‖ ^ 2 * ∫ θ in (0 : ℝ)..1,
          (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2)
        ≤ p * ‖h‖ ^ 2 * ((1 / 2 : ℝ) * K) := hmul
      _ = (p / 2) * ‖x‖ ^ (p - 2) * ‖h‖ ^ 2 *
            (ballC1 x p lam + (p - 2) * ballC2 x p lam * angleCos x h ^ 2) := by
          dsimp [K]; ring

private lemma measurable_unitVec (d : ℕ) : Measurable (unitVec : State d → State d) := by
  have heq : (unitVec : State d → State d) = fun v ↦ if v = 0 then 0 else ‖v‖⁻¹ • v :=
    funext unitVec_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton (0 : State d)) measurable_const
    (continuous_norm.measurable.inv.smul measurable_id)

private lemma measurable_angleCos {d : ℕ} (x : State d) :
    Measurable (fun v : State d ↦ angleCos x v) := by
  have heq : (fun v : State d ↦ angleCos x v) = fun v ↦ (innerSL ℝ (unitVec x)) (unitVec v) :=
    funext fun v ↦ angleCos_def x v
  rw [heq]
  exact (innerSL ℝ (unitVec x)).continuous.measurable.comp (measurable_unitVec d)

private lemma norm_radialLyapunov_taylor_remainder_le {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x h : State d} (hx : 1 + ‖x‖ ^ lam < ‖x‖) (hh : ‖h‖ ≤ ‖x‖ ^ lam) :
    ‖radialLyapunov φ p (x + h) - radialLyapunov φ p x - fderiv ℝ (radialLyapunov φ p) x h‖ ≤
      p * (|p - 2| + 1) * ‖h‖ ^ 2 := by
  have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 1 < ‖x + θ • h‖ :=
    fun θ hθ ↦ (seg_norm_bounds_of_jumpBall hx hh hθ).1
  rw [radialLyapunov_taylor_remainder hφ p hseg, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg hp0.le (sq_nonneg ‖h‖))]
  have hint_bnd : ‖∫ θ in (0 : ℝ)..1,
      (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2)‖ ≤
      (|p - 2| + 1) * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    have hθI : θ ∈ Set.Icc (0 : ℝ) 1 := by
      have : θ ∈ Set.Ioc (0 : ℝ) 1 := by
        simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hθ
      exact ⟨this.1.le, this.2⟩
    have h1mθ : |1 - θ| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hθI.2)]
      linarith [hθI.1]
    have hz1 : 1 ≤ ‖x + θ • h‖ := (hseg θ hθI).le
    have hrp : |‖x + θ • h‖ ^ (p - 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)
    have hcos : |1 + (p - 2) * angleCos (x + θ • h) h ^ 2| ≤ |p - 2| + 1 := by
      have hsq1 : angleCos (x + θ • h) h ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) (abs_angleCos_le_one (x + θ • h) h) (n := 2)
      calc |1 + (p - 2) * angleCos (x + θ • h) h ^ 2|
          ≤ |1| + |(p - 2) * angleCos (x + θ • h) h ^ 2| := abs_add_le _ _
        _ = 1 + |p - 2| * angleCos (x + θ • h) h ^ 2 := by
            rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (angleCos (x + θ • h) h))]
        _ ≤ 1 + |p - 2| * 1 := by gcongr
        _ = |p - 2| + 1 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |1 - θ| * |‖x + θ • h‖ ^ (p - 2)| * |1 + (p - 2) * angleCos (x + θ • h) h ^ 2|
        ≤ 1 * 1 * (|p - 2| + 1) := by gcongr
      _ = |p - 2| + 1 := by ring
  have hint_bnd' : |∫ θ in (0 : ℝ)..1,
      (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2)| ≤
      |p - 2| + 1 := by
    simpa [Real.norm_eq_abs] using hint_bnd
  calc p * ‖h‖ ^ 2 * |∫ θ in (0 : ℝ)..1,
        (1 - θ) * ‖x + θ • h‖ ^ (p - 2) * (1 + (p - 2) * angleCos (x + θ • h) h ^ 2)|
      ≤ p * ‖h‖ ^ 2 * (|p - 2| + 1) :=
        mul_le_mul_of_nonneg_left hint_bnd' (mul_nonneg hp0.le (sq_nonneg ‖h‖))
    _ = p * (|p - 2| + 1) * ‖h‖ ^ 2 := by ring

/-- Square-integrability on the small-jump ball implies integrability of the second-order
Taylor remainder of $V(x) = 1 + \phi^p(x)$ on `puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)`. -/
theorem integrableOn_radialLyapunov_ball_of_sq {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : State d} (hx : 1 + ‖x‖ ^ lam < ‖x‖)
    (hk : Measurable (k x))
    (hint_ball2 : IntegrableOn (fun u ↦ ‖k x u‖ ^ 2)
      (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν) :
    IntegrableOn
      (fun u ↦ radialLyapunov φ p (x + k x u) - radialLyapunov φ p x -
        fderiv ℝ (radialLyapunov φ p) x (k x u))
      (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν := by
  let S := puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)
  have hS : MeasurableSet S := (measurableSet_puncturedState d).inter (measurableSet_jumpBall hk _)
  have hcont : Continuous (fun h : State d ↦
      radialLyapunov φ p (x + h) - radialLyapunov φ p x - fderiv ℝ (radialLyapunov φ p) x h) :=
    ((continuous_radialLyapunov_base hφ hp0.le).comp (continuous_const.add continuous_id) |>.sub
      continuous_const).sub (fderiv ℝ (radialLyapunov φ p) x).continuous
  have hmeas : AEStronglyMeasurable (fun u ↦
      radialLyapunov φ p (x + k x u) - radialLyapunov φ p x -
        fderiv ℝ (radialLyapunov φ p) x (k x u)) (ν.restrict S) :=
    (hcont.measurable.comp hk).aestronglyMeasurable
  refine (hint_ball2.const_mul (p * (|p - 2| + 1))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS] with u hu
  exact norm_radialLyapunov_taylor_remainder_le hφ hp0 hp1 hx (mem_jumpBall_iff.mp hu.2)

/-- Repaired small-jump ball upper bound (eq. (43)–(44), with $\frac{p}{2}$ instead of
$\frac{p}{4}$ and explicit $C_1(x), C_2(x)$):
$$\mathcal{L}^{ball} V(x) \le \frac{p}{2}\left(C_1(x) \phi^{ball}_+(x) +
  (p - 2) C_2(x) \phi^{ball}_-(x)\right).$$ -/
theorem ballGeneratorPart_radialLyapunov_le {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : State d} (hx : 1 + ‖x‖ ^ lam < ‖x‖)
    (hk : Measurable (k x))
    (hint_ball2 : IntegrableOn (fun u ↦ ‖k x u‖ ^ 2)
      (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν) :
    ballGeneratorPart k ν lam (radialLyapunov φ p) x ≤
      (p / 2) * (ballC1 x p lam * phiBallPlus k ν p lam x +
        (p - 2) * ballC2 x p lam * phiBallMinus k ν p lam x) := by
  let S := puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)
  have hS : MeasurableSet S := (measurableSet_puncturedState d).inter (measurableSet_jumpBall hk _)
  have hint1 := integrableOn_radialLyapunov_ball_of_sq k ν hφ hp0 hp1 hx hk hint_ball2
  have hint_ang : IntegrableOn (fun u ↦ ‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2) S ν := by
    have hcos_meas : Measurable (fun u ↦ angleCos x (k x u) ^ 2) :=
      ((measurable_angleCos x).comp hk).pow_const 2
    have hmeas : AEStronglyMeasurable
        (fun u ↦ ‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2) (ν.restrict S) :=
      ((hk.norm.pow_const 2).mul hcos_meas).aestronglyMeasurable
    refine hint_ball2.mono' hmeas (Filter.Eventually.of_forall fun u ↦ ?_)
    have hsq1 : angleCos x (k x u) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) (abs_angleCos_le_one x (k x u)) (n := 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc ‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2
        ≤ ‖k x u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
      _ = ‖k x u‖ ^ 2 := mul_one _
  let c₁ := (p / 2) * ballC1 x p lam * ‖x‖ ^ (p - 2)
  let c₂ := (p / 2) * (p - 2) * ballC2 x p lam * ‖x‖ ^ (p - 2)
  have hint_rhs : IntegrableOn
      (fun u ↦ c₁ * ‖k x u‖ ^ 2 + c₂ * (‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2)) S ν :=
    (hint_ball2.const_mul c₁).add (hint_ang.const_mul c₂)
  have hmono : ∫ u in S, (radialLyapunov φ p (x + k x u) - radialLyapunov φ p x -
      fderiv ℝ (radialLyapunov φ p) x (k x u)) ∂ν ≤
      ∫ u in S, (c₁ * ‖k x u‖ ^ 2 + c₂ * (‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2)) ∂ν := by
    refine integral_mono_ae hint1 hint_rhs ?_
    filter_upwards [ae_restrict_mem hS] with u hu
    have hpt := radialLyapunov_ball_integrand_le hφ hp0 hp1 hx (mem_jumpBall_iff.mp hu.2)
    refine hpt.trans_eq ?_
    dsimp [c₁, c₂]
    ring
  rw [ballGeneratorPart_def, phiBallPlus_def, phiBallMinus_def]
  refine hmono.trans_eq ?_
  rw [integral_add (hint_ball2.const_mul c₁) (hint_ang.const_mul c₂),
    integral_const_mul, integral_const_mul]
  dsimp [c₁, c₂]
  ring

end Papers.arxiv_2409_01720
