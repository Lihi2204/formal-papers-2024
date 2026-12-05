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

public import Papers.arxiv_2409_01720.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Generator Decomposition and Radial Lyapunov Estimates

Formalizes the constructive $C^2$ radial Lyapunov base functions, the four-part generator
decomposition, the second-order Taylor remainder analysis on small jumps, and the asymptotic
generator upper bound (Lemma 1) from Sections 3–4 of Victoria Knopova and Yana Mokanu,
*On ergodic property of the solution to a Lévy-driven SDE* (`arXiv:2409.01720`).

## Main declarations

- `Papers.arxiv_2409_01720.smoothRadialBase`,
  `Papers.arxiv_2409_01720.isSmoothRadialLyapunovBase_smoothRadialBase`,
  `Papers.arxiv_2409_01720.smoothFlatRadialBase`,
  `Papers.arxiv_2409_01720.contDiff_radialLyapunov_smoothFlatRadialBase`:
  Constructive $C^2(\mathbb{R}^d)$ smoothed radial base functions (with `smoothFlatRadialBase`
  yielding $V \in C^\infty(\mathbb{R}^d)$ for every $p > 0$).
- `Papers.arxiv_2409_01720.extendedGenerator_eq_four_parts`:
  Four-part decomposition $\mathcal{L}f = \mathcal{L}^{drift}f + \mathcal{L}^{ball}f +
  \mathcal{L}^{big}f + \mathcal{L}^{large}f$.
- `Papers.arxiv_2409_01720.driftGeneratorPart_radialLyapunov_eq`,
  `Papers.arxiv_2409_01720.driftGeneratorPart_radialLyapunov_le_two`:
  Drift identity and uniform upper bound $\mathcal{L}^{drift}V(x) \le 2p \phi^{drift}(x)$.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter
open scoped Topology

section RadialBase

private noncomputable def radialPoly (s : ℝ) : ℝ :=
  (15 / 8 : ℝ) * s - (5 / 4 : ℝ) * s ^ 2 + (3 / 8 : ℝ) * s ^ 3

private noncomputable def radialPolyDeriv (s : ℝ) : ℝ :=
  (15 / 8 : ℝ) - (5 / 2 : ℝ) * s + (9 / 8 : ℝ) * s ^ 2

private noncomputable def radialPolyDeriv2 (s : ℝ) : ℝ :=
  -(5 / 2 : ℝ) + (9 / 4 : ℝ) * s

private noncomputable def radialProfile (s : ℝ) : ℝ :=
  if s ≤ 1 then radialPoly s else Real.sqrt s

private noncomputable def radialProfileDeriv (s : ℝ) : ℝ :=
  if s ≤ 1 then radialPolyDeriv s else (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))

private noncomputable def radialProfileDeriv2 (s : ℝ) : ℝ :=
  if s ≤ 1 then radialPolyDeriv2 s else -(1 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ))

private lemma hasDerivAt_radialPoly (s : ℝ) :
    HasDerivAt radialPoly (radialPolyDeriv s) s := by
  convert (((hasDerivAt_id s).const_mul (15 / 8 : ℝ)).sub
      ((hasDerivAt_pow 2 s).const_mul (5 / 4 : ℝ))).add
      ((hasDerivAt_pow 3 s).const_mul (3 / 8 : ℝ)) using 1
  · ext t; simp [radialPoly]
  · simp [radialPolyDeriv]; ring

private lemma hasDerivAt_radialPolyDeriv (s : ℝ) :
    HasDerivAt radialPolyDeriv (radialPolyDeriv2 s) s := by
  convert (((hasDerivAt_const s (15 / 8 : ℝ)).sub
      ((hasDerivAt_id s).const_mul (5 / 2 : ℝ)))).add
      ((hasDerivAt_pow 2 s).const_mul (9 / 8 : ℝ)) using 1
  · ext t; simp [radialPolyDeriv]
  · simp [radialPolyDeriv2]; ring

private lemma hasDerivAt_ite_le_one {f₁ f₂ : ℝ → ℝ} {d : ℝ}
    (heq : f₁ 1 = f₂ 1) (h₁ : HasDerivAt f₁ d 1) (h₂ : HasDerivAt f₂ d 1) :
    HasDerivAt (fun s ↦ if s ≤ 1 then f₁ s else f₂ s) d 1 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨?_, ?_⟩
  · have hslope : slope (fun s ↦ if s ≤ 1 then f₁ s else f₂ s) 1 =ᶠ[𝓝[<] 1] slope f₁ 1 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≤ 1 := le_of_lt hs
      simp [slope, hs']
    exact ((hasDerivAt_iff_tendsto_slope_left_right.mp h₁).1).congr' hslope.symm
  · have hslope : slope (fun s ↦ if s ≤ 1 then f₁ s else f₂ s) 1 =ᶠ[𝓝[>] 1] slope f₂ 1 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : ¬ s ≤ 1 := not_le.mpr hs
      simp [slope, hs', heq]
    exact ((hasDerivAt_iff_tendsto_slope_left_right.mp h₂).2).congr' hslope.symm

private lemma hasDerivAt_radialProfile (s : ℝ) :
    HasDerivAt radialProfile (radialProfileDeriv s) s := by
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · have hcongr : radialProfile =ᶠ[𝓝 s] radialPoly := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [radialProfile, le_of_lt ht]
    simpa [radialProfileDeriv, le_of_lt hs] using
      (hasDerivAt_radialPoly s).congr_of_eventuallyEq hcongr
  · have h₂ : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * (1 : ℝ) ^ (-(1 / 2 : ℝ))) 1 := by
      simpa using (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))
    have h₁ : HasDerivAt radialPoly ((1 / 2 : ℝ) * (1 : ℝ) ^ (-(1 / 2 : ℝ))) 1 := by
      convert hasDerivAt_radialPoly 1 using 1
      norm_num [radialPolyDeriv]
    have hd : radialProfileDeriv 1 = (1 / 2 : ℝ) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      norm_num [radialProfileDeriv, radialPolyDeriv]
    rw [hd]
    exact hasDerivAt_ite_le_one (by norm_num [radialPoly]) h₁ h₂
  · have hcongr : radialProfile =ᶠ[𝓝 s] Real.sqrt := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [radialProfile, not_le.mpr ht]
    have hsqrt : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) s := by
      have hs0 : 0 < s := by linarith
      convert Real.hasDerivAt_sqrt hs0.ne' using 1
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hs0.le]
      ring
    simpa [radialProfileDeriv, not_le.mpr hs] using hsqrt.congr_of_eventuallyEq hcongr

private lemma hasDerivAt_radialProfileDeriv (s : ℝ) :
    HasDerivAt radialProfileDeriv (radialProfileDeriv2 s) s := by
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · have hcongr : radialProfileDeriv =ᶠ[𝓝 s] radialPolyDeriv := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [radialProfileDeriv, le_of_lt ht]
    simpa [radialProfileDeriv2, le_of_lt hs] using
      (hasDerivAt_radialPolyDeriv s).congr_of_eventuallyEq hcongr
  · have h₂ : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))
        (-(1 / 4 : ℝ) * (1 : ℝ) ^ (-(3 / 2 : ℝ))) 1 := by
      convert ((Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).const_mul
        (1 / 2 : ℝ)) using 1
      norm_num
    have h₁ : HasDerivAt radialPolyDeriv (-(1 / 4 : ℝ) * (1 : ℝ) ^ (-(3 / 2 : ℝ))) 1 := by
      convert hasDerivAt_radialPolyDeriv 1 using 1
      norm_num [radialPolyDeriv2]
    have heq : radialPolyDeriv 1 = (1 / 2 : ℝ) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      norm_num [radialPolyDeriv]
    have hd : radialProfileDeriv2 1 = -(1 / 4 : ℝ) * (1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      norm_num [radialProfileDeriv2, radialPolyDeriv2]
    rw [hd]
    exact hasDerivAt_ite_le_one heq h₁ h₂
  · have hcongr : radialProfileDeriv =ᶠ[𝓝 s] fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [radialProfileDeriv, not_le.mpr ht]
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))
        (-(1 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ))) s := by
      have hs0 : s ≠ 0 := by linarith
      convert ((Real.hasDerivAt_rpow_const (Or.inl hs0)).const_mul (1 / 2 : ℝ)) using 1
      norm_num [sub_eq_add_neg]
      ring
    simpa [radialProfileDeriv2, not_le.mpr hs] using hrpow.congr_of_eventuallyEq hcongr

private lemma continuous_radialProfileDeriv2 : Continuous radialProfileDeriv2 := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · have hcongr : radialProfileDeriv2 =ᶠ[𝓝 s] radialPolyDeriv2 := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [radialProfileDeriv2, le_of_lt ht]
    exact (by unfold radialPolyDeriv2; fun_prop : Continuous radialPolyDeriv2).continuousAt.congr
      hcongr.symm
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousWithinAt radialPolyDeriv2 (Set.Iic 1) 1 :=
        (by unfold radialPolyDeriv2; fun_prop : Continuous radialPolyDeriv2).continuousWithinAt
      refine hcont.congr ?_ ?_
      · intro t ht
        have ht' : t ≤ 1 := ht
        simp [radialProfileDeriv2, ht']
      · simp [radialProfileDeriv2]
    · have hcont : ContinuousWithinAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)))
          (Set.Ici 1) 1 :=
        (ContinuousAt.mul continuousAt_const
          (Real.continuousAt_rpow_const 1 _ (Or.inl (by norm_num)))).continuousWithinAt
      refine hcont.congr ?_ ?_
      · intro t ht
        rcases eq_or_lt_of_le (show 1 ≤ t from ht) with rfl | hlt
        · norm_num [radialProfileDeriv2, radialPolyDeriv2]
        · simp [radialProfileDeriv2, not_le.mpr hlt]
      · norm_num [radialProfileDeriv2, radialPolyDeriv2]
  · have hcongr : radialProfileDeriv2 =ᶠ[𝓝 s]
        fun t : ℝ ↦ -(1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [radialProfileDeriv2, not_le.mpr ht]
    have hcont : ContinuousAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ))) s :=
      ContinuousAt.mul continuousAt_const
        (Real.continuousAt_rpow_const s _ (Or.inl (by linarith)))
    exact hcont.congr hcongr.symm

private lemma contDiff_radialProfile : ContDiff ℝ 2 radialProfile := by
  have hderiv1 : deriv radialProfile = radialProfileDeriv :=
    funext fun s ↦ (hasDerivAt_radialProfile s).deriv
  have hderiv2 : deriv radialProfileDeriv = radialProfileDeriv2 :=
    funext fun s ↦ (hasDerivAt_radialProfileDeriv s).deriv
  have hcd1 : ContDiff ℝ 1 radialProfileDeriv := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun s ↦ (hasDerivAt_radialProfileDeriv s).differentiableAt,
      hderiv2 ▸ continuous_radialProfileDeriv2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨fun s ↦ (hasDerivAt_radialProfile s).differentiableAt, by simp, hderiv1 ▸ hcd1⟩

/-- Constructive $C^2(\mathbb{R}^d)$ smoothed radial Lyapunov base function $\phi(x)$ equal to
$\frac{15}{8}\|x\|^2 - \frac{5}{4}\|x\|^4 + \frac{3}{8}\|x\|^6$ for $\|x\| \le 1$ and
$\|x\|$ for $\|x\| > 1$. -/
noncomputable def smoothRadialBase (d : ℕ) (x : State d) : ℝ :=
  if ‖x‖ ≤ 1 then
    (15 / 8 : ℝ) * ‖x‖ ^ 2 - (5 / 4 : ℝ) * ‖x‖ ^ 4 + (3 / 8 : ℝ) * ‖x‖ ^ 6
  else ‖x‖

lemma smoothRadialBase_def (d : ℕ) (x : State d) :
    smoothRadialBase d x =
      if ‖x‖ ≤ 1 then
        (15 / 8 : ℝ) * ‖x‖ ^ 2 - (5 / 4 : ℝ) * ‖x‖ ^ 4 + (3 / 8 : ℝ) * ‖x‖ ^ 6
      else ‖x‖ := by
  rfl

private lemma smoothRadialBase_eq_radialProfile (d : ℕ) (x : State d) :
    smoothRadialBase d x = radialProfile (‖x‖ ^ 2) := by
  rw [smoothRadialBase_def, radialProfile, radialPoly]
  have hsq : ‖x‖ ^ 2 ≤ 1 ↔ ‖x‖ ≤ 1 := by
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  split_ifs with h₁ h₂ h₃
  · ring
  · exact absurd (hsq.mpr h₁) h₂
  · exact absurd (hsq.mp h₃) h₁
  · rw [Real.sqrt_sq (norm_nonneg x)]

/-- `smoothRadialBase d` satisfies all conditions of `IsSmoothRadialLyapunovBase`. -/
theorem isSmoothRadialLyapunovBase_smoothRadialBase (d : ℕ) :
    IsSmoothRadialLyapunovBase (smoothRadialBase d) := by
  rw [isSmoothRadialLyapunovBase_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomp : smoothRadialBase d = fun x : State d ↦ radialProfile (‖x‖ ^ 2) :=
      funext (smoothRadialBase_eq_radialProfile d)
    rw [hcomp]
    exact contDiff_radialProfile.comp (contDiff_norm_sq ℝ (n := 2))
  · intro x
    rw [smoothRadialBase_def]
    split_ifs with hx
    · have h1 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      have h2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have hpoly : 0 ≤ 15 - 10 * ‖x‖ ^ 2 + 3 * (‖x‖ ^ 2) ^ 2 := by nlinarith
      nlinarith
    · exact norm_nonneg x
  · intro x hx
    rw [smoothRadialBase_def, ite_eq_right_iff]
    intro hle
    exact absurd hx (not_lt.mpr hle)
  · intro x hx
    rw [smoothRadialBase_def]
    simp only [hx, ite_true]
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    have h1 : 0 ≤ 1 - ‖x‖ := sub_nonneg.mpr hx
    have hprod : 0 ≤ (1 - ‖x‖) ^ 3 * ‖x‖ * (8 + 9 * ‖x‖ + 3 * ‖x‖ ^ 2) := by positivity
    linarith [show (1 - ‖x‖) ^ 3 * ‖x‖ * (8 + 9 * ‖x‖ + 3 * ‖x‖ ^ 2) =
      8 * (‖x‖ - ((15 / 8 : ℝ) * ‖x‖ ^ 2 - (5 / 4 : ℝ) * ‖x‖ ^ 4 + (3 / 8 : ℝ) * ‖x‖ ^ 6))
      by ring]

private lemma expNegInvGlue_rpow {p s : ℝ} (hp : 0 < p) :
    expNegInvGlue s ^ p = expNegInvGlue (s / p) := by
  rcases le_or_gt s 0 with hs | hs
  · have hsp : s / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hp.le
    rw [expNegInvGlue.zero_of_nonpos hs, Real.zero_rpow hp.ne', expNegInvGlue.zero_of_nonpos hsp]
  · have hsp : 0 < s / p := div_pos hs hp
    simp only [expNegInvGlue, not_le.mpr hs, not_le.mpr hsp, ite_false]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp [hp.ne']

private lemma contDiff_smoothTransition_rpow {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ ↦ Real.smoothTransition s ^ p) := by
  have heq : (fun s : ℝ ↦ Real.smoothTransition s ^ p) =
      fun s : ℝ ↦ expNegInvGlue (s / p) * (expNegInvGlue s + expNegInvGlue (1 - s)) ^ (-p) := by
    ext s
    rw [Real.smoothTransition, Real.div_rpow (expNegInvGlue.nonneg s)
      (Real.smoothTransition.pos_denom s).le, expNegInvGlue_rpow hp, div_eq_mul_inv,
      Real.rpow_neg (Real.smoothTransition.pos_denom s).le]
  rw [heq]
  refine ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.div_const p)).mul ?_
  refine (ContDiff.rpow_const_of_ne
    ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).add
      ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.sub contDiff_id))) fun s ↦ ?_)
  exact (Real.smoothTransition.pos_denom s).ne'

/-- Infinitely smooth radial base function $\phi(x) = \psi(2\|x\|^2 - 1)\|x\|$ vanishing identically
for $\|x\|^2 \le \frac{1}{2}$, so that $V(x) = 1 + \phi(x)^p \in C^\infty(\mathbb{R}^d)$ for
every exponent $p > 0$. -/
noncomputable def smoothFlatRadialBase (d : ℕ) (x : State d) : ℝ :=
  Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) * ‖x‖

lemma smoothFlatRadialBase_def (d : ℕ) (x : State d) :
    smoothFlatRadialBase d x = Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) * ‖x‖ := by
  rfl

/-- `smoothFlatRadialBase d` satisfies `IsSmoothRadialLyapunovBase`. -/
theorem isSmoothRadialLyapunovBase_smoothFlatRadialBase (d : ℕ) :
    IsSmoothRadialLyapunovBase (smoothFlatRadialBase d) := by
  rw [isSmoothRadialLyapunovBase_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge (‖x‖ ^ 2) (1 / 2 : ℝ) with hx | hx
    · have hzero : smoothFlatRadialBase d =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        have hopen : IsOpen {y : State d | ‖y‖ ^ 2 < 1 / 2} :=
          isOpen_lt (continuous_norm.pow 2) continuous_const
        filter_upwards [hopen.mem_nhds hx] with y hy
        have hy' : 2 * ‖y‖ ^ 2 - 1 ≤ 0 := by
          have hy0 : ‖y‖ ^ 2 < 1 / 2 := hy
          linarith
        rw [smoothFlatRadialBase_def, Real.smoothTransition.zero_of_nonpos hy', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (fun h ↦ by simp [h] at hx; linarith)
      have h1 : ContDiffAt ℝ 2 (fun y : State d ↦ Real.smoothTransition (2 * ‖y‖ ^ 2 - 1)) x :=
        (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).contDiffAt.comp x
          ((contDiffAt_const.mul (contDiff_norm_sq ℝ (n := 2)).contDiffAt).sub contDiffAt_const)
      exact (h1.mul (contDiffAt_norm ℝ hx0)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ smoothFlatRadialBase_def d y)
  · intro x
    rw [smoothFlatRadialBase_def]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (norm_nonneg x)
  · intro x hx
    rw [smoothFlatRadialBase_def]
    have h1 : 1 ≤ 2 * ‖x‖ ^ 2 - 1 := by nlinarith [norm_nonneg x]
    rw [Real.smoothTransition.one_of_one_le h1, one_mul]
  · intro x _
    rw [smoothFlatRadialBase_def]
    exact mul_le_of_le_one_left (norm_nonneg x) (Real.smoothTransition.le_one _)

/-- On $\|x\|^2 \le \frac{1}{2}$, `radialLyapunov (smoothFlatRadialBase d) p x = 1` for $p > 0$. -/
theorem radialLyapunov_smoothFlatRadialBase_eq_one_of_norm_sq_le_half {d : ℕ} {p : ℝ}
    (hp : 0 < p) {x : State d} (hx : ‖x‖ ^ 2 ≤ 1 / 2) :
    radialLyapunov (smoothFlatRadialBase d) p x = 1 := by
  have hx' : 2 * ‖x‖ ^ 2 - 1 ≤ 0 := by linarith
  rw [radialLyapunov_def, smoothFlatRadialBase_def,
    Real.smoothTransition.zero_of_nonpos hx', zero_mul, Real.zero_rpow hp.ne', add_zero]

/-- For every $p > 0$, `radialLyapunov (smoothFlatRadialBase d) p` is $C^\infty$ on all of
$\mathbb{R}^d$. -/
theorem contDiff_radialLyapunov_smoothFlatRadialBase (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialLyapunov (smoothFlatRadialBase d) p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (‖x‖ ^ 2) (1 / 2 : ℝ) with hx | hx
  · have hconst : radialLyapunov (smoothFlatRadialBase d) p =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen {y : State d | ‖y‖ ^ 2 < 1 / 2} :=
        isOpen_lt (continuous_norm.pow 2) continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact radialLyapunov_smoothFlatRadialBase_eq_one_of_norm_sq_le_half hp hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hconst
  · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (fun h ↦ by simp [h] at hx; linarith)
    have heq : (fun y : State d ↦ radialLyapunov (smoothFlatRadialBase d) p y) =
        fun y : State d ↦ 1 + Real.smoothTransition (2 * ‖y‖ ^ 2 - 1) ^ p * ‖y‖ ^ p := by
      ext y
      rw [radialLyapunov_def, smoothFlatRadialBase_def,
        Real.mul_rpow (Real.smoothTransition.nonneg _) (norm_nonneg y)]
    change ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : State d ↦ radialLyapunov (smoothFlatRadialBase d) p y) x
    rw [heq]
    have htr : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : State d ↦ Real.smoothTransition (2 * ‖y‖ ^ 2 - 1) ^ p) x :=
      (contDiff_smoothTransition_rpow hp).contDiffAt.comp x
        ((contDiffAt_const.mul (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).contDiffAt).sub
          contDiffAt_const)
    have hnp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : State d ↦ ‖y‖ ^ p) x :=
      (contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)
    exact contDiffAt_const.add (htr.mul hnp)

end RadialBase

section GeneratorDecomposition

lemma measurableSet_puncturedState (d : ℕ) : MeasurableSet (puncturedState d) := by
  rw [puncturedState_def]
  exact isClosed_singleton.isOpen_compl.measurableSet

lemma measurableSet_jumpBall {d : ℕ} {k : State d → State d → State d}
    {x : State d} (hk : Measurable (k x)) (r : ℝ) :
    MeasurableSet (jumpBall k x r) := by
  rw [jumpBall_def]
  exact measurableSet_le hk.norm measurable_const

lemma measurableSet_jumpAnnulus {d : ℕ} {k : State d → State d → State d}
    {x : State d} (hk : Measurable (k x)) (r R : ℝ) :
    MeasurableSet (jumpAnnulus k x r R) := by
  rw [jumpAnnulus_def]
  exact (measurableSet_lt measurable_const hk.norm).inter
    (measurableSet_le hk.norm measurable_const)

private lemma inter_compl_jumpBall_eq {d : ℕ} {k : State d → State d → State d}
    {x : State d} {lam : ℝ} (hlam : ‖x‖ ^ lam ≤ ‖x‖) :
    puncturedState d ∩ (jumpBall k x (‖x‖ ^ lam))ᶜ =
      (puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖) ∪
        (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) := by
  ext u
  simp only [Set.mem_inter_iff, mem_puncturedState_iff, Set.mem_compl_iff, mem_jumpBall_iff,
    Set.mem_union, mem_jumpAnnulus_iff]
  constructor
  · rintro ⟨hu0, hgt⟩
    rcases le_or_gt ‖k x u‖ ‖x‖ with hle | hlarge
    · exact Or.inl ⟨hu0, not_le.mp hgt, hle⟩
    · exact Or.inr ⟨hu0, not_le.mpr hlarge⟩
  · rintro (⟨hu0, hgt', _⟩ | ⟨hu0, hlarge⟩)
    · exact ⟨hu0, not_le.mpr hgt'⟩
    · exact ⟨hu0, not_le.mpr (lt_of_le_of_lt hlam (not_le.mp hlarge))⟩

private lemma not_mem_jumpBall_iff {d : ℕ} {k : State d → State d → State d}
    {x u : State d} {r : ℝ} :
    u ∈ (jumpBall k x r)ᶜ ↔ r < ‖k x u‖ := by
  simp [Set.mem_compl_iff, mem_jumpBall_iff]

/-- Decomposition of the extended generator into drift and kernel parts (eq. (14)). -/
theorem extendedGenerator_eq_drift_add_kernel {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (f : State d → ℝ) {x : State d} (hx : 1 ≤ ‖x‖) (hk : Measurable (k x))
    (hint_ker : IntegrableOn
      (fun u ↦ f (x + k x u) - f x - if ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0)
      (puncturedState d) ν)
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν) :
    extendedGenerator ℓ k ν f x =
      driftGeneratorPart ℓ k ν f x + kernelGeneratorPart k ν f x := by
  let A := jumpAnnulus k x 1 ‖x‖
  have hA : MeasurableSet A := measurableSet_jumpAnnulus hk 1 ‖x‖
  have hint_df : IntegrableOn (fun u ↦ fderiv ℝ f x (k x u)) (puncturedState d ∩ A) ν :=
    (fderiv ℝ f x).integrable_comp hint_ann
  have hint_ind : IntegrableOn (A.indicator (fun u ↦ fderiv ℝ f x (k x u)))
      (puncturedState d) ν := by
    rw [IntegrableOn, integrable_indicator_iff hA, IntegrableOn,
      Measure.restrict_restrict hA, Set.inter_comm]
    exact hint_df
  have hpoint :
      (fun u ↦ f (x + k x u) - f x - if ‖k x u‖ ≤ 1 then fderiv ℝ f x (k x u) else 0) =
        fun u ↦
          (f (x + k x u) - f x - if ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0) +
            A.indicator (fun u ↦ fderiv ℝ f x (k x u)) u := by
    ext u
    simp only [A, Set.indicator, mem_jumpAnnulus_iff]
    by_cases h1 : ‖k x u‖ ≤ 1
    · have hx1 : ‖k x u‖ ≤ ‖x‖ := le_trans h1 hx
      simp [h1, hx1]
    · by_cases h2 : ‖k x u‖ ≤ ‖x‖
      · have hgt : 1 < ‖k x u‖ := lt_of_not_ge h1
        simp [h1, h2, hgt]
      · simp [h1, h2]
  rw [extendedGenerator_def, driftGeneratorPart_def, kernelGeneratorPart_def, hpoint,
    integral_add hint_ker hint_ind, map_add,
    ← (fderiv ℝ f x).integral_comp_comm hint_ann, setIntegral_indicator hA]
  ring

/-- Splitting the kernel component into ball and tail parts (eq. (17)). -/
theorem kernelGeneratorPart_eq_ball_add_tail {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) {x : State d}
    (hlam : ‖x‖ ^ lam ≤ ‖x‖) (hk : Measurable (k x))
    (hint_ball : IntegrableOn (fun u ↦ f (x + k x u) - f x - fderiv ℝ f x (k x u))
      (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_tail : IntegrableOn
      (fun u ↦ f (x + k x u) - f x -
        if ‖x‖ ^ lam < ‖k x u‖ ∧ ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0)
      (puncturedState d ∩ (jumpBall k x (‖x‖ ^ lam))ᶜ) ν) :
    kernelGeneratorPart k ν f x =
      ballGeneratorPart k ν lam f x + tailGeneratorPart k ν lam f x := by
  let B := jumpBall k x (‖x‖ ^ lam)
  let g : State d → ℝ := fun u ↦
    f (x + k x u) - f x - if ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0
  have hB : MeasurableSet B := measurableSet_jumpBall hk (‖x‖ ^ lam)
  have hS1 : MeasurableSet (puncturedState d ∩ B) := (measurableSet_puncturedState d).inter hB
  have hS2 : MeasurableSet (puncturedState d ∩ Bᶜ) :=
    (measurableSet_puncturedState d).inter hB.compl
  have hg1 : IntegrableOn g (puncturedState d ∩ B) ν := by
    refine hint_ball.congr_fun ?_ hS1
    intro u hu
    have hle : ‖k x u‖ ≤ ‖x‖ ^ lam := mem_jumpBall_iff.mp hu.2
    simp [g, le_trans hle hlam]
  have hg2 : IntegrableOn g (puncturedState d ∩ Bᶜ) ν := by
    refine hint_tail.congr_fun ?_ hS2
    intro u hu
    have hgt : ‖x‖ ^ lam < ‖k x u‖ := not_mem_jumpBall_iff.mp hu.2
    simp [g, hgt]
  have hsplit : puncturedState d = (puncturedState d ∩ B) ∪ (puncturedState d ∩ Bᶜ) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have hdisj : Disjoint (puncturedState d ∩ B) (puncturedState d ∩ Bᶜ) :=
    Disjoint.mono_left Set.inter_subset_right
      (Disjoint.mono_right Set.inter_subset_right disjoint_compl_right)
  rw [kernelGeneratorPart_def, ballGeneratorPart_def, tailGeneratorPart_def]
  change ∫ u in puncturedState d, g u ∂ν = _
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj hS2 hg1 hg2]
  congr 1
  · refine setIntegral_congr_fun hS1 fun u hu ↦ ?_
    have hle : ‖k x u‖ ≤ ‖x‖ ^ lam := mem_jumpBall_iff.mp hu.2
    simp [g, le_trans hle hlam]
  · refine setIntegral_congr_fun hS2 fun u hu ↦ ?_
    have hgt : ‖x‖ ^ lam < ‖k x u‖ := not_mem_jumpBall_iff.mp hu.2
    simp [g, hgt]

/-- Splitting the tail component into intermediate big-jump and large-jump parts (eq. (18)). -/
theorem tailGeneratorPart_eq_big_add_large {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) {x : State d}
    (hlam : ‖x‖ ^ lam ≤ ‖x‖) (hk : Measurable (k x))
    (hint_big : IntegrableOn (fun u ↦ f (x + k x u) - f x - fderiv ℝ f x (k x u))
      (puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖) ν)
    (hint_large : IntegrableOn (fun u ↦ f (x + k x u) - f x)
      (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν) :
    tailGeneratorPart k ν lam f x =
      bigGeneratorPart k ν lam f x + largeGeneratorPart k ν f x := by
  let A := jumpAnnulus k x (‖x‖ ^ lam) ‖x‖
  let L := (jumpBall k x ‖x‖)ᶜ
  let g : State d → ℝ := fun u ↦
    f (x + k x u) - f x -
      if ‖x‖ ^ lam < ‖k x u‖ ∧ ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0
  have hS1 : MeasurableSet (puncturedState d ∩ A) :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpAnnulus hk _ _)
  have hS2 : MeasurableSet (puncturedState d ∩ L) :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpBall hk ‖x‖).compl
  have hg1 : IntegrableOn g (puncturedState d ∩ A) ν := by
    refine hint_big.congr_fun ?_ hS1
    intro u hu
    rcases mem_jumpAnnulus_iff.mp hu.2 with ⟨h1, h2⟩
    simp [g, h1, h2]
  have hg2 : IntegrableOn g (puncturedState d ∩ L) ν := by
    refine hint_large.congr_fun ?_ hS2
    intro u hu
    have hgt : ‖x‖ < ‖k x u‖ := not_mem_jumpBall_iff.mp hu.2
    simp [g, not_le.mpr hgt]
  have hdisj : Disjoint (puncturedState d ∩ A) (puncturedState d ∩ L) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact (not_mem_jumpBall_iff.mp hu2.2).not_ge (mem_jumpAnnulus_iff.mp hu1.2).2
  rw [tailGeneratorPart_def, bigGeneratorPart_def, largeGeneratorPart_def]
  change ∫ u in puncturedState d ∩ (jumpBall k x (‖x‖ ^ lam))ᶜ, g u ∂ν = _
  conv_lhs => rw [inter_compl_jumpBall_eq hlam]
  rw [setIntegral_union hdisj hS2 hg1 hg2]
  congr 1
  · refine setIntegral_congr_fun hS1 fun u hu ↦ ?_
    rcases mem_jumpAnnulus_iff.mp hu.2 with ⟨h1, h2⟩
    simp [g, h1, h2]
  · refine setIntegral_congr_fun hS2 fun u hu ↦ ?_
    have hgt : ‖x‖ < ‖k x u‖ := not_mem_jumpBall_iff.mp hu.2
    simp [g, not_le.mpr hgt]

/-- Full four-part generator decomposition (eqs. (14), (17), (18)):
$\mathcal{L} f(x) = \mathcal{L}^{drift} f(x) + \mathcal{L}^{ball} f(x) +
\mathcal{L}^{big} f(x) + \mathcal{L}^{large} f(x)$. -/
theorem extendedGenerator_eq_four_parts {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (lam : ℝ)
    (f : State d → ℝ) {x : State d} (hx : 1 ≤ ‖x‖) (hlam : ‖x‖ ^ lam ≤ ‖x‖)
    (hk : Measurable (k x))
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball : IntegrableOn (fun u ↦ f (x + k x u) - f x - fderiv ℝ f x (k x u))
      (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_big : IntegrableOn (fun u ↦ f (x + k x u) - f x - fderiv ℝ f x (k x u))
      (puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖) ν)
    (hint_large : IntegrableOn (fun u ↦ f (x + k x u) - f x)
      (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν) :
    extendedGenerator ℓ k ν f x =
      driftGeneratorPart ℓ k ν f x + ballGeneratorPart k ν lam f x +
        bigGeneratorPart k ν lam f x + largeGeneratorPart k ν f x := by
  let B := jumpBall k x (‖x‖ ^ lam)
  let A := jumpAnnulus k x (‖x‖ ^ lam) ‖x‖
  let L := (jumpBall k x ‖x‖)ᶜ
  let g_tail : State d → ℝ := fun u ↦
    f (x + k x u) - f x -
      if ‖x‖ ^ lam < ‖k x u‖ ∧ ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0
  let g_ker : State d → ℝ := fun u ↦
    f (x + k x u) - f x - if ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0
  have hS_A : MeasurableSet (puncturedState d ∩ A) :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpAnnulus hk _ _)
  have hS_L : MeasurableSet (puncturedState d ∩ L) :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpBall hk ‖x‖).compl
  have hS_B : MeasurableSet (puncturedState d ∩ B) :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpBall hk (‖x‖ ^ lam))
  have hS_Bc : MeasurableSet (puncturedState d ∩ Bᶜ) :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpBall hk (‖x‖ ^ lam)).compl
  have hint_tail : IntegrableOn g_tail (puncturedState d ∩ Bᶜ) ν := by
    rw [show Bᶜ = (jumpBall k x (‖x‖ ^ lam))ᶜ from rfl, inter_compl_jumpBall_eq hlam]
    refine IntegrableOn.union ?_ ?_
    · refine hint_big.congr_fun ?_ hS_A
      intro u hu
      rcases mem_jumpAnnulus_iff.mp hu.2 with ⟨h1, h2⟩
      simp [g_tail, h1, h2]
    · refine hint_large.congr_fun ?_ hS_L
      intro u hu
      have hgt : ‖x‖ < ‖k x u‖ := not_mem_jumpBall_iff.mp hu.2
      simp [g_tail, not_le.mpr hgt]
  have hsplit_ker : puncturedState d = (puncturedState d ∩ B) ∪ (puncturedState d ∩ Bᶜ) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have hint_ker : IntegrableOn g_ker (puncturedState d) ν := by
    rw [hsplit_ker]
    refine IntegrableOn.union ?_ ?_
    · refine hint_ball.congr_fun ?_ hS_B
      intro u hu
      have hle : ‖k x u‖ ≤ ‖x‖ ^ lam := mem_jumpBall_iff.mp hu.2
      simp [g_ker, le_trans hle hlam]
    · refine hint_tail.congr_fun ?_ hS_Bc
      intro u hu
      have hgt : ‖x‖ ^ lam < ‖k x u‖ := not_mem_jumpBall_iff.mp hu.2
      simp [g_ker, g_tail, hgt]
  rw [extendedGenerator_eq_drift_add_kernel ℓ k ν f hx hk hint_ker hint_ann,
    kernelGeneratorPart_eq_ball_add_tail k ν lam f hlam hk hint_ball hint_tail,
    tailGeneratorPart_eq_big_add_large k ν lam f hlam hk hint_big hint_large]
  ring

end GeneratorDecomposition

section DriftEstimates

lemma fderiv_radialLyapunov_of_one_lt_norm {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {x : State d} (hx : 1 < ‖x‖) (v : State d) :
    fderiv ℝ (radialLyapunov φ p) x v = p * ‖x‖ ^ (p - 2) * inner ℝ x v := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hopen : IsOpen {y : State d | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have heq : radialLyapunov φ p =ᶠ[𝓝 x] fun y : State d ↦ 1 + ‖y‖ ^ p := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact radialLyapunov_eq_of_one_lt_norm hφ p hy
  have hfd : HasFDerivAt (fun y : State d ↦ 1 + ‖y‖ ^ p)
      ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
    convert (hasFDerivAt_const (1 : ℝ) x).add (TauCeti.hasFDerivAt_norm_rpow_of_ne p hx0) using 1
    simp
  rw [heq.fderiv_eq, hfd.fderiv]
  simp [smul_eq_mul]

private lemma norm_mul_angleCos_eq_inner_unitVec {d : ℕ} (x v : State d) :
    ‖v‖ * angleCos x v = inner ℝ (unitVec x) v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [angleCos_def, unitVec_of_ne_zero hv, inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

/-- Exact formula for the drift component $\mathcal{L}^{drift} V(x)$ when $\|x\| > 1$
(Section 3). -/
theorem driftGeneratorPart_radialLyapunov_eq {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {x : State d}
    (hx : 1 < ‖x‖)
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν) :
    driftGeneratorPart ℓ k ν (radialLyapunov φ p) x =
      p * ‖x‖ ^ (p - 1) *
        (‖ℓ x‖ * angleCos x (ℓ x) +
          ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖,
            ‖k x u‖ * angleCos x (k x u) ∂ν) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hpow : ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 1) := by
    calc ‖x‖ ^ (p - 2) * ‖x‖
        = ‖x‖ ^ (p - 2) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ ((p - 2) + 1) := (Real.rpow_add hnorm_pos _ _).symm
      _ = ‖x‖ ^ (p - 1) := by ring_nf
  have hvec (v : State d) :
      fderiv ℝ (radialLyapunov φ p) x v =
        p * ‖x‖ ^ (p - 1) * (‖v‖ * angleCos x v) := by
    rw [fderiv_radialLyapunov_of_one_lt_norm hφ p hx v]
    by_cases hv : v = 0
    · simp [hv]
    · rw [angleCos_eq_inner_div hx0 hv]
      have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      calc p * ‖x‖ ^ (p - 2) * inner ℝ x v
          = p * (‖x‖ ^ (p - 2) * ‖x‖) * (‖v‖ * (inner ℝ x v / (‖x‖ * ‖v‖))) := by
            field_simp [hnorm_pos.ne', hv0]
        _ = p * ‖x‖ ^ (p - 1) * (‖v‖ * (inner ℝ x v / (‖x‖ * ‖v‖))) := by rw [hpow]
  rw [driftGeneratorPart_def, map_add, hvec (ℓ x),
    ← (fderiv ℝ (radialLyapunov φ p) x).integral_comp_comm hint_ann]
  have heq_int : ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖,
      fderiv ℝ (radialLyapunov φ p) x (k x u) ∂ν =
      p * ‖x‖ ^ (p - 1) * ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖,
        ‖k x u‖ * angleCos x (k x u) ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ hvec (k x u))
  rw [heq_int]
  ring

/-- Uniform upper bound $\mathcal{L}^{drift} V(x) \le 2 p \phi^{drift}(x)$ (i.e. eq. (16) holds
with $\zeta = -2$). -/
theorem driftGeneratorPart_radialLyapunov_le_two {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp : 0 ≤ p)
    {x : State d} (hx : 1 < ‖x‖)
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν) :
    driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ 2 * p * phiDrift ℓ k ν p x := by
  rw [driftGeneratorPart_radialLyapunov_eq ℓ k ν hφ p hx hint_ann, phiDrift_def]
  have h1 : ‖ℓ x‖ * angleCos x (ℓ x) ≤ ‖ℓ x‖ := by
    calc ‖ℓ x‖ * angleCos x (ℓ x)
        ≤ ‖ℓ x‖ * |angleCos x (ℓ x)| := mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
      _ ≤ ‖ℓ x‖ * 1 := mul_le_mul_of_nonneg_left (abs_angleCos_le_one _ _) (norm_nonneg _)
      _ = ‖ℓ x‖ := mul_one _
  have hint_norm : IntegrableOn (fun u ↦ ‖k x u‖)
      (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν := hint_ann.norm
  have hint_ang : IntegrableOn (fun u ↦ ‖k x u‖ * angleCos x (k x u))
      (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν := by
    have heq : (fun u ↦ ‖k x u‖ * angleCos x (k x u)) =
        fun u ↦ (innerSL ℝ (unitVec x)) (k x u) :=
      funext fun u ↦ norm_mul_angleCos_eq_inner_unitVec x (k x u)
    rw [heq]
    exact (innerSL ℝ (unitVec x)).integrable_comp hint_ann
  have h2 : ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ * angleCos x (k x u) ∂ν ≤
      ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν := by
    refine integral_mono hint_ang hint_norm fun u ↦ ?_
    calc ‖k x u‖ * angleCos x (k x u)
        ≤ ‖k x u‖ * |angleCos x (k x u)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
      _ ≤ ‖k x u‖ * 1 := mul_le_mul_of_nonneg_left (abs_angleCos_le_one _ _) (norm_nonneg _)
      _ = ‖k x u‖ := mul_one _
  have hmax1 : ‖ℓ x‖ ≤ max ‖ℓ x‖ (∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν) :=
    le_max_left _ _
  have hmax2 : ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν ≤
      max ‖ℓ x‖ (∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν) :=
    le_max_right _ _
  have hcoef : 0 ≤ p * ‖x‖ ^ (p - 1) := mul_nonneg hp (Real.rpow_nonneg (norm_nonneg _) _)
  calc p * ‖x‖ ^ (p - 1) *
        (‖ℓ x‖ * angleCos x (ℓ x) +
          ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ * angleCos x (k x u) ∂ν)
      ≤ p * ‖x‖ ^ (p - 1) *
          (2 * max ‖ℓ x‖ (∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν)) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hcoef
    _ = 2 * p * (‖x‖ ^ (p - 1) *
          max ‖ℓ x‖ (∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν)) := by ring

end DriftEstimates

end Papers.arxiv_2409_01720
