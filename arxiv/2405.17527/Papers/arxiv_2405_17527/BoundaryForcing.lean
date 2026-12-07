module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen
   Wang, Mingsheng Long, "Unisolver: PDE-Conditional Transformers Towards Universal Neural PDE
   Solvers", arXiv:2405.17527 (v5), https://arxiv.org/abs/2405.17527. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17527.WaveOperators
public import PaperLib.Analysis.Calculus.PeriodicExtension.OddPeriodic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary-Forcing Decomposition and Minimal Compatibility Helpers

This internal module supports the reduction of the inhomogeneous vibrating string Dirichlet IBVP
with general boundary forcing $f(0, t), f(L, t)$ to the homogeneous-endpoint regime via explicit
linear-in-$x$ boundary forcing profiles (`leftLinearProfile`, `leftCubicProfile`), speed-negation
invariance, `IntervalIntegrable` / linearity of the wave solution operators, and explicit
reflected-characteristic Duhamel formulas (`boundaryVarSol`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_17527

open Filter Function MeasureTheory PaperLib Set Topology
open scoped ContDiff

/-! ### 1. Speed-Negation Symmetry and Operator Linearity -/

/-- `waveVelSolOp` is invariant under negating the wave speed `a`. -/
theorem waveVelSolOp_neg_speed (a : ℝ) (g : ℝ → ℝ) (x t : ℝ) :
    waveVelSolOp (-a) g x t = waveVelSolOp a g x t := by
  simp only [waveVelSolOp_apply, mul_neg]
  rw [show x - -a * t = x + a * t by ring, show x + -a * t = x - a * t by ring,
    intervalIntegral.integral_symm (x - a * t) (x + a * t)]
  ring

/-- `wavePosSol` is invariant under negating the wave speed `a`. -/
theorem wavePosSol_neg_speed (a : ℝ) (Φ : ℝ → ℝ) (x t : ℝ) :
    wavePosSol (-a) Φ x t = wavePosSol a Φ x t := by
  simp only [wavePosSol_apply, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- `waveForceSol` is invariant under negating the wave speed `a`. -/
theorem waveForceSol_neg_speed (a : ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveForceSol (-a) F x t = waveForceSol a F x t := by
  simp only [waveForceSol_apply, waveVelSolOp_neg_speed]

/-- `waveCauchySol` is invariant under negating the wave speed `a`. -/
theorem waveCauchySol_neg_speed (a : ℝ) (Φ Ψ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveCauchySol (-a) Φ Ψ F x t = waveCauchySol a Φ Ψ F x t := by
  simp only [waveCauchySol_apply, wavePosSol_neg_speed, waveVelSolOp_neg_speed,
    waveForceSol_neg_speed]

/-- `waveCauchySol` is invariant under replacing `a` by `|a|`. -/
theorem waveCauchySol_abs_speed (a : ℝ) (Φ Ψ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveCauchySol |a| Φ Ψ F x t = waveCauchySol a Φ Ψ F x t := by
  rcases abs_choice a with h | h <;> rw [h]
  exact waveCauchySol_neg_speed a Φ Ψ F x t

/-- `oddPeriodicExtend L g` is interval-integrable on every interval when `g` is continuous on
`[0, L]` (`0 < L`). -/
theorem intervalIntegrable_oddPeriodicExtend {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (c d : ℝ) :
    IntervalIntegrable (PeriodicExtension.oddPeriodicExtend L g) volume c d := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min x L)
  let gClamp : ℝ → ℝ := fun x ↦ g (clamp x)
  have hclamp_mem : ∀ x, clamp x ∈ Icc 0 L := fun x ↦
    ⟨le_max_left _ _, max_le hL.le (min_le_right _ _)⟩
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  have hgClamp_cont : Continuous gClamp :=
    hg.comp_continuous hclamp_cont hclamp_mem
  have hwrap_mem : ∀ x, PeriodicExtension.periodicWrap 0 (2 * L) x ∈ Ico 0 (2 * L) := fun x ↦ by
    simpa only [zero_add] using
      PeriodicExtension.periodicWrap_mem_Ico 0 (by linarith : (0 : ℝ) < 2 * L) x
  have heq : PeriodicExtension.oddPeriodicExtend L g = fun x ↦
      if PeriodicExtension.periodicWrap 0 (2 * L) x < L then
        gClamp (PeriodicExtension.periodicWrap 0 (2 * L) x)
      else -gClamp (2 * L - PeriodicExtension.periodicWrap 0 (2 * L) x) := by
    ext x
    rw [PeriodicExtension.oddPeriodicExtend_apply, PeriodicExtension.hermitePeriodicExtension_apply,
      PeriodicExtension.periodicExtend_apply, show L - 0 + L = 2 * L by ring,
      PeriodicExtension.glueTwo_apply]
    simp only [gClamp, clamp]
    split_ifs with hlt
    · have hw := hwrap_mem x
      rw [min_eq_left hlt.le, max_eq_right hw.1]
    · have hw := hwrap_mem x
      have hge : L ≤ PeriodicExtension.periodicWrap 0 (2 * L) x := not_lt.mp hlt
      rw [min_eq_left (by linarith [hge]), max_eq_right (by linarith [hw.2])]
  have hwrap_eq : PeriodicExtension.periodicWrap 0 (2 * L) = fun x ↦
      x - (⌊(x - 0) / (2 * L)⌋ : ℝ) * (2 * L) :=
    funext (PeriodicExtension.periodicWrap_apply 0 (2 * L))
  have hwrap_meas : Measurable (PeriodicExtension.periodicWrap 0 (2 * L)) := by
    rw [hwrap_eq]
    have hint_cast : Measurable (Int.cast : ℤ → ℝ) := continuous_of_discreteTopology.measurable
    exact measurable_id.sub
      ((hint_cast.comp
        (Measurable.floor ((measurable_id.sub_const 0).div_const (2 * L)))).mul_const (2 * L))
  have hmeas : Measurable (PeriodicExtension.oddPeriodicExtend L g) := by
    rw [heq]
    refine Measurable.ite (measurableSet_lt hwrap_meas measurable_const)
      (hgClamp_cont.measurable.comp hwrap_meas)
      (hgClamp_cont.measurable.comp (measurable_const.sub hwrap_meas)).neg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hbound : ∀ x, ‖PeriodicExtension.oddPeriodicExtend L g x‖ ≤ M := by
    intro x
    have hx := congr_fun heq x
    rw [hx]
    split_ifs
    · exact hM _ (hclamp_mem _)
    · rw [norm_neg]
      exact hM _ (hclamp_mem _)
  exact (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hmeas.aestronglyMeasurable M
    (Eventually.of_forall hbound)).intervalIntegrable

/-- `waveVelSolOp` commutes with scalar multiplication in `g`. -/
theorem waveVelSolOp_smul (a c : ℝ) (g : ℝ → ℝ) (x t : ℝ) :
    waveVelSolOp a (c • g) x t = c * waveVelSolOp a g x t := by
  simp only [waveVelSolOp_apply, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

/-! ### 2. Linear and Cubic Boundary Profiles -/

/-- Linear boundary-value interpolation profile $x \mapsto 1 - x / L$ on $[0, L]$. -/
def leftLinearProfile (L x : ℝ) : ℝ := 1 - x / L

/-- Cubic compatibility profile $x \mapsto x (x - L) (x - 2L) / (6L)$ on $[0, L]$. -/
def leftCubicProfile (L x : ℝ) : ℝ := x * (x - L) * (x - 2 * L) / (6 * L)

/-- Pointwise evaluation of `leftLinearProfile`. -/
lemma leftLinearProfile_apply (L x : ℝ) : leftLinearProfile L x = 1 - x / L := by rfl

/-- Pointwise evaluation of `leftCubicProfile`. -/
lemma leftCubicProfile_apply (L x : ℝ) :
    leftCubicProfile L x = x * (x - L) * (x - 2 * L) / (6 * L) := by rfl

/-- Value of `leftLinearProfile` at `0`. -/
lemma leftLinearProfile_zero (L : ℝ) : leftLinearProfile L 0 = 1 := by simp [leftLinearProfile]

/-- Value of `leftLinearProfile` at `L` (`L ≠ 0`). -/
lemma leftLinearProfile_length {L : ℝ} (hL : L ≠ 0) : leftLinearProfile L L = 0 := by
  simp [leftLinearProfile, hL]

/-- Value of `leftCubicProfile` at `0`. -/
lemma leftCubicProfile_zero (L : ℝ) : leftCubicProfile L 0 = 0 := by simp [leftCubicProfile]

/-- Value of `leftCubicProfile` at `L`. -/
lemma leftCubicProfile_length (L : ℝ) : leftCubicProfile L L = 0 := by simp [leftCubicProfile]

private lemma leftCubicProfile_reflect (L x : ℝ) :
    leftCubicProfile L (2 * L - x) = -leftCubicProfile L x := by
  simp only [leftCubicProfile]
  ring

/-- Global $C^2$ regularity of `leftCubicProfile L`. -/
lemma contDiff_leftCubicProfile (L : ℝ) : ContDiff ℝ 2 (leftCubicProfile L) := by
  unfold leftCubicProfile
  fun_prop

/-- First derivative of `leftCubicProfile L` when `L ≠ 0`. -/
lemma hasDerivAt_leftCubicProfile {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    HasDerivAt (leftCubicProfile L) ((3 * x ^ 2 - 6 * L * x + 2 * L ^ 2) / (6 * L)) x := by
  have hpoly : leftCubicProfile L = fun y ↦
      ((3⁻¹ / (2 * L)) * y ^ 3 - (2⁻¹) * y ^ 2 + (L / 3) * y) := by
    ext y
    simp only [leftCubicProfile]
    field_simp [hL]
    ring
  rw [hpoly]
  have hd1 := (((hasDerivAt_id x).pow 3).const_mul (3⁻¹ / (2 * L))).fun_sub
    (((hasDerivAt_id x).pow 2).const_mul (2⁻¹ : ℝ))
  have hd2 := hd1.fun_add ((hasDerivAt_id x).const_mul (L / 3))
  refine hd2.congr_deriv ?_
  simp only [id_eq]
  field_simp [hL]
  ring

/-- Second derivative of `leftCubicProfile L` when `L ≠ 0`. -/
lemma hasDerivAt_leftCubicProfile_deriv {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ (3 * y ^ 2 - 6 * L * y + 2 * L ^ 2) / (6 * L)) (x / L - 1) x := by
  have hfn : (fun y ↦ (3 * y ^ 2 - 6 * L * y + 2 * L ^ 2) / (6 * L)) =
      fun y ↦ (2 * L)⁻¹ * y ^ 2 - y + L / 3 := by
    ext y
    field_simp [hL]
    ring
  rw [hfn]
  have hd := ((((hasDerivAt_id x).pow 2).const_mul (2 * L)⁻¹).fun_sub
    (hasDerivAt_id x)).fun_add (hasDerivAt_const x (L / 3))
  refine hd.congr_deriv ?_
  simp only [id_eq]
  field_simp [hL]
  ring

/-- `iteratedDerivWithin 2 (leftCubicProfile L) (Icc 0 L) 0 = -1` for `0 < L`. -/
theorem iteratedDerivWithin_two_leftCubicProfile_zero {L : ℝ} (hL : 0 < L) :
    iteratedDerivWithin 2 (leftCubicProfile L) (Icc 0 L) 0 = -1 := by
  rw [PeriodicExtension.iteratedDerivWithin_Icc_eq_iteratedDeriv hL
    (contDiff_leftCubicProfile L) le_rfl (left_mem_Icc.mpr hL.le)]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (leftCubicProfile L) =
      fun y ↦ (3 * y ^ 2 - 6 * L * y + 2 * L ^ 2) / (6 * L) :=
    funext fun y ↦ (hasDerivAt_leftCubicProfile hL.ne' y).deriv
  rw [hd1, (hasDerivAt_leftCubicProfile_deriv hL.ne' 0).deriv]
  ring

/-- `iteratedDerivWithin 2 (leftCubicProfile L) (Icc 0 L) L = 0` for `0 < L`. -/
theorem iteratedDerivWithin_two_leftCubicProfile_length {L : ℝ} (hL : 0 < L) :
    iteratedDerivWithin 2 (leftCubicProfile L) (Icc 0 L) L = 0 := by
  rw [PeriodicExtension.iteratedDerivWithin_Icc_eq_iteratedDeriv hL
    (contDiff_leftCubicProfile L) le_rfl (right_mem_Icc.mpr hL.le)]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (leftCubicProfile L) =
      fun y ↦ (3 * y ^ 2 - 6 * L * y + 2 * L ^ 2) / (6 * L) :=
    funext fun y ↦ (hasDerivAt_leftCubicProfile hL.ne' y).deriv
  rw [hd1, (hasDerivAt_leftCubicProfile_deriv hL.ne' L).deriv]
  simp [hL.ne']

/-! ### 3. Constant-in-Time Boundary Forcing Identity -/

/-- Explicit global formula for the odd `2L`-periodic extension of `leftLinearProfile L`. -/
theorem oddPeriodicExtend_leftLinearProfile {L : ℝ} (hL : 0 < L) (ξ : ℝ) :
    PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ =
      1 - ξ / L + 2 * (⌊ξ / (2 * L)⌋ : ℝ) := by
  let rhs : ℝ → ℝ := fun y ↦ 1 - y / L + 2 * (⌊y / (2 * L)⌋ : ℝ)
  have hrhs_per : Function.Periodic rhs (2 * L) := by
    intro y
    dsimp only [rhs]
    have hdiv : (y + 2 * L) / (2 * L) = y / (2 * L) + 1 := by
      field_simp [hL.ne']
    rw [hdiv, Int.floor_add_one]
    push_cast
    field_simp [hL.ne']
    ring
  have hrhs_Ico : EqOn (PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L)) rhs
      (Ico 0 (2 * L)) := by
    intro y hy
    have hdiv_nonneg : 0 ≤ y / (2 * L) := div_nonneg hy.1 (by linarith)
    have hdiv_lt : y / (2 * L) < 1 := (div_lt_one (by linarith)).mpr hy.2
    have hfl : ⌊y / (2 * L)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hdiv_nonneg, hdiv_lt⟩
    have hrhs_eq : rhs y = 1 - y / L := by simp [rhs, hfl]
    rw [hrhs_eq]
    by_cases hlt : y < L
    · exact PeriodicExtension.eqOn_oddPeriodicExtend_Ico hL (leftLinearProfile L) ⟨hy.1, hlt⟩
    · rw [PeriodicExtension.oddPeriodicExtend_apply,
        PeriodicExtension.hermitePeriodicExtension_apply, PeriodicExtension.periodicExtend_apply,
        show L - 0 + L = 2 * L by ring,
        PeriodicExtension.periodicWrap_eq_self (show (0 : ℝ) < 2 * L by linarith)
          (by simpa only [zero_add] using hy),
        PeriodicExtension.glueTwo_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)]
      simp only [leftLinearProfile]
      field_simp [hL.ne']
      ring
  have hwrap_mem : PeriodicExtension.periodicWrap 0 (2 * L) ξ ∈ Ico 0 (2 * L) := by
    simpa only [zero_add] using
      PeriodicExtension.periodicWrap_mem_Ico 0 (by linarith : (0 : ℝ) < 2 * L) ξ
  have hlhs_per : PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ =
      PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L)
        (PeriodicExtension.periodicWrap 0 (2 * L) ξ) := by
    conv_lhs =>
      rw [← PeriodicExtension.periodicExtend_eq_self_of_periodic 0
        (PeriodicExtension.periodic_oddPeriodicExtend hL.ne' (leftLinearProfile L)) ξ,
        PeriodicExtension.periodicExtend_apply]
  have hrhs_wrap : rhs ξ = rhs (PeriodicExtension.periodicWrap 0 (2 * L) ξ) := by
    conv_lhs =>
      rw [← PeriodicExtension.periodicExtend_eq_self_of_periodic 0 hrhs_per ξ,
        PeriodicExtension.periodicExtend_apply]
  change _ = rhs ξ
  rw [hlhs_per, hrhs_wrap]
  exact hrhs_Ico hwrap_mem

/-- On `ℝ`, `oddPeriodicExtend L (leftCubicProfile L)` equals `leftCubicProfile L` composed with
`periodicWrap 0 (2 * L)`. -/
theorem oddPeriodicExtend_leftCubicProfile {L : ℝ} (ξ : ℝ) :
    PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L) ξ =
      leftCubicProfile L (PeriodicExtension.periodicWrap 0 (2 * L) ξ) := by
  rw [PeriodicExtension.oddPeriodicExtend_apply, PeriodicExtension.hermitePeriodicExtension_apply,
    PeriodicExtension.periodicExtend_apply, show L - 0 + L = 2 * L by ring,
    PeriodicExtension.glueTwo_apply]
  split_ifs
  · rfl
  · rw [leftCubicProfile_reflect, neg_neg]

private lemma oddPeriodicExtend_leftCubicProfile_comp_shift {L : ℝ} (hL : 0 < L) (k : ℤ)
    {y : ℝ} (hy : y ∈ Ioo ((k : ℝ) * (2 * L)) (((k : ℝ) + 1) * (2 * L))) :
    PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L) y =
      leftCubicProfile L (y - (k : ℝ) * (2 * L)) := by
  have hper := PeriodicExtension.periodic_oddPeriodicExtend hL.ne' (leftCubicProfile L)
  have hshift : y = (y - (k : ℝ) * (2 * L)) + (k : ℝ) * (2 * L) := by ring
  have hmem : y - (k : ℝ) * (2 * L) ∈ Ico 0 (0 + 2 * L) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  conv_lhs =>
    rw [hshift, hper.int_mul k, oddPeriodicExtend_leftCubicProfile,
      PeriodicExtension.periodicWrap_eq_self (by linarith) hmem]

private lemma hasDerivAt_neg_deriv_oddCubic_on_Ioo {L : ℝ} (hL : 0 < L) (k : ℤ) {y : ℝ}
    (hy : y ∈ Ioo ((k : ℝ) * (2 * L)) (((k : ℝ) + 1) * (2 * L))) :
    HasDerivAt
      (fun z ↦ -deriv (PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L)) z)
      (PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) y) y := by
  let Φ₀ := PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L)
  have hnhds : Ioo ((k : ℝ) * (2 * L)) (((k : ℝ) + 1) * (2 * L)) ∈ 𝓝 y :=
    Ioo_mem_nhds hy.1 hy.2
  have hev : (fun z ↦ -deriv Φ₀ z) =ᶠ[𝓝 y]
      fun z ↦ -((3 * (z - (k : ℝ) * (2 * L)) ^ 2 -
        6 * L * (z - (k : ℝ) * (2 * L)) + 2 * L ^ 2) / (6 * L)) := by
    filter_upwards [hnhds] with z hz
    have hfun : Φ₀ =ᶠ[𝓝 z] fun w ↦ leftCubicProfile L (w - (k : ℝ) * (2 * L)) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact oddPeriodicExtend_leftCubicProfile_comp_shift hL k hw
    have hd_cub : HasDerivAt (fun w ↦ leftCubicProfile L (w - (k : ℝ) * (2 * L)))
        ((3 * (z - (k : ℝ) * (2 * L)) ^ 2 -
          6 * L * (z - (k : ℝ) * (2 * L)) + 2 * L ^ 2) / (6 * L)) z := by
      have hc := (hasDerivAt_leftCubicProfile hL.ne' (z - (k : ℝ) * (2 * L))).comp z
        ((hasDerivAt_id z).sub_const ((k : ℝ) * (2 * L)))
      exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hfun.deriv_eq, hd_cub.deriv]
  have hd_lin : HasDerivAt
      (fun z ↦ -((3 * (z - (k : ℝ) * (2 * L)) ^ 2 -
        6 * L * (z - (k : ℝ) * (2 * L)) + 2 * L ^ 2) / (6 * L)))
      (-((y - (k : ℝ) * (2 * L)) / L - 1)) y := by
    have hc := (hasDerivAt_leftCubicProfile_deriv hL.ne' (y - (k : ℝ) * (2 * L))).comp y
      ((hasDerivAt_id y).sub_const ((k : ℝ) * (2 * L)))
    exact (hc.neg.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hval : -((y - (k : ℝ) * (2 * L)) / L - 1) =
      PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) y := by
    rw [oddPeriodicExtend_leftLinearProfile hL]
    have hfl : ⌊y / (2 * L)⌋ = k := by
      rw [Int.floor_eq_iff]
      have h2L : (0 : ℝ) < 2 * L := by linarith
      exact ⟨(le_div_iff₀ h2L).mpr hy.1.le, (div_lt_iff₀ h2L).mpr hy.2⟩
    rw [hfl]
    field_simp [hL.ne']
    ring
  rw [hval] at hd_lin
  exact hd_lin.congr_of_eventuallyEq hev

/-- Exact antiderivative formula for `oddPeriodicExtend L (leftLinearProfile L)`:
$\int_c^d s(\xi)\,\mathrm{d}\xi = \Phi_0'(c) - \Phi_0'(d)$ for all `c, d : ℝ`. -/
theorem intervalIntegral_oddPeriodicExtend_leftLinearProfile {L : ℝ} (hL : 0 < L) (c d : ℝ) :
    ∫ ξ in c..d, PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ =
      deriv (PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L)) c -
        deriv (PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L)) d := by
  let s := PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L)
  let Φ₀ := PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L)
  have hΦ₀_cd1 : ContDiff ℝ 1 Φ₀ :=
    PeriodicExtension.contDiff_oddPeriodicExtend_one hL
      ((contDiff_leftCubicProfile L).of_le (by norm_num)).contDiffOn
      (leftCubicProfile_zero L) (leftCubicProfile_length L)
  have hderiv_cont : Continuous (deriv Φ₀) := hΦ₀_cd1.continuous_deriv le_rfl
  have hlin_cont : ContinuousOn (leftLinearProfile L) (Icc 0 L) := by
    unfold leftLinearProfile; fun_prop
  have hs_int : ∀ a b : ℝ, IntervalIntegrable s volume a b :=
    intervalIntegrable_oddPeriodicExtend hL hlin_cont
  let D : ℝ → ℝ := fun x ↦ (∫ ξ in (0 : ℝ)..x, s ξ) - (deriv Φ₀ 0 - deriv Φ₀ x)
  have hD_cont : Continuous D :=
    (intervalIntegral.continuous_primitive hs_int 0).sub (continuous_const.sub hderiv_cont)
  have hD_const_period : ∀ (k : ℤ) {a b : ℝ},
      (k : ℝ) * (2 * L) ≤ a → a ≤ b → b ≤ ((k : ℝ) + 1) * (2 * L) →
      D b = D a := by
    intro k a b hka hab hbkb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    have hD_deriv : ∀ y ∈ Ioo a b, HasDerivAt D 0 y := by
      intro y hy
      have hy_per : y ∈ Ioo ((k : ℝ) * (2 * L)) (((k : ℝ) + 1) * (2 * L)) :=
        ⟨hka.trans_lt hy.1, hy.2.trans_le hbkb⟩
      have hev_s : s =ᶠ[𝓝 y] fun z ↦ 1 - z / L + 2 * (k : ℝ) := by
        filter_upwards [Ioo_mem_nhds hy_per.1 hy_per.2] with z hz
        change PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) z = _
        rw [oddPeriodicExtend_leftLinearProfile hL]
        have hfl : ⌊z / (2 * L)⌋ = k := by
          rw [Int.floor_eq_iff]
          have h2L : (0 : ℝ) < 2 * L := by linarith
          exact ⟨(le_div_iff₀ h2L).mpr hz.1.le, (div_lt_iff₀ h2L).mpr hz.2⟩
        rw [hfl]
      have hcont_aff : Continuous (fun z : ℝ ↦ 1 - z / L + 2 * (k : ℝ)) := by fun_prop
      have hmeas : StronglyMeasurableAtFilter s (𝓝 y) volume := by
        refine ⟨Ioo ((k : ℝ) * (2 * L)) (((k : ℝ) + 1) * (2 * L)),
          Ioo_mem_nhds hy_per.1 hy_per.2, ?_⟩
        refine hcont_aff.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        change 1 - z / L + 2 * (k : ℝ) =
          PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) z
        rw [oddPeriodicExtend_leftLinearProfile hL]
        have hfl : ⌊z / (2 * L)⌋ = k := by
          rw [Int.floor_eq_iff]
          have h2L : (0 : ℝ) < 2 * L := by linarith
          exact ⟨(le_div_iff₀ h2L).mpr hz.1.le, (div_lt_iff₀ h2L).mpr hz.2⟩
        rw [hfl]
      have hcont_y : ContinuousAt s y :=
        hcont_aff.continuousAt.congr hev_s.symm
      have h1 : HasDerivAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, s ξ) (s y) y :=
        intervalIntegral.integral_hasDerivAt_right (hs_int 0 y) hmeas hcont_y
      have h2 : HasDerivAt (fun x ↦ deriv Φ₀ 0 - deriv Φ₀ x) (s y) y := by
        have hd : HasDerivAt (fun z ↦ -deriv Φ₀ z) (s y) y :=
          hasDerivAt_neg_deriv_oddCubic_on_Ioo hL k hy_per
        exact (hd.const_add (deriv Φ₀ 0)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by dsimp; ring)
      simpa [sub_self] using h1.fun_sub h2
    have hconst_open : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, D u = D v := fun u hu v hv ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hD_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hD_deriv y hy).deriv) hu hv
    let m : ℝ := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hcl_a : a ∈ closure (Ioo a b) := by rw [closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
    have hcl_b : b ∈ closure (Ioo a b) := by rw [closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
    have ha_ne : (𝓝[Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_a
    have hb_ne : (𝓝[Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_b
    have ha_eq : D a = D m :=
      tendsto_nhds_unique (hD_cont.continuousAt.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
          (hconst_open z hz m hm).symm))
    have hb_eq : D b = D m :=
      tendsto_nhds_unique (hD_cont.continuousAt.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
          (hconst_open z hz m hm).symm))
    exact hb_eq.trans ha_eq.symm
  have hD_grid : ∀ k : ℤ, D ((k : ℝ) * (2 * L)) = 0 := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · simp [D]
    · intro n hn
      have hn1 := hD_const_period (n : ℤ) le_rfl (by linarith) le_rfl
      rw [show ((n + 1 : ℤ) : ℝ) * (2 * L) = (((n : ℤ) : ℝ) + 1) * (2 * L) by push_cast; ring]
      rw [hn1, ← hn]
    · intro n hn
      have harg1 : ((-n - 1 : ℤ) : ℝ) * (2 * L) ≤ ((-n : ℤ) : ℝ) * (2 * L) := by
        push_cast; nlinarith
      have harg2 : ((-n : ℤ) : ℝ) * (2 * L) = (((-n - 1 : ℤ) : ℝ) + 1) * (2 * L) := by
        push_cast; ring
      have hsub := hD_const_period (-n - 1 : ℤ) le_rfl harg1 harg2.le
      have harg3 : (-(n : ℤ) - 1 : ℤ) = (-n - 1 : ℤ) := rfl
      rw [harg3]
      exact hsub.symm.trans hn
  have hD_all : ∀ x : ℝ, D x = 0 := by
    intro x
    let k : ℤ := ⌊x / (2 * L)⌋
    have h2L : (0 : ℝ) < 2 * L := by linarith
    have hk1 : (k : ℝ) * (2 * L) ≤ x := (le_div_iff₀ h2L).mp (Int.floor_le _)
    have hk2 : x ≤ ((k : ℝ) + 1) * (2 * L) := (div_lt_iff₀ h2L).mp (Int.lt_floor_add_one _) |>.le
    exact (hD_const_period k le_rfl hk1 hk2).trans (hD_grid k)
  have hDc := sub_eq_zero.mp (hD_all c)
  have hDd := sub_eq_zero.mp (hD_all d)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hs_int c 0) (hs_int 0 d),
    intervalIntegral.integral_symm 0 c, hDc, hDd]
  ring

/-- `waveForceSol` for the constant-in-time boundary profile `(1 - x / L) * C` cancels the
corresponding `wavePosSol` of `(C / a ^ 2) * leftCubicProfile L`. -/
theorem waveForceSol_leftLinearProfile_const {a L : ℝ} (hL : 0 < L) (ha : a ≠ 0)
    (C x t : ℝ) :
    waveForceSol a (fun ξ _ ↦ PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ * C)
      x t =
      (C / a ^ 2) * PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L) x -
        wavePosSol a
          (fun ξ ↦ (C / a ^ 2) * PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L) ξ)
          x t := by
  let Φ₀ := PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L)
  have hΦ₀_cd1 : ContDiff ℝ 1 Φ₀ :=
    PeriodicExtension.contDiff_oddPeriodicExtend_one hL
      ((contDiff_leftCubicProfile L).of_le (by norm_num)).contDiffOn
      (leftCubicProfile_zero L) (leftCubicProfile_length L)
  have hΦ₀_diff : Differentiable ℝ Φ₀ := hΦ₀_cd1.differentiable one_ne_zero
  let Fanti : ℝ → ℝ := fun τ ↦ -a⁻¹ * (Φ₀ (x + a * (t - τ)) + Φ₀ (x - a * (t - τ)))
  have hFanti_deriv : ∀ τ, HasDerivAt Fanti
      (deriv Φ₀ (x + a * (t - τ)) - deriv Φ₀ (x - a * (t - τ))) τ := by
    intro τ
    have hplus : HasDerivAt (fun r ↦ Φ₀ (x + a * (t - r))) (-a * deriv Φ₀ (x + a * (t - τ))) τ := by
      have hlin : HasDerivAt (fun r ↦ x + a * (t - r)) (-a) τ := by
        have := (((hasDerivAt_id τ).const_sub t).const_mul a).const_add x
        exact this.congr_deriv (by ring)
      have hcomp := (hΦ₀_diff (x + a * (t - τ))).hasDerivAt.comp τ hlin
      exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hminus : HasDerivAt (fun r ↦ Φ₀ (x - a * (t - r))) (a * deriv Φ₀ (x - a * (t - τ))) τ := by
      have hlin : HasDerivAt (fun r ↦ x - a * (t - r)) a τ := by
        have := (((hasDerivAt_id τ).const_sub t).const_mul a).const_sub x
        exact this.congr_deriv (by ring)
      have hcomp := (hΦ₀_diff (x - a * (t - τ))).hasDerivAt.comp τ hlin
      exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hcomb := (hplus.fun_add hminus).const_mul (-a⁻¹)
    refine hcomb.congr_deriv ?_
    field_simp [ha]
    ring
  have hderiv_cont : Continuous
      (fun τ ↦ deriv Φ₀ (x + a * (t - τ)) - deriv Φ₀ (x - a * (t - τ))) := by
    have hdc := hΦ₀_cd1.continuous_deriv le_rfl
    have harg1 : Continuous fun τ ↦ x + a * (t - τ) :=
      continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
    have harg2 : Continuous fun τ ↦ x - a * (t - τ) :=
      continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))
    exact (hdc.comp harg1).sub (hdc.comp harg2)
  simp only [waveForceSol_apply, waveVelSolOp_apply, intervalIntegral.integral_mul_const]
  have hinner : ∀ τ,
      (2 * a)⁻¹ * ((∫ ξ in x - a * (t - τ)..x + a * (t - τ),
        PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ) * C) =
      -(C / (2 * a)) * (deriv Φ₀ (x + a * (t - τ)) - deriv Φ₀ (x - a * (t - τ))) := by
    intro τ
    rw [intervalIntegral_oddPeriodicExtend_leftLinearProfile hL]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hFanti_deriv τ)
      (hderiv_cont.intervalIntegrable 0 t)]
  simp only [Fanti, wavePosSol_apply, sub_self, mul_zero, add_zero, sub_zero]
  field_simp [ha]
  ring

/-- For constant-in-time linear boundary forcing `(1 - x / L) * C` paired with the cubic
initial position `(C / a ^ 2) * leftCubicProfile L`, `waveCauchySol` reduces to the
stationary profile `(C / a ^ 2) * leftCubicProfile L x` on `[0, L]`. -/
theorem waveCauchySol_left_const_eq {a L : ℝ} (hL : 0 < L) (ha : a ≠ 0) (C : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    waveCauchySol a
      (PeriodicExtension.oddPeriodicExtend L (fun y ↦ (C / a ^ 2) * leftCubicProfile L y))
      (PeriodicExtension.oddPeriodicExtend L 0)
      (fun ξ _ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ leftLinearProfile L y * C) ξ)
      x t = (C / a ^ 2) * leftCubicProfile L x := by
  have h0_ext : PeriodicExtension.oddPeriodicExtend L (0 : ℝ → ℝ) = 0 := by
    ext ξ
    simp [PeriodicExtension.oddPeriodicExtend_apply,
      PeriodicExtension.hermitePeriodicExtension_apply, PeriodicExtension.periodicExtend_apply,
      PeriodicExtension.glueTwo_apply]
  have hφ_ext : PeriodicExtension.oddPeriodicExtend L (fun y ↦ (C / a ^ 2) * leftCubicProfile L y) =
      fun y ↦ (C / a ^ 2) * PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L) y := by
    ext y
    exact PeriodicExtension.oddPeriodicExtend_smul L (C / a ^ 2) (leftCubicProfile L) y
  have hf_ext : ∀ ξ, PeriodicExtension.oddPeriodicExtend L (fun y ↦ leftLinearProfile L y * C) ξ =
      PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ * C := by
    intro ξ
    have hfn : (fun y ↦ leftLinearProfile L y * C) = C • leftLinearProfile L := by
      ext y; simp [smul_eq_mul, mul_comm]
    rw [hfn, PeriodicExtension.oddPeriodicExtend_smul, smul_eq_mul, mul_comm]
  simp only [waveCauchySol_apply, h0_ext, hφ_ext]
  have hvel0 : waveVelSolOp a (0 : ℝ → ℝ) x t = 0 := by
    simp [waveVelSolOp_apply]
  have hforce_congr :
      waveForceSol a (fun ξ _ ↦ PeriodicExtension.oddPeriodicExtend L
        (fun y ↦ leftLinearProfile L y * C) ξ) x t =
      waveForceSol a (fun ξ _ ↦ PeriodicExtension.oddPeriodicExtend L
        (leftLinearProfile L) ξ * C) x t := by
    simp only [hf_ext]
  rw [hvel0, add_zero, hforce_congr, waveForceSol_leftLinearProfile_const hL ha C x t]
  have hcubic_eq : PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L) x =
      leftCubicProfile L x :=
    PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL (leftCubicProfile_length L) hx
  rw [hcubic_eq]
  ring

/-! ### 4. Time-Varying Boundary Forcing (Zero at `t = 0`) -/

/-- Continuous clamping of `g` from `[0, T]` to `ℝ`. -/
def boundaryClamp (T : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g (max 0 (min s T))

/-- First antiderivative of `boundaryClamp T g` from `0`. -/
def boundaryAntideriv1 (T : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, boundaryClamp T g τ

/-- Second antiderivative of `boundaryClamp T g` from `0`. -/
def boundaryAntideriv2 (T : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, boundaryAntideriv1 T g τ

private lemma continuous_boundaryClamp {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    Continuous (boundaryClamp T g) :=
  hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma boundaryClamp_of_nonpos {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} (hg0 : g 0 = 0)
    {s : ℝ} (hs : s ≤ 0) :
    boundaryClamp T g s = 0 := by
  simp only [boundaryClamp, min_eq_left (hs.trans hT), max_eq_left hs, hg0]

private lemma boundaryClamp_eqOn_Icc {T : ℝ} {g : ℝ → ℝ} :
    EqOn (boundaryClamp T g) g (Icc 0 T) := fun _ hs ↦ by
  simp only [boundaryClamp, min_eq_left hs.2, max_eq_right hs.1]

private lemma boundaryAntideriv1_of_nonpos {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} (hg0 : g 0 = 0)
    {s : ℝ} (hs : s ≤ 0) :
    boundaryAntideriv1 T g s = 0 := by
  unfold boundaryAntideriv1
  rw [intervalIntegral.integral_symm s 0]
  have hcongr : EqOn (boundaryClamp T g) (fun _ ↦ 0) (uIcc s 0) := fun τ hτ ↦ by
    rw [uIcc_of_le hs] at hτ
    exact boundaryClamp_of_nonpos hT hg0 hτ.2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, neg_zero]

private lemma boundaryAntideriv2_of_nonpos {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} (hg0 : g 0 = 0)
    {s : ℝ} (hs : s ≤ 0) :
    boundaryAntideriv2 T g s = 0 := by
  unfold boundaryAntideriv2
  rw [intervalIntegral.integral_symm s 0]
  have hcongr : EqOn (boundaryAntideriv1 T g) (fun _ ↦ 0) (uIcc s 0) := fun τ hτ ↦ by
    rw [uIcc_of_le hs] at hτ
    exact boundaryAntideriv1_of_nonpos hT hg0 hτ.2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, neg_zero]

private lemma hasDerivAt_boundaryAntideriv1 {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (s : ℝ) :
    HasDerivAt (boundaryAntideriv1 T g) (boundaryClamp T g s) s :=
  have hc := continuous_boundaryClamp hT hg
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma continuous_boundaryAntideriv1 {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    Continuous (boundaryAntideriv1 T g) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_boundaryClamp hT hg).intervalIntegrable a b) 0

private lemma hasDerivAt_boundaryAntideriv2 {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (s : ℝ) :
    HasDerivAt (boundaryAntideriv2 T g) (boundaryAntideriv1 T g s) s :=
  have hc := continuous_boundaryAntideriv1 hT hg
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma contDiff_boundaryAntideriv2 {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    ContDiff ℝ 2 (boundaryAntideriv2 T g) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞ω) + 1) by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_boundaryAntideriv2 hT hg s).differentiableAt,
    fun h ↦ absurd h (by simp), ?_⟩
  have hd2 : deriv (boundaryAntideriv2 T g) = boundaryAntideriv1 T g :=
    funext fun s ↦ (hasDerivAt_boundaryAntideriv2 hT hg s).deriv
  rw [hd2, contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_boundaryAntideriv1 hT hg s).differentiableAt, ?_⟩
  have hd1 : deriv (boundaryAntideriv1 T g) = boundaryClamp T g :=
    funext fun s ↦ (hasDerivAt_boundaryAntideriv1 hT hg s).deriv
  rw [hd1]
  exact continuous_boundaryClamp hT hg

private lemma integral_boundaryClamp_mul_sub {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (c : ℝ) :
    ∫ τ in (0 : ℝ)..c, boundaryClamp T g τ * (c - τ) = boundaryAntideriv2 T g c := by
  let H : ℝ → ℝ := fun r ↦
    r * boundaryAntideriv1 T g r - ∫ τ in (0 : ℝ)..r, τ * boundaryClamp T g τ
  have hH_eq : ∀ r, ∫ τ in (0 : ℝ)..r, boundaryClamp T g τ * (r - τ) = H r := by
    intro r
    have hc := continuous_boundaryClamp hT hg
    have hi1 : IntervalIntegrable (fun τ ↦ r * boundaryClamp T g τ) volume 0 r :=
      (continuous_const.mul hc).intervalIntegrable 0 r
    have hi2 : IntervalIntegrable (fun τ ↦ τ * boundaryClamp T g τ) volume 0 r :=
      (continuous_id.mul hc).intervalIntegrable 0 r
    have hcongr : (fun τ ↦ boundaryClamp T g τ * (r - τ)) =
        fun τ ↦ r * boundaryClamp T g τ - τ * boundaryClamp T g τ := by
      ext τ; ring
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rfl
  have hH_deriv : ∀ r, HasDerivAt H (boundaryAntideriv1 T g r) r := by
    intro r
    have hc := continuous_boundaryClamp hT hg
    have hc_mul : Continuous (fun τ ↦ τ * boundaryClamp T g τ) := continuous_id.mul hc
    have hd1 : HasDerivAt (fun s ↦ s * boundaryAntideriv1 T g s)
        (1 * boundaryAntideriv1 T g r + r * boundaryClamp T g r) r :=
      (hasDerivAt_id r).mul (hasDerivAt_boundaryAntideriv1 hT hg r)
    have hd2 : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, τ * boundaryClamp T g τ)
        (r * boundaryClamp T g r) r :=
      intervalIntegral.integral_hasDerivAt_right (hc_mul.intervalIntegrable 0 r)
        hc_mul.stronglyMeasurable.stronglyMeasurableAtFilter hc_mul.continuousAt
    refine (hd1.fun_sub hd2).congr_deriv ?_
    ring
  have hdiff : ∀ r, HasDerivAt (fun s ↦ H s - boundaryAntideriv2 T g s) 0 r := fun r ↦ by
    simpa [sub_self] using (hH_deriv r).fun_sub (hasDerivAt_boundaryAntideriv2 hT hg r)
  have hconst : H c - boundaryAntideriv2 T g c = H 0 - boundaryAntideriv2 T g 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hdiff r).differentiableAt)
      (fun r ↦ (hdiff r).deriv) c 0
  have h0 : H 0 - boundaryAntideriv2 T g 0 = 0 := by
    simp [H, boundaryAntideriv1, boundaryAntideriv2]
  rw [hH_eq c]
  linarith [hconst, h0]

private lemma integral_boundaryClamp_mul_max_zero_sub {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hg0 : g 0 = 0) {c t : ℝ} (ht0 : 0 ≤ t) (hct : c ≤ t) :
    ∫ τ in (0 : ℝ)..t, boundaryClamp T g τ * max 0 (c - τ) = boundaryAntideriv2 T g c := by
  rcases le_or_gt c 0 with hc0 | hc0
  · have hcongr : EqOn (fun τ ↦ boundaryClamp T g τ * max 0 (c - τ)) (fun _ ↦ 0) (uIcc 0 t) := by
      intro τ hτ
      rw [uIcc_of_le ht0] at hτ
      have hmax : max (0 : ℝ) (c - τ) = 0 := max_eq_left (by linarith [hτ.1])
      dsimp only
      rw [hmax, mul_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero,
      boundaryAntideriv2_of_nonpos hT hg0 hc0]
  · have hint : IntervalIntegrable (fun τ ↦ boundaryClamp T g τ * max 0 (c - τ)) volume 0 t :=
      ((continuous_boundaryClamp hT hg).mul
        (continuous_const.max (continuous_const.sub continuous_id))).intervalIntegrable 0 t
    have hc_mem : c ∈ uIcc 0 t := by rw [uIcc_of_le ht0]; exact ⟨hc0.le, hct⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hc_mem))
      (hint.mono_set (uIcc_subset_uIcc hc_mem right_mem_uIcc))]
    have hleft : ∫ τ in (0 : ℝ)..c, boundaryClamp T g τ * max 0 (c - τ) =
        ∫ τ in (0 : ℝ)..c, boundaryClamp T g τ * (c - τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hc0.le] at hτ
      rw [max_eq_right (by linarith [hτ.2])]
    have hright : ∫ τ in c..t, boundaryClamp T g τ * max 0 (c - τ) = 0 := by
      have hcongr : EqOn (fun τ ↦ boundaryClamp T g τ * max 0 (c - τ)) (fun _ ↦ 0) (uIcc c t) := by
        intro τ hτ
        rw [uIcc_of_le hct] at hτ
        dsimp only
        rw [max_eq_left (sub_nonpos.mpr hτ.1), mul_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hleft, hright, add_zero, integral_boundaryClamp_mul_sub hT hg c]

private lemma floor_eq_finset_sum_indicators {N : ℕ} {y : ℝ}
    (hyL : -((N : ℝ) + 1) < y) (hyR : y < (N : ℝ) + 1) :
    (⌊y⌋ : ℝ) =
      (∑ k ∈ Finset.Icc 1 N, if (k : ℝ) ≤ y then (1 : ℝ) else 0) -
        ∑ k ∈ Finset.Icc 0 N, if y < -(k : ℝ) then (1 : ℝ) else 0 := by
  rcases le_or_gt 0 y with hy0 | hy0
  · have h2 : ∑ k ∈ Finset.Icc 0 N, (if y < -(k : ℝ) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (by linarith)
    rw [h2, sub_zero]
    have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hfl_nn
    have hm_le : m ≤ N := by
      have hm_fl : (m : ℝ) ≤ y := by
        have := Int.floor_le y
        rw [hm] at this
        simpa using this
      have hm_lt : (m : ℝ) < (N : ℝ) + 1 := hm_fl.trans_lt hyR
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hm_lt)
    have hm_real : (⌊y⌋ : ℝ) = (m : ℝ) := by rw [hm]; norm_cast
    rw [hm_real]
    have hset : (Finset.Icc (1 : ℕ) N).filter (fun k : ℕ ↦ (k : ℝ) ≤ y) = Finset.Icc 1 m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hky⟩
        have hkm : (k : ℝ) < (m : ℝ) + 1 := by
          have := Int.lt_floor_add_one y
          rw [hm] at this
          have h1 : y < (m : ℝ) + 1 := by simpa using this
          linarith
        exact ⟨hk1, Nat.lt_succ_iff.mp (by exact_mod_cast hkm)⟩
      · rintro ⟨hk1, hkm⟩
        have hkm_real : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        have hmy : (m : ℝ) ≤ y := by
          have := Int.floor_le y
          rw [hm] at this
          simpa using this
        exact ⟨⟨hk1, hkm.trans hm_le⟩, hkm_real.trans hmy⟩
    rw [← Finset.sum_filter (p := fun k : ℕ ↦ (k : ℝ) ≤ y), hset, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  · have h1 : ∑ k ∈ Finset.Icc 1 N, (if (k : ℝ) ≤ y then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact ite_eq_right_iff.mpr fun hle ↦ False.elim (by linarith)
    rw [h1, zero_sub]
    have hfl_neg : ⌊y⌋ < 0 := Int.floor_lt.mpr (by simpa using hy0)
    have hfl_pos : 0 ≤ -⌊y⌋ - 1 := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hfl_pos
    have hm_eq : ⌊y⌋ = -((m : ℤ) + 1) := by omega
    have hm_le : m ≤ N := by
      have hlt : y < -(m : ℝ) := by
        have hfl := Int.lt_floor_add_one y
        rw [hm_eq] at hfl
        push_cast at hfl
        linarith
      have hmn : (m : ℝ) < (N : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hmn)
    have hm_real : (⌊y⌋ : ℝ) = -((m : ℝ) + 1) := by rw [hm_eq]; push_cast; ring
    rw [hm_real, neg_inj]
    have hset : (Finset.Icc (0 : ℕ) N).filter (fun k : ℕ ↦ y < -(k : ℝ)) = Finset.Icc 0 m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
      constructor
      · rintro ⟨_, hky⟩
        have hlt : -((m : ℝ) + 1) < -(k : ℝ) := by
          have := Int.floor_le y
          rw [hm_eq] at this
          have : -((m : ℝ) + 1) ≤ y := by simpa using this
          linarith
        have hkm : (k : ℝ) < (m : ℝ) + 1 := by linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hkm)
      · intro hkm
        have hkm_real : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        have hym : y < -(m : ℝ) := by
          have := Int.lt_floor_add_one y
          rw [hm_eq] at this
          have : y < -(m : ℝ) := by simpa using this
          exact this
        exact ⟨hkm.trans hm_le, hym.trans_le (neg_le_neg hkm_real)⟩
    rw [← Finset.sum_filter (p := fun k : ℕ ↦ y < -(k : ℝ)), hset, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, mul_one]
    push_cast
    ring

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf_i := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    have hfun : (fun x ↦ f i x + ∑ j ∈ s, f j x) = fun x ↦ f i x + (∑ j ∈ s, f j) x := by
      ext x; simp
    change ∫ x in a..b, (fun x ↦ f i x + ∑ j ∈ s, f j x) x = _
    rw [hfun, intervalIntegral.integral_add hf_i (IntervalIntegrable.sum s hf_s)]
    simp_rw [Finset.sum_apply, ih hf_s]

private lemma intervalIntegral_indicator_ge {c a b : ℝ} (ha : a ≤ c) (hab : a ≤ b) :
    ∫ ξ in a..b, (if c ≤ ξ then (1 : ℝ) else 0) = max 0 (b - c) := by
  rcases le_or_gt b c with hbc | hbc
  · rw [max_eq_left (by linarith)]
    have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc a b → (if c ≤ ξ then (1 : ℝ) else 0) = 0 := by
      have hne : ∀ᵐ ξ ∂volume, ξ ≠ c := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hne] with ξ hne_c hξ
      rw [uIoc_of_le hab] at hξ
      exact ite_eq_right_iff.mpr fun hle ↦ False.elim (hne_c (le_antisymm (hξ.2.trans hbc) hle))
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  · have hic : IntervalIntegrable (fun ξ ↦ if c ≤ ξ then (1 : ℝ) else 0) volume a b := by
      refine (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top ?_ 1
        (Eventually.of_forall fun ξ ↦ by split_ifs <;> norm_num)).intervalIntegrable
      exact (Measurable.ite measurableSet_Ici measurable_const
        measurable_const).aestronglyMeasurable
    have hc_mem : c ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ha, hbc.le⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hic.mono_set (uIcc_subset_uIcc left_mem_uIcc hc_mem))
      (hic.mono_set (uIcc_subset_uIcc hc_mem right_mem_uIcc))]
    have hleft : ∫ ξ in a..c, (if c ≤ ξ then (1 : ℝ) else 0) = 0 := by
      have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc a c → (if c ≤ ξ then (1 : ℝ) else 0) = 0 := by
        have hne : ∀ᵐ ξ ∂volume, ξ ≠ c := ae_iff.mpr (by simp [measure_singleton])
        filter_upwards [hne] with ξ hne_c hξ
        rw [uIoc_of_le ha] at hξ
        exact ite_eq_right_iff.mpr fun hle ↦ False.elim (hne_c (le_antisymm hξ.2 hle))
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    have hright : ∫ ξ in c..b, (if c ≤ ξ then (1 : ℝ) else 0) = b - c := by
      have hcongr : EqOn (fun ξ ↦ if c ≤ ξ then (1 : ℝ) else 0) (fun _ ↦ 1) (uIcc c b) := by
        intro ξ hξ
        rw [uIcc_of_le hbc.le] at hξ
        exact ite_eq_left_iff.mpr fun hlt ↦ False.elim (hlt hξ.1)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
        mul_one]
    rw [hleft, hright, zero_add, max_eq_right (by linarith)]

private lemma intervalIntegral_indicator_lt {c a b : ℝ} (hb : c ≤ b) (hab : a ≤ b) :
    ∫ ξ in a..b, (if ξ < c then (1 : ℝ) else 0) = max 0 (c - a) := by
  rcases le_or_gt c a with hca | hca
  · rw [max_eq_left (by linarith)]
    have hcongr : EqOn (fun ξ ↦ if ξ < c then (1 : ℝ) else 0) (fun _ ↦ 0) (uIcc a b) := by
      intro ξ hξ
      rw [uIcc_of_le hab] at hξ
      exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (by linarith [hξ.1])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  · have hic : IntervalIntegrable (fun ξ ↦ if ξ < c then (1 : ℝ) else 0) volume a b := by
      refine (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top ?_ 1
        (Eventually.of_forall fun ξ ↦ by split_ifs <;> norm_num)).intervalIntegrable
      exact (Measurable.ite measurableSet_Iio measurable_const
        measurable_const).aestronglyMeasurable
    have hc_mem : c ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨hca.le, hb⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hic.mono_set (uIcc_subset_uIcc left_mem_uIcc hc_mem))
      (hic.mono_set (uIcc_subset_uIcc hc_mem right_mem_uIcc))]
    have hleft : ∫ ξ in a..c, (if ξ < c then (1 : ℝ) else 0) = c - a := by
      have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc a c →
          (if ξ < c then (1 : ℝ) else 0) = 1 := by
        have hne : ∀ᵐ ξ ∂volume, ξ ≠ c := ae_iff.mpr (by simp [measure_singleton])
        filter_upwards [hne] with ξ hne_c hξ
        rw [uIoc_of_le hca.le] at hξ
        exact ite_eq_left_iff.mpr fun hge ↦ False.elim (hge (lt_of_le_of_ne hξ.2 hne_c))
      rw [intervalIntegral.integral_congr_ae hae]
      simp
    have hright : ∫ ξ in c..b, (if ξ < c then (1 : ℝ) else 0) = 0 := by
      have hcongr : EqOn (fun ξ ↦ if ξ < c then (1 : ℝ) else 0) (fun _ ↦ 0) (uIcc c b) := by
        intro ξ hξ
        rw [uIcc_of_le hb] at hξ
        exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (by linarith [hξ.1])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hleft, hright, add_zero, max_eq_right (by linarith)]

/-- Explicit piecewise-linear characteristic evaluation of
`waveVelSolOp a (oddPeriodicExtend L (leftLinearProfile L)) x r` for `0 < a`, `0 < L`,
`x ∈ [0, L]`, `0 ≤ r`, and `L + a * r < 2 * (N + 1) * L`. -/
theorem waveVelSolOp_leftLinearProfile {a L : ℝ} (ha : 0 < a) (hL : 0 < L) {N : ℕ}
    {x r : ℝ} (hx : x ∈ Icc 0 L) (hr0 : 0 ≤ r)
    (hrN : L + a * r < 2 * ((N : ℝ) + 1) * L) :
    waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L)) x r =
      (1 - x / L) * r +
        ∑ k ∈ Finset.Icc 1 N, max 0 (r - (2 * (k : ℝ) * L - x) / a) -
        ∑ k ∈ Finset.Icc 0 N, max 0 (r - (2 * (k : ℝ) * L + x) / a) := by
  have hlo : x - a * r ≤ x + a * r := by nlinarith
  have h2L : (0 : ℝ) < 2 * L := by linarith
  let fLin : ℝ → ℝ := fun ξ ↦ 1 - ξ / L
  let fGe : ℕ → ℝ → ℝ := fun k ξ ↦ if (k : ℝ) ≤ ξ / (2 * L) then 1 else 0
  let fLt : ℕ → ℝ → ℝ := fun k ξ ↦ if ξ / (2 * L) < -(k : ℝ) then 1 else 0
  have hfl_congr : EqOn (PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L))
      (fun ξ ↦ fLin ξ + 2 * (∑ k ∈ Finset.Icc 1 N, fGe k ξ) -
        2 * ∑ k ∈ Finset.Icc 0 N, fLt k ξ)
      (uIcc (x - a * r) (x + a * r)) := by
    intro ξ hξ
    rw [uIcc_of_le hlo] at hξ
    have hxi_lo : -((N : ℝ) + 1) < ξ / (2 * L) := by
      rw [lt_div_iff₀ h2L]
      linarith [hx.1, hξ.1]
    have hxi_hi : ξ / (2 * L) < (N : ℝ) + 1 := by
      rw [div_lt_iff₀ h2L]
      linarith [hx.2, hξ.2]
    rw [oddPeriodicExtend_leftLinearProfile hL ξ,
      floor_eq_finset_sum_indicators hxi_lo hxi_hi]
    dsimp only [fLin, fGe, fLt]
    ring
  have hic_lin : IntervalIntegrable fLin volume (x - a * r) (x + a * r) :=
    (continuous_const.sub (continuous_id.div_const L)).intervalIntegrable _ _
  have hic_ge :
      ∀ k ∈ Finset.Icc 1 N, IntervalIntegrable (fGe k) volume (x - a * r) (x + a * r) := by
    intro k _
    refine (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top ?_ 1
      (Eventually.of_forall fun ξ ↦ by dsimp [fGe]; split_ifs <;> norm_num)).intervalIntegrable
    exact Measurable.ite
      (measurableSet_le measurable_const (measurable_id.div_const (2 * L)))
      measurable_const measurable_const |>.aestronglyMeasurable
  have hic_lt :
      ∀ k ∈ Finset.Icc 0 N, IntervalIntegrable (fLt k) volume (x - a * r) (x + a * r) := by
    intro k _
    refine (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top ?_ 1
      (Eventually.of_forall fun ξ ↦ by dsimp [fLt]; split_ifs <;> norm_num)).intervalIntegrable
    exact Measurable.ite
      (measurableSet_lt (measurable_id.div_const (2 * L)) measurable_const)
      measurable_const measurable_const |>.aestronglyMeasurable
  have hsum_ge_ic := IntervalIntegrable.sum (Finset.Icc 1 N) hic_ge
  have hsum_lt_ic := IntervalIntegrable.sum (Finset.Icc 0 N) hic_lt
  rw [waveVelSolOp_apply, intervalIntegral.integral_congr hfl_congr]
  have hsplit_int :
      ∫ ξ in x - a * r..x + a * r,
        (fLin ξ + 2 * (∑ k ∈ Finset.Icc 1 N, fGe k ξ) - 2 * ∑ k ∈ Finset.Icc 0 N, fLt k ξ) =
      (∫ ξ in x - a * r..x + a * r, fLin ξ) +
        2 * (∑ k ∈ Finset.Icc 1 N, ∫ ξ in x - a * r..x + a * r, fGe k ξ) -
        2 * (∑ k ∈ Finset.Icc 0 N, ∫ ξ in x - a * r..x + a * r, fLt k ξ) := by
    have hsum1 : ∀ ξ, ∑ k ∈ Finset.Icc 1 N, fGe k ξ = (∑ k ∈ Finset.Icc 1 N, fGe k) ξ :=
      fun ξ ↦ (Finset.sum_apply ξ (Finset.Icc 1 N) fGe).symm
    have hsum2 : ∀ ξ, ∑ k ∈ Finset.Icc 0 N, fLt k ξ = (∑ k ∈ Finset.Icc 0 N, fLt k) ξ :=
      fun ξ ↦ (Finset.sum_apply ξ (Finset.Icc 0 N) fLt).symm
    simp_rw [hsum1, hsum2]
    rw [intervalIntegral.integral_sub (hic_lin.add (hsum_ge_ic.const_mul 2))
      (hsum_lt_ic.const_mul 2), intervalIntegral.integral_add hic_lin (hsum_ge_ic.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [← hsum1, ← hsum2]
    rw [intervalIntegral_finset_sum _ hic_ge, intervalIntegral_finset_sum _ hic_lt]
  rw [hsplit_int]
  have hI_lin : ∫ ξ in x - a * r..x + a * r, fLin ξ = 2 * a * (1 - x / L) * r := by
    have hd : ∀ ξ, HasDerivAt (fun z ↦ z - z ^ 2 / (2 * L)) (fLin ξ) ξ := fun ξ ↦ by
      have := (hasDerivAt_id ξ).fun_sub (((hasDerivAt_id ξ).pow 2).div_const (2 * L))
      refine this.congr_deriv ?_
      dsimp only [fLin]
      simp only [id_eq]
      field_simp [hL.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hd ξ) hic_lin]
    field_simp [hL.ne']
    ring
  have hI_ge : ∀ k ∈ Finset.Icc 1 N,
      ∫ ξ in x - a * r..x + a * r, fGe k ξ = a * max 0 (r - (2 * (k : ℝ) * L - x) / a) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hiff : ∀ ξ, ((k : ℝ) ≤ ξ / (2 * L)) ↔ (2 * (k : ℝ) * L ≤ ξ) := fun ξ ↦ by
      rw [le_div_iff₀ h2L]
      ring_nf
    simp_rw [fGe, hiff]
    rw [intervalIntegral_indicator_ge (by nlinarith [hx.2]) hlo]
    have hmax : max (0 : ℝ) (x + a * r - 2 * (k : ℝ) * L) =
        a * max 0 (r - (2 * (k : ℝ) * L - x) / a) := by
      rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
      congr 1
      field_simp [ha.ne']
      ring
    exact hmax
  have hI_lt : ∀ k ∈ Finset.Icc 0 N,
      ∫ ξ in x - a * r..x + a * r, fLt k ξ = a * max 0 (r - (2 * (k : ℝ) * L + x) / a) := by
    intro k _
    have hiff : ∀ ξ, (ξ / (2 * L) < -(k : ℝ)) ↔ (ξ < -(2 * (k : ℝ) * L)) := fun ξ ↦ by
      rw [div_lt_iff₀ h2L]
      ring_nf
    simp_rw [fLt, hiff]
    rw [intervalIntegral_indicator_lt (by nlinarith [hx.1]) hlo]
    have hmax : max (0 : ℝ) (-(2 * (k : ℝ) * L) - (x - a * r)) =
        a * max 0 (r - (2 * (k : ℝ) * L + x) / a) := by
      rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
      congr 1
      field_simp [ha.ne']
      ring
    exact hmax
  rw [hI_lin, Finset.sum_congr rfl hI_ge, Finset.sum_congr rfl hI_lt,
    ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp [ha.ne']

/-- Explicit `C^2` formula for `waveForceSol` with time-varying linear boundary forcing
`(1 - x / L) * g t` (`g 0 = 0`) on `[0, L] × [0, T]`. -/
theorem waveForceSol_leftLinearProfile_var {a L T : ℝ} (ha : 0 < a) (hL : 0 < L) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hg0 : g 0 = 0) {N : ℕ}
    (hN : L + a * T < 2 * ((N : ℝ) + 1) * L) {x t : ℝ} (hx : x ∈ Icc 0 L) (ht : t ∈ Icc 0 T) :
    waveForceSol a (fun ξ τ ↦ PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ * g τ)
      x t =
      (1 - x / L) * boundaryAntideriv2 T g t +
        ∑ k ∈ Finset.Icc 1 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L - x) / a) -
        ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L + x) / a) := by
  let s := PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L)
  let tMain : ℝ → ℝ := fun τ ↦ boundaryClamp T g τ * (1 - x / L) * (t - τ)
  let tGe : ℕ → ℝ → ℝ := fun k τ ↦
    boundaryClamp T g τ * max 0 (t - (2 * (k : ℝ) * L - x) / a - τ)
  let tLt : ℕ → ℝ → ℝ := fun k τ ↦
    boundaryClamp T g τ * max 0 (t - (2 * (k : ℝ) * L + x) / a - τ)
  have hcongr : EqOn (fun τ ↦ waveVelSolOp a (fun ξ ↦ s ξ * g τ) x (t - τ))
      (fun τ ↦ tMain τ + (∑ k ∈ Finset.Icc 1 N, tGe k τ) - ∑ k ∈ Finset.Icc 0 N, tLt k τ)
      (Icc 0 t) := by
    intro τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hr0 : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
    have hrN : L + a * (t - τ) < 2 * ((N : ℝ) + 1) * L := by
      have : a * (t - τ) ≤ a * T := mul_le_mul_of_nonneg_left (by linarith [hτ.1, ht.2]) ha.le
      linarith
    have hfn : (fun ξ ↦ s ξ * g τ) = g τ • s := by
      ext ξ; simp [smul_eq_mul, mul_comm]
    dsimp only
    rw [hfn, waveVelSolOp_smul, waveVelSolOp_leftLinearProfile ha hL hx hr0 hrN,
      ← boundaryClamp_eqOn_Icc (T := T) (g := g) hτT, mul_sub, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    dsimp only [tMain, tGe, tLt]
    have h1 : ∀ k ∈ Finset.Icc 1 N,
        boundaryClamp T g τ * max 0 (t - τ - (2 * (k : ℝ) * L - x) / a) =
        boundaryClamp T g τ * max 0 (t - (2 * (k : ℝ) * L - x) / a - τ) := by
      intro k _
      ring_nf
    have h2 : ∀ k ∈ Finset.Icc 0 N,
        boundaryClamp T g τ * max 0 (t - τ - (2 * (k : ℝ) * L + x) / a) =
        boundaryClamp T g τ * max 0 (t - (2 * (k : ℝ) * L + x) / a - τ) := by
      intro k _
      ring_nf
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    ring
  have hc := continuous_boundaryClamp hT.le hg
  have hic_main : IntervalIntegrable tMain volume 0 t :=
    ((hc.mul continuous_const).mul (continuous_const.sub continuous_id)).intervalIntegrable 0 t
  have hic_ge : ∀ k ∈ Finset.Icc 1 N, IntervalIntegrable (tGe k) volume 0 t := fun _ _ ↦
    (hc.mul (continuous_const.max (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  have hic_lt : ∀ k ∈ Finset.Icc 0 N, IntervalIntegrable (tLt k) volume 0 t := fun _ _ ↦
    (hc.mul (continuous_const.max (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  have hsum_ge_ic := IntervalIntegrable.sum (Finset.Icc 1 N) hic_ge
  have hsum_lt_ic := IntervalIntegrable.sum (Finset.Icc 0 N) hic_lt
  rw [waveForceSol_apply]
  change ∫ τ in (0 : ℝ)..t, waveVelSolOp a (fun ξ ↦ s ξ * g τ) x (t - τ) = _
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le ht.1])]
  have hsplit_int :
      ∫ τ in (0 : ℝ)..t,
        (tMain τ + (∑ k ∈ Finset.Icc 1 N, tGe k τ) - ∑ k ∈ Finset.Icc 0 N, tLt k τ) =
      (∫ τ in (0 : ℝ)..t, tMain τ) +
        (∑ k ∈ Finset.Icc 1 N, ∫ τ in (0 : ℝ)..t, tGe k τ) -
        (∑ k ∈ Finset.Icc 0 N, ∫ τ in (0 : ℝ)..t, tLt k τ) := by
    have hsum1 : ∀ τ, ∑ k ∈ Finset.Icc 1 N, tGe k τ = (∑ k ∈ Finset.Icc 1 N, tGe k) τ :=
      fun τ ↦ (Finset.sum_apply τ (Finset.Icc 1 N) tGe).symm
    have hsum2 : ∀ τ, ∑ k ∈ Finset.Icc 0 N, tLt k τ = (∑ k ∈ Finset.Icc 0 N, tLt k) τ :=
      fun τ ↦ (Finset.sum_apply τ (Finset.Icc 0 N) tLt).symm
    simp_rw [hsum1, hsum2]
    rw [intervalIntegral.integral_sub (hic_main.add hsum_ge_ic) hsum_lt_ic,
      intervalIntegral.integral_add hic_main hsum_ge_ic]
    simp_rw [← hsum1, ← hsum2]
    rw [intervalIntegral_finset_sum _ hic_ge, intervalIntegral_finset_sum _ hic_lt]
  rw [hsplit_int]
  have hmain_eq : ∫ τ in (0 : ℝ)..t, tMain τ = (1 - x / L) * boundaryAntideriv2 T g t := by
    have hfn : tMain = fun τ ↦ (1 - x / L) * (boundaryClamp T g τ * (t - τ)) := by
      ext τ; dsimp [tMain]; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_boundaryClamp_mul_sub hT.le hg t]
  have hge_eq : ∀ k ∈ Finset.Icc 1 N,
      ∫ τ in (0 : ℝ)..t, tGe k τ =
      boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L - x) / a) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpos : 0 < (2 * (k : ℝ) * L - x) / a := div_pos (by nlinarith [hx.2]) ha
    exact integral_boundaryClamp_mul_max_zero_sub hT.le hg hg0 ht.1 (by linarith)
  have hlt_eq : ∀ k ∈ Finset.Icc 0 N,
      ∫ τ in (0 : ℝ)..t, tLt k τ =
      boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L + x) / a) := by
    intro k _
    have hnn : 0 ≤ (2 * (k : ℝ) * L + x) / a :=
      div_nonneg (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg k)) hL.le) hx.1)
        ha.le
    exact integral_boundaryClamp_mul_max_zero_sub hT.le hg hg0 ht.1 (by linarith)
  rw [hmain_eq, Finset.sum_congr rfl hge_eq, Finset.sum_congr rfl hlt_eq]

/-- Explicit $C^2$ reflected-characteristic Duhamel solution for the time-varying boundary
forcing `(1 - x / L) * g t` (`g 0 = 0`) on `[0, L] × [0, T]`. -/
def boundaryVarSol (a L T : ℝ) (g : ℝ → ℝ) (N : ℕ) (x t : ℝ) : ℝ :=
  (1 - x / L) * boundaryAntideriv2 T g t +
    ∑ k ∈ Finset.Icc 1 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L - x) / a) -
    ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L + x) / a)

/-- Global $C^2$ regularity of `boundaryVarSol a L T g N` for continuous `g` on `[0, T]`. -/
lemma contDiff_boundaryVarSol {a L T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (N : ℕ) :
    ContDiff ℝ 2 (uncurry fun t x ↦ boundaryVarSol a L T g N x t) := by
  have hG2 : ContDiff ℝ 2 (boundaryAntideriv2 T g) := contDiff_boundaryAntideriv2 hT hg
  have h0 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (1 - p.2 / L) * boundaryAntideriv2 T g p.1) :=
    (contDiff_const.sub (contDiff_snd.div_const L)).mul (hG2.comp contDiff_fst)
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      ∑ k ∈ Finset.Icc 1 N, boundaryAntideriv2 T g (p.1 - (2 * (k : ℝ) * L - p.2) / a)) :=
    ContDiff.sum fun k _ ↦
      hG2.comp (contDiff_fst.sub ((contDiff_const.sub contDiff_snd).div_const a))
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv2 T g (p.1 - (2 * (k : ℝ) * L + p.2) / a)) :=
    ContDiff.sum fun k _ ↦
      hG2.comp (contDiff_fst.sub ((contDiff_const.add contDiff_snd).div_const a))
  exact (h0.add h1).sub h2

private lemma traveling_wave_pde {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {a σ : ℝ}
    (hσ : a ^ 2 * σ ^ 2 = 1) (c x t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ φ (r + σ * x + c)) s) t -
      a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ φ (t + σ * z + c)) y) x = 0 := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have ht1 : (fun s ↦ deriv (fun r ↦ φ (r + σ * x + c)) s) =
      fun s ↦ deriv φ (s + σ * x + c) := by
    ext s
    have hd := (hφ_diff (s + σ * x + c)).hasDerivAt.comp s
      (((hasDerivAt_id s).add_const (σ * x)).add_const c)
    exact ((hd.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have ht2 : deriv (fun s ↦ deriv (fun r ↦ φ (r + σ * x + c)) s) t =
      deriv (deriv φ) (t + σ * x + c) := by
    rw [ht1]
    have hd := (hφ'_diff (t + σ * x + c)).hasDerivAt.comp t
      (((hasDerivAt_id t).add_const (σ * x)).add_const c)
    exact ((hd.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hx1 : (fun y ↦ deriv (fun z ↦ φ (t + σ * z + c)) y) =
      fun y ↦ σ * deriv φ (t + σ * y + c) := by
    ext y
    have hlin : HasDerivAt (fun z ↦ t + σ * z + c) σ y := by
      have := (((hasDerivAt_id y).const_mul σ).const_add t).add_const c
      simpa using this
    have hd := (hφ_diff (t + σ * y + c)).hasDerivAt.comp y hlin
    exact hd.deriv.trans (mul_comm _ _)
  have hx2 : deriv (fun y ↦ deriv (fun z ↦ φ (t + σ * z + c)) y) x =
      σ ^ 2 * deriv (deriv φ) (t + σ * x + c) := by
    rw [hx1]
    have hlin : HasDerivAt (fun y ↦ t + σ * y + c) σ x := by
      have := (((hasDerivAt_id x).const_mul σ).const_add t).add_const c
      simpa using this
    have hd := ((hφ'_diff (t + σ * x + c)).hasDerivAt.comp x hlin).const_mul σ
    refine hd.deriv.trans ?_
    ring
  rw [ht2, hx2]
  calc deriv (deriv φ) (t + σ * x + c) - a ^ 2 * (σ ^ 2 * deriv (deriv φ) (t + σ * x + c))
      = (1 - a ^ 2 * σ ^ 2) * deriv (deriv φ) (t + σ * x + c) := by ring
    _ = 0 := by rw [hσ, sub_self, zero_mul]

private lemma deriv_deriv_sum_split {ι : Type*} (s₁ s₂ : Finset ι)
    {f₀ : ℝ → ℝ} {f₁ f₂ : ι → ℝ → ℝ} (hf₀ : ContDiff ℝ 2 f₀)
    (hf₁ : ∀ k ∈ s₁, ContDiff ℝ 2 (f₁ k)) (hf₂ : ∀ k ∈ s₂, ContDiff ℝ 2 (f₂ k)) (t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ f₀ r + ∑ k ∈ s₁, f₁ k r - ∑ k ∈ s₂, f₂ k r) s) t =
      deriv (deriv f₀) t + ∑ k ∈ s₁, deriv (deriv (f₁ k)) t -
        ∑ k ∈ s₂, deriv (deriv (f₂ k)) t := by
  have h1 : (fun s ↦ deriv (fun r ↦ f₀ r + ∑ k ∈ s₁, f₁ k r - ∑ k ∈ s₂, f₂ k r) s) =
      fun s ↦ deriv f₀ s + ∑ k ∈ s₁, deriv (f₁ k) s - ∑ k ∈ s₂, deriv (f₂ k) s := by
    ext s
    have hs1 := (hf₀.differentiable (by norm_num) s).hasDerivAt
    have hs2 : ∀ k ∈ s₁, HasDerivAt (f₁ k) (deriv (f₁ k) s) s :=
      fun k hk ↦ ((hf₁ k hk).differentiable (by norm_num) s).hasDerivAt
    have hs3 : ∀ k ∈ s₂, HasDerivAt (f₂ k) (deriv (f₂ k) s) s :=
      fun k hk ↦ ((hf₂ k hk).differentiable (by norm_num) s).hasDerivAt
    have htot : HasDerivAt (fun r ↦ f₀ r + ∑ k ∈ s₁, f₁ k r - ∑ k ∈ s₂, f₂ k r)
        (deriv f₀ s + ∑ k ∈ s₁, deriv (f₁ k) s - ∑ k ∈ s₂, deriv (f₂ k) s) s :=
      ((hs1.fun_add (HasDerivAt.sum hs2)).fun_sub (HasDerivAt.sum hs3)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
    exact htot.deriv
  rw [h1]
  have hd1 := (hf₀.differentiable_deriv_two t).hasDerivAt
  have hd2 : ∀ k ∈ s₁, HasDerivAt (deriv (f₁ k)) (deriv (deriv (f₁ k)) t) t :=
    fun k hk ↦ ((hf₁ k hk).differentiable_deriv_two t).hasDerivAt
  have hd3 : ∀ k ∈ s₂, HasDerivAt (deriv (f₂ k)) (deriv (deriv (f₂ k)) t) t :=
    fun k hk ↦ ((hf₂ k hk).differentiable_deriv_two t).hasDerivAt
  have htot2 : HasDerivAt
      (fun s ↦ deriv f₀ s + ∑ k ∈ s₁, deriv (f₁ k) s - ∑ k ∈ s₂, deriv (f₂ k) s)
      (deriv (deriv f₀) t + ∑ k ∈ s₁, deriv (deriv (f₁ k)) t -
        ∑ k ∈ s₂, deriv (deriv (f₂ k)) t) t :=
    ((hd1.fun_add (HasDerivAt.sum hd2)).fun_sub (HasDerivAt.sum hd3)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
  exact htot2.deriv

/-- `boundaryVarSol` satisfies the wave PDE with forcing `(1 - x / L) * g t` on
`(0, L) × (0, T)`. -/
theorem boundaryVarSol_pde {a L T : ℝ} (ha : a ≠ 0) (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (N : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ deriv (fun r ↦ boundaryVarSol a L T g N x r) s) t -
      a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ boundaryVarSol a L T g N z t) y) x =
      (1 - x / L) * g t := by
  have hG2 := contDiff_boundaryAntideriv2 hT.le hg
  have hG2_diff : Differentiable ℝ (boundaryAntideriv2 T g) := hG2.differentiable (by norm_num)
  have hG1_eq : deriv (boundaryAntideriv2 T g) = boundaryAntideriv1 T g :=
    funext fun s ↦ (hasDerivAt_boundaryAntideriv2 hT.le hg s).deriv
  have hG2''_eq : deriv (deriv (boundaryAntideriv2 T g)) t = g t := by
    rw [hG1_eq, (hasDerivAt_boundaryAntideriv1 hT.le hg t).deriv]
    exact boundaryClamp_eqOn_Icc (Ioo_subset_Icc_self ht)
  let G₂ := boundaryAntideriv2 T g
  have hcd_main : ContDiff ℝ 2 (uncurry fun s y ↦ (1 - y / L) * G₂ s) :=
    (contDiff_const.sub (contDiff_snd.div_const L)).mul (hG2.comp contDiff_fst)
  have hcd_ge : ∀ k ∈ Finset.Icc 1 N,
      ContDiff ℝ 2 (uncurry fun s y ↦ G₂ (s - (2 * (k : ℝ) * L - y) / a)) := fun k _ ↦
    hG2.comp (contDiff_fst.sub ((contDiff_const.sub contDiff_snd).div_const a))
  have hcd_lt : ∀ k ∈ Finset.Icc 0 N,
      ContDiff ℝ 2 (uncurry fun s y ↦ G₂ (s - (2 * (k : ℝ) * L + y) / a)) := fun k _ ↦
    hG2.comp (contDiff_fst.sub ((contDiff_const.add contDiff_snd).div_const a))
  let u₀ : ℝ → ℝ → ℝ := fun s y ↦ (1 - y / L) * G₂ s
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun k s y ↦ G₂ (s - (2 * (k : ℝ) * L - y) / a)
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun k s y ↦ G₂ (s - (2 * (k : ℝ) * L + y) / a)
  have hdt_split : deriv (fun s ↦ deriv (fun r ↦ boundaryVarSol a L T g N x r) s) t =
      deriv (fun s ↦ deriv (fun r ↦ u₀ r x) s) t +
        (∑ k ∈ Finset.Icc 1 N, deriv (fun s ↦ deriv (fun r ↦ u₁ k r x) s) t) -
        ∑ k ∈ Finset.Icc 0 N, deriv (fun s ↦ deriv (fun r ↦ u₂ k r x) s) t := by
    have hbv : (fun r ↦ boundaryVarSol a L T g N x r) =
        fun r ↦ u₀ r x + ∑ k ∈ Finset.Icc 1 N, u₁ k r x - ∑ k ∈ Finset.Icc 0 N, u₂ k r x := rfl
    rw [hbv]
    exact deriv_deriv_sum_split (Finset.Icc 1 N) (Finset.Icc 0 N)
      (hcd_main.comp (contDiff_id.prodMk contDiff_const))
      (fun k hk ↦ (hcd_ge k hk).comp (contDiff_id.prodMk contDiff_const))
      (fun k hk ↦ (hcd_lt k hk).comp (contDiff_id.prodMk contDiff_const)) t
  have hdx_split : deriv (fun y ↦ deriv (fun z ↦ boundaryVarSol a L T g N z t) y) x =
      deriv (fun y ↦ deriv (fun z ↦ u₀ t z) y) x +
        (∑ k ∈ Finset.Icc 1 N, deriv (fun y ↦ deriv (fun z ↦ u₁ k t z) y) x) -
        ∑ k ∈ Finset.Icc 0 N, deriv (fun y ↦ deriv (fun z ↦ u₂ k t z) y) x := by
    have hbv : (fun z ↦ boundaryVarSol a L T g N z t) =
        fun z ↦ u₀ t z + ∑ k ∈ Finset.Icc 1 N, u₁ k t z - ∑ k ∈ Finset.Icc 0 N, u₂ k t z := rfl
    rw [hbv]
    exact deriv_deriv_sum_split (Finset.Icc 1 N) (Finset.Icc 0 N)
      (hcd_main.comp (contDiff_const.prodMk contDiff_id))
      (fun k hk ↦ (hcd_ge k hk).comp (contDiff_const.prodMk contDiff_id))
      (fun k hk ↦ (hcd_lt k hk).comp (contDiff_const.prodMk contDiff_id)) x
  have hu0_t : deriv (fun s ↦ deriv (fun r ↦ u₀ r x) s) t = (1 - x / L) * g t := by
    have h1 : (fun r ↦ u₀ r x) = fun r ↦ (1 - x / L) * G₂ r := rfl
    have h2 : (fun s ↦ deriv (fun r ↦ (1 - x / L) * G₂ r) s) =
        fun s ↦ (1 - x / L) * deriv G₂ s :=
      funext fun s ↦ deriv_const_mul (1 - x / L) (hG2_diff s)
    rw [h1, h2, deriv_const_mul _ (hG2.differentiable_deriv_two t), hG2''_eq]
  have hu0_x : deriv (fun y ↦ deriv (fun z ↦ u₀ t z) y) x = 0 := by
    have h1 : (fun y ↦ deriv (fun z ↦ u₀ t z) y) = fun _ ↦ -(G₂ t / L) := by
      ext y
      have hlin : HasDerivAt (fun z ↦ 1 - z / L) (-L⁻¹) y := by
        simpa using ((hasDerivAt_id y).div_const L).const_sub 1
      exact ((hlin.mul_const (G₂ t)).congr_deriv (by ring)).deriv
    rw [h1]
    simp
  have hu1_wave : ∀ k ∈ Finset.Icc 1 N,
      deriv (fun s ↦ deriv (fun r ↦ u₁ k r x) s) t -
        a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₁ k t z) y) x = 0 := by
    intro k _
    have harg : ∀ s y, u₁ k s y = G₂ (s + a⁻¹ * y + (-(2 * (k : ℝ) * L / a))) := fun s y ↦ by
      dsimp only [u₁]; congr 1; ring
    simp_rw [harg]
    refine traveling_wave_pde hG2 ?_ _ x t
    field_simp [ha]
  have hu2_wave : ∀ k ∈ Finset.Icc 0 N,
      deriv (fun s ↦ deriv (fun r ↦ u₂ k r x) s) t -
        a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₂ k t z) y) x = 0 := by
    intro k _
    have harg : ∀ s y, u₂ k s y = G₂ (s + (-a⁻¹) * y + (-(2 * (k : ℝ) * L / a))) := fun s y ↦ by
      dsimp only [u₂]; congr 1; ring
    simp_rw [harg]
    refine traveling_wave_pde hG2 ?_ _ x t
    field_simp [ha]
  have hmul1 : a ^ 2 * (0 + ∑ k ∈ Finset.Icc 1 N, deriv (fun y ↦ deriv (fun z ↦ u₁ k t z) y) x -
      ∑ k ∈ Finset.Icc 0 N, deriv (fun y ↦ deriv (fun z ↦ u₂ k t z) y) x) =
      (∑ k ∈ Finset.Icc 1 N, a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₁ k t z) y) x) -
      ∑ k ∈ Finset.Icc 0 N, a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₂ k t z) y) x := by
    rw [zero_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
  rw [hdt_split, hdx_split, hu0_t, hu0_x, hmul1]
  have hcomb :
      ((1 - x / L) * g t + ∑ k ∈ Finset.Icc 1 N, deriv (fun s ↦ deriv (fun r ↦ u₁ k r x) s) t -
        ∑ k ∈ Finset.Icc 0 N, deriv (fun s ↦ deriv (fun r ↦ u₂ k r x) s) t) -
      ((∑ k ∈ Finset.Icc 1 N, a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₁ k t z) y) x) -
        ∑ k ∈ Finset.Icc 0 N, a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₂ k t z) y) x) =
      (1 - x / L) * g t +
        (∑ k ∈ Finset.Icc 1 N, (deriv (fun s ↦ deriv (fun r ↦ u₁ k r x) s) t -
          a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₁ k t z) y) x)) -
        (∑ k ∈ Finset.Icc 0 N, (deriv (fun s ↦ deriv (fun r ↦ u₂ k r x) s) t -
          a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u₂ k t z) y) x)) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hcomb, Finset.sum_eq_zero hu1_wave, Finset.sum_eq_zero hu2_wave]
  ring

/-- Homogeneous left-endpoint Dirichlet condition `boundaryVarSol a L T g N 0 t = 0`. -/
theorem boundaryVarSol_zero (a L T : ℝ) (g : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    boundaryVarSol a L T g N 0 t = 0 := by
  unfold boundaryVarSol
  have h1 : (1 - (0 : ℝ) / L) * boundaryAntideriv2 T g t = boundaryAntideriv2 T g t := by simp
  have hsplit : ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L + 0) / a) =
      boundaryAntideriv2 T g t +
        ∑ k ∈ Finset.Icc 1 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L - 0) / a) := by
    have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_div, sub_zero]
  rw [h1, hsplit]
  ring

/-- Homogeneous right-endpoint Dirichlet condition `boundaryVarSol a L T g N L t = 0`. -/
theorem boundaryVarSol_length {a L T : ℝ} (ha : 0 < a) (hL : 0 < L) (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) {N : ℕ} (hN : L + a * T < 2 * ((N : ℝ) + 1) * L) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    boundaryVarSol a L T g N L t = 0 := by
  unfold boundaryVarSol
  have h1 : (1 - L / L) * boundaryAntideriv2 T g t = 0 := by simp [hL.ne']
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hlast : boundaryAntideriv2 T g (t - L / a) = 0 := by
      refine boundaryAntideriv2_of_nonpos hT hg0 ?_
      simp only [Nat.cast_zero, zero_add, mul_one] at hN
      have hdiv : T < L / a := (lt_div_iff₀' ha).mpr (by linarith)
      linarith [ht.2]
    simp [h1, hlast]
  · have hshift :
        ∑ k ∈ Finset.Icc 1 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L - L) / a) =
        ∑ k ∈ Finset.Icc 0 (N - 1), boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L + L) / a) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hk₁ _ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by simp⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          congr 2; rw [Nat.cast_pred hk.1]; ring)
    have hsplit :
        ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L + L) / a) =
        (∑ k ∈ Finset.Icc 0 (N - 1), boundaryAntideriv2 T g (t - (2 * (k : ℝ) * L + L) / a)) +
          boundaryAntideriv2 T g (t - (2 * (N : ℝ) * L + L) / a) := by
      have hIcc : Finset.Icc 0 N = insert N (Finset.Icc 0 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hN_not : N ∉ Finset.Icc 0 (N - 1) := by
        simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
      rw [hIcc, Finset.sum_insert hN_not, add_comm]
    have hlast : boundaryAntideriv2 T g (t - (2 * (N : ℝ) * L + L) / a) = 0 := by
      refine boundaryAntideriv2_of_nonpos hT hg0 ?_
      have hdiv : T < (2 * (N : ℝ) * L + L) / a := (lt_div_iff₀' ha).mpr (by linarith)
      linarith [ht.2]
    rw [h1, zero_add, hshift, hsplit, hlast, add_zero, sub_self]

/-- Zero initial position `boundaryVarSol a L T g N x 0 = 0` on `[0, L]`. -/
theorem boundaryVarSol_time_zero {a L T : ℝ} (ha : 0 < a) (hL : 0 < L) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg0 : g 0 = 0) (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    boundaryVarSol a L T g N x 0 = 0 := by
  unfold boundaryVarSol
  have h0 : boundaryAntideriv2 T g 0 = 0 := boundaryAntideriv2_of_nonpos hT hg0 le_rfl
  have h1 : ∀ k ∈ Finset.Icc 1 N,
      boundaryAntideriv2 T g (0 - (2 * (k : ℝ) * L - x) / a) = 0 := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    refine boundaryAntideriv2_of_nonpos hT hg0 ?_
    have : 0 ≤ (2 * (k : ℝ) * L - x) / a := div_nonneg (by nlinarith [hx.2]) ha.le
    linarith
  have h2 : ∀ k ∈ Finset.Icc 0 N,
      boundaryAntideriv2 T g (0 - (2 * (k : ℝ) * L + x) / a) = 0 := by
    intro k _
    refine boundaryAntideriv2_of_nonpos hT hg0 ?_
    have : 0 ≤ (2 * (k : ℝ) * L + x) / a :=
      div_nonneg (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg k)) hL.le) hx.1)
        ha.le
    linarith
  rw [h0, mul_zero, zero_add, Finset.sum_eq_zero h1, Finset.sum_eq_zero h2, sub_self]

/-- Zero initial velocity `Wave1D.timeDerivWithin` for `boundaryVarSol` at `t = 0`. -/
theorem boundaryVarSol_deriv_time_zero {a L T : ℝ} (ha : 0 < a) (hL : 0 < L) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hg0 : g 0 = 0) (N : ℕ) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ boundaryVarSol a L T g N y s) 0 x = 0 := by
  have hd_G2 : ∀ s, HasDerivAt (boundaryAntideriv2 T g) (boundaryAntideriv1 T g s) s :=
    hasDerivAt_boundaryAntideriv2 hT.le hg
  have hd_shift : ∀ c : ℝ, HasDerivAt (fun s ↦ boundaryAntideriv2 T g (s - c))
      (boundaryAntideriv1 T g (0 - c)) 0 := fun c ↦
    (((hd_G2 (0 - c)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).sub_const c)).congr_deriv
      (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd0 : HasDerivAt (fun s ↦ (1 - x / L) * boundaryAntideriv2 T g s)
      ((1 - x / L) * boundaryAntideriv1 T g 0) 0 :=
    (hd_G2 0).const_mul (1 - x / L)
  have hd1 : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.Icc 1 N, boundaryAntideriv2 T g (s - (2 * (k : ℝ) * L - x) / a))
      (∑ k ∈ Finset.Icc 1 N, boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L - x) / a)) 0 :=
    (HasDerivAt.sum (u := Finset.Icc 1 N)
      (A := fun k s ↦ boundaryAntideriv2 T g (s - (2 * (k : ℝ) * L - x) / a))
      (A' := fun k ↦ boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L - x) / a))
      fun k _ ↦ hd_shift _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
  have hd2 : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv2 T g (s - (2 * (k : ℝ) * L + x) / a))
      (∑ k ∈ Finset.Icc 0 N, boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L + x) / a)) 0 :=
    (HasDerivAt.sum (u := Finset.Icc 0 N)
      (A := fun k s ↦ boundaryAntideriv2 T g (s - (2 * (k : ℝ) * L + x) / a))
      (A' := fun k ↦ boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L + x) / a))
      fun k _ ↦ hd_shift _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
  have hsum : HasDerivAt (fun s ↦ boundaryVarSol a L T g N x s)
      ((1 - x / L) * boundaryAntideriv1 T g 0 +
        (∑ k ∈ Finset.Icc 1 N, boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L - x) / a)) -
        ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L + x) / a)) 0 :=
    (hd0.fun_add hd1).fun_sub hd2
  have hval :
      (1 - x / L) * boundaryAntideriv1 T g 0 +
        (∑ k ∈ Finset.Icc 1 N, boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L - x) / a)) -
        ∑ k ∈ Finset.Icc 0 N, boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L + x) / a) = 0 := by
    have h0 := boundaryAntideriv1_of_nonpos hT.le hg0 le_rfl
    have h1_sum : ∀ k ∈ Finset.Icc 1 N,
        boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L - x) / a) = 0 := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      refine boundaryAntideriv1_of_nonpos hT.le hg0 ?_
      have : 0 ≤ (2 * (k : ℝ) * L - x) / a := div_nonneg (by nlinarith [hx.2]) ha.le
      linarith
    have h2_sum : ∀ k ∈ Finset.Icc 0 N,
        boundaryAntideriv1 T g (0 - (2 * (k : ℝ) * L + x) / a) = 0 := by
      intro k _
      refine boundaryAntideriv1_of_nonpos hT.le hg0 ?_
      have : 0 ≤ (2 * (k : ℝ) * L + x) / a :=
        div_nonneg (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg k)) hL.le) hx.1)
          ha.le
      linarith
    rw [h0, mul_zero, zero_add, Finset.sum_eq_zero h1_sum, Finset.sum_eq_zero h2_sum, sub_self]
  rw [hval] at hsum
  rw [Wave1D.timeDerivWithin_def]
  exact hsum.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩)

/-- `waveCauchySol` for zero initial data and time-varying linear boundary forcing
`(1 - x / L) * g t` (`g 0 = 0`) equals `boundaryVarSol` on `[0, L] × [0, T]`. -/
theorem waveCauchySol_left_var_eq {a L T : ℝ} (ha : 0 < a) (hL : 0 < L) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hg0 : g 0 = 0) {N : ℕ}
    (hN : L + a * T < 2 * ((N : ℝ) + 1) * L) {x t : ℝ} (hx : x ∈ Icc 0 L) (ht : t ∈ Icc 0 T) :
    waveCauchySol a
      (PeriodicExtension.oddPeriodicExtend L 0)
      (PeriodicExtension.oddPeriodicExtend L 0)
      (fun ξ τ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ leftLinearProfile L y * g τ) ξ)
      x t = boundaryVarSol a L T g N x t := by
  have h0_ext : PeriodicExtension.oddPeriodicExtend L (0 : ℝ → ℝ) = 0 := by
    ext ξ
    simp [PeriodicExtension.oddPeriodicExtend_apply,
      PeriodicExtension.hermitePeriodicExtension_apply, PeriodicExtension.periodicExtend_apply,
      PeriodicExtension.glueTwo_apply]
  have hf_ext : ∀ ξ τ, PeriodicExtension.oddPeriodicExtend L
      (fun y ↦ leftLinearProfile L y * g τ) ξ =
      PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ * g τ := by
    intro ξ τ
    have hfn : (fun y ↦ leftLinearProfile L y * g τ) = g τ • leftLinearProfile L := by
      ext y; simp [smul_eq_mul, mul_comm]
    rw [hfn, PeriodicExtension.oddPeriodicExtend_smul, smul_eq_mul, mul_comm]
  simp only [waveCauchySol_apply, h0_ext]
  have hpos0 : wavePosSol a (0 : ℝ → ℝ) x t = 0 := by simp [wavePosSol_apply]
  have hvel0 : waveVelSolOp a (0 : ℝ → ℝ) x t = 0 := by simp [waveVelSolOp_apply]
  have hforce_congr :
      waveForceSol a (fun ξ τ ↦ PeriodicExtension.oddPeriodicExtend L
        (fun y ↦ leftLinearProfile L y * g τ) ξ) x t =
      waveForceSol a (fun ξ τ ↦
        PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) ξ * g τ) x t := by
    simp only [hf_ext]
  rw [hpos0, hvel0, zero_add, zero_add, hforce_congr]
  exact waveForceSol_leftLinearProfile_var ha hL hT hg hg0 hN hx ht

end Papers.arxiv_2405_17527

end

end
