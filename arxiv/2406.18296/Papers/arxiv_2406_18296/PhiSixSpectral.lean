module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Sławińska, "Kink-kink solutions
   in BPS impurity models", arXiv:2406.18296 (v1), https://arxiv.org/abs/2406.18296. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2406_18296.BpsFramework
public import Papers.arxiv_2406_18296.PhiSix
public import Papers.arxiv_2406_18296.SchrodingerShooting
public import Papers.arxiv_2406_18296.SturmSpectral

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# $\phi^6$ Spectral Analysis: Effective Potential, Zero Mode, $a = 0$, and Large-$a$ Growth

Formalizes the linearized spectral analysis of Katarzyna Sławińska,
*"Kink-kink solutions in BPS impurity models"* (`arXiv:2406.18296v1`), under standard Lean axioms:
1. Effective Schrödinger potential `phi6EffectivePotential` / `phi6EffectivePotentialReg`,
   asymptotic mass threshold `4`, inner plateau limit `1`, and zero mode `phi6ZeroMode`.
2. Exact Pöschl–Teller $\lambda = 3$ reduction at $a = 0$
   (`phi6EffectivePotentialReg_zero_param`), even bound states
   (`isSchrodingerEigenmode_phi6PT_neg5`, `isSchrodingerEigenmode_phi6PT_three`), and
   infinite-energy obstruction for even perturbations (`phi6_even_mode_infinite_energy`).
3. Odd threshold mode `phi6ThresholdMode` at $\omega^2 = 4$, uniqueness of the odd zero mode
   below threshold (`phi6_a_zero_only_odd_zeroMode`), and unbounded growth of odd `L²` bound states
   below threshold `4` as $a \to \infty$ (`phi6_exists_many_odd_eigenmodes_of_large`).
-/

public section

namespace Papers.arxiv_2406_18296

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Effective Potential & Zero Mode -/

/-- Effective Schrödinger potential `V_eff(x; a)` before cancelling the origin singularity. -/
noncomputable def phi6EffectivePotential (a x : ℝ) : ℝ :=
  -(1 / Real.sinh x ^ 2) * (1 - 3 * (Real.sinh x ^ 2 / (a + Real.cosh x ^ 2))) +
    Real.coth x ^ 2 * (1 - 12 * Real.sinh x ^ 2 / (a + Real.cosh x ^ 2) +
      15 * Real.sinh x ^ 4 / (a + Real.cosh x ^ 2) ^ 2)

/-- Definitional formula for `phi6EffectivePotential`. -/
theorem phi6EffectivePotential_def (a : ℝ) : phi6EffectivePotential a = fun x ↦
    -(1 / Real.sinh x ^ 2) * (1 - 3 * (Real.sinh x ^ 2 / (a + Real.cosh x ^ 2))) +
      Real.coth x ^ 2 * (1 - 12 * Real.sinh x ^ 2 / (a + Real.cosh x ^ 2) +
        15 * Real.sinh x ^ 4 / (a + Real.cosh x ^ 2) ^ 2) := by rfl

/-- Pointwise evaluation of `phi6EffectivePotential`. -/
@[simp] theorem phi6EffectivePotential_apply (a x : ℝ) : phi6EffectivePotential a x =
    -(1 / Real.sinh x ^ 2) * (1 - 3 * (Real.sinh x ^ 2 / (a + Real.cosh x ^ 2))) +
      Real.coth x ^ 2 * (1 - 12 * Real.sinh x ^ 2 / (a + Real.cosh x ^ 2) +
        15 * Real.sinh x ^ 4 / (a + Real.cosh x ^ 2) ^ 2) := by rfl

/-- Smooth regularized effective potential `V_eff(x; a)` across all `x ∈ ℝ` (`-1 < a`). -/
noncomputable def phi6EffectivePotentialReg (a x : ℝ) : ℝ :=
  1 - (9 + 12 * Real.sinh x ^ 2) / (a + Real.cosh x ^ 2) +
    15 * Real.sinh x ^ 2 * Real.cosh x ^ 2 / (a + Real.cosh x ^ 2) ^ 2

/-- Definitional formula for `phi6EffectivePotentialReg`. -/
theorem phi6EffectivePotentialReg_def (a : ℝ) : phi6EffectivePotentialReg a = fun x ↦
    1 - (9 + 12 * Real.sinh x ^ 2) / (a + Real.cosh x ^ 2) +
      15 * Real.sinh x ^ 2 * Real.cosh x ^ 2 / (a + Real.cosh x ^ 2) ^ 2 := by rfl

/-- Pointwise evaluation of `phi6EffectivePotentialReg`. -/
@[simp] theorem phi6EffectivePotentialReg_apply (a x : ℝ) : phi6EffectivePotentialReg a x =
    1 - (9 + 12 * Real.sinh x ^ 2) / (a + Real.cosh x ^ 2) +
      15 * Real.sinh x ^ 2 * Real.cosh x ^ 2 / (a + Real.cosh x ^ 2) ^ 2 := by rfl

private lemma hasDerivAt_phi6Superpotential (φ : ℝ) :
    HasDerivAt phi6Superpotential (1 - 3 * φ ^ 2) φ := by
  rw [phi6Superpotential_def]
  exact ((hasDerivAt_id' φ).fun_mul
    ((hasDerivAt_const φ 1).fun_sub ((hasDerivAt_id' φ).fun_pow 2))).congr_deriv (by ring)

/-- Away from `x = 0`, `bpsLinearPotential`, `phi6EffectivePotential`, and
`phi6EffectivePotentialReg` all coincide (`-1 < a`). -/
theorem bpsLinearPotential_phi6Solution {a x : ℝ} (ha : -1 < a) (hx : x ≠ 0) :
    bpsLinearPotential phi6Superpotential singularImpurity (phi6Solution a) x =
        phi6EffectivePotential a x ∧
      phi6EffectivePotential a x = phi6EffectivePotentialReg a x := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hpos := add_cosh_sq_pos ha x
  have hdW1 : deriv phi6Superpotential (phi6Solution a x) = 1 - 3 * phi6Solution a x ^ 2 :=
    (hasDerivAt_phi6Superpotential _).deriv
  have hdW2 : deriv (deriv phi6Superpotential) (phi6Solution a x) = -6 * phi6Solution a x := by
    rw [show deriv phi6Superpotential = fun u ↦ 1 - 3 * u ^ 2 from
      funext fun u ↦ (hasDerivAt_phi6Superpotential u).deriv]
    exact (((hasDerivAt_const _ (1 : ℝ)).fun_sub
      (((hasDerivAt_id' _).fun_pow 2).const_mul 3)).congr_deriv (by ring)).deriv
  have hlin : bpsLinearPotential phi6Superpotential singularImpurity (phi6Solution a) x =
      phi6EffectivePotential a x := by
    rw [bpsLinearPotential_eq (contDiff_phi6Superpotential (n := 2)).contDiffAt,
      singularImpurity_def, Real.deriv_coth hx, hdW1, hdW2, phi6Superpotential_apply,
      phi6Solution_apply, phi6EffectivePotential_apply]
    have hsq : Real.sqrt (a + Real.cosh x ^ 2) ^ 2 = a + Real.cosh x ^ 2 := Real.sq_sqrt hpos.le
    rw [div_pow, hsq]
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    rw [hsq]; ring
  refine ⟨hlin, ?_⟩
  rw [phi6EffectivePotential_apply, phi6EffectivePotentialReg_apply, Real.coth_def]
  field_simp [hsh, hpos.ne']
  rw [show Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq x]]
  ring

/-- Smoothness of `phi6EffectivePotentialReg a` on `ℝ` for `-1 < a`. -/
theorem contDiff_phi6EffectivePotentialReg {n : ℕ∞ω} {a : ℝ} (ha : -1 < a) :
    ContDiff ℝ n (phi6EffectivePotentialReg a) := by
  rw [phi6EffectivePotentialReg_def]
  have hden : ContDiff ℝ n (fun x ↦ a + Real.cosh x ^ 2) :=
    contDiff_const.add (Real.contDiff_cosh.pow 2)
  have hne : ∀ x, a + Real.cosh x ^ 2 ≠ 0 := fun x ↦ (add_cosh_sq_pos ha x).ne'
  refine (contDiff_const.sub ((contDiff_const.add
    (contDiff_const.mul (Real.contDiff_sinh.pow 2))).div hden hne)).add
    (((contDiff_const.mul (Real.contDiff_sinh.pow 2)).mul (Real.contDiff_cosh.pow 2)).div
      (hden.pow 2) fun x ↦ pow_ne_zero 2 (hne x))

/-- Even symmetry of `phi6EffectivePotentialReg a`. -/
theorem phi6EffectivePotentialReg_even (a x : ℝ) :
    phi6EffectivePotentialReg a (-x) = phi6EffectivePotentialReg a x := by
  simp [phi6EffectivePotentialReg_apply]

/-- Asymptotic mass threshold `phi6EffectivePotentialReg a x → 4` as `x → +∞`. -/
theorem tendsto_phi6EffectivePotentialReg_atTop (a : ℝ) :
    Tendsto (phi6EffectivePotentialReg a) atTop (𝓝 4) := by
  have hch_sq : Tendsto (fun x ↦ Real.cosh x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_cosh_atTop
  have hinv2 : Tendsto (fun x ↦ 1 / Real.cosh x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hch_sq
  have ha2 : Tendsto (fun x ↦ a / Real.cosh x ^ 2) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using hinv2.const_mul a
  have h9 : Tendsto (fun x ↦ 9 / Real.cosh x ^ 2) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using hinv2.const_mul 9
  have hden : Tendsto (fun x ↦ a / Real.cosh x ^ 2 + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using ha2.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hth : Tendsto (fun x ↦ Real.tanh x ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using Real.tendsto_tanh_atTop.pow 2
  have h1 : Tendsto (fun x ↦ (9 / Real.cosh x ^ 2 + 12 * Real.tanh x ^ 2) /
      (a / Real.cosh x ^ 2 + 1)) atTop (𝓝 ((0 + 12 * 1) / 1)) :=
    (h9.add (hth.const_mul 12)).div hden one_ne_zero
  have h2 : Tendsto (fun x ↦ 15 * Real.tanh x ^ 2 / (a / Real.cosh x ^ 2 + 1) ^ 2)
      atTop (𝓝 (15 * 1 / 1 ^ 2)) :=
    (hth.const_mul 15).div (hden.pow 2) (by norm_num)
  have hlim : Tendsto (fun x ↦
      1 - (9 / Real.cosh x ^ 2 + 12 * Real.tanh x ^ 2) / (a / Real.cosh x ^ 2 + 1) +
        15 * Real.tanh x ^ 2 / (a / Real.cosh x ^ 2 + 1) ^ 2) atTop (𝓝 4) := by
    simpa only [mul_one, zero_add, one_pow, div_one, show (1 - 12 + 15 : ℝ) = 4 by norm_num] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2
  refine hlim.congr' (eventually_atTop.mpr ⟨0, fun x _ ↦ ?_⟩)
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [phi6EffectivePotentialReg_apply, Real.tanh_eq_sinh_div_cosh]; field_simp [hch]

/-- Inner potential plateau (`main.tex:263`): for fixed `x`,
`phi6EffectivePotentialReg a x → 1` as `a → +∞`. -/
theorem tendsto_phi6EffectivePotentialReg_atTop_param (x : ℝ) :
    Tendsto (fun a ↦ phi6EffectivePotentialReg a x) atTop (𝓝 1) := by
  have hden : Tendsto (fun a : ℝ ↦ a + Real.cosh x ^ 2) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun a ↦ (9 + 12 * Real.sinh x ^ 2) / (a + Real.cosh x ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h2 : Tendsto (fun a ↦
      15 * Real.sinh x ^ 2 * Real.cosh x ^ 2 / (a + Real.cosh x ^ 2) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hden)
  simpa only [phi6EffectivePotentialReg_apply, sub_zero, add_zero] using
    (tendsto_const_nhds.sub h1).add h2

/-- Boundedness of `phi6EffectivePotentialReg a` on `ℝ` (`-1 < a`). -/
theorem bdd_phi6EffectivePotentialReg {a : ℝ} (ha : -1 < a) :
    ∃ M, ∀ x, |phi6EffectivePotentialReg a x| ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_phi6EffectivePotentialReg_atTop a) (Metric.ball_mem_nhds 4 zero_lt_one))
  let R₀ := max 0 R
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_phi6EffectivePotentialReg (n := 0) ha).continuous.continuousOn) (s := Icc (-R₀) R₀)
  refine ⟨max M₀ 5, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ R₀
  · exact (Real.norm_eq_abs _ ▸ hM₀ x (abs_le.mp hx)).trans (le_max_left _ _)
  · have hge : R ≤ |x| := le_trans (le_max_right 0 R) (not_le.mp hx).le
    have hball := hR |x| hge
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    have heq : phi6EffectivePotentialReg a x = phi6EffectivePotentialReg a |x| := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_nonpos hx0, phi6EffectivePotentialReg_even]
    rw [heq]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _)

/-- Zero mode $\eta_0(x; a) = \partial_a \Phi(x; a)$. -/
noncomputable def phi6ZeroMode (a x : ℝ) : ℝ :=
  -(1 / 2) * Real.sinh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))

/-- Definitional formula for `phi6ZeroMode`. -/
theorem phi6ZeroMode_def (a : ℝ) : phi6ZeroMode a = fun x ↦
    -(1 / 2) * Real.sinh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2)) := by rfl

/-- Pointwise evaluation of `phi6ZeroMode`. -/
@[simp] theorem phi6ZeroMode_apply (a x : ℝ) : phi6ZeroMode a x =
    -(1 / 2) * Real.sinh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2)) := by rfl

/-- Power-law form of `phi6ZeroMode` for `-1 < a`. -/
theorem phi6ZeroMode_eq_rpow {a : ℝ} (ha : -1 < a) (x : ℝ) :
    phi6ZeroMode a x = -(1 / 2) * Real.sinh x / (a + Real.cosh x ^ 2) ^ (3 / 2 : ℝ) := by
  have hpos := add_cosh_sq_pos ha x
  rw [phi6ZeroMode_apply, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Modulus derivative `∂_a Φ(x; a) = phi6ZeroMode a x` (`-1 < a`). -/
theorem hasDerivAt_param_phi6Solution {a : ℝ} (ha : -1 < a) (x : ℝ) :
    HasDerivAt (fun b ↦ phi6Solution b x) (phi6ZeroMode a x) a := by
  have hpos := add_cosh_sq_pos ha x
  have hden : HasDerivAt (fun b ↦ b + Real.cosh x ^ 2) 1 a := (hasDerivAt_id' a).add_const _
  have hsq : HasDerivAt (fun b ↦ Real.sqrt (b + Real.cosh x ^ 2))
      (1 / (2 * Real.sqrt (a + Real.cosh x ^ 2))) a := by
    simpa using hden.sqrt hpos.ne'
  refine (((hasDerivAt_const a (Real.sinh x)).fun_div hsq
    (Real.sqrt_pos.mpr hpos).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ phi6Solution_apply b x)).congr_deriv ?_
  rw [phi6ZeroMode_apply, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; ring

/-- At `x = 0`, `phi6ZeroMode a 0 = 0`. -/
theorem phi6ZeroMode_zero (a : ℝ) : phi6ZeroMode a 0 = 0 := by
  simp [phi6ZeroMode_apply]

/-- Odd symmetry of `phi6ZeroMode a`. -/
theorem phi6ZeroMode_neg (a x : ℝ) : phi6ZeroMode a (-x) = -phi6ZeroMode a x := by
  simp [phi6ZeroMode_apply, neg_div]

/-- At `a = 0`, `phi6ZeroMode 0` reduces to `-(1 / 2) * sinh x / cosh^3 x`. -/
theorem phi6ZeroMode_zero_param (x : ℝ) :
    phi6ZeroMode 0 x = -(1 / 2) * Real.sinh x / Real.cosh x ^ 3 := by
  rw [phi6ZeroMode_apply, zero_add, Real.sqrt_sq (Real.cosh_pos x).le]
  ring

/-- Nonvanishing characterization `phi6ZeroMode a x ≠ 0 ↔ x ≠ 0` for `-1 < a`. -/
theorem phi6ZeroMode_ne_zero_iff {a : ℝ} (ha : -1 < a) (x : ℝ) :
    phi6ZeroMode a x ≠ 0 ↔ x ≠ 0 := by
  have hpos := add_cosh_sq_pos ha x
  rw [phi6ZeroMode_apply, div_ne_zero_iff]
  refine ⟨fun h hx ↦ by subst hx; simp at h, fun hx ↦ ⟨?_, ?_⟩⟩
  · exact mul_ne_zero (by norm_num) (Real.sinh_ne_zero.mpr hx)
  · exact mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne'

/-- Smoothness of `phi6ZeroMode a` on `ℝ` for `-1 < a`. -/
theorem contDiff_phi6ZeroMode {n : ℕ∞ω} {a : ℝ} (ha : -1 < a) :
    ContDiff ℝ n (phi6ZeroMode a) := by
  rw [phi6ZeroMode_def]
  have hden : ContDiff ℝ n (fun x ↦ a + Real.cosh x ^ 2) :=
    contDiff_const.add (Real.contDiff_cosh.pow 2)
  have hne : ∀ x, a + Real.cosh x ^ 2 ≠ 0 := fun x ↦ (add_cosh_sq_pos ha x).ne'
  exact (contDiff_const.mul Real.contDiff_sinh).div (hden.mul (hden.sqrt hne))
    fun x ↦ mul_ne_zero (hne x) (Real.sqrt_pos.mpr (add_cosh_sq_pos ha x)).ne'

/-- Value of `deriv (phi6ZeroMode a) 0` for `-1 < a`. -/
theorem deriv_phi6ZeroMode_zero {a : ℝ} (ha : -1 < a) :
    deriv (phi6ZeroMode a) 0 = -(1 / 2) / ((a + 1) * Real.sqrt (a + 1)) := by
  let g : ℝ → ℝ := fun x ↦ (a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2)
  have hpos0 : 0 < a + Real.cosh 0 ^ 2 := add_cosh_sq_pos ha 0
  have hg_d : HasDerivAt g 0 0 := by
    have h1 : HasDerivAt (fun x ↦ a + Real.cosh x ^ 2) 0 0 := by
      simpa using ((Real.hasDerivAt_cosh 0).pow 2).const_add a
    have h2 : HasDerivAt (fun x ↦ Real.sqrt (a + Real.cosh x ^ 2)) 0 0 := by
      simpa using h1.sqrt hpos0.ne'
    simpa [g] using h1.fun_mul h2
  have hg0 : g 0 ≠ 0 := by
    dsimp [g]; rw [Real.cosh_zero, one_pow]
    exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne'
  have hnum : HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * Real.sinh x) (-(1 / 2)) 0 := by
    simpa using (Real.hasDerivAt_sinh 0).const_mul (-(1 / 2 : ℝ))
  have hq := (hnum.fun_div hg_d hg0).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (phi6ZeroMode_apply a x).symm)
  rw [phi6ZeroMode_def, hq.deriv]
  simp [g]
  field_simp [(by linarith : a + 1 ≠ 0), (Real.sqrt_pos.mpr (by linarith : 0 < a + 1)).ne']

private lemma integrable_inv_cosh_sq : Integrable (fun x ↦ 1 / Real.cosh x ^ 2) volume := by
  refine integrable_of_intervalIntegral_norm_bounded (2 : ℝ)
    (fun R ↦ ((continuous_const.div (Real.continuous_cosh.pow 2) fun x ↦
      pow_ne_zero 2 (Real.cosh_pos x).ne').continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self))
    tendsto_neg_atTop_atBot tendsto_id (eventually_atTop.mpr ⟨0, fun R _ ↦ ?_⟩)
  have hnorm : ∫ x in (-R)..id R, ‖1 / Real.cosh x ^ 2‖ = ∫ x in (-R)..R, 1 / Real.cosh x ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun x _ ↦ Real.hasDerivAt_tanh x)
    ((continuous_const.div (Real.continuous_cosh.pow 2) fun x ↦
      pow_ne_zero 2 (Real.cosh_pos x).ne').intervalIntegrable _ _)
  have htb : ∀ t : ℝ, |Real.tanh t| < 1 := fun t ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
      div_lt_one (Real.cosh_pos t), abs_lt]
    have := Real.cosh_sq_sub_sinh_sq t
    exact ⟨by nlinarith [Real.cosh_pos t], by nlinarith [Real.cosh_pos t]⟩
  rw [hnorm, hftc]
  linarith [(abs_lt.mp (htb R)).2, (abs_lt.mp (htb (-R))).1]

/-- Any continuous function bounded by `C / cosh x` belongs to `L²(ℝ)`. -/
theorem memLp_of_abs_le_inv_cosh {f : ℝ → ℝ} {C : ℝ}
    (hf_cont : Continuous f) (hbd : ∀ x, |f x| ≤ C / Real.cosh x) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable]
  refine (integrable_inv_cosh_sq.const_mul (C ^ 2)).mono'
    (hf_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ (C / Real.cosh x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
    _ = C ^ 2 * (1 / Real.cosh x ^ 2) := by ring

/-- `phi6ZeroMode a` is square-integrable on `ℝ` for `-1 < a`. -/
theorem memLp_phi6ZeroMode {a : ℝ} (ha : -1 < a) : MemLp (phi6ZeroMode a) 2 volume := by
  let c : ℝ := min 1 (a + 1)
  have hc_pos : 0 < c := lt_min zero_lt_one (by linarith)
  have hden_ge : ∀ x, c * Real.cosh x ^ 2 ≤ a + Real.cosh x ^ 2 := fun x ↦ by
    rcases le_total 0 a with ha0 | ha0
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (by linarith)
    · have h1 : c ≤ a + 1 := min_le_right _ _
      have hch1 : 0 ≤ Real.cosh x ^ 2 - 1 := by nlinarith [Real.one_le_cosh x]
      have h2 : (a + 1) * Real.cosh x ^ 2 ≤ a + Real.cosh x ^ 2 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 hch1]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans h2
  refine memLp_of_abs_le_inv_cosh (C := (1 / 2) / (c * Real.sqrt c))
    (contDiff_phi6ZeroMode (n := 0) ha).continuous fun x ↦ ?_
  have hpos := add_cosh_sq_pos ha x
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have h1ch : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hsh : |Real.sinh x| ≤ Real.cosh x := by
    rw [abs_le]; constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x]
  have hsq_ge : Real.sqrt c * Real.cosh x ≤ Real.sqrt (a + Real.cosh x ^ 2) := by
    have h := Real.sqrt_le_sqrt (hden_ge x)
    rwa [Real.sqrt_mul hc_pos.le, Real.sqrt_sq hch.le] at h
  have hden_prod : c * Real.sqrt c * Real.cosh x ^ 3 ≤
      (a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2) := by
    calc c * Real.sqrt c * Real.cosh x ^ 3
        = (c * Real.cosh x ^ 2) * (Real.sqrt c * Real.cosh x) := by ring
      _ ≤ (a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2) :=
          mul_le_mul (hden_ge x) hsq_ge (by positivity) hpos.le
  rw [phi6ZeroMode_apply, abs_div, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg,
    abs_of_pos (mul_pos hpos (Real.sqrt_pos.mpr hpos))]
  calc (1 / 2 : ℝ) * |Real.sinh x| / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))
      ≤ (1 / 2) * Real.cosh x / (c * Real.sqrt c * Real.cosh x ^ 3) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsh (by positivity))
          (by positivity) hden_prod
    _ = ((1 / 2) / (c * Real.sqrt c)) / Real.cosh x ^ 2 := by field_simp [hch.ne']
    _ ≤ ((1 / 2) / (c * Real.sqrt c)) / Real.cosh x :=
        div_le_div_of_nonneg_left (by positivity) hch (by nlinarith)

/-- `phi6ZeroMode a` is an `L²` zero-eigenmode of `phi6EffectivePotentialReg a` (`-1 < a`). -/
theorem isSchrodingerEigenmode_phi6ZeroMode {a : ℝ} (ha : -1 < a) :
    IsSchrodingerEigenmode (phi6EffectivePotentialReg a) (phi6ZeroMode a) 0 := by
  refine ⟨contDiff_phi6ZeroMode ha, memLp_phi6ZeroMode ha,
    ⟨1, (phi6ZeroMode_ne_zero_iff ha 1).mpr one_ne_zero⟩, fun x ↦ ?_⟩
  rw [zero_mul]
  let Φ : ℝ → ℝ → ℝ := fun s b ↦ phi6Solution b s
  have hderiv_param : (fun t ↦ deriv (fun b ↦ Φ t b) a) = phi6ZeroMode a :=
    funext fun t ↦ (hasDerivAt_param_phi6Solution ha t).deriv
  have hsol_nz :
      ∀ y ≠ 0, ODE.schrodingerOp (phi6EffectivePotentialReg a) (phi6ZeroMode a) y = 0 :=
    fun y hy ↦ by
      let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0 ∧ -1 < p.2}
      have hΩ_open : IsOpen Ω := isOpen_compl_singleton.prod isOpen_Ioi
      have hcd_all : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sinh p.1) :=
        Real.contDiff_sinh.comp contDiff_fst
      have hden_all : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 + Real.cosh p.1 ^ 2) :=
        contDiff_snd.add ((Real.contDiff_cosh.comp contDiff_fst).pow 2)
      have hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (y, a) := by
        have hfn : Function.uncurry Φ =
            fun p : ℝ × ℝ ↦ Real.sinh p.1 / Real.sqrt (p.2 + Real.cosh p.1 ^ 2) := by
          ext p; rw [Function.uncurry_apply_pair]; dsimp only [Φ]; rw [phi6Solution_apply]
        rw [hfn]
        exact hcd_all.contDiffAt.div (hden_all.contDiffAt.sqrt (add_cosh_sq_pos ha y).ne')
          (Real.sqrt_pos.mpr (add_cosh_sq_pos ha y)).ne'
      have hBog : ∀ᶠ p in 𝓝 (y, a), deriv (fun s ↦ Φ s p.2) p.1 =
          singularImpurity p.1 * phi6Superpotential (Φ p.1 p.2) :=
        Filter.eventually_of_mem (hΩ_open.mem_nhds ⟨hy, ha⟩) fun p hp ↦
          sub_eq_zero.mp ((isBogomolnySolOn_iff _ _ _ _).mp
            (isBogomolnySolOn_phi6Solution hp.2) p.1 hp.1)
      have hσ : DifferentiableAt ℝ singularImpurity y :=
        singularImpurity_def.symm ▸ (Real.hasDerivAt_coth hy).differentiableAt
      have hlin_y := zeroMode_solves_schrodinger hΦ hBog hσ
        (contDiff_phi6Superpotential (n := 2)).contDiffAt
      have hev_V : bpsLinearPotential phi6Superpotential singularImpurity (phi6Solution a) =ᶠ[𝓝 y]
          phi6EffectivePotentialReg a :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun t ht ↦
          let ⟨h1, h2⟩ := bpsLinearPotential_phi6Solution ha ht; h1.trans h2
      have hΦa : (fun t ↦ Φ t a) = phi6Solution a := rfl
      rw [hderiv_param, hΦa] at hlin_y
      rwa [ODE.schrodingerOp_congr hev_V.eq_of_nhds EventuallyEq.rfl] at hlin_y
  by_cases hx : x = 0
  · subst hx
    have hcont :
        Continuous (ODE.schrodingerOp (phi6EffectivePotentialReg a) (phi6ZeroMode a)) := by
      have hd2_cont : Continuous (deriv (deriv (phi6ZeroMode a))) :=
        ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) (phi6ZeroMode a) by
          norm_num; exact contDiff_phi6ZeroMode ha)).2.2.continuous_deriv (by norm_num))
      rw [show ODE.schrodingerOp (phi6EffectivePotentialReg a) (phi6ZeroMode a) =
          fun t ↦ -deriv (deriv (phi6ZeroMode a)) t +
            phi6EffectivePotentialReg a t * phi6ZeroMode a t from funext fun _ ↦ by
              rw [ODE.schrodingerOp_apply]]
      exact hd2_cont.neg.add ((contDiff_phi6EffectivePotentialReg (n := 0) ha).continuous.mul
        (contDiff_phi6ZeroMode (n := 0) ha).continuous)
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
        (hsol_nz y (mem_compl_singleton_iff.mp hy)).symm))
  · exact hsol_nz x hx

/-- Away from `x = 0`, `phi6ZeroMode a` solves the linearized BPS Schrödinger operator with
potential `bpsLinearPotential phi6Superpotential singularImpurity (phi6Solution a)`. -/
theorem phi6ZeroMode_solves_bpsLinear {a x : ℝ} (ha : -1 < a) (hx : x ≠ 0) :
    ODE.schrodingerOp (bpsLinearPotential phi6Superpotential singularImpurity (phi6Solution a))
      (phi6ZeroMode a) x = 0 := by
  have hpot := bpsLinearPotential_phi6Solution ha hx
  rw [ODE.schrodingerOp_congr (hpot.1.trans hpot.2) EventuallyEq.rfl]
  simpa using (isSchrodingerEigenmode_phi6ZeroMode ha).2.2.2 x

/-! ### 2. Pöschl–Teller $a = 0$, Mode Exclusivity, and Large-$a$ Growth -/

/-- At `a = 0`, `phi6EffectivePotentialReg 0` is Pöschl–Teller $\lambda = 3$:
`4 - 12 / cosh^2 x`. -/
theorem phi6EffectivePotentialReg_zero_param (x : ℝ) :
    phi6EffectivePotentialReg 0 x = 4 - 12 / Real.cosh x ^ 2 := by
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [phi6EffectivePotentialReg_apply, zero_add]
  field_simp [hch]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

private lemma hasDerivAt_inv_cosh_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ 1 / Real.cosh t ^ k)
      (-((k : ℝ) * Real.sinh x / Real.cosh x ^ (k + 1))) x := by
  rcases k with _ | k
  · refine ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp)).congr_deriv (by simp)
  · have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hp := ((Real.hasDerivAt_cosh x).fun_pow (k + 1)).fun_inv (pow_ne_zero (k + 1) hch)
    refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ one_div _)).congr_deriv ?_
    rw [Nat.add_sub_cancel, neg_div,
      show Real.cosh x ^ (k + 1 + 1) = Real.cosh x ^ k * Real.cosh x ^ 2 by ring,
      show Real.cosh x ^ (k + 1) = Real.cosh x ^ k * Real.cosh x by ring]
    field_simp [hch, pow_ne_zero k hch]

private lemma schrodingerOp_inv_cosh_pow (k : ℕ) (x : ℝ) :
    ODE.schrodingerOp (phi6EffectivePotentialReg 0) (fun t ↦ 1 / Real.cosh t ^ k) x =
      (4 - (k : ℝ) ^ 2) * (1 / Real.cosh x ^ k) +
        ((k : ℝ) * ((k : ℝ) + 1) - 12) * (1 / Real.cosh x ^ (k + 2)) := by
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd1 : deriv (fun t ↦ 1 / Real.cosh t ^ k) =
      fun t ↦ -((k : ℝ) * Real.sinh t / Real.cosh t ^ (k + 1)) :=
    funext fun t ↦ (hasDerivAt_inv_cosh_pow k t).deriv
  have hd2_at : HasDerivAt (fun t ↦ -((k : ℝ) * Real.sinh t / Real.cosh t ^ (k + 1)))
      ((-(k : ℝ) * Real.cosh x * Real.cosh x ^ (k + 1) +
        (k : ℝ) * Real.sinh x * ((k + 1 : ℝ) * Real.cosh x ^ k * Real.sinh x)) /
        (Real.cosh x ^ (k + 1)) ^ 2) x := by
    have hnum : HasDerivAt (fun t ↦ -((k : ℝ) * Real.sinh t)) (-(k : ℝ) * Real.cosh x) x :=
      ((Real.hasDerivAt_sinh x).const_mul (k : ℝ)).neg.congr_deriv (by ring)
    have hden : HasDerivAt (fun t ↦ Real.cosh t ^ (k + 1))
        ((k + 1 : ℝ) * Real.cosh x ^ k * Real.sinh x) x := by
      simpa using ((Real.hasDerivAt_cosh x).fun_pow (k + 1))
    refine ((hnum.fun_div hden (pow_ne_zero (k + 1) hch)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (neg_div _ _).symm)).congr_deriv (by ring)
  rw [ODE.schrodingerOp_apply, hd1, hd2_at.deriv, phi6EffectivePotentialReg_zero_param]
  rw [show (k : ℝ) * Real.sinh x * (((k : ℝ) + 1) * Real.cosh x ^ k * Real.sinh x) =
      (k : ℝ) * ((k : ℝ) + 1) * Real.cosh x ^ k * Real.sinh x ^ 2 by ring,
    show Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 by linarith [Real.cosh_sq_sub_sinh_sq x],
    show Real.cosh x ^ (k + 1) = Real.cosh x ^ k * Real.cosh x by ring,
    show Real.cosh x ^ (k + 2) = Real.cosh x ^ k * Real.cosh x ^ 2 by ring]
  field_simp [hch, pow_ne_zero k hch]; ring

/-- Lowest (`n = 0`) even mode `1 / cosh^3 x` of Pöschl–Teller `a = 0` at `ω² = -5`. -/
theorem isSchrodingerEigenmode_phi6PT_neg5 :
    IsSchrodingerEigenmode (phi6EffectivePotentialReg 0) (fun x ↦ 1 / Real.cosh x ^ 3) (-5) := by
  refine ⟨contDiff_const.div (Real.contDiff_cosh.pow 3)
      fun x ↦ pow_ne_zero 3 (Real.cosh_pos x).ne',
    memLp_of_abs_le_inv_cosh (C := 1)
      (continuous_const.div (Real.continuous_cosh.pow 3)
        fun x ↦ pow_ne_zero 3 (Real.cosh_pos x).ne') fun x ↦ ?_,
    ⟨0, by simp⟩, fun x ↦ ?_⟩
  · have hch := Real.one_le_cosh x
    rw [abs_of_nonneg (by positivity), one_div, one_div,
      inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (Real.cosh x)]
  · simpa using schrodingerOp_inv_cosh_pow 3 x |>.trans (by ring)

/-- Second (`n = 2`) even mode `4 / cosh x - 5 / cosh^3 x` of Pöschl–Teller `a = 0`
at `ω² = 3`. -/
theorem isSchrodingerEigenmode_phi6PT_three :
    IsSchrodingerEigenmode (phi6EffectivePotentialReg 0)
      (fun x ↦ 4 / Real.cosh x - 5 / Real.cosh x ^ 3) 3 := by
  have hcd1 : ContDiff ℝ 2 (fun x ↦ 1 / Real.cosh x ^ 1) :=
    contDiff_const.div (Real.contDiff_cosh.pow 1) fun x ↦ pow_ne_zero 1 (Real.cosh_pos x).ne'
  have hcd3 : ContDiff ℝ 2 (fun x ↦ 1 / Real.cosh x ^ 3) :=
    contDiff_const.div (Real.contDiff_cosh.pow 3) fun x ↦ pow_ne_zero 3 (Real.cosh_pos x).ne'
  have hcd : ContDiff ℝ 2 (fun x ↦ 4 / Real.cosh x - 5 / Real.cosh x ^ 3) :=
    (contDiff_const.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne').sub
      (contDiff_const.div (Real.contDiff_cosh.pow 3) fun x ↦ pow_ne_zero 3 (Real.cosh_pos x).ne')
  refine ⟨hcd, memLp_of_abs_le_inv_cosh (C := 9) hcd.continuous fun x ↦ ?_,
    ⟨0, by norm_num⟩, fun x ↦ ?_⟩
  · have hch : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have h13 : Real.cosh x ≤ Real.cosh x ^ 3 := by nlinarith [sq_nonneg (Real.cosh x - 1)]
    have h1 : |4 / Real.cosh x| ≤ 4 / Real.cosh x := by rw [abs_of_nonneg (by positivity)]
    have h2 : |5 / Real.cosh x ^ 3| ≤ 5 / Real.cosh x := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.cosh_pos x) h13
    calc |4 / Real.cosh x - 5 / Real.cosh x ^ 3|
        ≤ |4 / Real.cosh x| + |5 / Real.cosh x ^ 3| := abs_sub _ _
      _ ≤ 4 / Real.cosh x + 5 / Real.cosh x := add_le_add h1 h2
      _ = 9 / Real.cosh x := by ring
  · have hfn : (fun t ↦ 4 / Real.cosh t - 5 / Real.cosh t ^ 3) =
        fun t ↦ 4 * (1 / Real.cosh t ^ 1) + (-5) * (1 / Real.cosh t ^ 3) :=
      funext fun t ↦ by ring
    rw [hfn, ODE.schrodingerOp_add (contDiffAt_const.mul hcd1.contDiffAt)
        (contDiffAt_const.mul hcd3.contDiffAt),
      ODE.schrodingerOp_smul, ODE.schrodingerOp_smul,
      schrodingerOp_inv_cosh_pow 1 x, schrodingerOp_inv_cosh_pow 3 x]
    ring

/-- Any even `L²` eigenmode of `phi6EffectivePotentialReg a` satisfies `η 0 ≠ 0` and therefore
produces infinite-energy perturbations near `0` due to the singular `coth` impurity. -/
theorem phi6_even_mode_infinite_energy {a r lam : ℝ} {η : ℝ → ℝ}
    (ha : -1 < a) (hr : 0 < r)
    (hη : IsSchrodingerEigenmode (phi6EffectivePotentialReg a) η lam)
    (heven : ∀ x, η (-x) = η x) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ¬ IntegrableOn (bpsDroppedStaticEnergyDensity phi6Superpotential singularImpurity
          (fun x ↦ phi6Solution a x + ε * η x)) (Set.Ioo (-r) r) volume ∧
        ¬ IntegrableOn (bpsStaticEnergyDensity phi6Superpotential singularImpurity
            (fun x ↦ phi6Solution a x + ε * η x)) (Set.Ioo (-r) r) volume := by
  have hη0 : η 0 ≠ 0 := by
    rcases even_or_odd_of_isSchrodingerEigenmode
        (contDiff_phi6EffectivePotentialReg (n := 0) ha).continuous
        (bdd_phi6EffectivePotentialReg ha) (phi6EffectivePotentialReg_even a) hη with
      ⟨_, hne⟩ | ⟨hodd, _⟩
    · exact hne
    · obtain ⟨x, hx⟩ := hη.2.2.1
      exact False.elim (hx (by linarith [heven x, hodd x]))
  have hW_nz : ∃ δ > 0, ∀ y : ℝ, 0 < |y| → |y| < δ → phi6Superpotential y ≠ 0 :=
    ⟨1, zero_lt_one, fun _ h1 h2 ↦ phi6Superpotential_ne_zero_of_abs_lt_one h1 h2⟩
  obtain ⟨ε₁, hε₁, hdrop⟩ := not_integrableOn_perturb_coth_of_ne_zero hr
    ((contDiff_phi6Solution (n := 1) ha).contDiffAt) (phi6Solution_zero a)
    (hη.1.of_le (by norm_num)).contDiffAt hη0 (contDiff_phi6Superpotential (n := 0)).continuous
    hW_nz
  obtain ⟨ε₂, hε₂, hfull⟩ := not_integrableOn_bps_perturb_coth_of_ne_zero hr
    ((contDiff_phi6Solution (n := 1) ha).contDiffAt) (phi6Solution_zero a)
    (hη.1.of_le (by norm_num)).contDiffAt hη0 (contDiff_phi6Superpotential (n := 0)).continuous
    hW_nz
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hpos hlt ↦
    ⟨hdrop ε hpos (hlt.trans_le (min_le_left _ _)),
      hfull ε hpos (hlt.trans_le (min_le_right _ _))⟩⟩

/-- Odd continuum-threshold mode `5 tanh^3 x - 3 tanh x` at eigenvalue `4` for `a = 0`. -/
noncomputable def phi6ThresholdMode (x : ℝ) : ℝ :=
  5 * Real.tanh x ^ 3 - 3 * Real.tanh x

/-- Definitional formula for `phi6ThresholdMode`. -/
theorem phi6ThresholdMode_def :
    phi6ThresholdMode = fun x ↦ 5 * Real.tanh x ^ 3 - 3 * Real.tanh x := by rfl

/-- Pointwise evaluation of `phi6ThresholdMode`. -/
@[simp] theorem phi6ThresholdMode_apply (x : ℝ) :
    phi6ThresholdMode x = 5 * Real.tanh x ^ 3 - 3 * Real.tanh x := by rfl

/-- Smoothness of `phi6ThresholdMode`. -/
theorem contDiff_phi6ThresholdMode {n : ℕ∞ω} : ContDiff ℝ n phi6ThresholdMode := by
  rw [phi6ThresholdMode_def]
  exact (contDiff_const.mul (Real.contDiff_tanh.pow 3)).sub
    (contDiff_const.mul Real.contDiff_tanh)

private lemma hasDerivAt_phi6ThresholdMode (x : ℝ) :
    HasDerivAt phi6ThresholdMode (-15 * Real.tanh x ^ 4 + 18 * Real.tanh x ^ 2 - 3) x := by
  have ht : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x :=
    (Real.hasDerivAt_tanh x).congr_deriv (Real.one_sub_tanh_sq x).symm
  rw [phi6ThresholdMode_def]
  exact (((ht.fun_pow 3).const_mul 5).fun_sub (ht.const_mul 3)).congr_deriv (by ring)

/-- `phi6ThresholdMode` solves `H y = 4 y` for the `a = 0` potential. -/
theorem schrodingerOp_phi6ThresholdMode (x : ℝ) :
    ODE.schrodingerOp (phi6EffectivePotentialReg 0) phi6ThresholdMode x =
      4 * phi6ThresholdMode x := by
  have ht : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x :=
    (Real.hasDerivAt_tanh x).congr_deriv (Real.one_sub_tanh_sq x).symm
  have hd1 : deriv phi6ThresholdMode =
      fun t ↦ -15 * Real.tanh t ^ 4 + 18 * Real.tanh t ^ 2 - 3 :=
    funext fun t ↦ (hasDerivAt_phi6ThresholdMode t).deriv
  have hd2 : HasDerivAt (fun t ↦ -15 * Real.tanh t ^ 4 + 18 * Real.tanh t ^ 2 - 3)
      ((-60 * Real.tanh x ^ 3 + 36 * Real.tanh x) * (1 - Real.tanh x ^ 2)) x :=
    ((((ht.fun_pow 4).const_mul (-15)).fun_add ((ht.fun_pow 2).const_mul 18)).sub_const
      3).congr_deriv (by ring)
  rw [ODE.schrodingerOp_apply, hd1, hd2.deriv, phi6EffectivePotentialReg_zero_param,
    show (12 : ℝ) / Real.cosh x ^ 2 = 12 * (1 / Real.cosh x ^ 2) by ring,
    ← Real.one_sub_tanh_sq x, phi6ThresholdMode_apply]
  ring

private lemma sqrt_three_fifths_mem_Ioo : Real.sqrt (3 / 5 : ℝ) ∈ Set.Ioo 0 1 := by
  refine ⟨Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [Real.sqrt_lt' one_pos]; norm_num

private lemma tanh_artanh_sqrt_three_fifths :
    Real.tanh (Real.artanh (Real.sqrt (3 / 5 : ℝ))) = Real.sqrt (3 / 5 : ℝ) :=
  Real.tanh_artanh ⟨by linarith [sqrt_three_fifths_mem_Ioo.1], sqrt_three_fifths_mem_Ioo.2⟩

/-- Positive zero `x₁ = artanh √(3/5)` of `phi6ThresholdMode`. -/
theorem phi6ThresholdMode_zero_pos :
    phi6ThresholdMode (Real.artanh (Real.sqrt (3 / 5))) = 0 ∧
      0 < Real.artanh (Real.sqrt (3 / 5)) := by
  refine ⟨?_, Real.artanh_pos sqrt_three_fifths_mem_Ioo⟩
  rw [phi6ThresholdMode_apply, tanh_artanh_sqrt_three_fifths]
  have hsq : Real.sqrt (3 / 5 : ℝ) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  rw [show Real.sqrt (3 / 5 : ℝ) ^ 3 = Real.sqrt (3 / 5 : ℝ) ^ 2 * Real.sqrt (3 / 5 : ℝ) by ring,
    hsq]
  ring

/-- `phi6ThresholdMode` is negative on `(0, artanh √(3/5))`. -/
theorem phi6ThresholdMode_neg_of_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.artanh (Real.sqrt (3 / 5)))) :
    phi6ThresholdMode x < 0 := by
  have hpos : 0 < Real.tanh x := by rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff]; exact hx.1
  have hlt : Real.tanh x < Real.sqrt (3 / 5 : ℝ) := by
    rw [← tanh_artanh_sqrt_three_fifths, Real.tanh_lt_tanh_iff]; exact hx.2
  have hsq : Real.tanh x ^ 2 < 3 / 5 := by
    calc Real.tanh x ^ 2 < Real.sqrt (3 / 5 : ℝ) ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 / 5 : ℝ)]) hlt
      _ = 3 / 5 := Real.sq_sqrt (by norm_num)
  rw [phi6ThresholdMode_apply, show 5 * Real.tanh x ^ 3 - 3 * Real.tanh x =
    Real.tanh x * (5 * Real.tanh x ^ 2 - 3) by ring]
  exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- `phi6ThresholdMode` is positive on `(artanh √(3/5), ∞)`. -/
theorem phi6ThresholdMode_pos_of_gt {x : ℝ}
    (hx : Real.artanh (Real.sqrt (3 / 5)) < x) : 0 < phi6ThresholdMode x := by
  have hgt : Real.sqrt (3 / 5 : ℝ) < Real.tanh x := by
    rw [← tanh_artanh_sqrt_three_fifths, Real.tanh_lt_tanh_iff]; exact hx
  have hpos : 0 < Real.tanh x := lt_trans sqrt_three_fifths_mem_Ioo.1 hgt
  have hsq : 3 / 5 < Real.tanh x ^ 2 := by
    calc (3 / 5 : ℝ) = Real.sqrt (3 / 5 : ℝ) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < Real.tanh x ^ 2 := sq_lt_sq' (by linarith [sqrt_three_fifths_mem_Ioo.1]) hgt
  rw [phi6ThresholdMode_apply, show 5 * Real.tanh x ^ 3 - 3 * Real.tanh x =
    Real.tanh x * (5 * Real.tanh x ^ 2 - 3) by ring]
  exact mul_pos hpos (by linarith)

/-- `phi6ThresholdMode` and its derivative are globally bounded on `ℝ`. -/
theorem phi6ThresholdMode_bdd :
    ∃ C, ∀ x, |phi6ThresholdMode x| ≤ C ∧ |deriv phi6ThresholdMode x| ≤ C := by
  refine ⟨36, fun x ↦ ?_⟩
  have htb : |Real.tanh x| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
      div_le_one (Real.cosh_pos x), abs_le]
    constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x]
  have h2 : |Real.tanh x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) htb (n := 2)
  have h3 : |Real.tanh x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) htb (n := 3)
  have h4 : |Real.tanh x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) htb (n := 4)
  rw [phi6ThresholdMode_apply, (hasDerivAt_phi6ThresholdMode x).deriv]
  refine ⟨(abs_sub _ _).trans ?_,
    (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)⟩
  · simp only [abs_mul, abs_pow]; norm_num; linarith
  · simp only [abs_mul, abs_pow]; norm_num; linarith [sq_abs (Real.tanh x)]

/-- **Mode exclusivity at `a = 0`**: every `L²` eigenmode below the mass threshold `4` is either
even (hence `η 0 ≠ 0`, infinite-energy perturbation) or a scalar multiple of `phi6ZeroMode 0`
with eigenvalue `0`. -/
theorem phi6_a_zero_only_odd_zeroMode {η : ℝ → ℝ} {lam : ℝ}
    (hη : IsSchrodingerEigenmode (phi6EffectivePotentialReg 0) η lam) (hlam : lam < 4) :
    ((∀ x, η (-x) = η x) ∧ η 0 ≠ 0) ∨
      (lam = 0 ∧ ∃ c : ℝ, ∀ x, η x = c * phi6ZeroMode 0 x) := by
  have hV_cont : Continuous (phi6EffectivePotentialReg 0) :=
    (contDiff_phi6EffectivePotentialReg (n := 0) (by norm_num)).continuous
  rcases even_or_odd_of_isSchrodingerEigenmode hV_cont
      (bdd_phi6EffectivePotentialReg (by norm_num)) (phi6EffectivePotentialReg_even 0) hη with
    heven | ⟨hodd, hη0⟩
  · exact Or.inl heven
  · right
    have hη₀ := isSchrodingerEigenmode_phi6ZeroMode (a := 0) (by norm_num)
    obtain ⟨_, hη₀_top, _, hη₀'_top, _⟩ := tendsto_zero_and_deriv_of_isSchrodingerEigenmode
      (bdd_phi6EffectivePotentialReg (by norm_num)) hη₀
    obtain ⟨_, hη_top, _, hη'_top, _⟩ := tendsto_zero_and_deriv_of_isSchrodingerEigenmode
      (bdd_phi6EffectivePotentialReg (by norm_num)) hη
    have hη₀_sol : ∀ x, ODE.schrodingerOp (phi6EffectivePotentialReg 0) (phi6ZeroMode 0) x = 0 :=
      fun x ↦ by simpa using hη₀.2.2.2 x
    have hodd_zero : (∀ x ≥ 0, η x = 0) → False := fun hz ↦ by
      obtain ⟨x, hx⟩ := hη.2.2.1
      rcases le_total 0 x with hx0 | hx0
      · exact hx (hz x hx0)
      · exact hx (by linarith [hodd x, hz (-x) (neg_nonneg.mpr hx0)])
    rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · exact False.elim (hodd_zero (no_odd_eigenmode_lt_zero hV_cont hη₀.1 (phi6ZeroMode_zero 0)
        (fun x hx ↦ (phi6ZeroMode_ne_zero_iff (by norm_num) x).mpr hx.ne')
        hη₀_top hη₀'_top (fun x _ ↦ hη₀_sol x)
        hη.1 hη0 hη_top hη'_top (fun x _ ↦ hη.2.2.2 x) hneg))
    · refine ⟨rfl, deriv η 0 / deriv (phi6ZeroMode 0) 0, fun x ↦ ?_⟩
      have hd0 : deriv (phi6ZeroMode 0) 0 ≠ 0 := by
        rw [deriv_phi6ZeroMode_zero (by norm_num)]; norm_num
      have h1 := eq_mul_schrodingerIVP_of_zero hV_cont hη.1 hη0 hη.2.2.2 x
      have h2 := eq_mul_schrodingerIVP_of_zero hV_cont hη₀.1 (phi6ZeroMode_zero 0) hη₀.2.2.2 x
      rw [h1, h2]; field_simp [hd0]
    · obtain ⟨C, hC⟩ := phi6ThresholdMode_bdd
      exact False.elim (hodd_zero (no_odd_eigenmode_in_Ioo_of_one_zero_threshold hV_cont
        hη₀.1 (phi6ZeroMode_zero 0)
        (fun x hx ↦ (phi6ZeroMode_ne_zero_iff (by norm_num) x).mpr hx.ne')
        hη₀_top hη₀'_top (fun x _ ↦ hη₀_sol x)
        contDiff_phi6ThresholdMode (fun x _ ↦ schrodingerOp_phi6ThresholdMode x)
        phi6ThresholdMode_zero_pos.2 (fun _ hx ↦ phi6ThresholdMode_neg_of_Ioo hx)
        (fun _ hx ↦ phi6ThresholdMode_pos_of_gt hx) ⟨C, fun x _ ↦ hC x⟩
        hpos hlam hη.1 hη0 hη_top hη'_top (fun x _ ↦ hη.2.2.2 x)))

/-- Any finite-energy `L²` eigenmode of `phi6EffectivePotentialReg 0` below the mass threshold `4`
must be a scalar multiple of `phi6ZeroMode 0` with eigenvalue `0`. -/
theorem phi6_a_zero_finite_energy_eigenmode_eq_zeroMode {lam : ℝ} {η : ℝ → ℝ}
    (hlam : lam < 4) (hη : IsSchrodingerEigenmode (phi6EffectivePotentialReg 0) η lam)
    (hfin : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      Integrable (bpsStaticEnergyDensity phi6Superpotential singularImpurity
        (phi6Solution 0 + ε • η)) volume) :
    lam = 0 ∧ ∃ c : ℝ, ∀ x, η x = c * phi6ZeroMode 0 x := by
  rcases phi6_a_zero_only_odd_zeroMode hη hlam with ⟨heven, _⟩ | hres
  · exfalso
    obtain ⟨ε₁, hε₁, hinf⟩ := phi6_even_mode_infinite_energy (by norm_num) zero_lt_one hη heven
    obtain ⟨ε₂, hε₂, hok⟩ := hfin
    let ε := min ε₁ ε₂ / 2
    have hpos : 0 < ε := half_pos (lt_min hε₁ hε₂)
    have hε₁_lt : ε < ε₁ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
    have hε₂_lt : ε < ε₂ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
    have habs1 : 0 < |ε| := abs_pos.mpr hpos.ne'
    have habs2 : |ε| < ε₁ := by rwa [abs_of_pos hpos]
    have habs3 : |ε| < ε₂ := by rwa [abs_of_pos hpos]
    have hnot := (hinf ε habs1 habs2).2
    have hint := (hok ε habs1 habs3).integrableOn (s := Set.Ioo (-1) 1)
    exact hnot (hint.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo)
  · exact hres

private lemma hasDerivAt_phi6ZeroMode {a : ℝ} (ha : -1 < a) (x : ℝ) :
    HasDerivAt (phi6ZeroMode a)
      ((-(1 / 2) * Real.cosh x * (a + Real.cosh x ^ 2) +
          (3 / 2) * Real.cosh x * Real.sinh x ^ 2) /
        ((a + Real.cosh x ^ 2) ^ 2 * Real.sqrt (a + Real.cosh x ^ 2))) x := by
  have hpos := add_cosh_sq_pos ha x
  have hsq_pos : 0 < Real.sqrt (a + Real.cosh x ^ 2) := Real.sqrt_pos.mpr hpos
  have hD : HasDerivAt (fun t ↦ a + Real.cosh t ^ 2) (2 * Real.cosh x * Real.sinh x) x :=
    (((Real.hasDerivAt_cosh x).pow 2).const_add a).congr_deriv (by ring)
  have hsq : HasDerivAt (fun t ↦ Real.sqrt (a + Real.cosh t ^ 2))
      (Real.cosh x * Real.sinh x / Real.sqrt (a + Real.cosh x ^ 2)) x :=
    (hD.sqrt hpos.ne').congr_deriv (by field_simp [hsq_pos.ne'])
  have hg : HasDerivAt (fun t ↦ (a + Real.cosh t ^ 2) * Real.sqrt (a + Real.cosh t ^ 2))
      (3 * Real.cosh x * Real.sinh x * Real.sqrt (a + Real.cosh x ^ 2)) x := by
    refine (hD.fun_mul hsq).congr_deriv ?_
    have hsq2 : Real.sqrt (a + Real.cosh x ^ 2) ^ 2 = a + Real.cosh x ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hsq_pos.ne']; rw [hsq2]; ring
  have hnum : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * Real.sinh t) (-(1 / 2) * Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul (-(1 / 2 : ℝ))
  refine ((hnum.fun_div hg (mul_pos hpos hsq_pos).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (phi6ZeroMode_apply a t).symm)).congr_deriv ?_
  field_simp [hpos.ne', hsq_pos.ne']; ring

private lemma phi6_denom_bounds {a : ℝ} (ha : -1 < a) (x : ℝ) :
    let c := min 1 (a + 1)
    c * Real.cosh x ^ 2 ≤ a + Real.cosh x ^ 2 ∧
      Real.sqrt c * Real.cosh x ≤ Real.sqrt (a + Real.cosh x ^ 2) ∧
      c * Real.sqrt c * Real.cosh x ^ 3 ≤
        (a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2) := by
  intro c
  have hc_pos : 0 < c := lt_min zero_lt_one (by linarith)
  have hpos := add_cosh_sq_pos ha x
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hden_ge : c * Real.cosh x ^ 2 ≤ a + Real.cosh x ^ 2 := by
    rcases le_total 0 a with ha0 | ha0
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (by linarith)
    · have hch1 : 0 ≤ Real.cosh x ^ 2 - 1 := by nlinarith [Real.one_le_cosh x]
      have h2 : (a + 1) * Real.cosh x ^ 2 ≤ a + Real.cosh x ^ 2 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 hch1]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h2
  have hsq_ge : Real.sqrt c * Real.cosh x ≤ Real.sqrt (a + Real.cosh x ^ 2) := by
    have h := Real.sqrt_le_sqrt hden_ge
    rwa [Real.sqrt_mul hc_pos.le, Real.sqrt_sq hch.le] at h
  refine ⟨hden_ge, hsq_ge, ?_⟩
  calc c * Real.sqrt c * Real.cosh x ^ 3
      = (c * Real.cosh x ^ 2) * (Real.sqrt c * Real.cosh x) := by ring
    _ ≤ (a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2) :=
        mul_le_mul hden_ge hsq_ge (by positivity) hpos.le

private lemma abs_phi6ZeroMode_le_inv_cosh_sq {a : ℝ} (ha : -1 < a) (x : ℝ) :
    |phi6ZeroMode a x| ≤ ((1 / 2) / (min 1 (a + 1) * Real.sqrt (min 1 (a + 1)))) /
      Real.cosh x ^ 2 := by
  set c := min 1 (a + 1)
  have hc_pos : 0 < c := lt_min zero_lt_one (by linarith)
  have hpos := add_cosh_sq_pos ha x
  have hsq_pos : 0 < Real.sqrt (a + Real.cosh x ^ 2) := Real.sqrt_pos.mpr hpos
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hsh : |Real.sinh x| ≤ Real.cosh x := by
    rw [abs_le]; constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hprod_ge := (phi6_denom_bounds ha x).2.2
  rw [phi6ZeroMode_apply, abs_div, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg,
    abs_of_pos (mul_pos hpos hsq_pos)]
  calc (1 / 2 : ℝ) * |Real.sinh x| / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))
      ≤ (1 / 2) * Real.cosh x / (c * Real.sqrt c * Real.cosh x ^ 3) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsh (by positivity))
          (by positivity) hprod_ge
    _ = ((1 / 2) / (c * Real.sqrt c)) / Real.cosh x ^ 2 := by field_simp [hch.ne']

private lemma exists_bound_deriv_phi6Solution_add_zeroMode {a : ℝ} (ha : -1 < a) (ε : ℝ) :
    ∃ M₁ ≥ 0, ∀ x ≠ 0,
      |deriv (phi6Solution a + ε • phi6ZeroMode a) x| ≤ M₁ / Real.cosh x := by
  set c := min 1 (a + 1)
  have ha1 : 0 < a + 1 := by linarith
  have hc_pos : 0 < c := lt_min zero_lt_one ha1
  refine ⟨(a + 1) / (c * Real.sqrt c) + |ε| * ((|a| + 4) / (2 * c ^ 2 * Real.sqrt c)),
    by positivity, fun x hx ↦ ?_⟩
  have hpos := add_cosh_sq_pos ha x
  have hsq_pos : 0 < Real.sqrt (a + Real.cosh x ^ 2) := Real.sqrt_pos.mpr hpos
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have h1ch : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have h1ch2 : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  obtain ⟨hden_ge, hsq_ge, hprod_ge⟩ := phi6_denom_bounds ha x
  have hdΦ_eq : deriv (phi6Solution a) x =
      (a + 1) * Real.cosh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2)) := by
    have h1m : 1 - phi6Solution a x ^ 2 = (a + 1) / (a + Real.cosh x ^ 2) := by
      rw [phi6Solution_apply, div_pow, Real.sq_sqrt hpos.le, one_sub_div hpos.ne']
      congr 1; linarith [Real.cosh_sq_sub_sinh_sq x]
    have hbog := sub_eq_zero.mp ((isBogomolnySolOn_iff _ _ _ _).mp
      (isBogomolnySolOn_phi6Solution ha) x hx)
    rw [hbog, singularImpurity_apply, Real.coth_def, phi6Superpotential_apply, h1m,
      phi6Solution_apply]
    field_simp [Real.sinh_ne_zero.mpr hx, hpos.ne', hsq_pos.ne']
  have hdΦ_bd : |deriv (phi6Solution a) x| ≤ ((a + 1) / (c * Real.sqrt c)) / Real.cosh x := by
    rw [hdΦ_eq, abs_of_pos (div_pos (mul_pos ha1 hch) (mul_pos hpos hsq_pos))]
    calc (a + 1) * Real.cosh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))
        ≤ (a + 1) * Real.cosh x / (c * Real.sqrt c * Real.cosh x ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
      _ = ((a + 1) / (c * Real.sqrt c)) / Real.cosh x ^ 2 := by field_simp [hch.ne']
      _ ≤ ((a + 1) / (c * Real.sqrt c)) / Real.cosh x :=
          div_le_div_of_nonneg_left (by positivity) hch (by nlinarith)
  have hdη_bd : |deriv (phi6ZeroMode a) x| ≤
      ((|a| + 4) / (2 * c ^ 2 * Real.sqrt c)) / Real.cosh x := by
    rw [(hasDerivAt_phi6ZeroMode ha x).deriv, abs_div,
      abs_of_pos (mul_pos (sq_pos_of_pos hpos) hsq_pos)]
    have hnum_bd : |-(1 / 2) * Real.cosh x * (a + Real.cosh x ^ 2) +
        (3 / 2) * Real.cosh x * Real.sinh x ^ 2| ≤ ((|a| + 4) / 2) * Real.cosh x ^ 3 := by
      have hD_le : a + Real.cosh x ^ 2 ≤ (|a| + 1) * Real.cosh x ^ 2 := by
        nlinarith [le_abs_self a, abs_nonneg a, h1ch2]
      have hsh2 : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
      calc |-(1 / 2) * Real.cosh x * (a + Real.cosh x ^ 2) +
              (3 / 2) * Real.cosh x * Real.sinh x ^ 2|
          ≤ |-(1 / 2) * Real.cosh x * (a + Real.cosh x ^ 2)| +
              |(3 / 2) * Real.cosh x * Real.sinh x ^ 2| := abs_add_le _ _
        _ = (1 / 2) * Real.cosh x * (a + Real.cosh x ^ 2) +
              (3 / 2) * Real.cosh x * Real.sinh x ^ 2 := by
            rw [abs_of_neg (by nlinarith [hch, hpos]), abs_of_nonneg (by positivity)]; ring
        _ ≤ (1 / 2) * Real.cosh x * ((|a| + 1) * Real.cosh x ^ 2) +
              (3 / 2) * Real.cosh x * Real.cosh x ^ 2 := by nlinarith [hch, hD_le, hsh2]
        _ = ((|a| + 4) / 2) * Real.cosh x ^ 3 := by ring
    have hden5 : c ^ 2 * Real.sqrt c * Real.cosh x ^ 5 ≤
        (a + Real.cosh x ^ 2) ^ 2 * Real.sqrt (a + Real.cosh x ^ 2) := by
      calc c ^ 2 * Real.sqrt c * Real.cosh x ^ 5
          = (c * Real.cosh x ^ 2) ^ 2 * (Real.sqrt c * Real.cosh x) := by ring
        _ ≤ (a + Real.cosh x ^ 2) ^ 2 * Real.sqrt (a + Real.cosh x ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hden_ge 2) hsq_ge (by positivity)
              (sq_nonneg _)
    calc |-(1 / 2) * Real.cosh x * (a + Real.cosh x ^ 2) +
            (3 / 2) * Real.cosh x * Real.sinh x ^ 2| /
            ((a + Real.cosh x ^ 2) ^ 2 * Real.sqrt (a + Real.cosh x ^ 2))
        ≤ (((|a| + 4) / 2) * Real.cosh x ^ 3) / (c ^ 2 * Real.sqrt c * Real.cosh x ^ 5) :=
          div_le_div₀ (by positivity) hnum_bd (by positivity) hden5
      _ = ((|a| + 4) / (2 * c ^ 2 * Real.sqrt c)) / Real.cosh x ^ 2 := by field_simp [hch.ne']
      _ ≤ ((|a| + 4) / (2 * c ^ 2 * Real.sqrt c)) / Real.cosh x :=
          div_le_div_of_nonneg_left (by positivity) hch (by nlinarith)
  have hd : deriv (phi6Solution a + ε • phi6ZeroMode a) x =
      deriv (phi6Solution a) x + ε * deriv (phi6ZeroMode a) x := by
    have h1 : DifferentiableAt ℝ (phi6Solution a) x :=
      (contDiff_phi6Solution (n := 1) ha).differentiable (by norm_num) x
    have h2 : DifferentiableAt ℝ (phi6ZeroMode a) x :=
      (contDiff_phi6ZeroMode (n := 1) ha).differentiable (by norm_num) x
    rw [deriv_add h1 (h2.const_smul ε), deriv_const_smul ε h2, smul_eq_mul]
  rw [hd]
  calc |deriv (phi6Solution a) x + ε * deriv (phi6ZeroMode a) x|
      ≤ |deriv (phi6Solution a) x| + |ε| * |deriv (phi6ZeroMode a) x| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ((a + 1) / (c * Real.sqrt c)) / Real.cosh x +
          |ε| * (((|a| + 4) / (2 * c ^ 2 * Real.sqrt c)) / Real.cosh x) :=
        add_le_add hdΦ_bd (mul_le_mul_of_nonneg_left hdη_bd (abs_nonneg _))
    _ = ((a + 1) / (c * Real.sqrt c) + |ε| * ((|a| + 4) / (2 * c ^ 2 * Real.sqrt c))) /
          Real.cosh x := by ring

private lemma exists_bounds_superpotential_phi6Solution_add_zeroMode {a : ℝ} (ha : -1 < a)
    (ε : ℝ) :
    let φ : ℝ → ℝ := phi6Solution a + ε • phi6ZeroMode a
    ∃ M₂ ≥ 0, ∃ M₃ ≥ 0, ∀ x ≠ 0,
      |phi6Superpotential (φ x)| ≤ M₂ / Real.cosh x ∧
        |singularImpurity x * phi6Superpotential (φ x)| ≤ M₃ / Real.cosh x := by
  intro φ
  set c := min 1 (a + 1)
  have ha1 : 0 < a + 1 := by linarith
  have hc_pos : 0 < c := lt_min zero_lt_one ha1
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  set C₀ : ℝ := (1 / 2) / (c * Real.sqrt c)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  set C₃ : ℝ := (a + 1) / c + 2 * |ε| * C₀ + ε ^ 2 * C₀ ^ 2
  have hC₃_nn : 0 ≤ C₃ := by positivity
  set M₂ : ℝ := (1 + |ε| * C₀) * C₃
  set M₃ : ℝ := (1 / Real.sqrt c + (|ε| / 2) / (c * Real.sqrt c)) * C₃
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hM₃_nn : 0 ≤ M₃ := by positivity
  refine ⟨M₂, hM₂_nn, M₃, hM₃_nn, fun x hx ↦ ?_⟩
  have hpos := add_cosh_sq_pos ha x
  have hsq_pos : 0 < Real.sqrt (a + Real.cosh x ^ 2) := Real.sqrt_pos.mpr hpos
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have h1ch : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have h1ch2 : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  obtain ⟨hden_ge, hsq_ge, hprod_ge⟩ := phi6_denom_bounds ha x
  have hη_bd : |phi6ZeroMode a x| ≤ C₀ / Real.cosh x ^ 2 := abs_phi6ZeroMode_le_inv_cosh_sq ha x
  have hη_le : |phi6ZeroMode a x| ≤ C₀ := hη_bd.trans (div_le_self hC₀_nn h1ch2)
  have hΦ_le : |phi6Solution a x| ≤ 1 := (abs_phi6Solution_lt_one ha x).le
  have h1mφ_bd : |1 - φ x ^ 2| ≤ C₃ / Real.cosh x ^ 2 := by
    have h1mΦ : 1 - phi6Solution a x ^ 2 = (a + 1) / (a + Real.cosh x ^ 2) := by
      rw [phi6Solution_apply, div_pow, Real.sq_sqrt hpos.le, one_sub_div hpos.ne']
      congr 1; linarith [Real.cosh_sq_sub_sinh_sq x]
    have hsplit : 1 - φ x ^ 2 = (1 - phi6Solution a x ^ 2) +
        ((-2 * ε * phi6Solution a x * phi6ZeroMode a x) + (-ε ^ 2 * phi6ZeroMode a x ^ 2)) := by
      dsimp only [φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have ht1 : |1 - phi6Solution a x ^ 2| ≤ ((a + 1) / c) / Real.cosh x ^ 2 := by
      rw [h1mΦ, abs_of_pos (div_pos ha1 hpos)]
      calc (a + 1) / (a + Real.cosh x ^ 2)
          ≤ (a + 1) / (c * Real.cosh x ^ 2) :=
            div_le_div_of_nonneg_left ha1.le (by positivity) hden_ge
        _ = ((a + 1) / c) / Real.cosh x ^ 2 := by field_simp [hc_pos.ne', hch.ne']
    have ht2 : |-2 * ε * phi6Solution a x * phi6ZeroMode a x| ≤
        (2 * |ε| * C₀) / Real.cosh x ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
      calc 2 * |ε| * |phi6Solution a x| * |phi6ZeroMode a x|
          ≤ 2 * |ε| * 1 * (C₀ / Real.cosh x ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΦ_le (by positivity)) hη_bd (abs_nonneg _)
              (by positivity)
        _ = (2 * |ε| * C₀) / Real.cosh x ^ 2 := by ring
    have ht3 : |-ε ^ 2 * phi6ZeroMode a x ^ 2| ≤ (ε ^ 2 * C₀ ^ 2) / Real.cosh x ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (sq_nonneg _),
        ← sq_abs (phi6ZeroMode a x)]
      have hsq_η : |phi6ZeroMode a x| ^ 2 ≤ C₀ ^ 2 / Real.cosh x ^ 2 := by
        calc |phi6ZeroMode a x| ^ 2
            ≤ (C₀ / Real.cosh x ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hη_bd 2
          _ = C₀ ^ 2 / Real.cosh x ^ 4 := by ring
          _ ≤ C₀ ^ 2 / Real.cosh x ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      calc ε ^ 2 * |phi6ZeroMode a x| ^ 2
          ≤ ε ^ 2 * (C₀ ^ 2 / Real.cosh x ^ 2) := mul_le_mul_of_nonneg_left hsq_η (sq_nonneg _)
        _ = (ε ^ 2 * C₀ ^ 2) / Real.cosh x ^ 2 := by ring
    rw [hsplit]
    calc |(1 - phi6Solution a x ^ 2) +
            ((-2 * ε * phi6Solution a x * phi6ZeroMode a x) + (-ε ^ 2 * phi6ZeroMode a x ^ 2))|
        ≤ |1 - phi6Solution a x ^ 2| +
            (|-2 * ε * phi6Solution a x * phi6ZeroMode a x| +
              |-ε ^ 2 * phi6ZeroMode a x ^ 2|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ ((a + 1) / c) / Real.cosh x ^ 2 +
            ((2 * |ε| * C₀) / Real.cosh x ^ 2 + (ε ^ 2 * C₀ ^ 2) / Real.cosh x ^ 2) :=
          add_le_add ht1 (add_le_add ht2 ht3)
      _ = C₃ / Real.cosh x ^ 2 := by ring
  have hφ_bd : |φ x| ≤ 1 + |ε| * C₀ := by
    dsimp only [φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |phi6Solution a x + ε * phi6ZeroMode a x|
        ≤ |phi6Solution a x| + |ε| * |phi6ZeroMode a x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + |ε| * C₀ := add_le_add hΦ_le (mul_le_mul_of_nonneg_left hη_le (abs_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [phi6Superpotential_apply, abs_mul]
    calc |φ x| * |1 - φ x ^ 2|
        ≤ (1 + |ε| * C₀) * (C₃ / Real.cosh x ^ 2) :=
          mul_le_mul hφ_bd h1mφ_bd (abs_nonneg _) (by positivity)
      _ = M₂ / Real.cosh x ^ 2 := by ring
      _ ≤ M₂ / Real.cosh x := div_le_div_of_nonneg_left hM₂_nn hch (by nlinarith)
  · have hcoth_φ : Real.coth x * φ x =
        Real.cosh x / Real.sqrt (a + Real.cosh x ^ 2) -
          (ε / 2) * Real.cosh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2)) := by
      dsimp only [φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        phi6Solution_apply, phi6ZeroMode_apply]
      rw [Real.coth_def]
      field_simp [Real.sinh_ne_zero.mpr hx, hpos.ne', hsq_pos.ne']; ring
    have hcoth_bd : |Real.coth x * φ x| ≤ 1 / Real.sqrt c + (|ε| / 2) / (c * Real.sqrt c) := by
      rw [hcoth_φ]
      have h1 : |Real.cosh x / Real.sqrt (a + Real.cosh x ^ 2)| ≤ 1 / Real.sqrt c := by
        rw [abs_of_pos (div_pos hch hsq_pos)]
        calc Real.cosh x / Real.sqrt (a + Real.cosh x ^ 2)
            ≤ Real.cosh x / (Real.sqrt c * Real.cosh x) :=
              div_le_div_of_nonneg_left hch.le (by positivity) hsq_ge
          _ = 1 / Real.sqrt c := by field_simp [hch.ne', hsc_pos.ne']
      have h2 : |(ε / 2) * Real.cosh x /
            ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))| ≤
          (|ε| / 2) / (c * Real.sqrt c) := by
        rw [abs_div, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hch, abs_of_pos (mul_pos hpos hsq_pos)]
        calc (|ε| / 2) * Real.cosh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))
            ≤ (|ε| / 2) * Real.cosh x / (c * Real.sqrt c * Real.cosh x ^ 3) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
          _ = ((|ε| / 2) / (c * Real.sqrt c)) / Real.cosh x ^ 2 := by field_simp [hch.ne']
          _ ≤ (|ε| / 2) / (c * Real.sqrt c) := div_le_self (by positivity) h1ch2
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    rw [singularImpurity_apply, phi6Superpotential_apply, ← mul_assoc, abs_mul]
    calc |Real.coth x * φ x| * |1 - φ x ^ 2|
        ≤ (1 / Real.sqrt c + (|ε| / 2) / (c * Real.sqrt c)) * (C₃ / Real.cosh x ^ 2) :=
          mul_le_mul hcoth_bd h1mφ_bd (abs_nonneg _) (by positivity)
      _ = M₃ / Real.cosh x ^ 2 := by ring
      _ ≤ M₃ / Real.cosh x := div_le_div_of_nonneg_left hM₃_nn hch (by nlinarith)

/-- Perturbing `phi6Solution a` along the zero mode `phi6ZeroMode a` produces a globally
integrable static BPS energy density on `ℝ` for every `-1 < a` and `ε : ℝ`. -/
theorem integrable_bpsStaticEnergyDensity_phi6Solution_add_zeroMode {a : ℝ} (ha : -1 < a) (ε : ℝ) :
    Integrable (bpsStaticEnergyDensity phi6Superpotential singularImpurity
      (phi6Solution a + ε • phi6ZeroMode a)) volume := by
  let φ : ℝ → ℝ := phi6Solution a + ε • phi6ZeroMode a
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_phi6Solution ha).add (contDiff_const.mul
    (contDiff_phi6ZeroMode ha))
  have hdφ_cont : Continuous (deriv φ) := hφ_cd.continuous_deriv (by norm_num)
  have hWφ_cont : Continuous (fun x ↦ phi6Superpotential (φ x)) :=
    (contDiff_phi6Superpotential (n := 0)).continuous.comp hφ_cd.continuous
  have hσ_meas : Measurable singularImpurity := by
    rw [singularImpurity_def, show Real.coth = fun x ↦ Real.cosh x / Real.sinh x from
      funext Real.coth_def]
    exact Real.continuous_cosh.measurable.div Real.continuous_sinh.measurable
  have haesm : AEStronglyMeasurable
      (bpsStaticEnergyDensity phi6Superpotential singularImpurity φ) volume := by
    rw [bpsStaticEnergyDensity_def]
    exact ((measurable_const.mul ((hdφ_cont.measurable.sub
      (hσ_meas.mul hWφ_cont.measurable)).pow_const 2)).add
      (hdφ_cont.measurable.mul hWφ_cont.measurable)).aestronglyMeasurable
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_deriv_phi6Solution_add_zeroMode ha ε
  obtain ⟨M₂, hM₂_nn, M₃, hM₃_nn, hM₂₃⟩ :=
    exists_bounds_superpotential_phi6Solution_add_zeroMode ha ε
  refine (integrable_inv_cosh_sq.const_mul ((1 / 2) * (M₁ + M₃) ^ 2 + M₁ * M₂)).mono' haesm ?_
  have hae : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hae] with x hx
  have hdφ_bd := hM₁ x hx
  have ⟨hWφ_bd, hσW_bd⟩ := hM₂₃ x hx
  rw [Real.norm_eq_abs, bpsStaticEnergyDensity_apply]
  have hdiff_bd : |deriv φ x - singularImpurity x * phi6Superpotential (φ x)| ≤
      (M₁ + M₃) / Real.cosh x :=
    (abs_sub _ _).trans ((add_le_add hdφ_bd hσW_bd).trans_eq (by ring))
  calc |(1 / 2) * (deriv φ x - singularImpurity x * phi6Superpotential (φ x)) ^ 2 +
          deriv φ x * phi6Superpotential (φ x)|
      ≤ |(1 / 2) * (deriv φ x - singularImpurity x * phi6Superpotential (φ x)) ^ 2| +
          |deriv φ x * phi6Superpotential (φ x)| := abs_add_le _ _
    _ = (1 / 2) * |deriv φ x - singularImpurity x * phi6Superpotential (φ x)| ^ 2 +
          |deriv φ x| * |phi6Superpotential (φ x)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_mul]
    _ ≤ (1 / 2) * ((M₁ + M₃) / Real.cosh x) ^ 2 + (M₁ / Real.cosh x) * (M₂ / Real.cosh x) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 2)
          (by norm_num)) (mul_le_mul hdφ_bd hWφ_bd (abs_nonneg _)
            (div_nonneg hM₁_nn (Real.cosh_pos x).le))
    _ = ((1 / 2) * (M₁ + M₃) ^ 2 + M₁ * M₂) * (1 / Real.cosh x ^ 2) := by ring

/-- Non-vacuity witness for `phi6_a_zero_finite_energy_eigenmode_eq_zeroMode`:
at `a = 0`, `phi6ZeroMode 0` is an `L²` zero-eigenmode with finite-energy perturbations. -/
theorem phi6_a_zero_finite_energy_eigenmode_witness :
    IsSchrodingerEigenmode (phi6EffectivePotentialReg 0) (phi6ZeroMode 0) 0 ∧
      (∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        Integrable (bpsStaticEnergyDensity phi6Superpotential singularImpurity
          (phi6Solution 0 + ε • phi6ZeroMode 0)) volume) :=
  ⟨isSchrodingerEigenmode_phi6ZeroMode (by norm_num),
    ⟨1, zero_lt_one, fun ε _ _ ↦
      integrable_bpsStaticEnergyDensity_phi6Solution_add_zeroMode (by norm_num) ε⟩⟩

/-- Every finite-energy `L²` eigenmode of `phi6EffectivePotentialReg a` (`-1 < a`) is strictly odd
with `η 0 = 0` (`main.tex:251,278`). -/
theorem phi6_finite_energy_eigenmode_odd {a lam : ℝ} {η : ℝ → ℝ}
    (ha : -1 < a) (hη : IsSchrodingerEigenmode (phi6EffectivePotentialReg a) η lam)
    (hfin : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      Integrable (bpsStaticEnergyDensity phi6Superpotential singularImpurity
        (phi6Solution a + ε • η)) volume) :
    (∀ x, η (-x) = -η x) ∧ η 0 = 0 := by
  rcases even_or_odd_of_isSchrodingerEigenmode
      (contDiff_phi6EffectivePotentialReg (n := 0) ha).continuous
      (bdd_phi6EffectivePotentialReg ha) (phi6EffectivePotentialReg_even a) hη with
    ⟨heven, _⟩ | hodd
  · exfalso
    obtain ⟨ε₁, hε₁, hinf⟩ := phi6_even_mode_infinite_energy ha zero_lt_one hη heven
    obtain ⟨ε₂, hε₂, hok⟩ := hfin
    let ε := min ε₁ ε₂ / 2
    have hpos : 0 < ε := half_pos (lt_min hε₁ hε₂)
    have habs1 : 0 < |ε| := abs_pos.mpr hpos.ne'
    have habs2 : |ε| < ε₁ := by
      rw [abs_of_pos hpos]
      exact lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
    have habs3 : |ε| < ε₂ := by
      rw [abs_of_pos hpos]
      exact lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
    have hnot := (hinf ε habs1 habs2).2
    have hint := (hok ε habs1 habs3).integrableOn (s := Set.Ioo (-1) 1)
    exact hnot (hint.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo)
  · exact hodd

/-- For every `-1 < a`, `phi6EffectivePotentialReg a` has no odd `L²` eigenmode with negative
eigenvalue `lam < 0` (`main.tex:251`). -/
theorem phi6_no_odd_eigenmode_lt_zero {a lam : ℝ} {η : ℝ → ℝ}
    (ha : -1 < a) (hlam : lam < 0)
    (hη : IsSchrodingerEigenmode (phi6EffectivePotentialReg a) η lam)
    (hη0 : η 0 = 0) : False := by
  have hV_cont : Continuous (phi6EffectivePotentialReg a) :=
    (contDiff_phi6EffectivePotentialReg (n := 0) ha).continuous
  have hodd : ∀ x, η (-x) = -η x := by
    rcases even_or_odd_of_isSchrodingerEigenmode hV_cont
        (bdd_phi6EffectivePotentialReg ha) (phi6EffectivePotentialReg_even a) hη with
      ⟨_, hne⟩ | ⟨hodd, _⟩
    · exact False.elim (hne hη0)
    · exact hodd
  have hη₀ := isSchrodingerEigenmode_phi6ZeroMode ha
  obtain ⟨_, hη₀_top, _, hη₀'_top, _⟩ := tendsto_zero_and_deriv_of_isSchrodingerEigenmode
    (bdd_phi6EffectivePotentialReg ha) hη₀
  obtain ⟨_, hη_top, _, hη'_top, _⟩ := tendsto_zero_and_deriv_of_isSchrodingerEigenmode
    (bdd_phi6EffectivePotentialReg ha) hη
  have hη₀_sol : ∀ x, ODE.schrodingerOp (phi6EffectivePotentialReg a) (phi6ZeroMode a) x = 0 :=
    fun x ↦ by simpa using hη₀.2.2.2 x
  have hz : ∀ x ≥ 0, η x = 0 := no_odd_eigenmode_lt_zero hV_cont hη₀.1 (phi6ZeroMode_zero a)
    (fun x hx ↦ (phi6ZeroMode_ne_zero_iff ha x).mpr hx.ne')
    hη₀_top hη₀'_top (fun x _ ↦ hη₀_sol x)
    hη.1 hη0 hη_top hη'_top (fun x _ ↦ hη.2.2.2 x) hlam
  obtain ⟨x, hx⟩ := hη.2.2.1
  rcases le_total 0 x with hx0 | hx0
  · exact hx (hz x hx0)
  · exact hx (by linarith [hodd x, hz (-x) (neg_nonneg.mpr hx0)])

/-- For every `-1 < a`, any finite-energy `L²` eigenmode of `phi6EffectivePotentialReg a` with
`lam ≤ 0` must have `lam = 0` and be a scalar multiple of `phi6ZeroMode a` (`main.tex:251`). -/
theorem phi6_finite_energy_eigenmode_le_zero {a lam : ℝ} {η : ℝ → ℝ}
    (ha : -1 < a) (hlam : lam ≤ 0)
    (hη : IsSchrodingerEigenmode (phi6EffectivePotentialReg a) η lam)
    (hfin : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      Integrable (bpsStaticEnergyDensity phi6Superpotential singularImpurity
        (phi6Solution a + ε • η)) volume) :
    lam = 0 ∧ ∃ c : ℝ, ∀ x, η x = c * phi6ZeroMode a x := by
  obtain ⟨_, hη0⟩ := phi6_finite_energy_eigenmode_odd ha hη hfin
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · refine ⟨rfl, deriv η 0 / deriv (phi6ZeroMode a) 0, fun x ↦ ?_⟩
    have hV_cont : Continuous (phi6EffectivePotentialReg a) :=
      (contDiff_phi6EffectivePotentialReg (n := 0) ha).continuous
    have hη₀ := isSchrodingerEigenmode_phi6ZeroMode ha
    have ha1 : 0 < a + 1 := by linarith
    have hd0 : deriv (phi6ZeroMode a) 0 ≠ 0 := by
      rw [deriv_phi6ZeroMode_zero ha]
      exact div_ne_zero (by norm_num) (mul_ne_zero ha1.ne' (Real.sqrt_pos.mpr ha1).ne')
    have h1 := eq_mul_schrodingerIVP_of_zero hV_cont hη.1 hη0 hη.2.2.2 x
    have h2 := eq_mul_schrodingerIVP_of_zero hV_cont hη₀.1 (phi6ZeroMode_zero a) hη₀.2.2.2 x
    rw [h1, h2]; field_simp [hd0]
  · exact False.elim (phi6_no_odd_eigenmode_lt_zero ha hlt hη hη0)

/-- Non-vacuity witness for `phi6_finite_energy_eigenmode_le_zero` for all `-1 < a`. -/
theorem phi6_finite_energy_eigenmode_le_zero_witness {a : ℝ} (ha : -1 < a) :
    IsSchrodingerEigenmode (phi6EffectivePotentialReg a) (phi6ZeroMode a) 0 ∧
      (∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        Integrable (bpsStaticEnergyDensity phi6Superpotential singularImpurity
          (phi6Solution a + ε • phi6ZeroMode a)) volume) :=
  ⟨isSchrodingerEigenmode_phi6ZeroMode ha,
    ⟨1, zero_lt_one, fun ε _ _ ↦
      integrable_bpsStaticEnergyDensity_phi6Solution_add_zeroMode ha ε⟩⟩

/-- **Large-`a` odd-mode growth**: for every `N : ℕ`, there exists `A₀ > 0`
such that for all `a ≥ A₀`, `phi6EffectivePotentialReg a` admits `N` strictly increasing
eigenvalues `0 = E 0 < E 1 < ... < E (N - 1) < 4` with odd `L²` eigenmodes. -/
theorem phi6_exists_many_odd_eigenmodes_of_large (N : ℕ) :
    ∃ A₀ > 0, ∀ a ≥ A₀, ∃ (E : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ),
      StrictMono E ∧ (∀ h0 : 0 < N, E ⟨0, h0⟩ = 0) ∧ (∀ k, E k < 4) ∧
        ∀ k, IsSchrodingerEigenmode (phi6EffectivePotentialReg a) (ψ k) (E k) ∧
          (∀ x, ψ k (-x) = -ψ k x) := by
  let R : ℝ := (N : ℝ) * Real.pi / Real.sqrt 2 + 1
  refine ⟨max 3 (Real.cosh (1 + R) ^ 2), by positivity, fun a ha ↦ ?_⟩
  have ha3 : 3 ≤ a := (le_max_left _ _).trans ha
  have ha_gt : -1 < a := by linarith
  have hη₀ := isSchrodingerEigenmode_phi6ZeroMode ha_gt
  have hR : (N : ℝ) * Real.pi / Real.sqrt (4 - 2) < R := by
    rw [show (4 - 2 : ℝ) = 2 by norm_num]; dsimp [R]; linarith
  have hwell : ∀ x ∈ Set.Icc (1 : ℝ) (1 + R), phi6EffectivePotentialReg a x ≤ 2 := fun x hx ↦ by
    let u := Real.cosh x ^ 2
    have hu1 : 1 ≤ u := by nlinarith [Real.one_le_cosh x]
    have hch_le : Real.cosh x ≤ Real.cosh (1 + R) := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by dsimp [R]; positivity)]
      exact hx.2)
    have hua : u ≤ a := (pow_le_pow_left₀ (Real.cosh_pos x).le hch_le 2).trans
      ((le_max_right 3 (Real.cosh (1 + R) ^ 2)).trans ha)
    have hau : 0 < a + u := add_pos (by linarith) (by positivity)
    have hnum : 3 * u ^ 2 - 12 * (a + 1) * u + 3 * a ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hua (by positivity : 0 ≤ 3 * u)]
    have hform : phi6EffectivePotentialReg a x =
        1 + (3 * u ^ 2 - 12 * (a + 1) * u + 3 * a) / (a + u) ^ 2 := by
      rw [phi6EffectivePotentialReg_apply]
      have hsh : Real.sinh x ^ 2 = u - 1 := by dsimp [u]; linarith [Real.cosh_sq_sub_sinh_sq x]
      rw [hsh]; field_simp [hau.ne']; ring
    rw [hform]
    linarith [div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg (a + u))]
  exact exists_distinct_odd_eigenmodes_of_well N
    (contDiff_phi6EffectivePotentialReg (n := 0) ha_gt).continuous
    (bdd_phi6EffectivePotentialReg ha_gt) (phi6EffectivePotentialReg_even a)
    (tendsto_phi6EffectivePotentialReg_atTop a) (by norm_num)
    hη₀.1 (phi6ZeroMode_zero a) (fun x hx ↦ (phi6ZeroMode_ne_zero_iff ha_gt x).mpr hx.ne')
    hη₀.2.1 (fun x ↦ by simpa using hη₀.2.2.2 x) (by norm_num) zero_le_one hR hwell

end Papers.arxiv_2406_18296
