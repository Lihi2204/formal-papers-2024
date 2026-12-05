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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2406_18296.BpsFramework
public import Papers.arxiv_2406_18296.SineGordon
public import Papers.arxiv_2406_18296.SturmSpectral

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Basic

/-!
# Linearized Spectral Theory of the Sine-Gordon BPS-Impurity Model

Formalization of the spectral half of Section 3.1 (`main.tex:162-203`, `278`, plus Erratum 2) of
Katarzyna Sławińska, *"Kink-kink solutions in BPS impurity models"* (`arXiv:2406.18296v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Effective Schrödinger potential `sgEffectivePotential`, regularized smooth potential
   `sgEffectivePotentialReg`, identification with `bpsLinearPotential` along `sgSolution`,
   evenness, boundedness, mass-threshold asymptotics, origin blow-up, and the zero mode
   `sgZeroMode` (`isSchrodingerEigenmode_sgZeroMode`, `hasDerivAt_param_sgSolution`).
2. Pöschl–Teller limit `a = 1` (`sgEffectivePotentialReg_one`, `sgNegMode`,
   `isSchrodingerEigenmode_sgNegMode`, `sgNegMode_infinite_energy`), Erratum 2 refutation
   (`erratum_sg_neg_mode_cosh_false`), finite-energy parity obstruction
   (`sg_even_mode_infinite_energy`), and Darboux spectral uniqueness below the mass threshold
   (`darbouxPotential_sgZeroMode`, `sg_no_other_odd_eigenmode_le_threshold`,
   `sg_finite_energy_eigenmode_eq_zeroMode`).
-/

public section

namespace Papers.arxiv_2406_18296

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Effective Potential and Zero Mode (`main.tex:164-179`) -/

/-- Exact effective Schrödinger potential from `main.tex:172`. -/
noncomputable def sgEffectivePotential (a x : ℝ) : ℝ :=
  -(1 / Real.sinh x ^ 2) * ((a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2)) +
    2 * (Real.cosh x ^ 2 / Real.sinh x ^ 2) *
      (((a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2)) ^ 2 - 1 / 2)

/-- Definitional formula for `sgEffectivePotential`. -/
theorem sgEffectivePotential_def (a x : ℝ) :
    sgEffectivePotential a x =
      -(1 / Real.sinh x ^ 2) * ((a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2)) +
        2 * (Real.cosh x ^ 2 / Real.sinh x ^ 2) *
          (((a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2)) ^ 2 - 1 / 2) := by rfl

/-- Pointwise evaluation of `sgEffectivePotential`. -/
@[simp] theorem sgEffectivePotential_apply (a x : ℝ) :
    sgEffectivePotential a x =
      -(1 / Real.sinh x ^ 2) * ((a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2)) +
        2 * (Real.cosh x ^ 2 / Real.sinh x ^ 2) *
          (((a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2)) ^ 2 - 1 / 2) := by rfl

/-- Globally smooth regularized effective potential on all of `ℝ`. -/
noncomputable def sgEffectivePotentialReg (a x : ℝ) : ℝ :=
  1 + (-6 * a ^ 2 + (2 - 8 * a ^ 2) * Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) ^ 2

/-- Definitional formula for `sgEffectivePotentialReg`. -/
theorem sgEffectivePotentialReg_def (a : ℝ) :
    sgEffectivePotentialReg a = fun x ↦
      1 + (-6 * a ^ 2 + (2 - 8 * a ^ 2) * Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) ^ 2 :=
  by rfl

/-- Pointwise evaluation of `sgEffectivePotentialReg`. -/
@[simp] theorem sgEffectivePotentialReg_apply (a x : ℝ) :
    sgEffectivePotentialReg a x =
      1 + (-6 * a ^ 2 + (2 - 8 * a ^ 2) * Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) ^ 2 :=
  by rfl

/-- Equivalence of `sgEffectivePotential` and `sgEffectivePotentialReg` away from `x = 0`. -/
theorem sgEffectivePotential_eq_reg (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    sgEffectivePotential a x = sgEffectivePotentialReg a x := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hch : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [sgEffectivePotential_apply, sgEffectivePotentialReg_apply]
  by_cases ha : a = 0
  · subst ha
    have hdiv : (0 ^ 2 - Real.sinh x ^ 2) / (0 ^ 2 + Real.sinh x ^ 2) = -1 := by
      field_simp [hsh]; ring
    rw [hdiv]
    field_simp [hsh]; rw [hch]; ring
  · have hden : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
    field_simp [hsh, hden]
    rw [hch]; ring

/-- Trigonometric form of `bpsLinearPotential` along `sgSolution a` (`main.tex:164`). -/
theorem bpsLinearPotential_sgSolution_eq_trig (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    bpsLinearPotential sgSuperpotential singularImpurity (sgSolution a) x =
      -(1 / Real.sinh x ^ 2) * Real.cos (sgSolution a x / 2) +
        Real.coth x ^ 2 * Real.cos (sgSolution a x) := by
  rw [bpsLinearPotential_eq (contDiff_sgSuperpotential.contDiffAt), singularImpurity_def,
    Real.deriv_coth hx, deriv_sgSuperpotential, deriv_deriv_sgSuperpotential,
    sgSuperpotential_apply]
  have hcos : Real.cos (sgSolution a x) =
      Real.cos (sgSolution a x / 2) ^ 2 - Real.sin (sgSolution a x / 2) ^ 2 := by
    conv_lhs =>
      rw [show sgSolution a x = 2 * (sgSolution a x / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (sgSolution a x / 2)]
  rw [hcos]; ring

/-- Chain identifying `bpsLinearPotential` of `sgSolution a` with `main.tex:164,172` and
`sgEffectivePotentialReg a` for `a ≠ 0`, `x ≠ 0`. -/
theorem bpsLinearPotential_sgSolution {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    bpsLinearPotential sgSuperpotential singularImpurity (sgSolution a) x =
        -(1 / Real.sinh x ^ 2) * Real.cos (sgSolution a x / 2) +
          Real.coth x ^ 2 * Real.cos (sgSolution a x) ∧
      -(1 / Real.sinh x ^ 2) * Real.cos (sgSolution a x / 2) +
          Real.coth x ^ 2 * Real.cos (sgSolution a x) = sgEffectivePotential a x ∧
      sgEffectivePotential a x = sgEffectivePotentialReg a x := by
  refine ⟨bpsLinearPotential_sgSolution_eq_trig a hx, ?_, sgEffectivePotential_eq_reg a hx⟩
  have hcos_full : Real.cos (sgSolution a x) =
      2 * Real.cos (sgSolution a x / 2) ^ 2 - 1 := by
    conv_lhs =>
      rw [show sgSolution a x = 2 * (sgSolution a x / 2) by ring, Real.cos_two_mul]
  rw [hcos_full, cos_sgSolution_div_two ha x, Real.coth_def, sgEffectivePotential_apply]
  ring

/-- Smoothness of `sgEffectivePotentialReg a` for `a ≠ 0`. -/
theorem contDiff_sgEffectivePotentialReg {a : ℝ} (ha : a ≠ 0) {n : ℕ∞ω} :
    ContDiff ℝ n (sgEffectivePotentialReg a) := by
  rw [sgEffectivePotentialReg_def]
  refine contDiff_const.add (ContDiff.div ?_ ?_ fun x ↦ by positivity)
  · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sinh.pow 2))
  · exact (contDiff_const.add (Real.contDiff_sinh.pow 2)).pow 2

/-- Continuity of `sgEffectivePotentialReg a` for `a ≠ 0`. -/
theorem continuous_sgEffectivePotentialReg {a : ℝ} (ha : a ≠ 0) :
    Continuous (sgEffectivePotentialReg a) :=
  (contDiff_sgEffectivePotentialReg ha (n := 0)).continuous

/-- Even parity of `sgEffectivePotentialReg a`. -/
theorem sgEffectivePotentialReg_even (a x : ℝ) :
    sgEffectivePotentialReg a (-x) = sgEffectivePotentialReg a x := by
  simp [sgEffectivePotentialReg_apply]

/-- Uniform boundedness of `sgEffectivePotentialReg a` for `a ≠ 0`. -/
theorem bdd_sgEffectivePotentialReg {a : ℝ} (ha : a ≠ 0) :
    ∃ M : ℝ, ∀ x : ℝ, |sgEffectivePotentialReg a x| ≤ M := by
  refine ⟨1 + (6 / a ^ 2 + |2 - 8 * a ^ 2| / a ^ 2), fun x ↦ ?_⟩
  rw [sgEffectivePotentialReg_apply]
  let s := Real.sinh x ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hD : a ^ 2 ≤ a ^ 2 + s := le_add_of_nonneg_right hs
  have hsD : s ≤ a ^ 2 + s := le_add_of_nonneg_left ha2.le
  have h1 : 6 * a ^ 2 / (a ^ 2 + s) ^ 2 ≤ 6 / a ^ 2 := by
    calc 6 * a ^ 2 / (a ^ 2 + s) ^ 2 ≤ 6 * a ^ 2 / (a ^ 2) ^ 2 := by gcongr
      _ = 6 / a ^ 2 := by field_simp [ha]
  have h2 : |2 - 8 * a ^ 2| * s / (a ^ 2 + s) ^ 2 ≤ |2 - 8 * a ^ 2| / a ^ 2 := by
    calc |2 - 8 * a ^ 2| * s / (a ^ 2 + s) ^ 2
        ≤ |2 - 8 * a ^ 2| * (a ^ 2 + s) / (a ^ 2 + s) ^ 2 := by gcongr
      _ = |2 - 8 * a ^ 2| / (a ^ 2 + s) := by field_simp [(by positivity : a ^ 2 + s ≠ 0)]
      _ ≤ |2 - 8 * a ^ 2| / a ^ 2 := by gcongr
  calc |1 + (-6 * a ^ 2 + (2 - 8 * a ^ 2) * s) / (a ^ 2 + s) ^ 2|
      ≤ |1| + |(-6 * a ^ 2 + (2 - 8 * a ^ 2) * s) / (a ^ 2 + s) ^ 2| := abs_add_le _ _
    _ ≤ 1 + (|-(6 * a ^ 2)| + |(2 - 8 * a ^ 2) * s|) / (a ^ 2 + s) ^ 2 := by
        rw [abs_one, abs_div, abs_of_nonneg (sq_nonneg (a ^ 2 + s)),
          show (-6 : ℝ) * a ^ 2 = -(6 * a ^ 2) by ring]
        gcongr; exact abs_add_le _ _
    _ = 1 + (6 * a ^ 2 / (a ^ 2 + s) ^ 2 + |2 - 8 * a ^ 2| * s / (a ^ 2 + s) ^ 2) := by
        rw [abs_neg, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hs, add_div]
    _ ≤ 1 + (6 / a ^ 2 + |2 - 8 * a ^ 2| / a ^ 2) := by linarith

private lemma tendsto_sinh_atTop_spec : Tendsto Real.sinh atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 0 (Real.log (2 * B + 2)), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : Real.log (2 * B + 2) ≤ x := le_trans (le_max_right _ _) hx
  have hexp_neg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_ge : 2 * B + 2 ≤ Real.exp x := by
    by_cases hB : 2 * B + 2 ≤ 0
    · exact hB.trans (Real.exp_pos x).le
    · push Not at hB
      exact (Real.exp_log hB).symm.trans_le (Real.exp_le_exp.mpr hx1)
  rw [Real.sinh_eq]; linarith

/-- Mass-threshold asymptotic: `sgEffectivePotentialReg a x → 1` as `x → +∞`. -/
theorem tendsto_sgEffectivePotentialReg_atTop (a : ℝ) :
    Tendsto (sgEffectivePotentialReg a) atTop (𝓝 1) := by
  have hs2 : Tendsto (fun x : ℝ ↦ Real.sinh x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_sinh_atTop_spec
  have hinv : Tendsto (fun x : ℝ ↦ (Real.sinh x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs2
  have hnum : Tendsto (fun x : ℝ ↦ (-6 * a ^ 2) * (Real.sinh x ^ 2)⁻¹ ^ 2 +
      (2 - 8 * a ^ 2) * (Real.sinh x ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
      ((tendsto_const_nhds (x := -6 * a ^ 2)).mul (hinv.pow 2)).add
        ((tendsto_const_nhds (x := 2 - 8 * a ^ 2)).mul hinv)
  have hden : Tendsto (fun x : ℝ ↦ (a ^ 2 * (Real.sinh x ^ 2)⁻¹ + 1) ^ 2) atTop (𝓝 1) := by
    simpa only [mul_zero, zero_add, one_pow] using
      (((tendsto_const_nhds (x := a ^ 2)).mul hinv).add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
  have hquot : Tendsto (fun x : ℝ ↦ ((-6 * a ^ 2) * (Real.sinh x ^ 2)⁻¹ ^ 2 +
      (2 - 8 * a ^ 2) * (Real.sinh x ^ 2)⁻¹) /
      (a ^ 2 * (Real.sinh x ^ 2)⁻¹ + 1) ^ 2) atTop (𝓝 0) := by
    have h := hnum.div hden one_ne_zero
    rw [zero_div] at h
    exact h.congr fun _ ↦ rfl
  have hev : (fun x : ℝ ↦ 1 + ((-6 * a ^ 2) * (Real.sinh x ^ 2)⁻¹ ^ 2 +
      (2 - 8 * a ^ 2) * (Real.sinh x ^ 2)⁻¹) / (a ^ 2 * (Real.sinh x ^ 2)⁻¹ + 1) ^ 2) =ᶠ[atTop]
      sgEffectivePotentialReg a := by
    filter_upwards [hs2 (Ioi_mem_atTop (0 : ℝ))] with x hx
    have hsx : Real.sinh x ≠ 0 := fun h ↦ (mem_Ioi.mp hx).ne' (by simp [h])
    have hdx : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
    rw [sgEffectivePotentialReg_apply]; field_simp [hsx, hdx]
  have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hquot
  rw [add_zero] at hadd
  exact (hadd.congr fun _ ↦ rfl).congr' hev

/-- Value at the origin: `sgEffectivePotentialReg a 0 = 1 - 6 / a ^ 2` for `a ≠ 0`. -/
theorem sgEffectivePotentialReg_zero {a : ℝ} (ha : a ≠ 0) :
    sgEffectivePotentialReg a 0 = 1 - 6 / a ^ 2 := by
  rw [sgEffectivePotentialReg_apply, Real.sinh_zero]
  field_simp [ha]; ring

/-- Potential well depth diverges as `a → 0` (`main.tex:175`). -/
theorem tendsto_sgEffectivePotentialReg_zero_atBot :
    Tendsto (fun a ↦ sgEffectivePotentialReg a 0) (𝓝[≠] 0) atBot := by
  have hev : (fun a : ℝ ↦ 1 - 6 / a ^ 2) =ᶠ[𝓝[≠] 0] fun a ↦ sgEffectivePotentialReg a 0 :=
    eventually_nhdsWithin_of_forall fun a ha ↦
      (sgEffectivePotentialReg_zero (mem_compl_singleton_iff.mp ha)).symm
  refine Tendsto.congr' hev ?_
  have hlim0 : Tendsto (fun a : ℝ ↦ a ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun a : ℝ ↦ a ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hsq : Tendsto (fun a : ℝ ↦ a ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim0, eventually_nhdsWithin_of_forall
      fun a ha ↦ sq_pos_of_ne_zero (mem_compl_singleton_iff.mp ha)⟩
  have hdiv : Tendsto (fun a : ℝ ↦ 6 / a ^ 2) (𝓝[≠] 0) atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop (by norm_num : (0 : ℝ) < 6)).congr
      (fun a ↦ ?_)
    dsimp [Function.comp_def]; rw [← div_eq_mul_inv]
  rw [tendsto_atBot]
  intro B
  filter_upwards [hdiv (Ici_mem_atTop (1 - B))] with a ha
  linarith [mem_Ici.mp ha]

/-- Separated-kink well limit (`main.tex:175`): for `a = cosh R` as `R → +∞`, shifting to the
kink at `+R` (`x - R`) recovers the single sine-Gordon kink potential `1 - 2 / cosh^2 x`. -/
theorem tendsto_sgEffectivePotentialReg_cosh_sub_atTop (x : ℝ) :
    Tendsto (fun R ↦ sgEffectivePotentialReg (Real.cosh R) (x - R)) atTop
      (𝓝 (1 - 2 / Real.cosh x ^ 2)) := by
  have hinv : Tendsto (fun R : ℝ ↦ (Real.cosh R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop
  have hu : Tendsto (fun R : ℝ ↦ Real.sinh (x - R) / Real.cosh R) atTop
      (𝓝 (-Real.exp (-x))) := by
    have heq : (fun R : ℝ ↦ Real.sinh (x - R) / Real.cosh R) =
        fun R ↦ Real.sinh x - Real.cosh x * Real.tanh R := funext fun R ↦ by
      rw [Real.sinh_sub, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos R).ne']
    rw [heq, show -Real.exp (-x) = Real.sinh x - Real.cosh x * 1 by
      linarith [Real.cosh_sub_sinh x]]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul Real.tendsto_tanh_atTop)
  have hpot : (fun R : ℝ ↦ sgEffectivePotentialReg (Real.cosh R) (x - R)) =
      fun R ↦ 1 + (-6 * (Real.cosh R)⁻¹ ^ 2 +
        (2 * (Real.cosh R)⁻¹ ^ 2 - 8) * (Real.sinh (x - R) / Real.cosh R) ^ 2) /
        (1 + (Real.sinh (x - R) / Real.cosh R) ^ 2) ^ 2 := funext fun R ↦ by
    rw [sgEffectivePotentialReg_apply]; field_simp [(Real.cosh_pos R).ne']
  have hlim : 1 + (-6 * (0 : ℝ) ^ 2 + (2 * (0 : ℝ) ^ 2 - 8) * (-Real.exp (-x)) ^ 2) /
      (1 + (-Real.exp (-x)) ^ 2) ^ 2 = 1 - 2 / Real.cosh x ^ 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have h1 : (Real.exp x + (Real.exp x)⁻¹) / 2 ≠ 0 := by positivity
    field_simp [hexp, h1]; ring
  rw [hpot, ← hlim]
  refine tendsto_const_nhds.add (Tendsto.div ?_ ?_ (by positivity))
  · exact ((tendsto_const_nhds.mul (hinv.pow 2)).add
      (((tendsto_const_nhds.mul (hinv.pow 2)).sub tendsto_const_nhds).mul (hu.pow 2)))
  · exact (tendsto_const_nhds.add (hu.pow 2)).pow 2

/-- Separated-kink well limit (`main.tex:175`): for `a = cosh R` as `R → +∞`, shifting to the
kink at `-R` (`x + R`) recovers the single sine-Gordon kink potential `1 - 2 / cosh^2 x`. -/
theorem tendsto_sgEffectivePotentialReg_cosh_add_atTop (x : ℝ) :
    Tendsto (fun R ↦ sgEffectivePotentialReg (Real.cosh R) (x + R)) atTop
      (𝓝 (1 - 2 / Real.cosh x ^ 2)) := by
  rw [← Real.cosh_neg x]
  refine (tendsto_sgEffectivePotentialReg_cosh_sub_atTop (-x)).congr fun R ↦ ?_
  rw [← sgEffectivePotentialReg_even (Real.cosh R) (x + R), neg_add, sub_eq_add_neg]

/-- Canonical zero mode $\eta_0(x; a) = -4 \sinh x / (a^2 + \sinh^2 x)$ (`main.tex:179`). -/
noncomputable def sgZeroMode (a x : ℝ) : ℝ := -4 * Real.sinh x / (a ^ 2 + Real.sinh x ^ 2)

/-- Definitional formula for `sgZeroMode`. -/
theorem sgZeroMode_def (a : ℝ) :
    sgZeroMode a = fun x ↦ -4 * Real.sinh x / (a ^ 2 + Real.sinh x ^ 2) := by rfl

/-- Pointwise evaluation of `sgZeroMode`. -/
@[simp] theorem sgZeroMode_apply (a x : ℝ) :
    sgZeroMode a x = -4 * Real.sinh x / (a ^ 2 + Real.sinh x ^ 2) := by rfl

/-- At `a = 1`, `sgZeroMode 1 x = -4 * sinh x / cosh^2 x` (`main.tex:186`). -/
theorem sgZeroMode_one_eq (x : ℝ) : sgZeroMode 1 x = -4 * Real.sinh x / Real.cosh x ^ 2 := by
  rw [sgZeroMode_apply, show (1 : ℝ) ^ 2 + Real.sinh x ^ 2 = Real.cosh x ^ 2 by
    linarith [Real.cosh_sq_sub_sinh_sq x]]

/-- Odd parity of `sgZeroMode a`. -/
theorem sgZeroMode_neg (a x : ℝ) : sgZeroMode a (-x) = -sgZeroMode a x := by
  simp [sgZeroMode_apply, neg_div]

/-- `sgZeroMode a 0 = 0`. -/
theorem sgZeroMode_zero (a : ℝ) : sgZeroMode a 0 = 0 := by
  simp [sgZeroMode_apply]

/-- For `a ≠ 0`, `sgZeroMode a x ≠ 0 ↔ x ≠ 0`. -/
theorem sgZeroMode_ne_zero_iff {a x : ℝ} (ha : a ≠ 0) : sgZeroMode a x ≠ 0 ↔ x ≠ 0 := by
  rw [sgZeroMode_apply, ne_eq, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
    or_iff_right (by norm_num), ← ne_eq, Real.sinh_ne_zero]

/-- Smoothness of `sgZeroMode a` for `a ≠ 0`. -/
theorem contDiff_sgZeroMode {a : ℝ} (ha : a ≠ 0) {n : ℕ∞ω} : ContDiff ℝ n (sgZeroMode a) := by
  rw [sgZeroMode_def]
  exact (contDiff_const.mul Real.contDiff_sinh).div
    (contDiff_const.add (Real.contDiff_sinh.pow 2)) (fun _ ↦ by positivity)

/-- Derivative with respect to the modulus `a` equals `sgZeroMode a x` (`main.tex:179`). -/
theorem hasDerivAt_param_sgSolution {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun b ↦ sgSolution b x) (sgZeroMode a x) a := by
  simp_rw [sgSolution_apply]
  have hq : HasDerivAt (fun b ↦ Real.sinh x / b) (-Real.sinh x / a ^ 2) a := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv ha).const_mul (Real.sinh x)
  refine ((hq.arctan).const_mul 4).congr_deriv ?_
  rw [sgZeroMode_apply]
  have hden : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
  field_simp [ha, hden]

private lemma deriv_sgZeroMode_eq {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (sgZeroMode a)
      (-4 * Real.cosh x * (a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) ^ 2) x := by
  rw [sgZeroMode_def]
  have hd : HasDerivAt (fun t ↦ a ^ 2 + Real.sinh t ^ 2) (2 * Real.sinh x * Real.cosh x) x := by
    simpa [mul_assoc] using (((Real.hasDerivAt_sinh x).pow 2).const_add (a ^ 2)).congr_deriv
      (by ring)
  refine (((Real.hasDerivAt_sinh x).const_mul (-4)).div hd (by positivity)).congr_deriv ?_
  have hden : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Origin slope `deriv (sgZeroMode a) 0 = -4 / a ^ 2 ≠ 0` (`a ≠ 0`). -/
theorem deriv_sgZeroMode_zero {a : ℝ} (ha : a ≠ 0) :
    deriv (sgZeroMode a) 0 = -4 / a ^ 2 := by
  rw [(deriv_sgZeroMode_eq ha 0).deriv, Real.cosh_zero, Real.sinh_zero]
  field_simp [ha]; ring

private lemma integrable_inv_cosh_sq :
    Integrable (fun x : ℝ ↦ 1 / Real.cosh x ^ 2) volume := by
  refine integrable_of_intervalIntegral_norm_bounded 2
    (fun R ↦ ((continuous_const.div (Real.continuous_cosh.pow 2)
      (fun x ↦ pow_ne_zero 2 (Real.cosh_pos x).ne')).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id (Eventually.of_forall fun R ↦ ?_)
  have hnorm : ∫ x in (-R)..R, ‖1 / Real.cosh x ^ 2‖ = ∫ x in (-R)..R, 1 / Real.cosh x ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ∫ x in (-R)..R, ‖1 / Real.cosh x ^ 2‖ ≤ 2
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_tanh x)
    ((continuous_const.div (Real.continuous_cosh.pow 2)
      (fun x ↦ pow_ne_zero 2 (Real.cosh_pos x).ne')).intervalIntegrable _ _)]
  have hbd : ∀ t : ℝ, |Real.tanh t| ≤ 1 := fun t ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
      div_le_one (Real.cosh_pos t)]
    have hcs1 := Real.cosh_add_sinh t
    have hcs2 := Real.cosh_sub_sinh t
    have he1 := Real.exp_pos t
    have he2 := Real.exp_pos (-t)
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).le
  linarith [(abs_le.mp (hbd R)).2, (abs_le.mp (hbd (-R))).1]

/-- `sgZeroMode a` is a genuine `L²` zero mode of `sgEffectivePotentialReg a` for `a ≠ 0`. -/
theorem isSchrodingerEigenmode_sgZeroMode {a : ℝ} (ha : a ≠ 0) :
    IsSchrodingerEigenmode (sgEffectivePotentialReg a) (sgZeroMode a) 0 := by
  refine ⟨contDiff_sgZeroMode ha, ?_,
    ⟨1, (sgZeroMode_ne_zero_iff ha).mpr one_ne_zero⟩, fun x ↦ ?_⟩
  · have hcont := (contDiff_sgZeroMode ha (n := 0)).continuous
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    let m := min (a ^ 2) 1
    have hm : 0 < m := lt_min (sq_pos_of_ne_zero ha) one_pos
    refine (integrable_inv_cosh_sq.const_mul (16 / m ^ 2)).mono'
      (hcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sgZeroMode_apply]
    have hch2 : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have hDm : m * Real.cosh x ^ 2 ≤ a ^ 2 + Real.sinh x ^ 2 := by
      rw [← hch2]
      nlinarith [min_le_left (a ^ 2) 1, min_le_right (a ^ 2) 1, sq_nonneg (Real.sinh x)]
    have hsh_le : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [div_pow]
    calc (-4 * Real.sinh x) ^ 2 / (a ^ 2 + Real.sinh x ^ 2) ^ 2
        = 16 * Real.sinh x ^ 2 / (a ^ 2 + Real.sinh x ^ 2) ^ 2 := by ring
      _ ≤ 16 * Real.cosh x ^ 2 / (m * Real.cosh x ^ 2) ^ 2 := by gcongr
      _ = 16 / m ^ 2 * (1 / Real.cosh x ^ 2) := by
          field_simp [hm.ne', (Real.cosh_pos x).ne']
  · rw [zero_mul, ODE.schrodingerOp_apply]
    have hd1 : deriv (sgZeroMode a) = fun t ↦
        -4 * Real.cosh t * (a ^ 2 - Real.sinh t ^ 2) / (a ^ 2 + Real.sinh t ^ 2) ^ 2 :=
      funext fun t ↦ (deriv_sgZeroMode_eq ha t).deriv
    have hnum : HasDerivAt (fun t ↦ -4 * Real.cosh t * (a ^ 2 - Real.sinh t ^ 2))
        (-4 * Real.sinh x * (a ^ 2 - Real.sinh x ^ 2) +
          (-4 * Real.cosh x) * (-2 * Real.sinh x * Real.cosh x)) x := by
      have h1 := (Real.hasDerivAt_cosh x).const_mul (-4)
      have h2 : HasDerivAt (fun t ↦ a ^ 2 - Real.sinh t ^ 2) (-2 * Real.sinh x * Real.cosh x) x :=
        ((hasDerivAt_const x (a ^ 2)).sub ((Real.hasDerivAt_sinh x).pow 2)).congr_deriv (by ring)
      exact h1.mul h2
    have hden : HasDerivAt (fun t ↦ (a ^ 2 + Real.sinh t ^ 2) ^ 2)
        (2 * (a ^ 2 + Real.sinh x ^ 2) * (2 * Real.sinh x * Real.cosh x)) x := by
      have hi : HasDerivAt (fun t ↦ a ^ 2 + Real.sinh t ^ 2) (2 * Real.sinh x * Real.cosh x) x :=
        ((hasDerivAt_const x (a ^ 2)).add ((Real.hasDerivAt_sinh x).pow 2)).congr_deriv (by ring)
      exact (hi.pow 2).congr_deriv (by ring)
    have hdd : deriv (deriv (sgZeroMode a)) x =
        ((-4 * Real.sinh x * (a ^ 2 - Real.sinh x ^ 2) +
            (-4 * Real.cosh x) * (-2 * Real.sinh x * Real.cosh x)) *
          (a ^ 2 + Real.sinh x ^ 2) ^ 2 -
          (-4 * Real.cosh x * (a ^ 2 - Real.sinh x ^ 2)) *
            (2 * (a ^ 2 + Real.sinh x ^ 2) * (2 * Real.sinh x * Real.cosh x))) /
          ((a ^ 2 + Real.sinh x ^ 2) ^ 2) ^ 2 := by
      rw [hd1]; exact (hnum.div hden (by positivity)).deriv
    have hch : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hdd, sgEffectivePotentialReg_apply, sgZeroMode_apply]
    have hD : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
    field_simp [hD]
    rw [show Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 from hch]
    ring

/-- Away from `x = 0`, `sgZeroMode a` solves the linearized BPS Schrödinger operator with
potential `bpsLinearPotential sgSuperpotential singularImpurity (sgSolution a)`. -/
theorem sgZeroMode_solves_bpsLinear {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    ODE.schrodingerOp (bpsLinearPotential sgSuperpotential singularImpurity (sgSolution a))
      (sgZeroMode a) x = 0 := by
  have hpot := bpsLinearPotential_sgSolution ha hx
  have heq : bpsLinearPotential sgSuperpotential singularImpurity (sgSolution a) x =
      sgEffectivePotentialReg a x := hpot.1.trans (hpot.2.1.trans hpot.2.2)
  rw [ODE.schrodingerOp_congr heq EventuallyEq.rfl]
  simpa using (isSchrodingerEigenmode_sgZeroMode ha).2.2.2 x

/-! ### 2. Pöschl–Teller `a = 1`, Erratum 2, Finite-Energy Parity & Spectral Exclusivity -/

/-- At `a = 1`, `sgEffectivePotentialReg 1` reduces to the $\lambda = 2$ Pöschl–Teller
potential $1 - 6 / \cosh^2 x$ (`main.tex:184`). -/
theorem sgEffectivePotentialReg_one (x : ℝ) :
    sgEffectivePotentialReg 1 x = 1 - 6 / Real.cosh x ^ 2 := by
  rw [sgEffectivePotentialReg_apply]
  have h1 : (1 : ℝ) + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [one_pow, h1]; field_simp [(Real.cosh_pos x).ne']
  rw [show Real.cosh x ^ 4 = (Real.cosh x ^ 2) ^ 2 by ring, ← h1]; ring

/-- True negative bound-state mode $\eta_{-1}(x) = 1 / \cosh^2 x$ at `a = 1`
(repairing the `1 / cosh x` typo in `main.tex:186`). -/
noncomputable def sgNegMode (x : ℝ) : ℝ := 1 / Real.cosh x ^ 2

/-- Definitional formula for `sgNegMode`. -/
theorem sgNegMode_def : sgNegMode = fun x ↦ 1 / Real.cosh x ^ 2 := by rfl

/-- Pointwise evaluation of `sgNegMode`. -/
@[simp] theorem sgNegMode_apply (x : ℝ) : sgNegMode x = 1 / Real.cosh x ^ 2 := by rfl

/-- `sgNegMode 0 = 1`. -/
theorem sgNegMode_zero : sgNegMode 0 = 1 := by simp [sgNegMode_apply]

/-- `sgNegMode` is a genuine `L²` eigenmode of `sgEffectivePotentialReg 1` with `lam = -3`. -/
theorem isSchrodingerEigenmode_sgNegMode :
    IsSchrodingerEigenmode (sgEffectivePotentialReg 1) sgNegMode (-3) := by
  refine ⟨?_, ?_, ⟨0, by simp⟩, fun x ↦ ?_⟩
  · rw [sgNegMode_def]
    exact contDiff_const.div (Real.contDiff_cosh.pow 2)
      (fun x ↦ pow_ne_zero 2 (Real.cosh_pos x).ne')
  · have hcont : Continuous sgNegMode := by
      rw [sgNegMode_def]
      exact continuous_const.div (Real.continuous_cosh.pow 2)
        (fun x ↦ pow_ne_zero 2 (Real.cosh_pos x).ne')
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    refine integrable_inv_cosh_sq.mono' (hcont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sgNegMode_apply, div_pow, one_pow]
    have hch1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have hch_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hpow : Real.cosh x ^ 2 ≤ (Real.cosh x ^ 2) ^ 2 :=
      le_self_pow₀ (by nlinarith) (by norm_num)
    gcongr
  · rw [funext sgEffectivePotentialReg_one, sgNegMode_def]
    exact erratum_mode_rhs_sq_false.1 x

private lemma sg_not_integrable_of_min {f : ℝ → ℝ} {r : ℝ}
    (h : ¬ IntegrableOn f (Set.Ioo (-(min r 1)) (min r 1)) volume) :
    ¬ IntegrableOn f (Set.Ioo (-r) r) volume ∧ ¬ Integrable f volume :=
  ⟨fun hint ↦ h (hint.mono_set (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
    (min_le_left _ _))), fun hint ↦ h hint.integrableOn⟩

private lemma sg_superpotential_nz_near_zero :
    ∃ δ > 0, ∀ y : ℝ, 0 < |y| → |y| < δ → sgSuperpotential y ≠ 0 :=
  ⟨2 * Real.pi, by positivity, fun _ hy1 hy2 ↦ sgSuperpotential_ne_zero_of_abs_lt hy1 hy2⟩

private lemma sg_perturb_infinite_energy {a : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (hη0 : η 0 ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ¬ IntegrableOn
          (bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • η))
          (Set.Ioo (-r) r) volume ∧
        ¬ Integrable
          (bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • η))
          volume := by
  obtain ⟨ε₀, hε₀, hnot⟩ := not_integrableOn_bps_perturb_coth_of_ne_zero (W := sgSuperpotential)
    (φ := sgSolution a) (η := η) (r := min r 1) (lt_min hr one_pos)
    (contDiff_sgSolution a).contDiffAt (sgSolution_zero a) (hη.contDiffAt.of_le (by norm_num))
    hη0 (contDiff_sgSuperpotential (n := 0)).continuous sg_superpotential_nz_near_zero
  exact ⟨ε₀, hε₀, fun ε h1 h2 ↦ sg_not_integrable_of_min (hnot ε h1 h2)⟩

/-- `sgNegMode` violates finite static BPS energy under small perturbations of `sgSolution 1`. -/
theorem sgNegMode_infinite_energy {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ¬ IntegrableOn
          (bpsStaticEnergyDensity sgSuperpotential singularImpurity
            (sgSolution 1 + ε • sgNegMode))
          (Set.Ioo (-r) r) volume ∧
        ¬ Integrable
          (bpsStaticEnergyDensity sgSuperpotential singularImpurity
            (sgSolution 1 + ε • sgNegMode))
          volume :=
  sg_perturb_infinite_energy isSchrodingerEigenmode_sgNegMode.1 (by simp) hr

/-- **Erratum 2 (`main.tex:186`)**: for any `c ≠ 0` and any eigenvalue `ωsq : ℝ`, `c / Real.cosh`
is NOT an eigenfunction of `ODE.schrodingerOp (sgEffectivePotentialReg 1)`. -/
theorem erratum_sg_neg_mode_cosh_false {c : ℝ} (hc : c ≠ 0) (ωsq : ℝ) :
    ¬ ∀ x : ℝ, ODE.schrodingerOp (sgEffectivePotentialReg 1) (fun t ↦ c / Real.cosh t) x =
      ωsq * (c / Real.cosh x) := by
  intro h
  have hval : ∀ x : ℝ, ODE.schrodingerOp (sgEffectivePotentialReg 1) (fun t ↦ 1 / Real.cosh t) x =
      -4 / Real.cosh x ^ 3 := fun x ↦ by
    have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hd1 : deriv (fun t ↦ 1 / Real.cosh t) = fun t ↦ -Real.sinh t / Real.cosh t ^ 2 :=
      funext fun t ↦ by
        rw [show (fun s ↦ 1 / Real.cosh s) = (Real.cosh)⁻¹ from funext fun _ ↦ one_div _]
        simpa using ((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').deriv
    have hnum : HasDerivAt (fun t ↦ -Real.sinh t) (-Real.cosh x) x :=
      (Real.hasDerivAt_sinh x).neg
    have hden : HasDerivAt (fun t ↦ Real.cosh t ^ 2) (2 * Real.cosh x * Real.sinh x) x :=
      ((Real.hasDerivAt_cosh x).pow 2).congr_deriv (by ring)
    have hd2 : deriv (deriv (fun t ↦ 1 / Real.cosh t)) x =
        (-Real.cosh x * Real.cosh x ^ 2 - (-Real.sinh x) * (2 * Real.cosh x * Real.sinh x)) /
          (Real.cosh x ^ 2) ^ 2 :=
      hd1 ▸ (hnum.div hden (pow_ne_zero 2 hch)).deriv
    rw [ODE.schrodingerOp_apply, sgEffectivePotentialReg_one, hd2]
    have hsh : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    field_simp [hch]
    rw [hsh]; ring
  have hmul : ∀ x : ℝ, (fun t ↦ c / Real.cosh t) x = c * (1 / Real.cosh x) := fun x ↦ by ring
  have h0 := h 0
  have h1 := h 1
  rw [show (fun t ↦ c / Real.cosh t) = fun t ↦ c * (1 / Real.cosh t) from funext hmul,
    ODE.schrodingerOp_smul, hval 0, Real.cosh_zero] at h0
  rw [show (fun t ↦ c / Real.cosh t) = fun t ↦ c * (1 / Real.cosh t) from funext hmul,
    ODE.schrodingerOp_smul, hval 1] at h1
  have hω : ωsq = -4 := by
    have h0' : c * (-4 : ℝ) = c * ωsq := by linarith [h0]
    exact (mul_left_cancel₀ hc h0').symm
  rw [hω] at h1
  have h1' : c * (-4 / Real.cosh 1 ^ 3) = c * (-4 / Real.cosh 1) := by
    calc c * (-4 / Real.cosh 1 ^ 3) = -4 * (c / Real.cosh 1) := h1
      _ = c * (-4 / Real.cosh 1) := by ring
  have h1'' := mul_left_cancel₀ hc h1'
  have hch1 : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have hsq : Real.cosh 1 ^ 2 = 1 := by
    field_simp [hch1] at h1''
    linarith
  nlinarith [Real.one_lt_cosh.mpr one_ne_zero]

/-- Erratum 1 (`main.tex:164,168`) directly on `bpsLinearPotential` of `sgSolution 1` away
from `x = 0`: `sgNegMode` satisfies the linear equation `H η = -3 η` on `{0}ᶜ`, whereas
`H η = -3 η^2` fails (e.g. at `x = 1`). -/
theorem erratum_sg_mode_rhs_sq_false :
    (∀ x ≠ 0, ODE.schrodingerOp
      (bpsLinearPotential sgSuperpotential singularImpurity (sgSolution 1)) sgNegMode x =
      (-3) * sgNegMode x) ∧
    ¬ ∀ x ≠ 0, ODE.schrodingerOp
      (bpsLinearPotential sgSuperpotential singularImpurity (sgSolution 1)) sgNegMode x =
      (-3) * sgNegMode x ^ 2 := by
  have hlin : ∀ x ≠ 0, ODE.schrodingerOp
      (bpsLinearPotential sgSuperpotential singularImpurity (sgSolution 1)) sgNegMode x =
      (-3) * sgNegMode x := fun x hx ↦ by
    have hpot := bpsLinearPotential_sgSolution one_ne_zero hx
    rw [ODE.schrodingerOp_congr (hpot.1.trans (hpot.2.1.trans hpot.2.2)) EventuallyEq.rfl]
    exact isSchrodingerEigenmode_sgNegMode.2.2.2 x
  refine ⟨hlin, fun hbad ↦ ?_⟩
  have h1 := (hlin 1 one_ne_zero).symm.trans (hbad 1 one_ne_zero)
  have hpos : 0 < sgNegMode 1 := by rw [sgNegMode_apply]; positivity
  have hlt : sgNegMode 1 < 1 := by
    rw [sgNegMode_apply, div_lt_one (by positivity)]
    nlinarith [Real.one_lt_cosh.mpr one_ne_zero]
  nlinarith

private lemma even_eigenmode_zero_ne {a lam : ℝ} {η : ℝ → ℝ} (ha : a ≠ 0)
    (hη : IsSchrodingerEigenmode (sgEffectivePotentialReg a) η lam)
    (heven : ∀ x, η (-x) = η x) : η 0 ≠ 0 := by
  rcases even_or_odd_of_isSchrodingerEigenmode (continuous_sgEffectivePotentialReg ha)
      (bdd_sgEffectivePotentialReg ha) (sgEffectivePotentialReg_even a) hη with
    ⟨_, hne⟩ | ⟨hodd, _⟩
  · exact hne
  · exfalso
    obtain ⟨x, hx⟩ := hη.2.2.1
    have h0 : η x = 0 := by linarith [heven x, hodd x]
    exact hx h0

/-- Any even `L²` eigenmode of `sgEffectivePotentialReg a` (`a ≠ 0`) forces infinite static BPS
energy under small perturbations `sgSolution a + ε • η` (`main.tex:189,200,278`). -/
theorem sg_even_mode_infinite_energy {a lam : ℝ} {η : ℝ → ℝ} (ha : a ≠ 0)
    (hη : IsSchrodingerEigenmode (sgEffectivePotentialReg a) η lam)
    (heven : ∀ x, η (-x) = η x) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ¬ IntegrableOn
          (bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • η))
          (Set.Ioo (-r) r) volume ∧
        ¬ Integrable
          (bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • η))
          volume :=
  sg_perturb_infinite_energy hη.1 (even_eigenmode_zero_ne ha hη heven) hr

/-- Companion dropped-energy obstruction for even `L²` eigenmodes of
`sgEffectivePotentialReg a` (`a ≠ 0`). -/
theorem sg_even_mode_infinite_dropped_energy {a lam : ℝ} {η : ℝ → ℝ} (ha : a ≠ 0)
    (hη : IsSchrodingerEigenmode (sgEffectivePotentialReg a) η lam)
    (heven : ∀ x, η (-x) = η x) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ¬ IntegrableOn
          (bpsDroppedStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • η))
          (Set.Ioo (-r) r) volume ∧
        ¬ Integrable
          (bpsDroppedStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • η))
          volume := by
  obtain ⟨ε₀, hε₀, hnot⟩ := not_integrableOn_perturb_coth_of_ne_zero (W := sgSuperpotential)
    (φ := sgSolution a) (η := η) (r := min r 1) (lt_min hr one_pos)
    (contDiff_sgSolution a).contDiffAt (sgSolution_zero a) (hη.1.contDiffAt.of_le (by norm_num))
    (even_eigenmode_zero_ne ha hη heven) (contDiff_sgSuperpotential (n := 0)).continuous
    sg_superpotential_nz_near_zero
  exact ⟨ε₀, hε₀, fun ε h1 h2 ↦ sg_not_integrable_of_min (hnot ε h1 h2)⟩

/-- Exact Darboux partner potential of `sgEffectivePotentialReg a` via `sgZeroMode a`
(`a ≠ 0`, `x ≠ 0`). -/
theorem darbouxPotential_sgZeroMode {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    ODE.darbouxPotential (sgEffectivePotentialReg a) (sgZeroMode a) x =
      1 + 2 * a ^ 2 / (Real.sinh x ^ 2 * (a ^ 2 + Real.sinh x ^ 2)) := by
  have hη₀_cd := (contDiff_sgZeroMode ha (n := 2)).contDiffAt (x := x)
  have hη₀_ne : sgZeroMode a x ≠ 0 := (sgZeroMode_ne_zero_iff ha).mpr hx
  have hsol := (isSchrodingerEigenmode_sgZeroMode ha).2.2.2 x
  rw [zero_mul, ODE.schrodingerOp_apply] at hsol
  have hd2 : deriv (deriv (sgZeroMode a)) x = sgEffectivePotentialReg a x * sgZeroMode a x := by
    linarith
  rw [ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs hη₀_cd hη₀_ne, hd2,
    (deriv_sgZeroMode_eq ha x).deriv, sgZeroMode_apply, sgEffectivePotentialReg_apply]
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hD : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
  have hch : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  field_simp [hsh, hD]
  rw [hch]; ring

/-- Strict mass-threshold excess:
`1 < ODE.darbouxPotential (sgEffectivePotentialReg a) (sgZeroMode a) x` for `a ≠ 0`, `x ≠ 0`. -/
theorem one_lt_darbouxPotential_sgZeroMode {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    1 < ODE.darbouxPotential (sgEffectivePotentialReg a) (sgZeroMode a) x := by
  rw [darbouxPotential_sgZeroMode ha hx]
  have hsh : 0 < Real.sinh x ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hx)
  have hpos : 0 < 2 * a ^ 2 / (Real.sinh x ^ 2 * (a ^ 2 + Real.sinh x ^ 2)) :=
    div_pos (mul_pos two_pos (sq_pos_of_ne_zero ha)) (mul_pos hsh (by positivity))
  linarith

private lemma tendsto_darbouxTransform_sgZeroMode_atTop {a lam : ℝ} {η : ℝ → ℝ} (ha : a ≠ 0)
    (hη : IsSchrodingerEigenmode (sgEffectivePotentialReg a) η lam) :
    Tendsto (fun x ↦ ODE.darbouxTransform (sgZeroMode a) η x) atTop (𝓝 0) := by
  obtain ⟨_, hη_top, _, hη'_top, _⟩ :=
    tendsto_zero_and_deriv_of_isSchrodingerEigenmode (bdd_sgEffectivePotentialReg ha) hη
  have hs2 : Tendsto (fun x : ℝ ↦ Real.sinh x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_sinh_atTop_spec
  have hinv : Tendsto (fun x : ℝ ↦ (Real.sinh x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs2
  have hnum : Tendsto (fun x : ℝ ↦ a ^ 2 * (Real.sinh x ^ 2)⁻¹ - 1) atTop (𝓝 (-1)) := by
    simpa only [mul_zero, zero_sub] using
      ((tendsto_const_nhds (x := a ^ 2)).mul hinv).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hden : Tendsto (fun x : ℝ ↦ a ^ 2 * (Real.sinh x ^ 2)⁻¹ + 1) atTop (𝓝 1) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_const_nhds (x := a ^ 2)).mul hinv).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hratio : Tendsto (fun x : ℝ ↦ (a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2))
      atTop (𝓝 (-1)) := by
    have hev : (fun x : ℝ ↦ (a ^ 2 * (Real.sinh x ^ 2)⁻¹ - 1) /
        (a ^ 2 * (Real.sinh x ^ 2)⁻¹ + 1)) =ᶠ[atTop]
        fun x ↦ (a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) := by
      filter_upwards [hs2 (Ioi_mem_atTop (0 : ℝ))] with x hx
      have hsx : Real.sinh x ≠ 0 := fun h ↦ (mem_Ioi.mp hx).ne' (by simp [h])
      have hdx : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
      field_simp [hsx, hdx]
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact (hdiv.congr fun _ ↦ rfl).congr' hev
  have hlog : Tendsto (fun x ↦ deriv (sgZeroMode a) x / sgZeroMode a x) atTop (𝓝 (-1)) := by
    have hev : (fun x ↦ Real.coth x * ((a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2)))
        =ᶠ[atTop] fun x ↦ deriv (sgZeroMode a) x / sgZeroMode a x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [(deriv_sgZeroMode_eq ha x).deriv, sgZeroMode_apply, Real.coth_def]
      have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx.ne'
      have hD : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
      field_simp [hsh, hD]
    have hmul := Real.tendsto_coth_atTop.mul hratio
    rw [one_mul] at hmul
    exact (hmul.congr fun _ ↦ rfl).congr' hev
  have hev_tr : (fun x ↦ deriv η x - (deriv (sgZeroMode a) x / sgZeroMode a x) * η x) =ᶠ[atTop]
      fun x ↦ ODE.darbouxTransform (sgZeroMode a) η x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (ODE.darbouxTransform_eq_sub ((sgZeroMode_ne_zero_iff ha).mpr hx.ne')).symm
  have hsub := hη'_top.sub (hlog.mul hη_top)
  rw [mul_zero, sub_zero] at hsub
  exact (hsub.congr fun _ ↦ rfl).congr' hev_tr

/-- **Spectral exclusivity (`main.tex:202`)**: for any `a ≠ 0` and any `L²` eigenmode `η` of
`sgEffectivePotentialReg a` with `lam ≤ 1`, either `η` is even (hence `η 0 ≠ 0`, forbidden by
finite energy) or `lam = 0` and `η` is a scalar multiple of `sgZeroMode a`. -/
theorem sg_no_other_odd_eigenmode_le_threshold {a lam : ℝ} {η : ℝ → ℝ}
    (ha : a ≠ 0) (hlam : lam ≤ 1)
    (hη : IsSchrodingerEigenmode (sgEffectivePotentialReg a) η lam) :
    ((∀ x, η (-x) = η x) ∧ η 0 ≠ 0) ∨
      (lam = 0 ∧ ∃ c : ℝ, ∀ x, η x = c * sgZeroMode a x) := by
  rcases even_or_odd_of_isSchrodingerEigenmode (continuous_sgEffectivePotentialReg ha)
      (bdd_sgEffectivePotentialReg ha) (sgEffectivePotentialReg_even a) hη with
    ⟨heven, hne⟩ | ⟨hodd, hzero⟩
  · exact Or.inl ⟨heven, hne⟩
  · right
    have hdarb := eq_smul_of_darbouxPotential_gt (contDiff_sgZeroMode ha) (sgZeroMode_zero a)
      (by rw [deriv_sgZeroMode_zero ha]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 ha))
      (fun x hx ↦ (sgZeroMode_ne_zero_iff ha).mpr hx.ne')
      (fun x _ ↦ (isSchrodingerEigenmode_sgZeroMode ha).2.2.2 x |>.trans (zero_mul _))
      (fun x hx ↦ hlam.trans (one_lt_darbouxPotential_sgZeroMode ha hx.ne').le)
      hη.1 hzero (fun x _ ↦ hη.2.2.2 x) (tendsto_darbouxTransform_sgZeroMode_atTop ha hη)
    have hlam0 : lam = 0 := by
      by_contra hlam_ne
      obtain ⟨x₀, hx₀⟩ := hη.2.2.1
      rcases le_or_gt 0 x₀ with hge | hlt
      · exact hx₀ (hdarb.2.2 hlam_ne x₀ hge)
      · have hxneg : η x₀ = -η (-x₀) := by linarith [hodd x₀]
        rw [hdarb.2.2 hlam_ne (-x₀) (neg_pos.mpr hlt).le, neg_zero] at hxneg
        exact hx₀ hxneg
    obtain ⟨c, hc⟩ := hdarb.2.1
    refine ⟨hlam0, c, fun x ↦ ?_⟩
    rcases le_or_gt 0 x with hge | hlt
    · exact hc x hge
    · have hcneg := hc (-x) (neg_pos.mpr hlt).le
      rw [sgZeroMode_neg] at hcneg
      linarith [hodd x]

/-- Any finite-energy `L²` eigenmode of `sgEffectivePotentialReg a` with `lam ≤ 1` must be a
scalar multiple of `sgZeroMode a` with `lam = 0`. -/
theorem sg_finite_energy_eigenmode_eq_zeroMode {a lam : ℝ} {η : ℝ → ℝ}
    (ha : a ≠ 0) (hlam : lam ≤ 1)
    (hη : IsSchrodingerEigenmode (sgEffectivePotentialReg a) η lam)
    (hfin : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      Integrable (bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • η))
        volume) :
    lam = 0 ∧ ∃ c : ℝ, ∀ x, η x = c * sgZeroMode a x := by
  rcases sg_no_other_odd_eigenmode_le_threshold ha hlam hη with ⟨heven, _⟩ | hres
  · exfalso
    obtain ⟨ε₁, hε₁, hinf⟩ := sg_even_mode_infinite_energy ha hη heven one_pos
    obtain ⟨ε₂, hε₂, hok⟩ := hfin
    let ε := min ε₁ ε₂ / 2
    have hpos : 0 < ε := half_pos (lt_min hε₁ hε₂)
    have hε₁_lt : ε < ε₁ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
    have hε₂_lt : ε < ε₂ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
    exact (hinf ε (by rw [abs_of_pos hpos]; exact hpos)
      (by rw [abs_of_pos hpos]; exact hε₁_lt)).2
      (hok ε (by rw [abs_of_pos hpos]; exact hpos) (by rw [abs_of_pos hpos]; exact hε₂_lt))
  · exact hres

/-- For any `a ≠ 0` and any `ε : ℝ`, perturbing `sgSolution a` by `ε • sgZeroMode a` has
integrable static BPS energy density on `ℝ`. -/
theorem integrable_bpsStaticEnergyDensity_sgSolution_add_zeroMode {a : ℝ} (ha : a ≠ 0) (ε : ℝ) :
    Integrable
      (bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a + ε • sgZeroMode a))
      volume := by
  let φ : ℝ → ℝ := sgSolution a + ε • sgZeroMode a
  have hφ_deriv : ∀ x : ℝ, deriv φ x = 4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) +
      ε * (-4 * Real.cosh x * (a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) ^ 2) :=
    fun x ↦ ((hasDerivAt_sgSolution ha x).add ((deriv_sgZeroMode_eq ha x).const_mul ε)).deriv
  have hφ_cont : Continuous φ :=
    (contDiff_sgSolution a (n := 0)).continuous.add
      (continuous_const.mul (contDiff_sgZeroMode ha (n := 0)).continuous)
  have hdφ_cont : Continuous (deriv φ) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [funext hφ_deriv]
    refine ((continuous_const.mul Real.continuous_cosh).div
      (continuous_const.add (Real.continuous_sinh.pow 2))
      (fun _ ↦ (add_pos_of_pos_of_nonneg ha2 (sq_nonneg _)).ne')).add
      (continuous_const.mul (((continuous_const.mul Real.continuous_cosh).mul
        (continuous_const.sub (Real.continuous_sinh.pow 2))).div
        ((continuous_const.add (Real.continuous_sinh.pow 2)).pow 2)
        (fun _ ↦ pow_ne_zero 2 (add_pos_of_pos_of_nonneg ha2 (sq_nonneg _)).ne')))
  have hWφ_cont : Continuous (fun x ↦ sgSuperpotential (φ x)) :=
    (contDiff_sgSuperpotential (n := 0)).continuous.comp hφ_cont
  have hσ_meas : Measurable singularImpurity := by
    rw [singularImpurity_def, show Real.coth = fun x ↦ Real.cosh x / Real.sinh x from
      funext Real.coth_def]
    exact Real.continuous_cosh.measurable.div Real.continuous_sinh.measurable
  have hf_meas : AEStronglyMeasurable
      (bpsStaticEnergyDensity sgSuperpotential singularImpurity φ) volume := by
    rw [bpsStaticEnergyDensity_def]
    exact ((measurable_const.mul ((hdφ_cont.measurable.sub
      (hσ_meas.mul hWφ_cont.measurable)).pow_const 2)).add
      (hdφ_cont.measurable.mul hWφ_cont.measurable)).aestronglyMeasurable
  let m : ℝ := min (a ^ 2) 1
  have hm : 0 < m := lt_min (sq_pos_of_ne_zero ha) one_pos
  let C : ℝ := 4 * (|a| + |ε|) / m
  have hC : 0 ≤ C := by positivity
  refine (integrable_inv_cosh_sq.const_mul (3 * C ^ 2)).mono' hf_meas ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hch_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hsh_ne : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx0
  have hD_pos : 0 < a ^ 2 + Real.sinh x ^ 2 := by positivity
  have hch2 : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  have hDm : m * Real.cosh x ^ 2 ≤ a ^ 2 + Real.sinh x ^ 2 := by
    rw [← hch2]
    nlinarith [min_le_left (a ^ 2) 1, min_le_right (a ^ 2) 1, sq_nonneg (Real.sinh x)]
  have hsh_le : |Real.sinh x| ≤ Real.cosh x := abs_le.mpr
    ⟨by linarith [Real.cosh_add_sinh x, Real.exp_pos x],
     by linarith [Real.cosh_sub_sinh x, Real.exp_pos (-x)]⟩
  have hdiff_le : |a ^ 2 - Real.sinh x ^ 2| ≤ a ^ 2 + Real.sinh x ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg a, sq_nonneg (Real.sinh x)],
      by nlinarith [sq_nonneg a, sq_nonneg (Real.sinh x)]⟩
  have hdφ_bd : |deriv φ x| ≤ C / Real.cosh x := by
    rw [hφ_deriv x]
    have h1 : |4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2)| ≤
        4 * |a| * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) := by
      rw [abs_div, abs_of_pos hD_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hch_pos]
    have h2 : |ε * (-4 * Real.cosh x * (a ^ 2 - Real.sinh x ^ 2) /
          (a ^ 2 + Real.sinh x ^ 2) ^ 2)| ≤
        4 * |ε| * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) := by
      rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (a ^ 2 + Real.sinh x ^ 2)), abs_mul, abs_mul,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hch_pos]
      calc |ε| * (4 * Real.cosh x * |a ^ 2 - Real.sinh x ^ 2| / (a ^ 2 + Real.sinh x ^ 2) ^ 2)
          ≤ |ε| * (4 * Real.cosh x * (a ^ 2 + Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) ^ 2) :=
            by gcongr
        _ = 4 * |ε| * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) := by field_simp [hD_pos.ne']
    calc |4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) +
            ε * (-4 * Real.cosh x * (a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) ^ 2)|
        ≤ 4 * |a| * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) +
            4 * |ε| * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 4 * (|a| + |ε|) * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) := by ring
      _ ≤ 4 * (|a| + |ε|) * Real.cosh x / (m * Real.cosh x ^ 2) := by gcongr
      _ = C / Real.cosh x := by dsimp only [C]; field_simp [hm.ne', hch_pos.ne']
  have hW_raw : |sgSuperpotential (φ x)| ≤
      4 * (|a| + |ε|) * |Real.sinh x| / (a ^ 2 + Real.sinh x ^ 2) := by
    rw [sgSuperpotential_apply, abs_mul, abs_of_pos two_pos]
    have hsplit : φ x / 2 = sgSolution a x / 2 + ε * sgZeroMode a x / 2 := by
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsin_add : |Real.sin (φ x / 2)| ≤
        |Real.sin (sgSolution a x / 2)| + |ε * sgZeroMode a x / 2| := by
      rw [hsplit, Real.sin_add]
      calc |Real.sin (sgSolution a x / 2) * Real.cos (ε * sgZeroMode a x / 2) +
              Real.cos (sgSolution a x / 2) * Real.sin (ε * sgZeroMode a x / 2)|
          ≤ |Real.sin (sgSolution a x / 2) * Real.cos (ε * sgZeroMode a x / 2)| +
              |Real.cos (sgSolution a x / 2) * Real.sin (ε * sgZeroMode a x / 2)| :=
            abs_add_le _ _
        _ = |Real.sin (sgSolution a x / 2)| * |Real.cos (ε * sgZeroMode a x / 2)| +
              |Real.cos (sgSolution a x / 2)| * |Real.sin (ε * sgZeroMode a x / 2)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |Real.sin (sgSolution a x / 2)| * 1 + 1 * |Real.sin (ε * sgZeroMode a x / 2)| :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
        _ ≤ |Real.sin (sgSolution a x / 2)| + |ε * sgZeroMode a x / 2| := by
            rw [mul_one, one_mul]; exact add_le_add le_rfl Real.abs_sin_le_abs
    have hs1 : |Real.sin (sgSolution a x / 2)| =
        2 * |a| * |Real.sinh x| / (a ^ 2 + Real.sinh x ^ 2) := by
      rw [sin_sgSolution_div_two ha x, abs_div, abs_of_pos hD_pos, abs_mul, abs_mul,
        abs_of_pos two_pos]
    have hs2 : |ε * sgZeroMode a x / 2| =
        2 * |ε| * |Real.sinh x| / (a ^ 2 + Real.sinh x ^ 2) := by
      rw [sgZeroMode_apply,
        show ε * (-4 * Real.sinh x / (a ^ 2 + Real.sinh x ^ 2)) / 2 =
          -(2 * ε * Real.sinh x) / (a ^ 2 + Real.sinh x ^ 2) by ring,
        abs_div, abs_of_pos hD_pos, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos]
    calc 2 * |Real.sin (φ x / 2)|
        ≤ 2 * (|Real.sin (sgSolution a x / 2)| + |ε * sgZeroMode a x / 2|) := by gcongr
      _ = 4 * (|a| + |ε|) * |Real.sinh x| / (a ^ 2 + Real.sinh x ^ 2) := by rw [hs1, hs2]; ring
  have hW_bd : |sgSuperpotential (φ x)| ≤ C / Real.cosh x := by
    calc |sgSuperpotential (φ x)|
        ≤ 4 * (|a| + |ε|) * |Real.sinh x| / (a ^ 2 + Real.sinh x ^ 2) := hW_raw
      _ ≤ 4 * (|a| + |ε|) * Real.cosh x / (m * Real.cosh x ^ 2) := by gcongr
      _ = C / Real.cosh x := by dsimp only [C]; field_simp [hm.ne', hch_pos.ne']
  have hcothW_bd : |singularImpurity x * sgSuperpotential (φ x)| ≤ C / Real.cosh x := by
    rw [singularImpurity_apply, abs_mul, Real.coth_def, abs_div, abs_of_pos hch_pos]
    calc Real.cosh x / |Real.sinh x| * |sgSuperpotential (φ x)|
        ≤ Real.cosh x / |Real.sinh x| *
            (4 * (|a| + |ε|) * |Real.sinh x| / (a ^ 2 + Real.sinh x ^ 2)) := by gcongr
      _ = 4 * (|a| + |ε|) * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) := by
          field_simp [abs_ne_zero.mpr hsh_ne]
      _ ≤ 4 * (|a| + |ε|) * Real.cosh x / (m * Real.cosh x ^ 2) := by gcongr
      _ = C / Real.cosh x := by dsimp only [C]; field_simp [hm.ne', hch_pos.ne']
  rw [Real.norm_eq_abs, bpsStaticEnergyDensity_apply]
  have hsub_bd : |deriv φ x - singularImpurity x * sgSuperpotential (φ x)| ≤ 2 * C / Real.cosh x :=
    calc |deriv φ x - singularImpurity x * sgSuperpotential (φ x)|
        ≤ |deriv φ x| + |singularImpurity x * sgSuperpotential (φ x)| := abs_sub _ _
      _ ≤ C / Real.cosh x + C / Real.cosh x := add_le_add hdφ_bd hcothW_bd
      _ = 2 * C / Real.cosh x := by ring
  calc |(1 / 2) * (deriv φ x - singularImpurity x * sgSuperpotential (φ x)) ^ 2 +
          deriv φ x * sgSuperpotential (φ x)|
      ≤ |(1 / 2) * (deriv φ x - singularImpurity x * sgSuperpotential (φ x)) ^ 2| +
          |deriv φ x * sgSuperpotential (φ x)| := abs_add_le _ _
    _ = (1 / 2) * |deriv φ x - singularImpurity x * sgSuperpotential (φ x)| ^ 2 +
          |deriv φ x| * |sgSuperpotential (φ x)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_mul]
    _ ≤ (1 / 2) * (2 * C / Real.cosh x) ^ 2 + (C / Real.cosh x) * (C / Real.cosh x) := by
        gcongr
    _ = 3 * C ^ 2 * (1 / Real.cosh x ^ 2) := by ring

/-- Non-vacuity witness for `sg_finite_energy_eigenmode_eq_zeroMode`: for any `a ≠ 0`,
`sgZeroMode a` is a genuine `L²` zero mode of `sgEffectivePotentialReg a` satisfying the finite
static BPS energy perturbation condition. -/
theorem sg_finite_energy_eigenmode_witness {a : ℝ} (ha : a ≠ 0) :
    IsSchrodingerEigenmode (sgEffectivePotentialReg a) (sgZeroMode a) 0 ∧
      (∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        Integrable
          (bpsStaticEnergyDensity sgSuperpotential singularImpurity
            (sgSolution a + ε • sgZeroMode a))
          volume) :=
  ⟨isSchrodingerEigenmode_sgZeroMode ha,
    ⟨1, one_pos, fun ε _ _ ↦ integrable_bpsStaticEnergyDensity_sgSolution_add_zeroMode ha ε⟩⟩

/-- Every finite-energy `L²` eigenmode of `sgEffectivePotentialReg a` (`a ≠ 0`) is strictly odd
with `η 0 = 0` (`main.tex:189,200,278`). -/
theorem sg_finite_energy_eigenmode_odd {a lam : ℝ} {η : ℝ → ℝ}
    (ha : a ≠ 0) (hη : IsSchrodingerEigenmode (sgEffectivePotentialReg a) η lam)
    (hfin : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      Integrable (bpsStaticEnergyDensity sgSuperpotential singularImpurity
        (sgSolution a + ε • η)) volume) :
    (∀ x, η (-x) = -η x) ∧ η 0 = 0 := by
  rcases even_or_odd_of_isSchrodingerEigenmode (continuous_sgEffectivePotentialReg ha)
      (bdd_sgEffectivePotentialReg ha) (sgEffectivePotentialReg_even a) hη with
    ⟨heven, _⟩ | hodd
  · exfalso
    obtain ⟨ε₁, hε₁, hinf⟩ := sg_even_mode_infinite_energy ha hη heven one_pos
    obtain ⟨ε₂, hε₂, hok⟩ := hfin
    let ε := min ε₁ ε₂ / 2
    have hpos : 0 < ε := half_pos (lt_min hε₁ hε₂)
    have hε₁_lt : ε < ε₁ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
    have hε₂_lt : ε < ε₂ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
    exact (hinf ε (by rw [abs_of_pos hpos]; exact hpos)
      (by rw [abs_of_pos hpos]; exact hε₁_lt)).2
      (hok ε (by rw [abs_of_pos hpos]; exact hpos) (by rw [abs_of_pos hpos]; exact hε₂_lt))
  · exact hodd

end Papers.arxiv_2406_18296
