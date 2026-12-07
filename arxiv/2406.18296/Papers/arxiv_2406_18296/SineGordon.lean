module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Sławińska, "Kink-kink solutions
   in BPS impurity models", arXiv:2406.18296 (v2), https://arxiv.org/abs/2406.18296. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2406_18296.BpsFramework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Basic

/-!
# Sine-Gordon Two-Kink BPS Solutions and Double Sine-Gordon Equivalence

Formalization of the first half of Section 3.1 (`main.tex:128-160`) of Katarzyna Sławińska,
*"Kink-kink solutions in BPS impurity models"* (`arXiv:2406.18296v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); see `SineGordonSpectral.lean` for the linearized
spectral theory (`main.tex:162-203`, `278`, and Erratum 2):
1. Sine-Gordon superpotential `sgSuperpotential`, dropped Lagrangian `sgLagrangian`, two-kink /
   two-antikink BPS profiles `sgSolution`, Bogomolny saturation (`isBogomolnySolOn_sgSolution`),
   Euler–Lagrange equation (`bpsEomResidual_sgSolution`), vanishing dropped and total energy
   (`bpsDroppedEnergy_sgSolution`, `bpsEnergy_sgSolution`, `sg_topological_integral_eq_zero`),
   two-kink decomposition (`sgSolution_cosh_eq_two_kink`), separated-kink limits, and the
   compressed imaginary-modulus branch (`sg_compressed_branch_cosh`, `sg_compressed_branch_range`,
   `sg_moduli_space_complete`).
2. Equivalence of `sgSolution (Real.cosh R)` with static solutions of the double sine-Gordon
   model (`doubleSgPotential`, `half_deriv_sq_sgSolution_eq_doubleSgPotential`,
   `deriv_deriv_sgSolution_eq_deriv_doubleSgPotential`).
-/

public section

namespace Papers.arxiv_2406_18296

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Sine-Gordon Model and Two-Kink BPS Solutions (`main.tex:130-154`) -/

/-- Sine-Gordon superpotential $W(\phi) = 2 \sin(\phi / 2)$. -/
noncomputable def sgSuperpotential (φ : ℝ) : ℝ := 2 * Real.sin (φ / 2)

/-- Definitional formula for `sgSuperpotential`. -/
theorem sgSuperpotential_def : sgSuperpotential = fun φ ↦ 2 * Real.sin (φ / 2) := by rfl

/-- Pointwise evaluation of `sgSuperpotential`. -/
@[simp] theorem sgSuperpotential_apply (φ : ℝ) :
    sgSuperpotential φ = 2 * Real.sin (φ / 2) := by rfl

/-- Odd parity of `sgSuperpotential`. -/
theorem sgSuperpotential_neg (φ : ℝ) :
    sgSuperpotential (-φ) = -sgSuperpotential φ := by
  simp [sgSuperpotential_apply, neg_div]

/-- Smoothness of `sgSuperpotential` to arbitrary order. -/
theorem contDiff_sgSuperpotential {n : ℕ∞ω} : ContDiff ℝ n sgSuperpotential := by
  rw [sgSuperpotential_def]
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const 2))

/-- First derivative of `sgSuperpotential`. -/
theorem hasDerivAt_sgSuperpotential (φ : ℝ) :
    HasDerivAt sgSuperpotential (Real.cos (φ / 2)) φ := by
  rw [sgSuperpotential_def]
  exact (((hasDerivAt_id' φ).div_const 2).sin.const_mul 2).congr_deriv (by ring)

/-- Explicit derivative `deriv sgSuperpotential φ = Real.cos (φ / 2)`. -/
theorem deriv_sgSuperpotential (φ : ℝ) : deriv sgSuperpotential φ = Real.cos (φ / 2) :=
  (hasDerivAt_sgSuperpotential φ).deriv

/-- Second derivative `deriv (deriv sgSuperpotential) φ = -(1 / 2) * Real.sin (φ / 2)`. -/
theorem deriv_deriv_sgSuperpotential (φ : ℝ) :
    deriv (deriv sgSuperpotential) φ = -(1 / 2) * Real.sin (φ / 2) := by
  rw [funext deriv_sgSuperpotential]
  exact (((hasDerivAt_id' φ).div_const 2).cos).congr_deriv (by ring) |>.deriv

/-- Zeros of `sgSuperpotential` are the integer multiples of `2 * π`. -/
theorem sgSuperpotential_eq_zero_iff {φ : ℝ} :
    sgSuperpotential φ = 0 ↔ ∃ k : ℤ, φ = 2 * (k : ℝ) * Real.pi := by
  rw [sgSuperpotential_apply, mul_eq_zero, or_iff_right two_ne_zero, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

/-- `sgSuperpotential 0 = 0`. -/
theorem sgSuperpotential_zero : sgSuperpotential 0 = 0 := by
  simp [sgSuperpotential_apply]

/-- `sgSuperpotential` is isolated from `0` on `(-2 * π, 2 * π) \ {0}`. -/
theorem sgSuperpotential_ne_zero_of_abs_lt {y : ℝ} (hpos : 0 < |y|)
    (hlt : |y| < 2 * Real.pi) : sgSuperpotential y ≠ 0 := by
  intro h0
  rw [sgSuperpotential_eq_zero_iff] at h0
  rcases h0 with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp at hpos
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have h2 : |2 * (k : ℝ) * Real.pi| = 2 * |(k : ℝ)| * Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- Dropped BPS-impurity sine-Gordon Lagrangian
$\mathcal{L}_{sG} = \frac{1}{2}\phi_t^2 - \frac{1}{2}(\phi_x - 2\sigma \sin(\phi/2))^2$. -/
noncomputable def sgLagrangian (φt φx φ x : ℝ) : ℝ :=
  bpsDroppedLagrangian sgSuperpotential singularImpurity φt φx φ x

/-- Definitional formula for `sgLagrangian`. -/
theorem sgLagrangian_def :
    sgLagrangian = bpsDroppedLagrangian sgSuperpotential singularImpurity := by rfl

/-- Pointwise evaluation of `sgLagrangian`. -/
@[simp] theorem sgLagrangian_apply (φt φx φ x : ℝ) :
    sgLagrangian φt φx φ x =
      bpsDroppedLagrangian sgSuperpotential singularImpurity φt φx φ x := by rfl

/-- Explicit trigonometric formula for `sgLagrangian`. -/
theorem sgLagrangian_eq (φt φx φ x : ℝ) :
    sgLagrangian φt φx φ x =
      (1 / 2) * φt ^ 2 - (1 / 2) * (φx - 2 * Real.coth x * Real.sin (φ / 2)) ^ 2 := by
  rw [sgLagrangian_apply, bpsDroppedLagrangian_apply, singularImpurity_apply,
    sgSuperpotential_apply]
  ring

/-- Two-kink / two-antikink BPS profile $\Phi(x; a) = 4 \arctan(\sinh x / a)$. -/
noncomputable def sgSolution (a x : ℝ) : ℝ := 4 * Real.arctan (Real.sinh x / a)

/-- Definitional formula for `sgSolution`. -/
theorem sgSolution_def (a : ℝ) :
    sgSolution a = fun x ↦ 4 * Real.arctan (Real.sinh x / a) := by rfl

/-- Pointwise evaluation of `sgSolution`. -/
@[simp] theorem sgSolution_apply (a x : ℝ) :
    sgSolution a x = 4 * Real.arctan (Real.sinh x / a) := by rfl

/-- Smoothness of `sgSolution a` to arbitrary order. -/
theorem contDiff_sgSolution (a : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (sgSolution a) := by
  rw [sgSolution_def]
  exact contDiff_const.mul (Real.contDiff_arctan.comp (Real.contDiff_sinh.div_const a))

/-- `sgSolution a 0 = 0` (vacuum pinning at the singular origin). -/
theorem sgSolution_zero (a : ℝ) : sgSolution a 0 = 0 := by
  simp [sgSolution_apply]

/-- Spatial odd parity of `sgSolution a`. -/
theorem sgSolution_neg (a x : ℝ) : sgSolution a (-x) = -sgSolution a x := by
  simp [sgSolution_apply, neg_div]

/-- Parameter sign flip switches kinks and antikinks: `sgSolution (-a) x = -sgSolution a x`. -/
theorem sgSolution_neg_param (a x : ℝ) : sgSolution (-a) x = -sgSolution a x := by
  simp [sgSolution_apply, div_neg]

/-- Spatial derivative of `sgSolution a` for `a ≠ 0`. -/
theorem hasDerivAt_sgSolution {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (sgSolution a) (4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2)) x := by
  rw [sgSolution_def]
  have hd : HasDerivAt (fun t ↦ Real.sinh t / a) (Real.cosh x / a) x :=
    (Real.hasDerivAt_sinh x).div_const a
  refine ((hd.arctan).const_mul 4).congr_deriv ?_
  have hden : 0 < a ^ 2 + Real.sinh x ^ 2 := by positivity
  field_simp [ha, hden.ne']

/-- Explicit spatial derivative `deriv (sgSolution a) x`. -/
theorem deriv_sgSolution {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    deriv (sgSolution a) x = 4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) :=
  (hasDerivAt_sgSolution ha x).deriv

private lemma sin_two_mul_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 ≤ 1 + u ^ 2 := by positivity
  calc 2 * (u / √(1 + u ^ 2)) * (1 / √(1 + u ^ 2))
      = 2 * u / (√(1 + u ^ 2) * √(1 + u ^ 2)) := by ring
    _ = 2 * u / (1 + u ^ 2) := by rw [Real.mul_self_sqrt hpos]

private lemma cos_two_mul_arctan (u : ℝ) :
    Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  field_simp [hpos.ne']; ring

/-- Exact identity $\sin(\Phi(x; a) / 2) = 2 a \sinh x / (a^2 + \sinh^2 x)$ for `a ≠ 0`. -/
theorem sin_sgSolution_div_two {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Real.sin (sgSolution a x / 2) = 2 * a * Real.sinh x / (a ^ 2 + Real.sinh x ^ 2) := by
  rw [sgSolution_apply, show 4 * Real.arctan (Real.sinh x / a) / 2 =
    2 * Real.arctan (Real.sinh x / a) by ring, sin_two_mul_arctan]
  have hden : 0 < a ^ 2 + Real.sinh x ^ 2 := by positivity
  field_simp [ha, hden.ne']

/-- Exact identity $\cos(\Phi(x; a) / 2) = (a^2 - \sinh^2 x) / (a^2 + \sinh^2 x)$ for `a ≠ 0`. -/
theorem cos_sgSolution_div_two {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Real.cos (sgSolution a x / 2) = (a ^ 2 - Real.sinh x ^ 2) / (a ^ 2 + Real.sinh x ^ 2) := by
  rw [sgSolution_apply, show 4 * Real.arctan (Real.sinh x / a) / 2 =
    2 * Real.arctan (Real.sinh x / a) by ring, cos_two_mul_arctan]
  have hden : 0 < a ^ 2 + Real.sinh x ^ 2 := by positivity
  field_simp [ha, hden.ne']

private lemma tendsto_sinh_atTop_sg : Tendsto Real.sinh atTop atTop := by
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

/-- Positive-modulus asymptotic: `sgSolution a x → 2 * π` as `x → +∞` (`a > 0`). -/
theorem tendsto_sgSolution_atTop_of_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (sgSolution a) atTop (𝓝 (2 * Real.pi)) := by
  rw [sgSolution_def, show 2 * Real.pi = 4 * (Real.pi / 2) by ring]
  exact tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right
    nhdsWithin_le_nhds).comp (tendsto_sinh_atTop_sg.atTop_div_const ha))

/-- Positive-modulus asymptotic: `sgSolution a x → -2 * π` as `x → -∞` (`a > 0`). -/
theorem tendsto_sgSolution_atBot_of_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (sgSolution a) atBot (𝓝 (-2 * Real.pi)) := by
  have h := ((tendsto_sgSolution_atTop_of_pos ha).comp tendsto_neg_atBot_atTop).neg
  simpa only [Function.comp_def, sgSolution_neg, neg_neg, neg_mul] using h

/-- Negative-modulus two-antikink asymptotic: `sgSolution a x → -2 * π` as `x → +∞` (`a < 0`). -/
theorem tendsto_sgSolution_atTop_of_neg {a : ℝ} (ha : a < 0) :
    Tendsto (sgSolution a) atTop (𝓝 (-2 * Real.pi)) := by
  have h := (tendsto_sgSolution_atTop_of_pos (neg_pos.mpr ha)).neg
  simpa only [sgSolution_neg_param, neg_neg, neg_mul] using h

/-- Negative-modulus two-antikink asymptotic: `sgSolution a x → 2 * π` as `x → -∞` (`a < 0`). -/
theorem tendsto_sgSolution_atBot_of_neg {a : ℝ} (ha : a < 0) :
    Tendsto (sgSolution a) atBot (𝓝 (2 * Real.pi)) := by
  have h := (tendsto_sgSolution_atBot_of_pos (neg_pos.mpr ha)).neg
  simpa only [sgSolution_neg_param, neg_neg, neg_mul] using h

/-- `sgSolution a` solves the Bogomolny equation on `{0}ᶜ` for any `a ≠ 0`. -/
theorem isBogomolnySolOn_sgSolution {a : ℝ} (ha : a ≠ 0) :
    IsBogomolnySolOn sgSuperpotential singularImpurity (sgSolution a) ({0}ᶜ) := by
  rw [isBogomolnySolOn_iff]
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx0
  have hden : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
  rw [deriv_sgSolution ha x, singularImpurity_apply, Real.coth_def,
    sgSuperpotential_apply, sin_sgSolution_div_two ha x]
  field_simp [ha, hsh, hden]
  ring

/-- `sgSolution a` solves the static Euler–Lagrange equation away from `x = 0`. -/
theorem bpsEomResidual_sgSolution {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    bpsEomResidual sgSuperpotential singularImpurity 0
      (deriv (deriv (sgSolution a)) x) (sgSolution a x) x = 0 :=
  bpsEomResidual_eq_zero_of_isBogomolnySolOn isOpen_compl_singleton
    (mem_compl_singleton_iff.mpr hx) ((contDiff_sgSolution a (n := 1)).differentiable (by simp) x)
    (singularImpurity_def ▸ (Real.hasDerivAt_coth hx).differentiableAt)
    ((contDiff_sgSuperpotential (n := 1)).differentiable (by simp) _)
    (isBogomolnySolOn_sgSolution ha)

/-- Dropped static BPS energy of `sgSolution a` vanishes identically (`a ≠ 0`). -/
theorem bpsDroppedEnergy_sgSolution {a : ℝ} (ha : a ≠ 0) :
    bpsDroppedEnergy sgSuperpotential singularImpurity (sgSolution a) = 0 := by
  rw [bpsDroppedEnergy_apply]
  have hae :
      bpsDroppedStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a) =ᵐ[volume]
        fun _ : ℝ ↦ (0 : ℝ) := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ)))
    by_contra hx0
    have hbog := (isBogomolnySolOn_iff _ _ _ _).mp (isBogomolnySolOn_sgSolution ha) x
      (mem_compl_singleton_iff.mpr hx0)
    simp only [mem_ofPred_eq, bpsDroppedStaticEnergyDensity_apply, hbog] at hx
    exact hx (by norm_num)
  rw [integral_congr_ae hae, integral_zero]

/-- The sine-Gordon topological charge integral over `[-2 * π, 2 * π]` vanishes. -/
theorem sg_topological_integral_eq_zero :
    ∫ u in (-2 * Real.pi)..(2 * Real.pi), sgSuperpotential u = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u ↦ -4 * Real.cos (u / 2)) (a := -2 * Real.pi) (b := 2 * Real.pi)
    (fun u _ ↦ (((hasDerivAt_id' u).div_const 2).cos.const_mul (-4)).congr_deriv (by
      rw [sgSuperpotential_apply]; ring))
    ((contDiff_sgSuperpotential (n := 0)).continuous.intervalIntegrable _ _)
  rw [h, show (2 * Real.pi) / 2 = Real.pi by ring, show (-2 * Real.pi) / 2 = -Real.pi by ring,
    Real.cos_neg]
  ring

private lemma integrable_inv_cosh_sq_sg :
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

/-- Total static BPS energy of `sgSolution a` also vanishes identically (`a ≠ 0`). -/
theorem bpsEnergy_sgSolution {a : ℝ} (ha : a ≠ 0) :
    bpsEnergy sgSuperpotential singularImpurity (sgSolution a) = 0 := by
  let g : ℝ → ℝ := fun x ↦ deriv (sgSolution a) x * sgSuperpotential (sgSolution a x)
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ (4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2)) *
        sgSuperpotential (sgSolution a x) from funext fun x ↦ by
      dsimp only [g]; rw [deriv_sgSolution ha x]]
    exact ((continuous_const.mul Real.continuous_cosh).div
      (continuous_const.add (Real.continuous_sinh.pow 2))
      (fun x ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)).ne')).mul
      ((contDiff_sgSuperpotential (n := 0)).continuous.comp
        (contDiff_sgSolution a (n := 0)).continuous)
  have hg_int : Integrable g volume := by
    let m := min (a ^ 2) 1
    have hm : 0 < m := lt_min (sq_pos_of_ne_zero ha) one_pos
    refine (integrable_inv_cosh_sq_sg.const_mul (16 * a ^ 2 / m ^ 2)).mono'
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    have hD : a ^ 2 + Real.sinh x ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)).ne'
    rw [Real.norm_eq_abs, deriv_sgSolution ha x, sgSuperpotential_apply,
      sin_sgSolution_div_two ha x]
    have hch2 : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have hDm : m * Real.cosh x ^ 2 ≤ a ^ 2 + Real.sinh x ^ 2 := by
      rw [← hch2]
      nlinarith [min_le_left (a ^ 2) 1, min_le_right (a ^ 2) 1, sq_nonneg (Real.sinh x)]
    have hsh_le : |Real.sinh x| ≤ Real.cosh x := abs_le.mpr
      ⟨by linarith [Real.cosh_add_sinh x, Real.exp_pos x],
       by linarith [Real.cosh_sub_sinh x, Real.exp_pos (-x)]⟩
    have hnum_eq : |4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) *
        (2 * (2 * a * Real.sinh x / (a ^ 2 + Real.sinh x ^ 2)))| =
        16 * a ^ 2 * |Real.sinh x| * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) ^ 2 := by
      rw [show 4 * a * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) *
          (2 * (2 * a * Real.sinh x / (a ^ 2 + Real.sinh x ^ 2))) =
          16 * a ^ 2 * Real.sinh x * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) ^ 2 by
          field_simp [hD]; ring,
        abs_div, abs_of_nonneg (sq_nonneg (a ^ 2 + Real.sinh x ^ 2)), abs_mul, abs_mul,
        abs_of_nonneg (by positivity), abs_of_pos (Real.cosh_pos x)]
    rw [hnum_eq]
    calc 16 * a ^ 2 * |Real.sinh x| * Real.cosh x / (a ^ 2 + Real.sinh x ^ 2) ^ 2
        ≤ 16 * a ^ 2 * Real.cosh x * Real.cosh x / (m * Real.cosh x ^ 2) ^ 2 := by
          gcongr
      _ = 16 * a ^ 2 / m ^ 2 * (1 / Real.cosh x ^ 2) := by
          field_simp [hm.ne', (Real.cosh_pos x).ne']
  have hE_ae : bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a) =ᵐ[volume]
      g := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hbog := (isBogomolnySolOn_iff _ _ _ _).mp (isBogomolnySolOn_sgSolution ha) x hx
    simp only [bpsStaticEnergyDensity_apply, hbog, g]; ring
  have hE_int : Integrable
      (bpsStaticEnergyDensity sgSuperpotential singularImpurity (sgSolution a)) volume :=
    hg_int.congr hE_ae.symm
  have hφ_diff : Differentiable ℝ (sgSolution a) :=
    (contDiff_sgSolution a (n := 1)).differentiable (by simp)
  have hW_cont : Continuous sgSuperpotential := (contDiff_sgSuperpotential (n := 0)).continuous
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [bpsEnergy_eq_bpsDroppedEnergy_add hE_int hφ_diff hW_cont hg_int
      (tendsto_sgSolution_atBot_of_neg ha_neg) (tendsto_sgSolution_atTop_of_neg ha_neg),
      bpsDroppedEnergy_sgSolution ha, intervalIntegral.integral_symm,
      sg_topological_integral_eq_zero, neg_zero, add_zero]
  · rw [bpsEnergy_eq_bpsDroppedEnergy_add hE_int hφ_diff hW_cont hg_int
      (tendsto_sgSolution_atBot_of_pos ha_pos) (tendsto_sgSolution_atTop_of_pos ha_pos),
      bpsDroppedEnergy_sgSolution ha, sg_topological_integral_eq_zero, add_zero]

/-- Two-kink decomposition for `a = cosh R` (`main.tex:152`). -/
theorem sgSolution_cosh_eq_two_kink (R x : ℝ) :
    sgSolution (Real.cosh R) x =
      4 * Real.arctan (Real.exp (x + R)) - 4 * Real.arctan (Real.exp (R - x)) := by
  have hm : Real.exp (x + R) * (-Real.exp (R - x)) < 1 := by
    have hpos : 0 < Real.exp (x + R) * Real.exp (R - x) := by positivity
    linarith
  have hadd := Real.arctan_add hm
  rw [Real.arctan_neg] at hadd
  have halg : (Real.exp (x + R) + -Real.exp (R - x)) /
      (1 - Real.exp (x + R) * (-Real.exp (R - x))) = Real.sinh x / Real.cosh R := by
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_add, Real.exp_sub, Real.exp_neg x, Real.exp_neg R]
    have hx : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have hR : Real.exp R ≠ 0 := Real.exp_ne_zero R
    have h1R : 1 + Real.exp R ^ 2 ≠ 0 := by positivity
    field_simp [hx, hR, h1R]; ring
  rw [sgSolution_apply, ← halg, ← hadd]
  ring

/-- Single sine-Gordon kink `4 * arctan (exp x)` solves $\phi' = W_{sG}(\phi)$ (`main.tex:152`). -/
theorem hasDerivAt_sgAsymptoticKink (x : ℝ) :
    HasDerivAt (fun t ↦ 4 * Real.arctan (Real.exp t))
      (sgSuperpotential (4 * Real.arctan (Real.exp x))) x := by
  refine (((Real.hasDerivAt_exp x).arctan).const_mul 4).congr_deriv ?_
  rw [sgSuperpotential_apply, show 4 * Real.arctan (Real.exp x) / 2 =
    2 * Real.arctan (Real.exp x) by ring, sin_two_mul_arctan]
  ring

/-- Symmetry `sgSolution (Real.cosh (-R)) x = sgSolution (Real.cosh R) x`. -/
theorem sgSolution_cosh_neg (R x : ℝ) :
    sgSolution (Real.cosh (-R)) x = sgSolution (Real.cosh R) x := by
  rw [Real.cosh_neg]

/-- Separated left-kink limit (`x - R` frame as `R → +∞`):
$\Phi(x - R; \cosh R) \to 4 \arctan(e^x) - 2\pi$. -/
theorem tendsto_sgSolution_cosh_sub_atTop (x : ℝ) :
    Tendsto (fun R ↦ sgSolution (Real.cosh R) (x - R)) atTop
      (𝓝 (4 * Real.arctan (Real.exp x) - 2 * Real.pi)) := by
  have heq : (fun R ↦ sgSolution (Real.cosh R) (x - R)) =
      fun R ↦ 4 * Real.arctan (Real.exp x) - 4 * Real.arctan (Real.exp (2 * R - x)) := by
    ext R; rw [sgSolution_cosh_eq_two_kink]; ring_nf
  rw [heq, show 4 * Real.arctan (Real.exp x) - 2 * Real.pi =
    4 * Real.arctan (Real.exp x) - 4 * (Real.pi / 2) by ring]
  refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right
    nhdsWithin_le_nhds).comp (Real.tendsto_exp_atTop.comp ?_)))
  rw [tendsto_atTop_atTop]
  exact fun B ↦ ⟨(B + |x|) / 2, fun R hR ↦ by linarith [le_abs_self x]⟩

/-- Separated right-kink limit (`x + R` frame as `R → +∞`):
$\Phi(x + R; \cosh R) \to 4 \arctan(e^x)$. -/
theorem tendsto_sgSolution_cosh_add_atTop (x : ℝ) :
    Tendsto (fun R ↦ sgSolution (Real.cosh R) (x + R)) atTop
      (𝓝 (4 * Real.arctan (Real.exp x))) := by
  have heq : (fun R ↦ sgSolution (Real.cosh R) (x + R)) =
      fun R ↦ 4 * Real.arctan (Real.exp (2 * R + x)) - 4 * Real.arctan (Real.exp (-x)) := by
    ext R; rw [sgSolution_cosh_eq_two_kink]; ring_nf
  have hlim : 4 * (Real.pi / 2) - 4 * Real.arctan (Real.exp (-x)) =
      4 * Real.arctan (Real.exp x) := by
    have hinv := Real.arctan_inv_of_pos (Real.exp_pos x)
    rw [← Real.exp_neg] at hinv
    linarith
  rw [heq, ← hlim]
  refine (tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right
    nhdsWithin_le_nhds).comp (Real.tendsto_exp_atTop.comp ?_))).sub tendsto_const_nhds
  rw [tendsto_atTop_atTop]
  exact fun B ↦ ⟨(B + |x|) / 2, fun R hR ↦ by linarith [neg_abs_le x]⟩

/-- Compressed imaginary-modulus identity (`main.tex:154`): `cosh (θ * I) = cos θ`. -/
theorem sg_compressed_branch_cosh (θ : ℝ) :
    Complex.cosh ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) := by
  rw [Complex.cosh_mul_I, Complex.ofReal_cos]

/-- Every compressed modulus `a ∈ (0, 1]` is realized as `cosh (θ * I)` for `θ ∈ [0, π / 2)`. -/
theorem sg_compressed_branch_range :
    ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∃ θ ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      Complex.cosh ((θ : ℂ) * Complex.I) = (a : ℂ) := by
  rintro a ⟨ha0, ha1⟩
  refine ⟨Real.arccos a, ⟨Real.arccos_nonneg _, Real.arccos_lt_pi_div_two.mpr ha0⟩, ?_⟩
  rw [sg_compressed_branch_cosh, Real.cos_arccos (by linarith) ha1]

/-- Complete moduli-space parametrization (`main.tex:154`): every positive modulus `a > 0` lies
either on the real branch `R ∈ [0, ∞)` (`cosh R = a`) or on the compressed imaginary branch
`θ ∈ [0, π / 2)` (`cosh (θ * I) = a`). -/
theorem sg_moduli_space_complete {a : ℝ} (ha : 0 < a) :
    (∃ R ≥ 0, Real.cosh R = a) ∨
      (∃ θ ∈ Set.Ico (0 : ℝ) (Real.pi / 2), Complex.cosh ((θ : ℂ) * Complex.I) = (a : ℂ)) := by
  rcases le_or_gt 1 a with ha1 | ha1
  · left
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Real.tendsto_cosh_atTop (Ici_mem_atTop a))
    have hM_nn : 0 ≤ max M 0 := le_max_right _ _
    obtain ⟨R, hR_mem, hR_eq⟩ := intermediate_value_Icc hM_nn Real.continuous_cosh.continuousOn
      ⟨by simpa using ha1, hM (max M 0) (le_max_left _ _)⟩
    exact ⟨R, hR_mem.1, hR_eq⟩
  · exact Or.inr (sg_compressed_branch_range a ⟨ha, ha1.le⟩)

/-- Compressed-branch step-function limit (`main.tex:154`): as `a → 0⁺` ($R \to i\pi/2$),
`sgSolution a x → 2 * π` for `x > 0` and `-2 * π` for `x < 0`. -/
theorem tendsto_sgSolution_nhdsGT_zero_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a ↦ sgSolution a x) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  rw [show 2 * Real.pi = 4 * (Real.pi / 2) by ring]
  simp_rw [sgSolution_apply, div_eq_mul_inv]
  exact tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right
    nhdsWithin_le_nhds).comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (Real.sinh_pos_iff.mpr hx)))

/-- Negative-`x` compressed-branch step-function limit (`main.tex:154`): as `a → 0⁺`
($R \to i\pi/2$), `sgSolution a x → -2 * π` for `x < 0`. -/
theorem tendsto_sgSolution_nhdsGT_zero_of_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun a ↦ sgSolution a x) (𝓝[>] 0) (𝓝 (-2 * Real.pi)) := by
  have h := (tendsto_sgSolution_nhdsGT_zero_of_pos (neg_pos.mpr hx)).neg
  simpa only [sgSolution_neg, neg_neg, neg_mul] using h

/-! ### 2. Double Sine-Gordon Equivalence (`main.tex:158-160`) -/

/-- Double sine-Gordon potential (`main.tex:158`):
$U_{d\text{-}sG}(R, \phi) = \tanh^2 R (1 - \cos\phi) + \frac{4}{\cosh^2 R}(1 + \cos(\phi/2))$. -/
noncomputable def doubleSgPotential (R φ : ℝ) : ℝ :=
  (Real.tanh R) ^ 2 * (1 - Real.cos φ) + (4 / (Real.cosh R) ^ 2) * (1 + Real.cos (φ / 2))

/-- Definitional formula for `doubleSgPotential`. -/
theorem doubleSgPotential_def (R : ℝ) :
    doubleSgPotential R = fun φ ↦
      (Real.tanh R) ^ 2 * (1 - Real.cos φ) + (4 / (Real.cosh R) ^ 2) * (1 + Real.cos (φ / 2)) :=
  by rfl

/-- Pointwise evaluation of `doubleSgPotential`. -/
@[simp] theorem doubleSgPotential_apply (R φ : ℝ) :
    doubleSgPotential R φ =
      (Real.tanh R) ^ 2 * (1 - Real.cos φ) + (4 / (Real.cosh R) ^ 2) * (1 + Real.cos (φ / 2)) :=
  by rfl

/-- Nonnegativity of `doubleSgPotential`. -/
theorem doubleSgPotential_nonneg (R φ : ℝ) : 0 ≤ doubleSgPotential R φ := by
  rw [doubleSgPotential_apply]
  have h1 : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  have h2 : 0 ≤ 1 + Real.cos (φ / 2) := by linarith [Real.neg_one_le_cos (φ / 2)]
  positivity

/-- `doubleSgPotential R (2 * π) = 0`. -/
theorem doubleSgPotential_eq_zero_at_two_pi (R : ℝ) :
    doubleSgPotential R (2 * Real.pi) = 0 := by
  rw [doubleSgPotential_apply, Real.cos_two_pi, show (2 * Real.pi) / 2 = Real.pi by ring,
    Real.cos_pi]
  ring

/-- `doubleSgPotential R (-2 * π) = 0`. -/
theorem doubleSgPotential_eq_zero_at_neg_two_pi (R : ℝ) :
    doubleSgPotential R (-2 * Real.pi) = 0 := by
  rw [doubleSgPotential_apply, show (-2 * Real.pi) = -(2 * Real.pi) by ring, Real.cos_neg,
    Real.cos_two_pi, show -(2 * Real.pi) / 2 = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
  ring

/-- General-modulus double sine-Gordon potential (`main.tex:154-160`), covering both the
separated branch $a = \cosh R$ and the compressed imaginary branch $a = \cos\theta \in (0, 1]$:
$U_{d\text{-}sG}(a, \phi) = \frac{a^2 - 1}{a^2}(1 - \cos\phi) + \frac{4}{a^2}(1 + \cos(\phi/2))$. -/
noncomputable def doubleSgPotentialOfModulus (a φ : ℝ) : ℝ :=
  ((a ^ 2 - 1) / a ^ 2) * (1 - Real.cos φ) + (4 / a ^ 2) * (1 + Real.cos (φ / 2))

/-- Definitional formula for `doubleSgPotentialOfModulus`. -/
theorem doubleSgPotentialOfModulus_def (a : ℝ) :
    doubleSgPotentialOfModulus a = fun φ ↦
      ((a ^ 2 - 1) / a ^ 2) * (1 - Real.cos φ) + (4 / a ^ 2) * (1 + Real.cos (φ / 2)) :=
  by rfl

/-- Pointwise evaluation of `doubleSgPotentialOfModulus`. -/
@[simp] theorem doubleSgPotentialOfModulus_apply (a φ : ℝ) :
    doubleSgPotentialOfModulus a φ =
      ((a ^ 2 - 1) / a ^ 2) * (1 - Real.cos φ) + (4 / a ^ 2) * (1 + Real.cos (φ / 2)) :=
  by rfl

/-- At `a = Real.cosh R`, `doubleSgPotentialOfModulus` coincides with `doubleSgPotential R`. -/
theorem doubleSgPotentialOfModulus_cosh (R φ : ℝ) :
    doubleSgPotentialOfModulus (Real.cosh R) φ = doubleSgPotential R φ := by
  have hsR : Real.sinh R ^ 2 = Real.cosh R ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq R]
  rw [doubleSgPotentialOfModulus_apply, doubleSgPotential_apply, Real.tanh_eq_sinh_div_cosh, ← hsR]
  ring

/-- General-modulus first-order energy identity (`a ≠ 0`): `sgSolution a` solves
$\frac{1}{2}\Phi'(x)^2 = U_{d\text{-}sG}(a, \Phi(x))$ across both separated and compressed
branches (`main.tex:154-160`). -/
theorem half_deriv_sq_sgSolution_eq_doubleSgPotentialOfModulus {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    (1 / 2) * deriv (sgSolution a) x ^ 2 = doubleSgPotentialOfModulus a (sgSolution a x) := by
  have hden : a ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
  have hcos_half := cos_sgSolution_div_two ha x
  have hcos_full : Real.cos (sgSolution a x) = 2 * Real.cos (sgSolution a x / 2) ^ 2 - 1 := by
    conv_lhs => rw [show sgSolution a x = 2 * (sgSolution a x / 2) by ring, Real.cos_two_mul]
  have hsx : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [deriv_sgSolution ha x, doubleSgPotentialOfModulus_apply, hcos_full, hcos_half]
  field_simp [ha, hden]
  rw [hsx]; ring

/-- General-modulus second-order Euler–Lagrange identity (`a ≠ 0`): `sgSolution a` solves the
static double sine-Gordon equation $\Phi''(x) = \partial_\phi U_{d\text{-}sG}(a, \Phi(x))$. -/
theorem deriv_deriv_sgSolution_eq_deriv_doubleSgPotentialOfModulus {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    deriv (deriv (sgSolution a)) x = deriv (doubleSgPotentialOfModulus a) (sgSolution a x) := by
  have hd1 : HasDerivAt (sgSolution a) (deriv (sgSolution a) x) x := by
    rw [deriv_sgSolution ha x]; exact hasDerivAt_sgSolution ha x
  have hd_fn : deriv (sgSolution a) =
      fun t ↦ 4 * a * Real.cosh t / (a ^ 2 + Real.sinh t ^ 2) :=
    funext fun t ↦ (hasDerivAt_sgSolution ha t).deriv
  have hd2_diff : DifferentiableAt ℝ (deriv (sgSolution a)) x := by
    rw [hd_fn]
    exact ((Real.hasDerivAt_cosh x).differentiableAt.const_mul _).div
      (differentiableAt_const _ |>.add ((Real.hasDerivAt_sinh x).differentiableAt.pow 2))
      (by positivity)
  have hU_cd : ContDiff ℝ 1 (doubleSgPotentialOfModulus a) := by
    rw [doubleSgPotentialOfModulus_def]
    exact (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).add
      (contDiff_const.mul (contDiff_const.add (Real.contDiff_cos.comp (contDiff_id.div_const 2))))
  have hUd : HasDerivAt (doubleSgPotentialOfModulus a)
      (deriv (doubleSgPotentialOfModulus a) (sgSolution a x)) (sgSolution a x) :=
    (hU_cd.differentiable (by simp) _).hasDerivAt
  have hL : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * deriv (sgSolution a) t ^ 2)
      (deriv (sgSolution a) x * deriv (deriv (sgSolution a)) x) x :=
    ((hd2_diff.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hR : HasDerivAt (fun t ↦ doubleSgPotentialOfModulus a (sgSolution a t))
      (deriv (doubleSgPotentialOfModulus a) (sgSolution a x) * deriv (sgSolution a) x) x :=
    hUd.comp x hd1
  have heq_fn : (fun t ↦ (1 / 2 : ℝ) * deriv (sgSolution a) t ^ 2) =
      fun t ↦ doubleSgPotentialOfModulus a (sgSolution a t) :=
    funext (half_deriv_sq_sgSolution_eq_doubleSgPotentialOfModulus ha)
  have hder : deriv (sgSolution a) x * deriv (deriv (sgSolution a)) x =
      deriv (doubleSgPotentialOfModulus a) (sgSolution a x) * deriv (sgSolution a) x := by
    rw [← hL.deriv, heq_fn, hR.deriv]
  have hne : deriv (sgSolution a) x ≠ 0 := by
    rw [deriv_sgSolution ha x]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero ha) (Real.cosh_pos x).ne')
      (by positivity)
  exact mul_right_cancel₀ hne (by linarith)

/-- First-order energy identity linking `sgSolution (Real.cosh R)` to `doubleSgPotential R`. -/
theorem half_deriv_sq_sgSolution_eq_doubleSgPotential (R x : ℝ) :
    (1 / 2) * deriv (sgSolution (Real.cosh R)) x ^ 2 =
      doubleSgPotential R (sgSolution (Real.cosh R) x) := by
  rw [half_deriv_sq_sgSolution_eq_doubleSgPotentialOfModulus (Real.cosh_pos R).ne' x,
    doubleSgPotentialOfModulus_cosh]

/-- Second-order Euler–Lagrange identity: `sgSolution (Real.cosh R)` solves the static double
sine-Gordon equation $\Phi''(x) = \partial_\phi U_{d\text{-}sG}(R, \Phi(x))$. -/
theorem deriv_deriv_sgSolution_eq_deriv_doubleSgPotential (R x : ℝ) :
    deriv (deriv (sgSolution (Real.cosh R))) x =
      deriv (doubleSgPotential R) (sgSolution (Real.cosh R) x) := by
  rw [← funext (doubleSgPotentialOfModulus_cosh R)]
  exact deriv_deriv_sgSolution_eq_deriv_doubleSgPotentialOfModulus (Real.cosh_pos R).ne' x

end Papers.arxiv_2406_18296
