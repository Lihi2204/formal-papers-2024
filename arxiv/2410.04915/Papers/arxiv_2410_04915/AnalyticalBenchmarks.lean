module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v2), https://arxiv.org/abs/2410.04915v2, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.ReissnerVariational
public import Papers.arxiv_2410_04915.ZieglerFirstOrder
public import Papers.arxiv_2410_04915.ReissnerFiniteDiff
public import Papers.arxiv_2410_04915.ZieglerJacobian
public import PaperLib.Analysis.SpecialFunctions.Mehler

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized Timoshenko Benchmarks, Locking-Free Discrete Stiffness, and Fresnel Spiral

Analytical benchmark boundary-value problems, closed-form `N`-segment staggered finite-difference
initial stiffness, slenderness-independent quadratic convergence (absence of shear locking), and
the exact nonlinear Fresnel-spiral cantilever solution under standard Lean axioms for Milan
Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto, *Shear-flexible geometrically
exact beam element based on finite differences* (`arXiv:2410.04915v2`).

## Main declarations

* **Simply supported beam under midspan force (Section 4.1.3 & Table 1)**:
  `LinearTimoshenkoEquilibrium`, `simplySupportedHalfPhi`, `simplySupportedHalfDeflection`,
  `simplySupportedHalf_timoshenko_bvp`, `simplySupportedHalf_timoshenko_unique`,
  `simplySupportedMidspanNormalized_eq`, `simplySupportedMidspanNormalized_isotropicRectangular`,
  `exactMidspanStiffness`, `exactMidspanStiffness_slenderness_values`.
* **Closed-form `N`-segment staggered-FD stiffness & locking freedom (Section 4.1.3 & Table 1)**:
  `reissnerFDTangentUndeformed`, `reissnerFDTangentLoop_undeformed`,
  `reissnerFDTangentLoop_halfBeam_midspan`, `reissnerFDTangentLoop_halfBeam_toCompliance`,
  `reissnerFDTangentLoop_halfBeam_kirchhoff`, `discreteMidspanStiffness`,
  `discreteMidspanStiffness_convergence_values`, `tendsto_discreteMidspanStiffness_atTop`,
  `discreteMidspanStiffness_relError_bounds`, `discreteMidspanStiffness_relError_lt_one_percent`.
* **Clamped-clamped beam under uniform vertical load (Section 4.2.1)**:
  `clampedUniformPhi`, `clampedUniformDeflection`, `clampedUniformShear`,
  `clampedUniform_timoshenko_bvp`, `clampedUniform_timoshenko_unique`,
  `clampedUniformMidspanNormalized_eq`, `clampedUniformMidspanNormalized_isotropicRectangular`,
  `clampedUniformStiffness`, `clampedUniformStiffness_values`.
* **Nonlinear cantilever under uniform moment (Section 4.3 & Appendix B)**:
  `cantileverMomentPhi`, `cantileverMomentXs`, `cantileverMomentZs`, `cantileverMomentMu`,
  `cantileverMoment_reissner_and_ziegler_exact`, `cantileverMomentXs_eq_fresnel`,
  `cantileverMomentZs_eq_fresnel`, `cantileverMomentXs_tip_eq_fresnel`,
  `cantileverMomentZs_tip_eq_fresnel`, `cantileverMomentZs_tip_ne_signOmittedFresnelTipZs`,
  `cantileverMomentXs_tip_ne_unnormalizedFresnelTipXs`.

## Source correspondence

* Section 4.1.3 & Table 1 (`\label{eq200}`, lines 1264–1388):
  linearized Timoshenko midspan deflection, dimensionless stiffnesses for `h / L ∈ {1/4, 1/8,
  1/16}`, closed-form `N`-segment staggered-FD initial stiffness, Kirchhoff compliance reduction,
  and slenderness-independent `1 / (2 N^2)` relative error bound.
* Section 4.2.1 (`\label{sec:clamped}`, lines 1440–1472): linearized Timoshenko BVP on `[0, L]`
  for a clamped-clamped beam under uniform vertical load `f`, unique fourth-order polynomial
  deflection, and dimensionless stiffnesses at `h / L = 1 / 6` and `h / L = 1 / 12`.
* Section 4.3 & Appendix B (`\label{sec:example3}`, `\label{e200}`–`\label{eq206}`,
  lines 1615–1656 & 2841–2883): exact nonlinear Reissner and Ziegler spiral cantilever solution
  under uniform distributed moment `m`, unit centerline stretch, and parametric Fresnel-integral
  coordinates on `Real.fresnelC` and `Real.fresnelS`.

## Formalization Notes

* **Appendix B, line 2875 (`arXiv:2410.04915v2`, Erratum 3A)**: On line 2875, the Fresnel integrals
  are written as `C(x) = ∫_0^x cos(s^2) ds` and `S(x) = ∫_0^x sin(s^2) ds` without the `π / 2`
  factor. With `μ = L √(m / (π EI))` on line 2871, completing the square in
  `(m / (2 EI))(2 L s - s^2)` yields `(π / 2) μ^2 - (π / 2)(μ - μ s / L)^2`, so lines 2863, 2866,
  and `\label{eq205}`–`\label{eq206}` hold with `C(x) = ∫_0^x cos((π / 2) s^2) ds`
  (`Real.fresnelC`) and `S(x) = ∫_0^x sin((π / 2) s^2) ds` (`Real.fresnelS`). Both the exact
  formulas (`cantileverMomentXs_eq_fresnel`, `cantileverMomentXs_tip_eq_fresnel`) and the
  counterexample `cantileverMomentXs_tip_ne_unnormalizedFresnelTipXs` at `μ = 1` are proved.
* **Appendix B, lines 2866 & 2881 (`arXiv:2410.04915v2`, Erratum 3B)**: Line 2865 states
  `z_s(ξ) = -∫_0^ξ sin((m / (2 EI))(2 L s - s^2)) ds` with a leading minus sign (`z_s' = -sin φ`
  in `\label{e201}`), whereas the Fresnel expressions on line 2866 and in `\label{eq206}` (line
  2881) omit that minus sign and thus yield `-z_s(ξ)` and `-z_s(L)` rather than `z_s(ξ)` and
  `z_s(L)` (with `z_s / L` plotted directly on the `z / L` axis of Fig. 9a). Both
  the signed vertical coordinate (`cantileverMomentZs_eq_fresnel`,
  `cantileverMomentZs_tip_eq_fresnel`, `neg_cantileverMomentZs_tip_eq_fresnel`) and the
  counterexample `cantileverMomentZs_tip_ne_signOmittedFresnelTipZs` at `μ = 1` are proved.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Linearized Timoshenko BVP and simply supported midspan-force benchmark -/

private lemma eqOn_Icc_of_derivWithin_eq_at {a ξ₀ : ℝ} (ha : 0 < a) (hξ₀ : ξ₀ ∈ Icc 0 a)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Icc 0 a)) (hg : DifferentiableOn ℝ g (Icc 0 a))
    (hd : ∀ ξ ∈ Icc 0 a, derivWithin f (Icc 0 a) ξ = derivWithin g (Icc 0 a) ξ)
    (h0 : f ξ₀ = g ξ₀) : EqOn f g (Icc 0 a) := by
  have hud := uniqueDiffOn_Icc ha
  exact (convex_Icc 0 a).eqOn_of_fderivWithin_eq hf hg hud (fun ξ hξ ↦ by
    rw [(hf ξ hξ).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hud ξ hξ),
      (hg ξ hξ).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hud ξ hξ), hd ξ hξ]) hξ₀ h0

/-- Linearized planar Timoshenko beam differential equations on `[0, a]` for downward deflection
`w`, clockwise rotation `φ`, shear `Q`, and load `q`: `Q = GA_s (w' - φ)`, `EI φ'' + Q = 0`,
`-Q' = q`. -/
def LinearTimoshenkoEquilibrium (S : SectionStiffness) (a : ℝ) (q w φ Q : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 a, Q ξ = S.shear * (derivWithin w (Icc 0 a) ξ - φ ξ) ∧
    S.bending * derivWithin (derivWithin φ (Icc 0 a)) (Icc 0 a) ξ + Q ξ = 0 ∧
    -derivWithin Q (Icc 0 a) ξ = q ξ
theorem LinearTimoshenkoEquilibrium_def (S : SectionStiffness) (a : ℝ) (q w φ Q : ℝ → ℝ) :
    LinearTimoshenkoEquilibrium S a q w φ Q = (∀ ξ ∈ Icc 0 a,
      Q ξ = S.shear * (derivWithin w (Icc 0 a) ξ - φ ξ) ∧
      S.bending * derivWithin (derivWithin φ (Icc 0 a)) (Icc 0 a) ξ + Q ξ = 0 ∧
      -derivWithin Q (Icc 0 a) ξ = q ξ) := by rfl

/-- Exact linearized Timoshenko rotation `φ(ξ) = (F / (16 EI)) (L^2 - 4 ξ^2)` on `[0, L / 2]`. -/
def simplySupportedHalfPhi (S : SectionStiffness) (L F ξ : ℝ) : ℝ :=
  (F / (16 * S.bending)) * (L ^ 2 - 4 * ξ ^ 2)
theorem simplySupportedHalfPhi_def (S : SectionStiffness) (L F ξ : ℝ) :
    simplySupportedHalfPhi S L F ξ = (F / (16 * S.bending)) * (L ^ 2 - 4 * ξ ^ 2) := by rfl

/-- Exact linearized Timoshenko deflection `w(ξ)` on `[0, L / 2]` under midspan load `F`. -/
def simplySupportedHalfDeflection (S : SectionStiffness) (L F ξ : ℝ) : ℝ :=
  (F / (48 * S.bending)) * ξ * (3 * L ^ 2 - 4 * ξ ^ 2) + (F / (2 * S.shear)) * ξ
theorem simplySupportedHalfDeflection_def (S : SectionStiffness) (L F ξ : ℝ) :
    simplySupportedHalfDeflection S L F ξ =
      (F / (48 * S.bending)) * ξ * (3 * L ^ 2 - 4 * ξ ^ 2) + (F / (2 * S.shear)) * ξ := by rfl
@[simp, grind =] theorem simplySupportedHalfDeflection_zero (S : SectionStiffness) (L F : ℝ) :
    simplySupportedHalfDeflection S L F 0 = 0 := by simp [simplySupportedHalfDeflection_def]

/-- Existence of the linearized Timoshenko BVP solution on `[0, L / 2]` under midspan load `F`. -/
theorem simplySupportedHalf_timoshenko_bvp {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) (F : ℝ) :
    let a := L / 2; let w := simplySupportedHalfDeflection S L F
    let φ := simplySupportedHalfPhi S L F; let Q : ℝ → ℝ := fun _ ↦ F / 2
    LinearTimoshenkoEquilibrium S a (fun _ ↦ 0) w φ Q ∧
      w 0 = 0 ∧ derivWithin φ (Icc 0 a) 0 = 0 ∧ φ a = 0 ∧ Q a = F / 2 := by
  intro a w φ Q; have ha : 0 < a := half_pos hL; have hud := uniqueDiffOn_Icc ha
  have hEI := S.bending_ne_zero hS; have hGAs := S.shear_ne_zero hS
  have hdφ : ∀ ξ ∈ Icc 0 a, derivWithin φ (Icc 0 a) ξ = -(F / (2 * S.bending)) * ξ := fun ξ hξ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ L ^ 2 - 4 * s ^ 2) (-8 * ξ) ξ :=
      (((hasDerivAt_pow 2 ξ).const_mul 4).const_sub (L ^ 2)).congr_deriv (by ring)
    exact (((hp.const_mul (F / (16 * S.bending))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [φ]; rw [simplySupportedHalfPhi_def])).congr_deriv
      (by ring)).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hddφ : ∀ ξ ∈ Icc 0 a,
      derivWithin (derivWithin φ (Icc 0 a)) (Icc 0 a) ξ = -(F / (2 * S.bending)) := fun ξ hξ ↦
    ((((hasDerivWithinAt_id ξ (Icc 0 a)).const_mul (-(F / (2 * S.bending)))).congr_deriv
      (by ring)).congr hdφ (hdφ ξ hξ)).derivWithin (hud ξ hξ)
  have hdw : ∀ ξ ∈ Icc 0 a, derivWithin w (Icc 0 a) ξ = φ ξ + (F / 2) / S.shear := fun ξ hξ ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ 3 * L ^ 2 * s - 4 * s ^ 3) (3 * L ^ 2 - 12 * ξ ^ 2) ξ :=
      (((hasDerivAt_id ξ).const_mul (3 * L ^ 2)).fun_sub
        ((hasDerivAt_pow 3 ξ).const_mul 4)).congr_deriv (by ring)
    exact ((((hc.const_mul (F / (48 * S.bending))).fun_add
      ((hasDerivAt_id ξ).const_mul (F / (2 * S.shear)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [w]; rw [simplySupportedHalfDeflection_def]; ring)
      ).congr_deriv (by dsimp [φ]; rw [simplySupportedHalfPhi_def]; ring)
      ).hasDerivWithinAt.derivWithin (hud ξ hξ)
  refine ⟨fun ξ hξ ↦ ⟨?_, ?_, ?_⟩, simplySupportedHalfDeflection_zero S L F,
    by rw [hdφ 0 ⟨le_rfl, ha.le⟩, mul_zero],
    by dsimp [φ, a]; rw [simplySupportedHalfPhi_def]; ring, rfl⟩
  · rw [hdw ξ hξ]; dsimp [Q]; field_simp; ring
  · rw [hddφ ξ hξ]; dsimp [Q]; field_simp; ring
  · dsimp [Q]; rw [(hasDerivWithinAt_const ξ (Icc 0 a) (F / 2)).derivWithin (hud ξ hξ), neg_zero]

/-- Uniqueness of the linearized Timoshenko BVP solution on `[0, L / 2]` under midspan load `F`. -/
theorem simplySupportedHalf_timoshenko_unique {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) (F : ℝ) {w φ Q : ℝ → ℝ}
    (hw : DifferentiableOn ℝ w (Icc 0 (L / 2))) (hφ : ContDiffOn ℝ 2 φ (Icc 0 (L / 2)))
    (hQ : DifferentiableOn ℝ Q (Icc 0 (L / 2)))
    (heq : LinearTimoshenkoEquilibrium S (L / 2) (fun _ ↦ 0) w φ Q)
    (hw0 : w 0 = 0) (hdφ0 : derivWithin φ (Icc 0 (L / 2)) 0 = 0)
    (hφa : φ (L / 2) = 0) (hQa : Q (L / 2) = F / 2) :
    EqOn w (simplySupportedHalfDeflection S L F) (Icc 0 (L / 2)) ∧
      EqOn φ (simplySupportedHalfPhi S L F) (Icc 0 (L / 2)) ∧
      EqOn Q (fun _ ↦ F / 2) (Icc 0 (L / 2)) := by
  set a := L / 2; have ha : 0 < a := half_pos hL; have hud := uniqueDiffOn_Icc ha
  have h0_mem : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩; have ha_mem : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  have hEI := S.bending_ne_zero hS; have hGAs := S.shear_ne_zero hS
  obtain ⟨heq₀, hw0₀, hdφ0₀, hφa₀, hQa₀⟩ := simplySupportedHalf_timoshenko_bvp hS hL F
  set w₀ := simplySupportedHalfDeflection S L F; set φ₀ := simplySupportedHalfPhi S L F
  have hw₀_diff : DifferentiableOn ℝ w₀ (Icc 0 a) := by
    rw [show w₀ = _ from funext (simplySupportedHalfDeflection_def S L F)]; fun_prop
  have hφ₀_c2 : ContDiffOn ℝ 2 φ₀ (Icc 0 a) := by
    rw [show φ₀ = _ from funext (simplySupportedHalfPhi_def S L F)]; fun_prop
  have hQ_eq : EqOn Q (fun _ ↦ F / 2) (Icc 0 a) := eqOn_Icc_of_derivWithin_eq_at ha ha_mem hQ
    (differentiableOn_const (F / 2)) (fun ξ hξ ↦ by linarith [(heq ξ hξ).2.2, (heq₀ ξ hξ).2.2])
    (hQa.trans hQa₀.symm)
  have hdφ_eq : EqOn (derivWithin φ (Icc 0 a)) (derivWithin φ₀ (Icc 0 a)) (Icc 0 a) :=
    eqOn_Icc_of_derivWithin_eq_at ha h0_mem
      ((hφ.derivWithin hud (m := 1) (by norm_num)).differentiableOn one_ne_zero)
      ((hφ₀_c2.derivWithin hud (m := 1) (by norm_num)).differentiableOn one_ne_zero)
      (fun ξ hξ ↦ by
        have h1 := (heq ξ hξ).2.1; have h2 := (heq₀ ξ hξ).2.1; rw [hQ_eq hξ] at h1
        exact mul_left_cancel₀ hEI (by linarith)) (hdφ0.trans hdφ0₀.symm)
  have hφ_eq : EqOn φ φ₀ (Icc 0 a) := eqOn_Icc_of_derivWithin_eq_at ha ha_mem
    (hφ.differentiableOn (by norm_num)) (hφ₀_c2.differentiableOn (by norm_num))
    (fun _ hξ ↦ hdφ_eq hξ) (hφa.trans hφa₀.symm)
  have hw_eq : EqOn w w₀ (Icc 0 a) := eqOn_Icc_of_derivWithin_eq_at ha h0_mem hw hw₀_diff
    (fun ξ hξ ↦ by
      have h1 := (heq ξ hξ).1; have h2 := (heq₀ ξ hξ).1; rw [hQ_eq hξ, hφ_eq hξ] at h1
      linarith [mul_left_cancel₀ hGAs (h1.symm.trans h2)]) (hw0.trans hw0₀.symm)
  exact ⟨hw_eq, hφ_eq, hQ_eq⟩

/-- Exact midspan deflection `w(L / 2) = F L^3 / (48 EI) + F L / (4 GA_s)`. -/
theorem simplySupportedMidspanDeflection_eq (S : SectionStiffness) (L F : ℝ) :
    simplySupportedHalfDeflection S L F (L / 2) =
      F * L ^ 3 / (48 * S.bending) + F * L / (4 * S.shear) := by
  rw [simplySupportedHalfDeflection_def]; ring

/-- Normalized midspan deflection `w(L / 2) / L = F L^2 / (48 EI) + F / (4 GA_s)` (`L ≠ 0`). -/
theorem simplySupportedMidspanNormalized_eq (S : SectionStiffness) {L : ℝ} (hL : L ≠ 0) (F : ℝ) :
    simplySupportedHalfDeflection S L F (L / 2) / L =
      F * L ^ 2 / (48 * S.bending) + F / (4 * S.shear) := by
  rw [simplySupportedMidspanDeflection_eq]; field_simp

/-- Normalized midspan deflection `(F L^2 / EI) (1 / 48) (1 + 3 h^2 / L^2)` at `ν = 1 / 4`. -/
theorem simplySupportedMidspanNormalized_isotropicRectangular {E b h L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) (F : ℝ) :
    let S := SectionStiffness.isotropicRectangular E (1 / 4) b h
    simplySupportedHalfDeflection S L F (L / 2) / L =
      (F * L ^ 2 / S.bending) * (1 / 48) * (1 + 3 * h ^ 2 / L ^ 2) := by
  intro S; have hE0 := hE.ne'; have hb0 := hb.ne'; have hh0 := hh.ne'; have hL0 := hL.ne'
  rw [simplySupportedMidspanNormalized_eq S hL0 F]; dsimp only [S]
  rw [SectionStiffness.isotropicRectangular_bending, SectionStiffness.isotropicRectangular_shear]
  field_simp; ring

/-- Exact dimensionless initial midspan stiffness `48 / (1 + 12 EI / (GA_s L^2))`. -/
def exactMidspanStiffness (S : SectionStiffness) (L : ℝ) : ℝ :=
  48 / (1 + 12 * S.bending / (S.shear * L ^ 2))
theorem exactMidspanStiffness_def (S : SectionStiffness) (L : ℝ) :
    exactMidspanStiffness S L = 48 / (1 + 12 * S.bending / (S.shear * L ^ 2)) := by rfl

/-- Strict positivity of `exactMidspanStiffness S L` for `S.IsPositive` and `0 < L`. -/
theorem exactMidspanStiffness_pos {S : SectionStiffness} (hS : S.IsPositive) {L : ℝ} (hL : 0 < L) :
    0 < exactMidspanStiffness S L := by
  have hs := S.shear_pos hS; have hb := S.bending_pos hS; rw [exactMidspanStiffness_def]; positivity

/-- Load-deflection proportionality `(w(L / 2) / L) * exactMidspanStiffness S L = F L^2 / EI`. -/
theorem simplySupportedMidspan_mul_exactMidspanStiffness {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) (F : ℝ) :
    (simplySupportedHalfDeflection S L F (L / 2) / L) * exactMidspanStiffness S L =
      F * L ^ 2 / S.bending := by
  have hs := S.shear_pos hS; have hb := S.bending_pos hS
  have hden_pos : 0 < 1 + 12 * S.bending / (S.shear * L ^ 2) := by positivity
  have hden := hden_pos.ne'; have hs0 := hs.ne'; have hb0 := hb.ne'; have hL0 := hL.ne'
  rw [simplySupportedMidspanNormalized_eq S hL0 F, exactMidspanStiffness_def]; field_simp; ring

/-- Dimensionless midspan stiffness `48 / (1 + 3 (h / L)^2)` for an isotropic rectangular section
(`ν = 1 / 4`). -/
theorem exactMidspanStiffness_isotropicRectangular {E b h L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) :
    exactMidspanStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b h) L =
      48 / (1 + 3 * (h / L) ^ 2) := by
  have hE0 := hE.ne'; have hb0 := hb.ne'; have hh0 := hh.ne'; have hL0 := hL.ne'
  have hratio : 12 * (SectionStiffness.isotropicRectangular E (1 / 4) b h).bending /
      ((SectionStiffness.isotropicRectangular E (1 / 4) b h).shear * L ^ 2) = 3 * (h / L) ^ 2 := by
    rw [SectionStiffness.isotropicRectangular_bending, SectionStiffness.isotropicRectangular_shear]
    field_simp; ring
  rw [exactMidspanStiffness_def, hratio]

/-- Exact rational stiffnesses `768 / 19`, `3072 / 67`, and `12288 / 259` at depth-to-span ratios
`1 / 4`, `1 / 8`, and `1 / 16` (`ν = 1 / 4`). -/
theorem exactMidspanStiffness_slenderness_values {E b L : ℝ} (hE : 0 < E) (hb : 0 < b)
    (hL : 0 < L) :
    exactMidspanStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b (L / 4)) L = 768 / 19 ∧
      exactMidspanStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b (L / 8)) L =
        3072 / 67 ∧
      exactMidspanStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b (L / 16)) L =
        12288 / 259 := by
  have hL0 := hL.ne'; refine ⟨?_, ?_, ?_⟩ <;>
    (rw [exactMidspanStiffness_isotropicRectangular hE hb (by positivity) hL]; field_simp; norm_num)

/-! ### Closed-form `N`-segment staggered-FD initial stiffness and locking-free convergence -/

/-- Closed-form tangent state of `N` uniform segments at the undeformed horizontal beam. -/
def reissnerFDTangentUndeformed (N : ℕ) (C : SectionCompliance)
    (dξ dXab dZab dMab dφa : ℝ) : ReissnerFDTangentState where
  dx := -(N : ℝ) * dξ * C.axial * dXab
  dz := -(N : ℝ) * dξ * C.shear * dZab - (N : ℝ) * dξ * dφa +
    (N : ℝ) ^ 2 * dξ ^ 2 / 2 * C.bending * dMab +
    ((N : ℝ) ^ 3 - (N : ℝ)) / 6 * dξ ^ 3 * C.bending * dZab
  dφ := dφa - (N : ℝ) * dξ * C.bending * dMab - (N : ℝ) ^ 2 * dξ ^ 2 / 2 * C.bending * dZab
  dMp := 0
  dM := -dMab - (N : ℝ) * dξ * dZab
theorem reissnerFDTangentUndeformed_def (N : ℕ) (C : SectionCompliance)
    (dξ dXab dZab dMab dφa : ℝ) :
    reissnerFDTangentUndeformed N C dξ dXab dZab dMab dφa =
      ⟨-(N : ℝ) * dξ * C.axial * dXab,
        -(N : ℝ) * dξ * C.shear * dZab - (N : ℝ) * dξ * dφa +
          (N : ℝ) ^ 2 * dξ ^ 2 / 2 * C.bending * dMab +
          ((N : ℝ) ^ 3 - (N : ℝ)) / 6 * dξ ^ 3 * C.bending * dZab,
        dφa - (N : ℝ) * dξ * C.bending * dMab - (N : ℝ) ^ 2 * dξ ^ 2 / 2 * C.bending * dZab,
        0, -dMab - (N : ℝ) * dξ * dZab⟩ := by rfl

/-- Closed-form evaluation of `reissnerFDTangentLoop` on `N` uniform segments at the undeformed
horizontal reference state `(fa = 0, ra = 0, Pxh = 0, Pzh = 0, mh = 0)`. -/
theorem reissnerFDTangentLoop_undeformed (N : ℕ) (C : SectionCompliance)
    (dξ dXab dZab dMab dφa : ℝ) :
    reissnerFDTangentLoop N (fun _ ↦ C) dξ 0 0 0 0 0 ![dXab, dZab, dMab] dφa =
      reissnerFDTangentUndeformed N C dξ dXab dZab dMab dφa := by
  let fa : ℝ → Fin 3 → ℝ := fun t ↦ (0 : Fin 3 → ℝ) + t • ![dXab, dZab, dMab]
  let ra : ℝ → Fin 3 → ℝ := fun t ↦ (0 : Fin 3 → ℝ) + t • ![0, 0, dφa]
  have hra0_vec : ![(0 : ℝ), 0, 0] = (0 : Fin 3 → ℝ) := by ext i; fin_cases i <;> rfl
  have hlin (c : ℝ) : HasDerivAt (fun t : ℝ ↦ t * c) c 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const c).congr_deriv (one_mul c)
  have hderiv : HasReissnerFDStateDerivAt
      (fun t ↦ reissnerFDLoop N (fun _ ↦ C) dξ 0 0 0 (fa t) (ra t))
      (reissnerFDTangentUndeformed N C dξ dXab dZab dMab dφa) := by
    induction N with
    | zero =>
      rw [hasReissnerFDStateDerivAt_def, reissnerFDTangentUndeformed_def]
      simp only [reissnerFDLoop_zero, reissnerFDInit_def, Nat.cast_zero, zero_mul, neg_zero,
        sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      exact ⟨by simpa [fa, ra] using hasDerivAt_const (0 : ℝ) (0 : ℝ),
        by simpa [fa, ra] using hasDerivAt_const (0 : ℝ) (0 : ℝ),
        by simpa [fa, ra] using hlin dφa, hasDerivAt_const 0 0,
        by simpa [fa, ra] using (hlin dMab).fun_neg⟩
    | succ n ih =>
      rw [hasReissnerFDStateDerivAt_def] at ih ⊢; obtain ⟨hdx, hdz, hdφ, hdMp, hdM⟩ := ih
      let st : ℝ → ReissnerFDStepState :=
        fun t ↦ reissnerFDLoop n (fun _ ↦ C) dξ 0 0 0 (fa t) (ra t)
      have hst0 : st 0 = ⟨(n : ℝ) * dξ, 0, 0, 0, 0⟩ := by
        have hfa_0 : fa 0 = 0 := by simp [fa]
        have hra_0 : ra 0 = ![0, 0, 0] := by simp [ra, hra0_vec]
        dsimp [st]; rw [hfa_0, hra_0, reissnerFDLoop_undeformed]; simp
      set dstn := reissnerFDTangentUndeformed n C dξ dXab dZab dMab dφa
      set dst1 := reissnerFDTangentUndeformed (n + 1) C dξ dXab dZab dMab dφa
      set dφh := dstn.dφ + C.bending * dstn.dM * (dξ / 2)
      have hφh0 : reissnerFDMidPhi C dξ (st 0) = 0 := by simp [reissnerFDMidPhi_def, hst0]
      have hφh : HasDerivAt (fun t ↦ reissnerFDMidPhi C dξ (st t)) dφh 0 :=
        (hdφ.fun_add ((hdM.const_mul C.bending).mul_const (dξ / 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by dsimp only; rw [reissnerFDMidPhi_def])
      have hcos : HasDerivAt (fun t ↦ Real.cos (reissnerFDMidPhi C dξ (st t))) 0 0 :=
        hφh.cos.congr_deriv (by rw [hφh0, Real.sin_zero]; ring)
      have hsin : HasDerivAt (fun t ↦ Real.sin (reissnerFDMidPhi C dξ (st t))) dφh 0 :=
        hφh.sin.congr_deriv (by rw [hφh0, Real.cos_zero, one_mul])
      have hfa0 : HasDerivAt (fun t ↦ fa t 0) dXab 0 := by simpa [fa] using hlin dXab
      have hfa1 : HasDerivAt (fun t ↦ fa t 1) dZab 0 := by simpa [fa] using hlin dZab
      have hfa2 : HasDerivAt (fun t ↦ fa t 2) dMab 0 := by simpa [fa] using hlin dMab
      have hNh0 : reissnerFDMidNormal C dξ 0 0 (fa 0) (st 0) = 0 := by
        simp [reissnerFDMidNormal_def, reissnerIntNormal_def, fa, hφh0]
      have hQh0 : reissnerFDMidShear C dξ 0 0 (fa 0) (st 0) = 0 := by
        simp [reissnerFDMidShear_def, reissnerIntShear_def, fa, hφh0]
      have hNh : HasDerivAt (fun t ↦ reissnerFDMidNormal C dξ 0 0 (fa t) (st t)) (-dXab) 0 :=
        (((hfa0.fun_neg.fun_mul hcos).fun_add (hfa1.fun_mul hsin)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [reissnerFDMidNormal_def, reissnerIntNormal_def])
          ).congr_deriv (by simp [fa, hφh0])
      have hQh : HasDerivAt (fun t ↦ reissnerFDMidShear C dξ 0 0 (fa t) (st t)) (-dZab) 0 :=
        (((hfa0.fun_neg.fun_mul hsin).fun_sub (hfa1.fun_mul hcos)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [reissnerFDMidShear_def, reissnerIntShear_def])
          ).congr_deriv (by simp [fa, hφh0])
      have hεh : HasDerivAt (fun t ↦ reissnerFDMidAxialStrain C dξ 0 0 (fa t) (st t))
          (-C.axial * dXab) 0 := ((hNh.const_mul C.axial).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by rw [reissnerFDMidAxialStrain_def])).congr_deriv (by ring)
      have hγh : HasDerivAt (fun t ↦ reissnerFDMidShearStrain C dξ 0 0 (fa t) (st t))
          (-C.shear * dZab) 0 := ((hQh.const_mul C.shear).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by rw [reissnerFDMidShearStrain_def])).congr_deriv (by ring)
      have hεh0 : reissnerFDMidAxialStrain C dξ 0 0 (fa 0) (st 0) = 0 := by
        rw [reissnerFDMidAxialStrain_def, hNh0, mul_zero]
      have hγh0 : reissnerFDMidShearStrain C dξ 0 0 (fa 0) (st 0) = 0 := by
        rw [reissnerFDMidShearStrain_def, hQh0, mul_zero]
      have hΔx : HasDerivAt (fun t ↦ reissnerFDDeltaX C dξ 0 0 (fa t) (st t))
          (-C.axial * dXab * dξ) 0 :=
        ((((((hεh.const_add 1).fun_mul hcos).fun_add (hγh.fun_mul hsin)).mul_const dξ
          ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
            rw [reissnerFDDeltaX_def, reissnerVelX_def])).congr_deriv
          (by rw [hφh0, hεh0, hγh0, Real.cos_zero, Real.sin_zero]; ring))
      have hΔz : HasDerivAt (fun t ↦ reissnerFDDeltaZ C dξ 0 0 (fa t) (st t))
          ((-C.shear * dZab - dφh) * dξ) 0 :=
        (((((hγh.fun_mul hcos).fun_sub ((hεh.const_add 1).fun_mul hsin)).mul_const dξ
          ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
            rw [reissnerFDDeltaZ_def, reissnerVelZ_def])).congr_deriv
          (by rw [hφh0, hεh0, hγh0, Real.cos_zero, Real.sin_zero]; ring))
      have hΔx0 : reissnerFDDeltaX C dξ 0 0 (fa 0) (st 0) = dξ := by
        rw [reissnerFDDeltaX_def, reissnerVelX_def, hεh0, hγh0, hφh0, Real.cos_zero, Real.sin_zero]
        ring
      have hΔz0 : reissnerFDDeltaZ C dξ 0 0 (fa 0) (st 0) = 0 := by
        rw [reissnerFDDeltaZ_def, reissnerVelZ_def, hεh0, hγh0, hφh0, Real.cos_zero, Real.sin_zero]
        ring
      have hxi : HasDerivAt (fun t ↦ (st t).x + reissnerFDDeltaX C dξ 0 0 (fa t) (st t))
          dst1.dx 0 := (hdx.fun_add hΔx).congr_deriv (by
        simp [dstn, dst1, reissnerFDTangentUndeformed_def]; ring)
      have hzi : HasDerivAt (fun t ↦ (st t).z + reissnerFDDeltaZ C dξ 0 0 (fa t) (st t))
          dst1.dz 0 := (hdz.fun_add hΔz).congr_deriv (by
        simp [dφh, dstn, dst1, reissnerFDTangentUndeformed_def]; ring)
      have hMpi : HasDerivAt (fun t ↦ (st t).Mp - 0 * dξ +
          0 * reissnerFDDeltaZ C dξ 0 0 (fa t) (st t) -
          0 * reissnerFDDeltaX C dξ 0 0 (fa t) (st t)) dst1.dMp 0 := by
        simpa [dstn, dst1, reissnerFDTangentUndeformed_def] using hdMp
      have hMi : HasDerivAt (fun t ↦ intBendingMoment (fa t 0) (fa t 1) (fa t 2) (ra t 0) (ra t 1)
          ((st t).x + reissnerFDDeltaX C dξ 0 0 (fa t) (st t))
          ((st t).z + reissnerFDDeltaZ C dξ 0 0 (fa t) (st t)) ((st t).Mp)) dst1.dM 0 := by
        refine ((((hfa2.fun_neg.fun_add (hfa0.fun_mul hzi)).fun_sub
          (hfa1.fun_mul hxi)).fun_add hdMp).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            have hr0 : ra t 0 = 0 := by simp [ra]
            have hr1 : ra t 1 = 0 := by simp [ra]
            rw [intBendingMoment_def, hr0, hr1, sub_zero, sub_zero])).congr_deriv ?_
        rw [hΔx0, hΔz0]; simp [fa, hst0, dstn, dst1, reissnerFDTangentUndeformed_def]; ring
      have hφi : HasDerivAt (fun t ↦ reissnerFDMidPhi C dξ (st t) +
          C.bending * intBendingMoment (fa t 0) (fa t 1) (fa t 2) (ra t 0) (ra t 1)
            ((st t).x + reissnerFDDeltaX C dξ 0 0 (fa t) (st t))
            ((st t).z + reissnerFDDeltaZ C dξ 0 0 (fa t) (st t)) ((st t).Mp) * (dξ / 2))
          dst1.dφ 0 :=
        (hφh.fun_add ((hMi.const_mul C.bending).mul_const (dξ / 2))).congr_deriv (by
          simp [dφh, dstn, dst1, reissnerFDTangentUndeformed_def]; ring)
      have hstep_eq : ∀ t, reissnerFDLoop (n + 1) (fun _ ↦ C) dξ 0 0 0 (fa t) (ra t) =
          reissnerFDStep C dξ 0 0 0 (fa t) (ra t) (st t) := fun _ ↦ by
        rw [reissnerFDLoop_succ]; rfl
      simp only [hstep_eq, reissnerFDStep_def]
      exact ⟨hxi, hzi, hφi.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp),
        hMpi, hMi.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)⟩
  have href := hasDerivAt_reissnerFDLoop N (fun _ ↦ C) dξ 0 0 0 0 0 ![dXab, dZab, dMab] dφa
  rw [hasReissnerFDStateDerivAt_def] at hderiv href
  ext
  · exact href.1.unique hderiv.1
  · exact href.2.1.unique hderiv.2.1
  · exact href.2.2.1.unique hderiv.2.2.1
  · exact href.2.2.2.1.unique hderiv.2.2.2.1
  · exact href.2.2.2.2.unique hderiv.2.2.2.2

/-- Exact `N`-segment linearized half-beam solution on `[0, L / 2]` (`1 ≤ N`) for any compliance
triple `C` under `dM_ab = 0`, `dZ_ab = -F / 2`, and symmetry `dφ_N = 0`. -/
theorem reissnerFDTangentLoop_halfBeam_midspan (C : SectionCompliance) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (F : ℝ) :
    let dξ := gridStep (L / 2) N
    let dst := fun dφa ↦ reissnerFDTangentLoop N (fun _ ↦ C) dξ 0 0 0 0 0 ![0, -F / 2, 0] dφa
    (∀ dφa : ℝ, (dst dφa).dφ = 0 ↔ dφa = -C.bending * F * L ^ 2 / 16) ∧
      (dst (-C.bending * F * L ^ 2 / 16)).dz =
        (C.bending * F * L ^ 3 / 48) * (1 + 1 / (2 * (N : ℝ) ^ 2)) + C.shear * F * L / 4 ∧
      (dst (-C.bending * F * L ^ 2 / 16)).dz / L =
        (C.bending * F * L ^ 2 / 48) * (1 + 1 / (2 * (N : ℝ) ^ 2)) + C.shear * F / 4 := by
  intro dξ dst
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hL0 := hL.ne'
  have hdξ_eq : dξ = L / (2 * (N : ℝ)) := by dsimp [dξ]; rw [gridStep_def]; ring
  refine ⟨fun dφa ↦ ?_, ?_, ?_⟩
  · dsimp [dst]
    rw [reissnerFDTangentLoop_undeformed, reissnerFDTangentUndeformed_def]
    dsimp only
    rw [hdξ_eq]
    field_simp
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · dsimp [dst]; rw [reissnerFDTangentLoop_undeformed, reissnerFDTangentUndeformed_def]
    dsimp only; rw [hdξ_eq]; field_simp; ring
  · dsimp [dst]; rw [reissnerFDTangentLoop_undeformed, reissnerFDTangentUndeformed_def]
    dsimp only; rw [hdξ_eq]; field_simp; ring

/-- Exact `N`-segment normalized midspan deflection (`C = S.toCompliance`):
`w_N / L = (F L^2 / (48 EI)) (1 + 1 / (2 N^2)) + F / (4 GA_s)`. -/
theorem reissnerFDTangentLoop_halfBeam_toCompliance (S : SectionStiffness) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (F : ℝ) :
    let dφa := -S.toCompliance.bending * F * L ^ 2 / 16
    let dst := reissnerFDTangentLoop N (fun _ ↦ S.toCompliance) (gridStep (L / 2) N)
      0 0 0 0 0 ![0, -F / 2, 0] dφa
    dst.dφ = 0 ∧ dst.dz / L = (F * L ^ 2 / (48 * S.bending)) * (1 + 1 / (2 * (N : ℝ) ^ 2)) +
      F / (4 * S.shear) := by
  intro dφa dst
  obtain ⟨hφ, _, hdz⟩ := reissnerFDTangentLoop_halfBeam_midspan S.toCompliance hL hN F
  refine ⟨(hφ dφa).mpr rfl, ?_⟩; dsimp [dst, dφa] at hdz ⊢
  rw [hdz, SectionStiffness.toCompliance_bending, SectionStiffness.toCompliance_shear]; ring

/-- Kirchhoff zero-shear compliance specialization (`kirchhoffCompliance EA EI`): setting `C_s = 0`
preserves quadratic `1 + 1 / (2 N^2)` convergence to `F L^2 / (48 EI)` without shear locking. -/
theorem reissnerFDTangentLoop_halfBeam_kirchhoff (EA EI : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (F : ℝ) :
    let C := kirchhoffCompliance EA EI; let dφa := -C.bending * F * L ^ 2 / 16
    let dst := reissnerFDTangentLoop N (fun _ ↦ C) (gridStep (L / 2) N)
      0 0 0 0 0 ![0, -F / 2, 0] dφa
    dst.dφ = 0 ∧ dst.dz / L = (F * L ^ 2 / (48 * EI)) * (1 + 1 / (2 * (N : ℝ) ^ 2)) := by
  intro C dφa dst; obtain ⟨hφ, _, hdz⟩ := reissnerFDTangentLoop_halfBeam_midspan C hL hN F
  refine ⟨(hφ dφa).mpr rfl, ?_⟩; dsimp [dst, dφa, C] at hdz ⊢
  rw [hdz, kirchhoffCompliance_bending, kirchhoffCompliance_shear]; ring

/-- Closed-form `N`-segment discrete dimensionless midspan stiffness
`48 / (1 + 1 / (2 N^2) + 12 EI / (GA_s L^2))`. -/
def discreteMidspanStiffness (S : SectionStiffness) (L : ℝ) (N : ℕ) : ℝ :=
  48 / (1 + 1 / (2 * (N : ℝ) ^ 2) + 12 * S.bending / (S.shear * L ^ 2))
theorem discreteMidspanStiffness_def (S : SectionStiffness) (L : ℝ) (N : ℕ) :
    discreteMidspanStiffness S L N =
      48 / (1 + 1 / (2 * (N : ℝ) ^ 2) + 12 * S.bending / (S.shear * L ^ 2)) := by rfl

/-- Strict positivity of `discreteMidspanStiffness S L N` for `S.IsPositive`, `0 < L`, `1 ≤ N`. -/
theorem discreteMidspanStiffness_pos {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) : 0 < discreteMidspanStiffness S L N := by
  have hs := S.shear_pos hS; have hb := S.bending_pos hS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [discreteMidspanStiffness_def]; positivity

/-- Discrete load-deflection identity `(w_N / L) * discreteMidspanStiffness S L N = F L^2 / EI`. -/
theorem reissnerFDTangentLoop_halfBeam_mul_discreteMidspanStiffness {S : SectionStiffness}
    (hS : S.IsPositive) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (F : ℝ) :
    let dφa := -S.toCompliance.bending * F * L ^ 2 / 16
    let dst := reissnerFDTangentLoop N (fun _ ↦ S.toCompliance) (gridStep (L / 2) N)
      0 0 0 0 0 ![0, -F / 2, 0] dφa
    (dst.dz / L) * discreteMidspanStiffness S L N = F * L ^ 2 / S.bending := by
  intro dφa dst; have hs := S.shear_pos hS; have hb := S.bending_pos hS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 1 + 1 / (2 * (N : ℝ) ^ 2) + 12 * S.bending / (S.shear * L ^ 2) := by
    positivity
  have hden := hden_pos.ne'; have hs0 := hs.ne'; have hb0 := hb.ne'
  have hL0 := hL.ne'; have hN0 := hNpos.ne'
  obtain ⟨_, hdz⟩ := reissnerFDTangentLoop_halfBeam_toCompliance S hL hN F
  dsimp only [dst, dφa] at hdz ⊢; rw [hdz, discreteMidspanStiffness_def]; field_simp; ring

/-- At the undeformed straight horizontal state `(fa = 0, ra = 0, Px = 0, Pz = 0, mMid = 0)`,
`N` staggered Ziegler segments march to `((N : ℝ) * dξ, 0, 0, 0, 0)`. -/
theorem zieglerFDLoopAux_undeformed {S : SectionStiffness} (hS : S.IsPositive) (N : ℕ) (dξ : ℝ) :
    zieglerFDLoopAux S (zieglerImplicitShearAngle S) dξ 0 0 0 0 0 N =
      ⟨(N : ℝ) * dξ, 0, 0, 0, 0⟩ := by
  induction N with
  | zero =>
    simp [zieglerFDInit_def]
  | succ n ih =>
    rw [zieglerFDLoopAux_succ, ih, zieglerFDStep_def]
    dsimp only
    rw [show (0 : ℝ) + 0 / S.bending * (dξ / 2) = 0 by ring]
    simp only [Pi.zero_apply, add_zero, zieglerImplicitShearAngle_zero hS, sub_zero,
      Real.cos_zero, Real.sin_zero, mul_zero, zero_div, one_mul, neg_zero]
    ext <;> simp [Nat.cast_add]
    ring

/-- Exact coincidence of the linearized Ziegler and Reissner staggered finite-difference tangent
loops at the undeformed straight horizontal state (Section 4.1.3, lines 1294–1296 & Section 5,
line 1762): for every positive section `S`, `zieglerFDTangentLoopAux` produces the exact same
five linearized state components `(dx, dz, dφ, dMp, dM)` as `reissnerFDTangentUndeformed` at
`S.toCompliance`. -/
theorem zieglerFDTangentLoopAux_undeformed {S : SectionStiffness} (hS : S.IsPositive) (N : ℕ)
    (dξ dXab dZab dMab dφa : ℝ) :
    let rt := reissnerFDTangentUndeformed N S.toCompliance dξ dXab dZab dMab dφa
    zieglerFDTangentLoopAux S dξ 0 0 0 0 0 ![dXab, dZab, dMab] dφa N =
      ⟨rt.dx, rt.dz, rt.dφ, rt.dMp, rt.dM⟩ := by
  intro rt
  have ha0 := S.axial_ne_zero hS
  have hs0 := S.shear_ne_zero hS
  have hb0 := S.bending_ne_zero hS
  induction N with
  | zero =>
    dsimp only [rt]
    rw [zieglerFDTangentLoopAux_zero, zieglerFDTangentInit_def, reissnerFDTangentUndeformed_def]
    simp
  | succ n ih =>
    set rtn := reissnerFDTangentUndeformed n S.toCompliance dξ dXab dZab dMab dφa
    have hnext : zieglerFDStep S (zieglerImplicitShearAngle S) dξ 0 0 0 0 0
        ⟨(n : ℝ) * dξ, 0, 0, 0, 0⟩ = ⟨((n + 1 : ℕ) : ℝ) * dξ, 0, 0, 0, 0⟩ := by
      have h1 := zieglerFDLoopAux_undeformed hS (n + 1) dξ
      rw [zieglerFDLoopAux_succ, zieglerFDLoopAux_undeformed hS n dξ] at h1
      simpa only [Pi.zero_apply] using h1
    dsimp only [rt] at *
    rw [zieglerFDTangentLoopAux_succ, zieglerFDLoopAux_undeformed hS n dξ, ih,
      zieglerFDTangentStep_def]
    dsimp only
    simp only [Pi.zero_apply]
    rw [hnext, show (0 : ℝ) + 0 / S.bending * (dξ / 2) = 0 by ring]
    simp only [add_zero, zieglerImplicitShearAngle_zero hS, sub_zero,
      Real.cos_zero, Real.sin_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [zieglerDChi_def, zieglerMidStretch_def, zieglerMidFDeriv_def, zieglerMidFN_def,
      zieglerMidFQ_def]
    simp only [sub_zero, Real.cos_zero, Real.sin_zero, mul_zero, add_zero, neg_zero, zero_div,
      zero_pow (by norm_num : 2 ≠ 0), mul_one, one_mul]
    rw [reissnerFDTangentUndeformed_def]
    dsimp only [rtn]
    rw [reissnerFDTangentUndeformed_def, SectionStiffness.toCompliance_axial,
      SectionStiffness.toCompliance_shear, SectionStiffness.toCompliance_bending]
    ext <;>
      simp only [Nat.cast_add, Nat.cast_one] <;>
      field_simp <;>
      ring

/-- Exact coincidence of the Ziegler discrete initial midspan stiffness with
`discreteMidspanStiffness` (Section 4.1.3, lines 1294–1296): for every positive section `S`,
length `0 < L`, and `1 ≤ N` segments, the `N`-segment Ziegler discrete half-beam tangent state
satisfies `dst.dφ = 0` and `(dst.dz / L) * discreteMidspanStiffness S L N = F * L ^ 2 / S.bending`.
-/
theorem zieglerFDTangentLoop_halfBeam_mul_discreteMidspanStiffness {S : SectionStiffness}
    (hS : S.IsPositive) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (F : ℝ) :
    let dφa := -S.toCompliance.bending * F * L ^ 2 / 16
    let dst := zieglerFDTangentLoop S (L / 2) N 0 0 0 0 0 ![0, -F / 2, 0] dφa
    dst.dφ = 0 ∧ (dst.dz / L) * discreteMidspanStiffness S L N = F * L ^ 2 / S.bending := by
  intro dφa dst
  have heq : dst =
      let rt := reissnerFDTangentLoop N (fun _ ↦ S.toCompliance) (gridStep (L / 2) N)
        0 0 0 0 0 ![0, -F / 2, 0] dφa
      ⟨rt.dx, rt.dz, rt.dφ, rt.dMp, rt.dM⟩ := by
    dsimp only [dst]
    rw [zieglerFDTangentLoop_def, ← gridStep_def,
      zieglerFDTangentLoopAux_undeformed hS N (gridStep (L / 2) N) 0 (-F / 2) 0 dφa,
      reissnerFDTangentLoop_undeformed]
  have hφ := (reissnerFDTangentLoop_halfBeam_toCompliance S hL hN F).1
  have hstiff := reissnerFDTangentLoop_halfBeam_mul_discreteMidspanStiffness hS hL hN F
  dsimp only at hφ hstiff
  rw [heq]
  exact ⟨hφ, hstiff⟩

/-- Isotropic rectangular specialization (`ν = 1 / 4`) of `discreteMidspanStiffness`. -/
theorem discreteMidspanStiffness_isotropicRectangular {E b h L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) (N : ℕ) :
    discreteMidspanStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b h) L N =
      48 / (1 + 1 / (2 * (N : ℝ) ^ 2) + 3 * (h / L) ^ 2) := by
  have hE0 := hE.ne'; have hb0 := hb.ne'; have hh0 := hh.ne'; have hL0 := hL.ne'
  have hratio : 12 * (SectionStiffness.isotropicRectangular E (1 / 4) b h).bending /
      ((SectionStiffness.isotropicRectangular E (1 / 4) b h).shear * L ^ 2) = 3 * (h / L) ^ 2 := by
    rw [SectionStiffness.isotropicRectangular_bending, SectionStiffness.isotropicRectangular_shear]
    field_simp; ring
  rw [discreteMidspanStiffness_def, hratio]

/-- Exact rational discrete stiffness entries at `h / L = 1 / 4` (`N = 2, 4, 8`) and
`h / L = 1 / 16` (`N = 2, 4`). -/
theorem discreteMidspanStiffness_convergence_values {E b L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hL : 0 < L) :
    let S4 := SectionStiffness.isotropicRectangular E (1 / 4) b (L / 4)
    let S16 := SectionStiffness.isotropicRectangular E (1 / 4) b (L / 16)
    discreteMidspanStiffness S4 L 2 = 256 / 7 ∧ discreteMidspanStiffness S4 L 4 = 512 / 13 ∧
      discreteMidspanStiffness S4 L 8 = 2048 / 51 ∧ discreteMidspanStiffness S16 L 2 = 4096 / 97 ∧
      discreteMidspanStiffness S16 L 4 = 4096 / 89 := by
  intro S4 S16; have hL0 := hL.ne'; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [discreteMidspanStiffness_isotropicRectangular hE hb (by positivity) hL]
     field_simp; norm_num)

/-- As `N → ∞`, `discreteMidspanStiffness S L N` converges to `exactMidspanStiffness S L`. -/
theorem tendsto_discreteMidspanStiffness_atTop {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) :
    Tendsto (discreteMidspanStiffness S L) atTop (𝓝 (exactMidspanStiffness S L)) := by
  have hs := S.shear_pos hS; have hb := S.bending_pos hS
  have hden_pos : 0 < 1 + 12 * S.bending / (S.shear * L ^ 2) := by positivity
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ) ^ 2)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atTop_zero.comp (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (two_pos : (0 : ℝ) < 2))).congr
      fun _ ↦ (one_div _).symm
  have hsum : Tendsto (fun N : ℕ ↦
      1 + 1 / (2 * (N : ℝ) ^ 2) + 12 * S.bending / (S.shear * L ^ 2)) atTop
      (𝓝 (1 + 12 * S.bending / (S.shear * L ^ 2))) := by
    simpa [add_zero] using (hinv.const_add 1).add_const (12 * S.bending / (S.shear * L ^ 2))
  rw [exactMidspanStiffness_def]
  exact ((tendsto_const_nhds (x := (48 : ℝ))).div hsum hden_pos.ne').congr
    fun _ ↦ by dsimp only [Pi.div_apply]; rw [discreteMidspanStiffness_def]

/-- Exact formula for the relative initial-stiffness discretization error. -/
theorem discreteMidspanStiffness_relError_eq {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    (exactMidspanStiffness S L - discreteMidspanStiffness S L N) / exactMidspanStiffness S L =
      (1 / (2 * (N : ℝ) ^ 2)) /
        (1 + 1 / (2 * (N : ℝ) ^ 2) + 12 * S.bending / (S.shear * L ^ 2)) := by
  have hs := S.shear_pos hS; have hb := S.bending_pos hS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden1_pos : 0 < 1 + 12 * S.bending / (S.shear * L ^ 2) := by positivity
  have hden2_pos : 0 < 1 + 1 / (2 * (N : ℝ) ^ 2) + 12 * S.bending / (S.shear * L ^ 2) := by
    positivity
  have hden1 := hden1_pos.ne'; have hden2 := hden2_pos.ne'
  rw [exactMidspanStiffness_def, discreteMidspanStiffness_def]; field_simp; ring

/-- **Uniform Slenderness-Independent Relative Error Bound (Absence of Shear Locking)**: for every
positive section `S`, span `0 < L`, and `1 ≤ N`, the relative initial-stiffness discretization
error lies strictly in `(0, 1 / (2 N^2))`, uniformly in `h / L` and `GA_s`. -/
theorem discreteMidspanStiffness_relError_bounds {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    0 < (exactMidspanStiffness S L - discreteMidspanStiffness S L N) / exactMidspanStiffness S L ∧
      (exactMidspanStiffness S L - discreteMidspanStiffness S L N) / exactMidspanStiffness S L <
        1 / (2 * (N : ℝ) ^ 2) := by
  have hs := S.shear_pos hS; have hb := S.bending_pos hS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ : ℝ := 1 / (2 * (N : ℝ) ^ 2); set α : ℝ := 12 * S.bending / (S.shear * L ^ 2)
  have hδ : 0 < δ := by positivity
  have hα : 0 < α := by positivity
  rw [discreteMidspanStiffness_relError_eq hS hL hN]
  exact ⟨div_pos hδ (by linarith), (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

/-- Uniform sub-1% accuracy for `8 ≤ N` across all positive sections and slendernesses. -/
theorem discreteMidspanStiffness_relError_lt_one_percent {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 8 ≤ N) :
    (exactMidspanStiffness S L - discreteMidspanStiffness S L N) / exactMidspanStiffness S L <
      1 / 100 := by
  have hN1 : 1 ≤ N := by omega
  have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : (64 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hbound : 1 / (2 * (N : ℝ) ^ 2) ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith [(discreteMidspanStiffness_relError_bounds hS hL hN1).2]

/-! ### Clamped-clamped beam under uniform vertical load -/

/-- Exact linearized Timoshenko rotation `φ(ξ) = (f / (12 EI)) ξ (L - ξ) (L - 2 ξ)`. -/
def clampedUniformPhi (S : SectionStiffness) (L f ξ : ℝ) : ℝ :=
  (f / (12 * S.bending)) * ξ * (L - ξ) * (L - 2 * ξ)
theorem clampedUniformPhi_def (S : SectionStiffness) (L f ξ : ℝ) :
    clampedUniformPhi S L f ξ = (f / (12 * S.bending)) * ξ * (L - ξ) * (L - 2 * ξ) := by rfl

/-- Exact linearized Timoshenko deflection of a clamped-clamped beam under uniform load `f`. -/
def clampedUniformDeflection (S : SectionStiffness) (L f ξ : ℝ) : ℝ :=
  (f / (24 * S.bending)) * ξ ^ 2 * (L - ξ) ^ 2 + (f / (2 * S.shear)) * ξ * (L - ξ)
theorem clampedUniformDeflection_def (S : SectionStiffness) (L f ξ : ℝ) :
    clampedUniformDeflection S L f ξ =
      (f / (24 * S.bending)) * ξ ^ 2 * (L - ξ) ^ 2 + (f / (2 * S.shear)) * ξ * (L - ξ) := by rfl

/-- Exact internal shear force `Q(ξ) = (f / 2) (L - 2 ξ)` of a clamped-clamped beam. -/
def clampedUniformShear (L f ξ : ℝ) : ℝ := (f / 2) * (L - 2 * ξ)
theorem clampedUniformShear_def (L f ξ : ℝ) : clampedUniformShear L f ξ = (f / 2) * (L - 2 * ξ) :=
  by rfl

/-- Existence of the linearized Timoshenko BVP solution on `[0, L]` for a clamped-clamped beam. -/
theorem clampedUniform_timoshenko_bvp {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) (f : ℝ) :
    let w := clampedUniformDeflection S L f; let φ := clampedUniformPhi S L f
    let Q := clampedUniformShear L f
    LinearTimoshenkoEquilibrium S L (fun _ ↦ f) w φ Q ∧
      w 0 = 0 ∧ w L = 0 ∧ φ 0 = 0 ∧ φ L = 0 := by
  intro w φ Q; have hud := uniqueDiffOn_Icc hL
  have hEI := S.bending_ne_zero hS; have hGAs := S.shear_ne_zero hS
  have hdQ : ∀ ξ ∈ Icc 0 L, derivWithin Q (Icc 0 L) ξ = -f := fun ξ hξ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ L - 2 * s) (-2) ξ :=
      (((hasDerivAt_id ξ).const_mul 2).const_sub L).congr_deriv (by ring)
    exact (((hp.const_mul (f / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [Q]; rw [clampedUniformShear_def])).congr_deriv
      (by ring)).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hdφ : ∀ ξ ∈ Icc 0 L, derivWithin φ (Icc 0 L) ξ =
      (f / (12 * S.bending)) * (L ^ 2 - 6 * L * ξ + 6 * ξ ^ 2) := fun ξ hξ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ L ^ 2 * s - 3 * L * s ^ 2 + 2 * s ^ 3)
        (L ^ 2 - 6 * L * ξ + 6 * ξ ^ 2) ξ :=
      ((((hasDerivAt_id ξ).const_mul (L ^ 2)).fun_sub
        ((hasDerivAt_pow 2 ξ).const_mul (3 * L))).fun_add
        ((hasDerivAt_pow 3 ξ).const_mul 2)).congr_deriv (by ring)
    exact ((hp.const_mul (f / (12 * S.bending))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [φ]; rw [clampedUniformPhi_def]; ring)
      ).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hddφ : ∀ ξ ∈ Icc 0 L, derivWithin (derivWithin φ (Icc 0 L)) (Icc 0 L) ξ =
      -(f / (2 * S.bending)) * (L - 2 * ξ) := fun ξ hξ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ L ^ 2 - 6 * L * s + 6 * s ^ 2) (-6 * L + 12 * ξ) ξ :=
      (((hasDerivAt_const ξ (L ^ 2)).fun_sub ((hasDerivAt_id ξ).const_mul (6 * L))).fun_add
        ((hasDerivAt_pow 2 ξ).const_mul 6)).congr_deriv (by ring)
    exact (((hp.const_mul (f / (12 * S.bending))).congr_deriv
      (by ring)).hasDerivWithinAt.congr hdφ (hdφ ξ hξ)).derivWithin (hud ξ hξ)
  have hdw : ∀ ξ ∈ Icc 0 L, derivWithin w (Icc 0 L) ξ = φ ξ + Q ξ / S.shear := fun ξ hξ ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ L ^ 2 * s ^ 2 - 2 * L * s ^ 3 + s ^ 4)
        (2 * L ^ 2 * ξ - 6 * L * ξ ^ 2 + 4 * ξ ^ 3) ξ :=
      ((((hasDerivAt_pow 2 ξ).const_mul (L ^ 2)).fun_sub
        ((hasDerivAt_pow 3 ξ).const_mul (2 * L))).fun_add (hasDerivAt_pow 4 ξ)).congr_deriv
        (by ring)
    have hp2 : HasDerivAt (fun s : ℝ ↦ L * s - s ^ 2) (L - 2 * ξ) ξ :=
      (((hasDerivAt_id ξ).const_mul L).fun_sub (hasDerivAt_pow 2 ξ)).congr_deriv (by ring)
    exact ((((hp1.const_mul (f / (24 * S.bending))).fun_add
      (hp2.const_mul (f / (2 * S.shear)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [w]; rw [clampedUniformDeflection_def]; ring)
      ).congr_deriv (by
        dsimp [φ, Q]; rw [clampedUniformPhi_def, clampedUniformShear_def]; field_simp; ring)
      ).hasDerivWithinAt.derivWithin (hud ξ hξ)
  refine ⟨fun ξ hξ ↦ ⟨by rw [hdw ξ hξ]; field_simp; ring,
    by rw [hddφ ξ hξ]; dsimp [Q]; rw [clampedUniformShear_def]; field_simp; ring,
    by rw [hdQ ξ hξ, neg_neg]⟩, by simp [w, clampedUniformDeflection_def],
    by simp [w, clampedUniformDeflection_def], by simp [φ, clampedUniformPhi_def],
    by simp [φ, clampedUniformPhi_def]⟩

/-- Uniqueness of the linearized Timoshenko BVP solution on `[0, L]` for a clamped-clamped beam. -/
theorem clampedUniform_timoshenko_unique {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) (f : ℝ) {w φ Q : ℝ → ℝ}
    (hw : DifferentiableOn ℝ w (Icc 0 L)) (hφ : ContDiffOn ℝ 2 φ (Icc 0 L))
    (hQ : DifferentiableOn ℝ Q (Icc 0 L)) (heq : LinearTimoshenkoEquilibrium S L (fun _ ↦ f) w φ Q)
    (hw0 : w 0 = 0) (hwL : w L = 0) (hφ0 : φ 0 = 0) (hφL : φ L = 0) :
    EqOn w (clampedUniformDeflection S L f) (Icc 0 L) ∧
      EqOn φ (clampedUniformPhi S L f) (Icc 0 L) ∧
      EqOn Q (clampedUniformShear L f) (Icc 0 L) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hL_mem : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩; have hud := uniqueDiffOn_Icc hL
  have hEI := S.bending_pos hS; have hGAs := S.shear_pos hS
  have hEI0 := hEI.ne'; have hGAs0 := hGAs.ne'; have hL0 := hL.ne'
  obtain ⟨heq₁, hw0₁, hwL₁, hφ0₁, hφL₁⟩ := clampedUniform_timoshenko_bvp hS hL f
  set w₁ := clampedUniformDeflection S L f; set φ₁ := clampedUniformPhi S L f
  set Q₁ := clampedUniformShear L f
  have hw₁_diff : DifferentiableOn ℝ w₁ (Icc 0 L) := by
    rw [show w₁ = _ from funext (clampedUniformDeflection_def S L f)]; fun_prop
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ (Icc 0 L) := by
    rw [show φ₁ = _ from funext (clampedUniformPhi_def S L f)]; fun_prop
  have hQ₁_diff : DifferentiableOn ℝ Q₁ (Icc 0 L) := by
    rw [show Q₁ = _ from funext (clampedUniformShear_def L f)]; fun_prop
  set c₀ := Q 0 - Q₁ 0
  have hQ_sub : EqOn (fun ξ ↦ Q ξ - Q₁ ξ) (fun _ ↦ c₀) (Icc 0 L) :=
    eqOn_Icc_of_derivWithin_eq_at hL h0_mem (hQ.sub hQ₁_diff) (differentiableOn_const c₀)
      (fun ξ hξ ↦ by
        rw [((hQ ξ hξ).hasDerivWithinAt.fun_sub (hQ₁_diff ξ hξ).hasDerivWithinAt).derivWithin
          (hud ξ hξ), (hasDerivWithinAt_const ξ (Icc 0 L) c₀).derivWithin (hud ξ hξ)]
        linarith [(heq ξ hξ).2.2, (heq₁ ξ hξ).2.2]) rfl
  have hdφ_diff : DifferentiableOn ℝ (derivWithin φ (Icc 0 L)) (Icc 0 L) :=
    (hφ.derivWithin hud (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hdφ₁_diff : DifferentiableOn ℝ (derivWithin φ₁ (Icc 0 L)) (Icc 0 L) :=
    (hφ₁_c2.derivWithin hud (m := 1) (by norm_num)).differentiableOn one_ne_zero
  set c₁ := derivWithin φ (Icc 0 L) 0 - derivWithin φ₁ (Icc 0 L) 0
  have hdφ_sub : EqOn (fun ξ ↦ derivWithin φ (Icc 0 L) ξ - derivWithin φ₁ (Icc 0 L) ξ)
      (fun ξ ↦ c₁ - (c₀ / S.bending) * ξ) (Icc 0 L) :=
    eqOn_Icc_of_derivWithin_eq_at hL h0_mem (hdφ_diff.sub hdφ₁_diff) (by fun_prop) (fun ξ hξ ↦ by
      have hrhs : derivWithin (fun s ↦ c₁ - (c₀ / S.bending) * s) (Icc 0 L) ξ = -(c₀ / S.bending) :=
        ((((hasDerivAt_const ξ c₁).fun_sub
          ((hasDerivAt_id ξ).const_mul (c₀ / S.bending))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
          (hud ξ hξ)
      rw [((hdφ_diff ξ hξ).hasDerivWithinAt.fun_sub (hdφ₁_diff ξ hξ).hasDerivWithinAt).derivWithin
        (hud ξ hξ), hrhs]
      have h1 := (heq ξ hξ).2.1; have h2 := (heq₁ ξ hξ).2.1
      have hq := hQ_sub hξ; dsimp only at hq; field_simp; linarith) (by simp [c₁])
  have hφ_diff := hφ.differentiableOn (by norm_num)
  have hφ₁_diff := hφ₁_c2.differentiableOn (by norm_num)
  have hφ_sub : EqOn (fun ξ ↦ φ ξ - φ₁ ξ)
      (fun ξ ↦ c₁ * ξ - (c₀ / (2 * S.bending)) * ξ ^ 2) (Icc 0 L) :=
    eqOn_Icc_of_derivWithin_eq_at hL h0_mem (hφ_diff.sub hφ₁_diff) (by fun_prop) (fun ξ hξ ↦ by
      have hd := hdφ_sub hξ; dsimp only at hd
      have hrhs : derivWithin (fun s ↦ c₁ * s - (c₀ / (2 * S.bending)) * s ^ 2) (Icc 0 L) ξ =
          c₁ - (c₀ / S.bending) * ξ :=
        ((((hasDerivAt_id ξ).const_mul c₁).fun_sub
          ((hasDerivAt_pow 2 ξ).const_mul (c₀ / (2 * S.bending)))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
          |>.hasDerivWithinAt.derivWithin (hud ξ hξ)
      rw [((hφ_diff ξ hξ).hasDerivWithinAt.fun_sub (hφ₁_diff ξ hξ).hasDerivWithinAt).derivWithin
        (hud ξ hξ), hd, hrhs]) (by simp [hφ0, hφ0₁])
  have hc₁ : c₁ = c₀ * L / (2 * S.bending) := by
    have hL_val := hφ_sub hL_mem; simp only [hφL, hφL₁, sub_self] at hL_val
    have hmul : (c₁ - c₀ * L / (2 * S.bending)) * L = 0 := by linear_combination -hL_val
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hL0)
  let W : ℝ → ℝ := fun ξ ↦
    (c₀ / (2 * S.bending)) * (L * ξ ^ 2 / 2 - ξ ^ 3 / 3) + (c₀ / S.shear) * ξ
  have hw_sub : EqOn (fun ξ ↦ w ξ - w₁ ξ) W (Icc 0 L) :=
    eqOn_Icc_of_derivWithin_eq_at hL h0_mem (hw.sub hw₁_diff) (by dsimp [W]; fun_prop)
      (fun ξ hξ ↦ by
        have hp0 : HasDerivAt (fun s : ℝ ↦ L * s ^ 2 / 2 - s ^ 3 / 3) (L * ξ - ξ ^ 2) ξ :=
          ((((hasDerivAt_pow 2 ξ).const_mul L).div_const 2).fun_sub
            ((hasDerivAt_pow 3 ξ).div_const 3)).congr_deriv (by ring)
        have hW : HasDerivAt W ((c₀ / (2 * S.bending)) * (L * ξ - ξ ^ 2) + c₀ / S.shear) ξ :=
          ((hp0.const_mul (c₀ / (2 * S.bending))).fun_add
            (((hasDerivAt_id ξ).const_mul (c₀ / S.shear)).congr_deriv (mul_one _))).congr_deriv
            (by ring)
        rw [((hw ξ hξ).hasDerivWithinAt.fun_sub (hw₁_diff ξ hξ).hasDerivWithinAt).derivWithin
          (hud ξ hξ), hW.hasDerivWithinAt.derivWithin (hud ξ hξ)]
        have h1 := (heq ξ hξ).1; have h2 := (heq₁ ξ hξ).1
        have hq := hQ_sub hξ; have hp := hφ_sub hξ; dsimp only at hq hp; rw [hc₁] at hp
        have hdw_eq : derivWithin w (Icc 0 L) ξ - derivWithin w₁ (Icc 0 L) ξ =
            (φ ξ - φ₁ ξ) + c₀ / S.shear := by field_simp; linarith
        rw [hdw_eq, hp]; field_simp) (by simp [W, hw0, hw0₁])
  have hc₀ : c₀ = 0 := by
    have hWL := hw_sub hL_mem; simp only [hwL, hwL₁, sub_self, W] at hWL
    have hfac_pos : 0 < L ^ 3 / (12 * S.bending) + L / S.shear := by positivity
    have hmul : c₀ * (L ^ 3 / (12 * S.bending) + L / S.shear) = 0 := by linear_combination -hWL
    exact (mul_eq_zero.mp hmul).resolve_right hfac_pos.ne'
  have hc₁0 : c₁ = 0 := by rw [hc₁, hc₀, zero_mul, zero_div]
  refine ⟨fun ξ hξ ↦ sub_eq_zero.mp ?_, fun ξ hξ ↦ sub_eq_zero.mp ?_,
    fun ξ hξ ↦ sub_eq_zero.mp ?_⟩
  · have h := hw_sub hξ; dsimp [W] at h; rw [h, hc₀]; ring
  · have h := hφ_sub hξ; dsimp only at h; rw [h, hc₀, hc₁0]; ring
  · have h := hQ_sub hξ; dsimp only at h; rw [h, hc₀]

/-- Normalized midspan deflection `w(L / 2) / L = f L^3 / (384 EI) + f L / (8 GA_s)` (`L ≠ 0`). -/
theorem clampedUniformMidspanNormalized_eq (S : SectionStiffness) {L : ℝ} (hL : L ≠ 0) (f : ℝ) :
    clampedUniformDeflection S L f (L / 2) / L =
      f * L ^ 3 / (384 * S.bending) + f * L / (8 * S.shear) := by
  rw [clampedUniformDeflection_def]; field_simp; ring

/-- Normalized midspan deflection `(f L^3 / EI) (1 / 384) (1 + 12 h^2 / L^2)` at `ν = 1 / 4`. -/
theorem clampedUniformMidspanNormalized_isotropicRectangular {E b h L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) (f : ℝ) :
    let S := SectionStiffness.isotropicRectangular E (1 / 4) b h
    clampedUniformDeflection S L f (L / 2) / L =
      (f * L ^ 3 / S.bending) * (1 / 384) * (1 + 12 * h ^ 2 / L ^ 2) := by
  intro S; have hE0 := hE.ne'; have hb0 := hb.ne'; have hh0 := hh.ne'; have hL0 := hL.ne'
  rw [clampedUniformMidspanNormalized_eq S hL0 f]; dsimp only [S]
  rw [SectionStiffness.isotropicRectangular_bending, SectionStiffness.isotropicRectangular_shear]
  field_simp; ring

/-- Dimensionless midspan stiffness `384 / (1 + 48 EI / (GA_s L^2))` of a clamped-clamped beam. -/
def clampedUniformStiffness (S : SectionStiffness) (L : ℝ) : ℝ :=
  384 / (1 + 48 * S.bending / (S.shear * L ^ 2))
theorem clampedUniformStiffness_def (S : SectionStiffness) (L : ℝ) :
    clampedUniformStiffness S L = 384 / (1 + 48 * S.bending / (S.shear * L ^ 2)) := by rfl

/-- Isotropic rectangular specialization (`ν = 1 / 4`) of `clampedUniformStiffness`. -/
theorem clampedUniformStiffness_isotropicRectangular {E b h L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) :
    clampedUniformStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b h) L =
      384 / (1 + 12 * (h / L) ^ 2) := by
  have hE0 := hE.ne'; have hb0 := hb.ne'; have hh0 := hh.ne'; have hL0 := hL.ne'
  have hratio : 48 * (SectionStiffness.isotropicRectangular E (1 / 4) b h).bending /
      ((SectionStiffness.isotropicRectangular E (1 / 4) b h).shear * L ^ 2) =
      12 * (h / L) ^ 2 := by
    rw [SectionStiffness.isotropicRectangular_bending, SectionStiffness.isotropicRectangular_shear]
    field_simp; ring
  rw [clampedUniformStiffness_def, hratio]

/-- Exact dimensionless clamped-clamped stiffnesses `288` (`h / L = 1 / 6`) and `4608 / 13`
(`h / L = 1 / 12`) at `ν = 1 / 4`. -/
theorem clampedUniformStiffness_values {E b L : ℝ} (hE : 0 < E) (hb : 0 < b) (hL : 0 < L) :
    clampedUniformStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b (L / 6)) L = 288 ∧
      clampedUniformStiffness (SectionStiffness.isotropicRectangular E (1 / 4) b (L / 12)) L =
        4608 / 13 := by
  have hL0 := hL.ne'; constructor <;>
    (rw [clampedUniformStiffness_isotropicRectangular hE hb (by positivity) hL]
     field_simp; norm_num)

/-! ### Nonlinear cantilever under uniform distributed moment, Fresnel spiral, and Errata 3A/3B -/

/-- Exact quadratic inclination profile `φ(ξ) = (m / (2 EI)) (2 L ξ - ξ^2)` of a cantilever of
length `L` under uniform distributed external moment `m`. -/
def cantileverMomentPhi (EI L m ξ : ℝ) : ℝ := (m / (2 * EI)) * (2 * L * ξ - ξ ^ 2)
theorem cantileverMomentPhi_def (EI L m ξ : ℝ) :
    cantileverMomentPhi EI L m ξ = (m / (2 * EI)) * (2 * L * ξ - ξ ^ 2) := by rfl
@[simp, grind =] theorem cantileverMomentPhi_zero (EI L m : ℝ) :
    cantileverMomentPhi EI L m 0 = 0 := by simp [cantileverMomentPhi_def]

/-- Exact horizontal deformed coordinate `x_s(ξ) = ∫_0^ξ cos(φ(s)) ds` of the cantilever. -/
def cantileverMomentXs (EI L m ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, Real.cos (cantileverMomentPhi EI L m s)
theorem cantileverMomentXs_def (EI L m ξ : ℝ) :
    cantileverMomentXs EI L m ξ =
      ∫ s in (0 : ℝ)..ξ, Real.cos (cantileverMomentPhi EI L m s) := by rfl
@[simp, grind =] theorem cantileverMomentXs_zero (EI L m : ℝ) :
    cantileverMomentXs EI L m 0 = 0 := by simp [cantileverMomentXs_def]

/-- Exact vertical deformed coordinate `z_s(ξ) = -∫_0^ξ sin(φ(s)) ds` of the cantilever. -/
def cantileverMomentZs (EI L m ξ : ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..ξ, Real.sin (cantileverMomentPhi EI L m s)
theorem cantileverMomentZs_def (EI L m ξ : ℝ) :
    cantileverMomentZs EI L m ξ =
      -∫ s in (0 : ℝ)..ξ, Real.sin (cantileverMomentPhi EI L m s) := by rfl
@[simp, grind =] theorem cantileverMomentZs_zero (EI L m : ℝ) :
    cantileverMomentZs EI L m 0 = 0 := by simp [cantileverMomentZs_def]

/-- Dimensionless moment-intensity parameter `μ = L √(m / (π EI))` governing the Fresnel spiral. -/
def cantileverMomentMu (EI L m : ℝ) : ℝ := L * Real.sqrt (m / (Real.pi * EI))
theorem cantileverMomentMu_def (EI L m : ℝ) :
    cantileverMomentMu EI L m = L * Real.sqrt (m / (Real.pi * EI)) := by rfl

/-- Strict positivity of `cantileverMomentMu EI L m` when `0 < EI`, `0 < L`, and `0 < m`. -/
theorem cantileverMomentMu_pos {EI L m : ℝ} (hEI : 0 < EI) (hL : 0 < L) (hm : 0 < m) :
    0 < cantileverMomentMu EI L m := by
  rw [cantileverMomentMu_def]
  exact mul_pos hL (Real.sqrt_pos.mpr (div_pos hm (mul_pos Real.pi_pos hEI)))

private lemma hasDerivAt_cantileverMomentPhi (EI L m ξ : ℝ) :
    HasDerivAt (cantileverMomentPhi EI L m) ((m / EI) * (L - ξ)) ξ := by
  have hp : HasDerivAt (fun s : ℝ ↦ 2 * L * s - s ^ 2) (2 * L - 2 * ξ) ξ :=
    (((hasDerivAt_id ξ).const_mul (2 * L)).fun_sub (hasDerivAt_pow 2 ξ)).congr_deriv (by ring)
  exact ((hp.const_mul (m / (2 * EI))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (cantileverMomentPhi_def EI L m s).symm)).congr_deriv (by ring)

private lemma hasDerivAt_cantileverMomentXs (EI L m ξ : ℝ) :
    HasDerivAt (cantileverMomentXs EI L m) (Real.cos (cantileverMomentPhi EI L m ξ)) ξ := by
  have hcont : Continuous (fun s : ℝ ↦ Real.cos (cantileverMomentPhi EI L m s)) := by
    rw [show (fun s ↦ Real.cos (cantileverMomentPhi EI L m s)) =
      fun s ↦ Real.cos ((m / (2 * EI)) * (2 * L * s - s ^ 2)) from
      funext fun s ↦ by rw [cantileverMomentPhi_def]]
    fun_prop
  exact (hcont.integral_hasStrictDerivAt 0 ξ).hasDerivAt

private lemma hasDerivAt_cantileverMomentZs (EI L m ξ : ℝ) :
    HasDerivAt (cantileverMomentZs EI L m) (-Real.sin (cantileverMomentPhi EI L m ξ)) ξ := by
  have hcont : Continuous (fun s : ℝ ↦ Real.sin (cantileverMomentPhi EI L m s)) := by
    rw [show (fun s ↦ Real.sin (cantileverMomentPhi EI L m s)) =
      fun s ↦ Real.sin ((m / (2 * EI)) * (2 * L * s - s ^ 2)) from
      funext fun s ↦ by rw [cantileverMomentPhi_def]]
    fun_prop
  exact (hcont.integral_hasStrictDerivAt 0 ξ).hasDerivAt.neg

/-- **Exact Nonlinear Reissner and Ziegler Cantilever Solution under Uniform Distributed Moment**:
for every positive section `S`, length `0 < L`, and arbitrary uniform moment intensity `m : ℝ`,
`(cantileverMomentXs, cantileverMomentZs, cantileverMomentPhi)` satisfies clamped left-end
kinematics `(0, 0, 0)`, unit centerline stretch (`λ_s = 1`, zero axial and shear strains), **both**
`ReissnerFirstOrderODE` and `ZieglerFirstOrderODE` with `(X_ab, Z_ab, M_ab) = (0, 0, -m L)`,
`ReissnerDiffEquilibrium`, `ReissnerLeftEndBC`, free-tip `ReissnerRightEndBC 0 0 0`, and free-end
variational stationarity of `reissnerAugmentedPotential`. -/
theorem cantileverMoment_reissner_and_ziegler_exact {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) (m : ℝ) :
    let xs := cantileverMomentXs S.bending L m; let zs := cantileverMomentZs S.bending L m
    let φ := cantileverMomentPhi S.bending L m; let N := reissnerNormalForceOn S L xs zs φ
    let Q := reissnerShearForceOn S L xs zs φ; let M := bendingMomentOn S L φ
    xs 0 = 0 ∧ zs 0 = 0 ∧ φ 0 = 0 ∧
      (∀ ξ ∈ Icc 0 L, centerlineStretchOn L xs zs ξ = 1 ∧ biotStrainOn L xs zs ξ = 0 ∧
        reissnerAxialStrainOn L xs zs φ ξ = 0 ∧ reissnerShearStrainOn L xs zs φ ξ = 0) ∧
      ReissnerFirstOrderODE S 0 0 (-m * L) L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m) xs zs φ ∧
      ZieglerFirstOrderODE S 0 0 (-m * L) L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m) xs zs φ ∧
      ReissnerDiffEquilibrium L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m) xs zs φ N Q M ∧
      ReissnerLeftEndBC 0 0 (-m * L) φ N Q M ∧ ReissnerRightEndBC 0 0 0 L φ N Q M ∧
      (∀ δxs δzs δφ : ℝ → ℝ, ContDiffOn ℝ 2 δxs (Icc 0 L) → ContDiffOn ℝ 2 δzs (Icc 0 L) →
        ContDiffOn ℝ 2 δφ (Icc 0 L) → HasDerivAt (fun t : ℝ ↦
          reissnerAugmentedPotential S 0 0 (-m * L) 0 0 0 L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m)
            (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) 0 0) := by
  intro xs zs φ N Q M; have hud := uniqueDiffOn_Icc hL; have hEI0 := S.bending_ne_zero hS
  have hdxs : ∀ ξ ∈ Icc 0 L, derivWithin xs (Icc 0 L) ξ = Real.cos (φ ξ) := fun ξ hξ ↦
    (hasDerivAt_cantileverMomentXs S.bending L m ξ).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hdzs : ∀ ξ ∈ Icc 0 L, derivWithin zs (Icc 0 L) ξ = -Real.sin (φ ξ) := fun ξ hξ ↦
    (hasDerivAt_cantileverMomentZs S.bending L m ξ).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hdφ : ∀ ξ ∈ Icc 0 L, derivWithin φ (Icc 0 L) ξ = (m / S.bending) * (L - ξ) := fun ξ hξ ↦
    (hasDerivAt_cantileverMomentPhi S.bending L m ξ).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hφ_inf : ContDiff ℝ ∞ φ := by
    rw [show φ = _ from funext (cantileverMomentPhi_def S.bending L m)]; fun_prop
  have hxs_inf : ContDiff ℝ ∞ xs := contDiff_infty_iff_deriv.mpr
    ⟨fun ξ ↦ (hasDerivAt_cantileverMomentXs S.bending L m ξ).differentiableAt, by
      rw [show deriv xs = fun ξ ↦ Real.cos (φ ξ) from
        funext fun ξ ↦ (hasDerivAt_cantileverMomentXs S.bending L m ξ).deriv]
      exact Real.contDiff_cos.comp hφ_inf⟩
  have hzs_inf : ContDiff ℝ ∞ zs := contDiff_infty_iff_deriv.mpr
    ⟨fun ξ ↦ (hasDerivAt_cantileverMomentZs S.bending L m ξ).differentiableAt, by
      rw [show deriv zs = fun ξ ↦ -Real.sin (φ ξ) from
        funext fun ξ ↦ (hasDerivAt_cantileverMomentZs S.bending L m ξ).deriv]
      exact (Real.contDiff_sin.comp hφ_inf).neg⟩
  have hφ2 : ContDiffOn ℝ 2 φ (Icc 0 L) := (hφ_inf.of_le (by simp)).contDiffOn
  have hxs2 : ContDiffOn ℝ 2 xs (Icc 0 L) := (hxs_inf.of_le (by simp)).contDiffOn
  have hzs2 : ContDiffOn ℝ 2 zs (Icc 0 L) := (hzs_inf.of_le (by simp)).contDiffOn
  have hkin : ∀ ξ ∈ Icc 0 L, centerlineStretchOn L xs zs ξ = 1 ∧ biotStrainOn L xs zs ξ = 0 ∧
      reissnerAxialStrainOn L xs zs φ ξ = 0 ∧ reissnerShearStrainOn L xs zs φ ξ = 0 := fun ξ hξ ↦ by
    have hlam : centerlineStretchOn L xs zs ξ = 1 := by
      rw [centerlineStretchOn_def, hdxs ξ hξ, hdzs ξ hξ, centerlineStretch_def,
        show Real.cos (φ ξ) ^ 2 + (-Real.sin (φ ξ)) ^ 2 =
          Real.sin (φ ξ) ^ 2 + Real.cos (φ ξ) ^ 2 by ring, Real.sin_sq_add_cos_sq, Real.sqrt_one]
    exact ⟨hlam,
      by rw [biotStrainOn_def, biotStrain_def, ← centerlineStretchOn_def, hlam, sub_self],
      by rw [reissnerAxialStrainOn_def, reissnerAxialStrain_def, hdxs ξ hξ, hdzs ξ hξ]
         linarith [Real.sin_sq_add_cos_sq (φ ξ)],
      by rw [reissnerShearStrainOn_def, reissnerShearStrain_def, hdxs ξ hξ, hdzs ξ hξ]; ring⟩
  have hrode : ReissnerFirstOrderODE S 0 0 (-m * L) L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m)
      xs zs φ := by
    rw [ReissnerFirstOrderODE_def]; intro ξ hξ
    rw [hdxs ξ hξ, hdzs ξ hξ, hdφ ξ hξ, loadResultant_zero_fn,
      distMomentResultant_pure_moment, loadResultant_const]
    exact ⟨by simp, by simp, by ring⟩
  have hzode : ZieglerFirstOrderODE S 0 0 (-m * L) L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m)
      xs zs φ := by
    rw [ZieglerFirstOrderODE_def]; intro ξ hξ
    rw [hdxs ξ hξ, hdzs ξ hξ, hdφ ξ hξ, loadResultant_zero_fn,
      distMomentResultant_pure_moment, loadResultant_const]
    dsimp only
    rw [zieglerCphi_def, zieglerSphi_def, zero_add, zieglerImplicitShearAngle_zero hS]
    exact ⟨by simp, by simp, by ring⟩
  have hint := (reissnerIntEquilibrium_iff_firstOrderODE hS 0 0 (-m * L) L (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ m) xs zs φ).mpr hrode
  have hN1 : ContDiffOn ℝ 1 N (Icc 0 L) := contDiffOn_const.congr fun ξ hξ ↦ by
    dsimp [N]; rw [reissnerNormalForceOn_def, (hkin ξ hξ).2.2.1, reissnerSecNormal_zero]
  have hQ1 : ContDiffOn ℝ 1 Q (Icc 0 L) := contDiffOn_const.congr fun ξ hξ ↦ by
    dsimp [Q]; rw [reissnerShearForceOn_def, (hkin ξ hξ).2.2.2, reissnerSecShear_zero]
  have hM1 : ContDiffOn ℝ 1 M (Icc 0 L) :=
    ((contDiffOn_const (c := m)).mul ((contDiffOn_const (c := L)).sub contDiffOn_id)).congr
      fun ξ hξ ↦ by
        dsimp [M]; rw [bendingMomentOn_def, curvatureOn_def, hdφ ξ hξ, secMoment_def]; field_simp
  have hdbc := (reissnerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium 0 0 (-m * L) hL
    continuousOn_const continuousOn_const continuousOn_const
    (hxs2.of_le (by norm_num)) (hzs2.of_le (by norm_num)) (hφ2.of_le (by norm_num))
    hN1 hQ1 hM1).mpr hint
  have hright : ReissnerRightEndBC 0 0 0 L φ N Q M := by
    have hL_mem : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
    have hNL : N L = 0 := by
      dsimp [N]; rw [reissnerNormalForceOn_def, (hkin L hL_mem).2.2.1, reissnerSecNormal_zero]
    have hQL : Q L = 0 := by
      dsimp [Q]; rw [reissnerShearForceOn_def, (hkin L hL_mem).2.2.2, reissnerSecShear_zero]
    have hML : M L = 0 := by
      dsimp [M]; rw [bendingMomentOn_def, curvatureOn_def, hdφ L hL_mem, sub_self, mul_zero,
        secMoment_zero]
    simp [ReissnerRightEndBC_def, hNL, hQL, hML]
  exact ⟨cantileverMomentXs_zero S.bending L m, cantileverMomentZs_zero S.bending L m,
    cantileverMomentPhi_zero S.bending L m, hkin, hrode, hzode, hdbc.1, hdbc.2, hright,
    (reissnerAugmentedPotential_stationary_free_ends_iff S 0 0 (-m * L) 0 0 0 hL
      continuousOn_const continuousOn_const continuousOn_const hxs2 hzs2 hφ2).mpr
      ⟨hdbc.1, hdbc.2, hright⟩⟩

private lemma cantileverMomentPhi_complete_sq {EI L m : ℝ} (hEI : 0 < EI) (hL : 0 < L)
    (hm : 0 < m) (s : ℝ) :
    let μ := cantileverMomentMu EI L m
    cantileverMomentPhi EI L m s =
      Real.pi * μ ^ 2 / 2 - Real.pi / 2 * ((-μ / L) * s + μ) ^ 2 := by
  intro μ; have hEI0 := hEI.ne'; have hL0 := hL.ne'; have hpi0 := Real.pi_pos.ne'
  have hμ2 : μ ^ 2 = L ^ 2 * (m / (Real.pi * EI)) := by
    dsimp [μ]; rw [cantileverMomentMu_def, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : Real.pi * μ ^ 2 / 2 - Real.pi / 2 * ((-μ / L) * s + μ) ^ 2 =
      Real.pi * μ ^ 2 * (2 * L * s - s ^ 2) / (2 * L ^ 2) := by field_simp; ring
  rw [h1, hμ2, cantileverMomentPhi_def]; field_simp

private lemma fresnel_affine_integral_pair {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (ξ : ℝ) :
    (∫ s in (0 : ℝ)..ξ, Real.cos (Real.pi / 2 * ((-μ / L) * s + μ) ^ 2)) =
        (L / μ) * (Real.fresnelC μ - Real.fresnelC (μ - μ * ξ / L)) ∧
      (∫ s in (0 : ℝ)..ξ, Real.sin (Real.pi / 2 * ((-μ / L) * s + μ) ^ 2)) =
        (L / μ) * (Real.fresnelS μ - Real.fresnelS (μ - μ * ξ / L)) := by
  have hc : -μ / L ≠ 0 := div_ne_zero (neg_ne_zero.mpr hμ.ne') hL.ne'
  have hinv : (-μ / L)⁻¹ = -(L / μ) := by field_simp [hμ.ne', hL.ne']
  have hlo : (-μ / L) * 0 + μ = μ := by ring
  have hhi : (-μ / L) * ξ + μ = μ - μ * ξ / L := by ring
  let fc : ℝ → ℝ := fun t ↦ Real.cos (Real.pi / 2 * t ^ 2)
  let fs : ℝ → ℝ := fun t ↦ Real.sin (Real.pi / 2 * t ^ 2)
  have hfc : Continuous fc := by dsimp [fc]; fun_prop
  have hfs : Continuous fs := by dsimp [fs]; fun_prop
  constructor
  · rw [intervalIntegral.integral_comp_mul_add (f := fc) hc μ, hlo, hhi, smul_eq_mul, hinv,
      intervalIntegral.integral_symm (μ - μ * ξ / L) μ,
      ← intervalIntegral.integral_interval_sub_left (a := (0 : ℝ))
        (hfc.intervalIntegrable 0 μ) (hfc.intervalIntegrable 0 (μ - μ * ξ / L)),
      ← Real.fresnelC_def, ← Real.fresnelC_def]
    ring
  · rw [intervalIntegral.integral_comp_mul_add (f := fs) hc μ, hlo, hhi, smul_eq_mul, hinv,
      intervalIntegral.integral_symm (μ - μ * ξ / L) μ,
      ← intervalIntegral.integral_interval_sub_left (a := (0 : ℝ))
        (hfs.intervalIntegrable 0 μ) (hfs.intervalIntegrable 0 (μ - μ * ξ / L)),
      ← Real.fresnelS_def, ← Real.fresnelS_def]
    ring

/-- Parametric Fresnel-integral representation of the deformed horizontal coordinate `x_s(ξ)` on
canonical `Real.fresnelC` and `Real.fresnelS`. -/
theorem cantileverMomentXs_eq_fresnel {EI L m : ℝ} (hEI : 0 < EI) (hL : 0 < L) (hm : 0 < m)
    (ξ : ℝ) :
    let μ := cantileverMomentMu EI L m
    cantileverMomentXs EI L m ξ =
      (L / μ) * (Real.cos (Real.pi * μ ^ 2 / 2) *
          (Real.fresnelC μ - Real.fresnelC (μ - μ * ξ / L)) +
        Real.sin (Real.pi * μ ^ 2 / 2) *
          (Real.fresnelS μ - Real.fresnelS (μ - μ * ξ / L))) := by
  intro μ; have hμ : 0 < μ := cantileverMomentMu_pos hEI hL hm
  obtain ⟨hC, hS⟩ := fresnel_affine_integral_pair hL hμ ξ
  let g1 : ℝ → ℝ := fun s ↦ Real.cos (Real.pi * μ ^ 2 / 2) *
    Real.cos (Real.pi / 2 * ((-μ / L) * s + μ) ^ 2)
  let g2 : ℝ → ℝ := fun s ↦ Real.sin (Real.pi * μ ^ 2 / 2) *
    Real.sin (Real.pi / 2 * ((-μ / L) * s + μ) ^ 2)
  have hi1 : IntervalIntegrable g1 volume 0 ξ :=
    (by dsimp [g1]; fun_prop : Continuous g1).intervalIntegrable 0 ξ
  have hi2 : IntervalIntegrable g2 volume 0 ξ :=
    (by dsimp [g2]; fun_prop : Continuous g2).intervalIntegrable 0 ξ
  rw [cantileverMomentXs_def, show (fun s ↦ Real.cos (cantileverMomentPhi EI L m s)) =
      fun s ↦ g1 s + g2 s from funext fun s ↦ by
        rw [cantileverMomentPhi_complete_sq hEI hL hm s, Real.cos_sub],
    intervalIntegral.integral_add hi1 hi2]
  dsimp [g1, g2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hC, hS]; ring

/-- Parametric Fresnel-integral representation of the signed vertical coordinate `z_s(ξ)` on
canonical `Real.fresnelC` and `Real.fresnelS`. -/
theorem cantileverMomentZs_eq_fresnel {EI L m : ℝ} (hEI : 0 < EI) (hL : 0 < L) (hm : 0 < m)
    (ξ : ℝ) :
    let μ := cantileverMomentMu EI L m
    cantileverMomentZs EI L m ξ =
      -(L / μ) * (Real.sin (Real.pi * μ ^ 2 / 2) *
          (Real.fresnelC μ - Real.fresnelC (μ - μ * ξ / L)) -
        Real.cos (Real.pi * μ ^ 2 / 2) *
          (Real.fresnelS μ - Real.fresnelS (μ - μ * ξ / L))) := by
  intro μ; have hμ : 0 < μ := cantileverMomentMu_pos hEI hL hm
  obtain ⟨hC, hS⟩ := fresnel_affine_integral_pair hL hμ ξ
  let g1 : ℝ → ℝ := fun s ↦ Real.sin (Real.pi * μ ^ 2 / 2) *
    Real.cos (Real.pi / 2 * ((-μ / L) * s + μ) ^ 2)
  let g2 : ℝ → ℝ := fun s ↦ Real.cos (Real.pi * μ ^ 2 / 2) *
    Real.sin (Real.pi / 2 * ((-μ / L) * s + μ) ^ 2)
  have hi1 : IntervalIntegrable g1 volume 0 ξ :=
    (by dsimp [g1]; fun_prop : Continuous g1).intervalIntegrable 0 ξ
  have hi2 : IntervalIntegrable g2 volume 0 ξ :=
    (by dsimp [g2]; fun_prop : Continuous g2).intervalIntegrable 0 ξ
  rw [cantileverMomentZs_def, show (fun s ↦ Real.sin (cantileverMomentPhi EI L m s)) =
      fun s ↦ g1 s - g2 s from funext fun s ↦ by
        rw [cantileverMomentPhi_complete_sq hEI hL hm s, Real.sin_sub],
    intervalIntegral.integral_sub hi1 hi2]
  dsimp [g1, g2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hC, hS]; ring

/-- Deformed horizontal tip coordinate `x_b = x_s(L)` in terms of `Real.fresnelC` and
`Real.fresnelS`. -/
theorem cantileverMomentXs_tip_eq_fresnel {EI L m : ℝ} (hEI : 0 < EI) (hL : 0 < L) (hm : 0 < m) :
    let μ := cantileverMomentMu EI L m
    cantileverMomentXs EI L m L =
      (L / μ) * (Real.cos (Real.pi * μ ^ 2 / 2) * Real.fresnelC μ +
        Real.sin (Real.pi * μ ^ 2 / 2) * Real.fresnelS μ) := by
  intro μ; have h := cantileverMomentXs_eq_fresnel hEI hL hm L; dsimp only at h
  rw [h, mul_div_cancel_right₀ μ hL.ne', sub_self, Real.fresnelC_zero, Real.fresnelS_zero,
    sub_zero, sub_zero]

/-- Signed vertical tip coordinate `z_b = z_s(L)` in terms of `Real.fresnelC` and
`Real.fresnelS`. -/
theorem cantileverMomentZs_tip_eq_fresnel {EI L m : ℝ} (hEI : 0 < EI) (hL : 0 < L) (hm : 0 < m) :
    let μ := cantileverMomentMu EI L m
    cantileverMomentZs EI L m L =
      -(L / μ) * (Real.sin (Real.pi * μ ^ 2 / 2) * Real.fresnelC μ -
        Real.cos (Real.pi * μ ^ 2 / 2) * Real.fresnelS μ) := by
  intro μ; have h := cantileverMomentZs_eq_fresnel hEI hL hm L; dsimp only at h
  rw [h, mul_div_cancel_right₀ μ hL.ne', sub_self, Real.fresnelC_zero, Real.fresnelS_zero,
    sub_zero, sub_zero]

/-- Upward tip deflection `-z_s(L)` in terms of `Real.fresnelC` and `Real.fresnelS`. -/
theorem neg_cantileverMomentZs_tip_eq_fresnel {EI L m : ℝ} (hEI : 0 < EI) (hL : 0 < L)
    (hm : 0 < m) :
    let μ := cantileverMomentMu EI L m;
    -cantileverMomentZs EI L m L =
      (L / μ) * (Real.sin (Real.pi * μ ^ 2 / 2) * Real.fresnelC μ -
        Real.cos (Real.pi * μ ^ 2 / 2) * Real.fresnelS μ) := by
  dsimp only; rw [cantileverMomentZs_tip_eq_fresnel hEI hL hm]; ring

/-- Sign-omitted Fresnel tip expression `(L / μ) (sin(π μ^2 / 2) C(μ) - cos(π μ^2 / 2) S(μ))`
omitting the leading minus sign from `z_s(ξ) = -∫_0^ξ sin(φ(s)) ds`. -/
def signOmittedFresnelTipZs (EI L m : ℝ) : ℝ :=
  let μ := cantileverMomentMu EI L m
  (L / μ) * (Real.sin (Real.pi * μ ^ 2 / 2) * Real.fresnelC μ -
    Real.cos (Real.pi * μ ^ 2 / 2) * Real.fresnelS μ)
theorem signOmittedFresnelTipZs_def (EI L m : ℝ) :
    signOmittedFresnelTipZs EI L m =
      let μ := cantileverMomentMu EI L m
      (L / μ) * (Real.sin (Real.pi * μ ^ 2 / 2) * Real.fresnelC μ -
        Real.cos (Real.pi * μ ^ 2 / 2) * Real.fresnelS μ) := by rfl

/-- Strict positivity `0 < Real.fresnelC 1` of the Fresnel cosine integral at `1`. -/
theorem fresnelC_one_pos : 0 < Real.fresnelC 1 := by
  rw [Real.fresnelC_def]
  refine intervalIntegral.integral_pos zero_lt_one
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)) (Icc 0 1))
    (fun t ht ↦ ?_) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hnn : 0 ≤ Real.pi / 2 * t ^ 2 := by positivity
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- Counterexample on a positive isotropic rectangular section (`S = isotropicRectangular 12 (1/4)
1 1`, `EI = 1`, `L = 1`, `m = π`, `μ = 1`): `z_s(1) = -Real.fresnelC 1 < 0`, whereas
`signOmittedFresnelTipZs` evaluates to `+Real.fresnelC 1 > 0`. -/
theorem cantileverMomentZs_tip_ne_signOmittedFresnelTipZs :
    let S := SectionStiffness.isotropicRectangular 12 (1 / 4) 1 1
    S.IsPositive ∧ S.bending = 1 ∧ cantileverMomentMu S.bending 1 Real.pi = 1 ∧
      cantileverMomentZs S.bending 1 Real.pi 1 = -Real.fresnelC 1 ∧
      cantileverMomentZs S.bending 1 Real.pi 1 < 0 ∧
      0 < signOmittedFresnelTipZs S.bending 1 Real.pi ∧
      cantileverMomentZs S.bending 1 Real.pi 1 ≠ signOmittedFresnelTipZs S.bending 1 Real.pi := by
  intro S
  have hS := SectionStiffness.isPositive_isotropicRectangular (E := 12) (ν := 1 / 4) (b := 1)
    (h := 1) (by norm_num) (by norm_num) one_pos one_pos
  have hEI : S.bending = 1 := by dsimp [S]; rw [SectionStiffness.isotropicRectangular_bending]; ring
  have hμ1 : cantileverMomentMu S.bending 1 Real.pi = 1 := by
    rw [hEI, cantileverMomentMu_def, mul_one, div_self Real.pi_pos.ne', Real.sqrt_one, one_mul]
  have hzs : cantileverMomentZs S.bending 1 Real.pi 1 = -Real.fresnelC 1 := by
    have h := cantileverMomentZs_tip_eq_fresnel (S.bending_pos hS) one_pos Real.pi_pos
    dsimp only at h; rw [h, hμ1]; simp
  have hpr : signOmittedFresnelTipZs S.bending 1 Real.pi = Real.fresnelC 1 := by
    rw [signOmittedFresnelTipZs_def]; dsimp only; rw [hμ1]; simp
  have hc_pos := fresnelC_one_pos
  exact ⟨hS, hEI, hμ1, hzs, by linarith, by linarith, by linarith⟩

/-- Unnormalized cosine Fresnel integral `∫_0^x cos(s^2) ds` without the `π / 2` argument factor. -/
def unnormalizedFresnelC (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.cos (s ^ 2)
theorem unnormalizedFresnelC_def (x : ℝ) :
    unnormalizedFresnelC x = ∫ s in (0 : ℝ)..x, Real.cos (s ^ 2) := by rfl

/-- Unnormalized sine Fresnel integral `∫_0^x sin(s^2) ds` without the `π / 2` argument factor. -/
def unnormalizedFresnelS (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.sin (s ^ 2)
theorem unnormalizedFresnelS_def (x : ℝ) :
    unnormalizedFresnelS x = ∫ s in (0 : ℝ)..x, Real.sin (s ^ 2) := by rfl

/-- Exact scaling relation `C(x) = √(2 / π) ∫_0^{√(π / 2) x} cos(s^2) ds`. -/
theorem fresnelC_eq_unnormalizedFresnelC (x : ℝ) :
    Real.fresnelC x =
      Real.sqrt (2 / Real.pi) * unnormalizedFresnelC (Real.sqrt (Real.pi / 2) * x) := by
  have hc_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (half_pos Real.pi_pos)
  have hsq : ∀ t : ℝ, Real.pi / 2 * t ^ 2 = (Real.sqrt (Real.pi / 2) * t) ^ 2 := fun t ↦ by
    rw [mul_pow, Real.sq_sqrt (half_pos Real.pi_pos).le]
  rw [Real.fresnelC_def, unnormalizedFresnelC_def,
    show (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)) =
      fun t : ℝ ↦ Real.cos ((Real.sqrt (Real.pi / 2) * t) ^ 2) from funext fun t ↦ by rw [hsq t],
    intervalIntegral.integral_comp_mul_left (f := fun s : ℝ ↦ Real.cos (s ^ 2)) hc_pos.ne',
    mul_zero, smul_eq_mul, ← Real.sqrt_inv, inv_div]

/-- Exact scaling relation `S(x) = √(2 / π) ∫_0^{√(π / 2) x} sin(s^2) ds`. -/
theorem fresnelS_eq_unnormalizedFresnelS (x : ℝ) :
    Real.fresnelS x =
      Real.sqrt (2 / Real.pi) * unnormalizedFresnelS (Real.sqrt (Real.pi / 2) * x) := by
  have hc_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (half_pos Real.pi_pos)
  have hsq : ∀ t : ℝ, Real.pi / 2 * t ^ 2 = (Real.sqrt (Real.pi / 2) * t) ^ 2 := fun t ↦ by
    rw [mul_pow, Real.sq_sqrt (half_pos Real.pi_pos).le]
  rw [Real.fresnelS_def, unnormalizedFresnelS_def,
    show (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t ^ 2)) =
      fun t : ℝ ↦ Real.sin ((Real.sqrt (Real.pi / 2) * t) ^ 2) from funext fun t ↦ by rw [hsq t],
    intervalIntegral.integral_comp_mul_left (f := fun s : ℝ ↦ Real.sin (s ^ 2)) hc_pos.ne',
    mul_zero, smul_eq_mul, ← Real.sqrt_inv, inv_div]

/-- Horizontal tip expression `(L / μ) (cos(π μ^2 / 2) C_unnorm(μ) + sin(π μ^2 / 2) S_unnorm(μ))`
evaluated using unnormalized Fresnel integrals. -/
def unnormalizedFresnelTipXs (EI L m : ℝ) : ℝ :=
  let μ := cantileverMomentMu EI L m
  (L / μ) * (Real.cos (Real.pi * μ ^ 2 / 2) * unnormalizedFresnelC μ +
    Real.sin (Real.pi * μ ^ 2 / 2) * unnormalizedFresnelS μ)
theorem unnormalizedFresnelTipXs_def (EI L m : ℝ) :
    unnormalizedFresnelTipXs EI L m =
      let μ := cantileverMomentMu EI L m
      (L / μ) * (Real.cos (Real.pi * μ ^ 2 / 2) * unnormalizedFresnelC μ +
        Real.sin (Real.pi * μ ^ 2 / 2) * unnormalizedFresnelS μ) := by rfl

/-- Strict inequality `unnormalizedFresnelS 1 < Real.fresnelS 1` at argument `1`. -/
theorem unnormalizedFresnelS_one_lt_fresnelS_one :
    unnormalizedFresnelS 1 < Real.fresnelS 1 := by
  rw [← sub_pos, Real.fresnelS_def, unnormalizedFresnelS_def,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (Real.pi / 2 * t ^ 2)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (t ^ 2)).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_pos zero_lt_one
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t ^ 2) - Real.sin (t ^ 2))
      (Icc 0 1))
    (fun t ht ↦ sub_nonneg.mpr ?_) ⟨1, ⟨zero_le_one, le_rfl⟩, sub_pos.mpr ?_⟩
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hnn : 0 ≤ Real.pi / 2 * t ^ 2 := by positivity
    exact Real.monotoneOn_sin
      ⟨by linarith [Real.pi_pos, sq_nonneg t], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_gt_three, sq_nonneg t])
  · simpa using Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) le_rfl (by linarith [Real.pi_gt_three])

/-- Counterexample on a positive isotropic rectangular section (`S = isotropicRectangular 12 (1/4)
1 1`, `EI = 1`, `L = 1`, `m = π`, `μ = 1`): `x_s(1) = Real.fresnelS 1`, whereas
`unnormalizedFresnelTipXs` evaluates to `unnormalizedFresnelS 1 < Real.fresnelS 1`. -/
theorem cantileverMomentXs_tip_ne_unnormalizedFresnelTipXs :
    let S := SectionStiffness.isotropicRectangular 12 (1 / 4) 1 1
    S.IsPositive ∧ S.bending = 1 ∧ cantileverMomentMu S.bending 1 Real.pi = 1 ∧
      cantileverMomentXs S.bending 1 Real.pi 1 = Real.fresnelS 1 ∧
      unnormalizedFresnelTipXs S.bending 1 Real.pi = unnormalizedFresnelS 1 ∧
      unnormalizedFresnelTipXs S.bending 1 Real.pi < cantileverMomentXs S.bending 1 Real.pi 1 ∧
      unnormalizedFresnelTipXs S.bending 1 Real.pi ≠ cantileverMomentXs S.bending 1 Real.pi 1 := by
  intro S
  have hS := SectionStiffness.isPositive_isotropicRectangular (E := 12) (ν := 1 / 4) (b := 1)
    (h := 1) (by norm_num) (by norm_num) one_pos one_pos
  have hEI : S.bending = 1 := by dsimp [S]; rw [SectionStiffness.isotropicRectangular_bending]; ring
  have hμ1 : cantileverMomentMu S.bending 1 Real.pi = 1 := by
    rw [hEI, cantileverMomentMu_def, mul_one, div_self Real.pi_pos.ne', Real.sqrt_one, one_mul]
  have hxs : cantileverMomentXs S.bending 1 Real.pi 1 = Real.fresnelS 1 := by
    have h := cantileverMomentXs_tip_eq_fresnel (S.bending_pos hS) one_pos Real.pi_pos
    dsimp only at h; rw [h, hμ1]; simp
  have hpr : unnormalizedFresnelTipXs S.bending 1 Real.pi = unnormalizedFresnelS 1 := by
    rw [unnormalizedFresnelTipXs_def]; dsimp only; rw [hμ1]; simp
  have hlt := unnormalizedFresnelS_one_lt_fresnelS_one
  exact ⟨hS, hEI, hμ1, hxs, hpr, by linarith, by linarith⟩

end Papers.arxiv_2410_04915
