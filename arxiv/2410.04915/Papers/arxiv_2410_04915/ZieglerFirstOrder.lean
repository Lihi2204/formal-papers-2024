module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v3), https://arxiv.org/abs/2410.04915v3, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.ZieglerVariational

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ziegler Integrated Equilibrium, Implicit Shear Angle, and First-Order ODE System

Analytical integration of the Ziegler differential equilibrium equations, implicit shear-angle
solvability and uniqueness in `(-π/2, π/2)`, first-order Ziegler ODE equivalence, and
intended-domain large-rotation circular bending verification under standard Lean axioms for Milan
Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto, *Shear-flexible geometrically
exact beam element based on finite differences* (`arXiv:2410.04915v3`, Section 2.3 and Appendix
A.2.3: `\label{ee36z}`–`\label{ee41z}`, `\label{ee103}`–`\label{ee105}`,
`\label{171}`–`\label{172}`, `\label{ee110}`–`\label{ee111}`).

## Main declarations

* `Papers.arxiv_2410_04915.ZieglerIntEquilibrium`,
  `Papers.arxiv_2410_04915.zieglerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium`
* `Papers.arxiv_2410_04915.zieglerShearResidual`,
  `Papers.arxiv_2410_04915.zieglerShearResidualPrintedEq92`,
  `Papers.arxiv_2410_04915.zieglerShearResidual_ne_printedEq92`
* `Papers.arxiv_2410_04915.hasDerivAt_zieglerShearResidual`,
  `Papers.arxiv_2410_04915.existsUnique_zieglerShearResidual_Ioo`,
  `Papers.arxiv_2410_04915.zieglerImplicitShearAngle`
* `Papers.arxiv_2410_04915.ZieglerFirstOrderODE`,
  `Papers.arxiv_2410_04915.zieglerIntEquilibrium_iff_firstOrderODE`,
  `Papers.arxiv_2410_04915.ziegler_intended_domain_witness`

## Formalization Notes

* **Appendix A.2.3, line 2793 (`arXiv:2410.04915v3`)**: In display `\label{eq92}`,
  the axial-stretch factor is printed as `1 - (P_1 cos(φ - χ) + P_2 sin(φ - χ)) / EA` with
  `+ P_2 sin(φ - χ)`. Substituting `\label{ee36z}`–`\label{ee37z}` into lines 2783–2784 and
  `\label{ee103}`–`\label{ee104}` yields `1 - (P_1 cos(φ - χ) - P_2 sin(φ - χ)) / EA` with
  `- P_2 sin(φ - χ)`, matching Section 3.4.1 (lines 966–971) and `\label{ee110}`–`\label{ee111}`
  (lines 2812 and 2817). Both `zieglerShearResidual` and the counterexample
  `zieglerShearResidual_ne_printedEq92` are proved below.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open MeasureTheory Set Filter Topology
open Real (cos sin sqrt arctan)

private lemma eqOn_Icc_of_derivWithin_eq {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Icc 0 L)) (hg : DifferentiableOn ℝ g (Icc 0 L))
    (hderiv : ∀ ξ ∈ Icc 0 L, derivWithin f (Icc 0 L) ξ = derivWithin g (Icc 0 L) ξ)
    (h0 : f 0 = g 0) : ∀ ξ ∈ Icc 0 L, f ξ = g ξ := by
  have hud := uniqueDiffOn_Icc hL
  refine (convex_Icc 0 L).eqOn_of_fderivWithin_eq hf hg hud (fun ξ hξ ↦ ?_) ⟨le_rfl, hL.le⟩ h0
  rw [(hf ξ hξ).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hud ξ hξ),
    (hg ξ hξ).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hud ξ hξ), hderiv ξ hξ]

/-- Integrated internal force equilibrium equations of the Ziegler beam (`\label{ee36z}`–
`\label{ee41z}`). -/
def ZieglerIntEquilibrium (Xab Zab Mab L : ℝ) (px pz m xs zs φ Nt Qs M : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L,
    Nt ξ = zieglerIntNormal Xab Zab (loadResultant px ξ) (loadResultant pz ξ)
      (φ ξ) (shearAngleOn L xs zs φ ξ) ∧
    Qs ξ = zieglerIntTrueShear Xab Zab (loadResultant px ξ) (loadResultant pz ξ)
      (φ ξ) (shearAngleOn L xs zs φ ξ) ∧
    M ξ = intBendingMoment Xab Zab Mab (xs 0) (zs 0) (xs ξ) (zs ξ)
      (distMomentResultant L px pz m xs zs ξ)
theorem ZieglerIntEquilibrium_def (Xab Zab Mab L : ℝ) (px pz m xs zs φ Nt Qs M : ℝ → ℝ) :
    ZieglerIntEquilibrium Xab Zab Mab L px pz m xs zs φ Nt Qs M = (∀ ξ ∈ Icc 0 L,
      Nt ξ = zieglerIntNormal Xab Zab (loadResultant px ξ) (loadResultant pz ξ)
        (φ ξ) (shearAngleOn L xs zs φ ξ) ∧
      Qs ξ = zieglerIntTrueShear Xab Zab (loadResultant px ξ) (loadResultant pz ξ)
        (φ ξ) (shearAngleOn L xs zs φ ξ) ∧
      M ξ = intBendingMoment Xab Zab Mab (xs 0) (zs 0) (xs ξ) (zs ξ)
        (distMomentResultant L px pz m xs zs ξ)) := by rfl

/-- **Equivalence between Ziegler differential + left-end static equilibrium and integrated
internal forces** on `[0, L]` (`0 < L`) for `0 < x_s'`, continuous loads, and `C^2` centerline. -/
theorem zieglerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium (Xab Zab Mab : ℝ) {L : ℝ}
    (hL : 0 < L) {px pz m xs zs φ Nt Qs M : ℝ → ℝ} (hpx : ContinuousOn px (Icc 0 L))
    (hpz : ContinuousOn pz (Icc 0 L)) (hm : ContinuousOn m (Icc 0 L))
    (hxs : ContDiffOn ℝ 2 xs (Icc 0 L)) (hzs : ContDiffOn ℝ 2 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 L)) (hNt : ContDiffOn ℝ 1 Nt (Icc 0 L))
    (hQs : ContDiffOn ℝ 1 Qs (Icc 0 L)) (hM : ContDiffOn ℝ 1 M (Icc 0 L))
    (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    (ZieglerTrueShearDiffEquilibrium L px pz m xs zs φ Nt Qs M ∧
        ZieglerLeftEndBC Xab Zab Mab L xs zs φ Nt Qs M) ↔
      ZieglerIntEquilibrium Xab Zab Mab L px pz m xs zs φ Nt Qs M := by
  have hud := uniqueDiffOn_Icc hL
  have hxs1 := hxs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hzs1 := hzs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  set θ : ℝ → ℝ := fun s ↦ φ s - shearAngleOn L xs zs φ s
  set Fx : ℝ → ℝ := fun s ↦ Nt s * cos (θ s) + Qs s * sin (θ s)
  set Fz : ℝ → ℝ := fun s ↦ Nt s * sin (θ s) - Qs s * cos (θ s)
  set Rx : ℝ → ℝ := fun s ↦ -(Xab + loadResultant px s)
  set Rz : ℝ → ℝ := fun s ↦ Zab + loadResultant pz s
  set RM : ℝ → ℝ := fun s ↦ intBendingMoment Xab Zab Mab (xs 0) (zs 0) (xs s) (zs s)
    (distMomentResultant L px pz m xs zs s)
  have halg (ξ) (hξ : ξ ∈ Icc 0 L) : centerlineStretchOn L xs zs ξ * Qs ξ =
      -derivWithin zs (Icc 0 L) ξ * Fx ξ - derivWithin xs (Icc 0 L) ξ * Fz ξ := by
    have hlam : centerlineStretchOn L xs zs ξ ≠ 0 := by
      rw [centerlineStretchOn_def]; exact (centerlineStretch_pos_of_vx_pos (hvx ξ hξ) _).ne'
    dsimp only [Fx, Fz]; rw [show θ ξ = φ ξ - shearAngleOn L xs zs φ ξ from rfl, shearAngleOn_def,
      centerlineStretchOn_def, sin_sub_shearAngle (hvx ξ hξ), cos_sub_shearAngle (hvx ξ hξ)]
    have hsc := sq_centerlineStretch (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ)
    rw [centerlineStretchOn_def] at hlam; field_simp; linear_combination Qs ξ * hsc
  have hdRx (ξ) (hξ : ξ ∈ Icc 0 L) : HasDerivWithinAt Rx (-px ξ) (Icc 0 L) ξ :=
    ((hasDerivWithinAt_loadResultant_Icc hL hpx hξ).const_add Xab).neg
  have hdRz (ξ) (hξ : ξ ∈ Icc 0 L) : HasDerivWithinAt Rz (pz ξ) (Icc 0 L) ξ :=
    (hasDerivWithinAt_loadResultant_Icc hL hpz hξ).const_add Zab
  have hdRM (ξ) (hξ : ξ ∈ Icc 0 L) : HasDerivWithinAt RM
      (-m ξ + (Xab + loadResultant px ξ) * derivWithin zs (Icc 0 L) ξ -
        (Zab + loadResultant pz ξ) * derivWithin xs (Icc 0 L) ξ) (Icc 0 L) ξ :=
    ((((((hzs1.differentiableOn one_ne_zero ξ hξ).hasDerivWithinAt.sub_const (zs 0)).const_mul
      Xab).const_add (-Mab)).fun_sub
      (((hxs1.differentiableOn one_ne_zero ξ hξ).hasDerivWithinAt.sub_const (xs 0)).const_mul
        Zab)).fun_add (hasDerivWithinAt_distMomentResultant_Icc hL hpx hpz hm hxs1 hzs1 hξ)).congr
      (fun _ _ ↦ intBendingMoment_def _ _ _ _ _ _ _ _)
      (intBendingMoment_def _ _ _ _ _ _ _ _) |>.congr_deriv (by ring)
  have hθ := hφ.sub (contDiffOn_zieglerAux hL hxs hzs hφ hvx).2
  have hFx_cd : ContDiffOn ℝ 1 Fx (Icc 0 L) :=
    ((hNt.mul (Real.contDiff_cos.comp_contDiffOn hθ)).add
      (hQs.mul (Real.contDiff_sin.comp_contDiffOn hθ))).congr fun _ _ ↦ rfl
  have hFz_cd : ContDiffOn ℝ 1 Fz (Icc 0 L) :=
    ((hNt.mul (Real.contDiff_sin.comp_contDiffOn hθ)).sub
      (hQs.mul (Real.contDiff_cos.comp_contDiffOn hθ))).congr fun _ _ ↦ rfl
  constructor
  · rintro ⟨hdiff, hbc⟩
    rw [ZieglerTrueShearDiffEquilibrium_def] at hdiff
    rw [ZieglerLeftEndBC_def] at hbc; rcases hbc with ⟨hl1, hl2, hl3⟩
    have hFx := eqOn_Icc_of_derivWithin_eq hL (hFx_cd.differentiableOn one_ne_zero)
      (fun ξ hξ ↦ (hdRx ξ hξ).differentiableWithinAt)
      (fun ξ hξ ↦ by rw [(hdRx ξ hξ).derivWithin (hud ξ hξ)]; linarith [(hdiff ξ hξ).1])
      (by dsimp [Fx, Rx, θ]; rw [loadResultant_zero]; linarith)
    have hFz := eqOn_Icc_of_derivWithin_eq hL (hFz_cd.differentiableOn one_ne_zero)
      (fun ξ hξ ↦ (hdRz ξ hξ).differentiableWithinAt)
      (fun ξ hξ ↦ by rw [(hdRz ξ hξ).derivWithin (hud ξ hξ), (hdiff ξ hξ).2.1])
      (by dsimp [Fz, Rz, θ]; rw [loadResultant_zero]; linarith)
    have hMeq := eqOn_Icc_of_derivWithin_eq hL (hM.differentiableOn one_ne_zero)
      (fun ξ hξ ↦ (hdRM ξ hξ).differentiableWithinAt) (fun ξ hξ ↦ by
        rw [(hdRM ξ hξ).derivWithin (hud ξ hξ)]
        have hm_eq := (hdiff ξ hξ).2.2; rw [halg ξ hξ, hFx ξ hξ, hFz ξ hξ] at hm_eq
        dsimp only [Rx, Rz] at hm_eq; linarith)
      (by dsimp [RM]; rw [distMomentResultant_zero, intBendingMoment_left_end]; linarith)
    rw [ZieglerIntEquilibrium_def]; intro ξ hξ; have hsc := Real.sin_sq_add_cos_sq (θ ξ)
    refine ⟨?_, ?_, hMeq ξ hξ⟩
    · rw [zieglerIntNormal_def, ← mul_one (Nt ξ), ← hsc,
        show Nt ξ * (sin (θ ξ) ^ 2 + cos (θ ξ) ^ 2) = Fx ξ * cos (θ ξ) + Fz ξ * sin (θ ξ) by
          dsimp [Fx, Fz]; ring, hFx ξ hξ, hFz ξ hξ]
    · rw [zieglerIntTrueShear_def, ← mul_one (Qs ξ), ← hsc,
        show Qs ξ * (sin (θ ξ) ^ 2 + cos (θ ξ) ^ 2) = Fx ξ * sin (θ ξ) - Fz ξ * cos (θ ξ) by
          dsimp [Fx, Fz]; ring, hFx ξ hξ, hFz ξ hξ]
  · intro hint; rw [ZieglerIntEquilibrium_def] at hint
    have hFx : EqOn Fx Rx (Icc 0 L) := fun s hs ↦ by
      obtain ⟨hNs, hQs, _⟩ := hint s hs; dsimp [Fx, Rx, θ]
      rw [hNs, hQs, zieglerIntNormal_cos_add_trueShear_sin]
    have hFz : EqOn Fz Rz (Icc 0 L) := fun s hs ↦ by
      obtain ⟨hNs, hQs, _⟩ := hint s hs; dsimp [Fz, Rz, θ]
      rw [hNs, hQs, zieglerIntNormal_sin_sub_trueShear_cos]
    have hMeq : EqOn M RM (Icc 0 L) := fun s hs ↦ (hint s hs).2.2
    have hx0 := hFx ⟨le_rfl, hL.le⟩; have hz0 := hFz ⟨le_rfl, hL.le⟩
    have hm0 := hMeq ⟨le_rfl, hL.le⟩
    dsimp only [Fx, Fz, Rx, Rz, RM, θ] at hx0 hz0 hm0; rw [loadResultant_zero] at hx0 hz0
    rw [distMomentResultant_zero, intBendingMoment_left_end] at hm0
    rw [ZieglerTrueShearDiffEquilibrium_def, ZieglerLeftEndBC_def]
    refine ⟨fun ξ hξ ↦ ?_, ⟨by linarith, by linarith, by linarith⟩⟩
    have hd1 := ((hdRx ξ hξ).congr hFx (hFx hξ)).derivWithin (hud ξ hξ)
    have hd2 := ((hdRz ξ hξ).congr hFz (hFz hξ)).derivWithin (hud ξ hξ)
    have hd3 := ((hdRM ξ hξ).congr hMeq (hMeq hξ)).derivWithin (hud ξ hξ)
    exact ⟨by dsimp [Fx, θ] at hd1 ⊢; linarith, hd2,
      by rw [halg ξ hξ, hFx hξ, hFz hξ, hd3]; dsimp only [Rx, Rz]; ring⟩

section ImplicitShear
variable (S : SectionStiffness) (φ P1 P2 χ : ℝ)

/-- Corrected residual `F(χ) = GA_s χ + (1 - (P_1 cos(φ - χ) - P_2 sin(φ - χ)) / EA) *
(P_1 sin(φ - χ) + P_2 cos(φ - χ))` defining the implicit shear angle (`\label{eq92}`, Erratum 2A).
-/
def zieglerShearResidual : ℝ :=
  S.shear * χ + (1 - (P1 * cos (φ - χ) - P2 * sin (φ - χ)) / S.axial) *
    (P1 * sin (φ - χ) + P2 * cos (φ - χ))
theorem zieglerShearResidual_def :
    zieglerShearResidual S φ P1 P2 χ = S.shear * χ +
      (1 - (P1 * cos (φ - χ) - P2 * sin (φ - χ)) / S.axial) *
        (P1 * sin (φ - χ) + P2 * cos (φ - χ)) := by rfl

/-- Equivalent force form `GA_s χ - (1 + Ñ / EA) Q^*` of `zieglerShearResidual` (line 966). -/
theorem zieglerShearResidual_eq_force_form :
    zieglerShearResidual S φ P1 P2 χ =
      S.shear * χ - (1 + zieglerIntNormal P1 P2 0 0 φ χ / S.axial) *
        zieglerIntTrueShear P1 P2 0 0 φ χ := by
  rw [zieglerShearResidual_def, zieglerIntNormal_def, zieglerIntTrueShear_def]
  simp only [add_zero]; ring

/-- Literal printed right-hand side in `\label{eq92}` (line 2793 of `arXiv:2410.04915v3`), with
`+ P_2 sin(φ - χ)` in the first numerator. -/
def zieglerShearResidualPrintedEq92 : ℝ :=
  S.shear * χ + (1 - (P1 * cos (φ - χ) + P2 * sin (φ - χ)) / S.axial) *
    (P1 * sin (φ - χ) + P2 * cos (φ - χ))
theorem zieglerShearResidualPrintedEq92_def :
    zieglerShearResidualPrintedEq92 S φ P1 P2 χ = S.shear * χ +
      (1 - (P1 * cos (φ - χ) + P2 * sin (φ - χ)) / S.axial) *
        (P1 * sin (φ - χ) + P2 * cos (φ - χ)) := by rfl

/-- **Erratum 2A counterexample**: on a positive isotropic rectangular cross section
(`S = isotropicRectangular 1 (1 / 4) 1 1`), there exist `φ`, `P_2 ≠ 0`, and `χ ∈ (-π/2, π/2)`
solving the true equilibrium-constitutive residual `zieglerShearResidual = 0` while the literal
printed display in `\label{eq92}` (`zieglerShearResidualPrintedEq92`) is nonzero. -/
theorem zieglerShearResidual_ne_printedEq92 :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    let χ : ℝ := (3 : ℝ) / 4; let φ : ℝ := Real.pi / 4 + χ
    let P2 : ℝ := -(S.axial * sqrt 2) / 2
    S.IsPositive ∧ χ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      zieglerShearResidual S φ 0 P2 χ = 0 ∧
      zieglerShearResidualPrintedEq92 S φ 0 P2 χ ≠ 0 := by
  intro S χ φ P2
  have hS : S.IsPositive :=
    SectionStiffness.isPositive_isotropicRectangular one_pos (by norm_num) one_pos one_pos
  have hpi : 3 < Real.pi := Real.pi_gt_three; have hdiff : φ - χ = Real.pi / 4 := by ring
  have hSval : S.axial = 1 ∧ S.shear = 1 / 3 := by
    dsimp only [S]; simp only [SectionStiffness.isotropicRectangular_axial,
      SectionStiffness.isotropicRectangular_shear]; constructor <;> norm_num
  have hs2 : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : sqrt 2 ^ 4 = 4 := by rw [show sqrt 2 ^ 4 = (sqrt 2 ^ 2) ^ 2 by ring, hs2]; norm_num
  refine ⟨hS, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [zieglerShearResidual_def, hdiff, Real.sin_pi_div_four, Real.cos_pi_div_four]
    dsimp only [P2, χ]; rw [hSval.1, hSval.2]; ring_nf; rw [hs2, hs4]; norm_num
  · rw [zieglerShearResidualPrintedEq92_def, hdiff, Real.sin_pi_div_four, Real.cos_pi_div_four]
    dsimp only [P2, χ]; rw [hSval.1, hSval.2]; ring_nf; rw [hs2, hs4]; norm_num

/-- Derivative of `χ ↦ zieglerShearResidual S φ P1 P2 χ` (line 976):
`F'(χ) = GA_s + Ñ (1 + Ñ / EA) - (Q^*)^2 / EA`. -/
theorem hasDerivAt_zieglerShearResidual :
    HasDerivAt (zieglerShearResidual S φ P1 P2)
      (S.shear + zieglerIntNormal P1 P2 0 0 φ χ *
        (1 + zieglerIntNormal P1 P2 0 0 φ χ / S.axial) -
        zieglerIntTrueShear P1 P2 0 0 φ χ ^ 2 / S.axial) χ := by
  set fN : ℝ → ℝ := fun c ↦ zieglerIntNormal P1 P2 0 0 φ c
  set fQ : ℝ → ℝ := fun c ↦ zieglerIntTrueShear P1 P2 0 0 φ c
  have hd_sub : HasDerivAt (fun c : ℝ ↦ φ - c) (-1) χ := by
    simpa using (hasDerivAt_const χ φ).fun_sub (hasDerivAt_id χ)
  have hc := (Real.hasDerivAt_cos (φ - χ)).comp χ hd_sub
  have hs := (Real.hasDerivAt_sin (φ - χ)).comp χ hd_sub
  have hdfN : HasDerivAt fN (fQ χ) χ :=
    ((((hc.const_mul (-(P1 + 0))).fun_add (hs.const_mul (P2 + 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun c ↦ zieglerIntNormal_def P1 P2 0 0 φ c)).congr_deriv
      (by dsimp [fQ]; rw [zieglerIntTrueShear_def]; ring))
  have hdfQ : HasDerivAt fQ (-fN χ) χ :=
    ((((hs.const_mul (-(P1 + 0))).fun_sub (hc.const_mul (P2 + 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun c ↦ zieglerIntTrueShear_def P1 P2 0 0 φ c)).congr_deriv
      (by dsimp [fN]; rw [zieglerIntNormal_def]; ring))
  exact ((((hasDerivAt_id χ).const_mul S.shear).fun_sub
    (((hdfN.div_const S.axial).const_add 1).fun_mul hdfQ)).congr_deriv
    (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun c ↦ by
      dsimp only [id_eq, fN, fQ]; exact zieglerShearResidual_eq_force_form S φ P1 P2 c)

/-- Existence and uniqueness of `χ ∈ (-π/2, π/2)` solving `zieglerShearResidual S φ P1 P2 χ = 0`
under explicit physical load bounds (`R = √(P1^2 + P2^2)`). -/
theorem existsUnique_zieglerShearResidual_Ioo {S : SectionStiffness} (hS : S.IsPositive)
    (φ P1 P2 : ℝ) (hF' : sqrt (P1 ^ 2 + P2 ^ 2) + (P1 ^ 2 + P2 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (P1 ^ 2 + P2 ^ 2) * (1 + sqrt (P1 ^ 2 + P2 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) :
    ∃! χ : ℝ, χ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ zieglerShearResidual S φ P1 P2 χ = 0 := by
  set R : ℝ := sqrt (P1 ^ 2 + P2 ^ 2); set F := zieglerShearResidual S φ P1 P2
  have hEA := S.axial_pos hS; have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = P1 ^ 2 + P2 ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm (c : ℝ) : zieglerIntNormal P1 P2 0 0 φ c ^ 2 +
      zieglerIntTrueShear P1 P2 0 0 φ c ^ 2 = R ^ 2 := by
    rw [zieglerIntNormal_sq_add_trueShear_sq, add_zero, add_zero, hR2]
  have hbdN (c : ℝ) : |zieglerIntNormal P1 P2 0 0 φ c| ≤ R := by
    rw [← Real.sqrt_sq hR_nonneg, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (zieglerIntTrueShear P1 P2 0 0 φ c), hnorm c])
  have hbdQ (c : ℝ) : |zieglerIntTrueShear P1 P2 0 0 φ c| ≤ R := by
    rw [← Real.sqrt_sq hR_nonneg, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (zieglerIntNormal P1 P2 0 0 φ c), hnorm c])
  have hF_mono : StrictMono F := strictMono_of_deriv_pos fun c ↦ by
    rw [(hasDerivAt_zieglerShearResidual S φ P1 P2 c).deriv]
    have hN_ge := (abs_le.mp (hbdN c)).1
    have hQ2_le : zieglerIntTrueShear P1 P2 0 0 φ c ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdQ c) 2
    have hdivQ : zieglerIntTrueShear P1 P2 0 0 φ c ^ 2 / S.axial ≤ (P1 ^ 2 + P2 ^ 2) / S.axial := by
      rw [← hR2]; exact div_le_div_of_nonneg_right hQ2_le hEA.le
    have hdivN : 0 ≤ zieglerIntNormal P1 P2 0 0 φ c ^ 2 / S.axial := div_nonneg (sq_nonneg _) hEA.le
    have hmul : zieglerIntNormal P1 P2 0 0 φ c * (1 + zieglerIntNormal P1 P2 0 0 φ c / S.axial) =
        zieglerIntNormal P1 P2 0 0 φ c + zieglerIntNormal P1 P2 0 0 φ c ^ 2 / S.axial := by ring
    linarith
  have hF_cont : Continuous F := by
    rw [show F = fun c ↦ S.shear * c + (1 - (P1 * cos (φ - c) - P2 * sin (φ - c)) /
        S.axial) * (P1 * sin (φ - c) + P2 * cos (φ - c)) from
      funext fun c ↦ zieglerShearResidual_def S φ P1 P2 c]; continuity
  have hterm_le (c : ℝ) : |(1 + zieglerIntNormal P1 P2 0 0 φ c / S.axial) *
      zieglerIntTrueShear P1 P2 0 0 φ c| ≤ R * (1 + R / S.axial) := by
    have h1 : |1 + zieglerIntNormal P1 P2 0 0 φ c / S.axial| ≤ 1 + R / S.axial :=
      (abs_add_le _ _).trans (by rw [abs_one, abs_div, abs_of_pos hEA]; gcongr; exact hbdN c)
    rw [abs_mul, mul_comm R]; exact mul_le_mul h1 (hbdQ c) (abs_nonneg _) (by positivity)
  have hlo : F (-(Real.pi / 2)) < 0 := by
    dsimp only [F]; rw [zieglerShearResidual_eq_force_form]
    linarith [(abs_le.mp (hterm_le (-(Real.pi / 2)))).1]
  have hhi : 0 < F (Real.pi / 2) := by
    dsimp only [F]; rw [zieglerShearResidual_eq_force_form]
    linarith [(abs_le.mp (hterm_le (Real.pi / 2))).2]
  obtain ⟨χ, ⟨hχ_lo, hχ_hi⟩, hχ0⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
    hF_cont.continuousOn ⟨hlo.le, hhi.le⟩
  exact ⟨χ, ⟨⟨lt_of_le_of_ne hχ_lo fun h ↦ by rw [← h] at hχ0; linarith,
    lt_of_le_of_ne hχ_hi fun h ↦ by rw [h] at hχ0; linarith⟩, hχ0⟩,
    fun y ⟨_, hy0⟩ ↦ hF_mono.injective (hy0.trans hχ0.symm)⟩

/-- Implicit shear distortion angle `f_χ(φ, P_1, P_2) ∈ (-π/2, π/2)` solving
`zieglerShearResidual S φ P1 P2 χ = 0` when such a solution exists (line 2789). -/
def zieglerImplicitShearAngle : ℝ :=
  @dite _ (∃ χ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), zieglerShearResidual S φ P1 P2 χ = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Specification of `zieglerImplicitShearAngle` under the unique-solvability load bounds. -/
theorem zieglerImplicitShearAngle_spec {S : SectionStiffness} (hS : S.IsPositive) (φ P1 P2 : ℝ)
    (hF' : sqrt (P1 ^ 2 + P2 ^ 2) + (P1 ^ 2 + P2 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (P1 ^ 2 + P2 ^ 2) * (1 + sqrt (P1 ^ 2 + P2 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) :
    zieglerImplicitShearAngle S φ P1 P2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      zieglerShearResidual S φ P1 P2 (zieglerImplicitShearAngle S φ P1 P2) = 0 := by
  have hex := (existsUnique_zieglerShearResidual_Ioo hS φ P1 P2 hF' hBnd).exists
  rw [zieglerImplicitShearAngle, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Characterization of `zieglerImplicitShearAngle S φ P1 P2 = χ` on `(-π/2, π/2)`. -/
theorem zieglerImplicitShearAngle_eq_iff {S : SectionStiffness} (hS : S.IsPositive) (φ P1 P2 : ℝ)
    (hF' : sqrt (P1 ^ 2 + P2 ^ 2) + (P1 ^ 2 + P2 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (P1 ^ 2 + P2 ^ 2) * (1 + sqrt (P1 ^ 2 + P2 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) {χ : ℝ} (hχ : χ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    zieglerImplicitShearAngle S φ P1 P2 = χ ↔ zieglerShearResidual S φ P1 P2 χ = 0 :=
  ⟨fun h ↦ h ▸ (zieglerImplicitShearAngle_spec hS φ P1 P2 hF' hBnd).2, fun h0 ↦
    (existsUnique_zieglerShearResidual_Ioo hS φ P1 P2 hF' hBnd).unique
      (zieglerImplicitShearAngle_spec hS φ P1 P2 hF' hBnd) ⟨hχ, h0⟩⟩

/-- Zero-force evaluation `f_χ(φ, 0, 0) = 0` for any positive section (line 2796). -/
theorem zieglerImplicitShearAngle_zero {S : SectionStiffness} (hS : S.IsPositive)
    (φ : ℝ) : zieglerImplicitShearAngle S φ 0 0 = 0 := by
  have hGA := S.shear_pos hS
  refine (zieglerImplicitShearAngle_eq_iff hS φ 0 0 (by simpa)
    (by simpa using mul_pos hGA (half_pos Real.pi_pos))
    ⟨neg_lt_zero.mpr (half_pos Real.pi_pos), half_pos Real.pi_pos⟩).mpr ?_
  simp [zieglerShearResidual_def]

/-- Auxiliary cosine function `c_φ(φ, P_1, P_2) = cos(φ - f_χ(φ, P_1, P_2))` (line 2824). -/
def zieglerCphi (S : SectionStiffness) (φ P1 P2 : ℝ) : ℝ :=
  cos (φ - zieglerImplicitShearAngle S φ P1 P2)
theorem zieglerCphi_def (S : SectionStiffness) (φ P1 P2 : ℝ) :
    zieglerCphi S φ P1 P2 = cos (φ - zieglerImplicitShearAngle S φ P1 P2) := by rfl

/-- Auxiliary sine function `s_φ(φ, P_1, P_2) = sin(φ - f_χ(φ, P_1, P_2))` (line 2825). -/
def zieglerSphi (S : SectionStiffness) (φ P1 P2 : ℝ) : ℝ :=
  sin (φ - zieglerImplicitShearAngle S φ P1 P2)
theorem zieglerSphi_def (S : SectionStiffness) (φ P1 P2 : ℝ) :
    zieglerSphi S φ P1 P2 = sin (φ - zieglerImplicitShearAngle S φ P1 P2) := by rfl

end ImplicitShear

/-- First-order ODE system for `(x_s, z_s, φ)` in the Ziegler model. -/
def ZieglerFirstOrderODE (S : SectionStiffness) (Xab Zab Mab L : ℝ)
    (px pz m xs zs φ : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L,
    let P1 := Xab + loadResultant px ξ; let P2 := Zab + loadResultant pz ξ
    let cφ := zieglerCphi S (φ ξ) P1 P2; let sφ := zieglerSphi S (φ ξ) P1 P2
    derivWithin xs (Icc 0 L) ξ = (1 - (P1 * cφ - P2 * sφ) / S.axial) * cφ ∧
    derivWithin zs (Icc 0 L) ξ = (-1 + (P1 * cφ - P2 * sφ) / S.axial) * sφ ∧
    derivWithin φ (Icc 0 L) ξ = (-Mab + Xab * (zs ξ - zs 0) - Zab * (xs ξ - xs 0) +
      distMomentResultant L px pz m xs zs ξ) / S.bending
theorem ZieglerFirstOrderODE_def (S : SectionStiffness) (Xab Zab Mab L : ℝ)
    (px pz m xs zs φ : ℝ → ℝ) :
    ZieglerFirstOrderODE S Xab Zab Mab L px pz m xs zs φ = (∀ ξ ∈ Icc 0 L,
      let P1 := Xab + loadResultant px ξ; let P2 := Zab + loadResultant pz ξ
      let cφ := zieglerCphi S (φ ξ) P1 P2; let sφ := zieglerSphi S (φ ξ) P1 P2
      derivWithin xs (Icc 0 L) ξ = (1 - (P1 * cφ - P2 * sφ) / S.axial) * cφ ∧
      derivWithin zs (Icc 0 L) ξ = (-1 + (P1 * cφ - P2 * sφ) / S.axial) * sφ ∧
      derivWithin φ (Icc 0 L) ξ = (-Mab + Xab * (zs ξ - zs 0) - Zab * (xs ξ - xs 0) +
        distMomentResultant L px pz m xs zs ξ) / S.bending) := by rfl

/-- **Equivalence between integrated Ziegler equilibrium and `ZieglerFirstOrderODE`** on `[0, L]`
for `S.IsPositive` under `0 < x_s'`, positive centerline stretch, `χ ∈ (-π/2, π/2)`,
`φ - f_χ ∈ (-π/2, π/2)`, and unique-solvability load bounds. -/
theorem zieglerIntEquilibrium_iff_firstOrderODE {S : SectionStiffness} (hS : S.IsPositive)
    (Xab Zab Mab L : ℝ) (px pz m xs zs φ : ℝ → ℝ)
    (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ)
    (hχ_mem : ∀ ξ ∈ Icc 0 L, shearAngleOn L xs zs φ ξ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hF' : ∀ ξ ∈ Icc 0 L, let P1 := Xab + loadResultant px ξ; let P2 := Zab + loadResultant pz ξ
      sqrt (P1 ^ 2 + P2 ^ 2) + (P1 ^ 2 + P2 ^ 2) / S.axial < S.shear)
    (hBnd : ∀ ξ ∈ Icc 0 L, let P1 := Xab + loadResultant px ξ; let P2 := Zab + loadResultant pz ξ
      sqrt (P1 ^ 2 + P2 ^ 2) * (1 + sqrt (P1 ^ 2 + P2 ^ 2) / S.axial) < S.shear * (Real.pi / 2))
    (hstretch : ∀ ξ ∈ Icc 0 L,
      let P1 := Xab + loadResultant px ξ; let P2 := Zab + loadResultant pz ξ
      let cφ := zieglerCphi S (φ ξ) P1 P2; let sφ := zieglerSphi S (φ ξ) P1 P2
      0 < 1 - (P1 * cφ - P2 * sφ) / S.axial)
    (hθ_imp : ∀ ξ ∈ Icc 0 L, let P1 := Xab + loadResultant px ξ
      let P2 := Zab + loadResultant pz ξ
      φ ξ - zieglerImplicitShearAngle S (φ ξ) P1 P2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ZieglerIntEquilibrium Xab Zab Mab L px pz m xs zs φ (zieglerNormalForceOn S L xs zs)
        (zieglerTrueShearForceOn S L xs zs φ) (zieglerMomentOn S L φ) ↔
      ZieglerFirstOrderODE S Xab Zab Mab L px pz m xs zs φ := by
  rw [ZieglerIntEquilibrium_def, ZieglerFirstOrderODE_def]
  refine forall₂_congr fun ξ hξ ↦ ?_
  dsimp only; set P1 := Xab + loadResultant px ξ; set P2 := Zab + loadResultant pz ξ
  set χ := shearAngleOn L xs zs φ ξ; set ε0 := biotStrainOn L xs zs ξ
  have h1ε_pos : 0 < 1 + ε0 := by
    dsimp only [ε0]; rw [biotStrainOn_def, one_add_biotStrain]
    exact centerlineStretch_pos_of_vx_pos (hvx ξ hξ) _
  constructor
  · rintro ⟨hNt, hQs, hM⟩
    have hNt0 : zieglerNormalForceOn S L xs zs ξ = zieglerIntNormal P1 P2 0 0 (φ ξ) χ := by
      rw [zieglerIntNormal_def]; simp only [add_zero]; rw [← zieglerIntNormal_def]; exact hNt
    have hQs0 : zieglerTrueShearForceOn S L xs zs φ ξ =
        zieglerIntTrueShear P1 P2 0 0 (φ ξ) χ := by
      rw [zieglerIntTrueShear_def]; simp only [add_zero]; rw [← zieglerIntTrueShear_def]; exact hQs
    have hε_eq : ε0 = zieglerIntNormal P1 P2 0 0 (φ ξ) χ / S.axial := by
      rw [← zieglerSecNormal_eq_iff_div (S.axial_ne_zero hS), ← zieglerNormalForceOn_def, hNt0]
    have hQs' : S.shear * χ / (1 + ε0) = zieglerIntTrueShear P1 P2 0 0 (φ ξ) χ := by
      have hlam : centerlineStretchOn L xs zs ξ = 1 + ε0 := by
        dsimp only [ε0]; rw [biotStrainOn_def, centerlineStretchOn_def, one_add_biotStrain]
      rw [← hlam, ← zieglerTrueShearForce_def, ← zieglerTrueShearForceOn_def]; exact hQs0
    have hχeq : χ = zieglerImplicitShearAngle S (φ ξ) P1 P2 :=
      ((zieglerImplicitShearAngle_eq_iff hS (φ ξ) P1 P2 (hF' ξ hξ) (hBnd ξ hξ)
        (hχ_mem ξ hξ)).mpr (by
          rw [zieglerShearResidual_eq_force_form, ← hε_eq, ← hQs', mul_div_cancel₀ _ h1ε_pos.ne',
            sub_self])).symm
    have hvx_rec : derivWithin xs (Icc 0 L) ξ = zieglerVelX ε0 (φ ξ) χ := by
      dsimp only [ε0, χ]; rw [biotStrainOn_def, shearAngleOn_def]
      exact (zieglerVelX_biot_shearAngle (hvx ξ hξ) _ (φ ξ)).symm
    have hvz_rec : derivWithin zs (Icc 0 L) ξ = zieglerVelZ ε0 (φ ξ) χ := by
      dsimp only [ε0, χ]; rw [biotStrainOn_def, shearAngleOn_def]
      exact (zieglerVelZ_biot_shearAngle (hvx ξ hξ) _ (φ ξ)).symm
    rw [zieglerVelX_def, hε_eq, zieglerIntNormal_def] at hvx_rec
    rw [zieglerVelZ_def, hε_eq, zieglerIntNormal_def] at hvz_rec
    simp only [add_zero] at hvx_rec hvz_rec
    refine ⟨?_, ?_, ?_⟩
    · rw [zieglerCphi_def, zieglerSphi_def, ← hχeq, hvx_rec]; dsimp only [P1, P2]; ring
    · rw [zieglerCphi_def, zieglerSphi_def, ← hχeq, hvz_rec]; dsimp only [P1, P2]; ring
    · rw [← secMoment_eq_iff_div (S.bending_ne_zero hS), ← curvatureOn_def,
        ← zieglerMomentOn_def, ← intBendingMoment_def]; exact hM
  · rintro ⟨hdx, hdz, hdφ⟩
    set χ0 := zieglerImplicitShearAngle S (φ ξ) P1 P2
    set ε' := -(P1 * zieglerCphi S (φ ξ) P1 P2 - P2 * zieglerSphi S (φ ξ) P1 P2) / S.axial
    have hε'_eq : 1 + ε' = 1 - (P1 * zieglerCphi S (φ ξ) P1 P2 -
        P2 * zieglerSphi S (φ ξ) P1 P2) / S.axial := by ring
    have h1ε' : 0 < 1 + ε' := by rw [hε'_eq]; exact hstretch ξ hξ
    have hdx' : derivWithin xs (Icc 0 L) ξ = zieglerVelX ε' (φ ξ) χ0 := by
      rw [zieglerVelX_def, hε'_eq, ← zieglerCphi_def]; exact hdx
    have hdz' : derivWithin zs (Icc 0 L) ξ = zieglerVelZ ε' (φ ξ) χ0 := by
      rw [zieglerVelZ_def, hε'_eq, ← zieglerSphi_def]; linarith [hdz]
    have hε0_eq : ε0 = ε' := by
      dsimp only [ε0]; rw [biotStrainOn_def, hdx', hdz', biotStrain_zieglerVel (by linarith)]
    have hθ0 := hθ_imp ξ hξ
    have hχ_eq : χ = χ0 := by
      dsimp only [χ]; rw [shearAngleOn_def, hdx', hdz']
      exact shearAngle_zieglerVel (by linarith) hθ0.1 hθ0.2
    have hNt_eq : zieglerNormalForceOn S L xs zs ξ =
        zieglerIntNormal Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) χ := by
      rw [zieglerNormalForceOn_def, zieglerSecNormal_def, show biotStrainOn L xs zs ξ = ε0 from rfl,
        hε0_eq, zieglerIntNormal_def]; dsimp only [ε']
      rw [zieglerCphi_def, zieglerSphi_def, mul_div_cancel₀ _ (S.axial_ne_zero hS)]
      dsimp only [χ0, P1, P2]; rw [hχ_eq]; ring
    have hres0 := (zieglerImplicitShearAngle_spec hS (φ ξ) P1 P2 (hF' ξ hξ) (hBnd ξ hξ)).2
    rw [zieglerShearResidual_eq_force_form] at hres0
    have hNt_int : zieglerIntNormal P1 P2 0 0 (φ ξ) χ0 / S.axial = ε' := by
      rw [zieglerIntNormal_def]; dsimp only [ε', χ0]; rw [zieglerCphi_def, zieglerSphi_def]
      simp only [add_zero]; ring
    have hQs_eq : zieglerTrueShearForceOn S L xs zs φ ξ =
        zieglerIntTrueShear Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) χ := by
      have hlam : centerlineStretchOn L xs zs ξ = 1 + ε' := by
        rw [← hε0_eq]; dsimp only [ε0]
        rw [biotStrainOn_def, centerlineStretchOn_def, one_add_biotStrain]
      have hQs_val : S.shear * χ0 / (1 + ε') = zieglerIntTrueShear P1 P2 0 0 (φ ξ) χ0 := by
        rw [hNt_int] at hres0; rw [div_eq_iff h1ε'.ne']; linarith
      rw [zieglerTrueShearForceOn_def, zieglerTrueShearForce_def,
        show shearAngleOn L xs zs φ ξ = χ from rfl, hχ_eq, hlam, hQs_val, zieglerIntTrueShear_def,
        zieglerIntTrueShear_def, ← hχ_eq]; dsimp only [P1, P2]; simp only [add_zero]
    refine ⟨hNt_eq, hQs_eq, ?_⟩
    rw [zieglerMomentOn_def, curvatureOn_def, hdφ, intBendingMoment_def, secMoment_def]
    exact mul_div_cancel₀ _ (S.bending_ne_zero hS)

/-- **Non-degenerate intended-domain witness**: on a positive isotropic rectangular section
(`S = isotropicRectangular E ν b h`), pure large-rotation circular bending of length `L > 0`
under nonzero end moment `M_ab ≠ 0` (`|φ(L)| < π/2`, zero axial/transverse loads) satisfies
strictly positive elastic strain energy, `ZieglerFirstOrderODE`, `ZieglerIntEquilibrium`,
`ZieglerTrueShearDiffEquilibrium`, left/right static BCs, and free-end variational stationarity
of `zieglerAugmentedPotential`. -/
theorem ziegler_intended_domain_witness {E ν b h L Mab : ℝ}
    (hE : 0 < E) (hν : -1 < ν) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) (hMab : Mab ≠ 0)
    (hrot : |Mab| * L / (SectionStiffness.isotropicRectangular E ν b h).bending < Real.pi / 2) :
    let S := SectionStiffness.isotropicRectangular E ν b h; let κ0 := -Mab / S.bending
    let xs : ℝ → ℝ := fun ξ ↦ sin (κ0 * ξ) / κ0
    let zs : ℝ → ℝ := fun ξ ↦ (cos (κ0 * ξ) - 1) / κ0; let φ : ℝ → ℝ := fun ξ ↦ κ0 * ξ
    let Nt := zieglerNormalForceOn S L xs zs; let Qs := zieglerTrueShearForceOn S L xs zs φ
    let M := zieglerMomentOn S L φ
    S.IsPositive ∧ 0 < zieglerInternalEnergy S L xs zs φ ∧
      ZieglerFirstOrderODE S 0 0 Mab L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ ∧
      ZieglerIntEquilibrium 0 0 Mab L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ Nt Qs M ∧
      ZieglerTrueShearDiffEquilibrium L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ Nt Qs M ∧
      ZieglerLeftEndBC 0 0 Mab L xs zs φ Nt Qs M ∧
      ZieglerRightEndBC 0 0 (-Mab) L xs zs φ Nt Qs M ∧
      (∀ δxs δzs δφ : ℝ → ℝ, ContDiffOn ℝ 2 δxs (Icc 0 L) → ContDiffOn ℝ 2 δzs (Icc 0 L) →
        ContDiffOn ℝ 2 δφ (Icc 0 L) → HasDerivAt (fun t : ℝ ↦
          zieglerAugmentedPotential S 0 0 Mab 0 0 (-Mab) L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
            (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) 0 0) := by
  intro S κ0 xs zs φ Nt Qs M
  have hS : S.IsPositive := SectionStiffness.isPositive_isotropicRectangular hE hν hb hh
  have hEI : 0 < S.bending := S.bending_pos hS
  have hκ0 : κ0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hMab) hEI.ne'
  have hud := uniqueDiffOn_Icc hL
  have hφ_c2 : ContDiffOn ℝ 2 φ (Icc 0 L) := contDiffOn_const.mul contDiffOn_id
  have hxs_c2 : ContDiffOn ℝ 2 xs (Icc 0 L) :=
    (Real.contDiff_sin.comp_contDiffOn hφ_c2).div_const κ0
  have hzs_c2 : ContDiffOn ℝ 2 zs (Icc 0 L) :=
    ((Real.contDiff_cos.comp_contDiffOn hφ_c2).sub contDiffOn_const).div_const κ0
  have hdφ (ξ) (hξ : ξ ∈ Icc 0 L) : derivWithin φ (Icc 0 L) ξ = κ0 :=
    (((hasDerivWithinAt_id ξ (Icc 0 L)).const_mul κ0).congr_deriv (mul_one κ0)).derivWithin
      (hud ξ hξ)
  have hdxs (ξ) (hξ : ξ ∈ Icc 0 L) : derivWithin xs (Icc 0 L) ξ = cos (φ ξ) :=
    ((((Real.hasDerivAt_sin (κ0 * ξ)).hasDerivWithinAt.comp ξ
      ((hasDerivWithinAt_id ξ (Icc 0 L)).const_mul κ0) (mapsTo_univ _ _)).div_const
      κ0).congr_deriv (by dsimp [φ]; field_simp)).derivWithin (hud ξ hξ)
  have hdzs (ξ) (hξ : ξ ∈ Icc 0 L) : derivWithin zs (Icc 0 L) ξ = -sin (φ ξ) :=
    (((((Real.hasDerivAt_cos (κ0 * ξ)).hasDerivWithinAt.comp ξ
      ((hasDerivWithinAt_id ξ (Icc 0 L)).const_mul κ0) (mapsTo_univ _ _)).sub_const 1).div_const
      κ0).congr_deriv (by dsimp [φ]; field_simp)).derivWithin (hud ξ hξ)
  have hφ_mem (ξ) (hξ : ξ ∈ Icc 0 L) : φ ξ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp <| by
      dsimp only [φ]; rw [abs_mul, abs_of_nonneg hξ.1]
      have hk : |κ0| = |Mab| / S.bending := by dsimp [κ0]; rw [abs_div, abs_neg, abs_of_pos hEI]
      calc |κ0| * ξ ≤ (|Mab| / S.bending) * L := by
            rw [hk]; exact mul_le_mul_of_nonneg_left hξ.2 (div_nonneg (abs_nonneg _) hEI.le)
        _ = |Mab| * L / S.bending := by ring
        _ < Real.pi / 2 := hrot
  have hvx (ξ) (hξ : ξ ∈ Icc 0 L) : 0 < derivWithin xs (Icc 0 L) ξ := by
    rw [hdxs ξ hξ]; exact Real.cos_pos_of_mem_Ioo (hφ_mem ξ hξ)
  have hχ0 (ξ) (hξ : ξ ∈ Icc 0 L) : shearAngleOn L xs zs φ ξ = 0 := by
    rw [shearAngleOn_def, hdxs ξ hξ, hdzs ξ hξ, shearAngle_def, neg_div,
      ← Real.tan_eq_sin_div_cos, Real.arctan_neg, Real.arctan_tan (hφ_mem ξ hξ).1
      (hφ_mem ξ hξ).2, add_neg_cancel]
  have hode : ZieglerFirstOrderODE S 0 0 Mab L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ := by
    rw [ZieglerFirstOrderODE_def]; intro ξ hξ
    dsimp only; rw [hdxs ξ hξ, hdzs ξ hξ, hdφ ξ hξ, loadResultant_zero_fn,
      distMomentResultant_zero_loads, zieglerCphi_def, zieglerSphi_def, zero_add,
      zieglerImplicitShearAngle_zero hS]; exact ⟨by simp, by simp, by simp [κ0]⟩
  have hint := (zieglerIntEquilibrium_iff_firstOrderODE hS 0 0 Mab L (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) xs zs φ hvx (fun ξ hξ ↦ by rw [hχ0 ξ hξ]; exact ⟨neg_lt_zero.mpr
      (half_pos Real.pi_pos), half_pos Real.pi_pos⟩)
    (fun _ _ ↦ by simp [S.shear_pos hS]) (fun _ _ ↦ by simp [S.shear_pos hS, Real.pi_pos])
    (fun _ _ ↦ by simp)
    (fun ξ hξ ↦ by simpa [zieglerImplicitShearAngle_zero hS] using hφ_mem ξ hξ)).mpr hode
  obtain ⟨hNt1, _, hQs1, hM1⟩ := contDiffOn_zieglerForces S hL hxs_c2 hzs_c2 hφ_c2 hvx
  have hdbc := (zieglerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium 0 0 Mab hL
    continuousOn_const continuousOn_const continuousOn_const hxs_c2 hzs_c2
    (hφ_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hNt1 hQs1 hM1 hvx).mpr hint
  have hright : ZieglerRightEndBC 0 0 (-Mab) L xs zs φ Nt Qs M := by
    have hintL := (ZieglerIntEquilibrium_def _ _ _ _ _ _ _ _ _ _ _ _ _ ▸ hint) L ⟨hL.le, le_rfl⟩
    obtain ⟨hNtL, hQsL, hML⟩ := hintL; rw [ZieglerRightEndBC_def]
    dsimp only [Nt, Qs, M]; rw [hNtL, hQsL, hML, loadResultant_zero_fn,
      distMomentResultant_zero_loads, zieglerIntNormal_def, zieglerIntTrueShear_def,
      intBendingMoment_def]; exact ⟨by ring, by ring, by ring⟩
  have henergy : 0 < zieglerInternalEnergy S L xs zs φ := by
    rw [zieglerInternalEnergy_def, show (∫ ξ in (0 : ℝ)..L, zieglerEnergyDensity S
        (biotStrainOn L xs zs ξ) (shearAngleOn L xs zs φ ξ) (curvatureOn L φ ξ)) =
        ∫ _ in (0 : ℝ)..L, ((1 / 2) * S.bending * κ0 ^ 2) from
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [uIcc_of_le hL.le] at hξ
        have hε0 : biotStrainOn L xs zs ξ = 0 := by
          rw [biotStrainOn_def, biotStrain_def, centerlineStretch_def, hdxs ξ hξ, hdzs ξ hξ,
            show cos (φ ξ) ^ 2 + (-sin (φ ξ)) ^ 2 = sin (φ ξ) ^ 2 + cos (φ ξ) ^ 2 by ring,
            Real.sin_sq_add_cos_sq, Real.sqrt_one, sub_self]
        rw [hε0, hχ0 ξ hξ, curvatureOn_def, hdφ ξ hξ, zieglerEnergyDensity_def]; ring,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; positivity
  exact ⟨hS, henergy, hode, hint, hdbc.1, hdbc.2, hright,
    (zieglerAugmentedPotential_stationary_free_ends_iff S 0 0 Mab 0 0 (-Mab) hL
      continuousOn_const continuousOn_const continuousOn_const hxs_c2 hzs_c2 hφ_c2 hvx).mpr
      ⟨hdbc.1, hdbc.2, hright⟩⟩

/-- Concrete zero-parameter joint-hypothesis non-vacuity witness instantiating
`ziegler_intended_domain_witness` on `SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1` with
`L = 1` and `M_ab = 1 / 12` (`|φ(1)| = 1 < π / 2`). -/
theorem nonvacuity_zieglerFirstOrder_equivalences :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    let Mab : ℝ := 1 / 12
    let κ0 := -Mab / S.bending
    let xs : ℝ → ℝ := fun ξ ↦ sin (κ0 * ξ) / κ0
    let zs : ℝ → ℝ := fun ξ ↦ (cos (κ0 * ξ) - 1) / κ0
    let φ : ℝ → ℝ := fun ξ ↦ κ0 * ξ
    let Nt := zieglerNormalForceOn S 1 xs zs
    let Qs := zieglerTrueShearForceOn S 1 xs zs φ
    let M := zieglerMomentOn S 1 φ
    S.IsPositive ∧ 0 < zieglerInternalEnergy S 1 xs zs φ ∧
      ZieglerFirstOrderODE S 0 0 Mab 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ ∧
      ZieglerIntEquilibrium 0 0 Mab 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ Nt Qs M ∧
      ZieglerTrueShearDiffEquilibrium 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ Nt Qs M ∧
      ZieglerLeftEndBC 0 0 Mab 1 xs zs φ Nt Qs M ∧
      ZieglerRightEndBC 0 0 (-Mab) 1 xs zs φ Nt Qs M := by
  have hrot : |(1 / 12 : ℝ)| * 1 /
      (SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1).bending < Real.pi / 2 := by
    rw [SectionStiffness.isotropicRectangular_bending]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    norm_num
    linarith
  have hw := ziegler_intended_domain_witness (E := 1) (ν := 1 / 4) (b := 1) (h := 1) (L := 1)
    (Mab := 1 / 12) one_pos (by norm_num) one_pos one_pos one_pos (by norm_num) hrot
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩

/-- Curve-level shared-carrier counterexample for `\label{eq92}` (line 2793): on
`S = SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1` and `[0, 1]`, the smooth straight-sheared
beam `(xs(ξ) = (√2 / 4) ξ, zs(ξ) = -(√2 / 4) ξ, φ(ξ) = π / 4 + 3 / 4)` under `Z_ab = -√2 / 2` and
balancing distributed moment `m = 1 / 4` satisfies `ZieglerIntEquilibrium`,
`ZieglerTrueShearDiffEquilibrium`, and `ZieglerLeftEndBC`, and satisfies
`zieglerShearResidual S (φ ξ) 0 Z_ab (shearAngleOn 1 xs zs φ ξ) = 0` while refuting
`zieglerShearResidualPrintedEq92 S (φ ξ) 0 Z_ab (shearAngleOn 1 xs zs φ ξ) = 0` at every
`ξ ∈ [0, 1]`. -/
theorem counterexample_printedEq92_zieglerIntEquilibrium :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    let Zab : ℝ := -(S.axial * sqrt 2) / 2
    let vx : ℝ := sqrt 2 / 4
    let xs : ℝ → ℝ := fun ξ ↦ vx * ξ
    let zs : ℝ → ℝ := fun ξ ↦ -vx * ξ
    let φ : ℝ → ℝ := fun _ ↦ Real.pi / 4 + (3 : ℝ) / 4
    let m : ℝ → ℝ := fun _ ↦ -Zab * vx
    let Nt := zieglerNormalForceOn S 1 xs zs
    let Qs := zieglerTrueShearForceOn S 1 xs zs φ
    let M := zieglerMomentOn S 1 φ
    S.IsPositive ∧
      ZieglerIntEquilibrium 0 Zab 0 1 (fun _ ↦ 0) (fun _ ↦ 0) m xs zs φ Nt Qs M ∧
      ZieglerTrueShearDiffEquilibrium 1 (fun _ ↦ 0) (fun _ ↦ 0) m xs zs φ Nt Qs M ∧
      ZieglerLeftEndBC 0 Zab 0 1 xs zs φ Nt Qs M ∧
      ∀ ξ ∈ Icc (0 : ℝ) 1,
        shearAngleOn 1 xs zs φ ξ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        zieglerShearResidual S (φ ξ) 0 Zab (shearAngleOn 1 xs zs φ ξ) = 0 ∧
        zieglerShearResidualPrintedEq92 S (φ ξ) 0 Zab (shearAngleOn 1 xs zs φ ξ) ≠ 0 := by
  intro S Zab vx xs zs φ m Nt Qs M
  obtain ⟨hS, hχ_mem, hres0, hres_ne⟩ := zieglerShearResidual_ne_printedEq92
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hSval : S.axial = 1 ∧ S.shear = 1 / 3 ∧ S.bending = 1 / 12 := by
    dsimp only [S]
    simp only [SectionStiffness.isotropicRectangular_axial,
      SectionStiffness.isotropicRectangular_shear, SectionStiffness.isotropicRectangular_bending]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hs2 : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hvx_pos : 0 < vx := by dsimp only [vx]; positivity
  have hdxs (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : derivWithin xs (Icc 0 1) ξ = vx :=
    (((hasDerivWithinAt_id ξ (Icc 0 1)).const_mul vx).congr_deriv (mul_one vx)).derivWithin
      (hud ξ hξ)
  have hdzs (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : derivWithin zs (Icc 0 1) ξ = -vx :=
    (((hasDerivWithinAt_id ξ (Icc 0 1)).const_mul (-vx)).congr_deriv (mul_one _)).derivWithin
      (hud ξ hξ)
  have hdφ (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : derivWithin φ (Icc 0 1) ξ = 0 :=
    (hasDerivWithinAt_const ξ (Icc 0 1) _).derivWithin (hud ξ hξ)
  have hlam (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : centerlineStretchOn 1 xs zs ξ = 1 / 2 := by
    rw [centerlineStretchOn_def, hdxs ξ hξ, hdzs ξ hξ, centerlineStretch_def,
      show vx ^ 2 + (-vx) ^ 2 = (1 / 2 : ℝ) ^ 2 by dsimp only [vx]; ring_nf; rw [hs2]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hχ (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : shearAngleOn 1 xs zs φ ξ = (3 : ℝ) / 4 := by
    rw [shearAngleOn_def, hdxs ξ hξ, hdzs ξ hξ, shearAngle_def, neg_div, div_self hvx_pos.ne',
      Real.arctan_neg, Real.arctan_one]
    dsimp only [φ]
    ring
  have hNt (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : Nt ξ = -1 / 2 := by
    dsimp only [Nt]
    rw [zieglerNormalForceOn_def, zieglerSecNormal_def, biotStrainOn_def, biotStrain_def,
      ← centerlineStretchOn_def, hlam ξ hξ, hSval.1]
    norm_num
  have hQs (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : Qs ξ = 1 / 2 := by
    dsimp only [Qs]
    rw [zieglerTrueShearForceOn_def, zieglerTrueShearForce_def, hχ ξ hξ, hlam ξ hξ, hSval.2.1]
    norm_num
  have hM (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) : M ξ = 0 := by
    dsimp only [M]
    rw [zieglerMomentOn_def, curvatureOn_def, hdφ ξ hξ, secMoment_def, mul_zero]
  have hint : ZieglerIntEquilibrium 0 Zab 0 1 (fun _ ↦ 0) (fun _ ↦ 0) m xs zs φ Nt Qs M := by
    rw [ZieglerIntEquilibrium_def]
    intro ξ hξ
    have hdiff : φ ξ - shearAngleOn 1 xs zs φ ξ = Real.pi / 4 := by
      rw [hχ ξ hξ]; dsimp only [φ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hNt ξ hξ, zieglerIntNormal_def, loadResultant_zero_fn, hdiff, Real.sin_pi_div_four]
      dsimp only [Zab]; rw [hSval.1]; ring_nf; rw [hs2]; norm_num
    · rw [hQs ξ hξ, zieglerIntTrueShear_def, loadResultant_zero_fn, hdiff, Real.cos_pi_div_four]
      dsimp only [Zab]; rw [hSval.1]; ring_nf; rw [hs2]; norm_num
    · rw [hM ξ hξ, intBendingMoment_def, distMomentResultant_pure_moment, loadResultant_const]
      dsimp only [xs, zs, m]; ring
  have hxs2 : ContDiffOn ℝ 2 xs (Icc 0 1) := contDiffOn_const.mul contDiffOn_id
  have hzs2 : ContDiffOn ℝ 2 zs (Icc 0 1) := contDiffOn_const.mul contDiffOn_id
  have hNt1 : ContDiffOn ℝ 1 Nt (Icc 0 1) := contDiffOn_const.congr fun ξ hξ ↦ hNt ξ hξ
  have hQs1 : ContDiffOn ℝ 1 Qs (Icc 0 1) := contDiffOn_const.congr fun ξ hξ ↦ hQs ξ hξ
  have hM1 : ContDiffOn ℝ 1 M (Icc 0 1) := contDiffOn_const.congr fun ξ hξ ↦ hM ξ hξ
  have hdbc := (zieglerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium 0 Zab 0 zero_lt_one
    continuousOn_const continuousOn_const continuousOn_const hxs2 hzs2 contDiffOn_const
    hNt1 hQs1 hM1 (fun ξ hξ ↦ by rw [hdxs ξ hξ]; exact hvx_pos)).mpr hint
  refine ⟨hS, hint, hdbc.1, hdbc.2, fun ξ hξ ↦ ?_⟩
  rw [hχ ξ hξ]
  exact ⟨hχ_mem, hres0, hres_ne⟩

end Papers.arxiv_2410_04915
