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

public import Papers.arxiv_2410_04915.ZieglerJacobian
public import Papers.arxiv_2410_04915.ReissnerBuckling

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Ziegler-Engesser Column Bifurcation and Compressive Buckling Analysis

Analytical bifurcation and compressive buckling theory of axially loaded planar Ziegler columns
under standard Lean axioms for Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara
Bonvissuto, *Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v3`, Section 5.1, Table 5, and Appendix C.3).

## Main declarations (`namespace Papers.arxiv_2410_04915`)

* **Fundamental uniform axial solution in the Ziegler model**:
  `zieglerShearResidual_fundamental_eq_zero_iff`, `zieglerImplicitShearAngle_fundamental`,
  `zieglerClampedFreeBC_of_rightEndBC`, `fundamental_zieglerEquilibrium`,
  `fundamental_zieglerFirstOrderODE`.
* **Linearized Ziegler perturbation system, second-order ODE, and tensile exclusion**:
  `ZieglerLinearizedODE`, `zieglerLinearizedODE_of_intEquilibrium_curve`,
  `zieglerLinearizedODE_of_firstOrderODE_curve`, `zieglerSecondOrderODE_of_linearized`,
  `zieglerSecondOrderODE_hyperbolic_iff`, `zieglerHyperbolic_trivial_of_bcs`,
  `zieglerZeroLoad_trivial_of_bcs`, `zieglerNoTensileBifurcation`.
* **Oscillatory compressive modes**:
  `zieglerWavenumber`, `zieglerSecondOrderODE_oscillatory_iff`,
  `zieglerClampedFree_nontrivial_iff`, `zieglerSimplySupported_nontrivial_iff`,
  `zieglerClampedClamped_nontrivial_iff`, `zieglerClampedClamped_no_secondary_root`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open MeasureTheory Set Filter Topology
open Real (cos sin tan exp sqrt arctan)

local notation:max "I0" => Icc (0 : ℝ)
local notation:max "∂[" L "](" f ")" => derivWithin f (Icc (0 : ℝ) L)

private lemma z_c2_to_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {g : E → ℝ} (h : ContDiffOn ℝ 2 g s) : ContDiffOn ℝ 1 g s := h.of_le (by norm_num)

private lemma z_eq_const_on_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hd : ∀ ξ ∈ I0 L, HasDerivWithinAt f 0 (I0 L) ξ) {ξ : ℝ} (hξ : ξ ∈ I0 L) : f ξ = f 0 :=
  sub_eq_zero.mp <| reissnerLinearized_δxs_eq_zero hL
    (fun s hs ↦ ((hd s hs).sub_const (f 0)).differentiableWithinAt)
    (fun s hs ↦ ((hd s hs).sub_const (f 0)).derivWithin (uniqueDiffOn_Icc hL s hs))
    (sub_self (f 0)) ξ hξ

private lemma z_hasDerivAt_derivWithin_Icc {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ I0 L)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ I0 L)) :
    HasDerivAt (fun t ↦ ∂[L](u t) ξ) (∂[L](fun s ↦ deriv (fun t ↦ u t s) 0) ξ) 0 := by
  have hclos : ξ ∈ closure (interior (I0 L)) := by rwa [interior_Icc, closure_Ioo hL.ne]
  have hcw : ContDiffWithinAt ℝ (minSmoothness ℝ 2) (Function.uncurry u)
      (Set.univ ×ˢ I0 L) (0, ξ) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using hu (0, ξ) ⟨Set.mem_univ 0, hξ⟩
  have hslice := (TauCeti.hasDerivAt_fderivWithin_slice hcw (uniqueDiffOn_Icc hL) hclos
    hξ).clm_apply (hasDerivAt_const 0 (1 : ℝ))
  rw [hasDerivAt_iff_tendsto] at hslice ⊢
  simpa only [derivWithin, Function.uncurry_apply_pair, map_zero, add_zero] using hslice

/-! ### Fundamental uniform axial solution in the Ziegler model -/

/-- Along the straight axial state `(φ, P_1, P_2) = (0, P, 0)` with `P < EA` and `P ≤ GA_s`,
`χ = 0` is the unique root of `zieglerShearResidual S 0 P 0` on `(-π/2, π/2)`. -/
theorem zieglerShearResidual_fundamental_eq_zero_iff {S : SectionStiffness} (hS : S.IsPositive)
    {P χ : ℝ} (hP_ax : P < S.axial) (hP_sh : P ≤ S.shear)
    (hχ : χ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    zieglerShearResidual S 0 P 0 χ = 0 ↔ χ = 0 := by
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hpos_on {c : ℝ} (hc0 : 0 < c) (hc_hi : c < Real.pi / 2) :
      0 < zieglerShearResidual S 0 P 0 c := by
    have hcos_pos : 0 < cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hc_hi⟩
    have hcos_le : cos c ≤ 1 := Real.cos_le_one c
    have hsin_pos : 0 < sin c := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith [Real.pi_pos])
    have hsin_lt : sin c < c := Real.sin_lt hc0
    rw [zieglerShearResidual_def]; simp only [zero_sub, zero_mul, neg_zero, sub_zero, add_zero,
      Real.cos_neg, Real.sin_neg, mul_neg]
    rcases le_or_gt P 0 with hP0 | hP0
    · have h1 : 0 ≤ -P * cos c / S.axial := div_nonneg (by nlinarith) hEA.le
      have h2 : 0 ≤ (-P) * (1 + -P * cos c / S.axial) * sin c :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hsin_pos.le
      linarith [mul_pos hGA hc0, show (1 - P * cos c / S.axial) * -(P * sin c) =
        (-P) * (1 + -P * cos c / S.axial) * sin c by ring]
    · have hlam_lt : 1 - P * cos c / S.axial < 1 := by linarith [div_pos (mul_pos hP0 hcos_pos) hEA]
      have hlam_pos : 0 < 1 - P * cos c / S.axial :=
        sub_pos.mpr ((div_lt_one hEA).mpr (by nlinarith))
      have hprod_lt : (1 - P * cos c / S.axial) * (P * sin c) < S.shear * c := by
        calc (1 - P * cos c / S.axial) * (P * sin c)
            < 1 * (P * sin c) := mul_lt_mul_of_pos_right hlam_lt (mul_pos hP0 hsin_pos)
          _ < S.shear * c := by nlinarith
      linarith
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, zieglerShearResidual_def]⟩
  rcases lt_trichotomy χ 0 with hlt | heq | hgt
  · have hodd : zieglerShearResidual S 0 P 0 (-χ) = -zieglerShearResidual S 0 P 0 χ := by
      simp only [zieglerShearResidual_def, zero_sub, neg_neg, zero_mul, sub_zero,
        add_zero, Real.cos_neg, Real.sin_neg]; ring
    linarith [hpos_on (neg_pos.mpr hlt) (by linarith [hχ.1]), hodd]
  · exact heq
  · linarith [hpos_on hgt hχ.2]

private lemma z_axial_ball_bnd {S : SectionStiffness} (hS : S.IsPositive) {P : ℝ}
    (hball : |P| + P ^ 2 / S.axial < S.shear) :
    sqrt (P ^ 2 + 0 ^ 2) + (P ^ 2 + 0 ^ 2) / S.axial < S.shear ∧
      sqrt (P ^ 2 + 0 ^ 2) * (1 + sqrt (P ^ 2 + 0 ^ 2) / S.axial) <
        S.shear * (Real.pi / 2) := by
  have hGA := S.shear_pos hS; have hpi : 3 < Real.pi := Real.pi_gt_three
  have h0 : P ^ 2 + (0 : ℝ) ^ 2 = P ^ 2 := by ring
  rw [h0, Real.sqrt_sq_eq_abs]
  refine ⟨hball, ?_⟩
  have hexp : |P| * (1 + |P| / S.axial) = |P| + P ^ 2 / S.axial := by
    calc |P| * (1 + |P| / S.axial) = |P| + |P| ^ 2 / S.axial := by ring
      _ = |P| + P ^ 2 / S.axial := by rw [sq_abs]
  rw [hexp]; nlinarith

/-- On the unique-solvability load ball `|P| + P^2 / EA < GA_s`, the implicit shear angle at
`(0, P, 0)` vanishes: `zieglerImplicitShearAngle S 0 P 0 = 0`. -/
theorem zieglerImplicitShearAngle_fundamental {S : SectionStiffness} (hS : S.IsPositive)
    {P : ℝ} (hball : |P| + P ^ 2 / S.axial < S.shear) :
    zieglerImplicitShearAngle S 0 P 0 = 0 := by
  obtain ⟨hF', hBnd⟩ := z_axial_ball_bnd hS hball
  exact (zieglerImplicitShearAngle_eq_iff hS 0 P 0 hF' hBnd
    ⟨neg_lt_zero.mpr (half_pos Real.pi_pos), half_pos Real.pi_pos⟩).mpr
    (by simp [zieglerShearResidual_def])

/-- Global equilibrium transformation of right-end Ziegler static conditions
`X_ba = -P, Z_ba = 0, M_ba = 0` into `ClampedFreeBC` under zero distributed loads. -/
theorem zieglerClampedFreeBC_of_rightEndBC {L P Xab Zab Mab : ℝ} {xs zs φ Nt Qs M : ℝ → ℝ}
    (hL : 0 ≤ L) (hx0 : xs 0 = 0) (hz0 : zs 0 = 0) (hφ0 : φ 0 = 0)
    (hint : ZieglerIntEquilibrium Xab Zab Mab L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      xs zs φ Nt Qs M) (hright : ZieglerRightEndBC (-P) 0 0 L xs zs φ Nt Qs M) :
    ClampedFreeBC L P Xab Zab Mab xs zs φ := by
  rw [ZieglerIntEquilibrium_def] at hint; rw [ZieglerRightEndBC_def] at hright
  obtain ⟨hNL, hQL, hML⟩ := hint L ⟨hL, le_rfl⟩; obtain ⟨hr1, hr2, hr3⟩ := hright
  set θL := φ L - shearAngleOn L xs zs φ L
  have hFx := zieglerIntNormal_cos_add_trueShear_sin Xab Zab 0 0 (φ L) (shearAngleOn L xs zs φ L)
  have hFz := neg_zieglerIntNormal_sin_add_trueShear_cos Xab Zab 0 0 (φ L)
    (shearAngleOn L xs zs φ L)
  simp only [loadResultant_zero_fn, distMomentResultant_zero_loads, intBendingMoment_def,
    add_zero, hx0, hz0, sub_zero] at hNL hQL hML hFx hFz
  rw [hNL, hQL] at hr1 hr2
  have hX : Xab = P := by linarith
  have hZ : Zab = 0 := by linarith
  rw [hX, hZ] at hML; rw [ClampedFreeBC_def]; exact ⟨hx0, hX, hz0, hφ0, hZ, by linarith⟩

/-- For all `S.IsPositive`, `0 < L`, and `P < EA` (covering all tensile loads `P ≤ 0` and all
physical compressive loads `0 < P < EA`), the fundamental uniform axial solution satisfies
integrated and differential Ziegler equilibrium, end static conditions, and all three support
boundary conditions. -/
theorem fundamental_zieglerEquilibrium {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hP : P < S.axial) :
    let xs := fundamentalXs S P; let zs := fundamentalZs; let φ := fundamentalPhi
    let z0 : ℝ → ℝ := fun _ ↦ 0
    let Nt := zieglerNormalForceOn S L xs zs
    let Qt := zieglerShearConjForceOn S L xs zs φ
    let Qs := zieglerTrueShearForceOn S L xs zs φ
    let M := zieglerMomentOn S L φ
    ZieglerIntEquilibrium P 0 0 L z0 z0 z0 xs zs φ Nt Qs M ∧
      ZieglerTrueShearDiffEquilibrium L z0 z0 z0 xs zs φ Nt Qs M ∧
      ZieglerDiffEquilibrium L z0 z0 z0 xs zs φ Nt Qt M ∧
      ZieglerLeftEndBC P 0 0 L xs zs φ Nt Qs M ∧
      ZieglerRightEndBC (-P) 0 0 L xs zs φ Nt Qs M ∧
      ClampedFreeBC L P P 0 0 xs zs φ ∧ SimplySupportedBC L P P 0 0 xs zs ∧
      ClampedClampedBC L P P xs zs φ := by
  intro xs zs φ z0 Nt Qt Qs M; have hud := uniqueDiffOn_Icc hL
  have hEA := S.axial_pos hS
  have hlam0 : 0 < 1 - P / S.axial := sub_pos.mpr ((div_lt_one hEA).mpr hP)
  have hdx (ξ) (hξ : ξ ∈ I0 L) : HasDerivWithinAt xs (1 - P / S.axial) (I0 L) ξ := by
    dsimp only [xs]; rw [fundamentalXs_def]
    exact ((hasDerivWithinAt_id ξ (I0 L)).const_mul (1 - P / S.axial)).congr_deriv (mul_one _)
  have hdz (ξ) (_ : ξ ∈ I0 L) : HasDerivWithinAt zs 0 (I0 L) ξ := by
    dsimp only [zs]; rw [fundamentalZs_def]; exact hasDerivWithinAt_const ξ (I0 L) 0
  have hdφ (ξ) (_ : ξ ∈ I0 L) : HasDerivWithinAt φ 0 (I0 L) ξ := by
    dsimp only [φ]; rw [fundamentalPhi_def]; exact hasDerivWithinAt_const ξ (I0 L) 0
  have hvx (ξ) (hξ : ξ ∈ I0 L) : 0 < ∂[L](xs) ξ := by
    rw [(hdx ξ hξ).derivWithin (hud ξ hξ)]; exact hlam0
  have hχ0 (ξ) (hξ : ξ ∈ I0 L) : shearAngleOn L xs zs φ ξ = 0 := by
    rw [shearAngleOn_of_hasDerivWithinAt hL hξ (hdx ξ hξ) (hdz ξ hξ), shearAngle_vz_zero]; simp [φ]
  have hNt_val (ξ) (hξ : ξ ∈ I0 L) : Nt ξ = -P := by
    dsimp only [Nt]; rw [zieglerNormalForceOn_def, zieglerSecNormal_def,
      biotStrainOn_of_hasDerivWithinAt hL hξ (hdx ξ hξ) (hdz ξ hξ), biotStrain_def,
      centerlineStretch_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hlam0.le]
    field_simp [hEA.ne']; ring
  have hQs_val (ξ) (hξ : ξ ∈ I0 L) : Qs ξ = 0 := by
    dsimp only [Qs]; rw [zieglerTrueShearForceOn_def, hχ0 ξ hξ, zieglerTrueShearForce_zero_left]
  have hM_val (ξ) (hξ : ξ ∈ I0 L) : M ξ = 0 := by
    dsimp only [M]; rw [zieglerMomentOn_def, curvatureOn_of_hasDerivWithinAt hL hξ (hdφ ξ hξ),
      secMoment_zero]
  have hint : ZieglerIntEquilibrium P 0 0 L z0 z0 z0 xs zs φ Nt Qs M := by
    rw [ZieglerIntEquilibrium_def]; intro ξ hξ
    rw [hNt_val ξ hξ, hQs_val ξ hξ, hM_val ξ hξ, hχ0 ξ hξ]
    simp [z0, xs, zs, φ, zieglerIntNormal_def, zieglerIntTrueShear_def, intBendingMoment_def]
  have hx2 : ContDiffOn ℝ 2 xs (I0 L) := by
    dsimp only [xs]; rw [fundamentalXs_def]; exact contDiffOn_const.mul contDiffOn_id
  have hz2 : ContDiffOn ℝ 2 zs (I0 L) := by
    dsimp only [zs]; rw [fundamentalZs_def]; exact contDiffOn_const
  have hφ2 : ContDiffOn ℝ 2 φ (I0 L) := by
    dsimp only [φ]; rw [fundamentalPhi_def]; exact contDiffOn_const
  obtain ⟨hNt1, _, hQs1, hM1⟩ := contDiffOn_zieglerForces S hL hx2 hz2 hφ2 hvx
  obtain ⟨hts, hleft⟩ := (zieglerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium P 0 0 hL
    continuousOn_const continuousOn_const continuousOn_const hx2 hz2 (z_c2_to_c1 hφ2)
    hNt1 hQs1 hM1 hvx).mpr hint
  have hdiff : ZieglerDiffEquilibrium L z0 z0 z0 xs zs φ Nt Qt M :=
    (zieglerDiffEquilibrium_iff_trueShear S hvx).mpr hts
  have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  have hright : ZieglerRightEndBC (-P) 0 0 L xs zs φ Nt Qs M := by
    rw [ZieglerRightEndBC_def, hNt_val L hL_m, hQs_val L hL_m, hM_val L hL_m, hχ0 L hL_m]
    simp [φ]
  exact ⟨hint, hts, hdiff, hleft, hright, by simp [ClampedFreeBC_def, xs, zs, φ],
    by simp [SimplySupportedBC_def, xs, zs], by simp [ClampedClampedBC_def, xs, zs, φ]⟩

/-- When `S.IsPositive`, `0 < L`, and `|P| + P^2 / EA < GA_s`, the fundamental uniform axial
solution satisfies `ZieglerFirstOrderODE`. -/
theorem fundamental_zieglerFirstOrderODE {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hball : |P| + P ^ 2 / S.axial < S.shear) :
    ZieglerFirstOrderODE S P 0 0 L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fundamentalXs S P) fundamentalZs fundamentalPhi := by
  have hud := uniqueDiffOn_Icc hL; rw [ZieglerFirstOrderODE_def]; intro ξ hξ
  have hdx : ∂[L](fundamentalXs S P) ξ = 1 - P / S.axial := by
    rw [fundamentalXs_def]
    exact (((hasDerivWithinAt_id ξ (I0 L)).const_mul (1 - P / S.axial)).congr_deriv
      (mul_one _)).derivWithin (hud ξ hξ)
  have hdz : ∂[L](fundamentalZs) ξ = 0 := by
    rw [fundamentalZs_def]; exact (hasDerivWithinAt_const ξ (I0 L) 0).derivWithin (hud ξ hξ)
  have hdφ : ∂[L](fundamentalPhi) ξ = 0 := by
    rw [fundamentalPhi_def]; exact (hasDerivWithinAt_const ξ (I0 L) 0).derivWithin (hud ξ hξ)
  have hχ0 := zieglerImplicitShearAngle_fundamental hS hball
  simp only [hdx, hdz, hdφ, fundamentalXs_apply, fundamentalZs_apply, fundamentalPhi_apply,
    loadResultant_zero_fn, distMomentResultant_zero_loads, add_zero, zieglerCphi_def,
    zieglerSphi_def, hχ0, sub_self, Real.cos_zero, Real.sin_zero]
  exact ⟨by ring, by ring, by ring⟩

/-! ### Linearized Ziegler perturbation system and second-order ODE reduction -/

/-- Linearized first-order Ziegler perturbation equations around the fundamental axial solution
(Appendix C.3, lines 3564–3566). -/
def ZieglerLinearizedODE (S : SectionStiffness) (L P δZab δMab : ℝ)
    (δxs δzs δφ : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L,
    derivWithin δxs (Icc 0 L) ξ = 0 ∧
    derivWithin δzs (Icc 0 L) ξ =
      (1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
        ((1 - P / S.axial) * P - S.shear) ∧
    derivWithin δφ (Icc 0 L) ξ =
      (P * δzs ξ - δMab - δZab * (1 - P / S.axial) * ξ) / S.bending
theorem ZieglerLinearizedODE_def (S L P δZab δMab δxs δzs δφ) :
    ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ = ∀ ξ ∈ Icc 0 L,
      derivWithin δxs (Icc 0 L) ξ = 0 ∧
      derivWithin δzs (Icc 0 L) ξ =
        (1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
          ((1 - P / S.axial) * P - S.shear) ∧
      derivWithin δφ (Icc 0 L) ξ =
        (P * δzs ξ - δMab - δZab * (1 - P / S.axial) * ξ) / S.bending := by rfl

/-- Differentiating any `C^2` 1-parameter family `(xs_t, zs_t, φ_t)` of nonlinear
`ZieglerIntEquilibrium` solutions at `t = 0` around `(fundamentalXs S P, 0, 0)` yields
`ZieglerLinearizedODE` for all `P < EA` with `(1 - P / EA) P ≠ GA_s` (zero load-ball restriction).
-/
theorem zieglerLinearizedODE_of_intEquilibrium_curve {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab δMab : ℝ} (hL : 0 < L) (hP : P < S.axial)
    (hden : (1 - P / S.axial) * P ≠ S.shear)
    {xsF zsF φF : ℝ → ℝ → ℝ} {ZabF MabF : ℝ → ℝ}
    (hxC : ContDiffOn ℝ 2 (Function.uncurry xsF) (Set.univ ×ˢ Icc 0 L))
    (hzC : ContDiffOn ℝ 2 (Function.uncurry zsF) (Set.univ ×ˢ Icc 0 L))
    (hφC : ContDiffOn ℝ 2 (Function.uncurry φF) (Set.univ ×ˢ Icc 0 L))
    (h0 : ∀ ξ ∈ Icc 0 L, xsF 0 ξ = fundamentalXs S P ξ ∧ zsF 0 ξ = 0 ∧ φF 0 ξ = 0)
    (hZ0 : ZabF 0 = 0) (hdZ : HasDerivAt ZabF δZab 0) (hdM : HasDerivAt MabF δMab 0)
    (hdz0 : deriv (fun t ↦ zsF t 0) 0 = 0)
    (hsol : ∀ᶠ t in 𝓝 0, ZieglerIntEquilibrium P (ZabF t) (MabF t) L
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (xsF t) (zsF t) (φF t)
      (zieglerNormalForceOn S L (xsF t) (zsF t))
      (zieglerTrueShearForceOn S L (xsF t) (zsF t) (φF t))
      (zieglerMomentOn S L (φF t))) :
    let δxs := fun ξ ↦ deriv (fun t ↦ xsF t ξ) 0
    let δzs := fun ξ ↦ deriv (fun t ↦ zsF t ξ) 0
    let δφ := fun ξ ↦ deriv (fun t ↦ φF t ξ) 0
    ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ := by
  intro δxs δzs δφ ξ hξ; have hud := uniqueDiffOn_Icc hL
  have hmem0 : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hEA := S.axial_pos hS; have hEI0 := S.bending_ne_zero hS
  set lam0 := 1 - P / S.axial
  have hlam0 : 0 < lam0 := sub_pos.mpr ((div_lt_one hEA).mpr hP)
  have hD0 : lam0 * P - S.shear ≠ 0 := sub_ne_zero.mpr hden
  have hpar {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ I0 L))
      {s : ℝ} (hs : s ∈ I0 L) : HasDerivAt (fun t ↦ u t s) (deriv (fun t ↦ u t s) 0) 0 := by
    have h1 : ContDiffOn ℝ 1 (fun t ↦ u t s) Set.univ :=
      (z_c2_to_c1 hu).comp (contDiffOn_id.prodMk contDiffOn_const) fun t _ ↦ ⟨Set.mem_univ t, hs⟩
    exact ((contDiffOn_univ.mp h1).differentiable (by simp) 0).hasDerivAt
  have hvx0 : ∂[L](xsF 0) ξ = lam0 := by
    have hd : HasDerivWithinAt (xsF 0) lam0 (I0 L) ξ :=
      (((hasDerivWithinAt_id ξ (I0 L)).const_mul lam0).congr_deriv (mul_one _)).congr
        (fun s hs ↦ by rw [(h0 s hs).1, fundamentalXs_apply]; rfl)
        (by rw [(h0 ξ hξ).1, fundamentalXs_apply]; rfl)
    exact hd.derivWithin (hud ξ hξ)
  have hvz0 : ∂[L](zsF 0) ξ = 0 :=
    ((hasDerivWithinAt_const ξ (I0 L) (0 : ℝ)).congr
      (fun s hs ↦ (h0 s hs).2.1) (h0 ξ hξ).2.1).derivWithin (hud ξ hξ)
  have hd_vx := z_hasDerivAt_derivWithin_Icc hL hξ hxC
  have hd_vz := z_hasDerivAt_derivWithin_Icc hL hξ hzC
  have hd_κ := z_hasDerivAt_derivWithin_Icc hL hξ hφC
  have hd_φ : HasDerivAt (fun t ↦ φF t ξ) (δφ ξ) 0 := hpar hφC hξ
  obtain ⟨hx_base, _, hφ_base⟩ := h0 ξ hξ; obtain ⟨hx0_base, _, _⟩ := h0 0 hmem0
  have hd_lam : HasDerivAt (fun t ↦ centerlineStretchOn L (xsF t) (zsF t) ξ) (∂[L](δxs) ξ) 0 := by
    have hsq := (hd_vx.fun_pow 2).fun_add (hd_vz.fun_pow 2)
    have hpos : ∂[L](xsF 0) ξ ^ 2 + ∂[L](zsF 0) ξ ^ 2 ≠ 0 := by
      rw [hvx0, hvz0]; positivity
    refine (hsq.sqrt hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        dsimp only; rw [centerlineStretchOn_def, centerlineStretch_def])
      |>.congr_deriv ?_
    rw [hvx0, hvz0]; simp only [Nat.add_one_sub_one, pow_one, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_sq hlam0.le]
    field_simp [hlam0.ne']; ring
  have hlam_base : centerlineStretchOn L (xsF 0) (zsF 0) ξ = lam0 := by
    rw [centerlineStretchOn_def, centerlineStretch_def, hvx0, hvz0, zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq hlam0.le]
  have hd_χ : HasDerivAt (fun t ↦ shearAngleOn L (xsF t) (zsF t) (φF t) ξ)
      (δφ ξ + ∂[L](δzs) ξ / lam0) 0 := by
    have hdiv := hd_vz.fun_div hd_vx (by rw [hvx0]; exact hlam0.ne')
    refine (hd_φ.fun_add hdiv.arctan).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only; rw [shearAngleOn_def, shearAngle_def])
      |>.congr_deriv ?_
    rw [hvx0, hvz0]; field_simp [hlam0.ne']; ring
  have hχ_base : shearAngleOn L (xsF 0) (zsF 0) (φF 0) ξ = 0 := by
    rw [shearAngleOn_def, shearAngle_def, hφ_base, hvx0, hvz0, zero_div, Real.arctan_zero,
      add_zero]
  have hd_θ : HasDerivAt (fun t ↦ φF t ξ - shearAngleOn L (xsF t) (zsF t) (φF t) ξ)
      (-(∂[L](δzs) ξ / lam0)) 0 := (hd_φ.fun_sub hd_χ).congr_deriv (by ring)
  have hθ_base : φF 0 ξ - shearAngleOn L (xsF 0) (zsF 0) (φF 0) ξ = 0 := by
    rw [hφ_base, hχ_base, sub_self]
  have hcos := hd_θ.cos; have hsin := hd_θ.sin
  have hd_Nt_lhs : HasDerivAt (fun t ↦ zieglerNormalForceOn S L (xsF t) (zsF t) ξ)
      (S.axial * ∂[L](δxs) ξ) 0 :=
    ((hd_lam.sub_const 1).const_mul S.axial).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [zieglerNormalForceOn_def, zieglerSecNormal_def, biotStrainOn_def, biotStrain_def,
        centerlineStretchOn_def])
  have hd_Nt_rhs : HasDerivAt (fun t ↦ zieglerIntNormal P (ZabF t) 0 0 (φF t ξ)
      (shearAngleOn L (xsF t) (zsF t) (φF t) ξ)) 0 0 :=
    (((hcos.const_mul (-P)).fun_add (hdZ.mul hsin)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [zieglerIntNormal_def]; simp)).congr_deriv
      (by simp [hθ_base, hZ0])
  have hd_Qs_lhs : HasDerivAt (fun t ↦ zieglerTrueShearForceOn S L (xsF t) (zsF t) (φF t) ξ)
      (S.shear * (δφ ξ + ∂[L](δzs) ξ / lam0) / lam0) 0 :=
    (((hd_χ.const_mul S.shear).fun_div hd_lam (by rw [hlam_base]; exact hlam0.ne')
      ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only; rw [zieglerTrueShearForceOn_def, zieglerTrueShearForce_def])).congr_deriv
      (by rw [hχ_base, hlam_base]; field_simp [hlam0.ne']; ring)
  have hd_Qs_rhs : HasDerivAt (fun t ↦ zieglerIntTrueShear P (ZabF t) 0 0 (φF t ξ)
      (shearAngleOn L (xsF t) (zsF t) (φF t) ξ)) (P * (∂[L](δzs) ξ / lam0) - δZab) 0 :=
    (((hsin.const_mul (-P)).fun_sub (hdZ.mul hcos)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [zieglerIntTrueShear_def]; simp)).congr_deriv
      (by simp [hθ_base, hZ0])
  have hd_M_lhs : HasDerivAt (fun t ↦ zieglerMomentOn S L (φF t) ξ)
      (S.bending * ∂[L](δφ) ξ) 0 :=
    (hd_κ.const_mul S.bending).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only; rw [zieglerMomentOn_def, secMoment_def, curvatureOn_def])
  have hd_M_rhs : HasDerivAt (fun t ↦ -MabF t + P * (zsF t ξ - zsF t 0) -
      ZabF t * (xsF t ξ - xsF t 0)) (P * δzs ξ - δMab - δZab * lam0 * ξ) 0 :=
    (((hdM.neg.fun_add (((hpar hzC hξ).fun_sub (hpar hzC hmem0)).const_mul P)).fun_sub
      (hdZ.mul ((hpar hxC hξ).fun_sub (hpar hxC hmem0))))).congr_deriv
      (by dsimp only [δzs, lam0]; rw [hZ0, hx_base, hx0_base, fundamentalXs_apply,
        fundamentalXs_apply, hdz0]; ring)
  have hev := hsol.mono fun t ht ↦ (ZieglerIntEquilibrium_def P (ZabF t) (MabF t) L
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (xsF t) (zsF t) (φF t)
    (zieglerNormalForceOn S L (xsF t) (zsF t))
    (zieglerTrueShearForceOn S L (xsF t) (zsF t) (φF t))
    (zieglerMomentOn S L (φF t)) ▸ ht) ξ hξ
  have heq_Nt := hd_Nt_lhs.unique (hd_Nt_rhs.congr_of_eventuallyEq (hev.mono fun _ ht ↦ by
    have h := ht.1; rwa [loadResultant_zero_fn] at h))
  have heq_Qs := hd_Qs_lhs.unique (hd_Qs_rhs.congr_of_eventuallyEq (hev.mono fun _ ht ↦ by
    have h := ht.2.1; rwa [loadResultant_zero_fn] at h))
  have heq_M := hd_M_lhs.unique (hd_M_rhs.congr_of_eventuallyEq (hev.mono fun _ ht ↦ by
    have h := ht.2.2
    rwa [intBendingMoment_def, distMomentResultant_zero_loads, add_zero] at h))
  refine ⟨(mul_eq_zero.mp heq_Nt).resolve_left hEA.ne', ?_, ?_⟩
  · have hlin_z : (lam0 * P - S.shear) * ∂[L](δzs) ξ =
        lam0 * (lam0 * δZab + S.shear * δφ ξ) := by
      have hmul := congrArg (· * lam0 ^ 2) heq_Qs
      have hl : S.shear * (δφ ξ + ∂[L](δzs) ξ / lam0) / lam0 * lam0 ^ 2 =
          S.shear * lam0 * δφ ξ + S.shear * ∂[L](δzs) ξ := by field_simp [hlam0.ne']
      have hr : (P * (∂[L](δzs) ξ / lam0) - δZab) * lam0 ^ 2 =
          lam0 * P * ∂[L](δzs) ξ - lam0 ^ 2 * δZab := by field_simp [hlam0.ne']
      linarith
    rw [eq_div_iff hD0]; linarith
  · rw [eq_div_iff hEI0]; linarith

/-- Differentiating any `C^2` 1-parameter family `(xs_t, zs_t, φ_t)` of nonlinear
`ZieglerFirstOrderODE` solutions at `t = 0` around `(fundamentalXs S P, 0, 0)` on the
unique-solvability load ball `|P| + P^2 / EA < GA_s` (with `(1 - P / EA) P ≠ GA_s`) yields
`ZieglerLinearizedODE`. -/
theorem zieglerLinearizedODE_of_firstOrderODE_curve {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab δMab : ℝ} (hL : 0 < L) (hball : |P| + P ^ 2 / S.axial < S.shear)
    (hden : (1 - P / S.axial) * P ≠ S.shear)
    {xsF zsF φF : ℝ → ℝ → ℝ} {ZabF MabF : ℝ → ℝ}
    (hxC : ContDiffOn ℝ 2 (Function.uncurry xsF) (Set.univ ×ˢ Icc 0 L))
    (hzC : ContDiffOn ℝ 2 (Function.uncurry zsF) (Set.univ ×ˢ Icc 0 L))
    (hφC : ContDiffOn ℝ 2 (Function.uncurry φF) (Set.univ ×ˢ Icc 0 L))
    (h0 : ∀ ξ ∈ Icc 0 L, xsF 0 ξ = fundamentalXs S P ξ ∧ zsF 0 ξ = 0 ∧ φF 0 ξ = 0)
    (hZ0 : ZabF 0 = 0) (hdZ : HasDerivAt ZabF δZab 0) (hdM : HasDerivAt MabF δMab 0)
    (hdz0 : deriv (fun t ↦ zsF t 0) 0 = 0)
    (hsol : ∀ᶠ t in 𝓝 0, ZieglerFirstOrderODE S P (ZabF t) (MabF t) L
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (xsF t) (zsF t) (φF t)) :
    let δxs := fun ξ ↦ deriv (fun t ↦ xsF t ξ) 0
    let δzs := fun ξ ↦ deriv (fun t ↦ zsF t ξ) 0
    let δφ := fun ξ ↦ deriv (fun t ↦ φF t ξ) 0
    ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ := by
  intro δxs δzs δφ ξ hξ; have hmem0 : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hEA0 := S.axial_ne_zero hS; have hEI0 := S.bending_ne_zero hS
  obtain ⟨hF', hBnd⟩ := z_axial_ball_bnd hS hball
  have hχ0 := zieglerImplicitShearAngle_fundamental hS hball
  have hD0 : S.shear - P * (1 - P / S.axial) ≠ 0 := fun h ↦ hden (by linarith)
  have hpar {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ I0 L))
      {s : ℝ} (hs : s ∈ I0 L) : HasDerivAt (fun t ↦ u t s) (deriv (fun t ↦ u t s) 0) 0 := by
    have h1 : ContDiffOn ℝ 1 (fun t ↦ u t s) Set.univ :=
      (z_c2_to_c1 hu).comp (contDiffOn_id.prodMk contDiffOn_const) fun t _ ↦ ⟨Set.mem_univ t, hs⟩
    exact ((contDiffOn_univ.mp h1).differentiable (by simp) 0).hasDerivAt
  obtain ⟨hx_base, _, hφ_base⟩ := h0 ξ hξ; obtain ⟨hx0_base, _, _⟩ := h0 0 hmem0
  have hd_φ : HasDerivAt (fun t ↦ φF t ξ) (δφ ξ) 0 := hpar hφC hξ
  have hd_χ : HasDerivAt (fun t ↦ zieglerImplicitShearAngle S (φF t ξ) P (ZabF t))
      ((-(1 - P / S.axial) * δZab - (1 - P / S.axial) * P * δφ ξ) /
        (S.shear - P * (1 - P / S.axial))) 0 := by
    have hd_raw := hasDerivAt_zieglerImplicitShearAngle hS hd_φ (hasDerivAt_const 0 P) hdZ
      (by simpa [hZ0] using hF') (by simpa [hZ0] using hBnd)
    refine hd_raw.congr_deriv ?_
    rw [hφ_base, hZ0, hχ0, zieglerDChi_def, zieglerMidFDeriv_def, zieglerMidStretch_def,
      zieglerMidFN_def, zieglerMidFQ_def]
    simp only [sub_self, Real.cos_zero, Real.sin_zero]
    have hden_eq : S.shear + (-P * 1 + 0 * 0) * (1 + (-P * 1 + 0 * 0) / S.axial) -
        (-P * 0 - 0 * 1) ^ 2 / S.axial = S.shear - P * (1 - P / S.axial) := by ring
    rw [hden_eq]; congr 1; ring
  have hd_θ : HasDerivAt (fun t ↦ φF t ξ - zieglerImplicitShearAngle S (φF t ξ) P (ZabF t))
      (((1 - P / S.axial) * δZab + S.shear * δφ ξ) / (S.shear - P * (1 - P / S.axial))) 0 :=
    (hd_φ.fun_sub hd_χ).congr_deriv (by rw [sub_div' hD0]; congr 1; ring)
  have hθ0 : φF 0 ξ - zieglerImplicitShearAngle S (φF 0 ξ) P (ZabF 0) = 0 := by
    rw [hφ_base, hZ0, hχ0, sub_self]
  have hc := (hd_θ.cos).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ zieglerCphi_def S (φF t ξ) P (ZabF t))
  have hs := (hd_θ.sin).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ zieglerSphi_def S (φF t ξ) P (ZabF t))
  have hc0 : zieglerCphi S (φF 0 ξ) P (ZabF 0) = 1 := by
    rw [zieglerCphi_def, hθ0, Real.cos_zero]
  have hs0 : zieglerSphi S (φF 0 ξ) P (ZabF 0) = 0 := by
    rw [zieglerSphi_def, hθ0, Real.sin_zero]
  have hd_P1c := (hc.const_mul P).fun_sub (hdZ.fun_mul hs)
  have hvx : HasDerivAt (fun t ↦
      (1 - (P * zieglerCphi S (φF t ξ) P (ZabF t) -
        ZabF t * zieglerSphi S (φF t ξ) P (ZabF t)) / S.axial) *
        zieglerCphi S (φF t ξ) P (ZabF t)) 0 0 :=
    ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hd_P1c.div_const S.axial)).fun_mul hc)).congr_deriv
      (by rw [hθ0, hc0, hs0, hZ0]; simp)
  have hvz : HasDerivAt (fun t ↦
      (-1 + (P * zieglerCphi S (φF t ξ) P (ZabF t) -
        ZabF t * zieglerSphi S (φF t ξ) P (ZabF t)) / S.axial) *
        zieglerSphi S (φF t ξ) P (ZabF t))
      ((1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
        ((1 - P / S.axial) * P - S.shear)) 0 :=
    ((((hasDerivAt_const 0 (-1 : ℝ)).fun_add (hd_P1c.div_const S.axial)).fun_mul hs)).congr_deriv
      (by rw [hθ0, hc0, hs0, hZ0]; simp only [Real.cos_zero, mul_one, mul_zero, zero_add]
          have hD_neg : S.shear - P * (1 - P / S.axial) = -((1 - P / S.axial) * P - S.shear) := by
            ring
          rw [hD_neg]; field_simp [sub_ne_zero.mpr hden, hEA0]; ring)
  have hκ : HasDerivAt (fun t ↦
      (-MabF t + P * (zsF t ξ - zsF t 0) - ZabF t * (xsF t ξ - xsF t 0)) / S.bending)
      ((P * δzs ξ - δMab - δZab * (1 - P / S.axial) * ξ) / S.bending) 0 :=
    (((hdM.neg.fun_add (((hpar hzC hξ).fun_sub (hpar hzC hmem0)).const_mul P)).fun_sub
      (hdZ.fun_mul ((hpar hxC hξ).fun_sub (hpar hxC hmem0)))).div_const S.bending).congr_deriv
      (by dsimp only [δzs]; rw [hZ0, hx_base, hx0_base, fundamentalXs_apply,
        fundamentalXs_apply, hdz0]; ring)
  have hev := hsol.mono fun t ht ↦ (ZieglerFirstOrderODE_def S P (ZabF t) (MabF t) L
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (xsF t) (zsF t) (φF t) ▸ ht) ξ hξ
  exact ⟨(z_hasDerivAt_derivWithin_Icc hL hξ hxC).unique (hvx.congr_of_eventuallyEq
      (hev.mono fun _ ht ↦ by
        have h := ht.1; simpa only [loadResultant_zero_fn, add_zero] using h)),
    (z_hasDerivAt_derivWithin_Icc hL hξ hzC).unique (hvz.congr_of_eventuallyEq
      (hev.mono fun _ ht ↦ by
        have h := ht.2.1; simpa only [loadResultant_zero_fn, add_zero] using h)),
    (z_hasDerivAt_derivWithin_Icc hL hξ hφC).unique (hκ.congr_of_eventuallyEq
      (hev.mono fun _ ht ↦ by
        have h := ht.2.2; simpa only [distMomentResultant_zero_loads, add_zero] using h))⟩

/-- Elimination of `δz_s` from `ZieglerLinearizedODE` yields the second-order ODE
`EI ((1 - P / EA) P - GA_s) δφ'' - (1 - P / EA) P GA_s δφ = (1 - P / EA) GA_s δZ_ab`
on `[0, L]` (Appendix C.3, line 3571). -/
theorem zieglerSecondOrderODE_of_linearized {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab δMab : ℝ} (hL : 0 < L) (hden : (1 - P / S.axial) * P ≠ S.shear)
    {δxs δzs δφ : ℝ → ℝ} (hz : DifferentiableOn ℝ δzs (Icc 0 L))
    (hlin : ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ) :
    ∀ ξ ∈ Icc 0 L,
      S.bending * ((1 - P / S.axial) * P - S.shear) *
          derivWithin (derivWithin δφ (Icc 0 L)) (Icc 0 L) ξ -
        (1 - P / S.axial) * P * S.shear * δφ ξ =
      (1 - P / S.axial) * S.shear * δZab := by
  have hud := uniqueDiffOn_Icc hL; have hEI0 := S.bending_ne_zero hS
  have hD0 : (1 - P / S.axial) * P - S.shear ≠ 0 := sub_ne_zero.mpr hden
  intro ξ hξ
  have hdz_at : HasDerivWithinAt δzs
      ((1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
        ((1 - P / S.axial) * P - S.shear)) (I0 L) ξ := by
    rw [← (hlin ξ hξ).2.1]; exact (hz ξ hξ).hasDerivWithinAt
  have hrhs_at : HasDerivWithinAt
      (fun s ↦ (P * δzs s - δMab - δZab * (1 - P / S.axial) * s) / S.bending)
      ((P * ((1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
        ((1 - P / S.axial) * P - S.shear)) - δZab * (1 - P / S.axial)) / S.bending) (I0 L) ξ :=
    ((((hdz_at.const_mul P).sub_const δMab).fun_sub
      (((hasDerivWithinAt_id ξ (I0 L)).const_mul (δZab * (1 - P / S.axial))).congr_deriv
        (mul_one _))).div_const S.bending)
  rw [(hrhs_at.congr (fun s hs ↦ (hlin s hs).2.2) (hlin ξ hξ).2.2).derivWithin (hud ξ hξ)]
  have hmul : S.bending * ((1 - P / S.axial) * P - S.shear) *
      ((P * ((1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
        ((1 - P / S.axial) * P - S.shear)) - δZab * (1 - P / S.axial)) / S.bending) =
      ((1 - P / S.axial) * P - S.shear) *
        (P * ((1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
          ((1 - P / S.axial) * P - S.shear)) - δZab * (1 - P / S.axial)) := by
    rw [mul_assoc, mul_comm ((1 - P / S.axial) * P - S.shear), ← mul_assoc,
      mul_div_cancel₀ _ hEI0, mul_comm]
  rw [hmul, mul_sub, ← mul_assoc, mul_comm _ P, mul_assoc, mul_div_cancel₀ _ hD0]; ring

/-! ### Non-oscillatory regimes and unconditional absence of tensile bifurcations -/

private lemma z_two_mul_exp_sub_one_lt {x : ℝ} (hx : 0 < x) :
    2 * (exp x - 1) < x * (1 + exp x) := by
  let g (t : ℝ) := t * (1 + exp t) - 2 * (exp t - 1); let g' (t : ℝ) := 1 + (t - 1) * exp t
  have hdg (t : ℝ) : HasDerivAt g (g' t) t :=
    (((hasDerivAt_id' t).mul ((Real.hasDerivAt_exp t).const_add 1)).fun_sub
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul 2)).congr_deriv (by dsimp [g']; ring)
  have hdg' (t : ℝ) : HasDerivAt g' (t * exp t) t :=
    ((((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)).const_add 1).congr_deriv
      (by ring)
  have hm_g' := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s _ ↦ (hdg' s).continuousAt.continuousWithinAt)
    (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hdg' s).deriv]; exact mul_pos hs (Real.exp_pos s))
  have hm_g := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s _ ↦ (hdg s).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hdg s).deriv, ← (by simp [g'] : g' 0 = 0)]
      exact hm_g' (le_rfl : (0 : ℝ) ∈ Ici 0) hs.le hs
  have hpos : 0 < g x := by
    rw [← (by simp [g] : g 0 = 0)]; exact hm_g (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
  dsimp [g] at hpos; linarith

/-- General solution equivalence for the Ziegler second-order ODE in the hyperbolic regime
`(P / EI) (1 - P / EA) / (1 - (1 - P / EA) P / GA_s) < 0`:
`δφ(ξ) = -δZ_ab / P + A exp(μ ξ) + B exp(-μ ξ)`. -/
theorem zieglerSecondOrderODE_hyperbolic_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab : ℝ} (hL : 0 < L) (hden : (1 - P / S.axial) * P ≠ S.shear)
    (hhyp : (P / S.bending) * (1 - P / S.axial) /
      (1 - (1 - P / S.axial) * P / S.shear) < 0)
    {δφ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 δφ (Icc 0 L)) :
    let μ := sqrt (-((P / S.bending) * (1 - P / S.axial) /
      (1 - (1 - P / S.axial) * P / S.shear)))
    (∀ ξ ∈ Icc 0 L,
        S.bending * ((1 - P / S.axial) * P - S.shear) *
            derivWithin (derivWithin δφ (Icc 0 L)) (Icc 0 L) ξ -
          (1 - P / S.axial) * P * S.shear * δφ ξ =
        (1 - P / S.axial) * S.shear * δZab) ↔
      ∃ A B : ℝ, ∀ ξ ∈ Icc 0 L, δφ ξ = -δZab / P + A * exp (μ * ξ) + B * exp (-μ * ξ) := by
  intro μ; have hud := uniqueDiffOn_Icc hL
  have hEI := S.bending_pos hS; have hGA := S.shear_pos hS; have hEA := S.axial_pos hS
  set q := (1 - P / S.axial) * P; set D := q - S.shear
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hden
  have h1q : 1 - q / S.shear ≠ 0 := fun h0 ↦ hD0 (by
    dsimp [D]; rw [← (div_eq_one_iff_eq hGA.ne').mp (sub_eq_zero.mp h0).symm, sub_self])
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hhyp
  have hneg_pos : 0 < -((P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear)) :=
    neg_pos.mpr hhyp
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hneg_pos
  have hμ0 : μ ≠ 0 := hμ_pos.ne'
  have hμ_sq : S.bending * D * μ ^ 2 = q * S.shear := by
    have hsq : μ ^ 2 = -((P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear)) :=
      Real.sq_sqrt hneg_pos.le
    have hD_eq : D = -S.shear * (1 - q / S.shear) := by
      dsimp only [D]; field_simp [hGA.ne']; ring
    rw [hsq, hD_eq]
    calc S.bending * (-S.shear * (1 - q / S.shear)) *
          -((P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear))
        = (S.bending * (P / S.bending) * (1 - P / S.axial)) * S.shear *
            ((1 - q / S.shear) / (1 - q / S.shear)) := by ring
      _ = q * S.shear := by
            rw [div_self h1q, mul_one, mul_div_cancel₀ _ hEI.ne']; dsimp [q]; ring
  have hED0 : S.bending * D ≠ 0 := mul_ne_zero hEI.ne' hD0
  have hexp (c ξ : ℝ) : HasDerivWithinAt (fun s ↦ exp (c * s)) (c * exp (c * ξ)) (I0 L) ξ :=
    (((hasDerivWithinAt_id ξ (I0 L)).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv
      (mul_comm _ _)
  refine ⟨fun hode ↦ ?_, fun ⟨A, B, hsol⟩ ξ hξ ↦ ?_⟩
  · let y (ξ : ℝ) := δφ ξ + δZab / P
    have hy2 : DifferentiableOn ℝ (∂[L](δφ)) (I0 L) :=
      (hφ.derivWithin hud (m := 1) le_rfl).differentiableOn (by simp)
    have hdy (ξ) (hξ : ξ ∈ I0 L) : HasDerivWithinAt y (∂[L](δφ) ξ) (I0 L) ξ :=
      ((z_c2_to_c1 hφ).differentiableOn (by simp) ξ hξ).hasDerivWithinAt.add_const (δZab / P)
    have hy_ode (ξ) (hξ : ξ ∈ I0 L) : ∂[L](∂[L](δφ)) ξ = μ ^ 2 * y ξ := by
      rw [← sub_eq_zero, ← mul_eq_zero_iff_left hED0]
      calc S.bending * D * (∂[L](∂[L](δφ)) ξ - μ ^ 2 * y ξ)
          = S.bending * D * ∂[L](∂[L](δφ)) ξ - (S.bending * D * μ ^ 2) * (δφ ξ + δZab / P) := by
              ring
        _ = (1 - P / S.axial) * S.shear * δZab -
              (1 - P / S.axial) * S.shear * (P * (δZab / P)) := by
              rw [hμ_sq]; dsimp only [D, q] at hode ⊢; linarith [hode ξ hξ]
        _ = 0 := by rw [mul_div_cancel₀ _ hP0]; ring
    let v1 (ξ : ℝ) := exp (-μ * ξ) * (∂[L](δφ) ξ + μ * y ξ)
    let v2 (ξ : ℝ) := exp (μ * ξ) * (μ * y ξ - ∂[L](δφ) ξ)
    have hv1 {ξ} (hξ : ξ ∈ I0 L) : v1 ξ = v1 0 := z_eq_const_on_Icc hL (fun s hs ↦
      ((hexp (-μ) s).mul ((hy2 s hs).hasDerivWithinAt.fun_add
        ((hdy s hs).const_mul μ))).congr_deriv (by rw [hy_ode s hs]; ring)) hξ
    have hv2 {ξ} (hξ : ξ ∈ I0 L) : v2 ξ = v2 0 := z_eq_const_on_Icc hL (fun s hs ↦
      ((hexp μ s).mul (((hdy s hs).const_mul μ).fun_sub
        (hy2 s hs).hasDerivWithinAt)).congr_deriv (by rw [hy_ode s hs]; ring)) hξ
    refine ⟨v1 0 / (2 * μ), v2 0 / (2 * μ), fun ξ hξ ↦ ?_⟩
    rw [← hv1 hξ, ← hv2 hξ]; dsimp only [v1, v2, y]; symm
    have hm1 : exp (-μ * ξ) * exp (μ * ξ) = 1 := by rw [← Real.exp_add]; simp
    have hm2 : exp (μ * ξ) * exp (-μ * ξ) = 1 := by rw [← Real.exp_add]; simp
    calc -δZab / P + exp (-μ * ξ) * (∂[L](δφ) ξ + μ * (δφ ξ + δZab / P)) / (2 * μ) * exp (μ * ξ) +
          exp (μ * ξ) * (μ * (δφ ξ + δZab / P) - ∂[L](δφ) ξ) / (2 * μ) * exp (-μ * ξ)
        = -δZab / P + ((exp (-μ * ξ) * exp (μ * ξ)) * (∂[L](δφ) ξ + μ * (δφ ξ + δZab / P)) +
            (exp (μ * ξ) * exp (-μ * ξ)) * (μ * (δφ ξ + δZab / P) - ∂[L](δφ) ξ)) / (2 * μ) := by
              ring
      _ = δφ ξ := by rw [hm1, hm2]; field_simp [hμ0]; ring
  · have hd1 (s) (hs : s ∈ I0 L) : ∂[L](δφ) s = A * μ * exp (μ * s) - B * μ * exp (-μ * s) :=
      (((((hexp μ s).const_mul A).const_add (-δZab / P)).fun_add
        ((hexp (-μ) s).const_mul B)).congr_deriv (by ring)
        |>.congr (fun r hr ↦ hsol r hr) (hsol s hs)).derivWithin (hud s hs)
    have hd2 : ∂[L](∂[L](δφ)) ξ = μ ^ 2 * (A * exp (μ * ξ) + B * exp (-μ * ξ)) :=
      ((((hexp μ ξ).const_mul (A * μ)).fun_sub
        ((hexp (-μ) ξ).const_mul (B * μ))).congr_deriv (by ring)
        |>.congr (fun s hs ↦ hd1 s hs) (hd1 ξ hξ)).derivWithin (hud ξ hξ)
    rw [hd2, hsol ξ hξ]
    calc S.bending * D * (μ ^ 2 * (A * exp (μ * ξ) + B * exp (-μ * ξ))) -
          q * S.shear * (-δZab / P + A * exp (μ * ξ) + B * exp (-μ * ξ))
        = (S.bending * D * μ ^ 2 - q * S.shear) * (A * exp (μ * ξ) + B * exp (-μ * ξ)) +
            (1 - P / S.axial) * S.shear * (P * (δZab / P)) := by dsimp [q]; ring
      _ = (1 - P / S.axial) * S.shear * δZab := by rw [hμ_sq, mul_div_cancel₀ _ hP0]; ring

/-- Exclusion of bifurcations in the Ziegler hyperbolic regime across all three support boundary
conditions: the only `C^2` solution is `(δx_s, δz_s, δφ) = (0, 0, 0)`. -/
theorem zieglerHyperbolic_trivial_of_bcs {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab δMab : ℝ} (hL : 0 < L) (hden : (1 - P / S.axial) * P ≠ S.shear)
    (hhyp : (P / S.bending) * (1 - P / S.axial) /
      (1 - (1 - P / S.axial) * P / S.shear) < 0)
    {δxs δzs δφ : ℝ → ℝ} (hx : DifferentiableOn ℝ δxs (Icc 0 L))
    (hz : DifferentiableOn ℝ δzs (Icc 0 L)) (hφ : ContDiffOn ℝ 2 δφ (Icc 0 L))
    (hlin : ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ)
    (hbc : LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∨
      LinearSimplySupportedBC L δZab δMab δxs δzs ∨
      LinearClampedClampedBC L δxs δzs δφ) :
    ∀ ξ ∈ Icc 0 L, δxs ξ = 0 ∧ δzs ξ = 0 ∧ δφ ξ = 0 := by
  have hud := uniqueDiffOn_Icc hL; have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  have hEI := S.bending_pos hS; have hGA := S.shear_pos hS
  set q := (1 - P / S.axial) * P; set D := q - S.shear
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hden
  have h1q : 1 - q / S.shear ≠ 0 := fun h0 ↦ hD0 (by
    dsimp [D]; rw [← (div_eq_one_iff_eq hGA.ne').mp (sub_eq_zero.mp h0).symm, sub_self])
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hhyp
  let μ := sqrt (-((P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear)))
  have hneg_pos : 0 < -((P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear)) :=
    neg_pos.mpr hhyp
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hneg_pos
  have hμ_sq : S.bending * D * μ ^ 2 = q * S.shear := by
    have hsq : μ ^ 2 = -((P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear)) :=
      Real.sq_sqrt hneg_pos.le
    have hD_eq : D = -S.shear * (1 - q / S.shear) := by
      dsimp only [D]; field_simp [hGA.ne']; ring
    rw [hsq, hD_eq]
    calc S.bending * (-S.shear * (1 - q / S.shear)) *
          -((P / S.bending) * (1 - P / S.axial) / (1 - q / S.shear))
        = (S.bending * (P / S.bending) * (1 - P / S.axial)) * S.shear *
            ((1 - q / S.shear) / (1 - q / S.shear)) := by ring
      _ = q * S.shear := by
            rw [div_self h1q, mul_one, mul_div_cancel₀ _ hEI.ne']; dsimp [q]; ring
  obtain ⟨A, B, hsol⟩ := (zieglerSecondOrderODE_hyperbolic_iff hS hL hden hhyp hφ).mp
    (zieglerSecondOrderODE_of_linearized hS hL hden hz hlin)
  have hexp (c s : ℝ) : HasDerivWithinAt (fun r ↦ exp (c * r)) (c * exp (c * s)) (I0 L) s :=
    (((hasDerivWithinAt_id s (I0 L)).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv
      (mul_comm _ _)
  have hdφ (s) (hs : s ∈ I0 L) : ∂[L](δφ) s = A * μ * exp (μ * s) - B * μ * exp (-μ * s) :=
    (((((hexp μ s).const_mul A).const_add (-δZab / P)).fun_add
      ((hexp (-μ) s).const_mul B)).congr_deriv (by ring)
      |>.congr (fun r hr ↦ hsol r hr) (hsol s hs)).derivWithin (hud s hs)
  have htriv (hx0 : δxs 0 = 0) (hz0 : δzs 0 = 0) (hZ0 : δZab = 0) (hA0 : A = 0) (hB0 : B = 0) :
      ∀ ξ ∈ I0 L, δxs ξ = 0 ∧ δzs ξ = 0 ∧ δφ ξ = 0 := by
    have hφz (s) (hs : s ∈ I0 L) : δφ s = 0 := by simp [hsol s hs, hZ0, hA0, hB0]
    exact fun ξ hξ ↦ ⟨reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0 ξ hξ,
      reissnerLinearized_δxs_eq_zero hL hz
        (fun s hs ↦ by rw [(hlin s hs).2.1, hφz s hs, hZ0]; ring) hz0 ξ hξ, hφz ξ hξ⟩
  have hμL : 0 < μ * L := mul_pos hμ_pos hL
  rw [LinearClampedFreeBC_def, LinearSimplySupportedBC_def, LinearClampedClampedBC_def] at hbc
  rcases hbc with ⟨hx0, hz0, hφ0, hZ0, hM⟩ | ⟨hx0, hz0, hzL, hZ0, hM⟩ | ⟨hx0, hz0, hφ0, hzL, hφL⟩
  · have hB_eq : B = -A := by
      have h := hsol 0 h0_m
      simp only [hφ0, hZ0, neg_zero, zero_div, mul_zero, Real.exp_zero, mul_one, zero_add] at h
      linarith
    have hdL0 : ∂[L](δφ) L = 0 := by rw [(hlin L hL_m).2.2, hM, hZ0]; ring
    have hABL : A * μ * (exp (μ * L) + exp (-μ * L)) = 0 := by
      have h := hdφ L hL_m; rw [hdL0, hB_eq] at h; linarith
    have hA0 : A = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hABL).resolve_right
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')).resolve_right hμ_pos.ne'
    exact htriv hx0 hz0 hZ0 hA0 (by linarith)
  · have hd0 : ∂[L](δφ) 0 = 0 := by rw [(hlin 0 h0_m).2.2, hz0, hM, hZ0]; ring
    have hdL : ∂[L](δφ) L = 0 := by rw [(hlin L hL_m).2.2, hzL, hM, hZ0]; ring
    have hB_eq : B = A := by
      have h := hdφ 0 h0_m
      simp only [hd0, mul_zero, Real.exp_zero, mul_one] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (B - A) * μ = 0)).resolve_right
        hμ_pos.ne')
    have hABL : A * μ * (exp (μ * L) - exp (-μ * L)) = 0 := by
      have h := hdφ L hL_m; rw [hdL, hB_eq] at h; linarith
    have hgt : exp (-μ * L) < exp (μ * L) := Real.exp_lt_exp.mpr (by linarith)
    have hA0 : A = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hABL).resolve_right
      (sub_ne_zero.mpr hgt.ne'))).resolve_right hμ_pos.ne'
    exact htriv hx0 hz0 hZ0 hA0 (by linarith)
  · set x := μ * L
    have hexp1 : 1 < exp x := Real.one_lt_exp_iff.mpr hμL
    have hexp_inv : exp (-μ * L) = (exp x)⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have hc0 : -δZab / P + A + B = 0 := by have h := hsol 0 h0_m; simpa [hφ0] using h.symm
    have hcL : -δZab / P + A * exp x + B * (exp x)⁻¹ = 0 := by
      have h := hsol L hL_m; rw [hφL, hexp_inv] at h; simpa [x] using h.symm
    have hexp0 : exp x ≠ 0 := (Real.exp_pos x).ne'
    have hB_eq : B = A * exp x := by
      have hsub : A * (exp x - 1) + B * ((exp x)⁻¹ - 1) = 0 := by linarith [hc0, hcL]
      have hmul : (A * exp x - B) * (exp x - 1) = 0 := by
        calc (A * exp x - B) * (exp x - 1)
            = (A * (exp x - 1) + B * ((exp x)⁻¹ - 1)) * exp x := by field_simp [hexp0]; ring
          _ = 0 := by rw [hsub, zero_mul]
      linarith [(mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hexp1).ne']
    have hZ_eq : δZab = P * A * (1 + exp x) := by
      have hdiv : -δZab / P = -A * (1 + exp x) := by linarith [hc0, hB_eq]
      rw [div_eq_iff hP0] at hdiv; linarith
    have hd0_eq : S.bending * ∂[L](δφ) 0 = -δMab := by
      rw [(hlin 0 h0_m).2.2, hz0, mul_div_cancel₀ _ hEI.ne']; ring
    have hdL_eq : S.bending * ∂[L](δφ) L = -δMab - δZab * (1 - P / S.axial) * L := by
      rw [(hlin L hL_m).2.2, hzL, mul_div_cancel₀ _ hEI.ne']; ring
    have hdiff_dφ : ∂[L](δφ) L - ∂[L](δφ) 0 = 2 * μ * A * (exp x - 1) := by
      rw [hdφ L hL_m, hdφ 0 h0_m, hB_eq, hexp_inv]; simp only [mul_zero, Real.exp_zero]
      field_simp [hexp0]; ring
    have hrel : 2 * S.bending * μ * A * (exp x - 1) +
        P * A * (1 + exp x) * (1 - P / S.axial) * L = 0 := by
      linarith [hd0_eq, hdL_eq, congrArg (S.bending * ·) hdiff_dφ,
        congrArg (· * (1 - P / S.axial) * L) hZ_eq]
    have hrel_D := congrArg (fun u ↦ D * (u * μ)) hrel
    have hid : D * ((2 * S.bending * μ * A * (exp x - 1) +
          P * A * (1 + exp x) * (1 - P / S.axial) * L) * μ) =
        A * q * (2 * S.shear * (exp x - 1) + D * x * (1 + exp x)) := by
      calc D * ((2 * S.bending * μ * A * (exp x - 1) +
              P * A * (1 + exp x) * (1 - P / S.axial) * L) * μ)
          = 2 * (S.bending * D * μ ^ 2) * A * (exp x - 1) + D * A * q * x * (1 + exp x) := by
              dsimp only [q, x]; ring
        _ = A * q * (2 * S.shear * (exp x - 1) + D * x * (1 + exp x)) := by rw [hμ_sq]; ring
    rw [hid] at hrel_D; simp only [zero_mul, mul_zero] at hrel_D
    have hqD_pos : 0 < q * D := by
      have h1 : 0 < S.bending * μ ^ 2 := mul_pos hEI (sq_pos_of_pos hμ_pos)
      have h2 : 0 < S.bending * D ^ 2 * μ ^ 2 := by
        rw [mul_right_comm]; exact mul_pos h1 (sq_pos_iff.mpr hD0)
      have h3 : S.bending * D ^ 2 * μ ^ 2 = (q * D) * S.shear := by
        calc S.bending * D ^ 2 * μ ^ 2 = (S.bending * D * μ ^ 2) * D := by ring
          _ = (q * D) * S.shear := by rw [hμ_sq]; ring
      nlinarith
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hqD_pos
    have hfac_ne : 2 * S.shear * (exp x - 1) + D * x * (1 + exp x) ≠ 0 := by
      rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
      · have hrew : 2 * S.shear * (exp x - 1) + D * x * (1 + exp x) =
            q * x * (1 + exp x) - S.shear * (x * (1 + exp x) - 2 * (exp x - 1)) := by
          dsimp only [D]; ring
        rw [hrew]
        have ht1 : q * x * (1 + exp x) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq_neg hμL) (by positivity)
        have ht2 : 0 < S.shear * (x * (1 + exp x) - 2 * (exp x - 1)) :=
          mul_pos hGA (sub_pos.mpr (z_two_mul_exp_sub_one_lt hμL))
        linarith
      · have hD_pos : 0 < D := by nlinarith
        exact (add_pos (mul_pos (by positivity) (sub_pos.mpr hexp1))
          (mul_pos (mul_pos hD_pos hμL) (by positivity))).ne'
    have hA0 : A = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hrel_D).resolve_right
      hfac_ne)).resolve_right hq0)
    exact htriv hx0 hz0 (by rw [hZ_eq, hA0]; ring) hA0 (by rw [hB_eq, hA0, zero_mul])

/-- At zero axial load `P = 0`, all three support boundary conditions admit only the trivial zero
perturbation `(δx_s, δz_s, δφ) = (0, 0, 0)`. -/
theorem zieglerZeroLoad_trivial_of_bcs {S : SectionStiffness} (hS : S.IsPositive)
    {L δZab δMab : ℝ} (hL : 0 < L) {δxs δzs δφ : ℝ → ℝ}
    (hx : DifferentiableOn ℝ δxs (Icc 0 L)) (hz : DifferentiableOn ℝ δzs (Icc 0 L))
    (hφ : DifferentiableOn ℝ δφ (Icc 0 L))
    (hlin : ZieglerLinearizedODE S L 0 δZab δMab δxs δzs δφ)
    (hbc : LinearClampedFreeBC L 0 δZab δMab δxs δzs δφ ∨
      LinearSimplySupportedBC L δZab δMab δxs δzs ∨
      LinearClampedClampedBC L δxs δzs δφ) :
    ∀ ξ ∈ Icc 0 L, δxs ξ = 0 ∧ δzs ξ = 0 ∧ δφ ξ = 0 := by
  have hud := uniqueDiffOn_Icc hL; have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  have hEI := S.bending_pos hS; have hGA := S.shear_pos hS
  have hdz_eq (s) (hs : s ∈ I0 L) : ∂[L](δzs) s = -δZab / S.shear - δφ s := by
    rw [(hlin s hs).2.1]; field_simp [hGA.ne']; ring
  have hdφ_eq (s) (hs : s ∈ I0 L) : ∂[L](δφ) s = (-δMab - δZab * s) / S.bending := by
    rw [(hlin s hs).2.2]; ring
  rw [LinearClampedFreeBC_def, LinearSimplySupportedBC_def, LinearClampedClampedBC_def] at hbc
  rcases hbc with ⟨hx0, hz0, hφ0, hZ0, hM⟩ | ⟨hx0, hz0, hzL, hZ0, hM0⟩ | ⟨hx0, hz0, hφ0, hzL, hφL⟩
  · have hM0 : δMab = 0 := by rw [hM, zero_mul]
    have hφz := reissnerLinearized_δxs_eq_zero hL hφ
      (fun s hs ↦ by rw [hdφ_eq s hs, hM0, hZ0]; ring) hφ0
    exact fun ξ hξ ↦ ⟨reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0 ξ hξ,
      reissnerLinearized_δxs_eq_zero hL hz
        (fun s hs ↦ by rw [hdz_eq s hs, hZ0, hφz s hs]; ring) hz0 ξ hξ, hφz ξ hξ⟩
  · have hφ_const {s} (hs : s ∈ I0 L) : δφ s = δφ 0 :=
      z_eq_const_on_Icc hL (fun r hr ↦ (hφ r hr).hasDerivWithinAt.congr_deriv
        (by rw [hdφ_eq r hr, hM0, hZ0]; ring)) hs
    have hzs_lin {s} (hs : s ∈ I0 L) : δzs s + δφ 0 * s = δzs 0 + δφ 0 * 0 :=
      z_eq_const_on_Icc hL (fun r hr ↦ ((hz r hr).hasDerivWithinAt.fun_add
        (((hasDerivWithinAt_id r (I0 L)).const_mul (δφ 0)).congr_deriv (mul_one _))).congr_deriv
        (by rw [hdz_eq r hr, hZ0, hφ_const hr]; ring)) hs
    have hφ0 : δφ 0 = 0 := by
      have hL_eq := hzs_lin hL_m; rw [hz0, hzL] at hL_eq
      exact (mul_eq_zero.mp (by linarith : δφ 0 * L = 0)).resolve_right hL.ne'
    exact fun ξ hξ ↦ ⟨reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0 ξ hξ,
      by have h := hzs_lin hξ; rw [hz0, hφ0] at h; linarith, by rw [hφ_const hξ, hφ0]⟩
  · let g (s : ℝ) := δφ s - (-δMab * s - δZab * s ^ 2 / 2) / S.bending
    have hg {s} (hs : s ∈ I0 L) : g s = g 0 := z_eq_const_on_Icc hL (fun r hr ↦
      ((hφ r hr).hasDerivWithinAt.fun_sub
        (((((hasDerivWithinAt_id r (I0 L)).const_mul (-δMab)).congr_deriv (mul_one _)).fun_sub
          ((((hasDerivWithinAt_id r (I0 L)).pow 2).const_mul δZab).div_const 2)
          ).div_const S.bending)).congr_deriv
        (by rw [hdφ_eq r hr]; dsimp [id]; ring)) hs
    have hφ_quad (s) (hs : s ∈ I0 L) : δφ s = (-δMab * s - δZab * s ^ 2 / 2) / S.bending := by
      have hs0 := hg hs; dsimp only [g] at hs0; rw [hφ0] at hs0; ring_nf at hs0 ⊢; linarith
    have hM_eq : δMab = -δZab * L / 2 := by
      have hL_eq := hφ_quad L hL_m; rw [hφL, eq_comm, div_eq_zero_iff] at hL_eq
      have hnum := hL_eq.resolve_right hEI.ne'
      have hfac : (δMab + δZab * L / 2) * L = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_right hL.ne']
    let H (s : ℝ) := δzs s + δZab * (s / S.shear + (L * s ^ 2 / 2 - s ^ 3 / 3) / (2 * S.bending))
    have hH {s} (hs : s ∈ I0 L) : H s = H 0 := z_eq_const_on_Icc hL (fun r hr ↦
      ((hz r hr).hasDerivWithinAt.fun_add
        ((((hasDerivWithinAt_id r (I0 L)).div_const S.shear).fun_add
          ((((((hasDerivWithinAt_id r (I0 L)).pow 2).const_mul L).div_const 2).fun_sub
            (((hasDerivWithinAt_id r (I0 L)).pow 3).div_const 3)).div_const (2 * S.bending))
          ).const_mul δZab)).congr_deriv
        (by rw [hdz_eq r hr, hφ_quad r hr, hM_eq]; dsimp [id]
            field_simp [hGA.ne', hEI.ne']; ring)) hs
    have hZ0 : δZab = 0 := by
      have hHL := hH hL_m; dsimp only [H] at hHL; rw [hz0, hzL] at hHL
      have hpos : 0 < L / S.shear + L ^ 3 / (12 * S.bending) := by positivity
      have hmul : δZab * (L / S.shear + L ^ 3 / (12 * S.bending)) = 0 := by
        ring_nf at hHL ⊢; linarith
      exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
    have hM0 : δMab = 0 := by rw [hM_eq, hZ0]; ring
    have hφz (s) (hs : s ∈ I0 L) : δφ s = 0 := by rw [hφ_quad s hs, hM0, hZ0]; ring
    exact fun ξ hξ ↦ ⟨reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0 ξ hξ,
      reissnerLinearized_δxs_eq_zero hL hz
        (fun s hs ↦ by rw [hdz_eq s hs, hZ0, hφz s hs]; ring) hz0 ξ hξ, hφz ξ hξ⟩

/-- **Unconditional absence of tensile bifurcations in the Ziegler model**: whenever `P ≤ 0`
(all tensile and zero axial loads), or `EA < P`, or `GA_s < (1 - P / EA) P`, every `C^2` solution
of `ZieglerLinearizedODE` under clamped-free, simply supported, or clamped-clamped boundary
conditions vanishes identically on `[0, L]` (Section 6 & Appendix C.3, lines 2220–2222,
3635–3636). -/
theorem zieglerNoTensileBifurcation {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab δMab : ℝ} (hL : 0 < L)
    (hload : P ≤ 0 ∨ S.axial < P ∨ S.shear < (1 - P / S.axial) * P)
    {δxs δzs δφ : ℝ → ℝ} (hx : DifferentiableOn ℝ δxs (Icc 0 L))
    (hz : DifferentiableOn ℝ δzs (Icc 0 L)) (hφ : ContDiffOn ℝ 2 δφ (Icc 0 L))
    (hlin : ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ)
    (hbc : LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∨
      LinearSimplySupportedBC L δZab δMab δxs δzs ∨
      LinearClampedClampedBC L δxs δzs δφ) :
    ∀ ξ ∈ Icc 0 L, δxs ξ = 0 ∧ δzs ξ = 0 ∧ δφ ξ = 0 := by
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS; have hEI := S.bending_pos hS
  rcases hload with hP_le | hP_gt | hq_gt
  · rcases hP_le.eq_or_lt with rfl | hP_neg
    · exact zieglerZeroLoad_trivial_of_bcs hS hL hx hz
        ((z_c2_to_c1 hφ).differentiableOn one_ne_zero) hlin hbc
    · have hlam_pos : 0 < 1 - P / S.axial := by linarith [div_neg_of_neg_of_pos hP_neg hEA]
      have hq_neg : (1 - P / S.axial) * P < 0 := mul_neg_of_pos_of_neg hlam_pos hP_neg
      have hden_pos : 0 < 1 - (1 - P / S.axial) * P / S.shear := by
        linarith [div_neg_of_neg_of_pos hq_neg hGA]
      have hnum_neg : (P / S.bending) * (1 - P / S.axial) < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hP_neg hEI) hlam_pos
      exact zieglerHyperbolic_trivial_of_bcs hS hL (by linarith)
        (div_neg_of_neg_of_pos hnum_neg hden_pos) hx hz hφ hlin hbc
  · have hP_pos : 0 < P := hEA.trans hP_gt
    have hlam_neg : 1 - P / S.axial < 0 := sub_neg.mpr ((one_lt_div hEA).mpr hP_gt)
    have hq_neg : (1 - P / S.axial) * P < 0 := mul_neg_of_neg_of_pos hlam_neg hP_pos
    have hden_pos : 0 < 1 - (1 - P / S.axial) * P / S.shear := by
      linarith [div_neg_of_neg_of_pos hq_neg hGA]
    have hnum_neg : (P / S.bending) * (1 - P / S.axial) < 0 :=
      mul_neg_of_pos_of_neg (div_pos hP_pos hEI) hlam_neg
    exact zieglerHyperbolic_trivial_of_bcs hS hL (by linarith)
      (div_neg_of_neg_of_pos hnum_neg hden_pos) hx hz hφ hlin hbc
  · have hq_pos : 0 < (1 - P / S.axial) * P := hGA.trans hq_gt
    have hnum_pos : 0 < (P / S.bending) * (1 - P / S.axial) := by
      rw [show (P / S.bending) * (1 - P / S.axial) = (1 - P / S.axial) * P / S.bending by ring]
      exact div_pos hq_pos hEI
    have hden_neg : 1 - (1 - P / S.axial) * P / S.shear < 0 :=
      sub_neg.mpr ((one_lt_div hGA).mpr hq_gt)
    exact zieglerHyperbolic_trivial_of_bcs hS hL hq_gt.ne'
      (div_neg_of_pos_of_neg hnum_pos hden_neg) hx hz hφ hlin hbc

/-! ### Oscillatory compressive modes and unified buckling equation `\label{ee339}` -/

/-- Characteristic Ziegler wavenumber
`k = √((P / EI) (1 - P / EA) / (1 - (1 - P / EA) P / GA_s))`. -/
def zieglerWavenumber (S : SectionStiffness) (P : ℝ) : ℝ :=
  sqrt ((P / S.bending) * (1 - P / S.axial) / (1 - (1 - P / S.axial) * P / S.shear))
theorem zieglerWavenumber_def (S : SectionStiffness) (P : ℝ) :
    zieglerWavenumber S P =
      sqrt ((P / S.bending) * (1 - P / S.axial) /
        (1 - (1 - P / S.axial) * P / S.shear)) := by rfl

/-- Positivity `0 < k` and wavenumber-squared identities in the oscillatory compressive regime
`0 < P < EA` and `(1 - P / EA) P < GA_s`. -/
theorem zieglerWavenumber_pos_and_sq {S : SectionStiffness} (hS : S.IsPositive) {P : ℝ}
    (hP : 0 < P) (hP_ax : P < S.axial) (hP_sh : (1 - P / S.axial) * P < S.shear) :
    let k := zieglerWavenumber S P
    0 < k ∧
      S.bending * k ^ 2 =
        (1 - P / S.axial) * P / (1 - (1 - P / S.axial) * P / S.shear) ∧
      S.bending * ((1 - P / S.axial) * P - S.shear) * k ^ 2 =
        -(1 - P / S.axial) * P * S.shear := by
  intro k; have hEA := S.axial_pos hS; have hGA := S.shear_pos hS; have hEI := S.bending_pos hS
  have hlam : 0 < 1 - P / S.axial := sub_pos.mpr ((div_lt_one hEA).mpr hP_ax)
  have hden : 0 < 1 - (1 - P / S.axial) * P / S.shear :=
    sub_pos.mpr ((div_lt_one hGA).mpr hP_sh)
  have hrad : 0 < (P / S.bending) * (1 - P / S.axial) / (1 - (1 - P / S.axial) * P / S.shear) :=
    div_pos (mul_pos (div_pos hP hEI) hlam) hden
  have hsq : k ^ 2 =
      (P / S.bending) * (1 - P / S.axial) / (1 - (1 - P / S.axial) * P / S.shear) := by
    dsimp [k]; rw [zieglerWavenumber_def, Real.sq_sqrt hrad.le]
  have hEI_k2 : S.bending * k ^ 2 =
      (1 - P / S.axial) * P / (1 - (1 - P / S.axial) * P / S.shear) := by
    rw [hsq]; field_simp [hEI.ne', hden.ne']
  refine ⟨by dsimp [k]; rw [zieglerWavenumber_def]; exact Real.sqrt_pos.mpr hrad, hEI_k2, ?_⟩
  have hD_eq : (1 - P / S.axial) * P - S.shear =
      -S.shear * (1 - (1 - P / S.axial) * P / S.shear) := by field_simp [hGA.ne']; ring
  rw [mul_assoc, mul_comm ((1 - P / S.axial) * P - S.shear), ← mul_assoc, hEI_k2, hD_eq]
  have hden0 : 1 - (1 - P / S.axial) * P / S.shear ≠ 0 := hden.ne'
  calc (1 - P / S.axial) * P / (1 - (1 - P / S.axial) * P / S.shear) *
        (-S.shear * (1 - (1 - P / S.axial) * P / S.shear))
      = -(1 - P / S.axial) * P * S.shear *
          ((1 - (1 - P / S.axial) * P / S.shear) / (1 - (1 - P / S.axial) * P / S.shear)) := by
          ring
    _ = -(1 - P / S.axial) * P * S.shear := by rw [div_self hden0, mul_one]

/-- General solution equivalence in the oscillatory compressive regime (`0 < P < EA`,
`(1 - P / EA) P < GA_s`): `δφ(ξ) = -δZ_ab / P + C_1 cos(k ξ) + C_2 sin(k ξ)` (line 3577). -/
theorem zieglerSecondOrderODE_oscillatory_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab : ℝ} (hL : 0 < L) (hP : 0 < P) (hP_ax : P < S.axial)
    (hP_sh : (1 - P / S.axial) * P < S.shear)
    {δφ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 δφ (Icc 0 L)) :
    let k := zieglerWavenumber S P
    (∀ ξ ∈ Icc 0 L,
        S.bending * ((1 - P / S.axial) * P - S.shear) *
            derivWithin (derivWithin δφ (Icc 0 L)) (Icc 0 L) ξ -
          (1 - P / S.axial) * P * S.shear * δφ ξ =
        (1 - P / S.axial) * S.shear * δZab) ↔
      ∃ C1 C2 : ℝ, ∀ ξ ∈ Icc 0 L, δφ ξ = -δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ) := by
  intro k; have hud := uniqueDiffOn_Icc hL
  have hEI0 := S.bending_ne_zero hS; have hP0 := hP.ne'
  have hD0 : (1 - P / S.axial) * P - S.shear ≠ 0 := sub_ne_zero.mpr hP_sh.ne
  have hED0 : S.bending * ((1 - P / S.axial) * P - S.shear) ≠ 0 := mul_ne_zero hEI0 hD0
  obtain ⟨hk_pos, _, hk_sqD⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
  have hk0 : k ≠ 0 := hk_pos.ne'
  have hlin_k (ξ : ℝ) : HasDerivWithinAt (fun s ↦ k * s) k (I0 L) ξ :=
    ((hasDerivWithinAt_id ξ (I0 L)).const_mul k).congr_deriv (mul_one k)
  refine ⟨fun hode ↦ ?_, fun ⟨C1, C2, hsol⟩ ξ hξ ↦ ?_⟩
  · let y (ξ : ℝ) := δφ ξ + δZab / P
    have hy2 : DifferentiableOn ℝ (∂[L](δφ)) (I0 L) :=
      (hφ.derivWithin hud (m := 1) le_rfl).differentiableOn (by simp)
    have hdy (ξ) (hξ : ξ ∈ I0 L) : HasDerivWithinAt y (∂[L](δφ) ξ) (I0 L) ξ :=
      ((z_c2_to_c1 hφ).differentiableOn (by simp) ξ hξ).hasDerivWithinAt.add_const (δZab / P)
    have hy_ode (ξ) (hξ : ξ ∈ I0 L) : ∂[L](∂[L](δφ)) ξ = -(k ^ 2 * y ξ) := by
      rw [eq_neg_iff_add_eq_zero, ← mul_eq_zero_iff_left hED0]
      calc S.bending * ((1 - P / S.axial) * P - S.shear) * (∂[L](∂[L](δφ)) ξ + k ^ 2 * y ξ)
          = S.bending * ((1 - P / S.axial) * P - S.shear) * ∂[L](∂[L](δφ)) ξ +
              (S.bending * ((1 - P / S.axial) * P - S.shear) * k ^ 2) *
                (δφ ξ + δZab / P) := by ring
        _ = (1 - P / S.axial) * S.shear * δZab -
              (1 - P / S.axial) * S.shear * (P * (δZab / P)) := by
              rw [hk_sqD]; linarith [hode ξ hξ]
        _ = 0 := by rw [mul_div_cancel₀ _ hP0]; ring
    let u1 (ξ : ℝ) := y ξ * cos (k * ξ) - ∂[L](δφ) ξ / k * sin (k * ξ)
    let u2 (ξ : ℝ) := y ξ * sin (k * ξ) + ∂[L](δφ) ξ / k * cos (k * ξ)
    have hu1 {ξ} (hξ : ξ ∈ I0 L) : u1 ξ = u1 0 := z_eq_const_on_Icc hL (fun s hs ↦
      (((hdy s hs).mul (hlin_k s).cos).fun_sub
        (((hy2 s hs).hasDerivWithinAt.div_const k).mul (hlin_k s).sin)).congr_deriv
        (by rw [hy_ode s hs]; field_simp [hk0]; ring)) hξ
    have hu2 {ξ} (hξ : ξ ∈ I0 L) : u2 ξ = u2 0 := z_eq_const_on_Icc hL (fun s hs ↦
      (((hdy s hs).mul (hlin_k s).sin).fun_add
        (((hy2 s hs).hasDerivWithinAt.div_const k).mul (hlin_k s).cos)).congr_deriv
        (by rw [hy_ode s hs]; field_simp [hk0]; ring)) hξ
    refine ⟨u1 0, u2 0, fun ξ hξ ↦ ?_⟩
    rw [← hu1 hξ, ← hu2 hξ]; dsimp only [u1, u2, y]; symm
    calc -δZab / P + ((δφ ξ + δZab / P) * cos (k * ξ) - ∂[L](δφ) ξ / k * sin (k * ξ)) *
            cos (k * ξ) + ((δφ ξ + δZab / P) * sin (k * ξ) + ∂[L](δφ) ξ / k * cos (k * ξ)) *
            sin (k * ξ)
        = -δZab / P + (δφ ξ + δZab / P) * (sin (k * ξ) ^ 2 + cos (k * ξ) ^ 2) := by ring
      _ = δφ ξ := by rw [Real.sin_sq_add_cos_sq]; ring
  · have hd1 (s) (hs : s ∈ I0 L) : ∂[L](δφ) s = -C1 * k * sin (k * s) + C2 * k * cos (k * s) :=
      (((((hlin_k s).cos.const_mul C1).const_add (-δZab / P)).fun_add
        ((hlin_k s).sin.const_mul C2)).congr_deriv (by ring)
        |>.congr (fun r hr ↦ hsol r hr) (hsol s hs)).derivWithin (hud s hs)
    have hd2 : ∂[L](∂[L](δφ)) ξ = -(k ^ 2) * (C1 * cos (k * ξ) + C2 * sin (k * ξ)) :=
      ((((hlin_k ξ).sin.const_mul (-C1 * k)).fun_add
        ((hlin_k ξ).cos.const_mul (C2 * k))).congr_deriv (by ring)
        |>.congr (fun s hs ↦ hd1 s hs) (hd1 ξ hξ)).derivWithin (hud ξ hξ)
    rw [hd2, hsol ξ hξ]
    calc S.bending * ((1 - P / S.axial) * P - S.shear) *
            (-(k ^ 2) * (C1 * cos (k * ξ) + C2 * sin (k * ξ))) -
          (1 - P / S.axial) * P * S.shear * (-δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ))
        = (-(S.bending * ((1 - P / S.axial) * P - S.shear) * k ^ 2) -
            (1 - P / S.axial) * P * S.shear) * (C1 * cos (k * ξ) + C2 * sin (k * ξ)) +
          (1 - P / S.axial) * S.shear * (P * (δZab / P)) := by ring
      _ = (1 - P / S.axial) * S.shear * δZab := by rw [hk_sqD, mul_div_cancel₀ _ hP0]; ring

private lemma z_cos_two_mul_sub_one (x : ℝ) : cos (2 * x) - 1 = -2 * sin x ^ 2 := by
  rw [two_mul, Real.cos_add]; linear_combination Real.sin_sq_add_cos_sq x

private lemma z_sin_two_mul_eq (x : ℝ) : sin (2 * x) = 2 * sin x * cos x := by
  rw [two_mul, Real.sin_add]; ring

private lemma z_not_nontrivial_of_zero_φ {S : SectionStiffness} {L P δZab δMab : ℝ} (hL : 0 < L)
    {δxs δzs δφ : ℝ → ℝ} (hx : DifferentiableOn ℝ δxs (I0 L))
    (hz : DifferentiableOn ℝ δzs (I0 L))
    (hlin : ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ)
    (hx0 : δxs 0 = 0) (hz0 : δzs 0 = 0) (hZ0 : δZab = 0) (hφz : ∀ s ∈ I0 L, δφ s = 0)
    (hnt : ∃ ξ ∈ I0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) : False := by
  have hxs0 := reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0
  have hzs0 := reissnerLinearized_δxs_eq_zero hL hz
    (fun s hs ↦ by rw [(hlin s hs).2.1, hφz s hs, hZ0]; ring) hz0
  rcases hnt with ⟨ξ, hξ, h1 | h2 | h3⟩
  exacts [h1 (hxs0 ξ hξ), h2 (hzs0 ξ hξ), h3 (hφz ξ hξ)]

private lemma z_oscillatory_mode_construct {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hP : 0 < P) (hP_ax : P < S.axial)
    (hP_sh : (1 - P / S.axial) * P < S.shear) (δZab C1 C2 : ℝ) :
    let k := zieglerWavenumber S P
    ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (I0 L) ∧ DifferentiableOn ℝ δzs (I0 L) ∧
      ContDiffOn ℝ 2 δφ (I0 L) ∧
      ZieglerLinearizedODE S L P δZab (-S.bending * C2 * k) δxs δzs δφ ∧
      δxs 0 = 0 ∧ δzs 0 = 0 ∧
      (∀ ξ, δφ ξ = -δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ)) ∧
      (∀ ξ, P * δzs ξ = δZab * (1 - P / S.axial) * ξ - S.bending * C2 * k +
        S.bending * (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ))) ∧
      (C1 ≠ 0 ∨ C2 ≠ 0 → ∃ ξ ∈ I0 L, δφ ξ ≠ 0) := by
  intro k; have hud := uniqueDiffOn_Icc hL; have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hGA := S.shear_pos hS; have hEI0 := S.bending_ne_zero hS; have hP0 := hP.ne'
  have hD0 : (1 - P / S.axial) * P - S.shear ≠ 0 := sub_ne_zero.mpr hP_sh.ne
  have h1q_pos : 0 < 1 - (1 - P / S.axial) * P / S.shear :=
    sub_pos.mpr ((div_lt_one hGA).mpr hP_sh)
  obtain ⟨hk_pos, hk_sq, _⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
  have hk0 : k ≠ 0 := hk_pos.ne'
  let δxs : ℝ → ℝ := fun _ ↦ 0
  let δzs : ℝ → ℝ := fun ξ ↦ δZab / P * (1 - P / S.axial) * ξ +
    (1 - P / S.axial) * S.shear / (((1 - P / S.axial) * P - S.shear) * k) *
      (C1 * sin (k * ξ) + C2 * (1 - cos (k * ξ)))
  let δφ : ℝ → ℝ := fun ξ ↦ -δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ)
  have hlin_k (ξ : ℝ) : HasDerivWithinAt (fun s ↦ k * s) k (I0 L) ξ :=
    ((hasDerivWithinAt_id ξ (I0 L)).const_mul k).congr_deriv (mul_one k)
  have hdz_at (ξ : ℝ) : HasDerivWithinAt δzs
      ((1 - P / S.axial) * ((1 - P / S.axial) * δZab + S.shear * δφ ξ) /
        ((1 - P / S.axial) * P - S.shear)) (I0 L) ξ := by
    have hraw := ((((hasDerivWithinAt_id ξ (I0 L)).const_mul
      (δZab / P * (1 - P / S.axial))).congr_deriv (mul_one _)).fun_add
      ((((hlin_k ξ).sin.const_mul C1).fun_add
        (((hasDerivWithinAt_const ξ (I0 L) (1 : ℝ)).fun_sub (hlin_k ξ).cos).const_mul C2)).const_mul
        ((1 - P / S.axial) * S.shear / (((1 - P / S.axial) * P - S.shear) * k))))
    refine hraw.congr_deriv ?_
    dsimp only [δφ]
    set lam := 1 - P / S.axial
    have hD0' : lam * P - S.shear ≠ 0 := hD0
    have h_trig : lam * S.shear / ((lam * P - S.shear) * k) *
        (C1 * (cos (k * ξ) * k) + C2 * (0 - -sin (k * ξ) * k)) =
        lam * S.shear / (lam * P - S.shear) * (C1 * cos (k * ξ) + C2 * sin (k * ξ)) := by
      field_simp [hk0, hD0']; ring
    rw [h_trig]
    symm; refine div_eq_of_eq_mul hD0' ?_
    calc lam * (lam * δZab + S.shear * (-δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ)))
        = (δZab / P * lam * (lam * P - S.shear) +
            lam * S.shear * (C1 * cos (k * ξ) + C2 * sin (k * ξ))) := by
          field_simp [hP0]; ring
      _ = (δZab / P * lam + lam * S.shear / (lam * P - S.shear) *
            (C1 * cos (k * ξ) + C2 * sin (k * ξ))) * (lam * P - S.shear) := by
          rw [add_mul, mul_right_comm (lam * S.shear / (lam * P - S.shear)),
            div_mul_cancel₀ _ hD0']
  have hdφ_at (ξ : ℝ) : HasDerivWithinAt δφ (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ))
      (I0 L) ξ :=
    (((((hlin_k ξ).cos.const_mul C1).const_add (-δZab / P)).fun_add
      ((hlin_k ξ).sin.const_mul C2)).congr_deriv (by ring))
  have hPzs (ξ : ℝ) : P * δzs ξ = δZab * (1 - P / S.axial) * ξ - S.bending * C2 * k +
      S.bending * (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ)) := by
    have hcoef : P * ((1 - P / S.axial) * S.shear / (((1 - P / S.axial) * P - S.shear) * k)) =
        -(S.bending * k) := by
      have h1 : (1 - P / S.axial) * P - S.shear =
          -S.shear * (1 - (1 - P / S.axial) * P / S.shear) := by field_simp [hGA.ne']; ring
      have h2 : P * ((1 - P / S.axial) * S.shear) /
          (-S.shear * (1 - (1 - P / S.axial) * P / S.shear) * k) =
          -((1 - P / S.axial) * P / (1 - (1 - P / S.axial) * P / S.shear)) / k := by
        field_simp [hGA.ne', h1q_pos.ne', hk0]
      calc P * ((1 - P / S.axial) * S.shear / (((1 - P / S.axial) * P - S.shear) * k))
          = P * ((1 - P / S.axial) * S.shear) / (((1 - P / S.axial) * P - S.shear) * k) := by
              ring
        _ = P * ((1 - P / S.axial) * S.shear) /
              (-S.shear * (1 - (1 - P / S.axial) * P / S.shear) * k) := by rw [h1]
        _ = -((1 - P / S.axial) * P / (1 - (1 - P / S.axial) * P / S.shear)) / k := h2
        _ = -(S.bending * k ^ 2) / k := by rw [hk_sq]
        _ = -(S.bending * k) := by field_simp [hk0]
    dsimp only [δzs]
    calc P * (δZab / P * (1 - P / S.axial) * ξ +
            (1 - P / S.axial) * S.shear / (((1 - P / S.axial) * P - S.shear) * k) *
              (C1 * sin (k * ξ) + C2 * (1 - cos (k * ξ))))
        = P * (δZab / P) * (1 - P / S.axial) * ξ +
            P * ((1 - P / S.axial) * S.shear / (((1 - P / S.axial) * P - S.shear) * k)) *
              (C1 * sin (k * ξ) + C2 * (1 - cos (k * ξ))) := by ring
      _ = δZab * (1 - P / S.axial) * ξ - S.bending * C2 * k +
            S.bending * (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ)) := by
              rw [mul_div_cancel₀ _ hP0, hcoef]; ring
  have hlin_c : ContDiffOn ℝ 2 (fun ξ ↦ k * ξ) (I0 L) := contDiffOn_const.mul contDiffOn_id
  have hφC : ContDiffOn ℝ 2 δφ (I0 L) :=
    ((contDiffOn_const.add (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn hlin_c))).add
      (contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hlin_c))).congr fun _ _ ↦ rfl
  refine ⟨δxs, δzs, δφ, differentiableOn_const 0, fun ξ _ ↦ (hdz_at ξ).differentiableWithinAt, hφC,
    fun ξ hξ ↦ ⟨(hasDerivWithinAt_const ξ (I0 L) (0 : ℝ)).derivWithin (hud ξ hξ),
      (hdz_at ξ).derivWithin (hud ξ hξ), ?_⟩, rfl, by simp [δzs], fun _ ↦ rfl, hPzs, fun hC ↦ ?_⟩
  · rw [(hdφ_at ξ).derivWithin (hud ξ hξ), hPzs ξ]; field_simp [hEI0]; ring
  · by_contra! h0
    have hd0_zero : HasDerivWithinAt δφ 0 (I0 L) 0 :=
      (hasDerivWithinAt_const 0 (I0 L) (0 : ℝ)).congr (fun s hs ↦ h0 s hs) (h0 0 h0_m)
    have hC2k : -C1 * k * sin (k * 0) + C2 * k * cos (k * 0) = 0 := by
      rw [← (hdφ_at 0).derivWithin (hud 0 h0_m), hd0_zero.derivWithin (hud 0 h0_m)]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add] at hC2k
    have hC2 : C2 = 0 := (mul_eq_zero.mp hC2k).resolve_right hk0
    have hC1_ne : C1 ≠ 0 := hC.elim id fun h2 ↦ False.elim (h2 hC2)
    let ξ1 := min L (Real.pi / (4 * k))
    have hξ1_pos : 0 < ξ1 := lt_min hL (div_pos Real.pi_pos (by positivity))
    have hξ1_mem : ξ1 ∈ I0 L := ⟨hξ1_pos.le, min_le_left _ _⟩
    have hkξ1_le : k * ξ1 ≤ Real.pi / 4 := by
      calc k * ξ1 ≤ k * (Real.pi / (4 * k)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hk_pos.le
        _ = Real.pi / 4 := by field_simp [hk0]
    have hsin_pos : 0 < sin (k * ξ1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcos_ne : cos (k * ξ1) - 1 ≠ 0 := by
      have h2 := z_cos_two_mul_sub_one (k * ξ1 / 2)
      rw [show 2 * (k * ξ1 / 2) = k * ξ1 by ring] at h2
      rw [h2]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin_pos.ne')
    have hdiff : δφ ξ1 - δφ 0 = C1 * (cos (k * ξ1) - 1) := by
      dsimp only [δφ]; rw [hC2]; simp only [mul_zero, Real.cos_zero, zero_mul, add_zero]; ring
    rw [h0 ξ1 hξ1_mem, h0 0 h0_m, sub_self] at hdiff
    exact hC1_ne ((mul_eq_zero.mp hdiff.symm).resolve_right hcos_ne)

/-- Clamped-free oscillatory BVP equivalence for the Ziegler model (`0 < P < EA`,
`(1 - P / EA) P < GA_s`): a nontrivial `C^2` mode exists iff `cos (k L) = 0` (line 3595). -/
theorem zieglerClampedFree_nontrivial_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hP : 0 < P) (hP_ax : P < S.axial)
    (hP_sh : (1 - P / S.axial) * P < S.shear) :
    (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
      ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
      LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∧
      ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
    cos (zieglerWavenumber S P * L) = 0 := by
  let k := zieglerWavenumber S P; have hud := uniqueDiffOn_Icc hL
  have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩; have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hk_pos, _, _⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
  have hlin_k (s : ℝ) : HasDerivWithinAt (fun r ↦ k * r) k (I0 L) s :=
    ((hasDerivWithinAt_id s (I0 L)).const_mul k).congr_deriv (mul_one k)
  refine ⟨fun ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩ ↦ ?_, fun hcosL ↦ ?_⟩
  · rw [LinearClampedFreeBC_def] at hbc; obtain ⟨hx0, hz0, hφ0, hZ0, hM⟩ := hbc
    obtain ⟨C1, C2, hsol⟩ := (zieglerSecondOrderODE_oscillatory_iff hS hL hP hP_ax hP_sh hφ).mp
      (zieglerSecondOrderODE_of_linearized hS hL hP_sh.ne hz hlin)
    have hC1 : C1 = 0 := by
      have h := hsol 0 h0_m
      simp only [hφ0, hZ0, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h
      rw [neg_zero, zero_div, zero_add] at h; exact h.symm
    have hdL : ∂[L](δφ) L = C2 * k * cos (k * L) :=
      (((((hlin_k L).cos.const_mul C1).const_add (-δZab / P)).fun_add
        ((hlin_k L).sin.const_mul C2)).congr_deriv (by rw [hC1]; ring)
        |>.congr (fun r hr ↦ hsol r hr) (hsol L hL_m)).derivWithin (hud L hL_m)
    have hdL0 : ∂[L](δφ) L = 0 := by rw [(hlin L hL_m).2.2, hM, hZ0]; ring
    rw [hdL] at hdL0
    have hC2_ne : C2 ≠ 0 := fun hC2 ↦ z_not_nontrivial_of_zero_φ hL hx hz hlin hx0 hz0 hZ0
      (fun s hs ↦ by rw [hsol s hs, hZ0, hC1, hC2]; ring) hnt
    exact (mul_eq_zero.mp hdL0).resolve_left (mul_ne_zero hC2_ne hk_pos.ne')
  · obtain ⟨δxs, δzs, δφ, hx, hz, hφ, hlin, hx0, hz0, hφ_eq, hPzs, hnt⟩ :=
      z_oscillatory_mode_construct hS hL hP hP_ax hP_sh 0 0 1
    obtain ⟨ξ, hξ, hφ_ne⟩ := hnt (Or.inr one_ne_zero)
    refine ⟨0, -S.bending * 1 * k, δxs, δzs, δφ, hx, hz, hφ, hlin, ?_, ξ, hξ, Or.inr (Or.inr hφ_ne)⟩
    rw [LinearClampedFreeBC_def]
    refine ⟨hx0, hz0, by simp [hφ_eq], rfl, ?_⟩
    have hL_eq := hPzs L
    change _ = _ + S.bending * (-0 * k * sin (k * L) + 1 * k * cos (k * L)) at hL_eq
    rw [hcosL] at hL_eq; linarith

/-- Simply supported oscillatory BVP equivalence for the Ziegler model (`0 < P < EA`,
`(1 - P / EA) P < GA_s`): a nontrivial `C^2` mode exists iff `sin (k L) = 0` (line 3602). -/
theorem zieglerSimplySupported_nontrivial_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hP : 0 < P) (hP_ax : P < S.axial)
    (hP_sh : (1 - P / S.axial) * P < S.shear) :
    (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
      ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
      LinearSimplySupportedBC L δZab δMab δxs δzs ∧
      ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
    sin (zieglerWavenumber S P * L) = 0 := by
  let k := zieglerWavenumber S P; have hud := uniqueDiffOn_Icc hL; have hP0 := hP.ne'
  have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩; have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hk_pos, _, _⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
  have hlin_k (s : ℝ) : HasDerivWithinAt (fun r ↦ k * r) k (I0 L) s :=
    ((hasDerivWithinAt_id s (I0 L)).const_mul k).congr_deriv (mul_one k)
  refine ⟨fun ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩ ↦ ?_, fun hsinL ↦ ?_⟩
  · rw [LinearSimplySupportedBC_def] at hbc; obtain ⟨hx0, hz0, hzL, hZ0, hM0⟩ := hbc
    obtain ⟨C1, C2, hsol⟩ := (zieglerSecondOrderODE_oscillatory_iff hS hL hP hP_ax hP_sh hφ).mp
      (zieglerSecondOrderODE_of_linearized hS hL hP_sh.ne hz hlin)
    have hd (s) (hs : s ∈ I0 L) : ∂[L](δφ) s = -C1 * k * sin (k * s) + C2 * k * cos (k * s) :=
      (((((hlin_k s).cos.const_mul C1).const_add (-δZab / P)).fun_add
        ((hlin_k s).sin.const_mul C2)).congr_deriv (by ring)
        |>.congr (fun r hr ↦ hsol r hr) (hsol s hs)).derivWithin (hud s hs)
    have hd0 : ∂[L](δφ) 0 = 0 := by rw [(hlin 0 h0_m).2.2, hz0, hM0, hZ0]; ring
    have hdL : ∂[L](δφ) L = 0 := by rw [(hlin L hL_m).2.2, hzL, hM0, hZ0]; ring
    have hC2 : C2 = 0 := by
      have h := hd 0 h0_m
      simp only [hd0, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hk_pos.ne'
    have hC1_ne : C1 ≠ 0 := fun hC1 ↦ z_not_nontrivial_of_zero_φ hL hx hz hlin hx0 hz0 hZ0
      (fun s hs ↦ by rw [hsol s hs, hZ0, hC1, hC2]; ring) hnt
    have hL_eq := hd L hL_m; rw [hdL, hC2] at hL_eq
    have hm : -C1 * k * sin (k * L) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (neg_ne_zero.mpr hC1_ne) hk_pos.ne')
  · obtain ⟨δxs, δzs, δφ, hx, hz, hφ, hlin, hx0, hz0, _, hPzs, hnt⟩ :=
      z_oscillatory_mode_construct hS hL hP hP_ax hP_sh 0 1 0
    obtain ⟨ξ, hξ, hφ_ne⟩ := hnt (Or.inl one_ne_zero)
    have hzL : P * δzs L = 0 := by
      have hL_eq := hPzs L
      change P * δzs L = 0 * (1 - P / S.axial) * L - S.bending * 0 * k +
        S.bending * (-1 * k * sin (k * L) + 0 * k * cos (k * L)) at hL_eq
      rw [hsinL] at hL_eq; linarith
    refine ⟨0, 0, δxs, δzs, δφ, hx, hz, hφ, ?_, ?_, ξ, hξ, Or.inr (Or.inr hφ_ne)⟩
    · simpa only [mul_zero, zero_mul, neg_zero] using hlin
    · rw [LinearSimplySupportedBC_def]
      exact ⟨hx0, hz0, (mul_eq_zero.mp hzL).resolve_left hP0, rfl, rfl⟩

/-- Clamped-clamped oscillatory BVP equivalence for the Ziegler model (`0 < P < EA`,
`(1 - P / EA) P < GA_s`): a nontrivial `C^2` mode exists iff `cos (k L) = 1` (line 3610) or
`2 k sin (k L / 2) = ((1 - P / EA) P L / EI) cos (k L / 2)`. -/
theorem zieglerClampedClamped_nontrivial_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hP : 0 < P) (hP_ax : P < S.axial)
    (hP_sh : (1 - P / S.axial) * P < S.shear) :
    let k := zieglerWavenumber S P
    (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
      ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ZieglerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
      LinearClampedClampedBC L δxs δzs δφ ∧
      ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
    cos (k * L) = 1 ∨
      2 * k * sin (k * L / 2) = (1 - P / S.axial) * P * L / S.bending * cos (k * L / 2) := by
  intro k; have hud := uniqueDiffOn_Icc hL; have hEI0 := S.bending_ne_zero hS; have hP0 := hP.ne'
  have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩; have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hk_pos, _, _⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
  have hk0 : k ≠ 0 := hk_pos.ne'
  have hlin_k (s : ℝ) : HasDerivWithinAt (fun r ↦ k * r) k (I0 L) s :=
    ((hasDerivWithinAt_id s (I0 L)).const_mul k).congr_deriv (mul_one k)
  set x := k * L / 2; have hkL : k * L = 2 * x := by dsimp only [x]; ring
  have hcos1_iff : cos (k * L) = 1 ↔ sin x = 0 := by
    rw [hkL]; constructor
    · intro hc; have h := z_cos_two_mul_sub_one x; rw [hc] at h
      exact sq_eq_zero_iff.mp (by linarith)
    · intro hs; have h := z_cos_two_mul_sub_one x; rw [hs] at h; linarith
  rw [hcos1_iff]
  refine ⟨fun ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · rw [LinearClampedClampedBC_def] at hbc; obtain ⟨hx0, hz0, hφ0, hzL, hφL⟩ := hbc
    obtain ⟨C1, C2, hsol⟩ := (zieglerSecondOrderODE_oscillatory_iff hS hL hP hP_ax hP_sh hφ).mp
      (zieglerSecondOrderODE_of_linearized hS hL hP_sh.ne hz hlin)
    have hd (s) (hs : s ∈ I0 L) : ∂[L](δφ) s = -C1 * k * sin (k * s) + C2 * k * cos (k * s) :=
      (((((hlin_k s).cos.const_mul C1).const_add (-δZab / P)).fun_add
        ((hlin_k s).sin.const_mul C2)).congr_deriv (by ring)
        |>.congr (fun r hr ↦ hsol r hr) (hsol s hs)).derivWithin (hud s hs)
    have hZ_eq : δZab = P * C1 := by
      have h0_eq := hsol 0 h0_m; rw [neg_div] at h0_eq
      simp only [hφ0, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h0_eq
      have hdiv : δZab / P = C1 := by linarith
      rw [div_eq_iff hP0] at hdiv; linarith
    have hC_ne : C1 ≠ 0 ∨ C2 ≠ 0 := by
      by_contra! hC0
      exact z_not_nontrivial_of_zero_φ hL hx hz hlin hx0 hz0 (by rw [hZ_eq, hC0.1, mul_zero])
        (fun s hs ↦ by rw [hsol s hs, hZ_eq, hC0.1, hC0.2]; ring) hnt
    by_cases hsin : sin x = 0
    · exact Or.inl hsin
    · right
      have he1 : C1 * sin x - C2 * cos x = 0 := by
        have hL_eq := hsol L hL_m
        rw [hφL, hZ_eq, neg_div, mul_div_cancel_left₀ _ hP0] at hL_eq
        change 0 = -C1 + C1 * cos (k * L) + C2 * sin (k * L) at hL_eq
        have he1_raw : C1 * (cos (2 * x) - 1) + C2 * sin (2 * x) = 0 := by
          rw [hkL] at hL_eq; linarith
        rw [z_cos_two_mul_sub_one, z_sin_two_mul_eq] at he1_raw
        have hm : -2 * sin x * (C1 * sin x - C2 * cos x) = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) hsin)
      have hd0_eq : S.bending * ∂[L](δφ) 0 = -δMab := by
        rw [(hlin 0 h0_m).2.2, hz0, mul_div_cancel₀ _ hEI0]; ring
      have hdL_eq : S.bending * ∂[L](δφ) L = -δMab - δZab * (1 - P / S.axial) * L := by
        rw [(hlin L hL_m).2.2, hzL, mul_div_cancel₀ _ hEI0]; ring
      have he2 : P * (1 - P / S.axial) * L * C1 -
          2 * S.bending * k * sin x * (C1 * cos x + C2 * sin x) = 0 := by
        have hdiff : S.bending * (∂[L](δφ) L - ∂[L](δφ) 0) + P * C1 * (1 - P / S.axial) * L = 0 :=
          by rw [← hZ_eq]; linarith [hd0_eq, hdL_eq]
        rw [hd L hL_m, hd 0 h0_m, hkL] at hdiff
        simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add] at hdiff
        have hdiff' : S.bending * (-C1 * k * sin (2 * x) + C2 * k * (cos (2 * x) - 1)) +
            P * C1 * (1 - P / S.axial) * L = 0 := by linarith
        rw [z_cos_two_mul_sub_one, z_sin_two_mul_eq] at hdiff'; linarith
      have hC1_ne : C1 ≠ 0 := by
        intro hC1; have he2' := he2; rw [hC1] at he2'
        have hm : -2 * S.bending * k * C2 * sin x ^ 2 = 0 := by linarith
        have hC2_0 : C2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right
          (pow_ne_zero 2 hsin))).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hEI0) hk0)
        exact hC_ne.elim (· hC1) (· hC2_0)
      have hdet : (2 * S.bending * k * sin x - (1 - P / S.axial) * P * L * cos x) * C1 = 0 := by
        linear_combination -2 * S.bending * k * C1 * sin x * Real.sin_sq_add_cos_sq x -
          cos x * he2 + 2 * S.bending * k * sin x ^ 2 * he1
      have hzero := (mul_eq_zero.mp hdet).resolve_right hC1_ne
      field_simp [hEI0]; linarith
  · rcases hcond with hsin | hsec
    · obtain ⟨δxs, δzs, δφ, hx, hz, hφ, hlin, hx0, hz0, hφ_eq, hPzs, hnt⟩ :=
        z_oscillatory_mode_construct hS hL hP hP_ax hP_sh 0 0 1
      obtain ⟨ξ, hξ, hφ_ne⟩ := hnt (Or.inr one_ne_zero)
      have hφL : δφ L = 0 := by
        rw [hφ_eq L]; change -0 / P + 0 * cos (k * L) + 1 * sin (k * L) = 0
        rw [hkL, z_sin_two_mul_eq, hsin]; ring
      have hPzL : P * δzs L = 0 := by
        have hL_eq := hPzs L
        change P * δzs L = 0 * (1 - P / S.axial) * L - S.bending * 1 * k +
          S.bending * (-0 * k * sin (k * L) + 1 * k * cos (k * L)) at hL_eq
        rw [hcos1_iff.mpr hsin] at hL_eq; linarith
      refine ⟨0, -S.bending * 1 * k, δxs, δzs, δφ, hx, hz, hφ, hlin, ?_,
        ξ, hξ, Or.inr (Or.inr hφ_ne)⟩
      rw [LinearClampedClampedBC_def]
      exact ⟨hx0, hz0, by simp [hφ_eq], (mul_eq_zero.mp hPzL).resolve_left hP0, hφL⟩
    · obtain ⟨δxs, δzs, δφ, hx, hz, hφ, hlin, hx0, hz0, hφ_eq, hPzs, hnt⟩ :=
        z_oscillatory_mode_construct hS hL hP hP_ax hP_sh (P * cos x) (cos x) (sin x)
      have hcs_ne : cos x ≠ 0 ∨ sin x ≠ 0 := by
        by_contra! h0; have h1 := Real.sin_sq_add_cos_sq x; rw [h0.1, h0.2] at h1; norm_num at h1
      obtain ⟨ξ, hξ, hφ_ne⟩ := hnt hcs_ne
      have hφ0 : δφ 0 = 0 := by rw [hφ_eq 0, neg_div, mul_div_cancel_left₀ _ hP0]; simp
      have hφL : δφ L = 0 := by
        rw [hφ_eq L, neg_div, mul_div_cancel_left₀ _ hP0]
        change -cos x + cos x * cos (k * L) + sin x * sin (k * L) = 0; rw [hkL]
        calc -cos x + cos x * cos (2 * x) + sin x * sin (2 * x)
            = cos x * (cos (2 * x) - 1) + sin x * sin (2 * x) := by ring
          _ = 0 := by rw [z_cos_two_mul_sub_one, z_sin_two_mul_eq]; ring
      have hPzL : P * δzs L = 0 := by
        have hL_eq := hPzs L
        change P * δzs L = P * cos x * (1 - P / S.axial) * L - S.bending * sin x * k +
          S.bending * (-cos x * k * sin (k * L) + sin x * k * cos (k * L)) at hL_eq
        rw [hkL] at hL_eq
        have h2k : S.bending * (2 * k * sin x) = (1 - P / S.axial) * P * L * cos x := by
          rw [hsec]; field_simp [hEI0]
        calc P * δzs L
            = P * cos x * (1 - P / S.axial) * L +
                S.bending * k * (-cos x * sin (2 * x) + sin x * (cos (2 * x) - 1)) := by
                  linarith [hL_eq]
          _ = P * cos x * (1 - P / S.axial) * L -
                S.bending * (2 * k * sin x) * (sin x ^ 2 + cos x ^ 2) := by
                  rw [z_cos_two_mul_sub_one, z_sin_two_mul_eq]; ring
          _ = 0 := by rw [Real.sin_sq_add_cos_sq, h2k]; ring
      refine ⟨P * cos x, -S.bending * sin x * k, δxs, δzs, δφ, hx, hz, hφ, hlin, ?_,
        ξ, hξ, Or.inr (Or.inr hφ_ne)⟩
      rw [LinearClampedClampedBC_def]
      exact ⟨hx0, hz0, hφ0, (mul_eq_zero.mp hPzL).resolve_left hP0, hφL⟩

/-- For `0 < P < EA`, `(1 - P / EA) P < GA_s`, and `k L / 2 ∈ (0, π)`, the secondary clamped-clamped
branch has no root in the Ziegler model, proving `k = 2 π / L` (`cos (k L) = 1`) is minimal. -/
theorem zieglerClampedClamped_no_secondary_root {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hP : 0 < P) (hP_ax : P < S.axial)
    (hP_sh : (1 - P / S.axial) * P < S.shear)
    (hx : zieglerWavenumber S P * L / 2 ∈ Ioo 0 Real.pi) :
    let k := zieglerWavenumber S P
    2 * k * sin (k * L / 2) ≠ (1 - P / S.axial) * P * L / S.bending * cos (k * L / 2) ∧
      tan (k * L / 2) ≠ (1 - P / S.axial) * P * L / (2 * k * S.bending) := by
  intro k; obtain ⟨hk_pos, hk_sq, _⟩ := zieglerWavenumber_pos_and_sq hS hP hP_ax hP_sh
  have hk0 := hk_pos.ne'; have hEI0 := S.bending_ne_zero hS
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  set q := (1 - P / S.axial) * P; set c := 1 - q / S.shear; set x := k * L / 2
  have hq_pos : 0 < q := mul_pos (sub_pos.mpr ((div_lt_one hEA).mpr hP_ax)) hP
  have hc_pos : 0 < c := sub_pos.mpr ((div_lt_one hGA).mpr hP_sh)
  have hc_lt_one : c < 1 := by dsimp [c]; linarith [div_pos hq_pos hGA]
  have hrhs_tan : q * L / (2 * k * S.bending) = c * x := by
    dsimp only [c, x, q] at hk_sq ⊢
    have h2 : 2 * k * S.bending * k = 2 * (q / c) := by rw [← hk_sq]; ring
    calc q * L / (2 * k * S.bending)
        = q * L * k / (2 * k * S.bending * k) := by field_simp [hk0, hEI0]
      _ = c * (k * L / 2) := by rw [h2]; field_simp [hc_pos.ne', hq_pos.ne']
  have hrhs_cos : q * L / S.bending = 2 * k * (c * x) := by
    have hk0' : k ≠ 0 := hk0
    have h1 : q * L / S.bending = 2 * k * (q * L / (2 * k * S.bending)) := by
      field_simp [hk0', hEI0]
    rw [h1, hrhs_tan]
  change 2 * k * sin x ≠ q * L / S.bending * cos x ∧ tan x ≠ q * L / (2 * k * S.bending)
  rw [hrhs_tan, hrhs_cos]
  have hcx_pos : 0 < c * x := mul_pos hc_pos hx.1
  have hcx_lt : c * x < x := by nlinarith [hx.1, hc_lt_one]
  have hsin_pos : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rcases lt_trichotomy x (Real.pi / 2) with hlt | heq | hgt
  · have hcos_pos : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hlt⟩
    have htan_gt : c * x < tan x := hcx_lt.trans (Real.lt_tan hx.1 hlt)
    refine ⟨?_, htan_gt.ne'⟩
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan_gt
    exact (by nlinarith [htan_gt, hk_pos] : 2 * k * (c * x) * cos x < 2 * k * sin x).ne'
  · rw [heq, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.tan_pi_div_two]
    rw [heq] at hcx_pos; simp only [mul_one, mul_zero]
    exact ⟨(by positivity : 0 < 2 * k).ne', hcx_pos.ne⟩
  · have hcos_neg : cos x < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos, hx.2])
    have htan_neg : tan x < 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_neg_of_pos_of_neg hsin_pos hcos_neg
    have hprod_neg : 2 * k * (c * x) * cos x < 0 := mul_neg_of_pos_of_neg (by positivity) hcos_neg
    exact ⟨(hprod_neg.trans (by positivity)).ne', (htan_neg.trans hcx_pos).ne⟩

end Papers.arxiv_2410_04915
