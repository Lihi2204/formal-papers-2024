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

public import Papers.arxiv_2410_04915.ReissnerVariational

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Reissner-Haringx Column Bifurcation and Compressive Buckling Analysis

Analytical bifurcation and compressive buckling theory of axially loaded planar Reissner columns
under standard Lean axioms for Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara
Bonvissuto, *Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v3`, Section 5.1 and Appendix C.1–C.2.2).

## Main declarations (`namespace Papers.arxiv_2410_04915`)

* **Fundamental uniform axial solution and support boundary conditions**:
  `fundamentalXs`, `fundamentalZs`, `fundamentalPhi`, `ClampedFreeBC`, `SimplySupportedBC`,
  `ClampedClampedBC`, `clampedFreeBC_of_rightEndBC`, `fundamental_reissnerFirstOrderODE`,
  `fundamental_satisfies_support_bcs`.
* **Linearized Reissner perturbation system, 2nd-order ODE, and regime solutions**:
  `ReissnerLinearizedODE`, `LinearClampedFreeBC`, `LinearSimplySupportedBC`,
  `LinearClampedClampedBC`, `reissnerLinearizedODE_of_curve`, `reissnerLinearized_δxs_eq_zero`,
  `reissnerSecondOrderODE_of_linearized`, `reissnerWavenumber`,
  `reissnerSecondOrderODE_oscillatory_iff`, `reissnerSecondOrderODE_hyperbolic_iff`,
  `reissnerHyperbolic_trivial_of_bcs`, `reissnerDegenerate_solutions`.
* **Support eigenvalue conditions, Haringx critical load/strain, and asymptotics**:
  `reissnerClampedFree_nontrivial_iff`, `reissnerSimplySupported_nontrivial_iff`,
  `reissnerClampedClamped_nontrivial_iff`, `reissnerOscillatory_of_compression`,
  `reissnerClampedClamped_no_secondary_root_in_compression`,
  `reissnerCompressiveBifurcation_iff_haringxEq`, `reissnerCritLoad`, `reissnerCritStrain`,
  `kirchhoffCritLoad`, `kirchhoffCritStrain`, `reissnerCritLoad_eq_haringx`,
  `reissner_and_kirchhoff_critStrain_eq_slenderness`, `reissnerCritLoad_root_and_le`,
  `reissner_euler_kirchhoff_ordering`, `reissnerCritStrain_tendsto_slender`,
  `reissnerCritStrain_tendsto_stocky`, `reissnerCritLoad_tendsto_kirchhoff`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open MeasureTheory Set Filter Topology
open Real (cos sin tan exp sqrt)

local notation:max "I0" => Icc (0 : ℝ)
local notation:max "∂[" L "](" f ")" => derivWithin f (Icc (0 : ℝ) L)

private lemma c2_to_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {g : E → ℝ} (h : ContDiffOn ℝ 2 g s) : ContDiffOn ℝ 1 g s := h.of_le (by norm_num)

/-! ### Fundamental uniform axial solution and support boundary conditions -/

/-- Fundamental horizontal centerline coordinate `x_{s0}(ξ) = (1 - P / EA) ξ` under axial load. -/
def fundamentalXs (S : SectionStiffness) (P ξ : ℝ) : ℝ := (1 - P / S.axial) * ξ
theorem fundamentalXs_def (S : SectionStiffness) (P : ℝ) :
    fundamentalXs S P = fun ξ ↦ (1 - P / S.axial) * ξ := by rfl
@[simp, grind =] theorem fundamentalXs_apply (S : SectionStiffness) (P ξ : ℝ) :
    fundamentalXs S P ξ = (1 - P / S.axial) * ξ := by rfl

/-- Fundamental zero lateral centerline coordinate `z_{s0}(ξ) = 0`. -/
def fundamentalZs : ℝ → ℝ := fun _ ↦ 0
theorem fundamentalZs_def : fundamentalZs = fun _ ↦ 0 := by rfl
@[simp, grind =] theorem fundamentalZs_apply (ξ : ℝ) : fundamentalZs ξ = 0 := by rfl

/-- Fundamental zero cross-sectional rotation `φ_0(ξ) = 0`. -/
def fundamentalPhi : ℝ → ℝ := fun _ ↦ 0
theorem fundamentalPhi_def : fundamentalPhi = fun _ ↦ 0 := by rfl
@[simp, grind =] theorem fundamentalPhi_apply (ξ : ℝ) : fundamentalPhi ξ = 0 := by rfl

/-- Support boundary conditions of an axially loaded column clamped at `ξ = 0` and free at `L`. -/
def ClampedFreeBC (L P Xab Zab Mab : ℝ) (xs zs φ : ℝ → ℝ) : Prop :=
  xs 0 = 0 ∧ Xab = P ∧ zs 0 = 0 ∧ φ 0 = 0 ∧ Zab = 0 ∧ Mab = P * zs L
theorem ClampedFreeBC_def (L P Xab Zab Mab : ℝ) (xs zs φ : ℝ → ℝ) :
    ClampedFreeBC L P Xab Zab Mab xs zs φ =
      (xs 0 = 0 ∧ Xab = P ∧ zs 0 = 0 ∧ φ 0 = 0 ∧ Zab = 0 ∧ Mab = P * zs L) := by rfl

/-- Support boundary conditions of an axially loaded simply supported (pin-ended) column. -/
def SimplySupportedBC (L P Xab Zab Mab : ℝ) (xs zs : ℝ → ℝ) : Prop :=
  xs 0 = 0 ∧ Xab = P ∧ zs 0 = 0 ∧ zs L = 0 ∧ Zab = 0 ∧ Mab = 0
theorem SimplySupportedBC_def (L P Xab Zab Mab : ℝ) (xs zs : ℝ → ℝ) :
    SimplySupportedBC L P Xab Zab Mab xs zs =
      (xs 0 = 0 ∧ Xab = P ∧ zs 0 = 0 ∧ zs L = 0 ∧ Zab = 0 ∧ Mab = 0) := by rfl

/-- Support boundary conditions of an axially loaded column clamped at both ends. -/
def ClampedClampedBC (L P Xab : ℝ) (xs zs φ : ℝ → ℝ) : Prop :=
  xs 0 = 0 ∧ Xab = P ∧ zs 0 = 0 ∧ φ 0 = 0 ∧ zs L = 0 ∧ φ L = 0
theorem ClampedClampedBC_def (L P Xab : ℝ) (xs zs φ : ℝ → ℝ) :
    ClampedClampedBC L P Xab xs zs φ =
      (xs 0 = 0 ∧ Xab = P ∧ zs 0 = 0 ∧ φ 0 = 0 ∧ zs L = 0 ∧ φ L = 0) := by rfl

/-- Global equilibrium transformation of right-end static conditions `X_ba = -P, Z_ba = 0, M_ba = 0`
into `ClampedFreeBC` under zero distributed loads. -/
theorem clampedFreeBC_of_rightEndBC {L P Xab Zab Mab : ℝ} {xs zs φ N Q M : ℝ → ℝ}
    (hL : 0 ≤ L) (hx0 : xs 0 = 0) (hz0 : zs 0 = 0) (hφ0 : φ 0 = 0)
    (hint : ReissnerIntEquilibrium Xab Zab Mab L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      xs zs φ N Q M) (hright : ReissnerRightEndBC (-P) 0 0 L φ N Q M) :
    ClampedFreeBC L P Xab Zab Mab xs zs φ := by
  rw [ReissnerIntEquilibrium_def] at hint; rw [ReissnerRightEndBC_def] at hright
  obtain ⟨hNL, hQL, hML⟩ := hint L ⟨hL, le_rfl⟩; obtain ⟨hr1, hr2, hr3⟩ := hright
  have hFx := reissnerIntNormal_cos_add_shear_sin Xab Zab 0 0 (φ L)
  have hFz := neg_reissnerIntNormal_sin_add_shear_cos Xab Zab 0 0 (φ L)
  simp only [loadResultant_zero_fn, distMomentResultant_zero_loads, intBendingMoment_def,
    add_zero, hx0, hz0, sub_zero] at hNL hQL hML hFx hFz
  rw [hNL, hQL] at hr1 hr2
  have hX : Xab = P := by linarith
  have hZ : Zab = 0 := by linarith
  rw [hX, hZ] at hML; exact ⟨hx0, hX, hz0, hφ0, hZ, by linarith⟩

/-- The fundamental straight axial solution satisfies `ReissnerFirstOrderODE` on `[0, L]`. -/
theorem fundamental_reissnerFirstOrderODE (S : SectionStiffness) (P : ℝ) {L : ℝ} (hL : 0 < L) :
    ReissnerFirstOrderODE S P 0 0 L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fundamentalXs S P) fundamentalZs fundamentalPhi := by
  have hud := uniqueDiffOn_Icc hL; rw [ReissnerFirstOrderODE_def]; intro ξ hξ
  have hdx : ∂[L](fundamentalXs S P) ξ = 1 - P / S.axial := by
    rw [fundamentalXs_def]
    exact (((hasDerivWithinAt_id ξ (I0 L)).const_mul (1 - P / S.axial)).congr_deriv
      (mul_one _)).derivWithin (hud ξ hξ)
  have hdz : ∂[L](fundamentalZs) ξ = 0 := by
    rw [fundamentalZs_def]; exact (hasDerivWithinAt_const ξ (I0 L) 0).derivWithin (hud ξ hξ)
  have hdφ : ∂[L](fundamentalPhi) ξ = 0 := by
    rw [fundamentalPhi_def]; exact (hasDerivWithinAt_const ξ (I0 L) 0).derivWithin (hud ξ hξ)
  simp only [hdx, hdz, hdφ, fundamentalXs_apply, fundamentalZs_apply, fundamentalPhi_apply,
    loadResultant_zero_fn, distMomentResultant_zero_loads, Real.cos_zero, Real.sin_zero]
  exact ⟨by ring, by ring, by ring⟩

/-- For `S.IsPositive` and `0 < L`, the fundamental uniform axial solution satisfies differential
and integrated equilibrium, static end conditions, and all three support boundary conditions. -/
theorem fundamental_satisfies_support_bcs {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) (P : ℝ) :
    let xs := fundamentalXs S P; let zs := fundamentalZs; let φ := fundamentalPhi
    let z0 : ℝ → ℝ := fun _ ↦ 0
    let N := reissnerNormalForceOn S L xs zs φ; let Q := reissnerShearForceOn S L xs zs φ
    let M := bendingMomentOn S L φ
    ReissnerFirstOrderODE S P 0 0 L z0 z0 z0 xs zs φ ∧
      ReissnerIntEquilibrium P 0 0 L z0 z0 z0 xs zs φ N Q M ∧
      ReissnerDiffEquilibrium L z0 z0 z0 xs zs φ N Q M ∧
      ReissnerLeftEndBC P 0 0 φ N Q M ∧ ReissnerRightEndBC (-P) 0 0 L φ N Q M ∧
      ClampedFreeBC L P P 0 0 xs zs φ ∧ SimplySupportedBC L P P 0 0 xs zs ∧
      ClampedClampedBC L P P xs zs φ := by
  intro xs zs φ z0 N Q M; have hode := fundamental_reissnerFirstOrderODE S P hL
  have hint := (reissnerIntEquilibrium_iff_firstOrderODE hS P 0 0 L z0 z0 z0 xs zs φ).mpr hode
  have hint_eq := hint; rw [ReissnerIntEquilibrium_def] at hint_eq
  have hx1 : ContDiffOn ℝ 1 xs (I0 L) := contDiffOn_const.mul contDiffOn_id
  have hz1 : ContDiffOn ℝ 1 z0 (I0 L) := contDiffOn_const
  have hN1 : ContDiffOn ℝ 1 N (I0 L) := (contDiffOn_const (c := -P)).congr fun ξ hξ ↦ by
    dsimp [N]; rw [(hint_eq ξ hξ).1, reissnerIntNormal_def]; simp [z0, φ]
  have hQ1 : ContDiffOn ℝ 1 Q (I0 L) := hz1.congr fun ξ hξ ↦ by
    dsimp [Q]; rw [(hint_eq ξ hξ).2.1, reissnerIntShear_def]; simp [z0, φ]
  have hM1 : ContDiffOn ℝ 1 M (I0 L) := hz1.congr fun ξ hξ ↦ by
    dsimp [M]; rw [(hint_eq ξ hξ).2.2, intBendingMoment_def]; simp [z0, xs, zs]
  have hdbc := (reissnerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium P 0 0 hL
    continuousOn_const continuousOn_const continuousOn_const hx1 contDiffOn_const
    contDiffOn_const hN1 hQ1 hM1).mpr hint
  have hright : ReissnerRightEndBC (-P) 0 0 L φ N Q M := by
    obtain ⟨hNL, hQL, hML⟩ := hint_eq L ⟨hL.le, le_rfl⟩; rw [ReissnerRightEndBC_def]
    dsimp only [N, Q, M]
    simp [hNL, hQL, hML, z0, xs, zs, φ, reissnerIntNormal_def, reissnerIntShear_def,
      intBendingMoment_def]
  exact ⟨hode, hint, hdbc.1, hdbc.2, hright, by simp [ClampedFreeBC_def, xs, zs, φ],
    by simp [SimplySupportedBC_def, xs, zs], by simp [ClampedClampedBC_def, xs, zs, φ]⟩

/-! ### Linearized Reissner perturbation system and second-order ODE reduction -/

/-- Linearized first-order Reissner perturbation equations around the fundamental solution. -/
def ReissnerLinearizedODE (S : SectionStiffness) (L P δZab δMab : ℝ)
    (δxs δzs δφ : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L,
    derivWithin δxs (Icc 0 L) ξ = 0 ∧
    derivWithin δzs (Icc 0 L) ξ = -(P * δφ ξ + δZab) / S.shear - (1 - P / S.axial) * δφ ξ ∧
    derivWithin δφ (Icc 0 L) ξ = (-δMab + P * δzs ξ - δZab * (1 - P / S.axial) * ξ) / S.bending
theorem ReissnerLinearizedODE_def (S L P δZab δMab δxs δzs δφ) :
    ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ = ∀ ξ ∈ Icc 0 L,
      derivWithin δxs (Icc 0 L) ξ = 0 ∧
      derivWithin δzs (Icc 0 L) ξ = -(P * δφ ξ + δZab) / S.shear - (1 - P / S.axial) * δφ ξ ∧
      derivWithin δφ (Icc 0 L) ξ =
        (-δMab + P * δzs ξ - δZab * (1 - P / S.axial) * ξ) / S.bending := by rfl

/-- Linearized clamped-free boundary conditions. -/
def LinearClampedFreeBC (L P δZab δMab : ℝ) (δxs δzs δφ : ℝ → ℝ) : Prop :=
  δxs 0 = 0 ∧ δzs 0 = 0 ∧ δφ 0 = 0 ∧ δZab = 0 ∧ δMab = P * δzs L
theorem LinearClampedFreeBC_def (L P δZab δMab δxs δzs δφ) :
    LinearClampedFreeBC L P δZab δMab δxs δzs δφ =
      (δxs 0 = 0 ∧ δzs 0 = 0 ∧ δφ 0 = 0 ∧ δZab = 0 ∧ δMab = P * δzs L) := by rfl

/-- Linearized simply supported boundary conditions. -/
def LinearSimplySupportedBC (L δZab δMab : ℝ) (δxs δzs : ℝ → ℝ) : Prop :=
  δxs 0 = 0 ∧ δzs 0 = 0 ∧ δzs L = 0 ∧ δZab = 0 ∧ δMab = 0
theorem LinearSimplySupportedBC_def (L δZab δMab δxs δzs) :
    LinearSimplySupportedBC L δZab δMab δxs δzs =
      (δxs 0 = 0 ∧ δzs 0 = 0 ∧ δzs L = 0 ∧ δZab = 0 ∧ δMab = 0) := by rfl

/-- Linearized clamped-clamped boundary conditions. -/
def LinearClampedClampedBC (L : ℝ) (δxs δzs δφ : ℝ → ℝ) : Prop :=
  δxs 0 = 0 ∧ δzs 0 = 0 ∧ δφ 0 = 0 ∧ δzs L = 0 ∧ δφ L = 0
theorem LinearClampedClampedBC_def (L δxs δzs δφ) :
    LinearClampedClampedBC L δxs δzs δφ =
      (δxs 0 = 0 ∧ δzs 0 = 0 ∧ δφ 0 = 0 ∧ δzs L = 0 ∧ δφ L = 0) := by rfl

private lemma hasDerivAt_derivWithin_Icc {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ I0 L)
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

/-- Differentiating any `C^2` 1-parameter family `(xs_t, zs_t, φ_t)` of nonlinear
`ReissnerFirstOrderODE` solutions at `t = 0` around `(fundamentalXs S P, 0, 0)` with fixed axial
load `X_ab = P`, zero distributed loads, and `δz_s(0) = 0` yields `ReissnerLinearizedODE`. -/
theorem reissnerLinearizedODE_of_curve (S : SectionStiffness) {L P δZab δMab : ℝ} (hL : 0 < L)
    {xsF zsF φF : ℝ → ℝ → ℝ} {ZabF MabF : ℝ → ℝ}
    (hxC : ContDiffOn ℝ 2 (Function.uncurry xsF) (Set.univ ×ˢ Icc 0 L))
    (hzC : ContDiffOn ℝ 2 (Function.uncurry zsF) (Set.univ ×ˢ Icc 0 L))
    (hφC : ContDiffOn ℝ 2 (Function.uncurry φF) (Set.univ ×ˢ Icc 0 L))
    (h0 : ∀ ξ ∈ Icc 0 L, xsF 0 ξ = fundamentalXs S P ξ ∧ zsF 0 ξ = 0 ∧ φF 0 ξ = 0)
    (hZ0 : ZabF 0 = 0) (hdZ : HasDerivAt ZabF δZab 0) (hdM : HasDerivAt MabF δMab 0)
    (hdz0 : deriv (fun t ↦ zsF t 0) 0 = 0)
    (hsol : ∀ᶠ t in 𝓝 0, ReissnerFirstOrderODE S P (ZabF t) (MabF t) L
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (xsF t) (zsF t) (φF t)) :
    let δxs := fun ξ ↦ deriv (fun t ↦ xsF t ξ) 0
    let δzs := fun ξ ↦ deriv (fun t ↦ zsF t ξ) 0
    let δφ := fun ξ ↦ deriv (fun t ↦ φF t ξ) 0
    ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ := by
  intro δxs δzs δφ ξ hξ; have hmem0 : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hpar {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ I0 L))
      {s : ℝ} (hs : s ∈ I0 L) : HasDerivAt (fun t ↦ u t s) (deriv (fun t ↦ u t s) 0) 0 := by
    have h1 : ContDiffOn ℝ 1 (fun t ↦ u t s) Set.univ :=
      (c2_to_c1 hu).comp (contDiffOn_id.prodMk contDiffOn_const) fun t _ ↦ ⟨Set.mem_univ t, hs⟩
    exact ((contDiffOn_univ.mp h1).differentiable (by simp) 0).hasDerivAt
  have hφt : HasDerivAt (fun t ↦ φF t ξ) (δφ ξ) 0 := hpar hφC hξ
  have hcos := hφt.cos; have hsin := hφt.sin
  obtain ⟨hx_base, _, hφ_base⟩ := h0 ξ hξ; obtain ⟨hx0_base, _, _⟩ := h0 0 hmem0
  have hN : HasDerivAt (fun t ↦ -P * cos (φF t ξ) + ZabF t * sin (φF t ξ)) 0 0 :=
    ((hcos.const_mul (-P)).fun_add (hdZ.mul hsin)).congr_deriv (by simp [hφ_base, hZ0])
  have hQ : HasDerivAt (fun t ↦ P * sin (φF t ξ) + ZabF t * cos (φF t ξ))
      (P * δφ ξ + δZab) 0 :=
    ((hsin.const_mul P).fun_add (hdZ.mul hcos)).congr_deriv (by simp [hφ_base, hZ0])
  have hvx : HasDerivAt (fun t ↦
      (1 + (-P * cos (φF t ξ) + ZabF t * sin (φF t ξ)) / S.axial) * cos (φF t ξ) -
        (P * sin (φF t ξ) + ZabF t * cos (φF t ξ)) / S.shear * sin (φF t ξ)) 0 0 :=
    ((((hN.div_const S.axial).const_add 1).mul hcos).fun_sub
      ((hQ.div_const S.shear).mul hsin)).congr_deriv
      (by rw [hφ_base, hZ0]; simp only [Real.cos_zero, Real.sin_zero]; ring)
  have hvz : HasDerivAt (fun t ↦
      -(P * sin (φF t ξ) + ZabF t * cos (φF t ξ)) / S.shear * cos (φF t ξ) -
        (1 + (-P * cos (φF t ξ) + ZabF t * sin (φF t ξ)) / S.axial) * sin (φF t ξ))
      (-(P * δφ ξ + δZab) / S.shear - (1 - P / S.axial) * δφ ξ) 0 :=
    (((hQ.neg.div_const S.shear).mul hcos).fun_sub
      (((hN.div_const S.axial).const_add 1).mul hsin)).congr_deriv
      (by rw [hφ_base, hZ0]; simp only [Real.cos_zero, Real.sin_zero]; ring)
  have hκ : HasDerivAt (fun t ↦
      (-MabF t + P * (zsF t ξ - zsF t 0) - ZabF t * (xsF t ξ - xsF t 0)) / S.bending)
      ((-δMab + P * δzs ξ - δZab * (1 - P / S.axial) * ξ) / S.bending) 0 :=
    (((hdM.neg.fun_add (((hpar hzC hξ).fun_sub (hpar hzC hmem0)).const_mul P)).fun_sub
      (hdZ.mul ((hpar hxC hξ).fun_sub (hpar hxC hmem0)))).div_const S.bending).congr_deriv
      (by dsimp only [δzs]; rw [hZ0, hx_base, hx0_base, fundamentalXs_apply, fundamentalXs_apply,
        hdz0]; ring)
  have hev := hsol.mono fun t ht ↦ (ReissnerFirstOrderODE_def S P (ZabF t) (MabF t) L
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (xsF t) (zsF t) (φF t) ▸ ht) ξ hξ
  exact ⟨(hasDerivAt_derivWithin_Icc hL hξ hxC).unique (hvx.congr_of_eventuallyEq
      (hev.mono fun _ ht ↦ by
        have h := ht.1; rwa [loadResultant_zero_fn, add_zero, add_zero] at h)),
    (hasDerivAt_derivWithin_Icc hL hξ hzC).unique (hvz.congr_of_eventuallyEq
      (hev.mono fun _ ht ↦ by
        have h := ht.2.1; rwa [loadResultant_zero_fn, add_zero, add_zero] at h)),
    (hasDerivAt_derivWithin_Icc hL hξ hφC).unique (hκ.congr_of_eventuallyEq
      (hev.mono fun _ ht ↦ by
        have h := ht.2.2; rwa [distMomentResultant_zero_loads, add_zero] at h))⟩

/-- Vanishing axial perturbation: `δx_s' = 0` on `[0, L]` (`0 < L`) with `δx_s(0) = 0` implies
`δx_s(ξ) = 0` on `[0, L]`. -/
theorem reissnerLinearized_δxs_eq_zero {L : ℝ} (hL : 0 < L) {δxs : ℝ → ℝ}
    (hd : DifferentiableOn ℝ δxs (Icc 0 L))
    (hd0 : ∀ ξ ∈ Icc 0 L, derivWithin δxs (Icc 0 L) ξ = 0) (hx0 : δxs 0 = 0) :
    ∀ ξ ∈ Icc 0 L, δxs ξ = 0 := by
  have hud := uniqueDiffOn_Icc hL; intro ξ hξ
  exact (convex_Icc 0 L).eqOn_of_fderivWithin_eq hd (differentiableOn_const 0) hud
    (fun s hs ↦ by
      rw [(hd s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hud s hs),
        (hasDerivWithinAt_const s (I0 L) (0 : ℝ)).hasFDerivWithinAt.fderivWithin (hud s hs),
        hd0 s hs]) ⟨le_rfl, hL.le⟩ hx0 hξ

private lemma eq_const_on_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hd : ∀ ξ ∈ I0 L, HasDerivWithinAt f 0 (I0 L) ξ) {ξ : ℝ} (hξ : ξ ∈ I0 L) : f ξ = f 0 :=
  sub_eq_zero.mp <| reissnerLinearized_δxs_eq_zero hL
    (fun s hs ↦ ((hd s hs).sub_const (f 0)).differentiableWithinAt)
    (fun s hs ↦ ((hd s hs).sub_const (f 0)).derivWithin (uniqueDiffOn_Icc hL s hs))
    (sub_self (f 0)) ξ hξ

/-- Elimination of `δz_s` from `ReissnerLinearizedODE` yields the second-order ODE
`EI δφ'' + (1 + β P) P δφ = -(1 + β P) δZ_ab` on `[0, L]`. -/
theorem reissnerSecondOrderODE_of_linearized {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab δMab : ℝ} (hL : 0 < L) {δxs δzs δφ : ℝ → ℝ}
    (hz : DifferentiableOn ℝ δzs (Icc 0 L))
    (hlin : ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ) :
    ∀ ξ ∈ Icc 0 L, S.bending * derivWithin (derivWithin δφ (Icc 0 L)) (Icc 0 L) ξ +
        (1 + S.reissnerBeta * P) * P * δφ ξ = -(1 + S.reissnerBeta * P) * δZab := by
  have hud := uniqueDiffOn_Icc hL; have hEI : S.bending ≠ 0 := S.bending_ne_zero hS; intro ξ hξ
  have hdz_at : HasDerivWithinAt δzs
      (-(P * δφ ξ + δZab) / S.shear - (1 - P / S.axial) * δφ ξ) (I0 L) ξ := by
    rw [← (hlin ξ hξ).2.1]; exact (hz ξ hξ).hasDerivWithinAt
  have hrhs_at : HasDerivWithinAt
      (fun s ↦ (-δMab + P * δzs s - δZab * (1 - P / S.axial) * s) / S.bending)
      ((P * (-(P * δφ ξ + δZab) / S.shear - (1 - P / S.axial) * δφ ξ) -
        δZab * (1 - P / S.axial)) / S.bending) (I0 L) ξ :=
    ((((hdz_at.const_mul P).const_add (-δMab)).fun_sub
      (((hasDerivWithinAt_id ξ (I0 L)).const_mul (δZab * (1 - P / S.axial))).congr_deriv
        (mul_one _))).div_const S.bending).congr_deriv (by ring)
  rw [(hrhs_at.congr (fun s hs ↦ (hlin s hs).2.2) (hlin ξ hξ).2.2).derivWithin (hud ξ hξ),
    S.reissnerBeta_def, mul_div_cancel₀ _ hEI]; ring

/-! ### Oscillatory, hyperbolic, and degenerate regimes of the linearized system -/

/-- Characteristic wavenumber `k = √((1 + β P) P / EI)` in the oscillatory regime. -/
def reissnerWavenumber (S : SectionStiffness) (P : ℝ) : ℝ :=
  sqrt ((1 + S.reissnerBeta * P) * P / S.bending)
theorem reissnerWavenumber_def (S : SectionStiffness) (P : ℝ) :
    reissnerWavenumber S P = sqrt ((1 + S.reissnerBeta * P) * P / S.bending) := by rfl

/-- Positivity `0 < k` and `EI k^2 = (1 + β P) P` in the oscillatory regime `(1 + β P) P > 0`. -/
theorem reissnerWavenumber_pos_and_sq {S : SectionStiffness} (hS : S.IsPositive) {P : ℝ}
    (hosc : 0 < (1 + S.reissnerBeta * P) * P) :
    0 < reissnerWavenumber S P ∧
      S.bending * reissnerWavenumber S P ^ 2 = (1 + S.reissnerBeta * P) * P := by
  have hEI := S.bending_pos hS; rw [reissnerWavenumber_def]
  exact ⟨Real.sqrt_pos.mpr (div_pos hosc hEI),
    by rw [Real.sq_sqrt (div_pos hosc hEI).le, mul_div_cancel₀ _ hEI.ne']⟩

/-- General solution equivalence for the oscillatory second-order Reissner ODE when
`(1 + β P) P > 0`: `δφ(ξ) = -δZ_ab / P + C_1 cos(k ξ) + C_2 sin(k ξ)`. -/
theorem reissnerSecondOrderODE_oscillatory_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab : ℝ} (hL : 0 < L) (hosc : 0 < (1 + S.reissnerBeta * P) * P)
    {δφ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 δφ (Icc 0 L)) :
    let k := reissnerWavenumber S P
    (∀ ξ ∈ Icc 0 L, S.bending * derivWithin (derivWithin δφ (Icc 0 L)) (Icc 0 L) ξ +
        (1 + S.reissnerBeta * P) * P * δφ ξ = -(1 + S.reissnerBeta * P) * δZab) ↔
      ∃ C1 C2 : ℝ, ∀ ξ ∈ Icc 0 L, δφ ξ = -δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ) := by
  intro k; have hud := uniqueDiffOn_Icc hL; have hEI0 := (S.bending_pos hS).ne'
  obtain ⟨hk_pos, hk_sq⟩ : 0 < k ∧ S.bending * k ^ 2 = (1 + S.reissnerBeta * P) * P :=
    reissnerWavenumber_pos_and_sq hS hosc
  have hk0 : k ≠ 0 := hk_pos.ne'
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hosc
  have hlin_k (ξ : ℝ) : HasDerivWithinAt (fun s ↦ k * s) k (I0 L) ξ :=
    ((hasDerivWithinAt_id ξ (I0 L)).const_mul k).congr_deriv (mul_one k)
  refine ⟨fun hode ↦ ?_, fun ⟨C1, C2, hsol⟩ ξ hξ ↦ ?_⟩
  · let y (ξ : ℝ) := δφ ξ + δZab / P
    have hy2 : DifferentiableOn ℝ (∂[L](δφ)) (I0 L) :=
      (hφ.derivWithin hud (m := 1) le_rfl).differentiableOn (by simp)
    have hdy (ξ) (hξ : ξ ∈ I0 L) : HasDerivWithinAt y (∂[L](δφ) ξ) (I0 L) ξ :=
      ((c2_to_c1 hφ).differentiableOn (by simp) ξ hξ).hasDerivWithinAt.add_const (δZab / P)
    have hy_ode (ξ) (hξ : ξ ∈ I0 L) : ∂[L](∂[L](δφ)) ξ = -(k ^ 2 * y ξ) := by
      rw [eq_neg_iff_add_eq_zero, ← mul_eq_zero_iff_left hEI0]
      calc S.bending * (∂[L](∂[L](δφ)) ξ + k ^ 2 * y ξ)
          = S.bending * ∂[L](∂[L](δφ)) ξ + (S.bending * k ^ 2) * (δφ ξ + δZab / P) := by ring
        _ = -(1 + S.reissnerBeta * P) * δZab + (1 + S.reissnerBeta * P) * (P * (δZab / P)) := by
              rw [hk_sq, ← hode ξ hξ]; ring
        _ = 0 := by rw [mul_div_cancel₀ _ hP0]; ring
    let u1 (ξ : ℝ) := y ξ * cos (k * ξ) - ∂[L](δφ) ξ / k * sin (k * ξ)
    let u2 (ξ : ℝ) := y ξ * sin (k * ξ) + ∂[L](δφ) ξ / k * cos (k * ξ)
    have hu1 {ξ} (hξ : ξ ∈ I0 L) : u1 ξ = u1 0 := eq_const_on_Icc hL (fun s hs ↦
      (((hdy s hs).mul (hlin_k s).cos).fun_sub
        (((hy2 s hs).hasDerivWithinAt.div_const k).mul (hlin_k s).sin)).congr_deriv
        (by rw [hy_ode s hs]; field_simp [hk0]; ring)) hξ
    have hu2 {ξ} (hξ : ξ ∈ I0 L) : u2 ξ = u2 0 := eq_const_on_Icc hL (fun s hs ↦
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
    calc S.bending * (-(k ^ 2) * (C1 * cos (k * ξ) + C2 * sin (k * ξ))) +
          (1 + S.reissnerBeta * P) * P * (-δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ))
        = (-(S.bending * k ^ 2) + (1 + S.reissnerBeta * P) * P) *
            (C1 * cos (k * ξ) + C2 * sin (k * ξ)) -
          (1 + S.reissnerBeta * P) * (P * (δZab / P)) := by ring
      _ = -(1 + S.reissnerBeta * P) * δZab := by rw [hk_sq, mul_div_cancel₀ _ hP0]; ring

/-- General solution equivalence in the hyperbolic regime `(1 + β P) P < 0`:
`δφ(ξ) = -δZ_ab / P + A exp(μ ξ) + B exp(-μ ξ)` with `μ = √(-((1 + β P) P) / EI) > 0`. -/
theorem reissnerSecondOrderODE_hyperbolic_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab : ℝ} (hL : 0 < L) (hhyp : (1 + S.reissnerBeta * P) * P < 0)
    {δφ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 δφ (Icc 0 L)) :
    let μ := sqrt (-((1 + S.reissnerBeta * P) * P) / S.bending)
    (∀ ξ ∈ Icc 0 L, S.bending * derivWithin (derivWithin δφ (Icc 0 L)) (Icc 0 L) ξ +
        (1 + S.reissnerBeta * P) * P * δφ ξ = -(1 + S.reissnerBeta * P) * δZab) ↔
      ∃ A B : ℝ, ∀ ξ ∈ Icc 0 L, δφ ξ = -δZab / P + A * exp (μ * ξ) + B * exp (-μ * ξ) := by
  intro μ; have hud := uniqueDiffOn_Icc hL; have hEI := S.bending_pos hS; have hEI0 := hEI.ne'
  have hneg_pos : 0 < -((1 + S.reissnerBeta * P) * P) := neg_pos.mpr hhyp
  have hμ0 : μ ≠ 0 := (Real.sqrt_pos.mpr (div_pos hneg_pos hEI)).ne'
  have hμ_sq : S.bending * μ ^ 2 = -((1 + S.reissnerBeta * P) * P) := by
    dsimp [μ]; rw [Real.sq_sqrt (div_pos hneg_pos hEI).le, mul_div_cancel₀ _ hEI0]
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hhyp
  have hexp (c ξ : ℝ) : HasDerivWithinAt (fun s ↦ exp (c * s)) (c * exp (c * ξ)) (I0 L) ξ :=
    (((hasDerivWithinAt_id ξ (I0 L)).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv
      (mul_comm _ _)
  refine ⟨fun hode ↦ ?_, fun ⟨A, B, hsol⟩ ξ hξ ↦ ?_⟩
  · let y (ξ : ℝ) := δφ ξ + δZab / P
    have hy2 : DifferentiableOn ℝ (∂[L](δφ)) (I0 L) :=
      (hφ.derivWithin hud (m := 1) le_rfl).differentiableOn (by simp)
    have hdy (ξ) (hξ : ξ ∈ I0 L) : HasDerivWithinAt y (∂[L](δφ) ξ) (I0 L) ξ :=
      ((c2_to_c1 hφ).differentiableOn (by simp) ξ hξ).hasDerivWithinAt.add_const (δZab / P)
    have hy_ode (ξ) (hξ : ξ ∈ I0 L) : ∂[L](∂[L](δφ)) ξ = μ ^ 2 * y ξ := by
      rw [← sub_eq_zero, ← mul_eq_zero_iff_left hEI0]
      calc S.bending * (∂[L](∂[L](δφ)) ξ - μ ^ 2 * y ξ)
          = S.bending * ∂[L](∂[L](δφ)) ξ - (S.bending * μ ^ 2) * (δφ ξ + δZab / P) := by ring
        _ = -(1 + S.reissnerBeta * P) * δZab + (1 + S.reissnerBeta * P) * (P * (δZab / P)) := by
              rw [hμ_sq, ← hode ξ hξ]; ring
        _ = 0 := by rw [mul_div_cancel₀ _ hP0]; ring
    let v1 (ξ : ℝ) := exp (-μ * ξ) * (∂[L](δφ) ξ + μ * y ξ)
    let v2 (ξ : ℝ) := exp (μ * ξ) * (μ * y ξ - ∂[L](δφ) ξ)
    have hv1 {ξ} (hξ : ξ ∈ I0 L) : v1 ξ = v1 0 := eq_const_on_Icc hL (fun s hs ↦
      ((hexp (-μ) s).mul ((hy2 s hs).hasDerivWithinAt.fun_add
        ((hdy s hs).const_mul μ))).congr_deriv (by rw [hy_ode s hs]; ring)) hξ
    have hv2 {ξ} (hξ : ξ ∈ I0 L) : v2 ξ = v2 0 := eq_const_on_Icc hL (fun s hs ↦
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
    calc S.bending * (μ ^ 2 * (A * exp (μ * ξ) + B * exp (-μ * ξ))) +
          (1 + S.reissnerBeta * P) * P * (-δZab / P + A * exp (μ * ξ) + B * exp (-μ * ξ))
        = (S.bending * μ ^ 2 + (1 + S.reissnerBeta * P) * P) *
            (A * exp (μ * ξ) + B * exp (-μ * ξ)) -
          (1 + S.reissnerBeta * P) * (P * (δZab / P)) := by ring
      _ = -(1 + S.reissnerBeta * P) * δZab := by rw [hμ_sq, mul_div_cancel₀ _ hP0]; ring

private lemma two_mul_exp_sub_one_lt {x : ℝ} (hx : 0 < x) :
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

/-- Exclusion of bifurcations in the hyperbolic regime `(1 + β P) P < 0` for all three support
boundary conditions: the only `C^2` perturbation solution is `(δx_s, δz_s, δφ) = (0, 0, 0)`. -/
theorem reissnerHyperbolic_trivial_of_bcs {S : SectionStiffness} (hS : S.IsPositive)
    {L P δZab δMab : ℝ} (hL : 0 < L) (hhyp : (1 + S.reissnerBeta * P) * P < 0)
    {δxs δzs δφ : ℝ → ℝ} (hx : DifferentiableOn ℝ δxs (Icc 0 L))
    (hz : DifferentiableOn ℝ δzs (Icc 0 L)) (hφ : ContDiffOn ℝ 2 δφ (Icc 0 L))
    (hlin : ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ)
    (hbc : LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∨
      LinearSimplySupportedBC L δZab δMab δxs δzs ∨
      LinearClampedClampedBC L δxs δzs δφ) :
    ∀ ξ ∈ Icc 0 L, δxs ξ = 0 ∧ δzs ξ = 0 ∧ δφ ξ = 0 := by
  have hud := uniqueDiffOn_Icc hL; have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩; have hEI := S.bending_pos hS; have hGA := S.shear_pos hS
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hhyp
  let μ := sqrt (-((1 + S.reissnerBeta * P) * P) / S.bending)
  have hneg_pos : 0 < -((1 + S.reissnerBeta * P) * P) := neg_pos.mpr hhyp
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (div_pos hneg_pos hEI)
  have hμ_sq : S.bending * μ ^ 2 = -((1 + S.reissnerBeta * P) * P) := by
    dsimp [μ]; rw [Real.sq_sqrt (div_pos hneg_pos hEI).le, mul_div_cancel₀ _ hEI.ne']
  obtain ⟨A, B, hsol⟩ := (reissnerSecondOrderODE_hyperbolic_iff hS hL hhyp hφ).mp
    (reissnerSecondOrderODE_of_linearized hS hL hz hlin)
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
  rcases hbc with ⟨hx0, hz0, hφ0, hZ0, hM⟩ | ⟨hx0, hz0, hzL, hZ0, hM⟩ | ⟨hx0, hz0, hφ0, hzL, hφL⟩
  · have hB_eq : B = -A := by
      have h := hsol 0 h0_m
      simp only [hφ0, hZ0, neg_zero, zero_div, mul_zero, Real.exp_zero, mul_one, zero_add] at h
      linarith
    have hdL0 : ∂[L](δφ) L = 0 := by rw [(hlin L hL_m).2.2, hM, hZ0]; ring
    have hABL : A * μ * (exp (μ * L) + exp (-μ * L)) = 0 := by
      have h := hdφ L hL_m; rw [hdL0, hB_eq] at h; linarith
    have hA0 : A = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hABL).resolve_right
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')).resolve_right hμ_pos.ne')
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
    have hrel_μ := congrArg (· * μ) hrel
    have hbeta_id : 1 - P / S.axial = (1 + S.reissnerBeta * P) - P / S.shear := by
      rw [S.reissnerBeta_def]; ring
    have hid : (2 * S.bending * μ * A * (exp x - 1) +
          P * A * (1 + exp x) * (1 - P / S.axial) * L) * μ =
        -A * ((-((1 + S.reissnerBeta * P) * P)) * (x * (1 + exp x) - 2 * (exp x - 1)) +
          (P ^ 2 / S.shear) * (x * (1 + exp x))) := by
      calc (2 * S.bending * μ * A * (exp x - 1) +
              P * A * (1 + exp x) * (1 - P / S.axial) * L) * μ
          = 2 * (S.bending * μ ^ 2) * A * (exp x - 1) +
              P * A * (1 + exp x) * (1 - P / S.axial) * x := by dsimp [x]; ring
        _ = -A * ((-((1 + S.reissnerBeta * P) * P)) * (x * (1 + exp x) - 2 * (exp x - 1)) +
              (P ^ 2 / S.shear) * (x * (1 + exp x))) := by rw [hμ_sq, hbeta_id]; ring
    rw [hid, zero_mul] at hrel_μ
    have hcoef_pos : 0 < (-((1 + S.reissnerBeta * P) * P)) * (x * (1 + exp x) - 2 * (exp x - 1)) +
        (P ^ 2 / S.shear) * (x * (1 + exp x)) :=
      add_pos (mul_pos hneg_pos (sub_pos.mpr (two_mul_exp_sub_one_lt hμL)))
        (mul_pos (div_pos (sq_pos_of_ne_zero hP0) hGA) (mul_pos hμL (by linarith [Real.exp_pos x])))
    have hA0 : A = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hrel_μ).resolve_right hcoef_pos.ne')
    exact htriv hx0 hz0 (by rw [hZ_eq, hA0]; ring) hA0 (by rw [hB_eq, hA0, zero_mul])

/-- Complete classification in the degenerate regime `1 + β P = 0`:
(1) general solution of `EI δφ'' = 0` is affine `δφ(ξ) = C_1 + C_2 ξ`;
(2) clamped-free and clamped-clamped boundary conditions admit only the trivial zero solution;
(3) simply supported boundary conditions admit exact constant-rotation modes
`(δx_s, δz_s, δφ) = (0, 0, C_1)`. -/
theorem reissnerDegenerate_solutions {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hdeg : 1 + S.reissnerBeta * P = 0) :
    (∀ δφ : ℝ → ℝ, ContDiffOn ℝ 2 δφ (Icc 0 L) →
      ((∀ ξ ∈ Icc 0 L, S.bending * derivWithin (derivWithin δφ (Icc 0 L)) (Icc 0 L) ξ = 0) ↔
        ∃ C1 C2 : ℝ, ∀ ξ ∈ Icc 0 L, δφ ξ = C1 + C2 * ξ)) ∧
    (∀ δZab δMab : ℝ, ∀ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) → DifferentiableOn ℝ δzs (Icc 0 L) →
      DifferentiableOn ℝ δφ (Icc 0 L) →
      ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ →
      (LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∨
        LinearClampedClampedBC L δxs δzs δφ) →
      ∀ ξ ∈ Icc 0 L, δxs ξ = 0 ∧ δzs ξ = 0 ∧ δφ ξ = 0) ∧
    (∀ δZab δMab : ℝ, ∀ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) → DifferentiableOn ℝ δzs (Icc 0 L) →
      DifferentiableOn ℝ δφ (Icc 0 L) →
      ((ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
          LinearSimplySupportedBC L δZab δMab δxs δzs) ↔
        δZab = 0 ∧ δMab = 0 ∧ ∃ C1 : ℝ, ∀ ξ ∈ Icc 0 L, δxs ξ = 0 ∧ δzs ξ = 0 ∧ δφ ξ = C1)) := by
  have hud := uniqueDiffOn_Icc hL; have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  have hEI0 := (S.bending_pos hS).ne'; have hGA0 := (S.shear_pos hS).ne'
  have hdz_s (δZab φv : ℝ) :
      -(P * φv + δZab) / S.shear - (1 - P / S.axial) * φv = -δZab / S.shear := by
    calc -(P * φv + δZab) / S.shear - (1 - P / S.axial) * φv
        = -(1 + (1 / S.shear - 1 / S.axial) * P) * φv - δZab / S.shear := by ring
      _ = -δZab / S.shear := by rw [← S.reissnerBeta_def, hdeg]; ring
  refine ⟨fun δφ hφ ↦ ⟨fun hode ↦ ?_, fun ⟨C1, C2, hsol⟩ ξ hξ ↦ ?_⟩, ?_, ?_⟩
  · have hd2_d : DifferentiableOn ℝ (∂[L](δφ)) (I0 L) :=
      (hφ.derivWithin hud (m := 1) le_rfl).differentiableOn (by simp)
    have hd1_c {ξ} (hξ : ξ ∈ I0 L) : ∂[L](δφ) ξ = ∂[L](δφ) 0 :=
      eq_const_on_Icc hL (fun s hs ↦ (hd2_d s hs).hasDerivWithinAt.congr_deriv
        ((mul_eq_zero.mp (hode s hs)).resolve_left hEI0)) hξ
    have hd0_c {ξ} (hξ : ξ ∈ I0 L) : δφ ξ - ∂[L](δφ) 0 * ξ = δφ 0 - ∂[L](δφ) 0 * 0 :=
      eq_const_on_Icc hL (fun s hs ↦ (((c2_to_c1 hφ).differentiableOn (by simp) s hs
        ).hasDerivWithinAt.fun_sub (((hasDerivWithinAt_id s (I0 L)).const_mul (∂[L](δφ) 0)
        ).congr_deriv (mul_one _))).congr_deriv (by rw [hd1_c hs, sub_self])) hξ
    exact ⟨δφ 0, ∂[L](δφ) 0, fun ξ hξ ↦ by linarith [hd0_c hξ]⟩
  · have hd1 (s) (hs : s ∈ I0 L) : ∂[L](δφ) s = C2 :=
      ((((hasDerivWithinAt_id s (I0 L)).const_mul C2).const_add C1).congr_deriv (by ring)
        |>.congr (fun r hr ↦ hsol r hr) (hsol s hs)).derivWithin (hud s hs)
    rw [((hasDerivWithinAt_const ξ (I0 L) C2).congr (fun s hs ↦ hd1 s hs) (hd1 ξ hξ)).derivWithin
      (hud ξ hξ), mul_zero]
  · intro δZab δMab δxs δzs δφ hx hz hφ hlin hbc
    have hzs_lin (hz0 : δzs 0 = 0) {ξ} (hξ : ξ ∈ I0 L) : δzs ξ = (-δZab / S.shear) * ξ := by
      have hc := eq_const_on_Icc hL (f := fun s ↦ δzs s - (-δZab / S.shear) * s) (fun s hs ↦
        ((hz s hs).hasDerivWithinAt.fun_sub (((hasDerivWithinAt_id s (I0 L)).const_mul
          (-δZab / S.shear)).congr_deriv (mul_one _))).congr_deriv
          (by rw [(hlin s hs).2.1, hdz_s, sub_self])) hξ
      simp only [hz0, mul_zero, sub_zero] at hc; linarith
    rcases hbc with ⟨hx0, hz0, hφ0, hZ0, hM⟩ | ⟨hx0, hz0, hφ0, hzL, hφL⟩
    · have hzs0 (s) (hs : s ∈ I0 L) : δzs s = 0 := by simp [hzs_lin hz0 hs, hZ0]
      have hM0 : δMab = 0 := by rw [hM, hzs0 L hL_m, mul_zero]
      exact fun ξ hξ ↦ ⟨reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0 ξ hξ,
        hzs0 ξ hξ, reissnerLinearized_δxs_eq_zero hL hφ
          (fun s hs ↦ by rw [(hlin s hs).2.2, hM0, hzs0 s hs, hZ0]; ring) hφ0 ξ hξ⟩
    · have hZ0 : δZab = 0 := by
        have hL_eq := hzs_lin hz0 hL_m; rw [hzL] at hL_eq
        have hm := (mul_eq_zero.mp hL_eq.symm).resolve_right hL.ne'
        rw [div_eq_zero_iff] at hm; linarith [hm.resolve_right hGA0]
      have hzs0 (s) (hs : s ∈ I0 L) : δzs s = 0 := by simp [hzs_lin hz0 hs, hZ0]
      have hφ_lin {ξ} (hξ : ξ ∈ I0 L) : δφ ξ = (-δMab / S.bending) * ξ := by
        have hc := eq_const_on_Icc hL (f := fun s ↦ δφ s - (-δMab / S.bending) * s) (fun s hs ↦
          ((hφ s hs).hasDerivWithinAt.fun_sub (((hasDerivWithinAt_id s (I0 L)).const_mul
            (-δMab / S.bending)).congr_deriv (mul_one _))).congr_deriv
            (by rw [(hlin s hs).2.2, hzs0 s hs, hZ0]; ring)) hξ
        simp only [hφ0, mul_zero, sub_zero] at hc; linarith
      have hM0 : -δMab / S.bending = 0 := by
        have hL_eq := hφ_lin hL_m; rw [hφL] at hL_eq
        exact (mul_eq_zero.mp hL_eq.symm).resolve_right hL.ne'
      exact fun ξ hξ ↦ ⟨reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0 ξ hξ,
        hzs0 ξ hξ, by rw [hφ_lin hξ, hM0, zero_mul]⟩
  · intro δZab δMab δxs δzs δφ hx hz hφ
    refine ⟨fun ⟨hlin, ⟨hx0, hz0, _, hZ0, hM0⟩⟩ ↦ ?_, fun ⟨hZ0, hM0, C1, hsol⟩ ↦ ?_⟩
    · have hzs0 (s) (hs : s ∈ I0 L) : δzs s = 0 := reissnerLinearized_δxs_eq_zero hL hz
        (fun r hr ↦ by rw [(hlin r hr).2.1, hdz_s, hZ0]; ring) hz0 s hs
      have hφ_c (ξ) (hξ : ξ ∈ I0 L) : δφ ξ = δφ 0 := eq_const_on_Icc hL (fun s hs ↦
        (hφ s hs).hasDerivWithinAt.congr_deriv
          (by rw [(hlin s hs).2.2, hM0, hzs0 s hs, hZ0]; ring)) hξ
      exact ⟨hZ0, hM0, δφ 0, fun ξ hξ ↦
        ⟨reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0 ξ hξ,
          hzs0 ξ hξ, hφ_c ξ hξ⟩⟩
    · refine ⟨fun ξ hξ ↦ ?_, (hsol 0 h0_m).1, (hsol 0 h0_m).2.1, (hsol L hL_m).2.1, hZ0, hM0⟩
      have hdx := ((hasDerivWithinAt_const ξ (I0 L) (0 : ℝ)).congr (fun s hs ↦ (hsol s hs).1)
        (hsol ξ hξ).1).derivWithin (hud ξ hξ)
      have hdz := ((hasDerivWithinAt_const ξ (I0 L) (0 : ℝ)).congr (fun s hs ↦ (hsol s hs).2.1)
        (hsol ξ hξ).2.1).derivWithin (hud ξ hξ)
      have hdφ := ((hasDerivWithinAt_const ξ (I0 L) C1).congr (fun s hs ↦ (hsol s hs).2.2)
        (hsol ξ hξ).2.2).derivWithin (hud ξ hξ)
      rw [hdx, hdz, hdφ, (hsol ξ hξ).2.1, (hsol ξ hξ).2.2, hdz_s, hZ0, hM0]
      exact ⟨rfl, by ring, by ring⟩

/-! ### Support eigenvalue conditions, Haringx critical load/strain, and asymptotics -/

private lemma cos_two_mul_sub_one (x : ℝ) : cos (2 * x) - 1 = -2 * sin x ^ 2 := by
  rw [two_mul, Real.cos_add]; linear_combination Real.sin_sq_add_cos_sq x

private lemma sin_two_mul_eq (x : ℝ) : sin (2 * x) = 2 * sin x * cos x := by
  rw [two_mul, Real.sin_add]; ring

private lemma not_nontrivial_of_zero_φ {S : SectionStiffness} {L P δZab δMab : ℝ} (hL : 0 < L)
    {δxs δzs δφ : ℝ → ℝ} (hx : DifferentiableOn ℝ δxs (I0 L))
    (hz : DifferentiableOn ℝ δzs (I0 L))
    (hlin : ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ)
    (hx0 : δxs 0 = 0) (hz0 : δzs 0 = 0) (hZ0 : δZab = 0) (hφz : ∀ s ∈ I0 L, δφ s = 0)
    (hnt : ∃ ξ ∈ I0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) : False := by
  have hxs0 := reissnerLinearized_δxs_eq_zero hL hx (fun s hs ↦ (hlin s hs).1) hx0
  have hzs0 := reissnerLinearized_δxs_eq_zero hL hz
    (fun s hs ↦ by rw [(hlin s hs).2.1, hφz s hs, hZ0]; ring) hz0
  rcases hnt with ⟨ξ, hξ, h1 | h2 | h3⟩
  exacts [h1 (hxs0 ξ hξ), h2 (hzs0 ξ hξ), h3 (hφz ξ hξ)]

private lemma oscillatory_mode_construct {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hosc : 0 < (1 + S.reissnerBeta * P) * P) (δZab C1 C2 : ℝ) :
    let k := reissnerWavenumber S P
    ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (I0 L) ∧ DifferentiableOn ℝ δzs (I0 L) ∧
      ContDiffOn ℝ 2 δφ (I0 L) ∧
      ReissnerLinearizedODE S L P δZab (-S.bending * C2 * k) δxs δzs δφ ∧
      δxs 0 = 0 ∧ δzs 0 = 0 ∧
      (∀ ξ, δφ ξ = -δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ)) ∧
      (∀ ξ, P * δzs ξ = δZab * (1 - P / S.axial) * ξ - S.bending * C2 * k +
        S.bending * (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ))) ∧
      (C1 ≠ 0 ∨ C2 ≠ 0 → ∃ ξ ∈ I0 L, δφ ξ ≠ 0) := by
  intro k; have hud := uniqueDiffOn_Icc hL; have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩
  have hEA0 := S.axial_ne_zero hS; have hGA0 := S.shear_ne_zero hS
  have hEI0 := S.bending_ne_zero hS
  obtain ⟨hk_pos, hk_sq⟩ : 0 < k ∧ S.bending * k ^ 2 = (1 + S.reissnerBeta * P) * P :=
    reissnerWavenumber_pos_and_sq hS hosc
  have hk0 : k ≠ 0 := hk_pos.ne'; have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hosc
  let δxs : ℝ → ℝ := fun _ ↦ 0
  let δzs : ℝ → ℝ := fun ξ ↦ δZab / P * (1 - P / S.axial) * ξ -
    (1 + S.reissnerBeta * P) / k * (C1 * sin (k * ξ) + C2 * (1 - cos (k * ξ)))
  let δφ : ℝ → ℝ := fun ξ ↦ -δZab / P + C1 * cos (k * ξ) + C2 * sin (k * ξ)
  have hlin_k (ξ : ℝ) : HasDerivWithinAt (fun s ↦ k * s) k (I0 L) ξ :=
    ((hasDerivWithinAt_id ξ (I0 L)).const_mul k).congr_deriv (mul_one k)
  have hdz_at (ξ : ℝ) : HasDerivWithinAt δzs
      (-(P * δφ ξ + δZab) / S.shear - (1 - P / S.axial) * δφ ξ) (I0 L) ξ :=
    ((((hasDerivWithinAt_id ξ (I0 L)).const_mul (δZab / P * (1 - P / S.axial))).congr_deriv
      (mul_one _)).fun_sub ((((hlin_k ξ).sin.const_mul C1).fun_add
        (((hasDerivWithinAt_const ξ (I0 L) (1 : ℝ)).fun_sub (hlin_k ξ).cos).const_mul C2)).const_mul
        ((1 + S.reissnerBeta * P) / k))).congr_deriv
      (by dsimp only [δφ]; rw [S.reissnerBeta_def]; field_simp [hk0, hP0, hEA0, hGA0]; ring)
  have hdφ_at (ξ : ℝ) : HasDerivWithinAt δφ (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ))
      (I0 L) ξ :=
    (((((hlin_k ξ).cos.const_mul C1).const_add (-δZab / P)).fun_add
      ((hlin_k ξ).sin.const_mul C2)).congr_deriv (by ring))
  have hPzs (ξ : ℝ) : P * δzs ξ = δZab * (1 - P / S.axial) * ξ - S.bending * C2 * k +
      S.bending * (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ)) := by
    dsimp only [δzs]
    calc P * (δZab / P * (1 - P / S.axial) * ξ -
            (1 + S.reissnerBeta * P) / k * (C1 * sin (k * ξ) + C2 * (1 - cos (k * ξ))))
        = P * (δZab / P) * (1 - P / S.axial) * ξ -
            ((1 + S.reissnerBeta * P) * P) / k * (C1 * sin (k * ξ) + C2 * (1 - cos (k * ξ))) := by
              ring
      _ = δZab * (1 - P / S.axial) * ξ - S.bending * C2 * k +
            S.bending * (-C1 * k * sin (k * ξ) + C2 * k * cos (k * ξ)) := by
              rw [mul_div_cancel₀ _ hP0, ← hk_sq]; field_simp [hk0]; ring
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
      have h2 := cos_two_mul_sub_one (k * ξ1 / 2)
      rw [show 2 * (k * ξ1 / 2) = k * ξ1 by ring] at h2
      rw [h2]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin_pos.ne')
    have hdiff : δφ ξ1 - δφ 0 = C1 * (cos (k * ξ1) - 1) := by
      dsimp only [δφ]; rw [hC2]; simp only [mul_zero, Real.cos_zero, zero_mul, add_zero]; ring
    rw [h0 ξ1 hξ1_mem, h0 0 h0_m, sub_self] at hdiff
    exact hC1_ne ((mul_eq_zero.mp hdiff.symm).resolve_right hcos_ne)

/-- Clamped-free oscillatory BVP equivalence: a nontrivial `C^2` linearized perturbation mode
exists on `[0, L]` if and only if `cos (k L) = 0`. -/
theorem reissnerClampedFree_nontrivial_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hosc : 0 < (1 + S.reissnerBeta * P) * P) :
    (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
      ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
      LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∧
      ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
    cos (reissnerWavenumber S P * L) = 0 := by
  let k := reissnerWavenumber S P; have hud := uniqueDiffOn_Icc hL
  have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩; have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hk_pos, _⟩ : 0 < k ∧ S.bending * k ^ 2 = (1 + S.reissnerBeta * P) * P :=
    reissnerWavenumber_pos_and_sq hS hosc
  have hlin_k (s : ℝ) : HasDerivWithinAt (fun r ↦ k * r) k (I0 L) s :=
    ((hasDerivWithinAt_id s (I0 L)).const_mul k).congr_deriv (mul_one k)
  refine ⟨fun ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, ⟨hx0, hz0, hφ0, hZ0, hM⟩, hnt⟩ ↦ ?_,
    fun hcosL ↦ ?_⟩
  · obtain ⟨C1, C2, hsol⟩ := (reissnerSecondOrderODE_oscillatory_iff hS hL hosc hφ).mp
      (reissnerSecondOrderODE_of_linearized hS hL hz hlin)
    have hC1 : C1 = 0 := by
      have h := hsol 0 h0_m
      simp only [hφ0, hZ0, neg_zero, zero_div, mul_zero, Real.cos_zero, Real.sin_zero,
        mul_one, add_zero, zero_add] at h; exact h.symm
    have hdL : ∂[L](δφ) L = C2 * k * cos (k * L) :=
      (((((hlin_k L).cos.const_mul C1).const_add (-δZab / P)).fun_add
        ((hlin_k L).sin.const_mul C2)).congr_deriv (by rw [hC1]; ring)
        |>.congr (fun r hr ↦ hsol r hr) (hsol L hL_m)).derivWithin (hud L hL_m)
    have hdL0 : ∂[L](δφ) L = 0 := by rw [(hlin L hL_m).2.2, hM, hZ0]; ring
    rw [hdL] at hdL0
    have hC2_ne : C2 ≠ 0 := fun hC2 ↦ not_nontrivial_of_zero_φ hL hx hz hlin hx0 hz0 hZ0
      (fun s hs ↦ by rw [hsol s hs, hZ0, hC1, hC2]; ring) hnt
    exact (mul_eq_zero.mp hdL0).resolve_left (mul_ne_zero hC2_ne hk_pos.ne')
  · obtain ⟨δxs, δzs, δφ, hx, hz, hφ, hlin, hx0, hz0, hφ_eq, hPzs, hnt⟩ :=
      oscillatory_mode_construct hS hL hosc 0 0 1
    obtain ⟨ξ, hξ, hφ_ne⟩ := hnt (Or.inr one_ne_zero)
    refine ⟨0, -S.bending * 1 * k, δxs, δzs, δφ, hx, hz, hφ, hlin,
      ⟨hx0, hz0, by simp [hφ_eq], rfl, ?_⟩, ξ, hξ, Or.inr (Or.inr hφ_ne)⟩
    have hL_eq := hPzs L
    change _ = _ + S.bending * (-0 * k * sin (k * L) + 1 * k * cos (k * L)) at hL_eq
    rw [hcosL] at hL_eq; linarith

/-- Simply supported oscillatory BVP equivalence: a nontrivial `C^2` linearized perturbation mode
exists on `[0, L]` if and only if `sin (k L) = 0`. -/
theorem reissnerSimplySupported_nontrivial_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hosc : 0 < (1 + S.reissnerBeta * P) * P) :
    (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
      ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
      LinearSimplySupportedBC L δZab δMab δxs δzs ∧
      ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
    sin (reissnerWavenumber S P * L) = 0 := by
  let k := reissnerWavenumber S P; have hud := uniqueDiffOn_Icc hL
  have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩; have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hk_pos, _⟩ : 0 < k ∧ S.bending * k ^ 2 = (1 + S.reissnerBeta * P) * P :=
    reissnerWavenumber_pos_and_sq hS hosc
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hosc
  have hlin_k (s : ℝ) : HasDerivWithinAt (fun r ↦ k * r) k (I0 L) s :=
    ((hasDerivWithinAt_id s (I0 L)).const_mul k).congr_deriv (mul_one k)
  refine ⟨fun ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, ⟨hx0, hz0, hzL, hZ0, hM0⟩, hnt⟩ ↦ ?_,
    fun hsinL ↦ ?_⟩
  · obtain ⟨C1, C2, hsol⟩ := (reissnerSecondOrderODE_oscillatory_iff hS hL hosc hφ).mp
      (reissnerSecondOrderODE_of_linearized hS hL hz hlin)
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
    have hC1_ne : C1 ≠ 0 := fun hC1 ↦ not_nontrivial_of_zero_φ hL hx hz hlin hx0 hz0 hZ0
      (fun s hs ↦ by rw [hsol s hs, hZ0, hC1, hC2]; ring) hnt
    have hL_eq := hd L hL_m; rw [hdL, hC2] at hL_eq
    have hm : -C1 * k * sin (k * L) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (neg_ne_zero.mpr hC1_ne) hk_pos.ne')
  · obtain ⟨δxs, δzs, δφ, hx, hz, hφ, hlin, hx0, hz0, _, hPzs, hnt⟩ :=
      oscillatory_mode_construct hS hL hosc 0 1 0
    obtain ⟨ξ, hξ, hφ_ne⟩ := hnt (Or.inl one_ne_zero)
    have hzL : P * δzs L = 0 := by
      have hL_eq := hPzs L
      change P * δzs L = 0 * (1 - P / S.axial) * L - S.bending * 0 * k +
        S.bending * (-1 * k * sin (k * L) + 0 * k * cos (k * L)) at hL_eq
      rw [hsinL] at hL_eq; linarith
    refine ⟨0, 0, δxs, δzs, δφ, hx, hz, hφ, ?_,
      ⟨hx0, hz0, (mul_eq_zero.mp hzL).resolve_left hP0, rfl, rfl⟩, ξ, hξ, Or.inr (Or.inr hφ_ne)⟩
    simpa only [mul_zero, zero_mul, neg_zero] using hlin

/-- Clamped-clamped oscillatory BVP equivalence: a nontrivial `C^2` linearized perturbation mode
exists on `[0, L]` if and only if either `sin (k L / 2) = 0` or
`2 k sin (k L / 2) = ((1 - P / EA) P L / EI) cos (k L / 2)`. -/
theorem reissnerClampedClamped_nontrivial_iff {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hosc : 0 < (1 + S.reissnerBeta * P) * P) :
    let k := reissnerWavenumber S P
    (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
      DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
      ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
      LinearClampedClampedBC L δxs δzs δφ ∧
      ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
    sin (k * L / 2) = 0 ∨
      2 * k * sin (k * L / 2) = (1 - P / S.axial) * P * L / S.bending * cos (k * L / 2) := by
  intro k; have hud := uniqueDiffOn_Icc hL; have hEI0 := S.bending_ne_zero hS
  have h0_m : (0 : ℝ) ∈ I0 L := ⟨le_rfl, hL.le⟩; have hL_m : L ∈ I0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hk_pos, _⟩ : 0 < k ∧ S.bending * k ^ 2 = (1 + S.reissnerBeta * P) * P :=
    reissnerWavenumber_pos_and_sq hS hosc
  have hk0 : k ≠ 0 := hk_pos.ne'; have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hosc
  have hlin_k (s : ℝ) : HasDerivWithinAt (fun r ↦ k * r) k (I0 L) s :=
    ((hasDerivWithinAt_id s (I0 L)).const_mul k).congr_deriv (mul_one k)
  set x := k * L / 2; have hkL : k * L = 2 * x := by dsimp only [x]; ring
  refine ⟨fun ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, ⟨hx0, hz0, hφ0, hzL, hφL⟩, hnt⟩ ↦ ?_,
    fun hcond ↦ ?_⟩
  · obtain ⟨C1, C2, hsol⟩ := (reissnerSecondOrderODE_oscillatory_iff hS hL hosc hφ).mp
      (reissnerSecondOrderODE_of_linearized hS hL hz hlin)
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
      exact not_nontrivial_of_zero_φ hL hx hz hlin hx0 hz0 (by rw [hZ_eq, hC0.1, mul_zero])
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
        rw [cos_two_mul_sub_one, sin_two_mul_eq] at he1_raw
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
        rw [cos_two_mul_sub_one, sin_two_mul_eq] at hdiff'; linarith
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
        oscillatory_mode_construct hS hL hosc 0 0 1
      obtain ⟨ξ, hξ, hφ_ne⟩ := hnt (Or.inr one_ne_zero)
      have hφL : δφ L = 0 := by
        rw [hφ_eq L]; change -0 / P + 0 * cos (k * L) + 1 * sin (k * L) = 0
        rw [hkL, sin_two_mul_eq, hsin]; ring
      have hPzL : P * δzs L = 0 := by
        have hL_eq := hPzs L
        change P * δzs L = 0 * (1 - P / S.axial) * L - S.bending * 1 * k +
          S.bending * (-0 * k * sin (k * L) + 1 * k * cos (k * L)) at hL_eq
        have hcos1 : cos (2 * x) = 1 := by
          have hc := cos_two_mul_sub_one x; rw [hsin] at hc; linarith
        rw [hkL, hcos1] at hL_eq; linarith
      exact ⟨0, -S.bending * 1 * k, δxs, δzs, δφ, hx, hz, hφ, hlin,
        ⟨hx0, hz0, by simp [hφ_eq], (mul_eq_zero.mp hPzL).resolve_left hP0, hφL⟩,
        ξ, hξ, Or.inr (Or.inr hφ_ne)⟩
    · obtain ⟨δxs, δzs, δφ, hx, hz, hφ, hlin, hx0, hz0, hφ_eq, hPzs, hnt⟩ :=
        oscillatory_mode_construct hS hL hosc (P * cos x) (cos x) (sin x)
      have hcs_ne : cos x ≠ 0 ∨ sin x ≠ 0 := by
        by_contra! h0; have h1 := Real.sin_sq_add_cos_sq x; rw [h0.1, h0.2] at h1; norm_num at h1
      obtain ⟨ξ, hξ, hφ_ne⟩ := hnt hcs_ne
      have hφ0 : δφ 0 = 0 := by rw [hφ_eq 0, neg_div, mul_div_cancel_left₀ _ hP0]; simp
      have hφL : δφ L = 0 := by
        rw [hφ_eq L, neg_div, mul_div_cancel_left₀ _ hP0]
        change -cos x + cos x * cos (k * L) + sin x * sin (k * L) = 0; rw [hkL]
        calc -cos x + cos x * cos (2 * x) + sin x * sin (2 * x)
            = cos x * (cos (2 * x) - 1) + sin x * sin (2 * x) := by ring
          _ = 0 := by rw [cos_two_mul_sub_one, sin_two_mul_eq]; ring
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
                  rw [cos_two_mul_sub_one, sin_two_mul_eq]; ring
          _ = 0 := by rw [Real.sin_sq_add_cos_sq, h2k]; ring
      exact ⟨P * cos x, -S.bending * sin x * k, δxs, δzs, δφ, hx, hz, hφ, hlin,
        ⟨hx0, hz0, hφ0, (mul_eq_zero.mp hPzL).resolve_left hP0, hφL⟩,
        ξ, hξ, Or.inr (Or.inr hφ_ne)⟩

/-- In physical compression `0 < P < EA` (`1 - P / EA > 0`), `1 + β P > 0` and `(1 + β P) P > 0`
hold unconditionally for every positive section regardless of `Γ`. -/
theorem reissnerOscillatory_of_compression {S : SectionStiffness} (hS : S.IsPositive)
    {P : ℝ} (hP : 0 < P) (hP_lt : P < S.axial) :
    0 < 1 + S.reissnerBeta * P ∧ 0 < (1 + S.reissnerBeta * P) * P := by
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have h1 : 0 < 1 - P / S.axial := sub_pos.mpr ((div_lt_one hEA).mpr hP_lt)
  have hbeta : 1 + S.reissnerBeta * P = (1 - P / S.axial) + P / S.shear := by
    rw [S.reissnerBeta_def]; ring
  have hpos : 0 < 1 + S.reissnerBeta * P := by rw [hbeta]; positivity
  exact ⟨hpos, mul_pos hpos hP⟩

/-- For `0 < P < EA` and `k L / 2 ∈ (0, π)`, the secondary clamped-clamped transcendental branch
`tan(k L / 2) = (1 - P / EA) P L / (2 k EI)` (and its cosine-cleared form) has no solution. -/
theorem reissnerClampedClamped_no_secondary_root_in_compression
    {S : SectionStiffness} (hS : S.IsPositive) {L P : ℝ} (hL : 0 < L)
    (hP : 0 < P) (hP_lt : P < S.axial)
    (hx : reissnerWavenumber S P * L / 2 ∈ Ioo 0 Real.pi) :
    let k := reissnerWavenumber S P
    2 * k * sin (k * L / 2) ≠ (1 - P / S.axial) * P * L / S.bending * cos (k * L / 2) ∧
      tan (k * L / 2) ≠ (1 - P / S.axial) * P * L / (2 * k * S.bending) := by
  intro k; obtain ⟨h1β, hosc⟩ := reissnerOscillatory_of_compression hS hP hP_lt
  obtain ⟨hk_pos, hk_sq⟩ : 0 < k ∧ S.bending * k ^ 2 = (1 + S.reissnerBeta * P) * P :=
    reissnerWavenumber_pos_and_sq hS hosc
  have hk0 := hk_pos.ne'; have hEI0 := S.bending_ne_zero hS; have hP0 := hP.ne'
  have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  set x := k * L / 2; set c := (1 - P / S.axial) / (1 + S.reissnerBeta * P)
  have h1_pos : 0 < 1 - P / S.axial := sub_pos.mpr ((div_lt_one hEA).mpr hP_lt)
  have h1β_gt : 1 - P / S.axial < 1 + S.reissnerBeta * P := by
    have hb : 1 + S.reissnerBeta * P = (1 - P / S.axial) + P / S.shear := by
      rw [S.reissnerBeta_def]; ring
    rw [hb]; linarith [div_pos hP hGA]
  have hc_pos : 0 < c := div_pos h1_pos h1β; have hc_lt_one : c < 1 := (div_lt_one h1β).mpr h1β_gt
  have hrhs_tan : (1 - P / S.axial) * P * L / (2 * k * S.bending) = c * x := by
    dsimp only [c, x]
    have h2 : 2 * k * S.bending * k = 2 * ((1 + S.reissnerBeta * P) * P) := by rw [← hk_sq]; ring
    calc (1 - P / S.axial) * P * L / (2 * k * S.bending)
        = (1 - P / S.axial) * P * L * k / (2 * k * S.bending * k) := by field_simp [hk0, hEI0]
      _ = (1 - P / S.axial) / (1 + S.reissnerBeta * P) * (k * L / 2) := by
            rw [h2]; field_simp [h1β.ne', hP0]
  have hrhs_cos : (1 - P / S.axial) * P * L / S.bending = 2 * k * (c * x) := by
    rw [← hrhs_tan]; field_simp [hk0, hEI0]
  rw [hrhs_tan, hrhs_cos]
  have hx_Ioo : x ∈ Ioo 0 Real.pi := hx
  have hcx_pos : 0 < c * x := mul_pos hc_pos hx_Ioo.1
  have hcx_lt : c * x < x := by nlinarith [hx_Ioo.1, hc_lt_one]
  have hsin_pos : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx_Ioo.1 hx_Ioo.2
  rcases lt_trichotomy x (Real.pi / 2) with hlt | heq | hgt
  · have hcos_pos : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx_Ioo.1], hlt⟩
    have htan_gt : c * x < tan x := hcx_lt.trans (Real.lt_tan hx_Ioo.1 hlt)
    refine ⟨?_, htan_gt.ne'⟩
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan_gt
    exact (by nlinarith [htan_gt, hk_pos] : 2 * k * (c * x) * cos x < 2 * k * sin x).ne'
  · rw [heq, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.tan_pi_div_two]
    rw [heq] at hcx_pos; simp only [mul_one, mul_zero]
    exact ⟨(by positivity : 0 < 2 * k).ne', hcx_pos.ne⟩
  · have hcos_neg : cos x < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos, hx_Ioo.2])
    have htan_neg : tan x < 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_neg_of_pos_of_neg hsin_pos hcos_neg
    have hprod_neg : 2 * k * (c * x) * cos x < 0 := mul_neg_of_pos_of_neg (by positivity) hcos_neg
    exact ⟨(hprod_neg.trans (by positivity)).ne', (htan_neg.trans hcx_pos).ne⟩

private lemma wavenumber_mul_eq_iff_haringxEq {S : SectionStiffness} (hS : S.IsPositive)
    (m Lb : ℝ) {L P : ℝ} (hL : 0 < L) (hosc : 0 < (1 + S.reissnerBeta * P) * P)
    (hm : 0 < m) (hLb : 0 < Lb) (hmLb : m * Lb = Real.pi * L) :
    reissnerWavenumber S P * L = m ↔
      (1 + S.reissnerBeta * P) * P = eulerBucklingLoad S.bending Lb := by
  obtain ⟨hk_pos, hk_sq⟩ := reissnerWavenumber_pos_and_sq hS hosc
  have hEI := S.bending_pos hS; have hkL_pos : 0 < reissnerWavenumber S P * L := mul_pos hk_pos hL
  rw [eulerBucklingLoad_def, eq_div_iff (pow_ne_zero 2 hLb.ne')]
  have hsq_id : ((1 + S.reissnerBeta * P) * P * Lb ^ 2 - S.bending * Real.pi ^ 2) * L ^ 2 =
      S.bending * Lb ^ 2 * ((reissnerWavenumber S P * L) ^ 2 - m ^ 2) := by
    calc ((1 + S.reissnerBeta * P) * P * Lb ^ 2 - S.bending * Real.pi ^ 2) * L ^ 2
        = (1 + S.reissnerBeta * P) * P * L ^ 2 * Lb ^ 2 - S.bending * (Real.pi * L) ^ 2 := by ring
      _ = (S.bending * reissnerWavenumber S P ^ 2) * L ^ 2 * Lb ^ 2 -
            S.bending * (m * Lb) ^ 2 := by rw [hk_sq, hmLb]
      _ = S.bending * Lb ^ 2 * ((reissnerWavenumber S P * L) ^ 2 - m ^ 2) := by ring
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 : ((1 + S.reissnerBeta * P) * P * Lb ^ 2 - S.bending * Real.pi ^ 2) * L ^ 2 = 0 := by
      rw [hsq_id, heq, sub_self, mul_zero]
    linarith [(mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hL.ne')]
  · have h0 : S.bending * Lb ^ 2 * ((reissnerWavenumber S P * L) ^ 2 - m ^ 2) = 0 := by
      rw [← hsq_id, heq, sub_self, zero_mul]
    have hsq : (reissnerWavenumber S P * L) ^ 2 - m ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    nlinarith [hkL_pos, hm, hsq]

/-- Unified fundamental-mode compressive bifurcation characterization (`0 < P < EA`):
on `(0, π L / L_b]`, nontrivial linearized perturbations exist iff `(1 + β P) P = P_E(L_b)` with
`L_b = 2 L` (clamped-free), `L_b = L` (simply supported), and `L_b = L / 2` (clamped-clamped). -/
theorem reissnerCompressiveBifurcation_iff_haringxEq {S : SectionStiffness} (hS : S.IsPositive)
    {L P : ℝ} (hL : 0 < L) (hP : 0 < P) (hP_lt : P < S.axial) :
    let k := reissnerWavenumber S P
    (k * L ≤ Real.pi / 2 →
      ((∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
          DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
          ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
          LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∧
          ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
        (1 + S.reissnerBeta * P) * P = eulerBucklingLoad S.bending (2 * L))) ∧
    (k * L ≤ Real.pi →
      ((∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
          DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
          ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
          LinearSimplySupportedBC L δZab δMab δxs δzs ∧
          ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
        (1 + S.reissnerBeta * P) * P = eulerBucklingLoad S.bending L)) ∧
    (k * L ≤ 2 * Real.pi →
      ((∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
          DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
          ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ ∧
          LinearClampedClampedBC L δxs δzs δφ ∧
          ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ↔
        (1 + S.reissnerBeta * P) * P = eulerBucklingLoad S.bending (L / 2))) := by
  intro k; obtain ⟨_, hosc⟩ := reissnerOscillatory_of_compression hS hP hP_lt
  obtain ⟨hk_pos, _⟩ : 0 < k ∧ S.bending * k ^ 2 = (1 + S.reissnerBeta * P) * P :=
    reissnerWavenumber_pos_and_sq hS hosc
  have hkL_pos : 0 < k * L := mul_pos hk_pos hL; have hpi := Real.pi_pos
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [reissnerClampedFree_nontrivial_iff hS hL hosc,
      ← wavenumber_mul_eq_iff_haringxEq hS (Real.pi / 2) (2 * L) hL hosc
        (by positivity) (by positivity) (by ring)]
    refine ⟨fun hc ↦ (lt_or_eq_of_le hle).elim
      (fun hlt ↦ absurd hc (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne') id,
      fun h ↦ by rw [h, Real.cos_pi_div_two]⟩
  · rw [reissnerSimplySupported_nontrivial_iff hS hL hosc,
      ← wavenumber_mul_eq_iff_haringxEq hS Real.pi L hL hosc hpi hL (by ring)]
    refine ⟨fun hs ↦ (lt_or_eq_of_le hle).elim
      (fun hlt ↦ absurd hs (Real.sin_pos_of_pos_of_lt_pi hkL_pos hlt).ne') id,
      fun h ↦ by rw [h, Real.sin_pi]⟩
  · have hcc : _ ↔ _ := reissnerClampedClamped_nontrivial_iff hS hL hosc
    rw [hcc, ← wavenumber_mul_eq_iff_haringxEq hS (2 * Real.pi) (L / 2) hL hosc
      (by positivity) (by positivity) (by ring)]
    refine ⟨fun hdisj ↦ ?_, fun h ↦ Or.inl ?_⟩
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hx : reissnerWavenumber S P * L / 2 ∈ Ioo 0 Real.pi :=
          ⟨by dsimp only [k] at hkL_pos; linarith, by dsimp only [k] at hlt; linarith⟩
        rcases hdisj with hs | hsec
        · exact absurd hs (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
        · exact absurd hsec
            (reissnerClampedClamped_no_secondary_root_in_compression hS hL hP hP_lt hx).1
      · exact heq
    · rw [h, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_pi]

/-- Reissner-Haringx compressive critical load `P_{Rc} = 2 P_E / (1 + √(1 + 4 β P_E))`, smoothly
extending `(√(1 + 4 β P_E) - 1) / (2 β)` across `β = 0` (`Γ = 1`, where `P_{Rc} = P_E`). -/
def reissnerCritLoad (S : SectionStiffness) (Lb : ℝ) : ℝ :=
  2 * eulerBucklingLoad S.bending Lb /
    (1 + sqrt (1 + 4 * S.reissnerBeta * eulerBucklingLoad S.bending Lb))
theorem reissnerCritLoad_def (S : SectionStiffness) (Lb : ℝ) :
    reissnerCritLoad S Lb = 2 * eulerBucklingLoad S.bending Lb /
      (1 + sqrt (1 + 4 * S.reissnerBeta * eulerBucklingLoad S.bending Lb)) := by rfl

/-- Reissner-Haringx critical compressive strain `ε_{Rc} = P_{Rc} / EA`. -/
def reissnerCritStrain (S : SectionStiffness) (Lb : ℝ) : ℝ := reissnerCritLoad S Lb / S.axial
theorem reissnerCritStrain_def (S : SectionStiffness) (Lb : ℝ) :
    reissnerCritStrain S Lb = reissnerCritLoad S Lb / S.axial := by rfl

/-- Kirchhoff extensible shear-rigid critical compressive load
`P_K = (EA / 2) (1 - √(1 - 4 P_E / EA))`. -/
def kirchhoffCritLoad (EA EI Lb : ℝ) : ℝ :=
  EA / 2 * (1 - sqrt (1 - 4 * eulerBucklingLoad EI Lb / EA))
theorem kirchhoffCritLoad_def (EA EI Lb : ℝ) :
    kirchhoffCritLoad EA EI Lb =
      EA / 2 * (1 - sqrt (1 - 4 * eulerBucklingLoad EI Lb / EA)) := by rfl

/-- Kirchhoff extensible shear-rigid critical compressive strain `ε_K = P_K / EA`. -/
def kirchhoffCritStrain (S : SectionStiffness) (Lb : ℝ) : ℝ :=
  kirchhoffCritLoad S.axial S.bending Lb / S.axial
theorem kirchhoffCritStrain_def (S : SectionStiffness) (Lb : ℝ) :
    kirchhoffCritStrain S Lb = kirchhoffCritLoad S.axial S.bending Lb / S.axial := by rfl

/-- Equivalence of `reissnerCritLoad` with the Haringx radical formulas in terms of `β ≠ 0` and
`Γ = GA_s / EA ≠ 1`. -/
theorem reissnerCritLoad_eq_haringx {S : SectionStiffness} (hS : S.IsPositive) (Lb : ℝ)
    (hΓ : S.stiffnessRatio ≠ 1)
    (hdisc : 0 ≤ 1 + 4 * S.reissnerBeta * eulerBucklingLoad S.bending Lb) :
    let PE := eulerBucklingLoad S.bending Lb
    let Γ := S.stiffnessRatio
    reissnerCritLoad S Lb = (sqrt (1 + 4 * S.reissnerBeta * PE) - 1) / (2 * S.reissnerBeta) ∧
      reissnerCritLoad S Lb =
        S.axial / 2 * (Γ / (1 - Γ)) * (sqrt (1 + 4 * (1 - Γ) / Γ * (PE / S.axial)) - 1) := by
  intro PE Γ; have hEA0 := S.axial_ne_zero hS; have hGA0 := S.shear_ne_zero hS
  have hΓ0 := S.stiffnessRatio_ne_zero hS; have h1Γ : 1 - Γ ≠ 0 := sub_ne_zero.mpr hΓ.symm
  have hβ0 : S.reissnerBeta ≠ 0 := mt (S.reissnerBeta_eq_zero_iff_stiffnessRatio_eq_one hS).mp hΓ
  set d := sqrt (1 + 4 * S.reissnerBeta * PE)
  have hd_pos : 0 < 1 + d := by positivity
  have hd_sq : d ^ 2 = 1 + 4 * S.reissnerBeta * PE := Real.sq_sqrt hdisc
  have h1 : reissnerCritLoad S Lb = (d - 1) / (2 * S.reissnerBeta) := by
    rw [reissnerCritLoad_def]; change 2 * PE / (1 + d) = (d - 1) / (2 * S.reissnerBeta)
    rw [div_eq_div_iff hd_pos.ne' (mul_ne_zero two_ne_zero hβ0)]; nlinarith [hd_sq]
  have hrad : 1 + 4 * (1 - Γ) / Γ * (PE / S.axial) = 1 + 4 * S.reissnerBeta * PE := by
    rw [S.reissnerBeta_eq_div_stiffnessRatio hEA0 hGA0]; dsimp only [Γ]; field_simp [hΓ0, hEA0]
  refine ⟨h1, ?_⟩
  rw [h1, hrad]; change (d - 1) / (2 * S.reissnerBeta) = S.axial / 2 * (Γ / (1 - Γ)) * (d - 1)
  rw [S.reissnerBeta_eq_div_stiffnessRatio hEA0 hGA0]; dsimp only [Γ]; field_simp [h1Γ, hΓ0, hEA0]

/-- Slenderness representations of `reissnerCritStrain` and `kirchhoffCritStrain`. -/
theorem reissner_and_kirchhoff_critStrain_eq_slenderness {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) :
    let Γ := S.stiffnessRatio; let s := S.slenderness Lb
    reissnerCritStrain S Lb =
        2 * Real.pi ^ 2 / (s ^ 2 * (1 + sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2)))) ∧
      (Γ ≠ 1 → 0 ≤ 1 + 4 * S.reissnerBeta * eulerBucklingLoad S.bending Lb →
        reissnerCritStrain S Lb =
          Γ / (2 * (1 - Γ)) * (sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2)) - 1)) ∧
      kirchhoffCritStrain S Lb = (1 - sqrt (1 - 4 * Real.pi ^ 2 / s ^ 2)) / 2 := by
  intro Γ s; have hEA0 := S.axial_ne_zero hS; have hGA0 := S.shear_ne_zero hS
  have hΓ0 := S.stiffnessRatio_ne_zero hS; have hs0 : s ≠ 0 := (S.slenderness_pos hS hLb).ne'
  have hPE_div : eulerBucklingLoad S.bending Lb / S.axial = Real.pi ^ 2 / s ^ 2 :=
    eulerBucklingLoad_div_axial_eq hS hLb
  have hrad : 4 * S.reissnerBeta * eulerBucklingLoad S.bending Lb =
      4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2) := by
    calc 4 * S.reissnerBeta * eulerBucklingLoad S.bending Lb
        = 4 * (S.reissnerBeta * S.axial) * (eulerBucklingLoad S.bending Lb / S.axial) := by
            field_simp [hEA0]
      _ = 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2) := by
            rw [hPE_div, S.reissnerBeta_eq_div_stiffnessRatio hEA0 hGA0]
            dsimp only [Γ]; field_simp [hΓ0, hEA0, hs0]
  have hd_pos : 0 < 1 + sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2)) := by positivity
  refine ⟨?_, fun hΓ hdisc ↦ ?_, ?_⟩
  · rw [reissnerCritStrain_def, reissnerCritLoad_def, hrad]
    calc 2 * eulerBucklingLoad S.bending Lb /
            (1 + sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2))) / S.axial
        = 2 * (eulerBucklingLoad S.bending Lb / S.axial) /
            (1 + sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2))) := by ring
      _ = 2 * Real.pi ^ 2 / (s ^ 2 * (1 + sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2)))) :=
          by rw [hPE_div]; field_simp [hs0, hd_pos.ne']
  · have hload := (reissnerCritLoad_eq_haringx hS Lb hΓ hdisc).2
    have h1Γ : 1 - Γ ≠ 0 := sub_ne_zero.mpr hΓ.symm
    have h_in : 1 + 4 * (1 - S.stiffnessRatio) / S.stiffnessRatio *
        (eulerBucklingLoad S.bending Lb / S.axial) =
        1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2) := by
      rw [hPE_div]; dsimp only [Γ]; field_simp [hΓ0, hs0]
    rw [reissnerCritStrain_def, hload, h_in]; dsimp only [Γ]; field_simp [hEA0, h1Γ]
  · rw [kirchhoffCritStrain_def, kirchhoffCritLoad_def]
    have h4 : 4 * eulerBucklingLoad S.bending Lb / S.axial = 4 * Real.pi ^ 2 / s ^ 2 := by
      rw [mul_div_assoc, hPE_div, mul_div_assoc]
    rw [h4]; field_simp [hEA0]

/-- `reissnerCritLoad S Lb` is a strictly positive root of `(1 + β P) P = P_E`, is minimal among
all positive roots for any `Γ > 0`, and is the unique positive root whenever `Γ ≤ 1`. -/
theorem reissnerCritLoad_root_and_le {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) :
    let PE := eulerBucklingLoad S.bending Lb
    (0 ≤ 1 + 4 * S.reissnerBeta * PE →
      0 < reissnerCritLoad S Lb ∧
        (1 + S.reissnerBeta * reissnerCritLoad S Lb) * reissnerCritLoad S Lb = PE) ∧
    (∀ P : ℝ, 0 < P → (1 + S.reissnerBeta * P) * P = PE →
      0 ≤ 1 + 4 * S.reissnerBeta * PE ∧ reissnerCritLoad S Lb ≤ P) ∧
    (S.stiffnessRatio ≤ 1 → ∀ P : ℝ,
      (0 < P ∧ (1 + S.reissnerBeta * P) * P = PE) ↔ P = reissnerCritLoad S Lb) := by
  intro PE; have hPE : 0 < PE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  set d := sqrt (1 + 4 * S.reissnerBeta * PE); have hd1 : 0 < 1 + d := by positivity
  have hdef : reissnerCritLoad S Lb = 2 * PE / (1 + d) := by rw [reissnerCritLoad_def]
  have hroot (hdisc : 0 ≤ 1 + 4 * S.reissnerBeta * PE) :
      0 < reissnerCritLoad S Lb ∧
        (1 + S.reissnerBeta * reissnerCritLoad S Lb) * reissnerCritLoad S Lb = PE := by
    have hd_sq : d ^ 2 = 1 + 4 * S.reissnerBeta * PE := Real.sq_sqrt hdisc
    refine ⟨by rw [hdef]; exact div_pos (by positivity) hd1, ?_⟩
    have hβP : 1 + S.reissnerBeta * (2 * PE / (1 + d)) = (1 + d) / 2 := by
      field_simp [hd1.ne']; nlinarith [hd_sq]
    rw [hdef, hβP]; field_simp [hd1.ne']
  refine ⟨hroot, fun P hP hEq ↦ ?_, fun hΓ1 P ↦ ?_⟩
  · have hsq_id : 1 + 4 * S.reissnerBeta * PE = (1 + 2 * S.reissnerBeta * P) ^ 2 := by
      rw [← hEq]; ring
    have hdisc : 0 ≤ 1 + 4 * S.reissnerBeta * PE := by rw [hsq_id]; positivity
    have hle_d : 1 + 2 * S.reissnerBeta * P ≤ d := by
      dsimp only [d]; rw [hsq_id, Real.sqrt_sq_eq_abs]; exact le_abs_self _
    refine ⟨hdisc, ?_⟩; rw [hdef, div_le_iff₀ hd1]; nlinarith [hle_d, hP, hEq]
  · have hβ_nonneg : 0 ≤ S.reissnerBeta := by
      rw [S.reissnerBeta_eq_div_stiffnessRatio (S.axial_ne_zero hS) (S.shear_ne_zero hS)]
      exact div_nonneg (sub_nonneg.mpr hΓ1)
        (mul_pos (S.stiffnessRatio_pos hS) (S.axial_pos hS)).le
    obtain ⟨hPRc_pos, hPRc_eq⟩ := hroot (by positivity)
    refine ⟨fun ⟨hP, hEq⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨hPRc_pos, hPRc_eq⟩⟩
    have hdiff : (P - reissnerCritLoad S Lb) *
        (1 + S.reissnerBeta * (P + reissnerCritLoad S Lb)) = 0 := by linarith [hEq, hPRc_eq]
    have hpos_f : 0 < 1 + S.reissnerBeta * (P + reissnerCritLoad S Lb) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos_f.ne')

/-- Comparison of `reissnerCritLoad`, `eulerBucklingLoad`, and `kirchhoffCritLoad`, establishing
`P_{Rc} < P_E` for `Γ < 1`, `P_{Rc} = P_E` for `Γ = 1`, `P_E < P_{Rc}` for `1 < Γ`, and the strict
compressive critical strain ordering `0 < ε_{Rc} < π^2 / s^2 < ε_K < 1 / 2` for `Γ < 1` and
`2 π < s`. -/
theorem reissner_euler_kirchhoff_ordering {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) :
    let PE := eulerBucklingLoad S.bending Lb; let s := S.slenderness Lb
    (S.stiffnessRatio < 1 → reissnerCritLoad S Lb < PE) ∧
    (S.stiffnessRatio = 1 → reissnerCritLoad S Lb = PE) ∧
    (1 < S.stiffnessRatio → 0 ≤ 1 + 4 * S.reissnerBeta * PE → PE < reissnerCritLoad S Lb) ∧
    (2 * Real.pi < s →
      (1 - kirchhoffCritLoad S.axial S.bending Lb / S.axial) *
          kirchhoffCritLoad S.axial S.bending Lb = PE ∧
        reissnerCritLoad S Lb < kirchhoffCritLoad S.axial S.bending Lb ∧
        PE < kirchhoffCritLoad S.axial S.bending Lb ∧
        (S.stiffnessRatio < 1 →
          0 < reissnerCritStrain S Lb ∧ reissnerCritStrain S Lb < Real.pi ^ 2 / s ^ 2 ∧
            Real.pi ^ 2 / s ^ 2 < kirchhoffCritStrain S Lb ∧
              kirchhoffCritStrain S Lb < 1 / 2)) := by
  intro PE s; have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hPE : 0 < PE := eulerBucklingLoad_pos (S.bending_pos hS) hLb
  have hs_pos : 0 < s := S.slenderness_pos hS hLb
  set d := sqrt (1 + 4 * S.reissnerBeta * PE); have hd1 : 0 < 1 + d := by positivity
  have hdef : reissnerCritLoad S Lb = 2 * PE / (1 + d) := by rw [reissnerCritLoad_def]
  have hlt_eul (hΓ : S.stiffnessRatio < 1) : reissnerCritLoad S Lb < PE := by
    have hβ : 0 < S.reissnerBeta := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ
    have hd_gt : 1 < d := by dsimp only [d]; rw [Real.lt_sqrt zero_le_one]; nlinarith [hβ, hPE]
    rw [hdef, div_lt_iff₀ hd1]; nlinarith [hd_gt, hPE]
  refine ⟨hlt_eul, fun hΓ ↦ ?_, fun hΓ hdisc ↦ ?_, fun hs_gt ↦ ?_⟩
  · have hβ0 : S.reissnerBeta = 0 := (S.reissnerBeta_eq_zero_iff_stiffnessRatio_eq_one hS).mpr hΓ
    rw [reissnerCritLoad_def, hβ0]; dsimp only [PE]; norm_num
  · have hβ : S.reissnerBeta < 0 := (S.reissnerBeta_neg_iff_one_lt_stiffnessRatio hS).mpr hΓ
    have hd_lt : d < 1 := by
      have hd_sq : d ^ 2 = 1 + 4 * S.reissnerBeta * PE := Real.sq_sqrt hdisc
      nlinarith [hd_sq, hβ, hPE, Real.sqrt_nonneg (1 + 4 * S.reissnerBeta * PE)]
    rw [hdef, lt_div_iff₀ hd1]; nlinarith [hd_lt, hPE]
  · have hPE_div : PE / S.axial = Real.pi ^ 2 / s ^ 2 := eulerBucklingLoad_div_axial_eq hS hLb
    have h4_lt : 4 * PE / S.axial < 1 := by
      have hsq : 4 * Real.pi ^ 2 < s ^ 2 := by nlinarith [Real.pi_pos, hs_gt]
      have hdiv : 4 * Real.pi ^ 2 / s ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hs_pos)).mpr hsq
      rwa [mul_div_assoc, hPE_div, ← mul_div_assoc]
    set dK := sqrt (1 - 4 * PE / S.axial)
    have hdK_pos : 0 < dK := Real.sqrt_pos.mpr (sub_pos.mpr h4_lt)
    have hdK_sq : dK ^ 2 = 1 - 4 * PE / S.axial := Real.sq_sqrt (sub_pos.mpr h4_lt).le
    have hdK_lt : dK < 1 := by nlinarith [hdK_sq, div_pos (by positivity : 0 < 4 * PE) hEA, hdK_pos]
    have hdK1 : 0 < 1 + dK := by positivity
    have hcancel : S.axial * (4 * PE / S.axial) = 4 * PE := mul_div_cancel₀ _ hEA.ne'
    have hKdef : kirchhoffCritLoad S.axial S.bending Lb = S.axial / 2 * (1 - dK) :=
      kirchhoffCritLoad_def _ _ _
    have hPK_alt : kirchhoffCritLoad S.axial S.bending Lb = 2 * PE / (1 + dK) := by
      rw [hKdef, eq_div_iff hdK1.ne']; nlinarith [hdK_sq, hcancel]
    have hPK_root : (1 - kirchhoffCritLoad S.axial S.bending Lb / S.axial) *
        kirchhoffCritLoad S.axial S.bending Lb = PE := by
      rw [hPK_alt]
      have h1 : 1 - 2 * PE / (1 + dK) / S.axial = (1 + dK) / 2 := by
        field_simp [hEA.ne', hdK1.ne']; nlinarith [hdK_sq, hcancel]
      rw [h1]; field_simp [hdK1.ne']
    have hR_lt_K : reissnerCritLoad S Lb < kirchhoffCritLoad S.axial S.bending Lb := by
      have hrad_lt : 1 - 4 * PE / S.axial < 1 + 4 * S.reissnerBeta * PE := by
        rw [S.reissnerBeta_def]; have hpos_sh : 0 < 4 * PE / S.shear := by positivity
        linarith [show 4 * (1 / S.shear - 1 / S.axial) * PE =
          4 * PE / S.shear - 4 * PE / S.axial by ring]
      have hdK_lt_d : dK < d := Real.sqrt_lt_sqrt (sub_pos.mpr h4_lt).le hrad_lt
      rw [hdef, hPK_alt, div_lt_div_iff₀ hd1 hdK1]; nlinarith [hdK_lt_d, hPE]
    have hE_lt_K : PE < kirchhoffCritLoad S.axial S.bending Lb := by
      rw [hPK_alt, lt_div_iff₀ hdK1]; nlinarith [hdK_lt, hPE]
    refine ⟨hPK_root, hR_lt_K, hE_lt_K, fun hΓ ↦ ?_⟩
    have hβ : 0 < S.reissnerBeta := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ
    have hR_pos : 0 < reissnerCritLoad S Lb :=
      ((reissnerCritLoad_root_and_le hS hLb).1 (by positivity)).1
    have hPK_half : kirchhoffCritLoad S.axial S.bending Lb < S.axial / 2 := by
      rw [hKdef]; nlinarith [hdK_pos, hEA]
    refine ⟨by rw [reissnerCritStrain_def]; exact div_pos hR_pos hEA,
      by rw [reissnerCritStrain_def, ← hPE_div]; exact div_lt_div_of_pos_right (hlt_eul hΓ) hEA,
      by rw [kirchhoffCritStrain_def, ← hPE_div]; exact div_lt_div_of_pos_right hE_lt_K hEA, ?_⟩
    rw [kirchhoffCritStrain_def, div_lt_iff₀ hEA]; linarith [hPK_half]

/-- Slender-column asymptotic limit (`Lb → ∞`, `s → ∞`): `P_{Rc} / P_E → 1` and
`s^2 ε_{Rc} → π^2` (Euler hyperbola). -/
theorem reissnerCritStrain_tendsto_slender {S : SectionStiffness} (hS : S.IsPositive) :
    Tendsto (fun Lb ↦ reissnerCritLoad S Lb / eulerBucklingLoad S.bending Lb) atTop (𝓝 1) ∧
      Tendsto (fun Lb ↦ S.slenderness Lb ^ 2 * reissnerCritStrain S Lb)
        atTop (𝓝 (Real.pi ^ 2)) := by
  have hEI := S.bending_pos hS; have hEA := S.axial_pos hS
  have hPE_zero : Tendsto (fun Lb : ℝ ↦ eulerBucklingLoad S.bending Lb) atTop (𝓝 0) := by
    have h0 : Tendsto (fun Lb : ℝ ↦ S.bending * Real.pi ^ 2 * (Lb⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.pow 2).const_mul (S.bending * Real.pi ^ 2)
    exact h0.congr fun Lb ↦ by rw [eulerBucklingLoad_def]; ring
  let g (x : ℝ) : ℝ := 2 / (1 + sqrt (1 + 4 * S.reissnerBeta * x))
  have hg_cont : ContinuousAt g 0 := continuousAt_const.div
    (continuous_const.add (continuous_const.add
      (continuous_const.mul continuous_id')).sqrt).continuousAt (by simp)
  have hg0 : g 0 = 1 := by dsimp only [g]; norm_num
  have ht1_aux : Tendsto (fun Lb ↦ g (eulerBucklingLoad S.bending Lb)) atTop (𝓝 1) := by
    rw [← hg0]; exact hg_cont.tendsto.comp hPE_zero
  have ht1 : Tendsto (fun Lb ↦ reissnerCritLoad S Lb / eulerBucklingLoad S.bending Lb)
      atTop (𝓝 1) := ht1_aux.congr' <|
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun Lb hLb ↦ by
      dsimp only [g]; have hPE := eulerBucklingLoad_pos hEI hLb
      rw [reissnerCritLoad_def]; field_simp [hPE.ne']
  refine ⟨ht1, ?_⟩
  have ht2_aux : Tendsto (fun Lb ↦ Real.pi ^ 2 *
      (reissnerCritLoad S Lb / eulerBucklingLoad S.bending Lb)) atTop (𝓝 (Real.pi ^ 2)) := by
    simpa only [mul_one] using ht1.const_mul (Real.pi ^ 2)
  exact ht2_aux.congr' <| (Filter.eventually_gt_atTop (0 : ℝ)).mono fun Lb hLb ↦ by
    dsimp only; have hPE := eulerBucklingLoad_pos hEI hLb; have hs := S.slenderness_pos hS hLb
    have hpi : Real.pi ^ 2 = S.slenderness Lb ^ 2 * (eulerBucklingLoad S.bending Lb / S.axial) :=
      by rw [eulerBucklingLoad_div_axial_eq hS hLb, mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
    rw [reissnerCritStrain_def, hpi]; field_simp [hPE.ne', hEA.ne']

/-- Stocky-column asymptotic limit (`Lb → 0⁺`, `s → 0⁺`) for `Γ < 1`:
`s ε_{Rc} → π √(Γ / (1 - Γ))`. -/
theorem reissnerCritStrain_tendsto_stocky {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) :
    Tendsto (fun Lb ↦ S.slenderness Lb * reissnerCritStrain S Lb) (𝓝[>] 0)
      (𝓝 (Real.pi * sqrt (S.stiffnessRatio / (1 - S.stiffnessRatio)))) := by
  set Γ := S.stiffnessRatio; have hΓ_pos : 0 < Γ := S.stiffnessRatio_pos hS
  have h1Γ_pos : 0 < 1 - Γ := sub_pos.mpr hΓ1; have hpi := Real.pi_pos
  set c := 4 * Real.pi ^ 2 * (1 - Γ) / Γ
  have hc_pos : 0 < c := div_pos (mul_pos (by positivity) h1Γ_pos) hΓ_pos
  let F (Lb : ℝ) : ℝ := 2 * Real.pi ^ 2 / (S.slenderness Lb + sqrt (S.slenderness Lb ^ 2 + c))
  have hsl_cont : Continuous (fun Lb ↦ S.slenderness Lb) := by
    simpa only [SectionStiffness.slenderness_def] using continuous_id'.div_const S.radiusOfInertia
  have hF_cont : ContinuousAt F 0 := continuousAt_const.div
    (hsl_cont.add ((hsl_cont.pow 2).add continuous_const).sqrt).continuousAt
    (by simp [SectionStiffness.slenderness_def, (Real.sqrt_pos.mpr hc_pos).ne'])
  have hF0 : F 0 = Real.pi * sqrt (Γ / (1 - Γ)) := by
    have hF0_simp : F 0 = 2 * Real.pi ^ 2 / sqrt c := by simp [F, SectionStiffness.slenderness_def]
    rw [hF0_simp]
    have hlhs_pos : 0 < 2 * Real.pi ^ 2 / sqrt c :=
      div_pos (by positivity) (Real.sqrt_pos.mpr hc_pos)
    have hrhs_pos : 0 < Real.pi * sqrt (Γ / (1 - Γ)) :=
      mul_pos hpi (Real.sqrt_pos.mpr (div_pos hΓ_pos h1Γ_pos))
    have hsq : (2 * Real.pi ^ 2 / sqrt c) ^ 2 = (Real.pi * sqrt (Γ / (1 - Γ))) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hc_pos.le,
        Real.sq_sqrt (div_pos hΓ_pos h1Γ_pos).le]
      dsimp only [c]; field_simp [hΓ_pos.ne', h1Γ_pos.ne', hpi.ne']; ring
    nlinarith [hlhs_pos, hrhs_pos, hsq]
  have htend : Tendsto F (𝓝[>] 0) (𝓝 (Real.pi * sqrt (Γ / (1 - Γ)))) := by
    rw [← hF0]; exact hF_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
    fun Lb (hLb : 0 < Lb) ↦ ?_))
  have h_eq := (reissner_and_kirchhoff_critStrain_eq_slenderness hS hLb).1
  dsimp only [F]; set s := S.slenderness Lb; have hs_pos : 0 < s := S.slenderness_pos hS hLb
  have hrad_eq : sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2)) = sqrt (s ^ 2 + c) / s := by
    have h_in : 1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2) = (s ^ 2 + c) / s ^ 2 := by
      dsimp only [c]; field_simp [hΓ_pos.ne', hs_pos.ne']
    rw [h_in, Real.sqrt_div (by positivity), Real.sqrt_sq hs_pos.le]
  change 2 * Real.pi ^ 2 / (s + sqrt (s ^ 2 + c)) = s * reissnerCritStrain S Lb
  change reissnerCritStrain S Lb =
    2 * Real.pi ^ 2 / (s ^ 2 * (1 + sqrt (1 + 4 * Real.pi ^ 2 * (1 - Γ) / (Γ * s ^ 2)))) at h_eq
  rw [h_eq, hrad_eq]; have hden : s + sqrt (s ^ 2 + c) ≠ 0 := by positivity
  field_simp [hs_pos.ne', hden]

/-- Kirchhoff shear-rigid limit (`GA_s → ∞` with `EA > 0` and `4 P_E ≤ EA` fixed):
`reissnerCritLoad ⟨EA, GA_s, EI⟩ Lb → kirchhoffCritLoad EA EI Lb`. -/
theorem reissnerCritLoad_tendsto_kirchhoff {EA EI Lb : ℝ} (hEA : 0 < EA)
    (hdisc : 0 ≤ 1 - 4 * eulerBucklingLoad EI Lb / EA) :
    Tendsto (fun GAs ↦ reissnerCritLoad ⟨EA, GAs, EI⟩ Lb) atTop
      (𝓝 (kirchhoffCritLoad EA EI Lb)) := by
  set PE := eulerBucklingLoad EI Lb
  let H (u : ℝ) : ℝ := 2 * PE / (1 + sqrt ((1 - 4 * PE / EA) + 4 * PE * u))
  have hH_cont : ContinuousAt H 0 := continuousAt_const.div
    (continuous_const.add (continuous_const.add
      (continuous_const.mul continuous_id')).sqrt).continuousAt
    (by positivity : 0 < 1 + sqrt ((1 - 4 * PE / EA) + 4 * PE * 0)).ne'
  have hH0 : H 0 = kirchhoffCritLoad EA EI Lb := by
    dsimp only [H]; rw [kirchhoffCritLoad_def, mul_zero, add_zero]
    set dK := sqrt (1 - 4 * PE / EA); have hdK_sq : dK ^ 2 = 1 - 4 * PE / EA := Real.sq_sqrt hdisc
    have hcancel : EA * (4 * PE / EA) = 4 * PE := mul_div_cancel₀ _ hEA.ne'
    change 2 * PE / (1 + dK) = EA / 2 * (1 - dK)
    rw [div_eq_iff (by positivity : (1 + dK) ≠ 0)]; nlinarith [hdK_sq, hcancel]
  have htend : Tendsto (fun GAs : ℝ ↦ H (GAs⁻¹)) atTop (𝓝 (kirchhoffCritLoad EA EI Lb)) := by
    rw [← hH0]; exact hH_cont.tendsto.comp tendsto_inv_atTop_zero
  exact htend.congr fun GAs ↦ by
    dsimp only [H, PE]; rw [reissnerCritLoad_def, SectionStiffness.reissnerBeta_mk]; dsimp only
    have h_in : 1 - 4 * eulerBucklingLoad EI Lb / EA + 4 * eulerBucklingLoad EI Lb * GAs⁻¹ =
        1 + 4 * (1 / GAs - 1 / EA) * eulerBucklingLoad EI Lb := by
      simp only [div_eq_mul_inv]; ring
    rw [h_in]

end Papers.arxiv_2410_04915
