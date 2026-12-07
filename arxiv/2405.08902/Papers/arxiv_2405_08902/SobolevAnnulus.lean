module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v2, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnnulusHolder.Basic
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.Complex.ClosedAnnulus

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Planar Sobolev Spaces, Degree-$j$ Annular Mappings, and Strip Pullbacks

This module develops the planar Sobolev space $W^{1,2}(\Omega; \mathbb{C})$, the Dirichlet energy
integral, weak polar derivatives, the radial projection degree on the unit circle, the admissible
class $\mathcal{H}_j(\mathbb{A}, \mathbb{B})$ of degree-$j$ Sobolev mappings between concentric
annuli, and the exponential strip pullback and polar/logarithmic coordinate formulas used in
David Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v2`, Sections 1.1, 1.4, and 3).

## Main declarations

* `Papers.arxiv_2405_08902.annulusOpens`,
  `Papers.arxiv_2405_08902.closure_openAnnulus_eq_closedAnnulus`,
  `Papers.arxiv_2405_08902.frontier_openAnnulus_eq_union_sphere`: the open annulus as
  `TopologicalSpace.Opens ℂ`, its closure `closedAnnulus r₁ r₂`, and its frontier
  `Metric.sphere 0 r₁ ∪ Metric.sphere 0 r₂`.
* `Papers.arxiv_2405_08902.stripSet`, `Papers.arxiv_2405_08902.stripOpens`: open vertical
  strips `{w : ℂ | a < w.re ∧ w.re < b}`.
* `Papers.arxiv_2405_08902.MemW12Planar`, `Papers.arxiv_2405_08902.weakFDerivPlanar`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy`,
  `Papers.arxiv_2405_08902.conformalDirichletEnergy`: planar $W^{1,2}$ membership, canonical
  weak Fréchet derivative, and planar/conformal Dirichlet energies.
* `Papers.arxiv_2405_08902.weakRadialDeriv`, `Papers.arxiv_2405_08902.weakAngularDeriv`,
  `Papers.arxiv_2405_08902.weakRadialModulusDeriv`: weak polar derivatives $h_N$, $h_T$,
  $|h|_N$, together with `abs_weakRadialModulusDeriv_le`,
  `norm_weakRadialDeriv_sq_add_norm_weakAngularDeriv_sq`, and
  `im_weakAngularDeriv_mul_conj_weakRadialDeriv`.
* `Papers.arxiv_2405_08902.circleRadialProj`,
  `Papers.arxiv_2405_08902.circleDegree_circleRadialProj_zpow`,
  `Papers.arxiv_2405_08902.surjective_circleRadialProj_of_circleDegree_ne_zero`,
  `Papers.arxiv_2405_08902.integral_im_deriv_div_eq_two_pi_mul_circleDegree`,
  `Papers.arxiv_2405_08902.integral_im_deriv_div_periodicCircleLift`: radial projection to
  `Circle`, degree of power maps, surjectivity for nonzero degree, and the one-dimensional
  absolutely continuous logarithmic-derivative winding formula.
* `Papers.arxiv_2405_08902.annularLinearProfile`,
  `Papers.arxiv_2405_08902.degreeJSobolevAnnulusClass`: linear radial boundary profile and
  admissible degree-$j$ annular Sobolev class $\mathcal{H}_j(\mathbb{A}, \mathbb{B})$.
* `Papers.arxiv_2405_08902.hasWeakFDerivOn_comp_exp`,
  `Papers.arxiv_2405_08902.setIntegral_openAnnulus_polar`,
  `Papers.arxiv_2405_08902.setIntegral_openAnnulus_strip`: weak chain rule for
  `h ∘ Complex.exp` on `stripOpens (Real.log r₁) (Real.log r₂)` and polar/strip integral
  change-of-variables formulas.
* `Papers.arxiv_2405_08902.degreeJSobolevAnnulusClass_congr_ae`,
  `Papers.arxiv_2405_08902.mem_degreeJSobolevAnnulusClass_of_contDiffOn`,
  `Papers.arxiv_2405_08902.mem_degreeJSobolevAnnulusClass_rotate`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_rotate`,
  `Papers.arxiv_2405_08902.mem_degreeJSobolevAnnulusClass_scale`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_scale`: almost-everywhere invariance,
  classical $C^1$ membership criterion, and rotation/scaling laws.

## Source correspondence

* `arXiv:2405.08902v2`, Section 1.1 (`Dirichlet integral`) and Section 1.4:
  `MemW12Planar`, `weakFDerivPlanar`, `planarDirichletEnergy`, `conformalDirichletEnergy`,
  `degreeJSobolevAnnulusClass`, `mem_degreeJSobolevAnnulusClass_rotate`,
  `mem_degreeJSobolevAnnulusClass_scale`, `planarDirichletEnergy_scale`.
* `arXiv:2405.08902v2`, Section 3 (`Free Lagrangians`, polar decomposition and angular degree):
  `weakRadialDeriv`, `weakAngularDeriv`, `weakRadialModulusDeriv`,
  `norm_weakRadialDeriv_sq_add_norm_weakAngularDeriv_sq`,
  `im_weakAngularDeriv_mul_conj_weakRadialDeriv`,
  `integral_im_deriv_div_eq_two_pi_mul_circleDegree`,
  `hasWeakFDerivOn_comp_exp`, `setIntegral_openAnnulus_polar`, `setIntegral_openAnnulus_strip`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Gradient InnerProductSpace Real Topology

namespace Papers.arxiv_2405_08902

open Complex

/-! ### 1. Open Annulus and Vertical Strip Domains -/

/-- The open concentric annulus `openAnnulus r₁ r₂` bundled as `TopologicalSpace.Opens ℂ`. -/
def annulusOpens (r₁ r₂ : ℝ) : Opens ℂ := ⟨openAnnulus r₁ r₂, isOpen_openAnnulus r₁ r₂⟩

/-- Definitional unfolding of `Papers.arxiv_2405_08902.annulusOpens`. -/
theorem annulusOpens_def (r₁ r₂ : ℝ) :
    annulusOpens r₁ r₂ = ⟨openAnnulus r₁ r₂, isOpen_openAnnulus r₁ r₂⟩ := rfl

@[simp] theorem coe_annulusOpens (r₁ r₂ : ℝ) : (annulusOpens r₁ r₂ : Set ℂ) = openAnnulus r₁ r₂ :=
  rfl

@[simp, grind =] theorem mem_annulusOpens {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ annulusOpens r₁ r₂ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ := Iff.rfl

/-- `openAnnulus r₁ r₂` coincides with `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁`. -/
theorem openAnnulus_eq_ball_diff_closedBall (r₁ r₂ : ℝ) :
    openAnnulus r₁ r₂ = ball (0 : ℂ) r₂ \ closedBall 0 r₁ := by
  ext z
  simp only [mem_openAnnulus, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
    and_comm]

/-- For `0 ≤ r₁ < r₂`, the closure of `openAnnulus r₁ r₂` is `closedAnnulus r₁ r₂`. -/
theorem closure_openAnnulus_eq_closedAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    closure (openAnnulus r₁ r₂) = closedAnnulus r₁ r₂ := by
  rw [openAnnulus_eq_ball_diff_closedBall, TauCeti.Complex.closure_ball_diff_closedBall hr₁ hr]
  ext z
  simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_closedAnnulus,
    and_comm]

/-- For `0 < r₁ < r₂`, the frontier of `openAnnulus r₁ r₂` is
`Metric.sphere 0 r₁ ∪ Metric.sphere 0 r₂`. -/
theorem frontier_openAnnulus_eq_union_sphere {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    frontier (openAnnulus r₁ r₂) = sphere (0 : ℂ) r₁ ∪ sphere (0 : ℂ) r₂ := by
  refine Subset.antisymm ?_ ?_
  · rw [openAnnulus_eq_ball_diff_closedBall]
    exact TauCeti.Complex.frontier_ball_diff_closedBall_subset hr₁.le hr
  · rw [(isOpen_openAnnulus r₁ r₂).frontier_eq, closure_openAnnulus_eq_closedAnnulus hr₁.le hr]
    rintro z (hz | hz) <;> rw [mem_sphere_zero_iff_norm] at hz <;>
      simp only [Set.mem_sdiff, mem_closedAnnulus, mem_openAnnulus, hz, le_refl, hr.le, and_self,
        lt_irrefl, false_and, and_false, not_false_eq_true]

/-- The open vertical strip `{w : ℂ | a < w.re ∧ w.re < b}` in `ℂ`. -/
def stripSet (a b : ℝ) : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b}

/-- Definitional unfolding of `Papers.arxiv_2405_08902.stripSet`. -/
theorem stripSet_def (a b : ℝ) : stripSet a b = {w : ℂ | a < w.re ∧ w.re < b} := rfl

@[simp, grind =] theorem mem_stripSet {a b : ℝ} {w : ℂ} :
    w ∈ stripSet a b ↔ a < w.re ∧ w.re < b := Iff.rfl

/-- `stripSet a b` is open in `ℂ`. -/
theorem isOpen_stripSet (a b : ℝ) : IsOpen (stripSet a b) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

/-- The open vertical strip `stripSet a b` bundled as `TopologicalSpace.Opens ℂ`. -/
def stripOpens (a b : ℝ) : Opens ℂ := ⟨stripSet a b, isOpen_stripSet a b⟩

/-- Definitional unfolding of `Papers.arxiv_2405_08902.stripOpens`. -/
theorem stripOpens_def (a b : ℝ) : stripOpens a b = ⟨stripSet a b, isOpen_stripSet a b⟩ := rfl

@[simp] theorem coe_stripOpens (a b : ℝ) : (stripOpens a b : Set ℂ) = stripSet a b := rfl

@[simp, grind =] theorem mem_stripOpens {a b : ℝ} {w : ℂ} :
    w ∈ stripOpens a b ↔ a < w.re ∧ w.re < b := Iff.rfl

/-! ### 2. Planar $W^{1,2}$ Space, Weak Derivative, and Dirichlet Energy -/

/-- Membership of `h : ℂ → ℂ` in the Sobolev class $W^{1,2}(\Omega; \mathbb{C})$ on `Ω`. -/
def MemW12Planar (Ω : Opens ℂ) (h : ℂ → ℂ) : Prop :=
  MemLp h 2 (volume.restrict (Ω : Set ℂ)) ∧
    ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ),
      TauCeti.HasWeakFDerivOn volume Ω h Dh ∧ MemLp Dh 2 (volume.restrict (Ω : Set ℂ))

/-- Definitional unfolding of `Papers.arxiv_2405_08902.MemW12Planar`. -/
theorem memW12Planar_def (Ω : Opens ℂ) (h : ℂ → ℂ) :
    MemW12Planar Ω h = (MemLp h 2 (volume.restrict (Ω : Set ℂ)) ∧
      ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ),
        TauCeti.HasWeakFDerivOn volume Ω h Dh ∧ MemLp Dh 2 (volume.restrict (Ω : Set ℂ))) := rfl

/-- Constructor-and-eliminator equivalence for `Papers.arxiv_2405_08902.MemW12Planar`. -/
theorem memW12Planar_iff {Ω : Opens ℂ} {h : ℂ → ℂ} :
    MemW12Planar Ω h ↔ MemLp h 2 (volume.restrict (Ω : Set ℂ)) ∧
      ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ),
        TauCeti.HasWeakFDerivOn volume Ω h Dh ∧ MemLp Dh 2 (volume.restrict (Ω : Set ℂ)) := Iff.rfl

/-- `MemW12Planar Ω` is invariant under almost-everywhere equality on `Ω`. -/
theorem MemW12Planar.congr_ae {Ω : Opens ℂ} {h₁ h₂ : ℂ → ℂ} (hh₁ : MemW12Planar Ω h₁)
    (hae : h₁ =ᵐ[volume.restrict (Ω : Set ℂ)] h₂) : MemW12Planar Ω h₂ := by
  rcases hh₁ with ⟨hLp, Dh, hDh, hDhLp⟩
  exact ⟨hLp.ae_eq hae, Dh, hDh.congr_ae hae, hDhLp⟩

/-- `MemW12Planar Ω h` holds if and only if `h` agrees almost everywhere on `Ω` with the `L²`
value of an element of `TauCeti.W12Complex volume Ω`. -/
theorem memW12Planar_iff_exists_w12Complex {Ω : Opens ℂ} {h : ℂ → ℂ} :
    MemW12Planar Ω h ↔
      ∃ u : TauCeti.W12Complex volume Ω,
        ⇑(TauCeti.W12Complex.value u) =ᵐ[volume.restrict (Ω : Set ℂ)] h := by
  constructor
  · rintro ⟨hhLp, Dh, hDh, hDhLp⟩
    obtain ⟨uRe, huRe, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (reCLM.comp_memLp' hhLp) ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM).comp_memLp' hDhLp)
      (hDh.clm_comp reCLM)
    obtain ⟨uIm, huIm, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (imCLM.comp_memLp' hhLp) ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ imCLM).comp_memLp' hDhLp)
      (hDh.clm_comp imCLM)
    refine ⟨TauCeti.W12Complex.mk uRe uIm, ?_⟩
    filter_upwards [TauCeti.W12Complex.value_apply_ae (TauCeti.W12Complex.mk uRe uIm),
      huRe, huIm] with z hval hre him
    rw [hval, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, hre, him]
    simp [mul_comm I, re_add_im]
  · rintro ⟨u, hu⟩
    let iCLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
    let DhRe : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦ ofRealCLM.comp (innerSL ℝ (TauCeti.W1p.gradient u.re z))
    let DhIm : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦ iCLM.comp (innerSL ℝ (TauCeti.W1p.gradient u.im z))
    have hWeakRe := (TauCeti.W1p.hasWeakFDerivOn u.re).clm_comp ofRealCLM
    have hWeakIm : TauCeti.HasWeakFDerivOn volume Ω
        (fun z ↦ I * (TauCeti.W1p.value u.im z : ℂ)) DhIm :=
      ((TauCeti.W1p.hasWeakFDerivOn u.im).clm_comp iCLM).congr_ae
        (.of_forall fun _ ↦ by simp [iCLM, real_smul, mul_comm])
    have hWeakSum : TauCeti.HasWeakFDerivOn volume Ω h (DhRe + DhIm) :=
      (hWeakRe.add hWeakIm).congr_ae <| by
        filter_upwards [TauCeti.W12Complex.value_apply_ae u, hu] with z hval hz
        simpa [Pi.add_apply, hval] using hz
    exact ⟨(Lp.memLp (TauCeti.W12Complex.value u)).ae_eq hu, DhRe + DhIm, hWeakSum,
      (((ContinuousLinearMap.compL ℝ ℂ ℝ ℂ ofRealCLM).comp (innerSL ℝ)).comp_memLp'
        (Lp.memLp (TauCeti.W1p.gradient u.re))).add
      (((ContinuousLinearMap.compL ℝ ℂ ℝ ℂ iCLM).comp (innerSL ℝ)).comp_memLp'
        (Lp.memLp (TauCeti.W1p.gradient u.im)))⟩

/-- Canonical weak `ℝ`-Fréchet derivative of `h : ℂ → ℂ` on `Ω : Opens ℂ`, falling back to
`fderiv ℝ h` when `h` has no weak derivative on `Ω`. -/
noncomputable def weakFDerivPlanar (Ω : Opens ℂ) (h : ℂ → ℂ) : ℂ → (ℂ →L[ℝ] ℂ) :=
  @dite _ (∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume Ω h Dh)
    (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ fderiv ℝ h)

/-- Definitional unfolding of `Papers.arxiv_2405_08902.weakFDerivPlanar`. -/
theorem weakFDerivPlanar_def (Ω : Opens ℂ) (h : ℂ → ℂ) :
    weakFDerivPlanar Ω h =
      @dite _ (∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume Ω h Dh)
        (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ fderiv ℝ h) := rfl

/-- When `h` has no weak Fréchet derivative on `Ω`, `weakFDerivPlanar Ω h` equals `fderiv ℝ h`. -/
theorem weakFDerivPlanar_of_not_exists {Ω : Opens ℂ} {h : ℂ → ℂ}
    (hnot : ¬ ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume Ω h Dh) :
    weakFDerivPlanar Ω h = fderiv ℝ h := by
  classical
  simpa only [weakFDerivPlanar_def] using dite_eq_right_iff.mpr fun hex ↦ (hnot hex).elim

/-- Whenever `h` admits a weak Fréchet derivative on `Ω`, `weakFDerivPlanar Ω h` is one. -/
theorem hasWeakFDerivOn_weakFDerivPlanar {Ω : Opens ℂ} {h : ℂ → ℂ}
    (hex : ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume Ω h Dh) :
    TauCeti.HasWeakFDerivOn volume Ω h (weakFDerivPlanar Ω h) := by
  simpa only [weakFDerivPlanar_def, dite_eq_left_of_eq_true (eq_true hex)] using hex.choose_spec

/-- Any weak Fréchet derivative `Dh` of `h` on `Ω` agrees with `weakFDerivPlanar Ω h` a.e. -/
theorem weakFDerivPlanar_ae_eq {Ω : Opens ℂ} {h : ℂ → ℂ} {Dh : ℂ → (ℂ →L[ℝ] ℂ)}
    (hDh : TauCeti.HasWeakFDerivOn volume Ω h Dh) :
    weakFDerivPlanar Ω h =ᵐ[volume.restrict (Ω : Set ℂ)] Dh :=
  (hasWeakFDerivOn_weakFDerivPlanar ⟨Dh, hDh⟩).ae_eq hDh

/-- Almost-everywhere congruence for `weakFDerivPlanar Ω` on weakly differentiable maps. -/
theorem weakFDerivPlanar_congr_ae {Ω : Opens ℂ} {h₁ h₂ : ℂ → ℂ}
    (hex : ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume Ω h₁ Dh)
    (hae : h₁ =ᵐ[volume.restrict (Ω : Set ℂ)] h₂) :
    weakFDerivPlanar Ω h₁ =ᵐ[volume.restrict (Ω : Set ℂ)] weakFDerivPlanar Ω h₂ :=
  (weakFDerivPlanar_ae_eq ((hasWeakFDerivOn_weakFDerivPlanar hex).congr_ae hae)).symm

/-- Every `C¹` map `h : ℂ → ℂ` on `Ω : Opens ℂ` has `fderiv ℝ h` as a weak Fréchet derivative. -/
theorem hasWeakFDerivOn_fderiv_of_contDiffOn {Ω : Opens ℂ} {h : ℂ → ℂ}
    (hh : ContDiffOn ℝ 1 h Ω) : TauCeti.HasWeakFDerivOn volume Ω h (fderiv ℝ h) :=
  TauCeti.hasWeakFDerivOn_of_differentiableOn
    ((hh.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn Ω.isOpen.measurableSet)
    fun z hz ↦ (hh z hz).contDiffAt (Ω.isOpen.mem_nhds hz) |>.differentiableAt one_ne_zero

/-- On any `C¹` map `h : ℂ → ℂ` on `Ω`, `weakFDerivPlanar Ω h =ᵐ fderiv ℝ h`. -/
theorem weakFDerivPlanar_ae_eq_fderiv {Ω : Opens ℂ} {h : ℂ → ℂ} (hh : ContDiffOn ℝ 1 h Ω) :
    weakFDerivPlanar Ω h =ᵐ[volume.restrict (Ω : Set ℂ)] fderiv ℝ h :=
  weakFDerivPlanar_ae_eq (hasWeakFDerivOn_fderiv_of_contDiffOn hh)

/-- If `h` is differentiable on `Ω` with locally integrable `fderiv ℝ h`, then
`weakFDerivPlanar Ω h =ᵐ fderiv ℝ h` on `Ω`. -/
theorem weakFDerivPlanar_ae_eq_fderiv_of_differentiableOn {Ω : Opens ℂ} {h : ℂ → ℂ}
    (hdf : LocallyIntegrableOn (fderiv ℝ h) Ω volume)
    (hdiff : ∀ z ∈ (Ω : Set ℂ), DifferentiableAt ℝ h z) :
    weakFDerivPlanar Ω h =ᵐ[volume.restrict (Ω : Set ℂ)] fderiv ℝ h :=
  weakFDerivPlanar_ae_eq (TauCeti.hasWeakFDerivOn_of_differentiableOn hdf hdiff)

/-- On a bounded open set `Ω`, any `C¹` map `h : ℂ → ℂ` with bounded `h` and `fderiv ℝ h` belongs
to `MemW12Planar Ω`. -/
theorem memW12Planar_of_contDiffOn_of_bounded {Ω : Opens ℂ}
    (hb : Bornology.IsBounded (Ω : Set ℂ)) {h : ℂ → ℂ} (hh : ContDiffOn ℝ 1 h Ω)
    {M₀ M₁ : ℝ} (hh₀ : ∀ z ∈ (Ω : Set ℂ), ‖h z‖ ≤ M₀)
    (hh₁ : ∀ z ∈ (Ω : Set ℂ), ‖fderiv ℝ h z‖ ≤ M₁) : MemW12Planar Ω h := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℂ)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hm₀ : AEStronglyMeasurable h (volume.restrict (Ω : Set ℂ)) :=
    hh.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet
  have hm₁ : AEStronglyMeasurable (fderiv ℝ h) (volume.restrict (Ω : Set ℂ)) :=
    (hh.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).aestronglyMeasurable Ω.isOpen.measurableSet
  exact ⟨(memLp_top_of_bound hm₀ M₀
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hh₀)).mono_exponent le_top,
    fderiv ℝ h, hasWeakFDerivOn_fderiv_of_contDiffOn hh,
    (memLp_top_of_bound hm₁ M₁
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hh₁)).mono_exponent le_top⟩

/-- The planar Dirichlet energy $\mathcal{E}[h] = \int_\Omega (|h_x|^2 + |h_y|^2)\,dx\,dy$
(`arXiv:2405.08902v2`, Equation `\eqref{diri}`). -/
noncomputable def planarDirichletEnergy (Ω : Set ℂ) (h : ℂ → ℂ) : ℝ :=
  ∫ z in Ω, (‖weakFDerivPlanar ⟨interior Ω, isOpen_interior⟩ h z 1‖ ^ 2 +
    ‖weakFDerivPlanar ⟨interior Ω, isOpen_interior⟩ h z I‖ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2405_08902.planarDirichletEnergy`. -/
theorem planarDirichletEnergy_def (Ω : Set ℂ) (h : ℂ → ℂ) :
    planarDirichletEnergy Ω h =
      ∫ z in Ω, (‖weakFDerivPlanar ⟨interior Ω, isOpen_interior⟩ h z 1‖ ^ 2 +
        ‖weakFDerivPlanar ⟨interior Ω, isOpen_interior⟩ h z I‖ ^ 2) := rfl

/-- `planarDirichletEnergy Ω h` is nonnegative. -/
theorem planarDirichletEnergy_nonneg (Ω : Set ℂ) (h : ℂ → ℂ) : 0 ≤ planarDirichletEnergy Ω h :=
  integral_nonneg fun _ ↦ by positivity

/-- On an open set `Ω`, `planarDirichletEnergy Ω` is invariant under a.e. equality on weakly
differentiable mappings. -/
theorem planarDirichletEnergy_congr_ae {Ω : Set ℂ} (hΩ : IsOpen Ω) {h₁ h₂ : ℂ → ℂ}
    (hex : ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ h₁ Dh)
    (hae : h₁ =ᵐ[volume.restrict Ω] h₂) :
    planarDirichletEnergy Ω h₁ = planarDirichletEnergy Ω h₂ := by
  have hO : (⟨interior Ω, isOpen_interior⟩ : Opens ℂ) = ⟨Ω, hΩ⟩ := Opens.ext hΩ.interior_eq
  rw [planarDirichletEnergy_def, planarDirichletEnergy_def, hO]
  exact integral_congr_ae ((weakFDerivPlanar_congr_ae hex hae).mono fun _ hz ↦ by
    dsimp only; rw [hz])

/-- On an open set `Ω`, `planarDirichletEnergy Ω h` for a `C¹` map `h` equals the classical
integral `∫ z in Ω, (‖fderiv ℝ h z 1‖ ^ 2 + ‖fderiv ℝ h z I‖ ^ 2)`. -/
theorem planarDirichletEnergy_eq_integral_fderiv {Ω : Set ℂ} (hΩ : IsOpen Ω) {h : ℂ → ℂ}
    (hh : ContDiffOn ℝ 1 h Ω) :
    planarDirichletEnergy Ω h = ∫ z in Ω, (‖fderiv ℝ h z 1‖ ^ 2 + ‖fderiv ℝ h z I‖ ^ 2) := by
  have hO : (⟨interior Ω, isOpen_interior⟩ : Opens ℂ) = ⟨Ω, hΩ⟩ := Opens.ext hΩ.interior_eq
  rw [planarDirichletEnergy_def, hO]
  exact integral_congr_ae ((weakFDerivPlanar_ae_eq_fderiv (Ω := ⟨Ω, hΩ⟩) hh).mono fun _ hz ↦ by
    dsimp only; rw [hz])

/-- Conformal normalization $\frac{1}{2}\mathcal{E}[h]$ (`arXiv:2405.08902v2`, Section 1.1). -/
noncomputable def conformalDirichletEnergy (Ω : Set ℂ) (h : ℂ → ℂ) : ℝ :=
  planarDirichletEnergy Ω h / 2

/-- Definitional unfolding of `Papers.arxiv_2405_08902.conformalDirichletEnergy`. -/
theorem conformalDirichletEnergy_def (Ω : Set ℂ) (h : ℂ → ℂ) :
    conformalDirichletEnergy Ω h = planarDirichletEnergy Ω h / 2 := rfl

/-- `conformalDirichletEnergy Ω h` is nonnegative. -/
theorem conformalDirichletEnergy_nonneg (Ω : Set ℂ) (h : ℂ → ℂ) :
    0 ≤ conformalDirichletEnergy Ω h := div_nonneg (planarDirichletEnergy_nonneg Ω h) zero_le_two

/-! ### 3. Weak Polar Derivatives and Pointwise Frame Identities -/

/-- Weak radial derivative $h_N(z) = Dh(z)(z / |z|)$ on `Ω : Opens ℂ`. -/
noncomputable def weakRadialDeriv (Ω : Opens ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  weakFDerivPlanar Ω h z (z / (‖z‖ : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2405_08902.weakRadialDeriv`. -/
theorem weakRadialDeriv_def (Ω : Opens ℂ) (h : ℂ → ℂ) (z : ℂ) :
    weakRadialDeriv Ω h z = weakFDerivPlanar Ω h z (z / (‖z‖ : ℂ)) := rfl

/-- Normalized weak angular derivative $h_T(z) = Dh(z)(i z / |z|)$ on `Ω : Opens ℂ`. -/
noncomputable def weakAngularDeriv (Ω : Opens ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  weakFDerivPlanar Ω h z (I * (z / (‖z‖ : ℂ)))

/-- Definitional unfolding of `Papers.arxiv_2405_08902.weakAngularDeriv`. -/
theorem weakAngularDeriv_def (Ω : Opens ℂ) (h : ℂ → ℂ) (z : ℂ) :
    weakAngularDeriv Ω h z = weakFDerivPlanar Ω h z (I * (z / (‖z‖ : ℂ))) := rfl

/-- Weak radial derivative of the modulus
$|h|_N(z) = \mathrm{Re}(\overline{h(z)} h_N(z)) / |h(z)|$. -/
noncomputable def weakRadialModulusDeriv (Ω : Opens ℂ) (h : ℂ → ℂ) (z : ℂ) : ℝ :=
  (starRingEnd ℂ (h z) * weakRadialDeriv Ω h z).re / ‖h z‖

/-- Definitional unfolding of `Papers.arxiv_2405_08902.weakRadialModulusDeriv`. -/
theorem weakRadialModulusDeriv_def (Ω : Opens ℂ) (h : ℂ → ℂ) (z : ℂ) :
    weakRadialModulusDeriv Ω h z = (starRingEnd ℂ (h z) * weakRadialDeriv Ω h z).re / ‖h z‖ := rfl

/-- Cauchy–Schwarz bound `|weakRadialModulusDeriv Ω h z| ≤ ‖weakRadialDeriv Ω h z‖`. -/
theorem abs_weakRadialModulusDeriv_le (Ω : Opens ℂ) (h : ℂ → ℂ) (z : ℂ) :
    |weakRadialModulusDeriv Ω h z| ≤ ‖weakRadialDeriv Ω h z‖ := by
  rw [weakRadialModulusDeriv_def]
  rcases eq_or_ne (h z) 0 with hz0 | hz0
  · simp [hz0]
  · have hpos : 0 < ‖h z‖ := norm_pos_iff.mpr hz0
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact (abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj, mul_comm])

private lemma norm_sq_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

private lemma clm_det_eq_re_mul_im_sub (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  change LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- For `z ≠ 0`, `‖h_N(z)‖² + ‖h_T(z)‖² = ‖Dh(z) 1‖² + ‖Dh(z) I‖²`. -/
theorem norm_weakRadialDeriv_sq_add_norm_weakAngularDeriv_sq (Ω : Opens ℂ) (h : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    ‖weakRadialDeriv Ω h z‖ ^ 2 + ‖weakAngularDeriv Ω h z‖ ^ 2 =
      ‖weakFDerivPlanar Ω h z 1‖ ^ 2 + ‖weakFDerivPlanar Ω h z I‖ ^ 2 := by
  set L := weakFDerivPlanar Ω h z
  set u : ℂ := z / (‖z‖ : ℂ)
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← norm_sq_eq_re_sq_add_im_sq]
    simp [u, div_self (norm_ne_zero_iff.mpr hz)]
  have hLu : L u = u.re • L 1 + u.im • L I :=
    (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I u
  have hLIu : L (I * u) = (-u.im) • L 1 + u.re • L I := by
    simpa using (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I (I * u)
  rw [weakRadialDeriv_def, weakAngularDeriv_def]
  change ‖L u‖ ^ 2 + ‖L (I * u)‖ ^ 2 = ‖L 1‖ ^ 2 + ‖L I‖ ^ 2
  rw [norm_sq_eq_re_sq_add_im_sq (L u), norm_sq_eq_re_sq_add_im_sq (L (I * u)),
    norm_sq_eq_re_sq_add_im_sq (L 1), norm_sq_eq_re_sq_add_im_sq (L I), hLu, hLIu]
  simp only [add_re, add_im, smul_re, smul_im, neg_smul, neg_re, neg_im]
  linear_combination ((L 1).re ^ 2 + (L 1).im ^ 2 + (L I).re ^ 2 + (L I).im ^ 2) * hu_sq

/-- For `z ≠ 0`, `Im(h_T(z) * conj(h_N(z))) = (weakFDerivPlanar Ω h z).det`
(`arXiv:2405.08902v2`, Section 3). -/
theorem im_weakAngularDeriv_mul_conj_weakRadialDeriv (Ω : Opens ℂ) (h : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    (weakAngularDeriv Ω h z * starRingEnd ℂ (weakRadialDeriv Ω h z)).im =
      (weakFDerivPlanar Ω h z).det := by
  set L := weakFDerivPlanar Ω h z
  set u : ℂ := z / (‖z‖ : ℂ)
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← norm_sq_eq_re_sq_add_im_sq]
    simp [u, div_self (norm_ne_zero_iff.mpr hz)]
  have hLu : L u = u.re • L 1 + u.im • L I :=
    (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I u
  have hLIu : L (I * u) = (-u.im) • L 1 + u.re • L I := by
    simpa using (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I (I * u)
  rw [weakRadialDeriv_def, weakAngularDeriv_def, clm_det_eq_re_mul_im_sub L]
  change (L (I * u) * conj (L u)).im = _
  rw [hLu, hLIu]
  simp only [mul_im, conj_re, conj_im, add_re, add_im, smul_re, smul_im, neg_smul, neg_re,
    neg_im]
  linear_combination ((L 1).re * (L I).im - (L I).re * (L 1).im) * hu_sq

/-! ### 4. Circle Radial Projection, Winding Integral, and Admissible Class $\mathcal{H}_j$ -/

/-- Any nonzero `w : ℂ` normalized by `‖w‖` lies on `Metric.sphere 0 1`. -/
theorem div_norm_mem_sphere_one {w : ℂ} (hw : w ≠ 0) : w / (‖w‖ : ℂ) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg w)]
  exact div_self (norm_ne_zero_iff.mpr hw)

/-- Radial projection `u ↦ γ u / ‖γ u‖` of a nowhere-vanishing `γ : C(Circle, ℂ)` onto `Circle`. -/
noncomputable def circleRadialProj (γ : C(Circle, ℂ)) (hγ : ∀ u : Circle, γ u ≠ 0) :
    C(Circle, Circle) :=
  ⟨fun u ↦ ⟨γ u / (‖γ u‖ : ℂ), div_norm_mem_sphere_one (hγ u)⟩,
    Continuous.subtype_mk
      (γ.continuous.div (continuous_ofReal.comp γ.continuous.norm) fun u ↦
        ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ u)))
      fun u ↦ div_norm_mem_sphere_one (hγ u)⟩

/-- Definitional unfolding of `Papers.arxiv_2405_08902.circleRadialProj`. -/
theorem circleRadialProj_def (γ : C(Circle, ℂ)) (hγ : ∀ u : Circle, γ u ≠ 0) :
    circleRadialProj γ hγ =
      ⟨fun u ↦ ⟨γ u / (‖γ u‖ : ℂ), div_norm_mem_sphere_one (hγ u)⟩,
        Continuous.subtype_mk
          (γ.continuous.div (continuous_ofReal.comp γ.continuous.norm) fun u ↦
            ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ u)))
          fun u ↦ div_norm_mem_sphere_one (hγ u)⟩ := rfl

@[simp, grind =] theorem circleRadialProj_apply (γ : C(Circle, ℂ)) (hγ : ∀ u : Circle, γ u ≠ 0)
    (u : Circle) : circleRadialProj γ hγ u = ⟨γ u / (‖γ u‖ : ℂ), div_norm_mem_sphere_one (hγ u)⟩ :=
  rfl

@[simp, grind =] theorem coe_circleRadialProj_apply (γ : C(Circle, ℂ)) (hγ : ∀ u : Circle, γ u ≠ 0)
    (u : Circle) : (circleRadialProj γ hγ u : ℂ) = γ u / (‖γ u‖ : ℂ) := rfl

/-- Multiplying `γ : C(Circle, ℂ)` by `c ≠ 0` preserves the degree of `circleRadialProj`. -/
theorem circleDegree_circleRadialProj_const_mul {c : ℂ} (hc : c ≠ 0) (γ : C(Circle, ℂ))
    (hγ : ∀ u : Circle, γ u ≠ 0) :
    (circleRadialProj ⟨fun u ↦ c * γ u, continuous_const.mul γ.continuous⟩
      (fun u ↦ mul_ne_zero hc (hγ u))).circleDegree = (circleRadialProj γ hγ).circleDegree := by
  let c₀ : Circle := ⟨c / (‖c‖ : ℂ), div_norm_mem_sphere_one hc⟩
  have heq : circleRadialProj ⟨fun u ↦ c * γ u, continuous_const.mul γ.continuous⟩
        (fun u ↦ mul_ne_zero hc (hγ u)) =
      ContinuousMap.const Circle c₀ * circleRadialProj γ hγ := by
    ext u
    rw [ContinuousMap.mul_apply, Circle.coe_mul, ContinuousMap.const_apply,
      coe_circleRadialProj_apply, coe_circleRadialProj_apply]
    dsimp [c₀]
    simp only [norm_mul, ofReal_mul, mul_div_mul_comm]
  rw [heq, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const, zero_add]

/-- For `c ≠ 0` and `j : ℤ`, `u ↦ c * (u : ℂ) ^ j` on `Circle` has radial-projection degree `j`. -/
theorem circleDegree_circleRadialProj_zpow (j : ℤ) {c : ℂ} (hc : c ≠ 0)
    (hcont : Continuous (fun u : Circle ↦ c * (u : ℂ) ^ j) :=
      continuous_const.mul (continuous_subtype_val.zpow₀ j fun u ↦ Or.inl (Circle.coe_ne_zero u)))
    (hne : ∀ u : Circle, (⟨fun u : Circle ↦ c * (u : ℂ) ^ j, hcont⟩ : C(Circle, ℂ)) u ≠ 0 :=
      fun u ↦ mul_ne_zero hc (zpow_ne_zero j (Circle.coe_ne_zero u))) :
    (circleRadialProj ⟨fun u : Circle ↦ c * (u : ℂ) ^ j, hcont⟩ hne).circleDegree = j := by
  let c₀ : Circle := ⟨c / (‖c‖ : ℂ), div_norm_mem_sphere_one hc⟩
  have heq : circleRadialProj ⟨fun u : Circle ↦ c * (u : ℂ) ^ j, hcont⟩ hne =
      ContinuousMap.const Circle c₀ * Circle.zpowContinuousMap j := by
    ext u
    rw [ContinuousMap.mul_apply, Circle.coe_mul, ContinuousMap.const_apply,
      Circle.zpowContinuousMap_apply, Circle.coe_zpow, coe_circleRadialProj_apply]
    dsimp [c₀]
    simp only [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one, mul_div_right_comm]
  rw [heq, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
    ContinuousMap.circleDegree_zpowContinuousMap, zero_add]

/-- Every continuous map `circleRadialProj γ hγ` of nonzero degree is surjective onto `Circle`. -/
theorem surjective_circleRadialProj_of_circleDegree_ne_zero {γ : C(Circle, ℂ)}
    {hγ : ∀ u : Circle, γ u ≠ 0} (hdeg : (circleRadialProj γ hγ).circleDegree ≠ 0) :
    Function.Surjective (circleRadialProj γ hγ) := by
  set f := circleRadialProj γ hγ
  obtain ⟨F, hF⟩ := f.exists_isCircleLift
  have hF2π : F (2 * Real.pi) - F 0 = f.circleDegree * (2 * Real.pi) := by
    have h0 := hF.add_two_pi 0; rw [zero_add] at h0; linarith
  have hlen : 2 * Real.pi ≤ |F (2 * Real.pi) - F 0| := by
    rw [hF2π, abs_mul, abs_of_pos Real.two_pi_pos]
    exact le_mul_of_one_le_left Real.two_pi_pos.le (by exact_mod_cast Int.one_le_abs hdeg)
  intro w
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  let a := min (F 0) (F (2 * Real.pi))
  let b := max (F 0) (F (2 * Real.pi))
  have hba : 2 * Real.pi ≤ b - a := by simpa only [a, b, max_sub_min_eq_abs] using hlen
  let m : ℤ := ⌈(a - θ) / (2 * Real.pi)⌉
  have hm_lo : a ≤ θ + m * (2 * Real.pi) := by
    linarith [(div_le_iff₀ Real.two_pi_pos).mp (Int.le_ceil ((a - θ) / (2 * Real.pi)))]
  have hm_hi : θ + m * (2 * Real.pi) ≤ b := by
    have hlt := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((a - θ) / (2 * Real.pi)))
      Real.two_pi_pos
    rw [add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', one_mul] at hlt
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := 2 * Real.pi)
    hF.continuous.continuousOn ⟨hm_lo, hm_hi⟩
  exact ⟨Circle.exp t, by
    rw [← hF.exp_eq t, ht, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]⟩

/-- One-dimensional absolutely continuous circle-lifting degree formula: if `g : ℝ → ℂ` is
absolutely continuous on `[0, 2π]` and agrees with `τ ↦ γ (Circle.exp τ)` on `[0, 2π]` for a
nowhere-vanishing `γ : C(Circle, ℂ)`, then
`∫ τ in 0..(2 * π), (deriv g τ / g τ).im = 2 * π * (circleRadialProj γ hγ).circleDegree`. -/
theorem integral_im_deriv_div_eq_two_pi_mul_circleDegree {γ : C(Circle, ℂ)}
    (hγ : ∀ u : Circle, γ u ≠ 0) {g : ℝ → ℂ}
    (hac : AbsolutelyContinuousOnInterval g 0 (2 * Real.pi))
    (hg : ∀ τ ∈ Icc 0 (2 * Real.pi), g τ = γ (Circle.exp τ)) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), (deriv g τ / g τ).im =
      2 * Real.pi * ((circleRadialProj γ hγ).circleDegree : ℝ) := by
  have huIcc : uIcc 0 (2 * Real.pi) = Icc 0 (2 * Real.pi) := uIcc_of_le Real.two_pi_pos.le
  have hg_ne : ∀ τ ∈ Icc 0 (2 * Real.pi), g τ ≠ 0 := fun τ hτ ↦ hg τ hτ ▸ hγ (Circle.exp τ)
  have hz0 : (0 : ℂ) ∉ g '' uIcc 0 (2 * Real.pi) := by
    rw [huIcc]; rintro ⟨τ, hτ, h0⟩; exact hg_ne τ hτ h0
  have hf_int : IntervalIntegrable (fun τ ↦ deriv g τ / g τ) volume 0 (2 * Real.pi) := by
    simpa only [sub_zero, ← div_eq_inv_mul] using hac.intervalIntegrable_inv_sub_mul_deriv hz0
  let A : ℝ → ℂ := fun t ↦ ∫ τ in (0 : ℝ)..t, deriv g τ / g τ
  have hA_cont : ContinuousOn A (Icc 0 (2 * Real.pi)) :=
    huIcc ▸ (hf_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hA_exp : ∀ t ∈ Icc 0 (2 * Real.pi), Complex.exp (A t) = g t / g 0 := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc 0 (2 * Real.pi) := by
      rw [uIcc_of_le ht.1, huIcc]; exact Icc_subset_Icc_right ht.2
    have hz0_t : (0 : ℂ) ∉ g '' uIcc 0 t := fun hm ↦ hz0 (image_mono hsub hm)
    have hexp := (hac.mono hsub).exp_two_pi_I_mul_windingNumber hz0_t
    rw [(hac.mono hsub).windingNumber_eq_integral hz0_t, ← mul_assoc,
      mul_inv_cancel₀ two_pi_I_ne_zero, one_mul] at hexp
    simpa only [A, sub_zero, ← div_eq_inv_mul] using hexp
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (circleRadialProj γ hγ 1)
  have hg0 : g 0 = γ 1 := by simpa using hg 0 ⟨le_rfl, Real.two_pi_pos.le⟩
  have hg0_ne : g 0 ≠ 0 := hg_ne 0 ⟨le_rfl, Real.two_pi_pos.le⟩
  have hlift : ∀ t ∈ Icc 0 (2 * Real.pi),
      Circle.exp (θ₀ + (A t).im) = circleRadialProj γ hγ (Circle.exp t) := fun t ht ↦ by
    have hgt_ne : g t ≠ 0 := hg_ne t ht
    have hnorm_exp : Real.exp (A t).re = ‖g t‖ / ‖g 0‖ := by rw [← norm_exp, hA_exp t ht, norm_div]
    have hexp_im : Complex.exp (((A t).im : ℂ) * I) =
        (g t / g 0) / ((‖g t‖ : ℂ) / (‖g 0‖ : ℂ)) := by
      have hsplit : Complex.exp (A t) =
          (Real.exp (A t).re : ℂ) * Complex.exp (((A t).im : ℂ) * I) := by
        conv_lhs => rw [← re_add_im (A t), exp_add, ← ofReal_exp]
      have hre_ne : ((‖g t‖ : ℂ) / (‖g 0‖ : ℂ)) ≠ 0 := by
        rw [← ofReal_div, ← hnorm_exp]; exact ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      rw [eq_div_iff hre_ne, ← ofReal_div, ← hnorm_exp, ← hA_exp t ht, hsplit, mul_comm]
    apply Subtype.ext
    rw [Circle.exp_add, Circle.coe_mul, hθ₀, coe_circleRadialProj_apply, Circle.coe_exp, hexp_im,
      coe_circleRadialProj_apply, ← hg0, ← hg t ht]
    have hn0 : (‖g 0‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg0_ne)
    have hnt : (‖g t‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgt_ne)
    field_simp [hg0_ne, hgt_ne, hn0, hnt]
  let θ : unitInterval → ℝ := fun s ↦ θ₀ + (A (2 * Real.pi * (s : ℝ))).im
  have hmap_Icc : ∀ s : unitInterval, 2 * Real.pi * (s : ℝ) ∈ Icc 0 (2 * Real.pi) := fun s ↦
    ⟨mul_nonneg Real.two_pi_pos.le s.2.1, mul_le_of_le_one_right Real.two_pi_pos.le s.2.2⟩
  have hθ_cont : Continuous θ :=
    continuous_const.add <| continuous_im.comp <|
      hA_cont.comp_continuous (continuous_const.mul continuous_subtype_val) hmap_Icc
  have hsub := Circle.sub_eq_degree_mul
    (Circle.expLoop.map (circleRadialProj γ hγ).continuous) hθ_cont fun s ↦ by
      rw [Path.map_coe, Function.comp_apply, Circle.expLoop_apply]
      exact hlift (2 * Real.pi * (s : ℝ)) (hmap_Icc s)
  have hθ_diff : θ 1 - θ 0 = (A (2 * Real.pi)).im := by simp [θ, A]
  have hAim : (A (2 * Real.pi)).im = ∫ τ in (0 : ℝ)..(2 * Real.pi), (deriv g τ / g τ).im := by
    simpa only [A, imCLM_apply] using (imCLM.intervalIntegral_comp_comm hf_int).symm
  rw [← hAim, ← hθ_diff, hsub, ← ContinuousMap.circleDegree_def, mul_comm]

/-- A `T`-periodic map `g : ℝ → ℂ` (`0 < T`) that is continuous on `[0, T]` is continuous on
`ℝ`. -/
theorem periodic_continuous_of_continuousOn_Icc {g : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hper : Periodic g T) (hc : ContinuousOn g (Icc 0 T)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hdiv : ∃ k : ℤ, x = k * T
  · obtain ⟨k, rfl⟩ := hdiv
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · have heq : EqOn g (fun y ↦ g (y - (k - 1 : ℤ) * T)) (Iic (k * T)) := fun y _ ↦
        (hper.sub_int_mul_eq (k - 1)).symm
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_
        (eventually_nhdsWithin_of_forall heq) (heq le_rfl)
      have hlt1 : ((k - 1 : ℤ) * T : ℝ) < (k : ℝ) * T := by push_cast; linarith
      have hc1 : ContinuousOn (fun y ↦ g (y - (k - 1 : ℤ) * T))
          (Icc ((k - 1 : ℤ) * T) ((k : ℝ) * T)) :=
        hc.comp (continuousOn_id.sub continuousOn_const) fun y hy ↦ by
          rcases hy with ⟨hy1, hy2⟩
          push_cast at hy1 ⊢
          exact ⟨by linarith, by linarith⟩
      exact (hc1.continuousWithinAt ⟨hlt1.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt1)
    · have heq : EqOn g (fun y ↦ g (y - k * T)) (Ici (k * T)) := fun y _ ↦
        (hper.sub_int_mul_eq k).symm
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_
        (eventually_nhdsWithin_of_forall heq) (heq le_rfl)
      have hlt2 : (k : ℝ) * T < (k + 1 : ℝ) * T := by linarith
      have hc2 : ContinuousOn (fun y ↦ g (y - k * T)) (Icc ((k : ℝ) * T) ((k + 1 : ℝ) * T)) :=
        hc.comp (continuousOn_id.sub continuousOn_const) fun y hy ↦
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact (hc2.continuousWithinAt ⟨le_rfl, hlt2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt2)
  · push Not at hdiv
    let k : ℤ := ⌊x / T⌋
    have hk_lt : (k : ℝ) * T < x :=
      lt_of_le_of_ne ((le_div_iff₀ hT).mp (Int.floor_le (x / T))) (hdiv k).symm
    have hk_gt : x < (k + 1 : ℝ) * T := by
      have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / T)) hT
      rwa [div_mul_cancel₀ _ hT.ne'] at hlt
    have hc3 : ContinuousOn (fun y ↦ g (y - k * T)) (Icc ((k : ℝ) * T) ((k + 1 : ℝ) * T)) :=
      hc.comp (continuousOn_id.sub continuousOn_const) fun y hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hc3.continuousAt (Icc_mem_nhds hk_lt hk_gt)).congr
      (Eventually.of_forall fun _ ↦ hper.sub_int_mul_eq k)

/-- Canonical descent of a `2π`-periodic map `g : ℝ → ℂ` that is absolutely continuous on
`[0, 2π]` to `C(Circle, ℂ)` along `Circle.exp`. -/
noncomputable def periodicCircleLift (g : ℝ → ℂ) (hper : Periodic g (2 * Real.pi))
    (hac : AbsolutelyContinuousOnInterval g 0 (2 * Real.pi)) : C(Circle, ℂ) :=
  let hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isOpenMap.isQuotientMap Circle.exp.continuous Circle.exp_surjective
  let G : C(ℝ, ℂ) := ⟨g, periodic_continuous_of_continuousOn_Icc Real.two_pi_pos hper
    (uIcc_of_le Real.two_pi_pos.le ▸ hac.continuousOn)⟩
  hq.lift G fun _ t hst ↦ by obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.mp hst; exact (hper.int_mul m) t

@[simp, grind =] theorem periodicCircleLift_exp {g : ℝ → ℂ} (hper : Periodic g (2 * Real.pi))
    (hac : AbsolutelyContinuousOnInterval g 0 (2 * Real.pi)) (τ : ℝ) :
    periodicCircleLift g hper hac (Circle.exp τ) = g τ := by
  let hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isOpenMap.isQuotientMap Circle.exp.continuous Circle.exp_surjective
  let G : C(ℝ, ℂ) := ⟨g, periodic_continuous_of_continuousOn_Icc Real.two_pi_pos hper
    (uIcc_of_le Real.two_pi_pos.le ▸ hac.continuousOn)⟩
  have hf : Function.FactorsThrough G Circle.exp := fun _ t hst ↦ by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.mp hst; exact (hper.int_mul m) t
  exact DFunLike.congr_fun (hq.lift_comp G hf) τ

/-- For a `2π`-periodic, nowhere-vanishing map `g : ℝ → ℂ` that is absolutely continuous on
`[0, 2π]`, the logarithmic-derivative imaginary integral equals `2π` times the circle degree of the
descended radial projection `periodicCircleLift g hper hac`. -/
theorem integral_im_deriv_div_periodicCircleLift {g : ℝ → ℂ}
    (hper : Periodic g (2 * Real.pi))
    (hac : AbsolutelyContinuousOnInterval g 0 (2 * Real.pi))
    (hne : ∀ τ : ℝ, g τ ≠ 0) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), (deriv g τ / g τ).im =
      2 * Real.pi * ((circleRadialProj (periodicCircleLift g hper hac)
        (fun u ↦ by obtain ⟨τ, rfl⟩ := Circle.exp_surjective u; simpa using hne τ)).circleDegree :
          ℝ) :=
  integral_im_deriv_div_eq_two_pi_mul_circleDegree _ hac fun τ _ ↦
    (periodicCircleLift_exp hper hac τ).symm

/-- Linear radial boundary profile `z ↦ R₁ + (R₂ - R₁) / (r₂ - r₁) * (‖z‖ - r₁)`. -/
noncomputable def annularLinearProfile (r₁ r₂ R₁ R₂ : ℝ) (z : ℂ) : ℝ :=
  R₁ + (R₂ - R₁) / (r₂ - r₁) * (‖z‖ - r₁)

/-- Definitional unfolding of `Papers.arxiv_2405_08902.annularLinearProfile`. -/
theorem annularLinearProfile_def (r₁ r₂ R₁ R₂ : ℝ) (z : ℂ) :
    annularLinearProfile r₁ r₂ R₁ R₂ z = R₁ + (R₂ - R₁) / (r₂ - r₁) * (‖z‖ - r₁) := rfl

/-- On `Metric.sphere 0 r₁`, `annularLinearProfile r₁ r₂ R₁ R₂` evaluates to `R₁`. -/
@[grind =] theorem annularLinearProfile_eq_inner {r₁ r₂ R₁ R₂ : ℝ} {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) r₁) : annularLinearProfile r₁ r₂ R₁ R₂ z = R₁ := by
  rw [mem_sphere_zero_iff_norm] at hz; simp [annularLinearProfile_def, hz]

/-- On `Metric.sphere 0 r₂` (`r₁ ≠ r₂`), `annularLinearProfile r₁ r₂ R₁ R₂` evaluates to `R₂`. -/
theorem annularLinearProfile_eq_outer {r₁ r₂ R₁ R₂ : ℝ} (hr : r₁ ≠ r₂) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) r₂) : annularLinearProfile r₁ r₂ R₁ R₂ z = R₂ := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [annularLinearProfile_def, hz, div_mul_cancel₀ _ (sub_ne_zero.mpr hr.symm)]; ring

/-- The admissible class $\mathcal{H}_j(\mathbb{A}, \mathbb{B})$ of degree-$j$ planar $W^{1,2}$
mappings from `openAnnulus r₁ r₂` to `closedAnnulus R₁ R₂` matching the inner/outer radii in
$W^{1,2}_0$ sense (`arXiv:2405.08902v2`, Section 1.4). -/
def degreeJSobolevAnnulusClass (j : ℤ) (r₁ r₂ R₁ R₂ : ℝ) : Set (ℂ → ℂ) :=
  {h : ℂ → ℂ |
    (0 < r₁ ∧ r₁ < r₂ ∧ 0 < R₁ ∧ R₁ < R₂) ∧
    MemW12Planar (annulusOpens r₁ r₂) h ∧
    (∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), h z ∈ closedAnnulus R₁ R₂) ∧
    (∃ w : TauCeti.W1p volume (annulusOpens r₁ r₂) 2,
      w ∈ TauCeti.w1p0Submodule volume (annulusOpens r₁ r₂) 2 ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
          fun z ↦ ‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z) ∧
    (∀ᵐ (ρ : ℝ) ∂volume.restrict (Ioo r₁ r₂),
      ∃ (γ : C(Circle, ℂ)) (hγ : ∀ u : Circle, γ u ≠ 0),
        (∀ᵐ (τ : ℝ) ∂volume.restrict (Icc 0 (2 * Real.pi)),
          γ (Circle.exp τ) = h ((ρ : ℂ) * Complex.exp ((τ : ℂ) * I))) ∧
        (circleRadialProj γ hγ).circleDegree = j)}

/-- Definitional unfolding of `Papers.arxiv_2405_08902.degreeJSobolevAnnulusClass`. -/
theorem degreeJSobolevAnnulusClass_def (j : ℤ) (r₁ r₂ R₁ R₂ : ℝ) :
    degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂ =
      {h : ℂ → ℂ |
        (0 < r₁ ∧ r₁ < r₂ ∧ 0 < R₁ ∧ R₁ < R₂) ∧
        MemW12Planar (annulusOpens r₁ r₂) h ∧
        (∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), h z ∈ closedAnnulus R₁ R₂) ∧
        (∃ w : TauCeti.W1p volume (annulusOpens r₁ r₂) 2,
          w ∈ TauCeti.w1p0Submodule volume (annulusOpens r₁ r₂) 2 ∧
            TauCeti.W1p.value w =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
              fun z ↦ ‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z) ∧
        (∀ᵐ (ρ : ℝ) ∂volume.restrict (Ioo r₁ r₂),
          ∃ (γ : C(Circle, ℂ)) (hγ : ∀ u : Circle, γ u ≠ 0),
            (∀ᵐ (τ : ℝ) ∂volume.restrict (Icc 0 (2 * Real.pi)),
              γ (Circle.exp τ) = h ((ρ : ℂ) * Complex.exp ((τ : ℂ) * I))) ∧
            (circleRadialProj γ hγ).circleDegree = j)} := rfl

@[simp, grind =] theorem mem_degreeJSobolevAnnulusClass_iff {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ} :
    h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂ ↔
      (0 < r₁ ∧ r₁ < r₂ ∧ 0 < R₁ ∧ R₁ < R₂) ∧
      MemW12Planar (annulusOpens r₁ r₂) h ∧
      (∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), h z ∈ closedAnnulus R₁ R₂) ∧
      (∃ w : TauCeti.W1p volume (annulusOpens r₁ r₂) 2,
        w ∈ TauCeti.w1p0Submodule volume (annulusOpens r₁ r₂) 2 ∧
          TauCeti.W1p.value w =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
            fun z ↦ ‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z) ∧
      (∀ᵐ (ρ : ℝ) ∂volume.restrict (Ioo r₁ r₂),
        ∃ (γ : C(Circle, ℂ)) (hγ : ∀ u : Circle, γ u ≠ 0),
          (∀ᵐ (τ : ℝ) ∂volume.restrict (Icc 0 (2 * Real.pi)),
            γ (Circle.exp τ) = h ((ρ : ℂ) * Complex.exp ((τ : ℂ) * I))) ∧
          (circleRadialProj γ hγ).circleDegree = j) := Iff.rfl

/-! ### 5. Polar & Exponential-Strip Change of Variables and Pullback `h ∘ Complex.exp` -/

private lemma neg_polarCoord_symm_eq_polar (p : ℝ × ℝ) :
    -Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (((p.2 + Real.pi : ℝ) : ℂ) * I) := by
  rw [Complex.polarCoord_symm_apply, ofReal_cos, ofReal_sin, ← exp_mul_I, ofReal_add, add_mul,
    exp_add, exp_pi_mul_I]; ring

private lemma polar_shift_mem_iff {r₁ r₂ ρ τ : ℝ} :
    (ρ, τ) + (0, -Real.pi) ∈ Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi ↔
      (ρ, τ) ∈ Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi) := by
  simp only [Prod.mk_add_mk, add_zero, mem_prod, mem_Ioo]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

private lemma polarCoord_mem_openAnnulus_iff {r₁ r₂ ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ((ρ : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * I) ∈ openAnnulus r₁ r₂) ↔
      (ρ, θ) ∈ Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi := by
  rw [mem_openAnnulus, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg hρ.le]
  exact ⟨fun h ↦ ⟨h, hθ⟩, fun h ↦ h.1⟩

/-- Lebesgue `lintegral` change-of-variables formula on `openAnnulus r₁ r₂` (`0 ≤ r₁`) in polar
coordinates `(ρ, τ) ∈ Ioo r₁ r₂ ×ˢ Ioo 0 (2 * π)`. -/
theorem setLIntegral_openAnnulus_polar {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in openAnnulus r₁ r₂, f z =
      ∫⁻ p in Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) := by
  let g : ℂ → ℝ≥0∞ := fun z ↦ (openAnnulus r₁ r₂).indicator f (-z)
  have h1 : ∫⁻ z in openAnnulus r₁ r₂, f z = ∫⁻ z, g z := by
    rw [← lintegral_indicator (isOpen_openAnnulus r₁ r₂).measurableSet]
    exact (lintegral_neg_eq_self fun z ↦ (openAnnulus r₁ r₂).indicator f z).symm
  have hind : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p))
      ((Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi).indicator fun p ↦
        ENNReal.ofReal p.1 * f ((p.1 : ℂ) * Complex.exp (((p.2 + Real.pi : ℝ) : ℂ) * I)))
      polarCoord.target := fun ⟨ρ, θ⟩ ⟨hρ, hθ⟩ ↦ by
    dsimp only [g, smul_eq_mul]; rw [neg_polarCoord_symm_eq_polar]
    by_cases hm : (ρ, θ) ∈ Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem ((polarCoord_mem_openAnnulus_iff hρ hθ).mpr hm), indicator_of_mem hm]
    · rw [indicator_of_notMem (mt (polarCoord_mem_openAnnulus_iff hρ hθ).mp hm),
        indicator_of_notMem hm, mul_zero]
  have hsub : Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    prod_mono (fun _ hρ ↦ lt_of_le_of_lt hr₁ hρ.1) Subset.rfl
  rw [h1, ← Complex.lintegral_comp_polarCoord_symm g,
    setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setLIntegral_eq_of_support_subset
      (fun _ hp ↦ hsub (by by_contra hnp; exact hp (indicator_of_notMem hnp _))),
    ← lintegral_add_right_eq_self _ ((0 : ℝ), -Real.pi),
    ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  congr 1; ext ⟨ρ, τ⟩
  by_cases hm : (ρ, τ) ∈ Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)
  · rw [indicator_of_mem (polar_shift_mem_iff.mpr hm), indicator_of_mem hm]
    simp [neg_add_cancel_right]
  · rw [indicator_of_notMem (mt polar_shift_mem_iff.mp hm), indicator_of_notMem hm]

/-- Bochner integral change-of-variables formula on `openAnnulus r₁ r₂` (`0 ≤ r₁`) in polar
coordinates `(ρ, τ) ∈ Ioo r₁ r₂ ×ˢ Ioo 0 (2 * π)`. -/
theorem setIntegral_openAnnulus_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (f : ℂ → E) :
    ∫ z in openAnnulus r₁ r₂, f z =
      ∫ p in Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi),
        p.1 • f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) := by
  let g : ℂ → E := fun z ↦ (openAnnulus r₁ r₂).indicator f (-z)
  have h1 : ∫ z in openAnnulus r₁ r₂, f z = ∫ z, g z := by
    rw [← integral_indicator (isOpen_openAnnulus r₁ r₂).measurableSet]
    exact (MeasureTheory.integral_neg_eq_self
      (fun z ↦ (openAnnulus r₁ r₂).indicator f z) volume).symm
  have hind : EqOn (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p))
      ((Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi).indicator fun p ↦
        p.1 • f ((p.1 : ℂ) * Complex.exp (((p.2 + Real.pi : ℝ) : ℂ) * I)))
      polarCoord.target := fun ⟨ρ, θ⟩ ⟨hρ, hθ⟩ ↦ by
    dsimp only [g]; rw [neg_polarCoord_symm_eq_polar]
    by_cases hm : (ρ, θ) ∈ Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem ((polarCoord_mem_openAnnulus_iff hρ hθ).mpr hm), indicator_of_mem hm]
    · rw [indicator_of_notMem (mt (polarCoord_mem_openAnnulus_iff hρ hθ).mp hm),
        indicator_of_notMem hm, smul_zero]
  have hsub : Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    prod_mono (fun _ hρ ↦ lt_of_le_of_lt hr₁ hρ.1) Subset.rfl
  rw [h1, ← Complex.integral_comp_polarCoord_symm g,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hp ↦ indicator_of_notMem (fun hm ↦ hp (hsub hm)) _),
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← integral_add_right_eq_self _ ((0 : ℝ), -Real.pi)]
  congr 1; ext ⟨ρ, τ⟩
  by_cases hm : (ρ, τ) ∈ Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)
  · rw [indicator_of_mem (polar_shift_mem_iff.mpr hm), indicator_of_mem hm]
    simp [neg_add_cancel_right]
  · rw [indicator_of_notMem (mt polar_shift_mem_iff.mp hm), indicator_of_notMem hm]

/-- Bochner integral change-of-variables formula on `openAnnulus r₁ r₂` (`0 < r₁ < r₂`) in
logarithmic strip coordinates `(x, τ) ∈ Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * π)`. -/
theorem setIntegral_openAnnulus_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (f : ℂ → E) :
    ∫ z in openAnnulus r₁ r₂, f z =
      ∫ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
        Real.exp (2 * p.1) • f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  rw [setIntegral_openAnnulus_polar hr₁.le f]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.exp p.1, p.2)
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p ↦
    (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ_deriv : ∀ p : ℝ × ℝ, HasFDerivAt Φ (L p) p := fun p ↦
    ((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hL_det : ∀ p : ℝ × ℝ, (L p).det = Real.exp p.1 := fun p ↦ by
    change LinearMap.det (L p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [L, LinearMap.toMatrix_apply]
  have hinj : InjOn Φ (Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi)) :=
    fun _ _ _ _ heq ↦ Prod.ext (Real.exp_injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  have himg : Φ '' (Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi)) =
      Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi) := by
    ext ⟨ρ, τ⟩
    simp only [Φ, mem_image, Prod.exists, mem_prod, mem_Ioo, Prod.mk.injEq]
    exact ⟨fun ⟨x, y, ⟨⟨hx1, hx2⟩, hy⟩, h1, h2⟩ ↦
        h1 ▸ h2 ▸ ⟨⟨(Real.log_lt_iff_lt_exp hr₁).mp hx1, (Real.lt_log_iff_exp_lt hr₂).mp hx2⟩, hy⟩,
      fun ⟨⟨hρ1, hρ2⟩, hτ⟩ ↦ ⟨Real.log ρ, τ,
        ⟨⟨Real.log_lt_log hr₁ hρ1, Real.log_lt_log (lt_trans hr₁ hρ1) hρ2⟩, hτ⟩,
        Real.exp_log (lt_trans hr₁ hρ1), rfl⟩⟩
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioo.prod measurableSet_Ioo) (fun p _ ↦ (hΦ_deriv p).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
  dsimp only [Φ]
  rw [hL_det, abs_of_pos (Real.exp_pos p.1), smul_smul, ← Real.exp_add, ← two_mul, ofReal_exp,
    ← exp_add]

private lemma fderiv_cexp_eq (w : ℂ) :
    fderiv ℝ Complex.exp w =
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (Complex.exp w)).restrictScalars ℝ :=
  ((hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).fderiv

private lemma det_fderiv_cexp_ne_zero (w : ℂ) : (fderiv ℝ Complex.exp w).det ≠ 0 := by
  rw [clm_det_eq_re_mul_im_sub, fderiv_cexp_eq]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, one_mul, I_mul_re, I_mul_im]
  have hsq := (norm_sq_eq_re_sq_add_im_sq (Complex.exp w)).symm
  have hpos : 0 < ‖Complex.exp w‖ ^ 2 := pow_pos (norm_pos_iff.mpr (exp_ne_zero w)) 2
  linarith

private lemma injOn_cexp_ball_one (w : ℂ) : InjOn Complex.exp (ball w 1) := by
  intro z₁ hz₁ z₂ hz₂ hexp
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp hexp
  have hsub : z₁ - z₂ = (m : ℂ) * (2 * (Real.pi : ℂ) * I) := sub_eq_of_eq_add' hm
  have hdist : ‖z₁ - z₂‖ < 2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle z₁ w z₂, dist_comm w z₂, mem_ball.mp hz₁, mem_ball.mp hz₂]
  rw [hsub, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_intCast,
    norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hdist
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.two_le_pi]
  simpa [hm0] using hm

/-- **Weak chain rule for `h ∘ Complex.exp` on `stripOpens (Real.log r₁) (Real.log r₂)`.** -/
theorem hasWeakFDerivOn_comp_exp {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {h : ℂ → ℂ}
    (hh : MemW12Planar (annulusOpens r₁ r₂) h) :
    TauCeti.HasWeakFDerivOn volume (stripOpens (Real.log r₁) (Real.log r₂)) (h ∘ Complex.exp)
      (fun w ↦ (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).comp
        (fderiv ℝ Complex.exp w)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hDh := hasWeakFDerivOn_weakFDerivPlanar ⟨_, hh.2.choose_spec.1⟩
  refine TauCeti.hasWeakFDerivOn_iff_locally.mpr fun w hw ↦ ?_
  let V : Opens ℂ := stripOpens (Real.log r₁) (Real.log r₂) ⊓ ⟨ball w 1, isOpen_ball⟩
  have hmaps : MapsTo Complex.exp (V : Set ℂ) (annulusOpens r₁ r₂ : Set ℂ) := by
    rintro z ⟨⟨hz1, hz2⟩, -⟩
    rw [coe_annulusOpens, mem_openAnnulus, norm_exp]
    exact ⟨(Real.log_lt_iff_lt_exp hr₁).mp hz1, (Real.lt_log_iff_exp_lt hr₂).mp hz2⟩
  exact ⟨V, ⟨hw, mem_ball_self zero_lt_one⟩, hDh.comp_contDiffOn_diffeo contDiff_exp.contDiffOn
    ((injOn_cexp_ball_one w).mono inter_subset_right) (fun z _ ↦ det_fderiv_cexp_ne_zero z) hmaps⟩

/-- Evaluating the strip pullback derivative on `1` gives `exp(Re w) • h_N(exp w)`. -/
theorem weakFDerivPlanar_comp_exp_apply_one (r₁ r₂ : ℝ) (h : ℂ → ℂ) (w : ℂ) :
    ((weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).comp
      (fderiv ℝ Complex.exp w)) 1 =
      (Real.exp w.re : ℝ) • weakRadialDeriv (annulusOpens r₁ r₂) h (Complex.exp w) := by
  rw [ContinuousLinearMap.comp_apply, fderiv_cexp_eq, weakRadialDeriv_def]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul, norm_exp]
  rw [← (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).map_smul]
  congr 1
  rw [real_smul, ofReal_exp, mul_div_cancel₀ _ (exp_ne_zero _)]

/-- Evaluating the strip pullback derivative on `I` gives `exp(Re w) • h_T(exp w)`. -/
theorem weakFDerivPlanar_comp_exp_apply_I (r₁ r₂ : ℝ) (h : ℂ → ℂ) (w : ℂ) :
    ((weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).comp
      (fderiv ℝ Complex.exp w)) I =
      (Real.exp w.re : ℝ) • weakAngularDeriv (annulusOpens r₁ r₂) h (Complex.exp w) := by
  rw [ContinuousLinearMap.comp_apply, fderiv_cexp_eq, weakAngularDeriv_def]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, norm_exp]
  rw [← (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).map_smul]
  congr 1
  rw [real_smul, ofReal_exp]
  have hne : Complex.exp (w.re : ℂ) ≠ 0 := exp_ne_zero _
  field_simp [hne]

/-! ### 6. Core Structural Theorems on `degreeJSobolevAnnulusClass` -/

private lemma ae_polar_of_ae_openAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {P : ℂ → Prop}
    (hP : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), P z) :
    ∀ᵐ (ρ : ℝ) ∂volume.restrict (Ioo r₁ r₂),
      ∀ᵐ (τ : ℝ) ∂volume.restrict (Icc 0 (2 * Real.pi)),
        P ((ρ : ℂ) * Complex.exp ((τ : ℂ) * I)) := by
  let S := {z : ℂ | ¬ P z} ∩ openAnnulus r₁ r₂
  have hS0 : volume S = 0 := by
    rw [← Measure.restrict_apply' (isOpen_openAnnulus r₁ r₂).measurableSet]; exact ae_iff.mp hP
  let M := toMeasurable volume S
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume S
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hlint : ∫⁻ p in Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi),
      ENNReal.ofReal p.1 * M.indicator 1 (Ψ p) = 0 := by
    rw [← setLIntegral_openAnnulus_polar hr₁.le (M.indicator 1)]
    exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_indicator_one hM_meas).trans (by rw [measure_toMeasurable, hS0]))) bot_le
  have hae_prod := (lintegral_eq_zero_iff (measurable_fst.ennreal_ofReal.mul
    ((measurable_one.indicator hM_meas).comp hΨ_meas))).mp hlint
  have hae_P : ∀ᵐ p ∂(volume.restrict (Ioo r₁ r₂)).prod (volume.restrict (Ioo 0 (2 * Real.pi))),
      P (Ψ p) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [hae_prod, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
      with ⟨ρ, τ⟩ h0 ⟨hρ, _⟩
    have hind0 : M.indicator (1 : ℂ → ℝ≥0∞) (Ψ (ρ, τ)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ENNReal.ofReal_pos.mpr (lt_trans hr₁ hρ.1)).ne'
    have hnotM : Ψ (ρ, τ) ∉ M := fun hm ↦ by simp [indicator_of_mem hm] at hind0
    have hmemA : Ψ (ρ, τ) ∈ openAnnulus r₁ r₂ := by
      rw [mem_openAnnulus]
      simp only [Ψ, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (lt_trans hr₁ hρ.1).le]
      exact hρ
    by_contra hnP
    exact hnotM (subset_toMeasurable volume S ⟨hnP, hmemA⟩)
  filter_upwards [Measure.ae_ae_of_ae_prod hae_P] with ρ hρ
  rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- **Almost-everywhere invariance of `degreeJSobolevAnnulusClass`.** -/
theorem degreeJSobolevAnnulusClass_congr_ae {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h₁ h₂ : ℂ → ℂ}
    (hh₁ : h₁ ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂)
    (hae : h₁ =ᵐ[volume.restrict (openAnnulus r₁ r₂)] h₂) :
    h₂ ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂ := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh₁) with
    ⟨hradii, hW12, hmaps, ⟨w, hw0, hwval⟩, hslice⟩
  refine mem_degreeJSobolevAnnulusClass_iff.mpr ⟨hradii, hW12.congr_ae hae,
    by filter_upwards [hmaps, hae] with _ hz heq; rwa [← heq],
    ⟨w, hw0, hwval.trans (hae.mono fun _ heq ↦ by dsimp only; rw [heq])⟩, ?_⟩
  filter_upwards [hslice, ae_polar_of_ae_openAnnulus hradii.1 hae]
    with ρ ⟨γ, hγ, hγ_ae, hdeg⟩ hρ_ae
  exact ⟨γ, hγ, by filter_upwards [hγ_ae, hρ_ae] with _ h1 h2; exact h1.trans h2, hdeg⟩

/-- Almost-everywhere equal maps in `degreeJSobolevAnnulusClass` have equal Dirichlet energy. -/
theorem planarDirichletEnergy_openAnnulus_congr_ae_of_mem {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ}
    {h₁ h₂ : ℂ → ℂ} (hh₁ : h₁ ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂)
    (hae : h₁ =ᵐ[volume.restrict (openAnnulus r₁ r₂)] h₂) :
    planarDirichletEnergy (openAnnulus r₁ r₂) h₁ =
      planarDirichletEnergy (openAnnulus r₁ r₂) h₂ :=
  planarDirichletEnergy_congr_ae (isOpen_openAnnulus r₁ r₂) ⟨_, hh₁.2.1.2.choose_spec.1⟩ hae

private lemma hasFDerivAt_norm_complex {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun ζ : ℂ ↦ ‖ζ‖) ((‖w‖)⁻¹ • innerSL ℝ w) w := by
  have hsq : HasFDerivAt (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hsqrt := Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hw) 2).ne'
  refine (hsqrt.comp_hasFDerivAt w hsq).congr_of_eventuallyEq
    (.of_forall fun ζ ↦ by simp [Real.sqrt_sq (norm_nonneg ζ)]) |>.congr_fderiv ?_
  ext v
  simp only [Real.sqrt_sq (norm_nonneg w), smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hw]

private lemma norm_fderiv_norm_comp_le {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hfz : f z ≠ 0) : ‖fderiv ℝ (fun ζ ↦ ‖f ζ‖) z‖ ≤ ‖fderiv ℝ f z‖ := by
  have hd : HasFDerivAt (fun ζ ↦ ‖f ζ‖)
      (((‖f z‖)⁻¹ • innerSL ℝ (f z)).comp (fderiv ℝ f z)) z :=
    (hasFDerivAt_norm_complex hfz).comp z hf.hasFDerivAt
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hfz), one_mul]

/-- **Classical $C^1$-interior / continuous-closure membership theorem for
`degreeJSobolevAnnulusClass`.** -/
theorem mem_degreeJSobolevAnnulusClass_of_contDiffOn {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (hcont : ContinuousOn h (closedAnnulus r₁ r₂))
    (hdiff : ContDiffOn ℝ 1 h (openAnnulus r₁ r₂))
    (hbdd : ∃ M, ∀ z ∈ openAnnulus r₁ r₂, ‖fderiv ℝ h z‖ ≤ M)
    (hmaps : MapsTo h (openAnnulus r₁ r₂) (closedAnnulus R₁ R₂))
    (hinner : ∀ z ∈ sphere (0 : ℂ) r₁, ‖h z‖ = R₁)
    (houter : ∀ z ∈ sphere (0 : ℂ) r₂, ‖h z‖ = R₂)
    (hdeg : (circleRadialProj
      ⟨fun u : Circle ↦ h ((((r₁ + r₂) / 2 : ℝ) : ℂ) * (u : ℂ)),
        hcont.comp_continuous (continuous_const.mul continuous_subtype_val) fun u ↦ by
          rw [mem_closedAnnulus, norm_mul, Circle.norm_coe, mul_one, norm_real,
            Real.norm_of_nonneg (by linarith)]
          exact ⟨by linarith, by linarith⟩⟩
      (fun u hu0 ↦ by
        have hm := (mem_closedAnnulus.mp (hmaps (show (((r₁ + r₂) / 2 : ℝ) : ℂ) * (u : ℂ) ∈
            openAnnulus r₁ r₂ by
          rw [mem_openAnnulus, norm_mul, Circle.norm_coe, mul_one, norm_real,
            Real.norm_of_nonneg (by linarith)]
          exact ⟨by linarith, by linarith⟩))).1
        dsimp at hu0; rw [hu0, norm_zero] at hm; linarith)).circleDegree = j) :
    h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂ := by
  obtain ⟨M, hM⟩ := hbdd
  have hW12 : MemW12Planar (annulusOpens r₁ r₂) h :=
    memW12Planar_of_contDiffOn_of_bounded (isBounded_openAnnulus r₁ r₂) hdiff
      (M₀ := R₂) (fun z hz ↦ (mem_closedAnnulus.mp (hmaps hz)).2) hM
  have hw0_exists : ∃ w : TauCeti.W1p volume (annulusOpens r₁ r₂) 2,
      w ∈ TauCeti.w1p0Submodule volume (annulusOpens r₁ r₂) 2 ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
          fun z ↦ ‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z := by
    let g : ℂ → ℝ := fun z ↦ ‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z
    have hz_ne : ∀ z ∈ openAnnulus r₁ r₂, z ≠ 0 := fun _ hz ↦ ne_zero_of_mem_openAnnulus hr₁.le hz
    have hhz_ne : ∀ z ∈ openAnnulus r₁ r₂, h z ≠ 0 := fun z hz h0 ↦ by
      have hm := (mem_closedAnnulus.mp (hmaps hz)).1; rw [h0, norm_zero] at hm; linarith
    have hg_cd : ContDiffOn ℝ 1 g (openAnnulus r₁ r₂) := fun z hz ↦ by
      have h1 : ContDiffAt ℝ 1 (fun ζ ↦ ‖h ζ‖) z :=
        ((contDiffAt_norm ℝ (hhz_ne z hz)).of_le le_top).comp z
          ((hdiff z hz).contDiffAt ((isOpen_openAnnulus r₁ r₂).mem_nhds hz))
      have h2 : ContDiffAt ℝ 1 (annularLinearProfile r₁ r₂ R₁ R₂) z := by
        unfold annularLinearProfile
        exact contDiffAt_const.add (contDiffAt_const.mul
          (((contDiffAt_norm ℝ (hz_ne z hz)).of_le le_top).sub contDiffAt_const))
      exact (h1.sub h2).contDiffWithinAt
    have : IsFiniteMeasure (volume.restrict (openAnnulus r₁ r₂)) :=
      isFiniteMeasure_restrict.2 (isBounded_openAnnulus r₁ r₂).measure_lt_top.ne
    have hg_Lp : MemLp g 2 (volume.restrict (openAnnulus r₁ r₂)) := by
      have hg_bdd : ∀ z ∈ openAnnulus r₁ r₂, ‖g z‖ ≤ R₂ + R₂ := fun z hz ↦ by
        have hzn := mem_openAnnulus.mp hz
        have hhn := (mem_closedAnnulus.mp (hmaps hz)).2
        have hnonneg : 0 ≤ (R₂ - R₁) / (r₂ - r₁) * (‖z‖ - r₁) :=
          mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
        have hle : (R₂ - R₁) / (r₂ - r₁) * (‖z‖ - r₁) ≤ R₂ - R₁ :=
          (mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (by linarith) (by linarith))).trans_eq (div_mul_cancel₀ _ (by linarith))
        have hprof : ‖annularLinearProfile r₁ r₂ R₁ R₂ z‖ ≤ R₂ := by
          rw [Real.norm_eq_abs, annularLinearProfile_def, abs_of_nonneg (by linarith)]; linarith
        refine (norm_sub_le (‖h z‖) (annularLinearProfile r₁ r₂ R₁ R₂ z)).trans ?_
        rw [Real.norm_of_nonneg (norm_nonneg (h z))]
        exact add_le_add hhn hprof
      exact (memLp_top_of_bound
        (hg_cd.continuousOn.aestronglyMeasurable (isOpen_openAnnulus r₁ r₂).measurableSet)
        (R₂ + R₂) (ae_restrict_of_forall_mem (isOpen_openAnnulus r₁ r₂).measurableSet
          hg_bdd)).mono_exponent le_top
    have hgrad_Lp : MemLp (∇ g) 2 (volume.restrict (openAnnulus r₁ r₂)) := by
      let C := M + |(R₂ - R₁) / (r₂ - r₁)|
      have hgrad_bdd : ∀ z ∈ openAnnulus r₁ r₂, ‖∇ g z‖ ≤ C := fun z hz ↦ by
        rw [show ‖∇ g z‖ = ‖fderiv ℝ g z‖ by rw [gradient, LinearIsometryEquiv.norm_map]]
        have hd_h := ((hdiff z hz).contDiffAt
          ((isOpen_openAnnulus r₁ r₂).mem_nhds hz)).differentiableAt one_ne_zero
        have hd1 : DifferentiableAt ℝ (fun ζ ↦ ‖h ζ‖) z :=
          (((contDiffAt_norm ℝ (hhz_ne z hz)).of_le le_top).differentiableAt one_ne_zero).comp
            z hd_h
        have hd2 : HasFDerivAt (annularLinearProfile r₁ r₂ R₁ R₂)
            (((R₂ - R₁) / (r₂ - r₁)) • ((‖z‖)⁻¹ • innerSL ℝ z)) z := by
          unfold annularLinearProfile
          simpa using (((hasFDerivAt_norm_complex (hz_ne z hz)).sub_const r₁).const_mul
            ((R₂ - R₁) / (r₂ - r₁))).const_add R₁
        rw [fderiv_fun_sub hd1 hd2.differentiableAt, hd2.fderiv]
        refine (norm_sub_le _ _).trans (add_le_add
          ((norm_fderiv_norm_comp_le hd_h (hhz_ne z hz)).trans (hM z hz)) ?_)
        rw [norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz_ne z hz)), mul_one]
      have hm_grad : AEStronglyMeasurable (∇ g) (volume.restrict (openAnnulus r₁ r₂)) :=
        ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
          (hg_cd.continuousOn_fderiv_of_isOpen (isOpen_openAnnulus r₁ r₂)
            le_rfl)).aestronglyMeasurable (isOpen_openAnnulus r₁ r₂).measurableSet
      exact (memLp_top_of_bound hm_grad C (ae_restrict_of_forall_mem
        (isOpen_openAnnulus r₁ r₂).measurableSet hgrad_bdd)).mono_exponent le_top
    obtain ⟨w, hw_val, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
      (Omega := annulusOpens r₁ r₂) hg_cd hg_Lp hgrad_Lp
    have hg_cl : ContinuousOn g (closure (openAnnulus r₁ r₂)) := by
      rw [closure_openAnnulus_eq_closedAnnulus hr₁.le hr]
      exact hcont.norm.sub (continuous_const.add
        (continuous_const.mul (continuous_norm.sub continuous_const))).continuousOn
    have hg_fr : ∀ z ∈ frontier (openAnnulus r₁ r₂), g z = 0 := by
      rw [frontier_openAnnulus_eq_union_sphere hr₁ hr]
      rintro z (hz | hz)
      · simp [g, hinner z hz, annularLinearProfile_eq_inner hz]
      · simp [g, houter z hz, annularLinearProfile_eq_outer hr.ne hz]
    exact ⟨w, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (isBounded_openAnnulus r₁ r₂) hg_cl hg_fr hw_val, hw_val⟩
  refine mem_degreeJSobolevAnnulusClass_iff.mpr ⟨⟨hr₁, hr, hR₁, hR⟩, hW12,
    ae_restrict_of_forall_mem (isOpen_openAnnulus r₁ r₂).measurableSet hmaps, hw0_exists, ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := lt_trans hr₁ hρ.1
  let γρ : C(Circle, ℂ) := ⟨fun u : Circle ↦ h ((ρ : ℂ) * (u : ℂ)),
    hcont.comp_continuous (continuous_const.mul continuous_subtype_val) fun u ↦ by
      rw [mem_closedAnnulus, norm_mul, Circle.norm_coe, mul_one, norm_real,
        Real.norm_of_nonneg hρ_pos.le]; exact ⟨hρ.1.le, hρ.2.le⟩⟩
  have hγρ : ∀ u : Circle, γρ u ≠ 0 := fun u hu0 ↦ by
    have hm := (mem_closedAnnulus.mp (hmaps (show ((ρ : ℂ) * (u : ℂ)) ∈ openAnnulus r₁ r₂ by
      rw [mem_openAnnulus, norm_mul, Circle.norm_coe, mul_one, norm_real,
        Real.norm_of_nonneg hρ_pos.le]; exact hρ))).1
    rw [show h ((ρ : ℂ) * (u : ℂ)) = γρ u from rfl, hu0, norm_zero] at hm; linarith
  refine ⟨γρ, hγρ, .of_forall fun τ ↦ by simp [γρ, Circle.coe_exp], ?_⟩
  rw [← hdeg]
  apply ContinuousMap.circleDegree_eq_of_homotopic
  let ρ₀ : ℝ := (r₁ + r₂) / 2
  let rad : unitInterval → ℝ := fun s ↦ (1 - (s : ℝ)) * ρ + (s : ℝ) * ρ₀
  have hrad_mem : ∀ s : unitInterval, rad s ∈ Ioo r₁ r₂ := fun s ↦ by
    refine ⟨?_, ?_⟩ <;> dsimp only [rad, ρ₀] <;> nlinarith [s.2.1, s.2.2, hρ.1, hρ.2]
  have hw_mem : ∀ p : unitInterval × Circle,
      ((rad p.1 : ℂ) * (p.2 : ℂ)) ∈ openAnnulus r₁ r₂ := fun p ↦ by
    rw [mem_openAnnulus, norm_mul, Circle.norm_coe, mul_one, norm_real,
      Real.norm_of_nonneg (lt_trans hr₁ (hrad_mem p.1).1).le]; exact hrad_mem p.1
  have hw_ne : ∀ p : unitInterval × Circle, h ((rad p.1 : ℂ) * (p.2 : ℂ)) ≠ 0 := fun p hp0 ↦ by
    have hm := (mem_closedAnnulus.mp (hmaps (hw_mem p))).1; rw [hp0, norm_zero] at hm; linarith
  have hH_cont : Continuous (fun p : unitInterval × Circle ↦ h ((rad p.1 : ℂ) * (p.2 : ℂ))) :=
    hcont.comp_continuous
      ((continuous_ofReal.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const) |>.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd))
      fun p ↦ mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp (hw_mem p)).1.le,
        (mem_openAnnulus.mp (hw_mem p)).2.le⟩
  refine ⟨⟨⟨fun p ↦ ⟨h ((rad p.1 : ℂ) * (p.2 : ℂ)) / (‖h ((rad p.1 : ℂ) * (p.2 : ℂ))‖ : ℂ),
        div_norm_mem_sphere_one (hw_ne p)⟩,
      Continuous.subtype_mk (hH_cont.div (continuous_ofReal.comp hH_cont.norm) fun p ↦
        ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne p)))
        fun p ↦ div_norm_mem_sphere_one (hw_ne p)⟩,
    fun u ↦ Subtype.ext (by simp [rad, γρ]), fun u ↦ Subtype.ext (by simp [rad, ρ₀])⟩⟩

private def mulLeftCLE {c : ℂ} (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun w := c * w
  invFun w := c⁻¹ * w
  map_add' x y := mul_add c x y
  map_smul' r x := by simp [real_smul, mul_left_comm]
  left_inv w := inv_mul_cancel_left₀ hc w
  right_inv w := mul_inv_cancel_left₀ hc w
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp] private lemma mulLeftCLE_apply {c : ℂ} (hc : c ≠ 0) (w : ℂ) : mulLeftCLE hc w = c * w := rfl
@[simp] private lemma mulLeftCLE_symm_apply {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    (mulLeftCLE hc).symm w = c⁻¹ * w := rfl

private lemma fderiv_comp_mulLeftCLE (g : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    fderiv ℝ (fun w ↦ g (c * w)) z =
      (fderiv ℝ g (c * z)).comp (mulLeftCLE hc : ℂ →L[ℝ] ℂ) := by
  let e := mulLeftCLE hc
  by_cases hg : DifferentiableAt ℝ g (c * z)
  · exact (hg.hasFDerivAt.comp z e.hasFDerivAt).fderiv
  · have hng : ¬ DifferentiableAt ℝ (fun w ↦ g (c * w)) z := fun hd ↦ hg <| by
      have hleft : e.symm (c * z) = z := inv_mul_cancel_left₀ hc z
      have hd' : DifferentiableAt ℝ (fun w ↦ g (c * w)) (e.symm (c * z)) := hleft.symm ▸ hd
      exact (hd'.comp (c * z) e.symm.differentiableAt).congr_of_eventuallyEq
        (.of_forall fun w ↦ by dsimp [e]; rw [mul_inv_cancel_left₀ hc w])
    rw [fderiv_zero_of_not_differentiableAt hng, fderiv_zero_of_not_differentiableAt hg,
      ContinuousLinearMap.zero_comp]

/-- **Rotation invariance of `planarDirichletEnergy` on open planar sets.** -/
theorem planarDirichletEnergy_rotate_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) (θ : ℝ) (h : ℂ → ℂ) :
    planarDirichletEnergy Ω (fun z ↦ Complex.exp ((θ : ℂ) * I) * h z) =
      planarDirichletEnergy Ω h := by
  let c : ℂ := Complex.exp ((θ : ℂ) * I)
  have hc_norm : ‖c‖ = 1 := norm_exp_ofReal_mul_I θ
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm.symm ▸ one_ne_zero)
  let Lc := mulLeftCLE hc_ne
  have hO : (⟨interior Ω, isOpen_interior⟩ : Opens ℂ) = ⟨Ω, hΩ⟩ := Opens.ext hΩ.interior_eq
  rw [planarDirichletEnergy_def, planarDirichletEnergy_def, hO]
  by_cases hex : ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ h Dh
  · have hWeak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun z ↦ c * h z)
        (fun z ↦ (Lc : ℂ →L[ℝ] ℂ).comp (weakFDerivPlanar ⟨Ω, hΩ⟩ h z)) :=
      (hasWeakFDerivOn_weakFDerivPlanar hex).clm_comp (Lc : ℂ →L[ℝ] ℂ)
    refine integral_congr_ae ?_
    filter_upwards [weakFDerivPlanar_ae_eq hWeak] with z hz
    rw [hz]; simp [Lc, hc_norm]
  · have hex2 : ¬ ∃ Dg : ℂ → (ℂ →L[ℝ] ℂ),
        TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun z ↦ c * h z) Dg := by
      rintro ⟨Dg, hDg⟩
      refine hex ⟨fun z ↦ (Lc.symm : ℂ →L[ℝ] ℂ).comp (Dg z), ?_⟩
      simpa [Lc, inv_mul_cancel_left₀ hc_ne] using hDg.clm_comp (Lc.symm : ℂ →L[ℝ] ℂ)
    rw [weakFDerivPlanar_of_not_exists hex, weakFDerivPlanar_of_not_exists hex2]
    refine setIntegral_congr_fun hΩ.measurableSet fun z _ ↦ ?_
    have hfd : fderiv ℝ (fun w ↦ c * h w) z = (Lc : ℂ →L[ℝ] ℂ).comp (fderiv ℝ h z) :=
      Lc.comp_fderiv
    rw [hfd]; simp [Lc, hc_norm]

/-- **Rotation invariance of `planarDirichletEnergy` on `openAnnulus r₁ r₂`.** -/
theorem planarDirichletEnergy_rotate (r₁ r₂ θ : ℝ) (h : ℂ → ℂ) :
    planarDirichletEnergy (openAnnulus r₁ r₂) (fun z ↦ Complex.exp ((θ : ℂ) * I) * h z) =
      planarDirichletEnergy (openAnnulus r₁ r₂) h :=
  planarDirichletEnergy_rotate_of_isOpen (isOpen_openAnnulus r₁ r₂) θ h

/-- **Rotation invariance of `degreeJSobolevAnnulusClass`.** -/
theorem mem_degreeJSobolevAnnulusClass_rotate {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} (θ : ℝ) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂) :
    (fun z ↦ Complex.exp ((θ : ℂ) * I) * h z) ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂ := by
  let c : ℂ := Complex.exp ((θ : ℂ) * I)
  have hc_norm : ‖c‖ = 1 := norm_exp_ofReal_mul_I θ
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm.symm ▸ one_ne_zero)
  let Lc : ℂ →L[ℝ] ℂ := (mulLeftCLE hc_ne : ℂ →L[ℝ] ℂ)
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨hradii, ⟨hhLp, Dh, hDh, hDhLp⟩, hmaps, ⟨w, hw0, hwval⟩, hslice⟩
  refine mem_degreeJSobolevAnnulusClass_iff.mpr ⟨hradii,
    ⟨Lc.comp_memLp' hhLp, fun z ↦ Lc.comp (Dh z), hDh.clm_comp Lc,
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ Lc).comp_memLp' hDhLp⟩, ?_, ?_, ?_⟩
  · filter_upwards [hmaps] with z hz
    rw [mem_closedAnnulus] at hz ⊢; simpa [c, hc_norm] using hz
  · exact ⟨w, hw0, hwval.trans (.of_forall fun z ↦ by simp [c, hc_norm])⟩
  · filter_upwards [hslice] with ρ ⟨γ, hγ, hγ_ae, hdeg⟩
    exact ⟨⟨fun u ↦ c * γ u, continuous_const.mul γ.continuous⟩,
      fun u ↦ mul_ne_zero hc_ne (hγ u),
      hγ_ae.mono fun _ hτ ↦ by simpa [c] using congrArg (c * ·) hτ,
      (circleDegree_circleRadialProj_const_mul hc_ne γ hγ).trans hdeg⟩

/-- **Conformal/dilation scaling law for `planarDirichletEnergy` on concentric annuli**
(`arXiv:2405.08902v2`, Section 1.4): for `0 < α` and `0 < β`,
`planarDirichletEnergy (openAnnulus (r₁ / β) (r₂ / β)) (fun z ↦ α * h (β * z)) =
  α ^ 2 * planarDirichletEnergy (openAnnulus r₁ r₂) h`. -/
theorem planarDirichletEnergy_scale (r₁ r₂ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : ℂ → ℂ) :
    planarDirichletEnergy (openAnnulus (r₁ / β) (r₂ / β))
        (fun z ↦ (α : ℂ) * h ((β : ℂ) * z)) =
      α ^ 2 * planarDirichletEnergy (openAnnulus r₁ r₂) h := by
  let U : Opens ℂ := annulusOpens (r₁ / β) (r₂ / β)
  let V : Opens ℂ := annulusOpens r₁ r₂
  have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  let Lα := mulLeftCLE hαc
  let Φβ := mulLeftCLE hβc
  have hmaps : MapsTo Φβ (U : Set ℂ) (V : Set ℂ) := fun z hz ↦ by
    rw [coe_annulusOpens, mem_openAnnulus] at hz ⊢
    rw [mulLeftCLE_apply, norm_mul, norm_real, Real.norm_of_nonneg hβ.le]
    exact ⟨(div_lt_iff₀' hβ).mp hz.1, (lt_div_iff₀' hβ).mp hz.2⟩
  have hmaps_inv : MapsTo Φβ.symm (V : Set ℂ) (U : Set ℂ) := fun w hw ↦ by
    rw [coe_annulusOpens, mem_openAnnulus] at hw ⊢
    rw [mulLeftCLE_symm_apply, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hβ.le,
      inv_mul_eq_div]
    exact ⟨div_lt_div_of_pos_right hw.1 hβ, div_lt_div_of_pos_right hw.2 hβ⟩
  have himg : Φβ '' (U : Set ℂ) = (V : Set ℂ) :=
    Subset.antisymm hmaps.image_subset fun w hw ↦ ⟨Φβ.symm w, hmaps_inv hw, Φβ.apply_symm_apply w⟩
  have hOU : (⟨interior (openAnnulus (r₁ / β) (r₂ / β)), isOpen_interior⟩ : Opens ℂ) = U :=
    Opens.ext (isOpen_openAnnulus _ _).interior_eq
  have hOV : (⟨interior (openAnnulus r₁ r₂), isOpen_interior⟩ : Opens ℂ) = V :=
    Opens.ext (isOpen_openAnnulus _ _).interior_eq
  have hdetΦ : ((Φβ : ℂ →L[ℝ] ℂ)).det = β ^ 2 := by
    rw [clm_det_eq_re_mul_im_sub]; simp [Φβ]; ring
  have hderiv_ae : weakFDerivPlanar U (fun z ↦ (α : ℂ) * h ((β : ℂ) * z)) =ᵐ[volume.restrict U]
      fun z ↦ (α * β) • weakFDerivPlanar V h ((β : ℂ) * z) := by
    by_cases hex : ∃ Dh : ℂ → (ℂ →L[ℝ] ℂ), TauCeti.HasWeakFDerivOn volume V h Dh
    · have h1 := (hasWeakFDerivOn_weakFDerivPlanar hex).comp_continuousLinearEquiv_add Φβ 0
        (by simpa using hmaps)
      have h2 := h1.clm_comp (Lα : ℂ →L[ℝ] ℂ)
      refine weakFDerivPlanar_ae_eq
        ((h2.congr_ae (.of_forall fun z ↦ by simp [Lα, Φβ])).congr_ae_deriv
          (.of_forall fun z ↦ ?_))
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Lα, Φβ,
        mulLeftCLE_apply, add_zero, smul_apply]
      rw [← @real_smul α, ← @real_smul β v, (weakFDerivPlanar V h ((β : ℂ) * z)).map_smul,
        smul_smul]
    · have hex2 : ¬ ∃ Dg : ℂ → (ℂ →L[ℝ] ℂ),
          TauCeti.HasWeakFDerivOn volume U (fun z ↦ (α : ℂ) * h ((β : ℂ) * z)) Dg := by
        rintro ⟨Dg, hDg⟩
        have h1 := hDg.comp_continuousLinearEquiv_add Φβ.symm 0 (by simpa using hmaps_inv)
        have h2 := h1.clm_comp (Lα.symm : ℂ →L[ℝ] ℂ)
        refine hex ⟨_, h2.congr_ae (.of_forall fun w ↦ ?_)⟩
        simp [Lα, Φβ, inv_mul_cancel_left₀ hαc, mul_inv_cancel_left₀ hβc]
      rw [weakFDerivPlanar_of_not_exists hex, weakFDerivPlanar_of_not_exists hex2]
      refine .of_forall fun z ↦ ?_
      have hfd1 : fderiv ℝ (fun w ↦ (α : ℂ) * h ((β : ℂ) * w)) z =
          (Lα : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (fun w ↦ h ((β : ℂ) * w)) z) := Lα.comp_fderiv
      rw [hfd1, fderiv_comp_mulLeftCLE h hβc z]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Lα,
        mulLeftCLE_apply, smul_apply]
      rw [← @real_smul α, ← @real_smul β v, (fderiv ℝ h ((β : ℂ) * z)).map_smul, smul_smul]
  rw [planarDirichletEnergy_def, planarDirichletEnergy_def, hOU, hOV]
  have hint_congr : ∫ z in (U : Set ℂ),
        (‖weakFDerivPlanar U (fun w ↦ (α : ℂ) * h ((β : ℂ) * w)) z 1‖ ^ 2 +
          ‖weakFDerivPlanar U (fun w ↦ (α : ℂ) * h ((β : ℂ) * w)) z I‖ ^ 2) =
      ∫ z in (U : Set ℂ), α ^ 2 * (|(Φβ : ℂ →L[ℝ] ℂ).det| *
        (‖weakFDerivPlanar V h (Φβ z) 1‖ ^ 2 + ‖weakFDerivPlanar V h (Φβ z) I‖ ^ 2)) := by
    refine integral_congr_ae ?_
    filter_upwards [hderiv_ae] with z hz
    rw [hz, hdetΦ, abs_of_pos (pow_pos hβ 2)]
    simp only [Φβ, mulLeftCLE_apply, smul_apply, norm_smul, Real.norm_of_nonneg (mul_pos hα hβ).le]
    ring
  change ∫ z in (U : Set ℂ), _ = α ^ 2 * ∫ w in (V : Set ℂ), _
  rw [hint_congr, integral_const_mul, ← himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet
      (fun _ _ ↦ Φβ.hasFDerivAt.hasFDerivWithinAt) Φβ.injective.injOn]
  rfl

/-- **Conformal/dilation scaling of `degreeJSobolevAnnulusClass`** (`arXiv:2405.08902v2`,
Section 1.4): for `0 < α` and `0 < β`, `z ↦ α * h (β * z)` maps
`degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂` into
`degreeJSobolevAnnulusClass j (r₁ / β) (r₂ / β) (α * R₁) (α * R₂)`. -/
theorem mem_degreeJSobolevAnnulusClass_scale {j : ℤ} {r₁ r₂ R₁ R₂ α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂) :
    (fun z ↦ (α : ℂ) * h ((β : ℂ) * z)) ∈
      degreeJSobolevAnnulusClass j (r₁ / β) (r₂ / β) (α * R₁) (α * R₂) := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨⟨hr₁, hr, hR₁, hR⟩, hhW12, hmaps_target, ⟨w, hw0, hwval⟩, hslice⟩
  let U : Opens ℂ := annulusOpens (r₁ / β) (r₂ / β)
  let V : Opens ℂ := annulusOpens r₁ r₂
  have hβc : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  let Φe := mulLeftCLE hβc
  let Φ : ℂ → ℂ := fun z ↦ (β : ℂ) * z
  have hΦ_diff : DifferentiableOn ℝ Φ U := Φe.differentiable.differentiableOn
  have hΦ_inj : InjOn Φ U := Φe.injective.injOn
  have hUV : (U : Set ℂ) = Φ ⁻¹' (V : Set ℂ) := by
    ext z
    simp only [U, V, Φ, coe_annulusOpens, mem_preimage, mem_openAnnulus, norm_mul, norm_real,
      Real.norm_of_nonneg hβ.le, div_lt_iff₀' hβ, lt_div_iff₀' hβ]
  have hΦ_maps : MapsTo Φ U V := fun z hz ↦ by rwa [hUV] at hz
  have hΦ_fderiv : ∀ z : ℂ, fderiv ℝ Φ z = (Φe : ℂ →L[ℝ] ℂ) := fun _ ↦ Φe.fderiv
  have hΦ_norm : ∀ z ∈ (U : Set ℂ), ‖fderiv ℝ Φ z‖ ≤ β := fun z _ ↦ by
    rw [hΦ_fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hβ.le fun v ↦ ?_
    simp [Φe, Real.norm_of_nonneg hβ.le]
  have hΦ_det : ∀ z ∈ (U : Set ℂ), β ^ 2 ≤ |(fderiv ℝ Φ z).det| := fun z _ ↦ by
    rw [hΦ_fderiv, clm_det_eq_re_mul_im_sub]
    have hd : ((Φe : ℂ →L[ℝ] ℂ) 1).re * ((Φe : ℂ →L[ℝ] ℂ) I).im -
        ((Φe : ℂ →L[ℝ] ℂ) I).re * ((Φe : ℂ →L[ℝ] ℂ) 1).im = β ^ 2 := by simp [Φe]; ring
    rw [hd, abs_of_pos (pow_pos hβ 2)]
  have hΦ_proper : IsProperMap Φ := Φe.toHomeomorph.isProperMap
  have hac := Measure.absolutelyContinuous_of_le_smul
    (map_restrict_le_smul_restrict_of_differentiableOn (μ := volume) U.isOpen
      hΦ_diff hΦ_inj hΦ_maps (pow_pos hβ 2) hΦ_det)
  have hmΦ : AEMeasurable Φ (volume.restrict U) :=
    hΦ_diff.continuousOn.aemeasurable U.isOpen.measurableSet
  refine mem_degreeJSobolevAnnulusClass_iff.mpr
    ⟨⟨div_pos hr₁ hβ, div_lt_div_of_pos_right hr hβ, mul_pos hα hR₁,
        mul_lt_mul_of_pos_left hR hα⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := memW12Planar_iff_exists_w12Complex.mp hhW12
    let uRe' := TauCeti.W1p.compL Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm
      (pow_pos hβ 2) hΦ_det u.re
    let uIm' := TauCeti.W1p.compL Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm
      (pow_pos hβ 2) hΦ_det u.im
    let u' : TauCeti.W12Complex volume U := (α : ℂ) • TauCeti.W12Complex.mk uRe' uIm'
    refine memW12Planar_iff_exists_w12Complex.mpr ⟨u', ?_⟩
    have hv_smul : ⇑(TauCeti.W12Complex.value u') =ᵐ[volume.restrict U]
        (α : ℂ) • ⇑(TauCeti.W12Complex.value (TauCeti.W12Complex.mk uRe' uIm')) := by
      simpa only [u', ← TauCeti.W12Complex.valueL_apply, map_smul] using
        Lp.coeFn_smul (α : ℂ) (TauCeti.W12Complex.value (TauCeti.W12Complex.mk uRe' uIm'))
    filter_upwards [hv_smul,
      TauCeti.W12Complex.value_apply_ae (TauCeti.W12Complex.mk uRe' uIm'),
      TauCeti.W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm
        (pow_pos hβ 2) hΦ_det u.re,
      TauCeti.W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm
        (pow_pos hβ 2) hΦ_det u.im,
      ae_comp_of_map_absolutelyContinuous hmΦ hac (TauCeti.W12Complex.value_apply_ae u),
      ae_comp_of_map_absolutelyContinuous hmΦ hac hu]
      with z hsm hmk hre him hvalU hhu
    rw [hsm, Pi.smul_apply, smul_eq_mul, hmk, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk,
      hre, him, ← hvalU, hhu]
  · filter_upwards [ae_comp_of_map_absolutelyContinuous hmΦ hac hmaps_target] with z hz
    rw [mem_closedAnnulus] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hα.le]
    exact ⟨mul_le_mul_of_nonneg_left hz.1 hα.le, mul_le_mul_of_nonneg_left hz.2 hα.le⟩
  · let wComp := TauCeti.W1p.compL Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm
      (pow_pos hβ 2) hΦ_det w
    have hwComp0 := TauCeti.W1p.compL_mem_w1p0Submodule Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj
      hΦ_maps hΦ_norm (pow_pos hβ 2) hΦ_det hΦ_proper hUV hw0
    refine ⟨α • wComp, (TauCeti.w1p0Submodule volume U 2).toSubmodule.smul_mem α hwComp0, ?_⟩
    filter_upwards [TauCeti.W1p.value_smul_ae α wComp,
      TauCeti.W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm
        (pow_pos hβ 2) hΦ_det w,
      ae_comp_of_map_absolutelyContinuous hmΦ hac hwval] with z hsm hcomp hval
    rw [hsm, Pi.smul_apply, smul_eq_mul, hcomp, hval]
    simp only [Φ, annularLinearProfile_def, norm_mul, norm_real, Real.norm_of_nonneg hα.le,
      Real.norm_of_nonneg hβ.le]
    have hβne : β ≠ 0 := hβ.ne'
    have hrne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.ne'
    field_simp [hβne, hrne]
  · let φ₁ : ℝ → ℝ := fun ρ ↦ β * ρ
    have hφ₁_diff : DifferentiableOn ℝ φ₁ (Ioo (r₁ / β) (r₂ / β)) :=
      (differentiable_id.const_mul β).differentiableOn
    have hφ₁_inj : InjOn φ₁ (Ioo (r₁ / β) (r₂ / β)) := (mul_right_injective₀ hβ.ne').injOn
    have hφ₁_maps : MapsTo φ₁ (Ioo (r₁ / β) (r₂ / β)) (Ioo r₁ r₂) := fun _ hρ ↦
      ⟨(div_lt_iff₀' hβ).mp hρ.1, (lt_div_iff₀' hβ).mp hρ.2⟩
    have hφ₁_det : ∀ ρ ∈ Ioo (r₁ / β) (r₂ / β), β ≤ |(fderiv ℝ φ₁ ρ).det| := fun ρ _ ↦ by
      have hd : HasDerivAt φ₁ β ρ := by simpa [φ₁] using (hasDerivAt_id ρ).const_mul β
      rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.det_toSpanSingleton, abs_of_pos hβ]
    have hac₁ := Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn (μ := volume) isOpen_Ioo
        hφ₁_diff hφ₁_inj hφ₁_maps hβ hφ₁_det)
    filter_upwards [ae_comp_of_map_absolutelyContinuous
      (hφ₁_diff.continuousOn.aemeasurable measurableSet_Ioo) hac₁ hslice]
      with ρ ⟨γ, hγ, hγ_ae, hdeg⟩
    have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
    refine ⟨⟨fun u ↦ (α : ℂ) * γ u, continuous_const.mul γ.continuous⟩,
      fun u ↦ mul_ne_zero hαc (hγ u), ?_,
      (circleDegree_circleRadialProj_const_mul hαc γ hγ).trans hdeg⟩
    filter_upwards [hγ_ae] with τ hτ
    dsimp only [φ₁] at hτ
    simpa only [ContinuousMap.coe_mk, ofReal_mul, mul_assoc] using congrArg ((α : ℂ) * ·) hτ

/-- Non-vacuity witness: for every `n : ℕ` (`0 < n`) and `0 < r₁ < r₂`, `z ↦ z ^ n` belongs to
`degreeJSobolevAnnulusClass (n : ℤ) r₁ r₂ (r₁ ^ n) (r₂ ^ n)`. -/
theorem pow_mem_degreeJSobolevAnnulusClass {n : ℕ} (hn : 0 < n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (fun z : ℂ ↦ z ^ n) ∈ degreeJSobolevAnnulusClass (n : ℤ) r₁ r₂ (r₁ ^ n) (r₂ ^ n) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  refine mem_degreeJSobolevAnnulusClass_of_contDiffOn hr₁ hr (pow_pos hr₁ n)
    (pow_lt_pow_left₀ hr hr₁.le hn.ne') (continuous_pow n).continuousOn
    (((contDiff_id (𝕜 := ℂ)).pow n).restrict_scalars ℝ).contDiffOn
    ⟨n * r₂ ^ (n - 1), fun z hz ↦ ?_⟩ (fun z hz ↦ ?_)
    (fun z hz ↦ by rw [mem_sphere_zero_iff_norm] at hz; simp [hz])
    (fun z hz ↦ by rw [mem_sphere_zero_iff_norm] at hz; simp [hz]) ?_
  · have hd := ((hasDerivAt_pow n z).hasFDerivAt.restrictScalars ℝ)
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr₂.le _)) fun v ↦ ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, norm_mul, norm_natCast, norm_pow]
    rw [mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (mem_openAnnulus.mp hz).2.le _) (Nat.cast_nonneg n))
      (norm_nonneg v)
  · rw [mem_openAnnulus] at hz; rw [mem_closedAnnulus, norm_pow]
    exact ⟨pow_le_pow_left₀ hr₁.le hz.1.le n, pow_le_pow_left₀ (norm_nonneg z) hz.2.le n⟩
  · have hc_ne : (((r₁ + r₂) / 2 : ℝ) ^ n : ℂ) ≠ 0 :=
      pow_ne_zero n (ofReal_ne_zero.mpr (by linarith))
    convert circleDegree_circleRadialProj_zpow (n : ℤ) hc_ne using 2
    ext u; simp [mul_pow]

end Papers.arxiv_2405_08902

end
