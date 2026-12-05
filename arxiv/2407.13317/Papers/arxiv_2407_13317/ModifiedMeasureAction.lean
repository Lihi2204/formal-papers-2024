module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Order.Disjointed
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Non-Riemannian 4-Form Volume Density and Modified Measure Action

Formalization of the Modified Measure Theory (MMT) non-Riemannian 4-form volume action
`S = ∫_M ((-1/κ) R + L_m) Φ(A) d⁴x`, Stokes-based shift invariance `L_m ↦ L_m + C`,
gauge-potential Euler-Lagrange constancy of `f`, and the global equivalence with the scalar
density ratio `χ(x) = Φ(A)(x) / √|g(x)|` from Section 6 (`\label{sec:mmt}`, Eqs. `(6.1)`–`(6.2)`)
of Isidro, Paganini, and Pesci, *Gravitation as a Statistical Theory on the Light Cone*
(`arXiv:2407.13317v1`), under standard Lean axioms.

## Main declarations

* `phiCoordinateDensity`, `extDeriv_eq_sum_succAbove`, `extDeriv_eq_phiCoordinateDensity`
* `mmtFormAction`, `mmtFormGaugeVariation`, `mmtFormGaugeVariation_add_const_eq`,
  `mmtFormAction_sub_eq_gaugeVariation`
* `mfderiv_eq_zero_of_forall_integralTopForm_smul_mextDeriv_eq_zero`,
  `eq_const_of_forall_integralTopForm_smul_mextDeriv_eq_zero`
* `modifiedMeasureRatio`, `signedInChartAt_eq_chartVolumeDensity_mul_modifiedMeasureRatio`,
  `continuous_modifiedMeasureRatio`, `integralTopForm_smul_eq_integral_modifiedMeasureRatio`,
  `mmtFormAction_eq_integral_modifiedMeasureRatio`

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`, Section 6 `\label{sec:mmt}`):
  - Eqs. `(6.1)`–`(6.2)`, plus `main.tex` L470 (`χ = Φ(A) / √|g|`) and
    Eq. `(6.7)` RHS (`\eqref{eq:mmtaction}`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Coordinate Dual Field-Strength Density `Φ(A)` (Eq. `(6.2)`) -/

section NonRiemannianVolumeForm

/-- The antisymmetrized coordinate volume density
`Φ(A)(x) = (1 / 6) ∑_{σ ∈ S₄} sgn(σ) ∂_{b_{σ(0)}} A_{b_{σ(1)} b_{σ(2)} b_{σ(3)}}(x)`
of a 3-form potential `A` in a four-dimensional basis `b` (Eq. `(6.2)`). -/
def phiCoordinateDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 4) ℝ E) (A : E → E [⋀^Fin 3]→L[ℝ] ℝ) (x : E) : ℝ :=
  (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
    fderiv ℝ (fun y ↦ A y (fun i : Fin 3 ↦ b (σ i.succ))) x (b (σ 0))

theorem phiCoordinateDensity_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 4) ℝ E) (A : E → E [⋀^Fin 3]→L[ℝ] ℝ) (x : E) :
    phiCoordinateDensity b A x =
      (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        fderiv ℝ (fun y ↦ A y (fun i : Fin 3 ↦ b (σ i.succ))) x (b (σ 0)) := by rfl

/-- Alternating signed-sum formula for `(dA)(b_0, b_1, b_2, b_3)` along `i.succAbove`. -/
theorem extDeriv_eq_sum_succAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 4) ℝ E) {A : E → E [⋀^Fin 3]→L[ℝ] ℝ} {x : E}
    (hA : DifferentiableAt ℝ A x) :
    extDeriv A x b = ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) *
      fderiv ℝ (fun y ↦ A y (b ∘ i.succAbove)) x (b i) := by
  rw [extDeriv_apply hA b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrem : i.removeNth b = b ∘ i.succAbove := rfl
  rw [hrem, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **Coordinate identity `dA = Φ(A) d⁴x` (Eq. `(6.2)`)**: on a 4D normed space with basis `b`,
evaluating the exterior derivative `extDeriv A x` on `b` equals `phiCoordinateDensity b A x`. -/
theorem extDeriv_eq_phiCoordinateDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 4) ℝ E) {A : E → E [⋀^Fin 3]→L[ℝ] ℝ} {x : E}
    (hA : DifferentiableAt ℝ A x) :
    extDeriv A x b = phiCoordinateDensity b A x := by
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ A x) b = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum,
    phiCoordinateDensity_def, show ((3 : ℕ).factorial : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let ev : (E [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ E ℝ (fun i : Fin 3 ↦ b (σ i.succ))
  have hfd : fderiv ℝ (fun y ↦ A y (fun i : Fin 3 ↦ b (σ i.succ))) x = ev.comp (fderiv ℝ A x) :=
    (ev.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, Units.smul_def, zsmul_eq_mul]
  rfl

/-! ### 2. Intrinsic 4-Form Action, Shift Invariance & `δA` Euler-Lagrange Lemma -/

section ManifoldMMT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **intrinsic Modified Measure Theory (MMT) action** on an oriented 4-manifold `(M, o)`
with 3-form gauge potential `A`, gravitational coupling `κ`, scalar curvature `R_scal`, and
matter Lagrangian `Lm`: `S = ∫_M ((-1 / κ) R + L_m) dA` (Eq. `(6.1)` `\label{ActionwithPhi}`). -/
def mmtFormAction (o : TauCeti.Manifold.Orientation I M (Fin 4)) (κ : ℝ) (R_scal Lm : M → ℝ)
    (A : RoughForm I M ℝ 3) : ℝ :=
  TauCeti.integralTopForm o (fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv A x)

theorem mmtFormAction_def (o : TauCeti.Manifold.Orientation I M (Fin 4)) (κ : ℝ)
    (R_scal Lm : M → ℝ) (A : RoughForm I M ℝ 3) :
    mmtFormAction o κ R_scal Lm A =
      TauCeti.integralTopForm o
        (fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv A x) := by rfl

/-- The first variation of `mmtFormAction` along a 3-form gauge perturbation `δA`. -/
def mmtFormGaugeVariation (o : TauCeti.Manifold.Orientation I M (Fin 4)) (κ : ℝ)
    (R_scal Lm : M → ℝ) (δA : RoughForm I M ℝ 3) : ℝ :=
  TauCeti.integralTopForm o (fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv δA x)

theorem mmtFormGaugeVariation_def (o : TauCeti.Manifold.Orientation I M (Fin 4)) (κ : ℝ)
    (R_scal Lm : M → ℝ) (δA : RoughForm I M ℝ 3) :
    mmtFormGaugeVariation o κ R_scal Lm δA =
      TauCeti.integralTopForm o
        (fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv δA x) := by rfl

omit [FiniteDimensional ℝ E] in
private theorem isCompact_tsupport_fun_smul {k : ℕ} (f : M → ℝ) (φ : RoughForm I M ℝ k)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x ↦ f x • φ x : RoughForm I M ℝ k)) :=
  hc.of_isClosed_subset (isClosed_tsupport _)
    (_root_.tsupport_smul_subset_right f (show M → E [⋀^Fin k]→L[ℝ] ℝ from φ))

/-- **Shift invariance of the MMT gauge variation under `L_m ↦ L_m + C`**: on a boundaryless
smooth 4-manifold, adding any constant `C` to `L_m` leaves the `δA`-variation unchanged for
every compactly supported `C¹` 3-form `δA`, since `∫_M d(δA) = 0` by Stokes' theorem. -/
theorem mmtFormGaugeVariation_add_const_eq [BoundarylessManifold I M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (κ C : ℝ) {R_scal Lm : M → ℝ} (hR : Continuous R_scal) (hLm : Continuous Lm)
    {δA : RoughForm I M ℝ 3} (hδA : IsSmoothForm I 1 δA)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA)) :
    mmtFormGaugeVariation o κ R_scal (fun x ↦ Lm x + C) δA =
      mmtFormGaugeVariation o κ R_scal Lm δA := by
  have hd : IsSmoothForm I 0 (TauCeti.mextDeriv δA) := hδA.continuous_mextDeriv
  have hcd := δA.isCompact_tsupport_mextDeriv hc
  have hL : ContMDiff I 𝓘(ℝ, ℝ) 0 (fun x ↦ (-1 / κ) * R_scal x + Lm x) :=
    contMDiff_zero_iff.2 ((continuous_const.mul hR).add hLm)
  let φ₁ : RoughForm I M ℝ 4 := fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv δA x
  let φ₂ : RoughForm I M ℝ 4 := C • TauCeti.mextDeriv δA
  have hsplit : (fun x ↦ ((-1 / κ) * R_scal x + (Lm x + C)) • TauCeti.mextDeriv δA x :
      RoughForm I M ℝ 4) = φ₁ + φ₂ := by
    ext x v
    simp only [φ₁, φ₂, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  rw [mmtFormGaugeVariation_def, mmtFormGaugeVariation_def, hsplit,
    TauCeti.integralTopForm_add o (hd.fun_smul hL) (hd.smul C)
      (isCompact_tsupport_fun_smul (I := I) _ _ hcd)
      (isCompact_tsupport_fun_smul (I := I) (fun _ ↦ C) _ hcd),
    TauCeti.integralTopForm_smul, TauCeti.integralTopForm_mextDeriv_eq_zero o hδA hc,
    mul_zero, add_zero]

/-- For compactly supported `C¹` 3-form potentials `A` and `δA`, the exact action difference
`S[A + δA] - S[A]` equals `mmtFormGaugeVariation o κ R_scal Lm δA`. -/
theorem mmtFormAction_sub_eq_gaugeVariation [IsManifold I ∞ M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (κ : ℝ) {R_scal Lm : M → ℝ}
    (hR : Continuous R_scal) (hLm : Continuous Lm) {A δA : RoughForm I M ℝ 3}
    (hA : IsSmoothForm I 1 A) (hδA : IsSmoothForm I 1 δA)
    (hcA : IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) A))
    (hcδA : IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA)) :
    mmtFormAction o κ R_scal Lm (A + δA) - mmtFormAction o κ R_scal Lm A =
      mmtFormGaugeVariation o κ R_scal Lm δA := by
  have hL : ContMDiff I 𝓘(ℝ, ℝ) 0 (fun x ↦ (-1 / κ) * R_scal x + Lm x) :=
    contMDiff_zero_iff.2 ((continuous_const.mul hR).add hLm)
  have hd_add : TauCeti.mextDeriv (A + δA) = TauCeti.mextDeriv A + TauCeti.mextDeriv δA :=
    funext fun x ↦ TauCeti.mextDeriv_add
      ((hA.contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero)
      ((hδA.contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero)
  let ψ₁ : RoughForm I M ℝ 4 := fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv A x
  let ψ₂ : RoughForm I M ℝ 4 := fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv δA x
  have hsum : (fun x ↦ ((-1 / κ) * R_scal x + Lm x) • TauCeti.mextDeriv (A + δA) x :
      RoughForm I M ℝ 4) = ψ₁ + ψ₂ := by
    rw [hd_add]; ext x v
    simp only [ψ₁, ψ₂, Pi.add_apply, ContinuousAlternatingMap.add_apply, smul_add]
  have hc₁ := isCompact_tsupport_fun_smul (I := I) (fun x ↦ (-1 / κ) * R_scal x + Lm x) _
    (A.isCompact_tsupport_mextDeriv hcA)
  have hc₂ := isCompact_tsupport_fun_smul (I := I) (fun x ↦ (-1 / κ) * R_scal x + Lm x) _
    (δA.isCompact_tsupport_mextDeriv hcδA)
  rw [mmtFormAction_def, mmtFormAction_def, mmtFormGaugeVariation_def, hsum,
    TauCeti.integralTopForm_add o (hA.continuous_mextDeriv.fun_smul hL)
      (hδA.continuous_mextDeriv.fun_smul hL) hc₁ hc₂]; ring

private def basisComplement3Form (b : Module.Basis (Fin 4) ℝ E) (i : Fin 4) :
    E [⋀^Fin 3]→L[ℝ] ℝ :=
  let L : Fin 3 → E →L[ℝ] ℝ := fun m ↦ (b.coord (i.succAbove m)).toContinuousLinearMap
  let η₁ : E [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (L 2)
  let η₂ : E [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.alternatizeUncurryFin ((L 1).smulRight η₁)
  ContinuousAlternatingMap.alternatizeUncurryFin ((L 0).smulRight η₂)

private lemma basisComplement3Form_removeNth (b : Module.Basis (Fin 4) ℝ E) (i j : Fin 4) :
    basisComplement3Form b i (j.removeNth b) = if j = i then 1 else 0 := by
  dsimp only [basisComplement3Form]
  fin_cases i <;> fin_cases j <;>
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.removeNth, Fin.succAbove, Fin.tail, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]

private lemma wedge_one_three_apply_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (α : V [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 4 → V) :
    ((ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) L).pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α)
        (v ∘ Fin.cast (show 1 + 3 = 4 from rfl)) =
      ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) * (L (v j) * α (j.removeNth v)) := by
  have h1 : ((ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) L).pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α)
        (v ∘ Fin.cast (show 1 + 3 = 4 from rfl)) =
      ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight α) v := by
    rw [ContinuousAlternatingMap.pairedWedge_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum,
      smul_eq_mul, smul_eq_mul]
    congr 1; · norm_num [Nat.factorial]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsucc : ∀ j : Fin 3, (Fin.natAdd 1 j : Fin (1 + 3)) = j.succ :=
      fun j ↦ Fin.ext (Nat.add_comm 1 _)
    simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Fin.castAdd, hsucc]
  rw [h1, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [zsmul_eq_mul]

/-- **Differential-form variation lemma (`δA` Euler-Lagrange vanishing of `df`)**: on a
boundaryless smooth 4-manifold, if `f : M → ℝ` is `C¹` and `∫_M f • d(δA) = 0` for all
compactly supported smooth 3-forms `δA`, then `mfderiv I 𝓘(ℝ, ℝ) f = 0` everywhere on `M`. -/
theorem mfderiv_eq_zero_of_forall_integralTopForm_smul_mextDeriv_eq_zero
    [BoundarylessManifold I M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hstat : ∀ δA : RoughForm I M ℝ 3, IsSmoothForm I ∞ δA →
      IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA) →
      TauCeti.integralTopForm o (fun x ↦ f x • TauCeti.mextDeriv δA x) = 0)
    (x₀ : M) : mfderiv I 𝓘(ℝ, ℝ) f x₀ = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  obtain ⟨l, hl⟩ := o.exists_lift
  let b : Module.Basis (Fin 4) ℝ E := Module.finBasisOfFinrankEq ℝ E o.card_eq.symm
  by_contra hne
  let g_coord : E → ℝ := f ∘ (extChartAt I x₀).symm
  let W : Set E := interior (extChartAt I x₀).target
  have hx₀s : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hz₀t : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hz₀W : extChartAt I x₀ x₀ ∈ W :=
    (I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint
  have hg_contDiff : ContDiffOn ℝ 1 g_coord W :=
    (contMDiffOn_iff_contDiffOn.1 ((hf.contMDiffOn (s := univ)).comp
      (contMDiffOn_extChartAt_symm (n := 1) x₀) (mapsTo_univ _ _))).mono interior_subset
  have hg_fderiv_ne : fderiv ℝ g_coord (extChartAt I x₀ x₀) ≠ 0 := fun hzero ↦ hne <| by
    have hfeq : f =ᶠ[𝓝 x₀] g_coord ∘ extChartAt I x₀ := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with y hy
      exact (congrArg f ((extChartAt I x₀).left_inv hy)).symm
    have hgd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g_coord (extChartAt I x₀ x₀) :=
      ((hg_contDiff.contDiffAt (isOpen_interior.mem_nhds hz₀W)).differentiableAt
        one_ne_zero).mdifferentiableAt
    have hzero_mf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g_coord (extChartAt I x₀ x₀) = 0 := by
      rw [mfderiv_eq_fderiv, hzero]; ext u; rfl
    rw [Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) hfeq,
      mfderiv_comp x₀ hgd (mdifferentiableAt_extChartAt (mem_chart_source H x₀)), hzero_mf]
    ext v; rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 4, fderiv ℝ g_coord (extChartAt I x₀ x₀) (b i) ≠ 0 := by
    by_contra hall; push Not at hall; apply hg_fderiv_ne
    ext v; rw [← b.sum_repr v, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hall i, smul_zero]
  let d_val : ℝ := fderiv ℝ g_coord (extChartAt I x₀ x₀) (b i₀)
  let sgn_orient : ℝ := (Orientation.signBasis l.modelOrientation b : ℝ) *
    (l.signAt x₀ x₀ : ℝ) * (-1 : ℝ) ^ (i₀ : ℕ) * (if 0 < d_val then 1 else -1)
  have hd_pos : 0 < (if 0 < d_val then (1 : ℝ) else -1) * d_val := by
    split_ifs with hp; · simpa using hp
    have : d_val < 0 := lt_of_le_of_ne (not_lt.1 hp) hi₀; linarith
  have hd_cont : ContinuousOn (fun z ↦ (if 0 < d_val then (1 : ℝ) else -1) *
      fderiv ℝ g_coord z (b i₀)) W :=
    continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℝ (b i₀)).continuous.comp_continuousOn
      (hg_contDiff.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl))
  let U_tgt : Set E := W ∩
    {z | 0 < (if 0 < d_val then (1 : ℝ) else -1) * fderiv ℝ g_coord z (b i₀)}
  have hU_nhds : ((chartAt H x₀).source ∩ (l.signAt x₀) ⁻¹' {l.signAt x₀ x₀}) ∩
      ((chartAt H x₀).source ∩ extChartAt I x₀ ⁻¹' U_tgt) ∈ 𝓝 x₀ :=
    Filter.inter_mem
      (((l.continuousOn_signAt x₀).isOpen_inter_preimage (chartAt H x₀).open_source
        (isOpen_discrete _)).mem_nhds ⟨mem_chart_source H x₀, rfl⟩)
      ((isOpen_extChartAt_preimage x₀ (hd_cont.isOpen_inter_preimage isOpen_interior
        isOpen_Ioi)).mem_nhds ⟨mem_chart_source H x₀, hz₀W, hd_pos⟩)
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hU_nhds
  let α_const : E → E [⋀^Fin 3]→L[ℝ] ℝ := fun _ ↦ sgn_orient • basisComplement3Form b i₀
  let δA : RoughForm I M ℝ 3 :=
    fun y ↦ χ y • TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I x₀) α_const y
  have hδA_smooth : IsSmoothForm I ∞ δA :=
    TauCeti.isSmoothForm_smul_mpullback_extChartAt isOpen_univ contDiff_const.contDiffOn
      χ.contMDiff fun y hy ↦ ⟨(hχU hy).1.1, mem_univ _⟩
  have hδA_supp_sub : _root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA ⊆ tsupport (χ : M → ℝ) :=
    _root_.tsupport_smul_subset_left (χ : M → ℝ)
      (show M → E [⋀^Fin 3]→L[ℝ] ℝ from TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I x₀) α_const)
  have hδA_compact : IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA) :=
    χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hδA_supp_sub
  let fδA : RoughForm I M ℝ 3 := fun w ↦ f w • δA w
  let Ψ₂ : RoughForm I M ℝ 4 := (-1 : ℝ) • (fun w ↦ f w • TauCeti.mextDeriv δA w)
  let Ψ : RoughForm I M ℝ 4 := TauCeti.mextDeriv fδA + Ψ₂
  have hfδA_smooth : IsSmoothForm I 1 fδA := (hδA_smooth.of_le (by simp)).fun_smul hf
  have hfδA_compact := isCompact_tsupport_fun_smul (I := I) f δA hδA_compact
  have hΨ₂_smooth : IsSmoothForm I 0 Ψ₂ :=
    ((hδA_smooth.of_le (by simp)).continuous_mextDeriv.fun_smul (hf.of_le (by simp))).smul (-1)
  have hΨ_smooth : IsSmoothForm I 0 Ψ := hfδA_smooth.continuous_mextDeriv.add hΨ₂_smooth
  have hΨ_eq_wedge : ∀ (y : M) (v : Fin 4 → TangentSpace I y),
      Ψ y v = (TauCeti.mextDeriv (RoughForm.ofFunction I f)).wedge δA y
        (v ∘ Fin.cast (show 0 + 1 + 3 = 4 by omega)) := fun y v ↦ by
    have h1 := TauCeti.mextDeriv_fun_smul (hf.mdifferentiable one_ne_zero y)
      ((hδA_smooth.of_le (m := 1) (by simp)).contMDiff.mdifferentiable one_ne_zero y) v
    simp only [Ψ, Ψ₂, fδA, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, h1]; ring
  have hΨ_supp : _root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) Ψ ⊆ tsupport (χ : M → ℝ) := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport (χ : M → ℝ))
    by_contra hnot
    have hzero : δA y = 0 := image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ)
      fun h ↦ hnot (hδA_supp_sub h)
    apply Function.mem_support.mp hy; ext v; change Ψ y v = 0
    rw [hΨ_eq_wedge, RoughForm.wedge_apply]; simp [hzero]
  have hΨ_compact : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) Ψ) :=
    χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hΨ_supp
  have hint_Ψ_zero : TauCeti.integralTopForm o Ψ = 0 := by
    have hc1 := fδA.isCompact_tsupport_mextDeriv hfδA_compact
    have hc2 := isCompact_tsupport_fun_smul (I := I) (fun _ ↦ (-1 : ℝ)) _
      (isCompact_tsupport_fun_smul (I := I) f _ (δA.isCompact_tsupport_mextDeriv hδA_compact))
    rw [TauCeti.integralTopForm_add o hfδA_smooth.continuous_mextDeriv hΨ₂_smooth hc1 hc2,
      TauCeti.integralTopForm_mextDeriv_eq_zero o hfδA_smooth hfδA_compact,
      TauCeti.integralTopForm_smul, hstat δA hδA_smooth hδA_compact, mul_zero, add_zero]
  have hi_Ψ : IntegrableTopForm Ψ := hΨ_smooth.integrableTopForm hΨ_compact b
  let u₀ : Fin 1 → Set M := fun _ ↦ (extChartAt I x₀).source
  have hcover_Ψ : _root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) Ψ ⊆ ⋃ i : Fin 1, u₀ i := by
    intro y hy
    refine mem_iUnion.2 ⟨0, ?_⟩
    change y ∈ (extChartAt I x₀).source
    rw [extChartAt_source]
    exact (hχU (hΨ_supp hy)).1.1
  have hint_eq := TauCeti.integralTopForm_eq_sum_disjointed_chart_integrals l Ψ hi_Ψ b
    (fun _ : Fin 1 ↦ x₀) u₀ (fun _ ↦ isOpen_extChartAt_source x₀) (fun _ ↦ Subset.rfl) hcover_Ψ
  rw [hl, Fin.sum_univ_one, ← bot_eq_zero, disjointed_bot, bot_eq_zero,
    show u₀ 0 = (extChartAt I x₀).source from rfl, (extChartAt I x₀).image_source_eq_target,
    ← integral_const_mul] at hint_eq
  let g_int : E → ℝ := fun z ↦ (Orientation.signBasis l.modelOrientation b : ℝ) *
    Ψ.signedInChartAt b x₀ (fun w ↦ l.signAt x₀ w) z
  have hg_val : ∀ z ∈ (extChartAt I x₀).target,
      g_int z = χ ((extChartAt I x₀).symm z) *
        ((if 0 < d_val then (1 : ℝ) else -1) * fderiv ℝ g_coord z (b i₀)) := by
    intro z hz
    let y := (extChartAt I x₀).symm z
    have hy_src : y ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
    have hzy : z = extChartAt I x₀ y := ((extChartAt I x₀).right_inv hz).symm
    change (Orientation.signBasis l.modelOrientation b : ℝ) *
      Ψ.signedInChartAt b x₀ (fun w ↦ l.signAt x₀ w) z = _
    rw [hzy, Ψ.signedInChartAt_apply_of_mem_source b x₀ (fun w ↦ l.signAt x₀ w) hy_src, ← hzy]
    by_cases hy_supp : y ∈ tsupport (χ : M → ℝ)
    · have hz_U : z ∈ U_tgt := by
        have hmem := (hχU hy_supp).2.2; rwa [mem_preimage, ← hzy] at hmem
      have hΨ_in : Ψ.inChartAt x₀ z b =
          χ y * sgn_orient * (-1 : ℝ) ^ (i₀ : ℕ) * fderiv ℝ g_coord z (b i₀) := by
        let W_form : RoughForm I M ℝ (1 + 3) :=
          (TauCeti.mextDeriv (RoughForm.ofFunction I f)).wedge δA
        have hΨW : Ψ.inChartAt x₀ z b = W_form.inChartAt x₀ z (b ∘ Fin.cast (by omega)) := by
          rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]; exact hΨ_eq_wedge y _
        have hdf_in : (TauCeti.mextDeriv (RoughForm.ofFunction I f)).inChartAt x₀ z =
            ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ g_coord z) := by
          rw [(TauCeti.isSmoothForm_ofFunction_iff.2 hf).inChartAt_mextDeriv_eq_extDeriv x₀ hz_U.1,
            RoughForm.inChartAt_ofFunction]; exact extDeriv_constOfIsEmpty g_coord z
        have hδA_in : δA.inChartAt x₀ z = χ y • (sgn_orient • basisComplement3Form b i₀) := by
          rw [RoughForm.inChartAt_fun_smul, RoughForm.inChartAt_mpullback_extChartAt α_const x₀ hz]
        rw [hΨW]; dsimp only [W_form]
        rw [RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith (ContinuousLinearMap.mul ℝ ℝ),
          hdf_in, hδA_in, show (b ∘ Fin.cast (show 1 + 3 = 4 from rfl)) =
            (b : Fin 4 → E) ∘ Fin.cast (show 1 + 3 = 4 from rfl) from rfl,
          wedge_one_three_apply_basis]
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, basisComplement3Form_removeNth,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      rw [hΨ_in, (hχU hy_supp).1.2]; dsimp only [sgn_orient]
      have h1 : (Orientation.signBasis l.modelOrientation b : ℝ) *
          (Orientation.signBasis l.modelOrientation b : ℝ) = 1 := by
        exact_mod_cast Int.isUnit_mul_self (Orientation.signBasis l.modelOrientation b).isUnit
      have h2 : (l.signAt x₀ x₀ : ℝ) * (l.signAt x₀ x₀ : ℝ) = 1 := by
        exact_mod_cast Int.isUnit_mul_self (l.signAt x₀ x₀).isUnit
      have h3 : (-1 : ℝ) ^ (i₀ : ℕ) * (-1 : ℝ) ^ (i₀ : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination
        (χ y * (if 0 < d_val then 1 else -1) * fderiv ℝ g_coord z (b i₀)) *
          ((l.signAt x₀ x₀ : ℝ) ^ 2 * ((-1 : ℝ) ^ (i₀ : ℕ)) ^ 2 * h1 +
            ((-1 : ℝ) ^ (i₀ : ℕ)) ^ 2 * h2 + h3)
    · have hΨ0 : Ψ ((extChartAt I x₀).symm z) = 0 :=
        image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ)
          fun hyΨ ↦ hy_supp (hΨ_supp hyΨ)
      have hΨ_in0 : (Ψ.inChartAt x₀ z) b = 0 := by rw [RoughForm.inChartAt_apply, hΨ0]; rfl
      rw [hΨ_in0, image_eq_zero_of_notMem_tsupport hy_supp]; simp
  have hg_nn : ∀ z, 0 ≤ g_int z := fun z ↦ by
    by_cases hz : z ∈ (extChartAt I x₀).target
    · rw [hg_val z hz]
      by_cases hy_supp : (extChartAt I x₀).symm z ∈ tsupport (χ : M → ℝ)
      · have hmem := (hχU hy_supp).2.2
        rw [mem_preimage, (extChartAt I x₀).right_inv hz] at hmem
        exact mul_nonneg χ.nonneg hmem.2.le
      · rw [image_eq_zero_of_notMem_tsupport hy_supp, zero_mul]
    · dsimp only [g_int]; rw [RoughForm.signedInChartAt_apply, dite_eq_right hz, mul_zero]
  have hσ_cont : Continuous (fun w : {w : M // w ∈ (extChartAt I x₀).source} ↦ l.signAt x₀ w) :=
    continuousOn_iff_continuous_domRestrict.mp
      (by simpa only [extChartAt_source] using l.continuousOn_signAt x₀)
  have hg_int_integrable : Integrable g_int b.addHaar :=
    ((Ψ.integrable_signedInChartAt_iff_unsigned b x₀ _ hσ_cont b.addHaar).mpr
      (((integrableTopForm_iff Ψ).mp hi_Ψ).2.2 b x₀)).const_mul _
  have hg_int_cont : ContinuousOn g_int (extChartAt I x₀).target :=
    continuousOn_const.mul
      (Ψ.continuousOn_signedInChartAt b x₀ _ hσ_cont (hΨ_smooth.continuousOn_inChartAt x₀))
  have hg_pos_z₀ : 0 < g_int (extChartAt I x₀ x₀) := by
    rw [hg_val _ hz₀t, (extChartAt I x₀).left_inv hx₀s, χ.eq_one, one_mul]; exact hd_pos
  have hint_pos : 0 < ∫ z in (extChartAt I x₀).target, g_int z ∂b.addHaar :=
    TauCeti.setIntegral_pos_of_nonneg_of_pos_at_extChartAt_target (μ := b.addHaar) x₀
      hg_nn hg_int_integrable.integrableOn hg_int_cont hz₀t hg_pos_z₀
  linarith [hint_Ψ_zero, hint_eq, hint_pos]

/-- **Constancy from 3-form gauge stationarity (`δA` Euler-Lagrange theorem)**: on a connected
boundaryless smooth 4-manifold, if `f : M → ℝ` is `C¹` and `∫_M f • d(δA) = 0` for all
compactly supported smooth 3-forms `δA`, then `f` is constant on `M`. -/
theorem eq_const_of_forall_integralTopForm_smul_mextDeriv_eq_zero
    [BoundarylessManifold I M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M] (o : TauCeti.Manifold.Orientation I M (Fin 4)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hstat : ∀ δA : RoughForm I M ℝ 3, IsSmoothForm I ∞ δA →
      IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA) →
      TauCeti.integralTopForm o (fun x ↦ f x • TauCeti.mextDeriv δA x) = 0)
    (x y : M) : f x = f y :=
  (hf.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero
    (mfderiv_eq_zero_of_forall_integralTopForm_smul_mextDeriv_eq_zero o hf hstat) x y

/-! ### 3. Scalar Density Ratio `χ = Φ(A) / √|g|` and Volume-Density Bridge -/

/-- The **intrinsic scalar density ratio** `χ(x) = Φ(A)(x) / √|g(x)|` of a 4-form `η`
(in particular `η = dA`) relative to a nondegenerate pseudo-Riemannian metric `g` and
manifold orientation `o`. -/
def modifiedMeasureRatio [IsManifold I ∞ M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (η : RoughForm I M ℝ 4) (x : M) : ℝ :=
  let b : Module.Basis (Fin 4) ℝ E := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  (Orientation.signBasis (o.orientationAt x) b : ℝ) * η x b / g.chartVolumeDensity x x

theorem modifiedMeasureRatio_def [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (η : RoughForm I M ℝ 4) (x : M) :
    modifiedMeasureRatio g o η x =
      (Orientation.signBasis (o.orientationAt x)
        (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm) :
          Module.Basis (Fin 4) ℝ E) : ℝ) *
        η x (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm) :
          Module.Basis (Fin 4) ℝ E) /
        g.chartVolumeDensity x x := by rfl

/-- In any chart `α` containing `x`, the signed coordinate top-form coefficient of `η` equals
`g.chartVolumeDensity α x * modifiedMeasureRatio g o η x` (`Φ(A) = χ(x) √|g|`). -/
theorem signedInChartAt_eq_chartVolumeDensity_mul_modifiedMeasureRatio [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (l : TauCeti.Manifold.OrientationLift I M (Fin 4)) (η : RoughForm I M ℝ 4) (α : M)
    {x : M} (hx : x ∈ (extChartAt I α).source) :
    let o := TauCeti.Manifold.Orientation.mk l
    let b : Module.Basis (Fin 4) ℝ E :=
      Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
    (Orientation.signBasis l.modelOrientation b : ℝ) *
      η.signedInChartAt b α (fun z ↦ l.signAt α z) (extChartAt I α x) =
      g.chartVolumeDensity α x * modifiedMeasureRatio g o η x := by
  intro o b
  have hαc : x ∈ (chartAt H α).source := by rwa [extChartAt_source] at hx
  have hxxc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hαb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hαc
  have hxxb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxxc
  let D := fderivWithin ℝ (extChartAt I x ∘ (extChartAt I α).symm) (range I) (extChartAt I α x)
  have hD_pos : 0 < (l.signAt α x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det := by
    rw [l.signAt_of_mem hαc, l.signAt_of_mem hxxc]
    exact l.compatible α x x hαc hxxc
  have hsign_abs : |(l.signAt α x : ℝ) * (l.signAt x x : ℝ)| = 1 := by
    rw [abs_mul]
    have h1 : |(l.signAt α x : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (l.signAt α x) with h | h <;> rw [h] <;> norm_num
    have h2 : |(l.signAt x x : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (l.signAt x x) with h | h <;> rw [h] <;> norm_num
    rw [h1, h2, mul_one]
  have hD_abs : (l.signAt α x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det =
      |(tangentCoordChange I α x x).det| := by
    have htcc : D = tangentCoordChange I α x x := by simp [D]
    have habs := abs_of_pos hD_pos
    rw [abs_mul, hsign_abs, one_mul, htcc] at habs
    exact habs.symm
  have hcoef := η.inChartAt_apply_basis_eq_det_mul b ((extChartAt I α).map_source hx)
    (x := x) (by rw [(extChartAt I α).left_inv hx]; exact mem_extChartAt_source x)
  rw [(extChartAt I α).left_inv hx, η.inChartAt_extChartAt_self x] at hcoef
  have horient : (Orientation.signBasis (o.orientationAt x) b : ℝ) =
      (Orientation.signBasis l.modelOrientation b : ℝ) * (l.signAt x x : ℝ) := by
    change (Orientation.signBasis ((TauCeti.Manifold.Orientation.mk l).orientationAt x) b : ℝ) = _
    rw [TauCeti.Manifold.Orientation.orientationAt_mk, l.signBasis_orientationAt b x,
      Units.val_mul, Int.cast_mul]
  have hsq : (l.signAt x x : ℝ) * (l.signAt x x : ℝ) = 1 := by
    exact_mod_cast Int.isUnit_mul_self (l.signAt x x).isUnit
  have hρ_pos : g.chartVolumeDensity x x ≠ 0 := (g.chartVolumeDensity_pos x hxxb).ne'
  have hm : modifiedMeasureRatio g o η x =
      (Orientation.signBasis (o.orientationAt x) b : ℝ) * η x b / g.chartVolumeDensity x x := rfl
  rw [η.signedInChartAt_apply_of_mem_source b α (fun z ↦ l.signAt α z) hx, hcoef,
    g.chartVolumeDensity_changeChart α x hαb hxxb, hm, horient, ← hD_abs]
  change (Orientation.signBasis l.modelOrientation b : ℝ) *
      ((l.signAt α x : ℝ) * (D.toLinearMap.det * η x b)) =
    (l.signAt α x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det * g.chartVolumeDensity x x *
      ((Orientation.signBasis l.modelOrientation b : ℝ) * (l.signAt x x : ℝ) *
        η x b / g.chartVolumeDensity x x)
  rw [mul_assoc (_ * _ * _), mul_div_cancel₀ _ hρ_pos]
  linear_combination
    -((Orientation.signBasis l.modelOrientation b : ℝ) * (l.signAt α x : ℝ) * D.toLinearMap.det *
      η x b) * hsq

/-- If `η` is a continuous 4-form (`IsSmoothForm I 0 η`), then `modifiedMeasureRatio g o η` is
continuous on `M`. -/
theorem continuous_modifiedMeasureRatio [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {η : RoughForm I M ℝ 4}
    (hη : IsSmoothForm I 0 η) : Continuous (modifiedMeasureRatio g o η) := by
  obtain ⟨l, rfl⟩ := o.exists_lift
  let b : Module.Basis (Fin 4) ℝ E := Module.finBasisOfFinrankEq ℝ E
    (by simpa using (TauCeti.Manifold.Orientation.mk l).card_eq.symm)
  rw [continuous_iff_continuousAt]
  intro α
  have hopen : IsOpen (chartAt H α).source := (chartAt H α).open_source
  have hα : α ∈ (chartAt H α).source := mem_chart_source H α
  have hσ_cont : Continuous (fun z : {z : M // z ∈ (extChartAt I α).source} ↦ l.signAt α z) :=
    continuousOn_iff_continuous_domRestrict.mp
      (by simpa only [extChartAt_source] using l.continuousOn_signAt α)
  have hnum : ContinuousOn (fun x ↦ (Orientation.signBasis l.modelOrientation b : ℝ) *
      η.signedInChartAt b α (fun z ↦ l.signAt α z) (extChartAt I α x))
      (chartAt H α).source := by
    refine continuousOn_const.mul ?_
    have hext : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) α
    refine (η.continuousOn_signedInChartAt b α _ hσ_cont
      (hη.continuousOn_inChartAt α)).comp hext ?_
    intro x hx; exact (extChartAt I α).map_source (by rwa [extChartAt_source])
  have hden : ContinuousOn (g.chartVolumeDensity α) (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      (g.contMDiffOn_chartVolumeDensity α).continuousOn
  have hquot : ContinuousOn (fun x ↦ ((Orientation.signBasis l.modelOrientation b : ℝ) *
      η.signedInChartAt b α (fun z ↦ l.signAt α z) (extChartAt I α x)) /
      g.chartVolumeDensity α x) (chartAt H α).source :=
    hnum.div hden fun x hx ↦ (g.chartVolumeDensity_pos α
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).ne'
  refine (hquot.congr fun x hx ↦ ?_).continuousAt (hopen.mem_nhds hα)
  have hxs : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hρ_ne : g.chartVolumeDensity α x ≠ 0 := (g.chartVolumeDensity_pos α
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).ne'
  rw [signedInChartAt_eq_chartVolumeDensity_mul_modifiedMeasureRatio g l η α hxs,
    mul_div_cancel_left₀ _ hρ_ne]

private theorem addHaar_finBasisOfFinrankEq {k : ℕ} [MeasurableSpace E] [BorelSpace E]
    (hk : Module.finrank ℝ E = k) :
    (Module.finBasisOfFinrankEq ℝ E hk).addHaar = (Module.finBasis ℝ E).addHaar := by
  rw [Module.finBasisOfFinrankEq, Module.Basis.addHaar_eq_iff,
    Module.Basis.parallelepiped_reindex]
  exact (Module.finBasis ℝ E).addHaar_self

/-- **Global bridge between 4-form integration and `g.volume` (`∫ f η = ∫ f χ ∂g.volume`)**:
for any compactly supported continuous 4-form `η` and continuous scalar `f : M → ℝ`,
`integralTopForm o (fun x ↦ f x • η x) = ∫ x, f x * modifiedMeasureRatio g o η x ∂g.volume`. -/
theorem integralTopForm_smul_eq_integral_modifiedMeasureRatio [IsManifold I ∞ M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {η : RoughForm I M ℝ 4}
    (hη : IsSmoothForm I 0 η)
    (hcη : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) η))
    {f : M → ℝ} (hf : Continuous f) :
    TauCeti.integralTopForm o (fun x ↦ f x • η x) =
      ∫ x, f x * modifiedMeasureRatio g o η x ∂g.volume := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  let _ : BorelSpace E := extChartAtBorelSpaceE
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨l, rfl⟩ := o.exists_lift
  set o' := TauCeti.Manifold.Orientation.mk l
  have hk4 : Module.finrank ℝ E = 4 := by simpa using o'.card_eq.symm
  let b : Module.Basis (Fin 4) ℝ E := Module.finBasisOfFinrankEq ℝ E hk4
  let φ : RoughForm I M ℝ 4 := fun x ↦ f x • η x
  have hφ_smooth : IsSmoothForm I 0 φ := hη.fun_smul (contMDiff_zero_iff.2 hf)
  have hcφ : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ) :=
    isCompact_tsupport_fun_smul (I := I) f η hcη
  have hiφ : IntegrableTopForm φ := hφ_smooth.integrableTopForm hcφ b
  obtain ⟨m, α, u, _, hu, hcover⟩ := exists_finite_precompact_chart_cover (I := I) hcη
  have hcover_φ : _root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ ⊆ ⋃ i, u i :=
    (_root_.tsupport_smul_subset_right f (show M → E [⋀^Fin 4]→L[ℝ] ℝ from η)).trans hcover
  rw [TauCeti.integralTopForm_eq_sum_disjointed_chart_integrals l φ hiφ b α u
    (fun i ↦ (hu i).1) (fun i ↦ (hu i).2.1) hcover_φ, Finset.mul_sum]
  let s : Fin m → Set M := disjointed u
  have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦ by
    rw [show s i = u i \ (Finset.Iio i).sup u from disjointed_apply u i,
      Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff
      ((Finset.Iio i).measurableSet_biUnion fun j _ ↦ (hu j).1.measurableSet)
  have hs_disj : Pairwise (Function.onFun Disjoint s) := disjoint_disjointed u
  have hs_union : (⋃ i, s i) = ⋃ i, u i := iUnion_disjointed
  let F_int : M → ℝ := fun x ↦ f x * modifiedMeasureRatio g o' η x
  have hF_cont : Continuous F_int := hf.mul (continuous_modifiedMeasureRatio g o' hη)
  have hF_supp : tsupport F_int ⊆ _root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) η := by
    refine closure_minimal (fun x hx ↦
      _root_.subset_tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) η fun h0 ↦ Function.mem_support.mp hx ?_)
      (isClosed_tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) _)
    change f x * modifiedMeasureRatio g o' η x = 0
    rw [modifiedMeasureRatio_def]
    have h0'' : η x (Module.finBasisOfFinrankEq ℝ E (by simpa using o'.card_eq.symm) :
        Module.Basis (Fin 4) ℝ E) = 0 := by
      have h0' : η x = 0 := h0
      rw [h0']; rfl
    simp [h0'']
  have hF_compact : HasCompactSupport F_int :=
    hcη.of_isClosed_subset (isClosed_tsupport _) hF_supp
  have hF_int : Integrable F_int g.volume := hF_cont.integrable_of_hasCompactSupport hF_compact
  have hcompl_zero : ∀ x ∉ ⋃ i, s i, F_int x = 0 := by
    intro x hx
    rw [hs_union] at hx
    exact image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hcover (hF_supp hts))
  have hrhs : ∫ x, F_int x ∂g.volume = ∑ i : Fin m, ∫ x in s i, F_int x ∂g.volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero]
    exact integral_iUnion_fintype hs_meas hs_disj fun i ↦ hF_int.integrableOn
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi_sub_ext : s i ⊆ (extChartAt I (α i)).source :=
    (disjointed_subset u i).trans (hu i).2.1
  have hsi_sub_chart : s i ⊆ (chartAt H (α i)).source := by
    rwa [← extChartAt_source (I := I)]
  have hb_haar : b.addHaar = (Module.finBasis ℝ E).addHaar := addHaar_finBasisOfFinrankEq hk4
  rw [← integral_const_mul, hb_haar, g.setIntegral_volume_of_subset hsi_sub_chart (hs_meas i) F_int]
  change ∫ y in extChartAt I (α i) '' s i, _ ∂(Module.finBasis ℝ E).addHaar = _
  have himg_meas : MeasurableSet (extChartAt I (α i) '' s i) :=
    (hs_meas i).image_extChartAt (α i) hsi_sub_ext
  refine setIntegral_congr_fun himg_meas ?_
  rintro y ⟨x, hxs, rfl⟩
  dsimp only
  have hx_ext : x ∈ (extChartAt I (α i)).source := hsi_sub_ext hxs
  have hsymm : (extChartAt I (α i)).symm (extChartAt I (α i) x) = x :=
    (extChartAt I (α i)).left_inv hx_ext
  have hφ_chart : φ.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x) =
      f x * η.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x) := by
    rw [φ.signedInChartAt_apply_of_mem_source b (α i) (fun z ↦ l.signAt (α i) z) hx_ext,
      η.signedInChartAt_apply_of_mem_source b (α i) (fun z ↦ l.signAt (α i) z) hx_ext,
      RoughForm.inChartAt_fun_smul, hsymm]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  rw [hφ_chart, hsymm]
  have hrel := signedInChartAt_eq_chartVolumeDensity_mul_modifiedMeasureRatio g l η (α i) hx_ext
  dsimp only [F_int, smul_eq_mul]
  linear_combination f x * hrel

/-- **MMT 4-form action equals scalar modified-measure integral (`\eqref{eq:mmtaction}`)**:
for a `C¹` 3-form potential `A` whose field strength `dA` is compactly supported (in particular on
any compact 4-manifold), `mmtFormAction o κ R_scal Lm A` equals
`∫_M ((-1 / κ) R + L_m) χ(x) ∂g.volume` with `χ = modifiedMeasureRatio g o (mextDeriv A)`. -/
theorem mmtFormAction_eq_integral_modifiedMeasureRatio [IsManifold I ∞ M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (κ : ℝ) {R_scal Lm : M → ℝ}
    (hR : Continuous R_scal) (hLm : Continuous Lm) {A : RoughForm I M ℝ 3}
    (hA : IsSmoothForm I 1 A)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) (TauCeti.mextDeriv A))) :
    mmtFormAction o κ R_scal Lm A =
      ∫ x, ((-1 / κ) * R_scal x + Lm x) *
        modifiedMeasureRatio g o (TauCeti.mextDeriv A) x ∂g.volume :=
  integralTopForm_smul_eq_integral_modifiedMeasureRatio g o hA.continuous_mextDeriv hc
    ((continuous_const.mul hR).add hLm)

end ManifoldMMT

end NonRiemannianVolumeForm

end Papers.arxiv_2407_13317
end
