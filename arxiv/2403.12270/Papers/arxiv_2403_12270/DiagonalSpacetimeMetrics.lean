module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.HyperbolicLaplacianIBP
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# General 4D Diagonal Lorentzian Metric & Mass-Shell Coordinate Bridge

This module equips an arbitrary open coordinate domain `U : TopologicalSpace.Opens (Fin 4 → ℝ)`
equipped with positive smooth metric coefficients `A : Fin 4 → (Fin 4 → ℝ) → ℝ` with:

1. **General 4D diagonal Lorentzian manifold (`diagLorentzMetric`)**:
   - `diagLorentzMetric`, `isLorentzianMetric_diagLorentzMetric` (valid even on disconnected `U`),
     `diagLorentzTimeOrientation`, `diagLorentzOrientation`, and `diagLorentzRestrictedFrame`.
   - Exact Koszul Levi-Civita connection `diagChristoffel`, `christoffelSecondKind_diagBilin`, and
     `christoffelMap_diagLorentzMetric`.
2. **Universal mass-shell coordinate bridge**:
   - Mass-shell velocity `diagMassShellTimeVel`, full 4-velocity `diagFullVel`, and coordinate
     bridges for `massShellGeodesicSprayDeriv`, `massShellVerticalLaplacian`, and
     `SatisfiesMassShellFokkerPlanck` (`ExactSpacetimeMetrics.lean` specializes this engine to
     Flat FLRW, Exterior Schwarzschild, Nariai, and Bertotti–Kasner).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Open Coordinate Submanifolds & General 4D Diagonal Lorentzian Metrics -/

section DiagLorentzEngine

/-- Coordinate projection `K : Fin 4` on `Fin 4 → ℝ`. -/
@[expose] def diagProj (K : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) K

@[simp]
theorem diagProj_apply (K : Fin 4) (x : Fin 4 → ℝ) : diagProj K x = x K := rfl

/-- Standard `K`-th coordinate basis vector `e_K = Pi.single K 1` in `Fin 4 → ℝ`. -/
@[expose] def diagStdVec (K : Fin 4) : Fin 4 → ℝ :=
  Pi.single K (1 : ℝ)

@[simp]
theorem diagStdVec_apply (K L : Fin 4) :
    diagStdVec K L = (Pi.single K (1 : ℝ) : Fin 4 → ℝ) L := rfl

private lemma minkowskiSign_three_ne_zero (K : Fin 4) : minkowskiSign 3 K ≠ 0 := by
  rcases K with ⟨_ | k, hk⟩
  · simp [minkowskiSign_zero]
  · have h : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 (⟨k, by omega⟩ : Fin 3) :=
      Fin.ext (Nat.add_comm k 1)
    rw [h, minkowskiSign_natAdd]; norm_num

private lemma minkowskiSign_three_sq (K : Fin 4) :
    minkowskiSign 3 K * minkowskiSign 3 K = 1 := by
  rcases K with ⟨_ | k, hk⟩
  · simp [minkowskiSign_zero]
  · have h : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 (⟨k, by omega⟩ : Fin 3) :=
      Fin.ext (Nat.add_comm k 1)
    rw [h, minkowskiSign_natAdd]; norm_num

/-- Diagonal Lorentzian bilinear form `∑_K η_{KK} A_K u_K w_K` on `Fin 4 → ℝ`. -/
@[expose] def diagBilin (A : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ K : Fin 4, (minkowskiSign 3 K * A K) • (diagProj K).smulRight (diagProj K)

@[simp]
theorem diagBilin_apply (A u w : Fin 4 → ℝ) :
    diagBilin A u w = ∑ K : Fin 4, minkowskiSign 3 K * A K * u K * w K := by
  simp only [diagBilin, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    diagProj, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun K _ ↦ by ring

private lemma diagBilin_contDiffOn (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (hA_sm : ∀ K, ContDiffOn ℝ ∞ (A K) U) :
    ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ diagBilin (fun K ↦ A K y)) U := by
  refine ContDiffOn.sum fun K _ ↦ ?_
  exact (contDiffOn_const.mul (hA_sm K)).smul contDiffOn_const

theorem fderiv_diagBilin_apply {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} (hA_sm : ∀ K, ContDiffOn ℝ ∞ (A K) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (U : Set (Fin 4 → ℝ))) (a u w : Fin 4 → ℝ) :
    fderiv ℝ (fun y ↦ diagBilin (fun K ↦ A K y)) x a u w =
      ∑ K : Fin 4, minkowskiSign 3 K * fderiv ℝ (A K) x a * u K * w K := by
  have hB_diff : DifferentiableAt ℝ (fun y ↦ diagBilin (fun K ↦ A K y)) x :=
    ((diagBilin_contDiffOn U A hA_sm).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hA_diff : ∀ K, DifferentiableAt ℝ (A K) x := fun K ↦
    ((hA_sm K x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hev_u : HasFDerivAt (fun y ↦ diagBilin (fun K ↦ A K y) u)
      ((ContinuousLinearMap.apply ℝ ((Fin 4 → ℝ) →L[ℝ] ℝ) u).comp
        (fderiv ℝ (fun y ↦ diagBilin (fun K ↦ A K y)) x)) x :=
    (ContinuousLinearMap.apply ℝ ((Fin 4 → ℝ) →L[ℝ] ℝ) u).hasFDerivAt.comp x
      hB_diff.hasFDerivAt
  have hev_uw : HasFDerivAt (fun y ↦ diagBilin (fun K ↦ A K y) u w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        ((ContinuousLinearMap.apply ℝ ((Fin 4 → ℝ) →L[ℝ] ℝ) u).comp
          (fderiv ℝ (fun y ↦ diagBilin (fun K ↦ A K y)) x))) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hev_u
  have hsc : HasFDerivAt (fun y ↦ diagBilin (fun K ↦ A K y) u w)
      (∑ K : Fin 4, (minkowskiSign 3 K * u K * w K) • fderiv ℝ (A K) x) x := by
    have hfun : (fun y ↦ diagBilin (fun K ↦ A K y) u w) =
        fun y ↦ ∑ K : Fin 4, (minkowskiSign 3 K * u K * w K) * A K y := by
      ext y; rw [diagBilin_apply]
      refine Finset.sum_congr rfl fun K _ ↦ by ring
    rw [hfun]
    exact HasFDerivAt.fun_sum fun K _ ↦
      (hA_diff K).hasFDerivAt.const_mul (minkowskiSign 3 K * u K * w K)
  have hfd_eq := hev_uw.fderiv.symm.trans hsc.fderiv
  have ha := congrFun (congrArg DFunLike.coe hfd_eq) a
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sum_apply, smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using ha

theorem opens_chart_symm_coe (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x₀ : U)
    {y : Fin 4 → ℝ} (hy : y ∈ (U : Set (Fin 4 → ℝ))) :
    (((chartAt (Fin 4 → ℝ) x₀).symm y : U) : Fin 4 → ℝ) = y := by
  have hy_tgt : y ∈ (chartAt (Fin 4 → ℝ) x₀).target := by
    rw [TopologicalSpace.Opens.chartAt_eq]
    simpa [OpenPartialHomeomorph.subtypeRestr] using hy
  rw [TopologicalSpace.Opens.chartAt_eq]
  rw [TopologicalSpace.Opens.chartAt_eq] at hy_tgt
  exact OpenPartialHomeomorph.subtypeRestr_symm_apply (OpenPartialHomeomorph.refl _) ⟨x₀⟩ hy_tgt

theorem opens_extChartAt_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x₀ x : U) :
    extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ x = x.1 := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]

private lemma opens_tangentCoordChange_eq (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x₀ x z : U) :
    tangentCoordChange 𝓘(ℝ, Fin 4 → ℝ) x x₀ z = ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
  have hev : (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ ∘ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x z)] id := by
    have hz_mem : (z : Fin 4 → ℝ) ∈ (U : Set (Fin 4 → ℝ)) := z.2
    rw [opens_extChartAt_apply]
    filter_upwards [U.isOpen.mem_nhds hz_mem] with w hw
    change (((chartAt (Fin 4 → ℝ) x₀) ((chartAt (Fin 4 → ℝ) x).symm w)) : Fin 4 → ℝ) = w
    have h1 : (chartAt (Fin 4 → ℝ) x₀) ((chartAt (Fin 4 → ℝ) x).symm w) =
        (((chartAt (Fin 4 → ℝ) x).symm w : U) : Fin 4 → ℝ) := by
      simp [TopologicalSpace.Opens.chartAt_eq]
    rw [h1, opens_chart_symm_coe U x hw]
  simp only [tangentCoordChange, tangentBundleCore, achart_def, extChartAt,
    ModelWithCorners.range_eq_univ, fderivWithin_univ] at hev ⊢
  rw [hev.fderiv_eq, fderiv_id]

private lemma opens_trivializationAt_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x₀ x : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀) ⟨x, v⟩).2 =
      (v : Fin 4 → ℝ) := by
  change tangentCoordChange 𝓘(ℝ, Fin 4 → ℝ) x x₀ x v = v
  rw [opens_tangentCoordChange_eq]; rfl

private lemma opens_trivializationAt_symm (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x₀ x : U)
    (v : Fin 4 → ℝ) :
    ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm x v :
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) := by
  let e := trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀
  have hx : x ∈ e.baseSet := by simp [e, TopologicalSpace.Opens.chartAt_eq]
  have h := e.symm_apply_apply_mk hx (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
  have h0 : (e ⟨x, (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)⟩).2 = v :=
    opens_trivializationAt_apply U x₀ x v
  rw [h0] at h
  exact h

theorem opens_trivializationAt_symmL (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x₀ x : U)
    (v : Fin 4 → ℝ) :
    ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).symmL ℝ x v :
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) := by
  let e := trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀
  have hx : x ∈ e.baseSet := by simp [e, TopologicalSpace.Opens.chartAt_eq]
  rw [e.symmL_apply (R := ℝ) hx]
  exact opens_trivializationAt_symm U x₀ x v

theorem opens_trivializationAt_clmAt (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).continuousLinearMapAt ℝ x v =
      (v : Fin 4 → ℝ) := by
  let e := trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x
  have hx : x ∈ e.baseSet := by simp [e, TopologicalSpace.Opens.chartAt_eq]
  change (e.continuousLinearMapAt ℝ x) v = v
  rw [e.continuousLinearMapAt_apply (R := ℝ), e.coe_linearMapAt_of_mem hx]
  exact opens_trivializationAt_apply U x x v

private lemma opens_contMDiff_subtypeVal (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (Subtype.val : U → Fin 4 → ℝ) := by
  intro x₀
  rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source (Fin 4 → ℝ) x₀)]
  refine (contDiffAt_id (x := (chartAt (Fin 4 → ℝ) x₀) x₀)).contMDiffAt.contMDiffWithinAt
    |>.congr_of_eventuallyEq_of_mem ?_ (Set.mem_range_self _)
  have hmem : ((chartAt (Fin 4 → ℝ) x₀) x₀) ∈ (U : Set (Fin 4 → ℝ)) := by
    simp [TopologicalSpace.Opens.chartAt_eq]
  filter_upwards [nhdsWithin_le_nhds (U.isOpen.mem_nhds hmem)] with y hy
  exact opens_chart_symm_coe U x₀ hy

/-- General smooth nondegenerate 4D diagonal Lorentzian metric
`g_x(u, w) = -A_0(x) u_0 w_0 + ∑_{i=1}^3 A_i(x) u_i w_i` on an open coordinate domain `U`. -/
def diagLorentzMetric
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) where
  toContMDiffSection :=
    { toFun := fun x : U ↦
        (diagBilin (fun K ↦ A K x.1) :
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <| by
        have hcomp : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ)
            𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) ∞
            (fun y : U ↦ diagBilin (fun K ↦ A K y.1)) x₀ :=
          ((diagBilin_contDiffOn U A hA_sm).contMDiffOn.contMDiffAt
            (U.isOpen.mem_nhds x₀.2)).comp x₀ (opens_contMDiff_subtypeVal U x₀)
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        let b : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ :=
          diagBilin (fun K ↦ A K x.1)
        change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ) x₀)
          ⟨x, b⟩).2 v w = diagBilin (fun K ↦ A K x.1) v w
        simp only [hom_trivializationAt_apply]
        have hx : x ∈ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).baseSet := by
          simp [TopologicalSpace.Opens.chartAt_eq]
        rw [inCoordinates_apply_eq₂ hx hx (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        rw [opens_trivializationAt_symm U x₀ x v, opens_trivializationAt_symm U x₀ x w]
        rfl }
  symm x := ⟨fun v w ↦ by
    let v' : Fin 4 → ℝ := v
    let w' : Fin 4 → ℝ := w
    change diagBilin (fun K ↦ A K x.1) v' w' = diagBilin (fun K ↦ A K x.1) w' v'
    simp only [diagBilin_apply]
    refine Finset.sum_congr rfl fun K _ ↦ by ring⟩
  nondegenerate x := by
    have hnd_left :
        (diagBilin (fun K ↦ A K x.1) :
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ
        ).toBilinForm.SeparatingLeft := fun v hv ↦ by
      funext K
      have hK := hv (diagStdVec K)
      change diagBilin (fun L ↦ A L x.1) v (diagStdVec K) = 0 at hK
      rw [diagBilin_apply, Finset.sum_eq_single K] at hK
      · simp only [diagStdVec_apply, Pi.single_eq_same, mul_one] at hK
        have hA_ne : A K x.1 ≠ 0 := (hA_pos K x.1 x.2).ne'
        exact (mul_eq_zero.mp hK).resolve_left (mul_ne_zero (minkowskiSign_three_ne_zero K) hA_ne)
      · intro L _ hLK
        simp only [diagStdVec_apply, Pi.single_eq_of_ne hLK, mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ K) hm'
    refine ⟨hnd_left, fun v hv ↦ hnd_left v fun u ↦ ?_⟩
    let v' : Fin 4 → ℝ := v
    let u' : Fin 4 → ℝ := u
    have hsym : diagBilin (fun K ↦ A K x.1) v' u' = diagBilin (fun K ↦ A K x.1) u' v' := by
      simp only [diagBilin_apply]
      refine Finset.sum_congr rfl fun K _ ↦ by ring
    exact hsym.trans (hv u)

@[simp]
theorem diagLorentzMetric_apply
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    (x : U) (u w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    diagLorentzMetric U A hA_sm hA_pos x u w =
      ∑ K : Fin 4, minkowskiSign 3 K * A K x.1 * (u : Fin 4 → ℝ) K * (w : Fin 4 → ℝ) K :=
  diagBilin_apply (fun K ↦ A K x.1) u w

/-- Every `diagLorentzMetric` has Lorentzian signature `(3, 1)` at every point of `U`. -/
theorem isLorentzianMetric_diagLorentzMetric
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) :
    IsLorentzianMetric 3 (diagLorentzMetric U A hA_sm hA_pos) := by
  rw [isLorentzianMetric_iff]
  intro x
  let B_pos : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
    LinearMap.mk₂ ℝ (fun u w ↦ ∑ i : Fin 3, u i * w i)
      (fun u₁ u₂ w ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun c u w ↦ by simp [mul_assoc, Finset.mul_sum])
      (fun u w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun c u w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring)
  let Q_pos : QuadraticForm ℝ (Fin 3 → ℝ) := B_pos.toQuadraticMap
  let Q_tot : QuadraticForm ℝ ((Fin 3 → ℝ) × ℝ) :=
    Q_pos.prod (-(QuadraticMap.sq (R := ℝ)))
  let s : Fin 4 → ℝ := fun K ↦ Real.sqrt (A K x.1)
  have hs_pos : ∀ K, 0 < s K := fun K ↦ Real.sqrt_pos.mpr (hA_pos K x.1 x.2)
  have hs_sq : ∀ K, (s K) ^ 2 = A K x.1 := fun K ↦ Real.sq_sqrt (hA_pos K x.1 x.2).le
  let e_lin : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃ₗ[ℝ] (Fin 3 → ℝ) × ℝ :=
    { toFun := fun u ↦ (fun i : Fin 3 ↦ s (Fin.natAdd 1 i) * u (Fin.natAdd 1 i), s 0 * u 0)
      map_add' := fun u₁ u₂ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · change s _ * (u₁ _ + u₂ _) = s _ * u₁ _ + s _ * u₂ _; ring
        · change s 0 * (u₁ 0 + u₂ 0) = s 0 * u₁ 0 + s 0 * u₂ 0; ring
      map_smul' := fun r u ↦ by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · change s _ * (r * u _) = r * (s _ * u _); ring
        · change s 0 * (r * u 0) = r * (s 0 * u 0); ring
      invFun := fun p ↦ prependCoord ((s 0)⁻¹ * p.2) (fun i ↦ (s (Fin.natAdd 1 i))⁻¹ * p.1 i)
      left_inv := fun u ↦ by
        funext ⟨i, hi⟩
        rcases i with _ | i
        · have h0 : (⟨0, hi⟩ : Fin 4) = 0 := rfl
          dsimp only
          rw [h0, prependCoord_zero]
          field_simp [(hs_pos 0).ne']
        · let j : Fin 3 := ⟨i, by omega⟩
          have hK : (⟨i + 1, hi⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm i 1)
          dsimp only
          rw [hK, prependCoord_natAdd]
          field_simp [(hs_pos (Fin.natAdd 1 j)).ne']
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp [prependCoord_natAdd, (hs_pos _).ne']
        · dsimp only
          rw [prependCoord_zero]
          field_simp [(hs_pos 0).ne'] }
  let e_iso : ((diagLorentzMetric U A hA_sm hA_pos x).toBilinForm.toQuadraticMap).IsometryEquiv
      Q_tot :=
    { toLinearEquiv := e_lin
      map_app' := fun u ↦ by
        let u' : Fin 4 → ℝ := u
        change (∑ i : Fin 3, (s (Fin.natAdd 1 i) * u' (Fin.natAdd 1 i)) *
            (s (Fin.natAdd 1 i) * u' (Fin.natAdd 1 i))) +
            -(s 0 * u' 0 * (s 0 * u' 0)) =
          diagLorentzMetric U A hA_sm hA_pos x u u
        rw [diagLorentzMetric_apply, Fin.sum_univ_four]
        have hm0 : minkowskiSign 3 0 = -1 := minkowskiSign_zero 3
        have hm1 : minkowskiSign 3 (Fin.natAdd 1 (0 : Fin 3)) = 1 := minkowskiSign_natAdd 3 0
        have hm2 : minkowskiSign 3 (Fin.natAdd 1 (1 : Fin 3)) = 1 := minkowskiSign_natAdd 3 1
        have hm3 : minkowskiSign 3 (Fin.natAdd 1 (2 : Fin 3)) = 1 := minkowskiSign_natAdd 3 2
        simp only [Fin.sum_univ_three]
        have h0 := hs_sq 0
        have h1 := hs_sq (Fin.natAdd 1 (0 : Fin 3))
        have h2 := hs_sq (Fin.natAdd 1 (1 : Fin 3))
        have h3 := hs_sq (Fin.natAdd 1 (2 : Fin 3))
        change _ = minkowskiSign 3 0 * A 0 x.1 * u' 0 * u' 0 +
          minkowskiSign 3 1 * A 1 x.1 * u' 1 * u' 1 +
          minkowskiSign 3 2 * A 2 x.1 * u' 2 * u' 2 +
          minkowskiSign 3 3 * A 3 x.1 * u' 3 * u' 3
        rw [hm0, show (1 : Fin 4) = Fin.natAdd 1 (0 : Fin 3) from Fin.ext (by simp), hm1,
          show (2 : Fin 4) = Fin.natAdd 1 (1 : Fin 3) from Fin.ext (by simp), hm2,
          show (3 : Fin 4) = Fin.natAdd 1 (2 : Fin 3) from Fin.ext (by simp), hm3,
          ← h0, ← h1, ← h2, ← h3]
        ring }
  have hQ_pd : Q_pos.PosDef := by
    intro v hv
    have hex : ∃ i : Fin 3, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    change 0 < ∑ i : Fin 3, v i * v i
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀,
      mul_self_pos.mpr hi₀⟩
  have hneg_pos : sigNeg Q_pos = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q_pos).mp hQ_pd).1
  have hpos_pos : sigPos Q_pos = 3 := by
    have hnd : Q_pos.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q_pos).mp hQ_pd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q_pos hnd
    rw [hneg_pos, Module.finrank_fin_fun] at hsum
    omega
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hsq_pd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hsq_pd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hsq_pd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e_iso⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos_pos, hneg1, add_zero]
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e_iso⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hneg_pos, hpos1, zero_add]

/-- Standard future-directed coordinate time orientation `∂_0` on `(U, diagLorentzMetric A)`. -/
def diagLorentzTimeOrientation
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) :
    TimeOrientation (diagLorentzMetric U A hA_sm hA_pos) where
  timeField :=
    { toFun := fun x : U ↦ (diagStdVec 0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := diagStdVec 0)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ opens_trivializationAt_apply U x₀ x _ }
  timelike x := by
    rw [diagLorentzMetric_apply, Finset.sum_eq_single (0 : Fin 4)]
    · change minkowskiSign 3 0 * A 0 x.1 * diagStdVec 0 0 * diagStdVec 0 0 < 0
      simp only [minkowskiSign_zero, diagStdVec_apply, Pi.single_eq_same, mul_one, neg_one_mul]
      exact neg_lt_zero.mpr (hA_pos 0 x.1 x.2)
    · intro K _ hK
      change minkowskiSign 3 K * A K x.1 * diagStdVec 0 K * diagStdVec 0 K = 0
      simp only [diagStdVec_apply, Pi.single_eq_of_ne hK, mul_zero]
    · intro hm'; exact absurd (Finset.mem_univ (0 : Fin 4)) hm'

@[simp]
theorem diagLorentzTimeOrientation_apply
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) (x : U) :
    ((diagLorentzTimeOrientation U A hA_sm hA_pos x : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
      Fin 4 → ℝ) = diagStdVec 0 := by
  unfold diagLorentzTimeOrientation
  rfl

private def diagLorentzOrientationLift (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    TauCeti.Manifold.OrientationLift 𝓘(ℝ, Fin 4 → ℝ) U (Fin 4) where
  modelOrientation := (Pi.basisFun ℝ (Fin 4)).orientation
  card_eq := by simp
  sign := fun _ _ ↦ 1
  locallyConstant_sign := fun α ↦
    show IsLocallyConstant (fun _ : (chartAt (Fin 4 → ℝ) α).source ↦ (1 : ℤˣ)) from
      IsLocallyConstant.const 1
  compatible := fun α β x _ _ ↦ by
    have hev : (extChartAt 𝓘(ℝ, Fin 4 → ℝ) β ∘ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) α).symm) =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ, Fin 4 → ℝ) α x)] id := by
      have hx_mem : (x : Fin 4 → ℝ) ∈ (U : Set (Fin 4 → ℝ)) := x.2
      rw [opens_extChartAt_apply]
      filter_upwards [U.isOpen.mem_nhds hx_mem] with w hw
      change (((chartAt (Fin 4 → ℝ) β) ((chartAt (Fin 4 → ℝ) α).symm w)) : Fin 4 → ℝ) = w
      have h1 : (chartAt (Fin 4 → ℝ) β) ((chartAt (Fin 4 → ℝ) α).symm w) =
          (((chartAt (Fin 4 → ℝ) α).symm w : U) : Fin 4 → ℝ) := by
        simp [TopologicalSpace.Opens.chartAt_eq]
      rw [h1, opens_chart_symm_coe U α hw]
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hev.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]

/-- Standard orientation on `U : Opens (Fin 4 → ℝ)` induced by `Pi.basisFun ℝ (Fin 4)`. -/
def diagLorentzOrientation (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 4 → ℝ) U (Fin 4) :=
  TauCeti.Manifold.Orientation.mk (diagLorentzOrientationLift U)

private lemma diagLorentzOrientation_at (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U) :
    (diagLorentzOrientation U).orientationAt x =
      ((Pi.basisFun ℝ (Fin 4)).map
        ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).linearEquivAt ℝ x
          (mem_baseSet_trivializationAt _ _ x)).symm).orientation := by
  rw [diagLorentzOrientation, TauCeti.Manifold.Orientation.orientationAt_mk]
  rw [← Bundle.Trivialization.mapOrientation_eq_orientation_iff]
  rw [TauCeti.Manifold.OrientationLift.mapOrientation_orientationAt _
    (mem_chart_source (Fin 4 → ℝ) x)]
  rw [TauCeti.Manifold.OrientationLift.chartOrientation_eq_ite]
  simp [diagLorentzOrientationLift]

/-- Coordinate-aligned orthonormal Lorentz frame `e_K = A_K(x)^{-1/2} ∂_K` at `x ∈ U`. -/
@[expose] def diagFrameEquiv
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    (x : U) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x where
  toFun c K := (Real.sqrt (A K x.1))⁻¹ * c K
  map_add' c₁ c₂ := by
    funext K
    change (Real.sqrt (A K x.1))⁻¹ * (c₁ K + c₂ K) =
      (Real.sqrt (A K x.1))⁻¹ * c₁ K + (Real.sqrt (A K x.1))⁻¹ * c₂ K
    ring
  map_smul' r c := by
    funext K
    change (Real.sqrt (A K x.1))⁻¹ * (r * c K) = r * ((Real.sqrt (A K x.1))⁻¹ * c K)
    ring
  invFun v K := Real.sqrt (A K x.1) * v K
  left_inv c := by
    ext K
    have hne : Real.sqrt (A K x.1) ≠ 0 := (Real.sqrt_pos.mpr (hA_pos K x.1 x.2)).ne'
    field_simp [hne]
  right_inv v := by
    funext K
    have hne : Real.sqrt (A K x.1) ≠ 0 := (Real.sqrt_pos.mpr (hA_pos K x.1 x.2)).ne'
    field_simp [hne]

@[simp]
theorem diagFrameEquiv_apply
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    (x : U) (c : Fin 4 → ℝ) (K : Fin 4) :
    ((diagFrameEquiv U A hA_pos x c : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : Fin 4 → ℝ) K =
      (Real.sqrt (A K x.1))⁻¹ * c K := rfl

@[simp]
theorem diagFrameEquiv_symm_apply
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (K : Fin 4) :
    (diagFrameEquiv U A hA_pos x).symm v K = Real.sqrt (A K x.1) * (v : Fin 4 → ℝ) K := rfl

theorem isRestrictedOrthonormalFrame_diagFrameEquiv
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) (x : U) :
    IsRestrictedOrthonormalFrame
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagLorentzTimeOrientation U A hA_sm hA_pos)
      (diagLorentzOrientation U) x (diagFrameEquiv U A hA_pos x) := by
  refine ⟨fun I₁ J₁ ↦ ?_, ?_, ?_⟩
  · rw [diagLorentzMetric_apply]
    simp only [minkowskiMetricMatrix_def, Matrix.diagonal_apply]
    by_cases hIJ : I₁ = J₁
    · subst hIJ
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single I₁]
      · erw [diagFrameEquiv_apply]
        simp only [Pi.single_eq_same, mul_one]
        have hsq : Real.sqrt (A I₁ x.1) ^ 2 = A I₁ x.1 := Real.sq_sqrt (hA_pos I₁ x.1 x.2).le
        calc minkowskiSign 3 I₁ * A I₁ x.1 * (Real.sqrt (A I₁ x.1))⁻¹ *
              (Real.sqrt (A I₁ x.1))⁻¹
            = minkowskiSign 3 I₁ * A I₁ x.1 * (Real.sqrt (A I₁ x.1) ^ 2)⁻¹ := by ring
          _ = minkowskiSign 3 I₁ := by rw [hsq]; field_simp [(hA_pos I₁ x.1 x.2).ne']
      · intro K _ hKI
        erw [diagFrameEquiv_apply]
        simp only [Pi.single_eq_of_ne hKI, mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ I₁) hm'
    · simp only [hIJ, ↓reduceIte]
      refine Finset.sum_eq_zero fun K _ ↦ ?_
      erw [diagFrameEquiv_apply, diagFrameEquiv_apply]
      by_cases hKI : K = I₁
      · subst hKI
        rw [Pi.single_eq_of_ne hIJ]; ring
      · rw [Pi.single_eq_of_ne hKI]; ring
  · have hpos_inv : 0 < (Real.sqrt (A 0 x.1))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (hA_pos 0 x.1 x.2))
    have hsm : diagFrameEquiv U A hA_pos x (Pi.single 0 1) =
        (Real.sqrt (A 0 x.1))⁻¹ • (diagLorentzTimeOrientation U A hA_sm hA_pos x) := by
      funext K
      change ((diagFrameEquiv U A hA_pos x (Pi.single (0 : Fin 4) (1 : ℝ)) :
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : Fin 4 → ℝ) K =
        (Real.sqrt (A 0 x.1))⁻¹ * (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) K
      rw [diagFrameEquiv_apply]
      by_cases hK : K = 0
      · subst hK; simp
      · simp [Pi.single_eq_of_ne hK]
    rw [hsm]
    have hfut_self := (diagLorentzTimeOrientation U A hA_sm hA_pos).isFutureTimelikeVector_self x
    rw [isFutureTimelikeVector_iff] at hfut_self ⊢
    refine ⟨?_, ?_⟩
    · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hpos_inv (mul_neg_of_pos_of_neg hpos_inv hfut_self.1)
    · rw [map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hpos_inv hfut_self.2
  · rw [diagLorentzOrientation_at]
    let u_scale : Fin 4 → ℝˣ := fun K ↦
      Units.mk0 (Real.sqrt (A K x.1))⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr (hA_pos K x.1 x.2)).ne')
    let e_triv := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).linearEquivAt
      ℝ x (mem_baseSet_trivializationAt _ _ x)
    let b0 : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
      (Pi.basisFun ℝ (Fin 4)).map e_triv.symm
    have hbas : (Pi.basisFun ℝ (Fin 4)).map (diagFrameEquiv U A hA_pos x) =
        b0.unitsSMul u_scale := by
      ext K
      funext L
      rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply, Units.smul_def]
      change ((diagFrameEquiv U A hA_pos x (Pi.basisFun ℝ (Fin 4) K) :
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : Fin 4 → ℝ) L =
        (u_scale K : ℝ) * (b0 K : Fin 4 → ℝ) L
      rw [diagFrameEquiv_apply]
      have hb0 : (b0 K : Fin 4 → ℝ) L = (Pi.basisFun ℝ (Fin 4) K : Fin 4 → ℝ) L := by
        dsimp only [b0]
        rw [Module.Basis.map_apply]
        let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := Pi.basisFun ℝ (Fin 4) K
        have he_symm : e_triv.symm (Pi.basisFun ℝ (Fin 4) K) = v := by
          rw [LinearEquiv.symm_apply_eq]
          exact (opens_trivializationAt_apply U x x v).symm
        exact congrFun (congrArg (fun u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ↦ (u : Fin 4 → ℝ))
          he_symm) L
      change (Real.sqrt (A L x.1))⁻¹ * (Pi.basisFun ℝ (Fin 4) K : Fin 4 → ℝ) L =
        (u_scale K : ℝ) * (b0 K : Fin 4 → ℝ) L
      rw [hb0, Pi.basisFun_apply]
      by_cases hL : L = K
      · subst hL; simp [u_scale]
      · simp [Pi.single_eq_of_ne hL]
    have hprod_pos : 0 < (((∏ K : Fin 4, u_scale K)⁻¹ : ℝˣ) : ℝ) := by
      rw [Units.val_inv_eq_inv_val, inv_pos]
      refine Finset.prod_induction u_scale (fun u : ℝˣ ↦ 0 < (u : ℝ))
        (fun u v hu hv ↦ by rw [Units.val_mul]; exact mul_pos hu hv)
        (by rw [Units.val_one]; exact zero_lt_one) fun K _ ↦ ?_
      exact inv_pos.mpr (Real.sqrt_pos.mpr (hA_pos K x.1 x.2))
    rw [congrArg Module.Basis.orientation hbas, Module.Basis.orientation_unitsSMul]
    exact Module.Ray.units_smul_of_pos _ hprod_pos _

/-- Explicit smooth restricted orthonormal frame section `x ↦ u(x) ∈ SO⁺_x(U)` for every
diagonal Lorentzian metric on `U : Opens (Fin 4 → ℝ)`. -/
def diagLorentzRestrictedFrame
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) (x : U) :
    RestrictedFrameFiber
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagLorentzTimeOrientation U A hA_sm hA_pos)
      (diagLorentzOrientation U) x :=
  ⟨diagFrameEquiv U A hA_pos x,
    isRestrictedOrthonormalFrame_diagFrameEquiv U A hA_sm hA_pos x⟩

theorem diagFrameRaw_isOrthochronousFrame
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) (x : U) :
    IsOrthochronousFrame (diagLorentzTimeOrientation U A hA_sm hA_pos) 3 x
      (diagFrameEquiv U A hA_pos x) :=
  (diagLorentzRestrictedFrame U A hA_sm hA_pos x).isOrthochronousFrame

/-- Explicit continuous bilinear Levi-Civita Christoffel map `Γ_x(u, v)` of
`g = -A_0 dx⁰⊗dx⁰ + ∑_{i=1}^3 A_i dx^i⊗dx^i`:
`Γ^K_x(u, v) = (2 A_K)⁻¹ ((D_u A_K) v_K + (D_v A_K) u_K - η_K ∑_L η_L (∂_K A_L) u_L v_L)`. -/
@[expose] def diagChristoffel (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ∑ K : Fin 4,
    (2 * A K x)⁻¹ •
      ((fderiv ℝ (A K) x).smulRight ((diagProj K).smulRight (diagStdVec K)) +
        (diagProj K).smulRight ((fderiv ℝ (A K) x).smulRight (diagStdVec K)) -
        minkowskiSign 3 K •
          (∑ L : Fin 4,
            (minkowskiSign 3 L * fderiv ℝ (A L) x (diagStdVec K)) •
              (diagProj L).smulRight ((diagProj L).smulRight (diagStdVec K))))

theorem diagChristoffel_apply (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (x u v : Fin 4 → ℝ) (K : Fin 4) :
    diagChristoffel A x u v K =
      (2 * A K x)⁻¹ *
        (fderiv ℝ (A K) x u * v K + fderiv ℝ (A K) x v * u K -
          minkowskiSign 3 K *
            ∑ L : Fin 4, minkowskiSign 3 L * fderiv ℝ (A L) x (diagStdVec K) * u L * v L) := by
  simp only [diagChristoffel, sum_apply, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, diagProj, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_eq_single K]
  · simp only [diagStdVec_apply, Pi.single_eq_same, mul_one]
    have hsum : (∑ L : Fin 4,
        minkowskiSign 3 L * fderiv ℝ (A L) x (diagStdVec K) * (u L * v L)) =
        ∑ L : Fin 4,
          minkowskiSign 3 L * fderiv ℝ (A L) x (diagStdVec K) * u L * v L := by
      refine Finset.sum_congr rfl fun L _ ↦ by ring
    change (2 * A K x)⁻¹ * (fderiv ℝ (A K) x u * v K + u K * fderiv ℝ (A K) x v -
      minkowskiSign 3 K * ∑ L : Fin 4,
        minkowskiSign 3 L * fderiv ℝ (A L) x (diagStdVec K) * (u L * v L)) = _
    rw [hsum]
    ring
  · intro M _ hMK
    have h0 : (Pi.single M (1 : ℝ) : Fin 4 → ℝ) K = 0 := Pi.single_eq_of_ne (Ne.symm hMK) 1
    change (2 * A M x)⁻¹ * (_ * (v M * diagStdVec M K) + _ * (_ * diagStdVec M K) -
      _ * ∑ L : Fin 4, _ * (u L * (v L * diagStdVec M K))) = 0
    simp only [diagStdVec_apply, h0, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  · intro hm'; exact absurd (Finset.mem_univ K) hm'

private lemma diagChristoffel_symm (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (x u v : Fin 4 → ℝ) :
    diagChristoffel A x u v = diagChristoffel A x v u := by
  ext K
  rw [diagChristoffel_apply, diagChristoffel_apply]
  congr 1
  have hL : (∑ L : Fin 4, minkowskiSign 3 L * fderiv ℝ (A L) x (diagStdVec K) * u L * v L) =
      ∑ L : Fin 4, minkowskiSign 3 L * fderiv ℝ (A L) x (diagStdVec K) * v L * u L :=
    Finset.sum_congr rfl fun L _ ↦ by ring
  rw [hL]
  ring

theorem diagChristoffel_compat
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    (x : U) (a v w : Fin 4 → ℝ) :
    fderiv ℝ (fun y ↦ diagBilin (fun K ↦ A K y)) x.1 a v w =
    diagBilin (fun K ↦ A K x.1) (diagChristoffel A x.1 a v) w +
      diagBilin (fun K ↦ A K x.1) v (diagChristoffel A x.1 a w) := by
  rw [fderiv_diagBilin_apply hA_sm x.2, diagBilin_apply, diagBilin_apply]
  simp only [diagChristoffel_apply]
  have hsimp1 : (∑ K : Fin 4, minkowskiSign 3 K * A K x.1 *
      ((2 * A K x.1)⁻¹ * (fderiv ℝ (A K) x.1 a * v K + fderiv ℝ (A K) x.1 v * a K -
        minkowskiSign 3 K * ∑ L : Fin 4,
          minkowskiSign 3 L * fderiv ℝ (A L) x.1 (diagStdVec K) * a L * v L)) * w K) =
      2⁻¹ * ∑ K : Fin 4, (minkowskiSign 3 K * fderiv ℝ (A K) x.1 a * v K * w K +
        minkowskiSign 3 K * fderiv ℝ (A K) x.1 v * a K * w K -
        ∑ L : Fin 4,
          minkowskiSign 3 L * (w K * fderiv ℝ (A L) x.1 (diagStdVec K)) * a L * v L) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hA_ne : A K x.1 ≠ 0 := (hA_pos K x.1 x.2).ne'
    calc minkowskiSign 3 K * A K x.1 * ((2 * A K x.1)⁻¹ * (fderiv ℝ (A K) x.1 a * v K +
            fderiv ℝ (A K) x.1 v * a K - minkowskiSign 3 K * ∑ L : Fin 4,
              minkowskiSign 3 L * fderiv ℝ (A L) x.1 (diagStdVec K) * a L * v L)) * w K
        = 2⁻¹ * (A K x.1 * (A K x.1)⁻¹) * (minkowskiSign 3 K * fderiv ℝ (A K) x.1 a * v K * w K +
            minkowskiSign 3 K * fderiv ℝ (A K) x.1 v * a K * w K -
            (minkowskiSign 3 K * minkowskiSign 3 K) * (w K * ∑ L : Fin 4,
              minkowskiSign 3 L * fderiv ℝ (A L) x.1 (diagStdVec K) * a L * v L)) := by ring
      _ = _ := by
        rw [mul_inv_cancel₀ hA_ne, mul_one, minkowskiSign_three_sq K, one_mul, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun L _ ↦ by ring
  have hsimp2 : (∑ K : Fin 4, minkowskiSign 3 K * A K x.1 * v K *
      ((2 * A K x.1)⁻¹ * (fderiv ℝ (A K) x.1 a * w K + fderiv ℝ (A K) x.1 w * a K -
        minkowskiSign 3 K * ∑ L : Fin 4,
          minkowskiSign 3 L * fderiv ℝ (A L) x.1 (diagStdVec K) * a L * w L))) =
      2⁻¹ * ∑ K : Fin 4, (minkowskiSign 3 K * fderiv ℝ (A K) x.1 a * w K * v K +
        minkowskiSign 3 K * fderiv ℝ (A K) x.1 w * a K * v K -
        ∑ L : Fin 4,
          minkowskiSign 3 L * (v K * fderiv ℝ (A L) x.1 (diagStdVec K)) * a L * w L) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hA_ne : A K x.1 ≠ 0 := (hA_pos K x.1 x.2).ne'
    calc minkowskiSign 3 K * A K x.1 * v K * ((2 * A K x.1)⁻¹ * (fderiv ℝ (A K) x.1 a * w K +
            fderiv ℝ (A K) x.1 w * a K - minkowskiSign 3 K * ∑ L : Fin 4,
              minkowskiSign 3 L * fderiv ℝ (A L) x.1 (diagStdVec K) * a L * w L))
        = 2⁻¹ * (A K x.1 * (A K x.1)⁻¹) * (minkowskiSign 3 K * fderiv ℝ (A K) x.1 a * w K * v K +
            minkowskiSign 3 K * fderiv ℝ (A K) x.1 w * a K * v K -
            (minkowskiSign 3 K * minkowskiSign 3 K) * (v K * ∑ L : Fin 4,
              minkowskiSign 3 L * fderiv ℝ (A L) x.1 (diagStdVec K) * a L * w L)) := by ring
      _ = _ := by
        rw [mul_inv_cancel₀ hA_ne, mul_one, minkowskiSign_three_sq K, one_mul, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun L _ ↦ by ring
  have hbasis_exp : ∀ (u : Fin 4 → ℝ) (L : Fin 4),
      ∑ K : Fin 4, u K * fderiv ℝ (A L) x.1 (diagStdVec K) = fderiv ℝ (A L) x.1 u := by
    intro u L
    have hu : u = ∑ K : Fin 4, u K • diagStdVec K := by
      ext M
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagStdVec_apply]
      rw [Finset.sum_eq_single M]
      · simp
      · intro K _ hKM; simp [Pi.single_eq_of_ne (Ne.symm hKM)]
      · intro hm'; exact absurd (Finset.mem_univ M) hm'
    conv_rhs => rw [hu]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hswap1 : (∑ K : Fin 4, ∑ L : Fin 4,
      minkowskiSign 3 L * (w K * fderiv ℝ (A L) x.1 (diagStdVec K)) * a L * v L) =
      ∑ L : Fin 4, minkowskiSign 3 L * fderiv ℝ (A L) x.1 w * a L * v L := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← hbasis_exp w L]
    simp only [Finset.sum_mul, Finset.mul_sum]
  have hswap2 : (∑ K : Fin 4, ∑ L : Fin 4,
      minkowskiSign 3 L * (v K * fderiv ℝ (A L) x.1 (diagStdVec K)) * a L * w L) =
      ∑ L : Fin 4, minkowskiSign 3 L * fderiv ℝ (A L) x.1 v * a L * w L := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← hbasis_exp v L]
    simp only [Finset.sum_mul, Finset.mul_sum]
  rw [hsimp1, hsimp2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap1, hswap2]
  have heq_sums :
      (∑ K : Fin 4, minkowskiSign 3 K * fderiv ℝ (A K) x.1 v * a K * w K) =
        ∑ L : Fin 4, minkowskiSign 3 L * fderiv ℝ (A L) x.1 v * a L * w L := rfl
  have heq_sums2 :
      (∑ K : Fin 4, minkowskiSign 3 K * fderiv ℝ (A K) x.1 a * v K * w K) =
        ∑ K : Fin 4, minkowskiSign 3 K * fderiv ℝ (A K) x.1 a * w K * v K :=
    Finset.sum_congr rfl fun K _ ↦ by ring
  rw [heq_sums, heq_sums2]
  ring

theorem christoffelSecondKind_diagBilin
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x) (x : U) :
    christoffelSecondKind (fun y ↦ diagBilin (fun K ↦ A K y)) x.1 = diagChristoffel A x.1 := by
  symm
  have hsymm : (diagBilin (fun K ↦ A K x.1)).toBilinForm.IsSymm := ⟨fun u w ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, diagBilin_apply]
    refine Finset.sum_congr rfl fun K _ ↦ by ring⟩
  have hnd_left : (diagBilin (fun K ↦ A K x.1)).toBilinForm.SeparatingLeft := fun v hv ↦ by
    ext K
    have hK := hv (diagStdVec K)
    rw [ContinuousLinearMap.toBilinForm_apply, diagBilin_apply, Finset.sum_eq_single K] at hK
    · simp only [diagStdVec_apply, Pi.single_eq_same, mul_one] at hK
      exact (mul_eq_zero.mp hK).resolve_left
        (mul_ne_zero (minkowskiSign_three_ne_zero K) (hA_pos K x.1 x.2).ne')
    · intro L _ hLK; simp only [diagStdVec_apply, Pi.single_eq_of_ne hLK, mul_zero]
    · intro hm'; exact absurd (Finset.mem_univ K) hm'
  have hnd : (diagBilin (fun K ↦ A K x.1)).toBilinForm.Nondegenerate :=
    ⟨hnd_left, fun v hv ↦ hnd_left v fun u ↦ (hsymm.eq v u).trans (hv u)⟩
  exact eq_christoffelSecondKind_of_fderiv_apply_eq
    (g := fun y ↦ diagBilin (fun K ↦ A K y)) (x := x.1)
    hsymm hnd (diagChristoffel_symm A x.1) (diagChristoffel_compat hA_sm hA_pos x)

theorem christoffelMap_diagLorentzMetric
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    (x : U) (v u : Fin 4 → ℝ) :
    christoffelMap (Module.finBasis ℝ (Fin 4 → ℝ))
        ((diagLorentzMetric U A hA_sm hA_pos).leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).baseSet))
        x v u =
      diagChristoffel A x.1 u v := by
  let g := diagLorentzMetric U A hA_sm hA_pos
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).source := mem_extChartAt_source x
  have hint : extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x ∈
      interior (Set.range (𝓘(ℝ, Fin 4 → ℝ))) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; trivial
  have hchart_ev : g.chartMetric x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x)]
      fun z ↦ diagBilin (fun K ↦ A K z) := by
    rw [opens_extChartAt_apply]
    filter_upwards [U.isOpen.mem_nhds x.2] with z hz
    let y : U := (chartAt (Fin 4 → ℝ) x).symm z
    have hy_coe : (y : Fin 4 → ℝ) = z := opens_chart_symm_coe U x hz
    have hy_src : y ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).source := by
      simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
    have hz_eq : extChartAt 𝓘(ℝ, Fin 4 → ℝ) x y = z := by
      rw [opens_extChartAt_apply, hy_coe]
    ext a b
    have hr := g.chartMetric_extChartAt_apply (x₀ := x) (y := y) hy_src a b
    rw [hz_eq] at hr
    rw [hr, opens_trivializationAt_symm U x y a, opens_trivializationAt_symm U x y b]
    erw [diagLorentzMetric_apply]
    rw [diagBilin_apply, hy_coe]
  have hchart_eq_pt : (g.chartMetric x) x.1 = diagBilin (fun K ↦ A K x.1) := by
    have h0 := hchart_ev
    rw [opens_extChartAt_apply] at h0
    exact h0.self_of_nhds
  have hf_ev : fderiv ℝ (g.chartMetric x) x.1 =
      fderiv ℝ (fun z ↦ diagBilin (fun K ↦ A K z)) x.1 := by
    have h0 := hchart_ev
    rw [opens_extChartAt_apply] at h0
    exact h0.fderiv_eq
  have hchr_eq : diagChristoffel A x.1 =
      christoffelSecondKind (g.chartMetric x) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x) := by
    rw [opens_extChartAt_apply]
    have hsymm : ((g.chartMetric x) x.1).toBilinForm.IsSymm := ⟨fun a b ↦ by
      rw [hchart_eq_pt]; simp only [ContinuousLinearMap.toBilinForm_apply, diagBilin_apply]
      refine Finset.sum_congr rfl fun K _ ↦ by ring⟩
    have hnd_left : ((g.chartMetric x) x.1).toBilinForm.SeparatingLeft := fun v₀ hv₀ ↦ by
      have h0 : (diagBilin (fun K ↦ A K x.1)).toBilinForm v₀ = 0 := by
        refine LinearMap.ext fun w₀ ↦ ?_
        simpa [hchart_eq_pt] using hv₀ w₀
      ext K
      have hK := congrFun (congrArg DFunLike.coe h0) (diagStdVec K)
      change diagBilin (fun L ↦ A L x.1) v₀ (diagStdVec K) = 0 at hK
      rw [diagBilin_apply, Finset.sum_eq_single K] at hK
      · simp only [diagStdVec_apply, Pi.single_eq_same, mul_one] at hK
        exact (mul_eq_zero.mp hK).resolve_left
          (mul_ne_zero (minkowskiSign_three_ne_zero K) (hA_pos K x.1 x.2).ne')
      · intro L _ hLK; simp only [diagStdVec_apply, Pi.single_eq_of_ne hLK, mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ K) hm'
    have hnd : ((g.chartMetric x) x.1).toBilinForm.Nondegenerate :=
      ⟨hnd_left, fun v₀ hv₀ ↦ hnd_left v₀ fun w₀ ↦ (hsymm.eq v₀ w₀).trans (hv₀ w₀)⟩
    exact eq_christoffelSecondKind_of_fderiv_apply_eq (g := g.chartMetric x) (x := x.1)
      hsymm hnd (diagChristoffel_symm A x.1) fun a v₀ w₀ ↦ by
        rw [hf_ev, hchart_eq_pt]
        exact diagChristoffel_compat hA_sm hA_pos x a v₀ w₀
  rw [g.isLeviCivitaConnection_leviCivitaConnection
    |>.christoffelMap_apply_eq_christoffelSecondKind _ hx_src hint v u,
    ← congrArg (fun C ↦ C u v) hchr_eq]

end DiagLorentzEngine

end Papers.arxiv_2403_12270
