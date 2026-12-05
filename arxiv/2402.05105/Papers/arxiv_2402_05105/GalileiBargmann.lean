module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v1), https://arxiv.org/abs/2402.05105v1, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.Defs
public import Papers.arxiv_2402_05105.LocalFrames
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Twistless-Torsional Newton--Cartan Geometry: Boost Covectors and Bargmann Forms

This module continues the formalization of Section 2 of von Blanckenburg and
Schwartz (`arXiv:2402.05105v1`), constructing smooth local boost covectors `β` between unit timelike
vector fields, local orthonormal Galilei frames `(v, e_a)`, and global Bargmann forms from
`O(n)`-invariant local frame actions obeying Eq. (2.5).

## Main results

- `Papers.arxiv_2402_05105.GalileiManifold.exists_boostFormOn`: existence, uniqueness, and `C^r`
  regularity of the spacelike boost covector `β` relating two unit timelike vector fields.
- `Papers.arxiv_2402_05105.GalileiManifold.exists_localGalileiFrameOn`,
  `GalileiManifold.exists_local_smooth_frame`: local Gram--Schmidt construction of `C^r` local
  Galilei frames.
- `Papers.arxiv_2402_05105.BargmannForm.ofLocalFrameAction`: construction of a global
  `BargmannForm` from an `O(n)`-invariant local frame action obeying the Milne-boost transformation
  law (Eq. 2.5).
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section BoostCovectorAndFrameAction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Pairing a `C^r` `1`-form with a `C^r` vector field on an open set `W` is `C^r` on `W`. -/
theorem contMDiffOn_form_apply_vector
    {W : Set M} (hW : IsOpen W) {α : RoughForm I M ℝ 1}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (α x)) W)
    {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiffOn I I.tangent r (fun x ↦ (X x : TangentBundle I M)) W) :
    ContMDiffOn I 𝓘(ℝ) r (fun x ↦ α x ![X x]) W := by
  intro x hx
  have hnhds : W ∈ 𝓝 x := hW.mem_nhds hx
  have hint : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] ℝ) y (α.interior X y)) x :=
    RoughForm.contMDiffAt_interior (hX.contMDiffAt hnhds) (hα.contMDiffAt hnhds)
  rw [contMDiffAt_section_iff] at hint
  have h0 : ContDiff ℝ r (fun f : E [⋀^Fin 0]→L[ℝ] ℝ ↦ f ![]) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (![] : Fin 0 → E)).contDiff
  have hval (y : M) : α y ![X y] =
      (fun f : E [⋀^Fin 0]→L[ℝ] ℝ ↦ f ![])
        (trivializationAt (E [⋀^Fin 0]→L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z [⋀^Fin 0]→L[ℝ] ℝ) x ⟨y, α.interior X y⟩).2 := by
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x),
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hempty :
        (⇑((trivializationAt E (TangentSpace I) x).symmL ℝ y) ∘ (![] : Fin 0 → E)) =
        (![] : Fin 0 → TangentSpace I y) := Subsingleton.elim _ _
    have hvec : Matrix.vecCons (X y) (![] : Fin 0 → TangentSpace I y) = ![X y] := by
      ext i; fin_cases i; rfl
    rw [hempty, ContinuousLinearMap.id_compContinuousAlternatingMap]
    change α y ![X y] = RoughForm.interior X α y ![]
    rw [RoughForm.interior_apply, hvec]
  refine (h0.contDiffAt.comp_contMDiffAt hint).contMDiffWithinAt.congr_of_eventuallyEq ?_ (hval x)
  filter_upwards [nhdsWithin_le_nhds hnhds] with y _
  exact hval y

omit [FiniteDimensional ℝ E] in
theorem symmL_contMDiffOn [IsManifold I (r + 1) M] (x₀ : M) (w : E) :
    ContMDiffOn I I.tangent r
      (fun y ↦ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w : TangentBundle I M))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let T := trivializationAt E (TangentSpace I) x₀; intro y hy
  refine (((T.contMDiffOn_symm (n := r)).contMDiffAt
    (T.open_target.mem_nhds (T.mem_target.mpr hy))).comp y
    ((contMDiffAt_id (I := I)).prodMk
      (contMDiffAt_const (I := I) (c := w)))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  filter_upwards [T.open_baseSet.mem_nhds hy] with z hz
  exact TotalSpace.ext rfl
    ((heq_of_eq ((T.symmL_apply (R := ℝ) hz w).trans (T.symm_apply hz w))).trans (cast_heq _ _))

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
private lemma contMDiffOn_sum {E' ι : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {s : Finset ι} {f : ι → M → E'} {W : Set M} (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ, E') r (f i) W) :
    ContMDiffOn I 𝓘(ℝ, E') r (fun x ↦ ∑ i ∈ s, f i x) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
lemma contMDiffAt_mul_real {f g : M → ℝ} {y : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) r f y) (hg : ContMDiffAt I 𝓘(ℝ, ℝ) r g y) :
    ContMDiffAt I 𝓘(ℝ, ℝ) r (fun z ↦ f z * g z) y :=
  hf.smul hg

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
lemma contMDiffOn_mul_real {f g : M → ℝ} {W : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) r f W) (hg : ContMDiffOn I 𝓘(ℝ, ℝ) r g W) :
    ContMDiffOn I 𝓘(ℝ, ℝ) r (fun y ↦ f y * g y) W :=
  hf.smul hg

namespace GalileiManifold

/-- Any covector `η` at `x` with `h^♯(η) = 0` and `η(v) = 0` for a unit timelike vector `v` is
zero. -/
theorem eq_zero_of_sharp_eq_zero_of_apply_eq_zero (G : GalileiManifold I M r n)
    {x : M} {v : TangentSpace I x} (hv : G.clockForm x ![v] = 1)
    {η : TangentSpace I x →L[ℝ] ℝ} (hsharp : G.sharp x η = 0) (hηv : η v = 0) : η = 0 := by
  have hmetric : G.spaceMetric x η η = 0 := by rw [← G.apply_sharp, hsharp, map_zero]
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp (G.spaceMetric_ker_eq_span_clockForm x η hmetric)
  have hc0 : c = 0 := by
    simpa [hv, hηv] using congrArg (fun α : TangentSpace I x →L[ℝ] ℝ ↦ α v) hc
  rw [← hc, hc0, zero_smul]

/-- Pointwise uniqueness of the boost covector `η` at `x` satisfying `η(v) = 0` and
`h^♯(η) = v - v'`. -/
theorem boostCovectorAt_unique (G : GalileiManifold I M r n) {x : M} {v v' : TangentSpace I x}
    (hv : G.clockForm x ![v] = 1) {η₁ η₂ : TangentSpace I x →L[ℝ] ℝ} (h₁v : η₁ v = 0)
    (h₁s : G.sharp x η₁ = v - v') (h₂v : η₂ v = 0) (h₂s : G.sharp x η₂ = v - v') : η₁ = η₂ := by
  rw [← sub_eq_zero]; exact G.eq_zero_of_sharp_eq_zero_of_apply_eq_zero hv
    (by rw [G.sharp_sub, h₁s, h₂s, sub_self]) (by simp [h₁v, h₂v])

/-- The square linear operator `η ↦ h^♯(η) + η(v) v` from `T*_x M` to `T_x M` associated with a
unit timelike vector `v` at `x`. -/
def timelikeSharpOp (G : GalileiManifold I M r n) (x : M) (v : TangentSpace I x) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ G.sharp x η + η v • v
      map_add' := fun η₁ η₂ ↦ by simp [add_smul]; abel
      map_smul' := fun c η ↦ by simp [mul_smul, smul_add] }

@[simp] theorem timelikeSharpOp_apply (G : GalileiManifold I M r n) (x : M) (v : TangentSpace I x)
    (η : TangentSpace I x →L[ℝ] ℝ) : G.timelikeSharpOp x v η = G.sharp x η + η v • v := rfl

/-- When `τ(v) = 1`, `G.timelikeSharpOp x v` is bijective and hence a continuous linear
equivalence `T*_x M ≃L[ℝ] T_x M`. -/
def timelikeSharpEquiv (G : GalileiManifold I M r n) {x : M} {v : TangentSpace I x}
    (hv : G.clockForm x ![v] = 1) : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] TangentSpace I x := by
  have hinj : Function.Injective (G.timelikeSharpOp x v).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro η hη
    have hsum : G.sharp x η + η v • v = 0 := hη
    have hτ := congrArg (covectorAt G.clockForm x) hsum
    simp only [map_add, map_smul, covectorAt_apply, G.clockForm_sharp, hv, smul_eq_mul, mul_one,
      zero_add, map_zero] at hτ
    exact G.eq_zero_of_sharp_eq_zero_of_apply_eq_zero hv (by simpa [hτ] using hsum) hτ
  have hdim :
      Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = Module.finrank ℝ (TangentSpace I x) := by
    rw [← (LinearMap.toContinuousLinearMap :
      (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  have htop : LinearMap.range (G.timelikeSharpOp x v).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans hdim)
  exact ((LinearEquiv.ofInjective (G.timelikeSharpOp x v).toLinearMap hinj).trans
    (LinearEquiv.ofTop _ htop)).toContinuousLinearEquiv

@[simp]
theorem timelikeSharpEquiv_apply (G : GalileiManifold I M r n) {x : M} {v : TangentSpace I x}
    (hv : G.clockForm x ![v] = 1) (η : TangentSpace I x →L[ℝ] ℝ) :
    G.timelikeSharpEquiv hv η = G.sharp x η + η v • v := rfl

theorem timelikeSharpEquiv_symm_spacelike (G : GalileiManifold I M r n) {x : M}
    {v w : TangentSpace I x} (hv : G.clockForm x ![v] = 1) (hw : G.clockForm x ![w] = 0) :
    (G.timelikeSharpEquiv hv).symm w v = 0 ∧ G.sharp x ((G.timelikeSharpEquiv hv).symm w) = w := by
  set η := (G.timelikeSharpEquiv hv).symm w
  have heq : G.sharp x η + η v • v = w := (G.timelikeSharpEquiv hv).apply_symm_apply w
  have hτ := congrArg (covectorAt G.clockForm x) heq
  simp only [map_add, map_smul, covectorAt_apply, G.clockForm_sharp, hv, hw, smul_eq_mul, mul_one,
    zero_add] at hτ
  exact ⟨hτ, by simpa [hτ] using heq⟩

private theorem exists_local_cobasis_forms [T2Space M] [IsManifold I (r + 1) M]
    {r' : ℕ∞} (G : GalileiManifold I M r' n) (x₀ : M) :
    ∃ (W : Set M) (b : Module.Basis (Fin (n + 1)) ℝ E) (α : Fin (n + 1) → RoughForm I M ℝ 1),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ (extChartAt I x₀).source ∧ (∀ i, IsSmoothForm I r (α i)) ∧
      (∀ y ∈ W, ∀ w : E, ∀ i : Fin (n + 1),
        covectorAt (α i) y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w) =
          b.coord i w) := by
  classical
  let b : Module.Basis (Fin (n + 1)) ℝ E := Module.finBasisOfFinrankEq ℝ E G.dim_eq
  let z₀ : E := extChartAt I x₀ x₀; let U_E : Set E := I.symm ⁻¹' (chartAt H x₀).target
  have hU_E_open : IsOpen U_E := (chartAt H x₀).open_target.preimage I.continuous_symm
  have hU_E_inter : U_E ∩ range I = (extChartAt I x₀).target := by
    ext z; simp only [U_E, extChartAt_target, mem_inter_iff, mem_preimage]
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hU_E_open z₀ (by simp [U_E, z₀, extChartAt])
  let R' : ℝ := R / 2; have hR'_pos : 0 < R' := half_pos hR_pos; let bump : ContDiffBump z₀ :=
    { rIn := R' / 2, rOut := R', rIn_pos := half_pos hR'_pos, rIn_lt_rOut := half_lt_self hR'_pos }
  let K : Set M := (extChartAt I x₀).symm '' (Metric.closedBall z₀ R' ∩ range I)
  have hK_sub_tgt : Metric.closedBall z₀ R' ∩ range I ⊆ (extChartAt I x₀).target := by
    rw [← hU_E_inter]; exact inter_subset_inter_left _
      ((Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_ball)
  have hK_closed : IsClosed K := (((isCompact_closedBall z₀ R').inter_right
      I.isClosedEmbedding.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hK_sub_tgt)).isClosed
  let χ : Fin (n + 1) → M → ℝ := fun i y ↦ if y ∈ (extChartAt I x₀).source then
      bump (extChartAt I x₀ y) * b.coord i (extChartAt I x₀ y - z₀) else 0
  have hχ_smooth : ∀ i, ContMDiff I 𝓘(ℝ) (r + 1) (χ i) := by
    intro i y; let fE : E → ℝ := fun z ↦ bump z * b.coord i (z - z₀)
    have hfE : ContDiff ℝ (r + 1) fE := bump.contDiff.mul
      ((b.coord i).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
    by_cases hyK : y ∈ K
    · obtain ⟨z, hz, rfl⟩ := hyK
      have hysrc : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source :=
        (extChartAt I x₀).map_target (hK_sub_tgt hz)
      have hychart : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
        simpa only [extChartAt_source] using hysrc
      have hev : χ i =ᶠ[𝓝 ((extChartAt I x₀).symm z)] fE ∘ extChartAt I x₀ := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hysrc] with w hw
        dsimp only [χ, fE, Function.comp_apply]; simp only [hw, ↓reduceIte]
      exact ((hfE.contMDiff (n := r + 1)).contMDiffAt.comp _
        (contMDiffAt_extChartAt' hychart)).congr_of_eventuallyEq hev
    · have hev : χ i =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with w hw
        by_cases hwsrc : w ∈ (extChartAt I x₀).source
        · have hnotball : extChartAt I x₀ w ∉ Metric.closedBall z₀ R' := fun hmem ↦
            hw ⟨extChartAt I x₀ w, ⟨hmem, mem_range_self _⟩, (extChartAt I x₀).left_inv hwsrc⟩
          have hzero : bump (extChartAt I x₀ w) = 0 := Function.notMem_support.mp fun hsupp ↦
            hnotball (Metric.ball_subset_closedBall (bump.support_eq ▸ hsupp))
          dsimp only [χ]; simp only [hwsrc, ↓reduceIte, hzero, zero_mul]
        · dsimp only [χ]; simp only [hwsrc, ↓reduceIte]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  let W : Set M := (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' Metric.ball z₀ (R' / 2)
  have hW_open : IsOpen W := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) Metric.isOpen_ball
  refine ⟨W, b, fun i ↦ mextDeriv (RoughForm.ofFunction I (χ i)), hW_open,
    ⟨mem_extChartAt_source x₀, by simp [z₀, hR'_pos]⟩, inter_subset_left,
    fun i ↦ isSmoothForm_mextDeriv ((isSmoothForm_ofFunction_iff (n := r + 1) (f := χ i)).mpr
      (hχ_smooth i)) (by exact_mod_cast le_refl (r + 1)), fun y hy w i ↦ ?_⟩
  have hev : χ i =ᶠ[𝓝 y] fun u ↦ b.coord i (extChartAt I x₀ u - z₀) := by
    filter_upwards [hW_open.mem_nhds hy] with u hu; dsimp only [χ]
    simp only [hu.1, ↓reduceIte, bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hu.2),
      one_mul]
  have hychart : y ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hy.1
  rw [covectorAt_apply, mextDeriv_ofFunction_apply]
  change mvfderiv I (χ i) y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w) = b.coord i w
  let L : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap; let gE : E → ℝ := fun z ↦ L (z - z₀)
  have hchart_md : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x₀) y
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y) :=
    ((contMDiffAt_extChartAt' hychart).mdifferentiableAt (n := 1) one_ne_zero).hasMFDerivAt
  have hgE_fd : HasFDerivAt gE (L.comp (ContinuousLinearMap.id ℝ E)) (extChartAt I x₀ y) :=
    L.hasFDerivAt.comp (extChartAt I x₀ y)
      ((hasFDerivAt_id (extChartAt I x₀ y)).sub_const z₀)
  have hχ_md : HasMFDerivAt I 𝓘(ℝ, ℝ) (χ i) y
      ((L.comp (ContinuousLinearMap.id ℝ E)).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y)) :=
    (hgE_fd.hasMFDerivAt.comp y hchart_md).congr_of_eventuallyEq hev
  rw [mvfderiv_apply_eq_mfderiv_apply, hχ_md.mfderiv]
  have hclm := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (𝕜 := ℝ) hychart
  have heq : (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y)
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w) = w := by
    have h1 := congrArg (fun f : TangentSpace I y →L[ℝ] E ↦
      f ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w)) hclm
    exact h1.symm.trans
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_symmL (R := ℝ) hychart w)
  change L ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y)
    ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w)) = b.coord i w
  rw [heq]
  rfl

private theorem sharp_eq_sum_cobasis {r' : ℕ∞} (G : GalileiManifold I M r' n) {W : Set M}
    (b : Module.Basis (Fin (n + 1)) ℝ E) (α : Fin (n + 1) → RoughForm I M ℝ 1) {x₀ : M}
    (hα : ∀ y ∈ W, ∀ w : E, ∀ i : Fin (n + 1),
      covectorAt (α i) y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w) = b.coord i w)
    {y : M} (hyW : y ∈ W) (hyT : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (η : TangentSpace I y →L[ℝ] ℝ) :
    G.sharp y η = ∑ j : Fin (n + 1), (∑ i : Fin (n + 1),
        η ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y (b i)) *
          G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)) •
        (trivializationAt E (TangentSpace I) x₀).symmL ℝ y (b j) := by
  let T := trivializationAt E (TangentSpace I) x₀
  have hη : η = ∑ i : Fin (n + 1), η (T.symmL ℝ y (b i)) • covectorAt (α i) y := by
    ext u; conv_lhs => rw [(T.symmL_continuousLinearMapAt (R := ℝ) hyT u).symm,
      ← b.sum_repr (T.continuousLinearMapAt ℝ y u), map_sum, map_sum]
    simp only [map_smul, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change b.coord i (T.continuousLinearMapAt ℝ y u) * η (T.symmL ℝ y (b i)) =
      η (T.symmL ℝ y (b i)) * covectorAt (α i) y u
    rw [← hα y hyW (T.continuousLinearMapAt ℝ y u) i,
      T.symmL_continuousLinearMapAt (R := ℝ) hyT u, mul_comm]
  have hcoord : ∀ u : TangentSpace I y,
      u = ∑ j : Fin (n + 1), covectorAt (α j) y u • T.symmL ℝ y (b j) := fun u ↦ by
    conv_lhs => rw [(T.symmL_continuousLinearMapAt (R := ℝ) hyT u).symm,
      ← b.sum_repr (T.continuousLinearMapAt ℝ y u), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change T.symmL ℝ y (b.coord j (T.continuousLinearMapAt ℝ y u) • b j) =
      covectorAt (α j) y u • T.symmL ℝ y (b j)
    rw [map_smul, ← hα y hyW (T.continuousLinearMapAt ℝ y u) j,
      T.symmL_continuousLinearMapAt (R := ℝ) hyT u]
  change G.sharp y η = ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), η (T.symmL ℝ y (b i)) *
      G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)) • T.symmL ℝ y (b j)
  rw [hcoord (G.sharp y η)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [G.apply_sharp]
  conv_lhs => rw [hη]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
private lemma isManifold_of_le_succ {r' : ℕ∞} [IsManifold I (r' + 1) M] (hr' : r ≤ r') :
    IsManifold I (r + 1) M :=
  IsManifold.of_le (n := (r' : WithTop ℕ∞) + 1) (by exact_mod_cast add_le_add hr' le_rfl)

lemma contMDiffOn_spaceMetric_pair [T2Space M] {r' : ℕ∞} [IsManifold I (r' + 1) M]
    (hr' : r ≤ r') (G : GalileiManifold I M r' n) {W : Set M} (hW : IsOpen W)
    {α β : RoughForm I M ℝ 1} (hα : IsSmoothForm I r α) (hβ : IsSmoothForm I r β) :
    ContMDiffOn I 𝓘(ℝ, ℝ) r (fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y)) W := by
  have _ : IsManifold I (r + 1) M := isManifold_of_le_succ hr'
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro y₀ hy₀
  obtain ⟨W', b, α₀, hW'_open, hy₀W', hW'_src, hα₀_smooth, hα₀_coord⟩ :=
    G.exists_local_cobasis_forms (r := r') y₀
  let T := trivializationAt E (TangentSpace I) y₀
  have hW'_sub_T : W' ⊆ T.baseSet := fun y hy ↦ by
    simpa only [T, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hW'_src hy
  let W₀ := W ∩ W'
  have hW₀_open : IsOpen W₀ := hW.inter hW'_open
  have hcov_exp : ∀ (γ : RoughForm I M ℝ 1) {y : M}, y ∈ W' →
      covectorAt γ y =
        ∑ a : Fin (n + 1), covectorAt γ y (T.symmL ℝ y (b a)) • covectorAt (α₀ a) y := by
    intro γ y hyW'
    have hyT : y ∈ T.baseSet := hW'_sub_T hyW'
    ext u
    conv_lhs => rw [(T.symmL_continuousLinearMapAt (R := ℝ) hyT u).symm,
      ← b.sum_repr (T.continuousLinearMapAt ℝ y u), map_sum, map_sum]
    simp only [map_smul, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change b.coord a (T.continuousLinearMapAt ℝ y u) * covectorAt γ y (T.symmL ℝ y (b a)) =
      covectorAt γ y (T.symmL ℝ y (b a)) * covectorAt (α₀ a) y u
    rw [← hα₀_coord y hyW' (T.continuousLinearMapAt ℝ y u) a,
      T.symmL_continuousLinearMapAt (R := ℝ) hyT u, mul_comm]
  have hsum_on : ContMDiffOn I 𝓘(ℝ, ℝ) r
      (fun y ↦ ∑ a : Fin (n + 1), ∑ c : Fin (n + 1),
        covectorAt α y (T.symmL ℝ y (b a)) * covectorAt β y (T.symmL ℝ y (b c)) *
          G.spaceMetric y (covectorAt (α₀ a) y) (covectorAt (α₀ c) y)) W₀ := by
    refine contMDiffOn_sum fun a _ ↦ contMDiffOn_sum fun c _ ↦ ?_
    have hvec_a : ContMDiffOn I I.tangent r (fun y ↦ (T.symmL ℝ y (b a) : TangentBundle I M)) W₀ :=
      (symmL_contMDiffOn (I := I) (r := r) y₀ (b a)).mono (inter_subset_right.trans hW'_sub_T)
    have hvec_c : ContMDiffOn I I.tangent r (fun y ↦ (T.symmL ℝ y (b c) : TangentBundle I M)) W₀ :=
      (symmL_contMDiffOn (I := I) (r := r) y₀ (b c)).mono (inter_subset_right.trans hW'_sub_T)
    have h1 : ContMDiffOn I 𝓘(ℝ, ℝ) r (fun y ↦ covectorAt α y (T.symmL ℝ y (b a))) W₀ :=
      (contMDiffOn_form_apply_vector hW₀_open (((isSmoothForm_def r α).mp hα).contMDiffOn.mono
        inter_subset_left) hvec_a).congr fun _ _ ↦ covectorAt_apply α _ _
    have h2 : ContMDiffOn I 𝓘(ℝ, ℝ) r (fun y ↦ covectorAt β y (T.symmL ℝ y (b c))) W₀ :=
      (contMDiffOn_form_apply_vector hW₀_open (((isSmoothForm_def r β).mp hβ).contMDiffOn.mono
        inter_subset_left) hvec_c).congr fun _ _ ↦ covectorAt_apply β _ _
    have h3 : ContMDiffOn I 𝓘(ℝ, ℝ) r
        (fun y ↦ G.spaceMetric y (covectorAt (α₀ a) y) (covectorAt (α₀ c) y)) W₀ :=
      ((G.spaceMetric_smooth ((isSmoothForm_def r' _).mp (hα₀_smooth a)).contMDiffOn
        ((isSmoothForm_def r' _).mp (hα₀_smooth c)).contMDiffOn).of_le
        (WithTop.coe_le_coe.mpr hr')).mono (subset_univ _)
    exact contMDiffOn_mul_real (contMDiffOn_mul_real h1 h2) h3
  refine ((hsum_on y₀ ⟨hy₀, hy₀W'⟩).contMDiffAt
    (hW₀_open.mem_nhds ⟨hy₀, hy₀W'⟩)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  filter_upwards [hW'_open.mem_nhds hy₀W'] with y hyW'
  conv_lhs => rw [hcov_exp α hyW', hcov_exp β hyW']
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- If `ηForm` is a `C^r` `1`-form on an open set `U`, then `x ↦ h^♯_x(ηForm_x)` is a `C^r` vector
field on `U`. -/
theorem contMDiffOn_sharp_apply [T2Space M] {r' : ℕ∞} [IsManifold I (r' + 1) M] (hr' : r ≤ r')
    (G : GalileiManifold I M r' n) {U : Set M} (hU : IsOpen U) {ηForm : RoughForm I M ℝ 1}
    (hη : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (ηForm x)) U) :
    ContMDiffOn I I.tangent r (fun x ↦ (G.sharp x (covectorAt ηForm x) : TangentBundle I M)) U := by
  have _ : IsManifold I (r + 1) M := isManifold_of_le_succ hr'
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀ hx₀
  obtain ⟨W, b, α, hW_open, hx₀W, hW_src, hα_smooth, hα_coord⟩ :=
    G.exists_local_cobasis_forms (r := r) x₀
  let T := trivializationAt E (TangentSpace I) x₀
  have hW₀_open : IsOpen (U ∩ W) := hU.inter hW_open
  have hW_sub_T : W ⊆ T.baseSet := fun y hy ↦ by
    simpa only [T, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hW_src hy
  have hev : (fun x ↦ (G.sharp x (covectorAt ηForm x) : TangentBundle I M)) =ᶠ[𝓝 x₀]
      fun y ↦ TotalSpace.mk' E y (∑ j : Fin (n + 1), (∑ i : Fin (n + 1),
        covectorAt ηForm y (T.symmL ℝ y (b i)) *
          G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)) •
        T.symmL ℝ y (b j)) := by
    filter_upwards [hW₀_open.mem_nhds ⟨hx₀, hx₀W⟩] with y hy
    exact congrArg (TotalSpace.mk' E y)
      (G.sharp_eq_sum_cobasis b α hα_coord hy.2 (hW_sub_T hy.2) (covectorAt ηForm y))
  have hvec : ∀ j : Fin (n + 1),
      ContMDiffOn I I.tangent r (fun y ↦ (T.symmL ℝ y (b j) : TangentBundle I M)) (U ∩ W) :=
    fun j ↦ (symmL_contMDiffOn (I := I) (r := r) x₀ (b j)).mono (inter_subset_right.trans hW_sub_T)
  have hcoeff : ∀ i j : Fin (n + 1), ContMDiffOn I 𝓘(ℝ, ℝ) r
        (fun y ↦ covectorAt ηForm y (T.symmL ℝ y (b i)) *
          G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)) (U ∩ W) := fun i j ↦ by
    have h1 : ContMDiffOn I 𝓘(ℝ, ℝ) r
        (fun y ↦ covectorAt ηForm y (T.symmL ℝ y (b i))) (U ∩ W) :=
      (contMDiffOn_form_apply_vector hW₀_open (hη.mono inter_subset_left) (hvec i)).congr
        fun y _ ↦ covectorAt_apply ηForm y (T.symmL ℝ y (b i))
    have h2 : ContMDiffOn I 𝓘(ℝ, ℝ) r
        (fun y ↦ G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)) (U ∩ W) :=
      G.contMDiffOn_spaceMetric_pair hr' hW₀_open (hα_smooth i) (hα_smooth j)
    exact contMDiffOn_mul_real h1 h2
  have hsum : ContMDiffOn I I.tangent r (fun y ↦ TotalSpace.mk' E y (∑ j : Fin (n + 1),
        (∑ i : Fin (n + 1), covectorAt ηForm y (T.symmL ℝ y (b i)) *
          G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)) •
        T.symmL ℝ y (b j))) (U ∩ W) :=
    ContMDiffOn.sum_section fun j _ ↦ (contMDiffOn_sum fun i _ ↦ hcoeff i j).smul_section (hvec j)
  exact ((hsum x₀ ⟨hx₀, hx₀W⟩).contMDiffAt
    (hW₀_open.mem_nhds ⟨hx₀, hx₀W⟩)).congr_of_eventuallyEq hev |>.contMDiffWithinAt

/-- If `v` is a `C^r` unit timelike vector field on open `U` and `w` is a `C^r` vector field on `U`,
then `x ↦ ofCovectorAt ((G.timelikeSharpEquiv (hv x hx)).symm (w x))` is a `C^r` `1`-form on `U`. -/
theorem contMDiffOn_timelikeSharpEquiv_symm [T2Space M] {r' : ℕ∞} [IsManifold I (r' + 1) M]
    (hr' : r ≤ r') (G : GalileiManifold I M r' n) {U : Set M} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) {v w : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    (hws : ContMDiffOn I I.tangent r (fun x ↦ (w x : TangentBundle I M)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x
        (if hx : x ∈ U then ofCovectorAt ((G.timelikeSharpEquiv (hv x hx)).symm (w x))
         else 0)) U := by
  have _ : IsManifold I (r + 1) M := isManifold_of_le_succ hr'
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀ hx₀
  obtain ⟨W, b, α, hW_open, hx₀W, hW_src, hα_smooth, hα_coord⟩ :=
    G.exists_local_cobasis_forms (r := r) x₀
  let T := trivializationAt E (TangentSpace I) x₀
  let W₀ : Set M := U ∩ W
  have hW₀_open : IsOpen W₀ := hU.inter hW_open
  have hW_sub_T : W ⊆ T.baseSet := fun y hy ↦ by
    simpa only [T, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hW_src hy
  let g_mat (i j : Fin (n + 1)) (y : M) : ℝ :=
    G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)
  let v_coord (i : Fin (n + 1)) (y : M) : ℝ := b.coord i ((T ⟨y, v y⟩).2)
  let w_coord (j : Fin (n + 1)) (y : M) : ℝ := b.coord j ((T ⟨y, w y⟩).2)
  let A (y : M) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c j ↦ ∑ i : Fin (n + 1), (g_mat i j y + v_coord i y * v_coord j y) * c i
        map_add' := fun _ _ ↦ by ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hcoord_sm : ∀ {u : ∀ x : M, TangentSpace I x},
      ContMDiffOn I I.tangent r (fun x ↦ (u x : TangentBundle I M)) U →
      ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) r (fun y ↦ b.coord i ((T ⟨y, u y⟩).2)) W₀ := by
    intro u hus i y hy
    have hyT : ⟨y, u y⟩ ∈ T.source := T.mem_source.mpr (hW_sub_T hy.2)
    have hu_triv : ContMDiffAt I 𝓘(ℝ, E) r (fun z ↦ (T ⟨z, u z⟩).2) y :=
      contMDiffAt_snd.comp y
        (((T.contMDiffOn (n := (r : WithTop ℕ∞))).contMDiffAt (T.open_source.mem_nhds hyT)).comp y
          (hus.contMDiffAt (hU.mem_nhds hy.1)))
    exact (((b.coord i).toContinuousLinearMap.contDiff (n := r)).contDiffAt.comp_contMDiffAt
      hu_triv).contMDiffWithinAt
  have hA_smooth : ContMDiffOn I 𝓘(ℝ, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) r A W₀ := by
    let basisOp (i j : Fin (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun c k ↦ if k = j then c i else 0
          map_add' := fun _ _ ↦ by ext k; dsimp; by_cases hkj : k = j <;> simp [hkj]
          map_smul' := fun _ _ ↦ by ext k; dsimp; by_cases hkj : k = j <;> simp [hkj] }
    have hA_eq : A = fun y ↦ ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        (g_mat i j y + v_coord i y * v_coord j y) • basisOp i j := by ext y c j; simp [A, basisOp]
    rw [hA_eq]
    refine contMDiffOn_sum fun j _ ↦ contMDiffOn_sum fun i _ ↦ ?_
    have hg_sm : ContMDiffOn I 𝓘(ℝ, ℝ) r (g_mat i j) W₀ :=
      G.contMDiffOn_spaceMetric_pair hr' hW₀_open (hα_smooth i) (hα_smooth j)
    have hvv_sm : ContMDiffOn I 𝓘(ℝ, ℝ) r (fun y ↦ v_coord i y * v_coord j y) W₀ :=
      contMDiffOn_mul_real (hcoord_sm hvs i) (hcoord_sm hvs j)
    exact (hg_sm.add hvv_sm).smul
      (contMDiffOn_const (I := I) (I' := 𝓘(ℝ, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)))
        (n := r) (c := basisOp i j))
  have hvec_exp : ∀ {y : M} (hyT : y ∈ T.baseSet) (u : TangentSpace I y),
      u = ∑ j : Fin (n + 1), b.coord j ((T ⟨y, u⟩).2) • T.symmL ℝ y (b j) := fun {y} hyT u ↦ by
    have hu : u = T.symmL ℝ y ((T ⟨y, u⟩).2) := by
      rw [← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hyT, T.symmL_continuousLinearMapAt hyT]
    conv_lhs => rw [hu, ← b.sum_repr ((T ⟨y, u⟩).2), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Module.Basis.coord_apply]
  have hAction : ∀ {y : M} (hyW : y ∈ W) (hyT : y ∈ T.baseSet) (c : Fin (n + 1) → ℝ),
      G.timelikeSharpOp y (v y) (∑ i : Fin (n + 1), c i • covectorAt (α i) y) =
        ∑ j : Fin (n + 1), A y c j • T.symmL ℝ y (b j) := by
    intro y hyW hyT c
    let η : TangentSpace I y →L[ℝ] ℝ := ∑ i : Fin (n + 1), c i • covectorAt (α i) y
    have hη_coord : ∀ i, η (T.symmL ℝ y (b i)) = c i := fun i ↦ by
      simp only [η, T, sum_apply, smul_apply, smul_eq_mul, hα_coord y hyW (b i),
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hηv : η (v y) = ∑ i : Fin (n + 1), c i * v_coord i y := by
      conv_lhs => rw [hvec_exp hyT (v y), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, hη_coord i, mul_comm]
    rw [timelikeSharpOp_apply, G.sharp_eq_sum_cobasis b α hα_coord hyW hyT η]
    have hηv' : η (v y) = ∑ i : Fin (n + 1), c i * v_coord i y := hηv
    conv_lhs => rw [hvec_exp hyT (v y), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul, ← add_smul]; congr 1
    simp only [A, g_mat, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have hsum_left :
        (∑ i : Fin (n + 1), η (T.symmL ℝ y (b i)) *
          G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y)) +
        η (∑ k : Fin (n + 1), (b.coord k) ((T ⟨y, v y⟩).2) • T.symmL ℝ y (b k)) *
          (b.coord j) ((T ⟨y, v y⟩).2) =
        ∑ i : Fin (n + 1),
          (G.spaceMetric y (covectorAt (α i) y) (covectorAt (α j) y) +
            (b.coord i) ((T ⟨y, v y⟩).2) * (b.coord j) ((T ⟨y, v y⟩).2)) * c i := by
      rw [← hvec_exp hyT (v y), hηv']
      simp only [v_coord, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hη_coord i]; ring
    exact hsum_left
  have hA_inv : ∀ y ∈ W₀, (A y).IsInvertible := by
    intro y hy; have hinj : Function.Injective (A y).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      have hc' : A y c = 0 := hc
      have hop0 : G.timelikeSharpOp y (v y) (∑ i, c i • covectorAt (α i) y) = 0 := by
        rw [hAction hy.2 (hW_sub_T hy.2) c, hc']; simp
      have hη0 : (∑ i : Fin (n + 1), c i • covectorAt (α i) y) = 0 :=
        (G.timelikeSharpEquiv (hv y hy.1)).injective (by simpa [timelikeSharpEquiv_apply]
          using hop0)
      ext i
      have hpt := congrArg (fun η : TangentSpace I y →L[ℝ] ℝ ↦ η (T.symmL ℝ y (b i))) hη0
      simp only [T, sum_apply, smul_apply, smul_eq_mul, hα_coord y hy.2 (b i),
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hpt
      simpa using hpt
    let eA : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      (LinearEquiv.ofBijective (A y).toLinearMap ⟨hinj, by
        rw [← LinearMap.range_eq_top]
        exact Submodule.eq_top_of_finrank_eq
          (LinearMap.finrank_range_of_inj hinj)⟩).toContinuousLinearEquiv
    have heA : (eA : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) = A y := by ext c j; rfl
    exact ⟨eA, heA⟩
  have hA_inv_smooth : ContMDiffOn I 𝓘(ℝ, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) r
      (fun y ↦ (A y).inverse) W₀ := fun y hy ↦
    ((hA_inv y hy).contDiffAt_map_inverse (n := r)).contMDiffAt.comp_contMDiffWithinAt y
      (hA_smooth y hy)
  let c_sol (y : M) : Fin (n + 1) → ℝ := (A y).inverse (fun j ↦ w_coord j y)
  have hw_vec_sm : ContMDiffOn I 𝓘(ℝ, Fin (n + 1) → ℝ) r
      (fun y (j : Fin (n + 1)) ↦ w_coord j y) W₀ := by
    have heq : (fun y (j : Fin (n + 1)) ↦ w_coord j y) =
        fun y ↦ ∑ j : Fin (n + 1), w_coord j y • Pi.single j (1 : ℝ) := by
      ext y j; simp [Pi.single_apply]
    rw [heq]
    refine contMDiffOn_sum fun j _ ↦ fun y hy ↦ ?_
    exact (hcoord_sm hws j y hy).smul
      (contMDiffAt_const (I := I) (I' := 𝓘(ℝ, Fin (n + 1) → ℝ)) (n := r)
        (c := (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ))).contMDiffWithinAt
  have hc_sol_smooth : ∀ i, ContMDiffOn I 𝓘(ℝ) r (fun y ↦ c_sol y i) W₀ := fun i y hy ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).contDiff.contMDiff
      (n := r)).contMDiffAt.comp_contMDiffWithinAt y
      ((hA_inv_smooth y hy).clm_apply (hw_vec_sm y hy))
  have hev : (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x
      (if hx : x ∈ U then ofCovectorAt ((G.timelikeSharpEquiv (hv x hx)).symm (w x))
       else 0)) =ᶠ[𝓝 x₀]
      fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (∑ i : Fin (n + 1), c_sol y i • α i y) := by
    filter_upwards [hW₀_open.mem_nhds ⟨hx₀, hx₀W⟩] with y hy; simp only [hy.1, ↓reduceDIte]; congr 1
    have hsum_form : (∑ i : Fin (n + 1), c_sol y i • α i) y =
        ∑ i : Fin (n + 1), c_sol y i • α i y := Finset.sum_apply _ _ _
    rw [← hsum_form, ← ofCovectorAt_covectorAt (∑ i : Fin (n + 1), c_sol y i • α i) y]; congr 1
    apply (G.timelikeSharpEquiv (hv y hy.1)).symm_apply_eq.mpr
    have hAc : A y (c_sol y) = fun j ↦ w_coord j y := by
      obtain ⟨eA, heA⟩ := hA_inv y hy
      simp [c_sol, ← heA]
    have hcov_eq : covectorAt (∑ i : Fin (n + 1), c_sol y i • α i) y =
        ∑ i : Fin (n + 1), c_sol y i • covectorAt (α i) y := by ext u; simp
    rw [hcov_eq]
    change w y = G.timelikeSharpOp y (v y) (∑ i : Fin (n + 1), c_sol y i • covectorAt (α i) y)
    rw [hAction hy.2 (hW_sub_T hy.2) (c_sol y), hAc]
    exact hvec_exp (hW_sub_T hy.2) (w y)
  have hsum_sec : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (∑ i : Fin (n + 1), c_sol y i • α i y)) W₀ :=
    ContMDiffOn.sum_section fun i _ ↦
      (hc_sol_smooth i).smul_section ((isSmoothForm_def r _).mp (hα_smooth i)).contMDiffOn
  exact ((hsum_sec x₀ ⟨hx₀, hx₀W⟩).contMDiffAt
    (hW₀_open.mem_nhds ⟨hx₀, hx₀W⟩)).congr_of_eventuallyEq hev |>.contMDiffWithinAt

/-- Existence and uniqueness of the `C^r` boost covector `1`-form `β` on an open set `U`
connecting any two `C^r` unit timelike vector fields `v, v'` on `U`: `β(v) = 0` and
`h^♯(β) = v - v'`. -/
theorem exists_boostFormOn [T2Space M] [IsManifold I ((r + 1) + 1) M]
    (G : GalileiManifold I M (r + 1) n) {U : Set M} (hU : IsOpen U)
    {v v' : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U)
    (hv' : G.IsUnitTimelikeOn v' U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    (hv's : ContMDiffOn I I.tangent r (fun x ↦ (v' x : TangentBundle I M)) U) :
    ∃ β : RoughForm I M ℝ 1, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (β x)) U ∧
      (∀ x ∈ U, β x ![v x] = 0 ∧ G.sharp x (covectorAt β x) = v x - v' x) ∧
      (∀ {x : M} {η : TangentSpace I x →L[ℝ] ℝ}, x ∈ U → η (v x) = 0 →
        G.sharp x η = v x - v' x → η = covectorAt β x) := by
  classical
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have _ : IsManifold I ((r + 1 : ℕ∞) + 1) M := by push_cast at *; infer_instance
  have _ : IsManifold I (r + 1) M :=
    IsManifold.of_le (n := ((r + 1 : ℕ∞) + 1)) (by push_cast; exact le_self_add)
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let β : RoughForm I M ℝ 1 := fun x ↦
    if hx : x ∈ U then ofCovectorAt ((G.timelikeSharpEquiv (hv x hx)).symm (v x - v' x)) else 0
  have hβ_eq : ∀ (x : M) (hx : x ∈ U),
      covectorAt β x = (G.timelikeSharpEquiv (hv x hx)).symm (v x - v' x) := fun x hx ↦ by
    ext w; dsimp only [β]
    simp only [covectorAt_apply, hx, ↓reduceDIte, ofCovectorAt_apply, Matrix.cons_val_zero]
  have hsp : ∀ (x : M) (hx : x ∈ U), G.clockForm x ![v x - v' x] = 0 := fun x hx ↦ by
    rw [← covectorAt_apply, map_sub, covectorAt_apply, covectorAt_apply, hv x hx, hv' x hx]
    ring
  refine ⟨β, G.contMDiffOn_timelikeSharpEquiv_symm le_self_add hU hv hvs (hvs.sub_section hv's),
    fun x hx ↦ ?_, fun {x _} hx hηv hηs ↦ ?_⟩
  · have hspec := G.timelikeSharpEquiv_symm_spacelike (hv x hx) (hsp x hx)
    dsimp only [β]; simp only [hx, ↓reduceDIte, ofCovectorAt_apply, Matrix.cons_val_zero]
    exact ⟨hspec.1, by rw [hβ_eq x hx]; exact hspec.2⟩
  · have hspec := G.timelikeSharpEquiv_symm_spacelike (hv x hx) (hsp x hx)
    rw [hβ_eq x hx]; exact G.boostCovectorAt_unique (hv x hx) hηv hηs hspec.1 hspec.2

/-- Local orthonormal spatial frame completion around any point `x₀ ∈ U` for a `C^r` unit
timelike vector field `v` on open `U`. -/
theorem exists_localGalileiFrameOn [T2Space M] [IsManifold I (r + 1) M]
    (G : GalileiManifold I M r n) {U : Set M} (hU : IsOpen U)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (W : Set M) (F : LocalGalileiFrame G W), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ F.timelike = v := by
  classical
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let T := trivializationAt E (TangentSpace I) x₀; let W₀ : Set M := U ∩ T.baseSet
  have hW₀_open : IsOpen W₀ := hU.inter T.open_baseSet
  have hx₀W₀ : x₀ ∈ W₀ := ⟨hx₀, FiberBundle.mem_baseSet_trivializationAt' x₀⟩
  let hInner (y : M) (X Y : TangentSpace I y) : ℝ :=
    if hy : y ∈ U then ((G.timelikeSharpEquiv (hv y hy)).symm X) Y else 0
  have hhInner_smooth : ∀ {W' : Set M} (hW' : IsOpen W') (hW'U : W' ⊆ U)
      {X Y : ∀ y : M, TangentSpace I y},
      ContMDiffOn I I.tangent r (fun y ↦ (X y : TangentBundle I M)) W' →
      ContMDiffOn I I.tangent r (fun y ↦ (Y y : TangentBundle I M)) W' →
      ContMDiffOn I 𝓘(ℝ) r (fun y ↦ hInner y (X y) (Y y)) W' := fun hW' hW'U X Y hX hY ↦
    (contMDiffOn_form_apply_vector hW' (G.contMDiffOn_timelikeSharpEquiv_symm le_rfl hW'
      (fun y hy ↦ hv y (hW'U hy)) (hvs.mono hW'U) hX) hY).congr fun y hy ↦ by
      simp only [hInner, hy, hW'U hy, ↓reduceDIte, ofCovectorAt_apply, Matrix.cons_val_zero]
  have hhInner_symm : ∀ {y : M} (hy : y ∈ U) {X Y : TangentSpace I y},
      G.clockForm y ![X] = 0 → G.clockForm y ![Y] = 0 → hInner y X Y = hInner y Y X := by
    intro y hy X Y hX hY; have hX' := G.timelikeSharpEquiv_symm_spacelike (hv y hy) hX
    have hY' := G.timelikeSharpEquiv_symm_spacelike (hv y hy) hY
    dsimp only [hInner]; simp only [hy, ↓reduceDIte]
    conv_lhs => rw [← hY'.2, G.apply_sharp, G.spaceMetric_symm y, ← G.apply_sharp, hX'.2]
  have hhInner_pos : ∀ {y : M} (hy : y ∈ U) {X : TangentSpace I y},
      G.clockForm y ![X] = 0 → X ≠ 0 → 0 < hInner y X X := by
    intro y hy X hX hXne; have hX' := G.timelikeSharpEquiv_symm_spacelike (hv y hy) hX
    dsimp only [hInner]; simp only [hy, ↓reduceDIte]
    have h1 := G.apply_sharp y ((G.timelikeSharpEquiv (hv y hy)).symm X)
      ((G.timelikeSharpEquiv (hv y hy)).symm X)
    rw [hX'.2] at h1; refine lt_of_le_of_ne (h1 ▸ G.spaceMetric_nonneg y _) fun h0 ↦ hXne ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (G.spaceMetric_ker_eq_span_clockForm y
      ((G.timelikeSharpEquiv (hv y hy)).symm X) (h1.symm.trans h0.symm))
    have hc0 : c = 0 := by
      simpa [covectorAt_apply, hv y hy, hX'.1] using
        congrArg (fun α : TangentSpace I y →L[ℝ] ℝ ↦ α (v y)) hc
    have heta0 : (G.timelikeSharpEquiv (hv y hy)).symm X = 0 := by rw [← hc, hc0, zero_smul]
    rw [← hX'.2, heta0, G.sharp_zero]
  have hker_dim : Module.finrank ℝ (LinearMap.ker (covectorAt G.clockForm x₀).toLinearMap) = n := by
    have hsurj : LinearMap.range (covectorAt G.clockForm x₀).toLinearMap = ⊤ :=
      Submodule.eq_top_iff'.mpr fun c ↦ ⟨c • v x₀, by simp [hv x₀ hx₀]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (covectorAt G.clockForm x₀).toLinearMap
    rw [hsurj, finrank_top, Module.finrank_self] at hrk
    change 1 + Module.finrank ℝ _ = Module.finrank ℝ E at hrk; rw [G.dim_eq] at hrk; omega
  let w₀ : Module.Basis (Fin n) ℝ (LinearMap.ker (covectorAt G.clockForm x₀).toLinearMap) :=
    Module.finBasisOfFinrankEq ℝ _ hker_dim
  let u₀ (a : Fin n) : E := (T ⟨x₀, (w₀ a : TangentSpace I x₀)⟩).2
  let X₀ (a : Fin n) (y : M) : TangentSpace I y :=
    T.symmL ℝ y (u₀ a) - G.clockForm y ![T.symmL ℝ y (u₀ a)] • v y
  have hX₀_smooth : ∀ a, ContMDiffOn I I.tangent r (fun y ↦ (X₀ a y : TangentBundle I M)) W₀ := by
    intro a
    have hsymm : ContMDiffOn I I.tangent r (fun y ↦ (T.symmL ℝ y (u₀ a) : TangentBundle I M)) W₀ :=
      (symmL_contMDiffOn (I := I) (r := r) x₀ (u₀ a)).mono inter_subset_right
    have hclock_r : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (G.clockForm z)) W₀ :=
      ((isSmoothForm_def _ _).mp G.clockForm_smooth).contMDiffOn.mono (subset_univ _)
    exact hsymm.sub_section ((contMDiffOn_form_apply_vector hW₀_open hclock_r hsymm).smul_section
      (hvs.mono inter_subset_left))
  have hX₀_sp : ∀ a, ∀ y ∈ W₀, G.clockForm y ![X₀ a y] = 0 := fun a y hy ↦ by
    dsimp [X₀]; rw [← covectorAt_apply, map_sub, map_smul, covectorAt_apply, covectorAt_apply,
      hv y hy.1]; ring
  have hX₀_at : ∀ a, X₀ a x₀ = (w₀ a : TangentSpace I x₀) := by
    intro a; have hx₀T : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hsymm_self : T.symmL ℝ x₀ (u₀ a) = (w₀ a : TangentSpace I x₀) := by
      dsimp only [u₀]
      rw [← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hx₀T, T.symmL_continuousLinearMapAt hx₀T]
    have h0 : G.clockForm x₀ ![(w₀ a : TangentSpace I x₀)] = 0 := by
      rw [← covectorAt_apply]; exact (w₀ a).2
    dsimp only [X₀]; rw [hsymm_self, h0, zero_smul, sub_zero]
  have hGS : ∀ k (hk : k ≤ n), ∃ (W_k : Set M) (e_k : Fin k → ∀ y : M, TangentSpace I y),
        IsOpen W_k ∧ x₀ ∈ W_k ∧ W_k ⊆ W₀ ∧
        (∀ i, ContMDiffOn I I.tangent r (fun y ↦ (e_k i y : TangentBundle I M)) W_k) ∧
        (∀ i, ∀ y ∈ W_k, G.clockForm y ![e_k i y] = 0) ∧
        (∀ y ∈ W_k, ∀ i j : Fin k, hInner y (e_k i y) (e_k j y) = if i = j then 1 else 0) ∧
        (∀ i : Fin k, e_k i x₀ ∈ Submodule.span ℝ
          (Set.range fun j : Fin k ↦ (w₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : TangentSpace I x₀)))
            := by
    intro k; induction k with
    | zero => intro _; exact ⟨W₀, Fin.elim0, hW₀_open, hx₀W₀, Subset.rfl, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk; obtain ⟨W_k, e_k, hWk_open, hx₀Wk, hWk_sub, hek_sm, hek_sp, hek_orth, hek_span⟩ :=
        ih (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩; let u (y : M) : TangentSpace I y :=
        X₀ idx y - ∑ i : Fin k, hInner y (X₀ idx y) (e_k i y) • e_k i y
      have hu_sm : ContMDiffOn I I.tangent r (fun y ↦ (u y : TangentBundle I M)) W_k :=
        (hX₀_smooth idx |>.mono hWk_sub).sub_section (ContMDiffOn.sum_section fun i _ ↦
          (hhInner_smooth hWk_open (hWk_sub.trans inter_subset_left)
            (hX₀_smooth idx |>.mono hWk_sub) (hek_sm i)).smul_section (hek_sm i))
      have hu_sp : ∀ y ∈ W_k, G.clockForm y ![u y] = 0 := fun y hy ↦ by
        dsimp [u]; rw [← covectorAt_apply, map_sub, map_sum, covectorAt_apply,
          hX₀_sp idx y (hWk_sub hy)]; simp [hek_sp _ y hy]
      have hu_ne : u x₀ ≠ 0 := by
        intro hu0; have hmem_span : (w₀ idx : TangentSpace I x₀) ∈ Submodule.span ℝ
            (Set.range fun j : Fin k ↦ (w₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ :
              TangentSpace I x₀)) := by
          rw [← hX₀_at idx, sub_eq_zero.mp hu0]
          exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hek_span i)
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem_span
        have hc' : ∑ j : Fin k, c j • w₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ =
            w₀ idx := Subtype.ext (by simpa using hc)
        let d : Fin n → ℝ := fun a ↦
          if ha : a.1 < k then c ⟨a.1, ha⟩ else if a = idx then -1 else 0
        have hd_sum : ∑ a : Fin n, d a • w₀ a = 0 := by
          have hsplit : ∑ a : Fin n, d a • w₀ a =
              (∑ j : Fin k, c j • w₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩) +
                (-1 : ℝ) • w₀ idx := by
            rw [← Finset.sum_subset (Finset.subset_univ
              (insert idx (Finset.univ.image fun j : Fin k ↦
                (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ : Fin n))))]
            · rw [Finset.sum_insert (by
                  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, idx]
                  intro j hj; have hj_eq := congrArg Fin.val hj; dsimp at hj_eq; omega),
                Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))]
              have hidx : d idx = -1 := by
                dsimp only [d, idx]; rw [dite_eq_right (lt_irrefl k), ite_eq_left rfl]
              rw [hidx, add_comm]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : d ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ = c j := by
                dsimp only [d]; rw [dite_eq_left j.2]
              rw [hj]
            · intro a _ ha_not
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
                not_or, not_exists] at ha_not
              have hnotlt : ¬ a.1 < k := fun hlt ↦ ha_not.2 ⟨a.1, hlt⟩ (Fin.ext rfl)
              dsimp only [d]; rw [dite_eq_right hnotlt, ite_eq_right ha_not.1, zero_smul]
          rw [hsplit, hc', neg_one_smul, add_neg_cancel]
        have hd_idx := Fintype.linearIndependent_iff.mp w₀.linearIndependent d hd_sum idx
        dsimp only [d, idx] at hd_idx; rw [dite_eq_right (lt_irrefl k), ite_eq_left rfl] at hd_idx
        norm_num at hd_idx
      have hnorm_pos₀ : 0 < hInner x₀ (u x₀) (u x₀) :=
        hhInner_pos (hWk_sub hx₀Wk).1 (hu_sp x₀ hx₀Wk) hu_ne
      have hnorm_sm : ContMDiffOn I 𝓘(ℝ) r (fun y ↦ hInner y (u y) (u y)) W_k :=
        hhInner_smooth hWk_open (hWk_sub.trans inter_subset_left) hu_sm hu_sm
      obtain ⟨V_open, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
        (isOpen_lt (continuous_const (y := (0 : ℝ)))
          (continuousOn_iff_continuous_domRestrict.mp hnorm_sm.continuousOn))
      dsimp only [Set.domRestrict] at hV_eq; let W_next : Set M := W_k ∩ V_open
      have hWnext_pos : ∀ y ∈ W_next, 0 < hInner y (u y) (u y) := fun y hy ↦ by
        have hmem : (⟨y, hy.1⟩ : W_k) ∈ Subtype.val ⁻¹' V_open := hy.2; rwa [hV_eq] at hmem
      have hx₀Wnext : x₀ ∈ W_next := ⟨hx₀Wk, by
        have hmem : (⟨x₀, hx₀Wk⟩ : W_k) ∈ {z : W_k | 0 < hInner z.1 (u z.1) (u z.1)} := hnorm_pos₀
        rwa [← hV_eq] at hmem⟩
      let e_next : Fin (k + 1) → ∀ y : M, TangentSpace I y :=
        Fin.snoc e_k (fun y ↦ (Real.sqrt (hInner y (u y) (u y)))⁻¹ • u y)
      refine ⟨W_next, e_next, hWk_open.inter hV_open, hx₀Wnext,
        inter_subset_left.trans hWk_sub, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [e_next, Fin.snoc_last]
          have hinv_sm : ContMDiffOn I 𝓘(ℝ) r
              (fun y ↦ (Real.sqrt (hInner y (u y) (u y)))⁻¹) W_next := fun y hy ↦
            (((ContDiffAt.sqrt contDiffAt_id (ne_of_gt (hWnext_pos y hy))).inv
              (ne_of_gt (Real.sqrt_pos.mpr (hWnext_pos y hy)))).contMDiffAt.comp y
              ((hnorm_sm y hy.1).contMDiffAt (hWk_open.mem_nhds hy.1))).contMDiffWithinAt
          exact hinv_sm.smul_section (hu_sm.mono inter_subset_left)
        · simp only [e_next, Fin.snoc_castSucc]; exact (hek_sm j).mono inter_subset_left
      · intro i y hy; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [e_next, Fin.snoc_last]
          rw [← covectorAt_apply G.clockForm y ((Real.sqrt _)⁻¹ • u y), map_smul,
            covectorAt_apply, hu_sp y hy.1, smul_zero]
        · simp only [e_next, Fin.snoc_castSucc]; exact hek_sp j y hy.1
      · intro y hy i j; have hyU : y ∈ U := (hWk_sub hy.1).1
        have hInner_smul : ∀ (c : ℝ) (X Y : TangentSpace I y), hInner y (c • X) Y = c * hInner y X Y
            := fun c X Y ↦ by
          dsimp only [hInner]; simp only [hyU, ↓reduceDIte, map_smul, smul_apply, smul_eq_mul]
        have hu_orth : ∀ m : Fin k, hInner y (u y) (e_k m y) = 0 := by
          intro m; rw [hhInner_symm hyU (hu_sp y hy.1) (hek_sp m y hy.1)]
          have hlin : hInner y (e_k m y) (u y) = hInner y (e_k m y) (X₀ idx y) -
                ∑ l : Fin k, hInner y (X₀ idx y) (e_k l y) * hInner y (e_k m y) (e_k l y) := by
            dsimp only [hInner, u]; simp only [hyU, ↓reduceDIte, map_sub, map_sum, sub_right_inj]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]
          rw [hlin, hhInner_symm hyU (hek_sp m y hy.1) (hX₀_sp idx y (hWk_sub hy.1))]
          simp [hek_orth y hy.1]
        have hu_sc_sp : G.clockForm y ![(Real.sqrt (hInner y (u y) (u y)))⁻¹ • u y] = 0 := by
          rw [← covectorAt_apply G.clockForm y ((Real.sqrt _)⁻¹ • u y), map_smul,
            covectorAt_apply, hu_sp y hy.1, smul_zero]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [e_next, Fin.snoc_last, ↓reduceIte]; have hpos := hWnext_pos y hy
          rw [hInner_smul, hhInner_symm hyU (hu_sp y hy.1) hu_sc_sp, hInner_smul,
            ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos),
            inv_mul_cancel₀ (ne_of_gt hpos)]
        · simp only [e_next, Fin.snoc_last, Fin.snoc_castSucc, Ne.symm (Fin.castSucc_ne_last j'),
            ↓reduceIte]; rw [hInner_smul, hu_orth j', mul_zero]
        · simp only [e_next, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
          rw [hhInner_symm hyU (hek_sp i' y hy.1) hu_sc_sp, hInner_smul, hu_orth i', mul_zero]
        · simp only [e_next, Fin.snoc_castSucc, Fin.castSucc_inj]; exact hek_orth y hy.1 i' j'
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [e_next, Fin.snoc_last]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
          · rw [hX₀_at idx]; exact Submodule.subset_span ⟨Fin.last k, rfl⟩
          · exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
              (Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨Fin.castSucc l, rfl⟩) (hek_span m))
        · simp only [e_next, Fin.snoc_castSucc]
          exact Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨Fin.castSucc l, rfl⟩) (hek_span j)
  obtain ⟨W_n, e_n, hWn_open, hx₀Wn, hWn_sub, hen_sm, hen_sp, hen_orth, _⟩ := hGS n le_rfl
  refine ⟨W_n,
    { isOpen := hWn_open
      timelike := v
      timelike_smooth := hvs.mono (hWn_sub.trans inter_subset_left)
      spacelike := e_n
      spacelike_smooth := hen_sm
      timelike_unit := fun y hy ↦ hv y (hWn_sub hy).1
      spaceMetric_eq := fun y hy α β ↦ ?_ },
    hWn_open, hx₀Wn, hWn_sub.trans inter_subset_left, rfl⟩
  have hyU : y ∈ U := (hWn_sub hy).1
  let η_sp (a : Fin n) : TangentSpace I y →L[ℝ] ℝ :=
    (G.timelikeSharpEquiv (hv y hyU)).symm (e_n a y)
  have hη_spec : ∀ a : Fin n, η_sp a (v y) = 0 ∧ G.sharp y (η_sp a) = e_n a y := fun a ↦
    G.timelikeSharpEquiv_symm_spacelike (hv y hyU) (hen_sp a y hy)
  have hη_dual : ∀ a b : Fin n, η_sp a (e_n b y) = if a = b then 1 else 0 := fun a b ↦ by
    have h1 := hen_orth y hy a b; dsimp only [hInner] at h1; simpa only [hyU, ↓reduceDIte] using h1
  let cov_fam : Option (Fin n) → (TangentSpace I y →L[ℝ] ℝ) :=
    fun i ↦ Option.elim i (covectorAt G.clockForm y) η_sp
  have hcov_li : LinearIndependent ℝ cov_fam := by
    rw [Fintype.linearIndependent_iff]; intro c hc; have hc0 : c none = 0 := by
      have hv_eval := congrArg (fun γ : TangentSpace I y →L[ℝ] ℝ ↦ γ (v y)) hc
      rw [sum_apply, Fintype.sum_option] at hv_eval
      simpa [cov_fam, hv y hyU, (hη_spec _).1] using hv_eval
    intro i; cases i with
    | none => exact hc0
    | some a =>
      have ha_eval := congrArg (fun γ : TangentSpace I y →L[ℝ] ℝ ↦ γ (e_n a y)) hc
      rw [sum_apply, Fintype.sum_option] at ha_eval
      simpa [cov_fam, hen_sp a y hy, hη_dual] using ha_eval
  have hdim_dual : Fintype.card (Option (Fin n)) = Module.finrank ℝ (TangentSpace I y →L[ℝ] ℝ) := by
    rw [Fintype.card_option, Fintype.card_fin, ← (LinearMap.toContinuousLinearMap :
      (TangentSpace I y →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I y →L[ℝ] ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
    change n + 1 = Module.finrank ℝ E; exact G.dim_eq.symm
  let b_cov : Module.Basis (Option (Fin n)) ℝ (TangentSpace I y →L[ℝ] ℝ) :=
    Module.Basis.mk hcov_li (le_of_eq (hcov_li.span_eq_top_of_card_eq_finrank hdim_dual).symm)
  have hα_exp : α = b_cov.repr α none • covectorAt G.clockForm y +
      ∑ a : Fin n, b_cov.repr α (some a) • η_sp a := by
    conv_lhs => rw [← b_cov.sum_repr α, Fintype.sum_option]
    simp only [b_cov, Module.Basis.mk_apply, cov_fam, Option.elim_none, Option.elim_some]
  have hβ_exp : β = b_cov.repr β none • covectorAt G.clockForm y +
      ∑ a : Fin n, b_cov.repr β (some a) • η_sp a := by
    conv_lhs => rw [← b_cov.sum_repr β, Fintype.sum_option]
    simp only [b_cov, Module.Basis.mk_apply, cov_fam, Option.elim_none, Option.elim_some]
  have hτ_right : ∀ γ : TangentSpace I y →L[ℝ] ℝ,
      G.spaceMetric y γ (covectorAt G.clockForm y) = 0 :=
    fun γ ↦ by rw [G.spaceMetric_symm, G.spaceMetric_clockForm]
  have hmetric_η : ∀ a b : Fin n, G.spaceMetric y (η_sp a) (η_sp b) = if a = b then 1 else 0 :=
    fun a b ↦ by
      rw [← G.apply_sharp, (hη_spec a).2, hη_dual b a]; by_cases hab : a = b <;> simp [hab, eq_comm]
  rw [hα_exp, hβ_exp]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    G.spaceMetric_clockForm, hτ_right, covectorAt_apply, hen_sp _ y hy, mul_zero, zero_add,
    Finset.sum_const_zero, map_sum, sum_apply, Finset.mul_sum]
  calc ∑ b : Fin n, ∑ a : Fin n,
        b_cov.repr β (some b) * (b_cov.repr α (some a) * G.spaceMetric y (η_sp a) (η_sp b))
      = ∑ b : Fin n, b_cov.repr α (some b) * b_cov.repr β (some b) :=
        Finset.sum_congr rfl fun b _ ↦ by simp [hmetric_η, mul_comm]
    _ = ∑ a : Fin n, ∑ j : Fin n,
          (∑ i : Fin n, b_cov.repr α (some i) * η_sp i (e_n a y)) *
            (b_cov.repr β (some j) * η_sp j (e_n a y)) := by
        simp only [hη_dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]

/-- Existence of a local smooth Galilei frame around any point `x₀ : M`. -/
theorem exists_local_smooth_frame [T2Space M] [IsManifold I (r + 1 + 1) M]
    (G : GalileiManifold I M (r + 1) n) (x₀ : M) :
    ∃ (W : Set M) (_F : LocalGalileiFrame G W), IsOpen W ∧ x₀ ∈ W := by
  classical
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have _ : IsManifold I ((r + 1 : ℕ∞) + 1) M := by push_cast; infer_instance
  have _ : ContMDiffVectorBundle (r + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let T := trivializationAt E (TangentSpace I) x₀
  have hx₀T : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hne : ∃ w₀ : E, G.clockForm x₀ ![T.symmL ℝ x₀ w₀] ≠ 0 := by
    by_contra! hall; apply G.clockForm_ne_zero x₀; ext u
    have heq : u = ![T.symmL ℝ x₀ (T.continuousLinearMapAt ℝ x₀ (u 0))] := by
      ext i; fin_cases i; exact (T.symmL_continuousLinearMapAt hx₀T (u 0)).symm
    rw [heq]; exact hall _
  obtain ⟨w₀, hw₀⟩ := hne; let w₁ : E := (G.clockForm x₀ ![T.symmL ℝ x₀ w₀])⁻¹ • w₀
  have hw₁ : G.clockForm x₀ ![T.symmL ℝ x₀ w₁] = 1 := by
    dsimp only [w₁]; rw [map_smul, ← covectorAt_apply, map_smul, covectorAt_apply, smul_eq_mul,
      inv_mul_cancel₀ hw₀]
  have hsymm := symmL_contMDiffOn (I := I) (r := r + 1) x₀ w₁
  let f (y : M) : ℝ := G.clockForm y ![T.symmL ℝ y w₁]
  have hf_sm : ContMDiffOn I 𝓘(ℝ) (r + 1) f T.baseSet :=
    contMDiffOn_form_apply_vector T.open_baseSet
      (((isSmoothForm_def _ _).mp G.clockForm_smooth).contMDiffOn.mono (subset_univ _)) hsymm
  obtain ⟨V_open, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    ((isOpen_compl_singleton (x := (0 : ℝ))).preimage
      (continuousOn_iff_continuous_domRestrict.mp hf_sm.continuousOn))
  let W₁ : Set M := T.baseSet ∩ V_open
  have hx₀W₁ : x₀ ∈ W₁ := ⟨hx₀T, by
    change (⟨x₀, hx₀T⟩ : T.baseSet) ∈ Subtype.val ⁻¹' V_open
    rw [hV_eq]
    simp [Set.domRestrict, f, hw₁]⟩
  have hf_ne : ∀ y ∈ W₁, f y ≠ 0 := fun y hy ↦ by
    have hmem : (⟨y, hy.1⟩ : T.baseSet) ∈ Subtype.val ⁻¹' V_open := hy.2
    rw [hV_eq] at hmem
    simpa [Set.domRestrict] using hmem
  let v₀ (y : M) : TangentSpace I y := (f y)⁻¹ • T.symmL ℝ y w₁
  have hv₀_sm : ContMDiffOn I I.tangent (r + 1) (fun y ↦ (v₀ y : TangentBundle I M)) W₁ :=
    ((hf_sm.mono inter_subset_left).inv₀ hf_ne).smul_section (hsymm.mono inter_subset_left)
  have hv₀_unit : G.IsUnitTimelikeOn v₀ W₁ := fun y hy ↦ by
    dsimp only [v₀]; rw [← covectorAt_apply, map_smul, covectorAt_apply, smul_eq_mul,
      inv_mul_cancel₀ (hf_ne y hy)]
  obtain ⟨W, F, hW, hx₀W, _, _⟩ :=
    G.exists_localGalileiFrameOn (T.open_baseSet.inter hV_open) hv₀_unit hv₀_sm hx₀W₁
  exact ⟨W, F, hW, hx₀W⟩

end GalileiManifold

namespace BargmannForm

/-- Construction of a global `BargmannForm` from an `O(n)`-invariant local frame action obeying
the Milne-boost transformation law (Section 2, Eq. 2.5). -/
def ofLocalFrameAction [T2Space M] [IsManifold I (r + 1 + 1) M]
    (G : GalileiManifold I M (r + 1) n) (hr : 1 ≤ r)
    (frameRep : ∀ {U : Set M}, LocalGalileiFrame G U → RoughForm I M ℝ 1)
    (h_smooth : ∀ {U : Set M} (F : LocalGalileiFrame G U),
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (frameRep F x)) U)
    (h_congr : ∀ {U₁ U₂ : Set M} (F₁ : LocalGalileiFrame G U₁) (F₂ : LocalGalileiFrame G U₂)
      {x : M}, x ∈ U₁ → x ∈ U₂ → F₁.timelike x = F₂.timelike x →
      (∀ a, F₁.spacelike a x = F₂.spacelike a x) → frameRep F₁ x = frameRep F₂ x)
    (h_rot : ∀ {U : Set M} (F : LocalGalileiFrame G U)
      (R : Matrix.orthogonalGroup (Fin n) ℝ), frameRep (F.rotate R) = frameRep F)
    (h_boost : ∀ {U : Set M} (F : LocalGalileiFrame G U) (k : Fin n → M → ℝ)
      (hk : ∀ a, ContMDiffOn I 𝓘(ℝ) (r + 1 : ℕ∞) (k a) U) {x : M} (hx : x ∈ U),
      frameRep (F.milneBoost k hk) x =
        frameRep F x + ofCovectorAt (∑ a : Fin n, k a x • F.dualCovectorAt hx a) +
          ((1 / 2 : ℝ) * ∑ a : Fin n, (k a x) ^ 2) • G.clockForm x) :
    BargmannForm G := by
  classical
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have _ : IsManifold I (r + 1) M := IsManifold.of_le (le_self_add (b := 1))
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hsp_diff : ∀ {x : M} {v₁ v₂ : TangentSpace I x},
      G.clockForm x ![v₁] = 1 → G.clockForm x ![v₂] = 1 → G.clockForm x ![v₁ - v₂] = 0 :=
    fun h1 h2 ↦ by rw [← covectorAt_apply, map_sub, covectorAt_apply, covectorAt_apply, h1, h2,
      sub_self]
  have hframe_indep : ∀ {U₁ U₂ : Set M} (F₁ : LocalGalileiFrame G U₁)
      (F₂ : LocalGalileiFrame G U₂) {x : M} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂),
      F₁.timelike x = F₂.timelike x → frameRep F₁ x = frameRep F₂ x := by
    intro U₁ U₂ F₁ F₂ x hx₁ hx₂ hv_eq
    let M_R : Matrix (Fin n) (Fin n) ℝ := fun b a ↦ F₁.dualCovectorAt hx₁ b (F₂.spacelike a x)
    have hdecomp : ∀ a : Fin n, F₂.spacelike a x = ∑ b : Fin n, M_R b a • F₁.spacelike b x := by
      intro a
      conv_lhs => rw [← (F₁.frameBasis hx₁).sum_repr (F₂.spacelike a x), Fintype.sum_option]
      have hnone : (F₁.frameBasis hx₁).repr (F₂.spacelike a x) none = 0 := by
        have hτ := congrArg (covectorAt G.clockForm x)
          ((F₁.frameBasis hx₁).sum_repr (F₂.spacelike a x))
        rw [Fintype.sum_option, map_add, map_sum] at hτ
        simpa [F₁.timelike_unit x hx₁, F₁.clockForm_spacelike hx₁, F₂.clockForm_spacelike hx₂]
          using hτ
      simp only [hnone, zero_smul, zero_add, F₁.frameBasis_some hx₁]; rfl
    have horth : M_R ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]; ext b c; rw [Matrix.mul_apply, Matrix.one_apply]
      have h2 := F₂.spaceMetric_eq x hx₂ (F₁.dualCovectorAt hx₁ b) (F₁.dualCovectorAt hx₁ c)
      rw [F₁.spaceMetric_eq x hx₁] at h2; simp only [F₁.dualCovectorAt_spacelike hx₁, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
      exact h2.symm
    rw [← h_rot F₁ ⟨M_R, horth⟩]
    exact h_congr (F₁.rotate ⟨M_R, horth⟩) F₂ hx₁ hx₂ hv_eq fun a ↦ (hdecomp a).symm
  have hframe_boost_rel : ∀ {U₁ U₂ : Set M} (F₁ : LocalGalileiFrame G U₁)
      (F₂ : LocalGalileiFrame G U₂) {x : M} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
      {β₁₂ : TangentSpace I x →L[ℝ] ℝ},
      β₁₂ (F₁.timelike x) = 0 → G.sharp x β₁₂ = F₁.timelike x - F₂.timelike x →
      frameRep F₂ x = frameRep F₁ x + ofCovectorAt β₁₂ +
        ((1 / 2 : ℝ) * G.spaceMetric x β₁₂ β₁₂) • G.clockForm x := by
    intro U₁ U₂ F₁ F₂ x hx₁ hx₂ β₁₂ hβv hβs
    let k : Fin n → M → ℝ := fun a _ ↦ F₁.dualCovectorAt hx₁ a (F₁.timelike x - F₂.timelike x)
    have hk_sm : ∀ a, ContMDiffOn I 𝓘(ℝ) (r + 1 : ℕ∞) (k a) U₁ := fun _ ↦ contMDiffOn_const
    have hF₁'v : (F₁.milneBoost k hk_sm).timelike x = F₂.timelike x := by
      rw [LocalGalileiFrame.milneBoost_timelike]
      have hdiff : F₁.timelike x - F₂.timelike x = ∑ a : Fin n, k a x • F₁.spacelike a x := by
        conv_lhs => rw [← (F₁.frameBasis hx₁).sum_repr (F₁.timelike x - F₂.timelike x),
          Fintype.sum_option]
        have hnone : (F₁.frameBasis hx₁).repr (F₁.timelike x - F₂.timelike x) none = 0 := by
          have hτ := congrArg (covectorAt G.clockForm x)
            ((F₁.frameBasis hx₁).sum_repr (F₁.timelike x - F₂.timelike x))
          rw [Fintype.sum_option, map_add, map_sum] at hτ
          simpa [F₁.timelike_unit x hx₁, F₁.clockForm_spacelike hx₁,
            hsp_diff (F₁.timelike_unit x hx₁) (F₂.timelike_unit x hx₂)] using hτ
        simp only [hnone, zero_smul, zero_add, F₁.frameBasis_some hx₁]; rfl
      rw [← hdiff]; abel
    have hk_beta : ∀ a : Fin n, k a x = β₁₂ (F₁.spacelike a x) := fun a ↦ by
      dsimp only [k]; rw [← F₁.sharp_dualCovectorAt hx₁ a, G.apply_sharp, G.spaceMetric_symm,
        ← G.apply_sharp, hβs]
    have hβ_eq : ofCovectorAt β₁₂ = ofCovectorAt (∑ a : Fin n, k a x • F₁.dualCovectorAt hx₁ a)
      := by
      congr 1; refine ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun
        (Module.Basis.ext (F₁.frameBasis hx₁) fun i ↦ ?_) w
      cases i with
      | none => simp [F₁.frameBasis_none hx₁, hβv]
      | some a => simp [F₁.frameBasis_some hx₁, hk_beta a]
    have hmet_eq : G.spaceMetric x β₁₂ β₁₂ = ∑ a : Fin n, (k a x) ^ 2 := by
      rw [F₁.spaceMetric_eq x hx₁]; simp only [hk_beta, sq]
    rw [hframe_indep F₂ (F₁.milneBoost k hk_sm) hx₂ hx₁ hF₁'v.symm, h_boost F₁ k hk_sm hx₁,
      hβ_eq, hmet_eq]
  let rep_fn (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) :
      TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
    if h : IsOpen U ∧ G.IsUnitTimelikeOn v U ∧
        ContMDiffOn I I.tangent r (fun y ↦ (v y : TangentBundle I M)) U ∧ x ∈ U then
      let W₀ := Classical.choose (G.exists_local_smooth_frame x)
      let F₀ := Classical.choose (Classical.choose_spec (G.exists_local_smooth_frame x))
      let hF₀ := Classical.choose_spec (Classical.choose_spec (G.exists_local_smooth_frame x))
      let β := Classical.choose (G.exists_boostFormOn (h.1.inter hF₀.1)
        (fun y hy ↦ F₀.timelike_unit y hy.2) (fun y hy ↦ h.2.1 y hy.1)
        ((F₀.timelike_smooth.mono inter_subset_right).of_le (by exact_mod_cast le_self_add))
        (h.2.2.1.mono inter_subset_left))
      frameRep F₀ x + β x +
        ((1 / 2 : ℝ) * G.spaceMetric x (covectorAt β x) (covectorAt β x)) • G.clockForm x
    else 0
  have hrep_eval : ∀ {U W : Set M} {v : ∀ x : M, TangentSpace I x} (F : LocalGalileiFrame G W)
      {x : M} (hxU : x ∈ U) (hxW : x ∈ W) (hU : IsOpen U) (hv : G.IsUnitTimelikeOn v U)
      (hvs : ContMDiffOn I I.tangent r (fun y ↦ (v y : TangentBundle I M)) U)
      {η : TangentSpace I x →L[ℝ] ℝ}
      (hηv : η (F.timelike x) = 0) (hηs : G.sharp x η = F.timelike x - v x),
      rep_fn U v x = frameRep F x + ofCovectorAt η +
        ((1 / 2 : ℝ) * G.spaceMetric x η η) • G.clockForm x := by
    intro U W v F x hxU hxW hU hv hvs η hηv hηs
    dsimp only [rep_fn]
    split_ifs with hcond
    case neg => exact absurd ⟨hU, hv, hvs, hxU⟩ hcond
    set W₀ := Classical.choose (G.exists_local_smooth_frame x)
    set F₀ := Classical.choose (Classical.choose_spec (G.exists_local_smooth_frame x))
    have hF₀ := Classical.choose_spec (Classical.choose_spec (G.exists_local_smooth_frame x))
    have hβ_ex := G.exists_boostFormOn (hU.inter hF₀.1)
      (fun y hy ↦ F₀.timelike_unit y hy.2) (fun y hy ↦ hv y hy.1)
      ((F₀.timelike_smooth.mono inter_subset_right).of_le (by exact_mod_cast le_self_add))
      (hvs.mono inter_subset_left)
    set β := Classical.choose hβ_ex
    have hβ_spec := (Classical.choose_spec hβ_ex).2.1 x ⟨hxU, hF₀.2⟩
    set β₁₂ := (G.timelikeSharpEquiv (F.timelike_unit x hxW)).symm (F.timelike x - F₀.timelike x)
    have hβ₁₂ := G.timelikeSharpEquiv_symm_spacelike (F.timelike_unit x hxW)
      (hsp_diff (F.timelike_unit x hxW) (F₀.timelike_unit x hF₀.2))
    have hβ_F₀ : covectorAt β x (F₀.timelike x) = 0 := by
      rw [covectorAt_apply]; exact hβ_spec.1
    have hβ_sharp : G.sharp x (covectorAt β x) = F₀.timelike x - v x := hβ_spec.2
    have hβ₁₂_F : β₁₂ (F.timelike x) = 0 := hβ₁₂.1
    have hβ₁₂_sharp : G.sharp x β₁₂ = F.timelike x - F₀.timelike x := hβ₁₂.2
    set d := covectorAt β x (F.timelike x)
    let η₀ : TangentSpace I x →L[ℝ] ℝ := covectorAt β x + β₁₂ - d • covectorAt G.clockForm x
    have hη₀_v : η₀ (F.timelike x) = 0 := by
      simp only [η₀, sub_apply, add_apply, smul_apply, smul_eq_mul, covectorAt_apply,
        F.timelike_unit x hxW, mul_one, hβ₁₂_F]
      simp only [d, covectorAt_apply]
      ring
    have hη₀_s : G.sharp x η₀ = F.timelike x - v x := by
      simp only [η₀, G.sharp_sub, G.sharp_add, G.sharp_smul, G.sharp_covectorAt_clockForm,
        smul_zero, sub_zero, hβ_sharp, hβ₁₂_sharp]; abel
    have hcov_rel : η₀ = η :=
      G.boostCovectorAt_unique (F.timelike_unit x hxW) hη₀_v hη₀_s hηv hηs
    have hmet_η₀ : G.spaceMetric x η₀ η₀ =
        G.spaceMetric x (covectorAt β x + β₁₂) (covectorAt β x + β₁₂) := by
      simp only [η₀, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
        G.spaceMetric_clockForm, G.spaceMetric_symm x _ (covectorAt G.clockForm x)]
      ring
    have hcross : G.spaceMetric x (covectorAt β x) β₁₂ = d := by
      rw [G.spaceMetric_symm, ← G.apply_sharp, hβ₁₂_sharp, map_sub, hβ_F₀, sub_zero]
    have hmet_expand : G.spaceMetric x η η =
        G.spaceMetric x (covectorAt β x) (covectorAt β x) + 2 * d +
          G.spaceMetric x β₁₂ β₁₂ := by
      rw [← hcov_rel, hmet_η₀]
      simp only [map_add, add_apply]
      rw [G.spaceMetric_symm x β₁₂ (covectorAt β x), hcross]
      ring
    rw [hframe_boost_rel F F₀ hxW hF₀.2 hβ₁₂_F hβ₁₂_sharp]
    ext u
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    have hβu : (β x) u = (β x) ![u 0] := congrArg (β x) hu
    have hτu : (G.clockForm x) ![u 0] = (G.clockForm x) u := congrArg (G.clockForm x) hu.symm
    have hηu : η (u 0) = η₀ (u 0) :=
      congrArg (fun γ : TangentSpace I x →L[ℝ] ℝ ↦ γ (u 0)) hcov_rel.symm
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ofCovectorAt_apply, smul_eq_mul, hβu, hmet_expand, hηu]
    simp only [η₀, sub_apply, add_apply, smul_apply, smul_eq_mul, covectorAt_apply, d, hτu]
    ring
  refine
    { one_le_reg := hr
      rep := rep_fn
      rep_smooth := fun {U v} hU hv hvs x₀ hx₀ ↦ ?_
      rep_congr_at := fun {U U' v v' x} hU hU' hx hx' hv hv' hvs hvs' hvv' ↦ ?_
      milne_boost_law := fun {U v v' β x} hU hx hv hv' hvs hvs' hβv hβsharp ↦ ?_ }
  · have _ : IsManifold I ((r + 1 : ℕ∞) : WithTop ℕ∞) M :=
      IsManifold.of_le (n := ((r : WithTop ℕ∞) + 1 + 1)) (by
        rw [WithTop.coe_add, WithTop.coe_one]
        exact add_le_add_left (le_self_add (a := (r : WithTop ℕ∞)) (b := 1)) 1)
    have _ : IsManifold I (r : WithTop ℕ∞) M :=
      IsManifold.of_le (n := ((r : WithTop ℕ∞) + 1 + 1))
        (le_trans (le_self_add (a := (r : WithTop ℕ∞)) (b := 1))
          (add_le_add_left (le_self_add (a := (r : WithTop ℕ∞)) (b := 1)) 1))
    have _ : IsManifold I ((r : WithTop ℕ∞) + 1) M :=
      IsManifold.of_le (n := ((r : WithTop ℕ∞) + 1 + 1))
        (add_le_add_left (le_self_add (a := (r : WithTop ℕ∞)) (b := 1)) 1)
    have _ : IsManifold I ((r + 1 : ℕ∞) + 1) M :=
      IsManifold.of_le (n := ((r : WithTop ℕ∞) + 1 + 1)) (by push_cast; exact le_rfl)
    obtain ⟨W, F, hW, hx₀W⟩ := G.exists_local_smooth_frame x₀
    let W₀ := U ∩ W; have hW₀_open : IsOpen W₀ := hU.inter hW
    obtain ⟨β, hβ_sm, hβ_spec, _⟩ := G.exists_boostFormOn hW₀_open
      (fun y hy ↦ F.timelike_unit y hy.2) (fun y hy ↦ hv y hy.1)
      ((F.timelike_smooth.mono inter_subset_right).of_le (by exact_mod_cast le_self_add))
      (hvs.mono inter_subset_left)
    let e := chartAt H x₀
    let φ := extChartAt I x₀
    let T := trivializationAt E (TangentSpace I) x₀
    have hx₀φ : x₀ ∈ φ.source := mem_extChartAt_source x₀
    have hx₀T : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hV_open : IsOpen (I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' (W₀ ∩ T.baseSet))) :=
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (hW₀_open.inter T.open_baseSet)).preimage I.continuous_symm
    have hx₀V : φ x₀ ∈ I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' (W₀ ∩ T.baseSet)) := by
      simp only [mem_preimage, mem_inter_iff, φ, extChartAt_coe, Function.comp_apply, I.left_inv]
      refine ⟨mem_chart_target H x₀, ?_⟩
      rw [e.left_inv (mem_chart_source H x₀)]
      exact ⟨⟨hx₀, hx₀W⟩, hx₀T⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hV_open.mem_nhds hx₀V)
    let b : ContDiffBump (φ x₀) :=
      ⟨R / 2, (3 / 4) * R, half_pos hR_pos, by linarith⟩
    let bE : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
    let z₀ : E := φ x₀
    let χ_i (i : Fin (Module.finrank ℝ E)) (y : M) : ℝ :=
      if y ∈ φ.source then b (φ y) * (bE.dualBasis i) (φ y - z₀) else 0
    have hχ_sm : ∀ i, ContMDiff I 𝓘(ℝ) (r + 1) (χ_i i) := by
      intro i
      let g : E → ℝ := fun z ↦ b z * (bE.dualBasis i) (z - z₀)
      have hb_cd : ContDiff ℝ ((r + 1 : ℕ∞) : WithTop ℕ∞) (fun z : E ↦ b z) :=
        b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
      have hg : ContDiff ℝ ((r + 1 : ℕ∞) : WithTop ℕ∞) g :=
        hb_cd.mul
          (((bE.dualBasis i).toContinuousLinearMap.contDiff
            (n := ((r + 1 : ℕ∞) : WithTop ℕ∞))).comp (contDiff_id.sub contDiff_const))
      let t : Set E := Metric.closedBall z₀ ((3 / 4) * R)
      have ht_sub_ball : t ⊆ Metric.ball z₀ R :=
        Metric.closedBall_subset_ball (by linarith)
      have ht_target : t ⊆ I.symm ⁻¹' e.target := fun z hz ↦ by
        have hzb := hR_sub (ht_sub_ball hz)
        simp only [mem_preimage, mem_inter_iff] at hzb
        exact hzb.1
      have hsupp : Function.support g ⊆ t := fun z hz ↦ by
        rw [Function.mem_support] at hz
        apply Metric.ball_subset_closedBall
        rw [← b.support_eq, Function.mem_support]
        exact fun h0 ↦ hz (by simp [g, h0])
      let K : Set M := (e.symm ∘ I.symm) '' t
      have hK_compact : IsCompact K :=
        (isCompact_closedBall z₀ ((3 / 4) * R)).image_of_continuousOn
          (e.continuousOn_symm.comp I.continuous_symm.continuousOn ht_target)
      have hK_sub : K ⊆ φ.source := by
        rintro _ ⟨z, hz, rfl⟩
        rw [extChartAt_source]
        exact e.map_target (ht_target hz)
      intro y
      by_cases hy : y ∈ φ.source
      · have hychart : y ∈ (chartAt H x₀).source := by
          dsimp only [φ] at hy; rwa [extChartAt_source] at hy
        have hcomp : ContMDiffAt I 𝓘(ℝ) (r + 1) (g ∘ φ) y :=
          hg.contDiffAt.comp_contMDiffAt (contMDiffAt_extChartAt' hychart)
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with u hu
        dsimp only [χ_i]
        rw [ite_eq_left hu]; rfl
      · have hyK : y ∉ K := fun hmem ↦ hy (hK_sub hmem)
        refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hyK] with u hu
        dsimp only [χ_i]
        split_ifs with huφ
        · have hφu_t : φ u ∉ t := by
            intro hmem
            apply hu
            refine ⟨φ u, hmem, ?_⟩
            have huchart : u ∈ (chartAt H x₀).source := by
              dsimp only [φ] at huφ; rwa [extChartAt_source] at huφ
            simp only [Function.comp_apply, φ, extChartAt_coe, I.left_inv]
            exact (chartAt H x₀).left_inv huchart
          have hg0 : g (φ u) = 0 := by
            by_contra hne
            exact hφu_t (hsupp (Function.mem_support.mpr hne))
          exact hg0
        · rfl
    let α_basis (i : Fin (Module.finrank ℝ E)) : RoughForm I M ℝ 1 :=
      mextDeriv (RoughForm.ofFunction I (χ_i i))
    have hα_sm : ∀ i, IsSmoothForm I r (α_basis i) := fun i ↦
      isSmoothForm_mextDeriv ((isSmoothForm_ofFunction_iff (n := r + 1) (f := χ_i i)).mpr
        (hχ_sm i)) le_rfl
    have hmet_sm : ContMDiffAt I 𝓘(ℝ) r
        (fun y ↦ G.spaceMetric y (covectorAt β y) (covectorAt β y)) x₀ := by
      let coeff (i : Fin (Module.finrank ℝ E)) (y : M) : ℝ :=
        covectorAt β y (T.symmL ℝ y (bE i))
      have hcoeff_sm : ∀ i, ContMDiffAt I 𝓘(ℝ) r (coeff i) x₀ := fun i ↦
        ((contMDiffOn_form_apply_vector (hW₀_open.inter T.open_baseSet)
          (hβ_sm.mono inter_subset_left)
          (((symmL_contMDiffOn (I := I) (r := r + 1) x₀ (bE i)).of_le
            (by exact_mod_cast le_self_add :
              (r : WithTop ℕ∞) ≤ ↑(r + 1))).mono inter_subset_right))
          x₀ ⟨⟨hx₀, hx₀W⟩, hx₀T⟩ |>.contMDiffAt
          ((hW₀_open.inter T.open_baseSet).mem_nhds ⟨⟨hx₀, hx₀W⟩, hx₀T⟩)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ covectorAt_apply _ _ _)
      have hball_pre : φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) (R / 2) ∈ 𝓝 x₀ :=
        Filter.inter_mem ((isOpen_extChartAt_source x₀).mem_nhds hx₀φ)
          ((continuousAt_extChartAt (I := I) x₀)
            (Metric.ball_mem_nhds (φ x₀) (half_pos hR_pos)))
      have hsum_sm : ContMDiffAt I 𝓘(ℝ) r
          (fun y ↦ ∑ i, ∑ j, coeff i y * coeff j y *
            G.spaceMetric y (covectorAt (α_basis i) y) (covectorAt (α_basis j) y)) x₀ := by
        refine ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦ ?_
        have hpair : ContMDiffAt I 𝓘(ℝ) r
            (fun y ↦ G.spaceMetric y (covectorAt (α_basis i) y) (covectorAt (α_basis j) y)) x₀ :=
          (G.contMDiffOn_spaceMetric_pair le_self_add isOpen_univ (hα_sm i) (hα_sm j)).contMDiffAt
            univ_mem
        exact contMDiffAt_mul_real (contMDiffAt_mul_real (hcoeff_sm i) (hcoeff_sm j)) hpair
      refine hsum_sm.congr_of_eventuallyEq ?_
      filter_upwards [hball_pre, T.open_baseSet.mem_nhds hx₀T] with y ⟨hyφ, hyb⟩ hyT
      have hball_open : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) (R / 2)) :=
        (continuousOn_extChartAt x₀).isOpen_inter_preimage
          (isOpen_extChartAt_source x₀) Metric.isOpen_ball
      have hychart : y ∈ (chartAt H x₀).source := by
        dsimp only [φ] at hyφ; rwa [extChartAt_source] at hyφ
      have hα_eval : ∀ i (w : TangentSpace I y),
          covectorAt (α_basis i) y w = (bE.dualBasis i) (T.continuousLinearMapAt ℝ y w) := by
        intro i w
        have hev_i : χ_i i =ᶠ[𝓝 y] fun u ↦ (bE.dualBasis i) (φ u - z₀) := by
          filter_upwards [hball_open.mem_nhds ⟨hyφ, hyb⟩] with u hu
          dsimp only [χ_i]
          simp only [hu.1, ↓reduceIte, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu.2),
            one_mul]
        rw [covectorAt_apply, mextDeriv_ofFunction_apply]
        change mvfderiv I (χ_i i) y w = (bE.dualBasis i) (T.continuousLinearMapAt ℝ y w)
        let L : E →L[ℝ] ℝ := (bE.dualBasis i).toContinuousLinearMap
        let gE : E → ℝ := fun z ↦ L (z - z₀)
        have hchart_md : HasMFDerivAt I 𝓘(ℝ, E) φ y (mfderiv I 𝓘(ℝ, E) φ y) :=
          ((contMDiffAt_extChartAt' hychart).mdifferentiableAt (n := 1) one_ne_zero).hasMFDerivAt
        have hgE_fd : HasFDerivAt gE (L.comp (ContinuousLinearMap.id ℝ E)) (φ y) :=
          L.hasFDerivAt.comp (φ y) ((hasFDerivAt_id (φ y)).sub_const z₀)
        have hχ_md : HasMFDerivAt I 𝓘(ℝ, ℝ) (χ_i i) y
            ((L.comp (ContinuousLinearMap.id ℝ E)).comp (mfderiv I 𝓘(ℝ, E) φ y)) :=
          (hgE_fd.hasMFDerivAt.comp y hchart_md).congr_of_eventuallyEq hev_i
        rw [mvfderiv_apply_eq_mfderiv_apply, hχ_md.mfderiv]
        have hclm := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (𝕜 := ℝ) hychart
        change L ((mfderiv I 𝓘(ℝ, E) φ y) w) = L (T.continuousLinearMapAt ℝ y w)
        rw [← hclm]
        rfl
      have hcov_exp : covectorAt β y = ∑ i, coeff i y • covectorAt (α_basis i) y := by
        ext w
        have hw_exp : T.continuousLinearMapAt ℝ y w =
            ∑ i, bE.repr (T.continuousLinearMapAt ℝ y w) i • bE i := (bE.sum_repr _).symm
        have hw_back : w = ∑ i, bE.repr (T.continuousLinearMapAt ℝ y w) i • T.symmL ℝ y (bE i) := by
          calc w = T.symmL ℝ y (T.continuousLinearMapAt ℝ y w) :=
                (T.symmL_continuousLinearMapAt hyT w).symm
            _ = T.symmL ℝ y (∑ i, bE.repr (T.continuousLinearMapAt ℝ y w) i • bE i) := by
                rw [← hw_exp]
            _ = ∑ i, bE.repr (T.continuousLinearMapAt ℝ y w) i • T.symmL ℝ y (bE i) := by
                rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        calc covectorAt β y w
            = ∑ i, bE.repr (T.continuousLinearMapAt ℝ y w) i * coeff i y := by
                conv_lhs => rw [hw_back]
                rw [map_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [map_smul, smul_eq_mul]
          _ = (∑ i, coeff i y • covectorAt (α_basis i) y) w := by
                rw [sum_apply]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp only [smul_apply, smul_eq_mul, hα_eval i w, Module.Basis.dualBasis_apply,
                  mul_comm]
      rw [hcov_exp]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [G.spaceMetric_symm y (covectorAt (α_basis i) y) (covectorAt (α_basis j) y)]
      ring
    have hev : (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (rep_fn U v x)) =ᶠ[𝓝 x₀]
        fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (frameRep F y + β y +
            ((1 / 2 : ℝ) * G.spaceMetric y (covectorAt β y) (covectorAt β y)) • G.clockForm y) := by
      filter_upwards [hW₀_open.mem_nhds ⟨hx₀, hx₀W⟩] with y hy; congr 1
      have hβyF : covectorAt β y (F.timelike y) = 0 := by
        rw [covectorAt_apply]; exact (hβ_spec y hy).1
      rw [hrep_eval F hy.1 hy.2 hU hv hvs hβyF (hβ_spec y hy).2, ofCovectorAt_covectorAt]
    have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (frameRep F y + β y +
            ((1 / 2 : ℝ) * G.spaceMetric y (covectorAt β y) (covectorAt β y)) • G.clockForm y))
        x₀ :=
      (((h_smooth F).mono inter_subset_right |>.add_section hβ_sm) x₀ ⟨hx₀, hx₀W⟩).contMDiffAt
        (hW₀_open.mem_nhds ⟨hx₀, hx₀W⟩) |>.add_section
        ((((contDiffAt_const (c := (1 / 2 : ℝ)).mul contDiffAt_id).contMDiffAt.comp
          x₀ hmet_sm)).smul_section
          ((((isSmoothForm_def _ _).mp G.clockForm_smooth).contMDiffAt (x := x₀)).of_le
            (by exact_mod_cast le_self_add)))
    exact (hsum.congr_of_eventuallyEq hev).contMDiffWithinAt
  · obtain ⟨W, F, _, hxW⟩ := G.exists_local_smooth_frame x
    have hη := G.timelikeSharpEquiv_symm_spacelike (F.timelike_unit x hxW)
      (hsp_diff (F.timelike_unit x hxW) (hv x hx))
    rw [hrep_eval F hx hxW hU hv hvs hη.1 hη.2, hrep_eval F hx' hxW hU' hv' hvs' hη.1 (hvv' ▸ hη.2)]
  · obtain ⟨W, F, _, hxW⟩ := G.exists_local_smooth_frame x
    set η := (G.timelikeSharpEquiv (F.timelike_unit x hxW)).symm (F.timelike x - v x)
    have hη := G.timelikeSharpEquiv_symm_spacelike (F.timelike_unit x hxW)
      (hsp_diff (F.timelike_unit x hxW) (hv x hx))
    have hη_v₀ : η (F.timelike x) = 0 := hη.1
    have hη_sharp : G.sharp x η = F.timelike x - v x := hη.2
    set c := covectorAt β x (F.timelike x)
    let η' : TangentSpace I x →L[ℝ] ℝ := η + covectorAt β x - c • covectorAt G.clockForm x
    have hη'v : η' (F.timelike x) = 0 := by
      simp only [η', sub_apply, add_apply, smul_apply, smul_eq_mul, covectorAt_apply,
        F.timelike_unit x hxW, mul_one]
      rw [hη_v₀, zero_add]
      simp only [c, covectorAt_apply]
      ring
    have hη's : G.sharp x η' = F.timelike x - v' x := by
      simp only [η', G.sharp_sub, G.sharp_add, G.sharp_smul, G.sharp_covectorAt_clockForm,
        smul_zero, sub_zero, hη_sharp, hβsharp]; abel
    rw [hrep_eval F hx hxW hU hv hvs hη_v₀ hη_sharp, hrep_eval F hx hxW hU hv' hvs' hη'v hη's]
    have hmet_η' : G.spaceMetric x η' η' =
        G.spaceMetric x (η + covectorAt β x) (η + covectorAt β x) := by
      simp only [η', map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
        G.spaceMetric_clockForm, G.spaceMetric_symm x _ (covectorAt G.clockForm x)]
      ring
    have hcross : G.spaceMetric x η (covectorAt β x) = c := by
      rw [← G.apply_sharp, hη_sharp, map_sub]
      have hβv' : covectorAt β x (v x) = 0 := by rw [covectorAt_apply]; exact hβv
      simp only [c, hβv', sub_zero]
    have hmet_expand : G.spaceMetric x η' η' =
        G.spaceMetric x η η + 2 * c + G.spaceMetric x (covectorAt β x) (covectorAt β x) := by
      rw [hmet_η']
      simp only [map_add, add_apply]
      rw [G.spaceMetric_symm x (covectorAt β x) η, hcross]
      ring
    ext u
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    have hβu : (β x) u = (β x) ![u 0] := congrArg (β x) hu
    have hτu : (G.clockForm x) ![u 0] = (G.clockForm x) u := congrArg (G.clockForm x) hu.symm
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ofCovectorAt_apply, smul_eq_mul, hβu, hmet_expand]
    simp only [η', sub_apply, add_apply, smul_apply, smul_eq_mul, covectorAt_apply, c, hτu]
    ring

end BargmannForm

end BoostCovectorAndFrameAction

end Papers.arxiv_2402_05105
