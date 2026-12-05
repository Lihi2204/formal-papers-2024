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

public import Papers.arxiv_2402_05105.NewtonianConnections
public import Papers.arxiv_2402_05105.TypeIIGaugeFixing

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Open-Submanifold Restrictions of Galilei and Newtonian Connections

This module implements restriction (`pullbackOpenCovariantDerivative`) of covariant derivatives on
`TM` to open submanifolds `U : TopologicalSpace.Opens M`, proving naturality of smoothness,
torsion, curvature, Galilei and Newtonian compatibility, the covariant space metric, and the
Newton--Coriolis two-form, together with local-to-global recognition
`isNewtonianConnection_of_forall_open_pullbackOpen`.

## Main declarations

- `Papers.arxiv_2402_05105.pullbackOpenCovariantDerivative`: restriction of a covariant
  derivative on `TM` along an open inclusion `U → M`.
- `Papers.arxiv_2402_05105.torsion_pullbackOpen`,
  `Papers.arxiv_2402_05105.curvatureTensor_pullbackOpen`: open-submanifold naturality of
  torsion and curvature.
- `Papers.arxiv_2402_05105.isGalileiConnection_pullbackOpen`,
  `Papers.arxiv_2402_05105.isNewtonianConnection_pullbackOpen`,
  `Papers.arxiv_2402_05105.covariantSpaceMetric_pullbackOpen`,
  `Papers.arxiv_2402_05105.newtonCoriolisForm_pullbackOpen`: open-submanifold naturality of
  Galilei/Newtonian connections, `h_♭`, and `Ω_v`.
- `Papers.arxiv_2402_05105.isNewtonianConnection_of_forall_open_pullbackOpen`: local-to-global
  recognition of Newtonian connections.

## Source correspondence

- `Gauge_trafo_Newton--Cartan.tex`:
  - `\label{sec:comp_conn}` (lines 904–1014) and `\label{thm:boost_NC_form_zero}` /
    `\label{thm:param_ATNC}`: local open-submanifold restriction infrastructure for Galilei and
    Newtonian connections.

## Formalization Notes

None (supporting local-restriction infrastructure).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section OpenSubmanifoldConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
private lemma eval_oneForm_cmdiff [IsManifold I ∞ M] (α : RoughForm I M ℝ 1)
    (hα : IsSmoothForm I (⊤ : ℕ∞) α) {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ α y ![Y y]) := by
  simpa only [covectorAt_apply] using contMDiffOn_univ.mp (contMDiffOn_eval_oneForm (r := ⊤)
    isOpen_univ (((isSmoothForm_def (⊤ : ℕ∞) _).mp hα).contMDiffOn) hY.contMDiffOn)

omit [FiniteDimensional ℝ E] in
private lemma mdiffAt_sum {ι : Type*} (s : Finset ι)
    {f : ι → M → ℝ} {x : M} (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiableAt_const
  | insert a s ha ih =>
    have hsub : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hsub]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℝ E] in
private lemma mdiffAt_sum_E {ι : Type*} (s : Finset ι)
    {f : ι → M → E} {x : M} (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, E) (f i) x) :
    MDifferentiableAt I 𝓘(ℝ, E) (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiableAt_const
  | insert a s ha ih =>
    have hsub : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hsub]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def openRetract' (U : TopologicalSpace.Opens M) (x₀ : U) (y : M) : U := by
  classical
  exact if hy : y ∈ (U : Set M) then ⟨y, hy⟩ else x₀

private def pushforwardOpenVec (U : TopologicalSpace.Opens M)
    (w : ∀ x : U, TangentSpace I x) (y : M) : TangentSpace I y := by
  classical
  exact if hy : y ∈ (U : Set M) then
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (w ⟨y, hy⟩) else 0

omit [FiniteDimensional ℝ E] in
private lemma pushforwardOpenVec_mem {U : TopologicalSpace.Opens M}
    (w : ∀ x : U, TangentSpace I x) {y : M} (hy : y ∈ (U : Set M)) :
    pushforwardOpenVec U w y =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (w ⟨y, hy⟩) :=
  dite_eq_left hy

omit [FiniteDimensional ℝ E] in
private lemma contMDiffAt_openRetract' (U : TopologicalSpace.Opens M) (x₀ : U)
    {y : M} (hy : y ∈ (U : Set M)) :
    ContMDiffAt I I ⊤ (openRetract' U x₀) y := by
  have hyeq : Subtype.val ∘ openRetract' U x₀ =ᶠ[𝓝 y] id := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact congrArg Subtype.val (dite_eq_left hz)
  have hcont : ContinuousAt (openRetract' U x₀) y :=
    (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.continuousAt_iff).mpr
      (continuousAt_id.congr_of_eventuallyEq hyeq)
  rw [contMDiffAt_iff]
  have hsec_y : openRetract' U x₀ y = ⟨y, hy⟩ := dite_eq_left hy
  refine ⟨hcont, contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by
    simp [hsec_y, TopologicalSpace.Opens.chartAt_eq])⟩
  have hmem1 : (extChartAt I y).symm ⁻¹' (U : Set M) ∈ 𝓝[range I] extChartAt I y y :=
    (continuousAt_extChartAt_symm y).continuousWithinAt.preimage_mem_nhdsWithin
      (by rw [extChartAt_to_inv]; exact U.isOpen.mem_nhds hy)
  filter_upwards [hmem1, extChartAt_target_mem_nhdsWithin y, self_mem_nhdsWithin] with
    z hzU hzT _
  have hsecz : openRetract' U x₀ ((extChartAt I y).symm z) =
      ⟨(extChartAt I y).symm z, hzU⟩ := dite_eq_left hzU
  dsimp only [writtenInExtChartAt, Function.comp_apply]
  rw [hsec_y, hsecz]
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, TopologicalSpace.Opens.chartAt_eq, id_eq]
  exact (extChartAt I y).right_inv hzT

omit [FiniteDimensional ℝ E] in
private lemma mfderiv_openRetract' (U : TopologicalSpace.Opens M) (x₀ : U)
    {y : M} (hy : y ∈ (U : Set M)) :
    mfderiv I I (openRetract' U x₀) y =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).symm.toContinuousLinearMap := by
  have hyeq : Subtype.val ∘ openRetract' U x₀ =ᶠ[𝓝 y] id := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact congrArg Subtype.val (dite_eq_left hz)
  have hsec_y : openRetract' U x₀ y = ⟨y, hy⟩ := dite_eq_left hy
  have hy_val : (Subtype.val ∘ openRetract' U x₀) y = y := congrArg Subtype.val hsec_y
  have hsub_md : MDifferentiableAt I I (Subtype.val : U → M) (openRetract' U x₀ y) := by
    rw [hsec_y]
    exact ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
      (x := ⟨y, hy⟩)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp y hsub_md
    ((contMDiffAt_openRetract' (I := I) U x₀ hy).mdifferentiableAt (by simp))
  rw [hsec_y, hyeq.mfderiv_eq, mfderiv_id, TauCeti.Manifold.mfderiv_subtype_val] at hcomp
  generalize (Subtype.val ∘ openRetract' U x₀) y = y' at hy_val hcomp
  subst y'; ext w
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).eq_symm_apply.mpr
    (DFunLike.congr_fun hcomp w).symm

omit [FiniteDimensional ℝ E] in
private lemma open_triv_coord_eq [IsManifold I 1 M] {U : TopologicalSpace.Opens M} {x y : U}
    (hyU : y ∈ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet)
    (hyM : (y : M) ∈ (trivializationAt E (TangentSpace I : M → Type _) (x : M)).baseSet)
    (ht : ∀ z : E, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y
        ((trivializationAt E (TangentSpace I : U → Type _) x).symmL ℝ y z) =
      (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL ℝ (y : M) z)
    (w : TangentSpace I (y : M)) :
    (trivializationAt E (TangentSpace I : U → Type _) x
        ⟨y, (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w⟩).2 =
      (trivializationAt E (TangentSpace I : M → Type _) (x : M) ⟨y.1, w⟩).2 := by
  rw [← (trivializationAt E (TangentSpace I : U → Type _) x).continuousLinearMapAt_apply_of_mem
    ℝ hyU,
    ← (trivializationAt E (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt_apply_of_mem
    ℝ hyM]
  let z :=
    (trivializationAt E (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt ℝ (y : M) w
  have hw : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w =
      (trivializationAt E (TangentSpace I : U → Type _) x).symmL ℝ y z := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ht]
    exact (Trivialization.symmL_continuousLinearMapAt
      (trivializationAt E (TangentSpace I : M → Type _) (x : M)) hyM w).symm
  rw [hw, Trivialization.continuousLinearMapAt_symmL _ hyU]

omit [FiniteDimensional ℝ E] in
private lemma mdiffAt_pushforwardOpenVec [IsManifold I ∞ M] {U : TopologicalSpace.Opens M}
    {σ : ∀ x : U, TangentSpace I x} {x : U} (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (pushforwardOpenVec U σ)) x.1 := by
  have hσ_c : MDifferentiableAt I 𝓘(ℝ, E)
      (fun z : U ↦ (trivializationAt E (TangentSpace I : U → Type _) x ⟨z, σ z⟩).2) x :=
    (mdifferentiableAt_section I σ).mp hσ
  have hret := (contMDiffAt_openRetract' (I := I) U x x.2).mdifferentiableAt (by simp)
  have hret_x : openRetract' U x x.1 = x := dite_eq_left x.2
  have hcomp : MDifferentiableAt I 𝓘(ℝ, E)
      (fun y : M ↦ (trivializationAt E (TangentSpace I : U → Type _) x
        ⟨openRetract' U x y, σ (openRetract' U x y)⟩).2) x.1 :=
    hσ_c.comp_of_eq x.1 hret hret_x
  rw [mdifferentiableAt_section]
  refine hcomp.congr_of_eventuallyEq ?_
  have hnhdsU : ∀ᶠ z : U in 𝓝 (openRetract' U x x.1),
      z ∈ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet ∧
      ∀ u : E, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z
        ((trivializationAt E (TangentSpace I : U → Type _) x).symmL ℝ z u) =
          (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL ℝ (z : M) u := by
    rw [hret_x]
    exact Filter.inter_mem
      ((trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x))
      (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x)
  filter_upwards [U.isOpen.mem_nhds x.2,
    (trivializationAt E (TangentSpace I : M → Type _) x.1).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x.1),
    hret.continuousAt.eventually hnhdsU] with y hy hyM ⟨hyU, ht⟩
  have hsec_y : openRetract' U x y = ⟨y, hy⟩ := dite_eq_left hy
  rw [hsec_y] at hyU ht ⊢
  rw [pushforwardOpenVec_mem σ hy]
  have heq := open_triv_coord_eq hyU hyM ht
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (σ ⟨y, hy⟩))
  rw [ContinuousLinearEquiv.symm_apply_apply] at heq; exact heq.symm

omit [FiniteDimensional ℝ E] in
private lemma contMDiffOn_pushforwardOpenVec [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) {σ : ∀ x : U, TangentSpace I x} (hσ : CMDiff ∞ (T% σ)) :
    ContMDiffOn I I.tangent ∞ (fun y ↦ (pushforwardOpenVec U σ y : TangentBundle I M)) U := by
  intro y₀ hy₀; let x : U := ⟨y₀, hy₀⟩
  have hσ_at : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun z : U ↦ (trivializationAt E (TangentSpace I : U → Type _) x ⟨z, σ z⟩).2) x :=
    (contMDiffAt_section_iff (s := σ) x).mp (hσ x)
  have hret : ContMDiffAt I I ∞ (openRetract' U x) x.1 :=
    (contMDiffAt_openRetract' (I := I) U x x.2).of_le le_top
  have hret_x : openRetract' U x x.1 = x := dite_eq_left x.2
  have hcomp : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun y : M ↦ (trivializationAt E (TangentSpace I : U → Type _) x
        ⟨openRetract' U x y, σ (openRetract' U x y)⟩).2) x.1 :=
    hσ_at.comp_of_eq hret hret_x
  refine ((contMDiffAt_section_iff (s := pushforwardOpenVec U σ) x.1).mpr
    (hcomp.congr_of_eventuallyEq ?_)).contMDiffWithinAt
  have hnhdsU : ∀ᶠ z : U in 𝓝 (openRetract' U x x.1),
      z ∈ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet ∧
      ∀ u : E, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z
        ((trivializationAt E (TangentSpace I : U → Type _) x).symmL ℝ z u) =
          (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL ℝ (z : M) u := by
    rw [hret_x]
    exact Filter.inter_mem
      ((trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x))
      (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x)
  filter_upwards [U.isOpen.mem_nhds x.2,
    (trivializationAt E (TangentSpace I : M → Type _) x.1).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x.1),
    hret.continuousAt.eventually hnhdsU] with y hy hyM ⟨hyU, ht⟩
  have hsec_y : openRetract' U x y = ⟨y, hy⟩ := dite_eq_left hy
  rw [hsec_y] at hyU ht ⊢
  rw [pushforwardOpenVec_mem σ hy]
  have heq := open_triv_coord_eq hyU hyM ht
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (σ ⟨y, hy⟩))
  rw [ContinuousLinearEquiv.symm_apply_apply] at heq; exact heq.symm

omit [FiniteDimensional ℝ E] in
private lemma mdiffAt_pullbackOpenVectorField [IsManifold I 1 M] (U : TopologicalSpace.Opens M)
    {Y : ∀ y : M, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x.1) :
    MDiffAt (T% (pullbackOpenVectorField U Y)) x := by
  have hY_c : MDifferentiableAt I 𝓘(ℝ, E)
      (fun z : M ↦ (trivializationAt E (TangentSpace I : M → Type _) x.1 ⟨z, Y z⟩).2) x.1 :=
    (mdifferentiableAt_section I Y).mp hY
  have hsub := ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt (x := x)).mdifferentiableAt
    one_ne_zero
  rw [mdifferentiableAt_section]
  refine (hY_c.comp x hsub).congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually
      ((trivializationAt E (TangentSpace I : M → Type _) x.1).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x.1)),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
    with y hyU hyM ht
  rw [Function.comp_apply, pullbackOpenVectorField_apply]
  exact open_triv_coord_eq hyU hyM ht (Y y.1)

omit [FiniteDimensional ℝ E] in
/-- Restrict a covariant derivative `cov` on `TM` to an open submanifold
`U : TopologicalSpace.Opens M`. -/
def pullbackOpenCovariantDerivative [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (U : TopologicalSpace.Opens M) :
    CovariantDerivative I E (fun x : U ↦ TangentSpace I x) where
  toFun σ x :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap ∘L
      (cov (pushforwardOpenVec U σ) x.1 ∘L
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦ by
        have hadd : pushforwardOpenVec U (σ + σ') =
            pushforwardOpenVec U σ + pushforwardOpenVec U σ' := by
          ext y; by_cases hy : y ∈ (U : Set M)
          · simp only [pushforwardOpenVec, Pi.add_apply, dite_eq_left hy, map_add]
          · simp only [pushforwardOpenVec, Pi.add_apply, dite_eq_right hy, add_zero]
        have hm := cov.isCovariantDerivativeOnUniv.add
          (mdiffAt_pushforwardOpenVec hσ) (mdiffAt_pushforwardOpenVec hσ')
        ext u; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          add_apply, hadd, hm, map_add]
      leibniz := fun {σ g x} hσ hg _ ↦ by
        classical
        let gM : M → ℝ := fun y ↦ if hy : y ∈ (U : Set M) then g ⟨y, hy⟩ else 0
        have hgs : pushforwardOpenVec U (g • σ) = gM • pushforwardOpenVec U σ := by
          ext y; by_cases hy : y ∈ (U : Set M)
          · rw [pushforwardOpenVec_mem _ hy]
            change (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩)
                (g ⟨y, hy⟩ • σ ⟨y, hy⟩) =
              gM y • pushforwardOpenVec U σ y
            rw [map_smul, pushforwardOpenVec_mem _ hy]
            congr 1; dsimp only [gM]; rw [dite_eq_left hy]
          · have h0 : pushforwardOpenVec U (g • σ) y = 0 := dite_eq_right hy
            have h1 : gM y = 0 := dite_eq_right hy
            change pushforwardOpenVec U (g • σ) y = gM y • pushforwardOpenVec U σ y
            rw [h0, h1, zero_smul]
        have hret := (contMDiffAt_openRetract' (I := I) U x x.2).mdifferentiableAt (by simp)
        have hret_x : openRetract' U x x.1 = x := dite_eq_left x.2
        have hgM_md : MDiffAt gM x.1 := by
          refine (hg.comp_of_eq x.1 hret hret_x).congr_of_eventuallyEq ?_
          filter_upwards [U.isOpen.mem_nhds x.2] with y hy
          have hsec_y : openRetract' U x y = ⟨y, hy⟩ := dite_eq_left hy
          change (if hy' : y ∈ (U : Set M) then g ⟨y, hy'⟩ else 0) = g (openRetract' U x y)
          rw [dite_eq_left hy, hsec_y]
        have hleib := cov.isCovariantDerivativeOnUniv.leibniz
          (mdiffAt_pushforwardOpenVec hσ) hgM_md
        have hsub : gM ∘ Subtype.val = g := funext fun y ↦ dite_eq_left y.2
        have hsub_md : MDifferentiableAt I I (Subtype.val : U → M) x :=
          ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt (x := x)).mdifferentiableAt
            one_ne_zero
        have hg_eq : gM x.1 = g x := dite_eq_left x.2
        ext u
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hgs, hleib, map_add, map_smul]
        rw [pushforwardOpenVec_mem σ x.2, ContinuousLinearEquiv.symm_apply_apply]
        have hdu : mvfderiv I gM x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u) =
            mvfderiv I g x u := by
          have hc := mvfderiv_comp_apply x hgM_md hsub_md u
          rw [hsub, TauCeti.Manifold.mfderiv_subtype_val] at hc
          exact hc.symm
        change _ = g x • ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
          (cov (pushforwardOpenVec U σ) x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u))) +
          mvfderiv I g x u • σ x
        rw [hg_eq, hdu] }

omit [FiniteDimensional ℝ E] in
private lemma pullbackOpenCovariantDerivative_apply [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (U : TopologicalSpace.Opens M) (σ : ∀ x : U, TangentSpace I x)
    (x : U) (u : TangentSpace I x) :
    pullbackOpenCovariantDerivative cov U σ x u =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov (pushforwardOpenVec U σ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)) := rfl

omit [FiniteDimensional ℝ E] in
/-- Evaluate `pullbackOpenCovariantDerivative cov U σ` at `x` when a global field `W` agrees
with `σ` near `x` under `tangentSpaceOpenEquiv`. -/
theorem pullbackOpenCovariantDerivative_apply_of_eventuallyEq [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (U : TopologicalSpace.Opens M) {σ : ∀ y : U, TangentSpace I y}
    {W : ∀ y : M, TangentSpace I y} {x : U}
    (hσ : MDiffAt (T% σ) x) (hW : MDiffAt (T% W) x.1)
    (heq : ∀ᶠ y : U in 𝓝 x,
      W y.1 = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y))
    (u : TangentSpace I x) :
    pullbackOpenCovariantDerivative cov U σ x u =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov W x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)) := by
  have hev : pushforwardOpenVec U σ =ᶠ[𝓝 x.1] W := by
    have hmem : ∀ᶠ z : M in 𝓝 x.1, z ∈ (U : Set M) := U.isOpen.mem_nhds x.2
    have hpull : ∀ᶠ z : M in 𝓝 x.1, openRetract' U x z ∈ {y : U |
        W y.1 = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y)} :=
      ((contMDiffAt_openRetract' (I := I) U x x.2).continuousAt).tendsto
        (by rw [show openRetract' U x x.1 = x from dite_eq_left x.2]; exact heq)
    filter_upwards [hmem, hpull] with z hz hWz
    have hretz : openRetract' U x z = ⟨z, hz⟩ := dite_eq_left hz
    rw [hretz] at hWz
    rw [pushforwardOpenVec_mem σ hz, hWz]
  rw [pullbackOpenCovariantDerivative_apply,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdiffAt_pushforwardOpenVec hσ) hW Filter.univ_mem hev]

omit [FiniteDimensional ℝ E] in
/-- Evaluate `pullbackOpenCovariantDerivative cov U` on the restricted vector field
`pullbackOpenVectorField U W`. -/
theorem pullbackOpenCovariantDerivative_pullbackOpenVectorField [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (U : TopologicalSpace.Opens M) {W : ∀ y : M, TangentSpace I y}
    {x : U} (hW : MDiffAt (T% W) x.1) (u : TangentSpace I x) :
    pullbackOpenCovariantDerivative cov U (pullbackOpenVectorField U W) x u =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov W x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)) :=
  pullbackOpenCovariantDerivative_apply_of_eventuallyEq cov U
    (mdiffAt_pullbackOpenVectorField U hW) hW
    (Eventually.of_forall fun y ↦ by
      rw [pullbackOpenVectorField_apply, ContinuousLinearEquiv.apply_symm_apply]) u

/-- Open restriction of a smooth covariant derivative is smooth (`C^∞`). -/
instance contMDiffCovariantDerivative_pullbackOpen [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U : TopologicalSpace.Opens M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (pullbackOpenCovariantDerivative cov U) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ_sm : CMDiff ∞ (T% σ) := fun x ↦ (hσ x (mem_univ x)).contMDiffAt univ_mem
  have hσM := contMDiffOn_pushforwardOpenVec U hσ_sm
  intro x₀ _
  obtain ⟨σExt, W₀, hW₀_open, hx₀W₀, _, hσExt_sm, hσExt_eq⟩ :=
    exists_bump_extension_vectorField x₀.1 U.isOpen x₀.2 hσM
  have hcov_glob : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (cov σExt y)) :=
    contMDiffOn_univ.mp
      ((CovariantDerivative.ContMDiffCovariantDerivative.contMDiff (cov := cov) (k := ∞)).contMDiff
        hσExt_sm.contMDiffOn)
  have hrest := TauCeti.Manifold.contMDiff_restrictOpenTangentSpaceEnd (S := ℝ) (IS := 𝓘(ℝ, ℝ))
    (fun (q : ℝ × M) ↦ cov σExt q.2) U (hcov_glob.comp contMDiff_snd)
  have hU_sec : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : U ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : U ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x
        (TauCeti.Manifold.restrictOpenTangentSpaceEnd (S := ℝ)
          (fun (q : ℝ × M) ↦ cov σExt q.2) U ((0 : ℝ), x))) x₀ :=
    (hrest ((0 : ℝ), x₀)).comp x₀ (contMDiffAt_const.prodMk contMDiffAt_id)
  refine hU_sec.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds
        ((continuousAt_subtype_val.preimage_mem_nhds (hW₀_open.mem_nhds hx₀W₀)))] with y hy
    have heq : cov (pushforwardOpenVec U σ) y.1 = cov σExt y.1 :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (mdiffAt_pushforwardOpenVec (hσ_sm.mdifferentiable (by simp) y))
        ((hσExt_sm y.1).mdifferentiableAt (by simp))
        Filter.univ_mem (Filter.eventuallyEq_of_mem (hW₀_open.mem_nhds hy)
          fun z hz ↦ (hσExt_eq z hz).symm)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext u
    rw [pullbackOpenCovariantDerivative_apply, heq]
    dsimp only [TotalSpace.mk']
    rw [TauCeti.Manifold.restrictOpenTangentSpaceEnd_apply]
  · have heq : cov (pushforwardOpenVec U σ) x₀.1 = cov σExt x₀.1 :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (mdiffAt_pushforwardOpenVec (hσ_sm.mdifferentiable (by simp) x₀))
        ((hσExt_sm x₀.1).mdifferentiableAt (by simp))
        Filter.univ_mem (Filter.eventuallyEq_of_mem (hW₀_open.mem_nhds hx₀W₀)
          fun z hz ↦ (hσExt_eq z hz).symm)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext u
    rw [pullbackOpenCovariantDerivative_apply, heq]
    dsimp only [TotalSpace.mk']
    rw [TauCeti.Manifold.restrictOpenTangentSpaceEnd_apply]

private lemma mlieBracket_pushforwardOpenVec [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) {X Y : ∀ y : U, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : U) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (mlieBracket I X Y x) =
      mlieBracket I (pushforwardOpenVec U X) (pushforwardOpenVec U Y) x.1 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  have hXM_at := mdiffAt_pushforwardOpenVec (hX.mdifferentiable (by simp) x)
  have hYM_at := mdiffAt_pushforwardOpenVec (hY.mdifferentiable (by simp) x)
  refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt hXM_at hYM_at ?_
  let f : M → E := extChartAt I x.1
  have hf_sub : ContMDiffAt I 𝓘(ℝ, E) ∞ f x.1 := contMDiffAt_extChartAt
  have hf_sub' : ContMDiffAt I 𝓘(ℝ, E) ∞ (f ∘ Subtype.val) x :=
    hf_sub.comp x contMDiff_subtype_val.contMDiffAt
  have hmf_val : mvfderiv I f x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
      (mlieBracket I X Y x)) = mvfderiv I (f ∘ Subtype.val) x (mlieBracket I X Y x) := by
    have hc := mvfderiv_comp_apply x (hf_sub.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt.mdifferentiableAt one_ne_zero)
      (mlieBracket I X Y x)
    rw [TauCeti.Manifold.mfderiv_subtype_val] at hc
    exact hc.symm
  have hder_eq (W : ∀ y : U, TangentSpace I y) :
      (fun y : U ↦ mvfderiv I f y.1 (pushforwardOpenVec U W y.1)) =ᶠ[𝓝 x]
        fun y : U ↦ mvfderiv I (f ∘ Subtype.val) y (W y) := by
    have hsrc : ∀ᶠ y : U in 𝓝 x, y.1 ∈ (chartAt H x.1).source :=
      continuousAt_subtype_val.preimage_mem_nhds (chart_source_mem_nhds H x.1)
    filter_upwards [hsrc] with y hy
    have hfy : MDiffAt f y.1 := (contMDiffAt_extChartAt' (n := ∞) hy).mdifferentiableAt (by simp)
    rw [pushforwardOpenVec_mem W y.2]
    have hc := mvfderiv_comp_apply y hfy
      ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt.mdifferentiableAt one_ne_zero) (W y)
    rw [TauCeti.Manifold.mfderiv_subtype_val] at hc
    exact hc.symm
  have hcomp_deriv (W Z : ∀ y : U, TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      mvfderiv I (fun y ↦ mvfderiv I f y (pushforwardOpenVec U W y)) x.1
          (pushforwardOpenVec U Z x.1) =
        mvfderiv I (fun y : U ↦ mvfderiv I (f ∘ Subtype.val) y (W y)) x (Z x) := by
    have hZ' : mfderiv I I (Subtype.val : U → M) x (Z x) = pushforwardOpenVec U Z x.1 := by
      rw [pushforwardOpenVec_mem Z x.2, TauCeti.Manifold.mfderiv_subtype_val]; rfl
    have hmd_W : MDiffAt (fun y ↦ mvfderiv I f y (pushforwardOpenVec U W y)) x.1 :=
      TauCeti.mdifferentiableAt_mvfderiv_apply hf_sub (by simp)
        (mdiffAt_pushforwardOpenVec (hW.mdifferentiable (by simp) x))
    rw [← hZ', ← mvfderiv_comp_apply x hmd_W
      ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt.mdifferentiableAt one_ne_zero)]
    congr 1
    exact ((hder_eq W).mfderiv_eq).trans (by rfl)
  rw [hmf_val, hcomp_deriv Y X hY, hcomp_deriv X Y hX,
    mvfderiv_mlieBracket hf_sub' (by simp) (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x)]

/-- Naturality of torsion under restriction to an open submanifold `U`. -/
theorem torsion_pullbackOpen [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (U : TopologicalSpace.Opens M) (x : U) (u w : TangentSpace I x) :
    (pullbackOpenCovariantDerivative cov U).torsion x u w =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov.torsion x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w)) := by
  obtain ⟨X, hX, hu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  rw [← hu, ← hw, (pullbackOpenCovariantDerivative cov U).torsion_apply
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x),
    ← pushforwardOpenVec_mem X x.2, ← pushforwardOpenVec_mem Y x.2,
    cov.torsion_apply (mdiffAt_pushforwardOpenVec (hX.mdifferentiable (by simp) x))
      (mdiffAt_pushforwardOpenVec (hY.mdifferentiable (by simp) x)),
    pushforwardOpenVec_mem X x.2, pushforwardOpenVec_mem Y x.2,
    ← mlieBracket_pushforwardOpenVec U hX hY x]
  simp only [pullbackOpenCovariantDerivative_apply, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
private lemma mdiffAt_pushforwardOpenForm [IsManifold I ∞ M] (U : TopologicalSpace.Opens M)
    {x₀ : U} {α : RoughForm I U ℝ 1}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x₀) :
    let αM := TauCeti.mpullbackWithin I I (openRetract' U x₀) (U : Set M) α
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (αM y)) x₀.1 := by
  intro αM
  let T_U := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun z : U ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ) x₀
  let T_M := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ) x₀.1
  have hα_c : MDifferentiableAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) (fun z : U ↦ (T_U ⟨z, α z⟩).2) x₀ :=
    (mdifferentiableAt_section I α).mp hα
  have hret := (contMDiffAt_openRetract' (I := I) U x₀ x₀.2).mdifferentiableAt (by simp)
  have hret_x : openRetract' U x₀ x₀.1 = x₀ := dite_eq_left x₀.2
  have hcomp : MDifferentiableAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun y : M ↦ (T_U ⟨openRetract' U x₀ y, α (openRetract' U x₀ y)⟩).2) x₀.1 :=
    hα_c.comp_of_eq x₀.1 hret hret_x
  rw [mdifferentiableAt_section]
  refine hcomp.congr_of_eventuallyEq ?_
  have hnhdsU : ∀ᶠ z : U in 𝓝 (openRetract' U x₀ x₀.1),
      z ∈ (trivializationAt E (TangentSpace I : U → Type _) x₀).baseSet ∧
      ∀ u : E, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z
        ((trivializationAt E (TangentSpace I : U → Type _) x₀).symmL ℝ z u) =
          (trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)).symmL ℝ (z : M) u := by
    rw [hret_x]
    exact Filter.inter_mem
      ((trivializationAt E (TangentSpace I : U → Type _) x₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x₀))
      (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀)
  filter_upwards [U.isOpen.mem_nhds x₀.2,
    (trivializationAt E (TangentSpace I : M → Type _) x₀.1).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀.1),
    hret.continuousAt.eventually hnhdsU] with y hy hyM ⟨hyU, ht⟩
  have hsec_y : openRetract' U x₀ y = ⟨y, hy⟩ := dite_eq_left hy
  rw [hsec_y] at ht ⊢
  ext v
  simp only [T_U, FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x₀.1),
    Bundle.Trivial.eq_trivialization U ℝ (trivializationAt ℝ (Trivial U ℝ) x₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_compContinuousAlternatingMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  dsimp only [αM]
  rw [TauCeti.mpullbackWithin_apply, mfderivWithin_of_isOpen U.isOpen hy]
  have hmf : mfderiv I I (openRetract' U x₀) y =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).symm.toContinuousLinearMap :=
    mfderiv_openRetract' (I := I) U x₀ hy
  have hgoal (z : U) (hz : z = ⟨y, hy⟩) (L : TangentSpace I y →L[ℝ] TangentSpace I z)
      (hL : L = (hz ▸
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).symm.toContinuousLinearMap :
          TangentSpace I y →L[ℝ] TangentSpace I z)) :
      (α z) (fun i ↦ L ((trivializationAt E (TangentSpace I : M → Type _) x₀.1).symmL ℝ y (v i))) =
        (α ⟨y, hy⟩) (fun i ↦
          (trivializationAt E (TangentSpace I : U → Type _) x₀).symmL ℝ ⟨y, hy⟩ (v i)) := by
    subst z; rw [hL]; congr 1; ext i; dsimp
    rw [← ht (v i), ContinuousLinearEquiv.symm_apply_apply]
  exact hgoal (openRetract' U x₀ y) hsec_y (mfderiv I I (openRetract' U x₀) y)
    (by rw [hmf]; generalize openRetract' U x₀ y = z at hsec_y ⊢; subst z; rfl)

omit [FiniteDimensional ℝ E] in
private lemma mdiffAt_pullbackOpenForm [IsManifold I ∞ M] (U : TopologicalSpace.Opens M)
    {x₀ : U} {α : RoughForm I M ℝ 1}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x₀.1) :
    let αU := TauCeti.mpullback I I (Subtype.val : U → M) α
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (αU y)) x₀ := by
  intro αU
  let T_M := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ) x₀.1
  have hα_c : MDifferentiableAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) (fun z : M ↦ (T_M ⟨z, α z⟩).2) x₀.1 :=
    (mdifferentiableAt_section I α).mp hα
  have hsub := ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt (x := x₀)).mdifferentiableAt
    one_ne_zero
  rw [mdifferentiableAt_section]
  refine (hα_c.comp x₀ hsub).congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt E (TangentSpace I : U → Type _) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x₀),
    continuousAt_subtype_val.eventually
      ((trivializationAt E (TangentSpace I : M → Type _) x₀.1).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀.1)),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀]
    with y hyU hyM ht
  ext v
  simp only [T_M, FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x₀.1),
    Bundle.Trivial.eq_trivialization U ℝ (trivializationAt ℝ (Trivial U ℝ) x₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_compContinuousAlternatingMap,
    Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  dsimp only [αU]; rw [TauCeti.mpullback_apply]
  congr 1; ext i; rw [TauCeti.Manifold.mfderiv_subtype_val]; exact ht (v i)

omit [FiniteDimensional ℝ E] in
private lemma mdiffAt_covectorAt [IsManifold I ∞ M]
    (ψ : RoughForm I M ℝ 1) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (ψ z)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun w ↦ TangentSpace I w →L[ℝ] ℝ) z
        (covectorAt ψ z)) x :=
  (TauCeti.mdifferentiableAt_ofSubsingleton_iff (I := I) (F := ℝ) (V := Bundle.Trivial M ℝ)
    (α := fun z ↦ (covectorAt ψ z : TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z))
    (x₀ := x)).mp (by
      simpa only [show ∀ z, ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace I z) (Bundle.Trivial M ℝ z) 0 (covectorAt ψ z) = ψ z from
        fun z ↦ ofCovectorAt_covectorAt ψ z] using hψ)

private lemma mdiffAt_pair_spaceMetric [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n) {α β : RoughForm I M ℝ 1} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α z)) x)
    (hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (β z)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z ↦ G.spaceMetric z (covectorAt α z) (covectorAt β z)) x := by
  have hgs : IsContMDiffContravariantTwoTensor I ⊤ G.spaceMetric := G.spaceMetric_smooth
  let e := trivializationAt E (TangentSpace I) x
  let bE := Module.finBasis ℝ (E →L[ℝ] ℝ)
  have hxe := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hcoord (φ : RoughForm I M ℝ 1)
      (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (φ z)) x) (i) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ bE.repr (covectorAt φ z ∘L e.symmL ℝ z) i) x := by
    have hm := ((mdifferentiableAt_hom_bundle _).mp (mdiffAt_covectorAt φ x hφ)).2
    have h1 := (bE.coord i).toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp x hm
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hxe] with z hz
    refine congrArg (bE.coord i) (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [e, ContinuousLinearMap.inCoordinates, e.symmL_apply (R := ℝ) hz]
  have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ ∑ i, ∑ j,
      bE.repr (covectorAt α z ∘L e.symmL ℝ z) i *
        bE.repr (covectorAt β z ∘L e.symmL ℝ z) j *
        G.spaceMetric z (bE i ∘L e.continuousLinearMapAt ℝ z)
          (bE j ∘L e.continuousLinearMapAt ℝ z)) x :=
    mdiffAt_sum Finset.univ fun i _ ↦ mdiffAt_sum Finset.univ fun j _ ↦
      ((hcoord α hα i).mul (hcoord β hβ j)).mul
        ((contMDiffAt_tensor_basis hgs x i j).mdifferentiableAt (by simp))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hxe] with z hz
  dsimp only [bE, e]
  exact tensor_pair_eq_sum_basis G.spaceMetric x α β hz

private lemma mdiffAt_sharp_covectorAt [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n) {φ : RoughForm I M ℝ 1} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (φ y)) x) :
    MDiffAt (T% (fun z : M ↦ G.sharp z (covectorAt φ z))) x := by
  let b_triv := trivializationAt E (TangentSpace I) x
  have hx1b := mem_baseSet_trivializationAt E (TangentSpace I) x
  let bE := Module.finBasis ℝ E
  rw [mdifferentiableAt_section]
  have hcoord (i : Fin (Module.finrank ℝ E)) : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z ↦ bE.coord i ((b_triv ⟨z, G.sharp z (covectorAt φ z)⟩).2)) x := by
    let ci : E →L[ℝ] ℝ := (bE.coord i).toContinuousLinearMap
    let βloc : RoughForm I M ℝ 1 := fun z ↦ ofCovectorAt (ci ∘L b_triv.continuousLinearMapAt ℝ z)
    have hβ_sm : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (βloc z)) b_triv.baseSet := by
      intro y hy
      let e' := trivializationAt E (TangentSpace I) y
      have hye' := mem_baseSet_trivializationAt E (TangentSpace I) y
      have hcc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
          (fun z ↦ ci ∘L (e'.coordChangeL ℝ b_triv z : E →L[ℝ] E)) y :=
        (ContinuousLinearMap.compL ℝ E E ℝ ci).contDiff.contDiffAt.comp_contMDiffAt
          (contMDiffAt_coordChangeL hye' hy)
      have hcc_at := contMDiffAt_ofCovectorAt_comp_clm (⊤ : ℕ∞) y hcc
      refine hcc_at.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          ((b_triv.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hy, hye'⟩)] with z hz
        congr 1; ext w
        simp only [βloc, ofCovectorAt_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
        rw [b_triv.continuousLinearMapAt_apply_of_mem ℝ hz.1,
          e'.continuousLinearMapAt_apply_of_mem ℝ hz.2,
          e'.coordChangeL_apply b_triv ⟨hz.2, hz.1⟩,
          e'.symm_apply_apply_mk hz.2 (w 0)]
      · congr 1; ext w
        simp only [βloc, ofCovectorAt_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
        rw [b_triv.continuousLinearMapAt_apply_of_mem ℝ hy,
          e'.continuousLinearMapAt_apply_of_mem ℝ hye',
          e'.coordChangeL_apply b_triv ⟨hye', hy⟩,
          e'.symm_apply_apply_mk hye' (w 0)]
    have hβ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (βloc z)) x :=
      (hβ_sm.contMDiffAt (b_triv.open_baseSet.mem_nhds hx1b)).mdifferentiableAt (by simp)
    refine (mdiffAt_pair_spaceMetric G hφ hβ_md).congr_of_eventuallyEq ?_
    filter_upwards [b_triv.open_baseSet.mem_nhds hx1b] with z hz
    have hβc : covectorAt βloc z = ci ∘L b_triv.continuousLinearMapAt ℝ z := by
      ext w; simp [covectorAt_apply, βloc]
    rw [hβc, ← G.apply_sharp, ContinuousLinearMap.comp_apply,
      b_triv.continuousLinearMapAt_apply_of_mem ℝ hz]; rfl
  have hsum_e : MDifferentiableAt I 𝓘(ℝ, E)
      (fun z ↦ ∑ i, bE.coord i ((b_triv ⟨z, G.sharp z (covectorAt φ z)⟩).2) • bE i) x :=
    mdiffAt_sum_E Finset.univ fun i _ ↦ (hcoord i).smul mdifferentiableAt_const
  exact hsum_e.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (bE.sum_repr _).symm)

private lemma mdiffAt_eval_clockForm [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n) {Y : ∀ y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M ↦ G.clockForm z ![Y z]) x := by
  let f_cov : ∀ z : M, TangentSpace I z →L[ℝ] ℝ := fun z ↦ covectorAt G.clockForm z
  have hfc_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun w ↦ TangentSpace I w →L[ℝ] ℝ) z
        (f_cov z)) := by
    rw [Manifold.contMDiff_hom_iff]; intro W hW
    have hs := eval_oneForm_cmdiff G.clockForm G.clockForm_smooth hW
    intro z; rw [contMDiffAt_section_iff]
    simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) z),
      f_cov, covectorAt_apply] using hs z
  have happ := ((hfc_sm x).mdifferentiableAt (by simp)).clm_bundle_apply hY
  rw [mdifferentiableAt_section] at happ
  simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x),
    f_cov, covectorAt_apply] using happ

omit [FiniteDimensional ℝ E] in
private lemma covectorAt_mpullbackWithin_openRetract'
    (U : TopologicalSpace.Opens M) (x : U) (φ : RoughForm I U ℝ 1) (y : U) :
    covectorAt (TauCeti.mpullbackWithin I I (openRetract' U x) (U : Set M) φ) y.1 =
      covectorAt φ y ∘L
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap := by
  ext w; rw [ContinuousLinearMap.comp_apply, covectorAt_apply, TauCeti.mpullbackWithin_apply,
    mfderivWithin_of_isOpen U.isOpen y.2, covectorAt_apply]
  have hsec_y : openRetract' U x y.1 = y := dite_eq_left y.2
  have hmf := mfderiv_openRetract' (I := I) U x y.2
  have hgoal (z : U) (hz : z = y) (L : TangentSpace I y.1 →L[ℝ] TangentSpace I z)
      (hL : L = (hz ▸
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap :
          TangentSpace I y.1 →L[ℝ] TangentSpace I z)) :
      (φ z) (fun i ↦ L (![w] i)) =
        (φ y) ![(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w] := by
    subst z; rw [hL]; congr 1; ext i; fin_cases i; rfl
  refine hgoal (openRetract' U x y.1) hsec_y (mfderiv I I (openRetract' U x) y.1) ?_
  rw [hmf]; generalize openRetract' U x y.1 = z at hsec_y ⊢; subst z; rfl

private lemma mdiffAt_pullbackOpen_sharp_covectorAt [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n) (U : TopologicalSpace.Opens M) {x : U}
    (φ : RoughForm I U ℝ 1)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (φ y)) x) :
    MDiffAt (T% (fun y : U ↦ (G.pullbackOpen U).sharp y (covectorAt φ y))) x := by
  let φM := TauCeti.mpullbackWithin I I (openRetract' U x) (U : Set M) φ
  have hvU_eq (y : U) : (G.pullbackOpen U).sharp y (covectorAt φ y) =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm
        (G.sharp y.1 (covectorAt φM y.1)) := by
    dsimp only [φM]
    rw [GalileiManifold.pullbackOpen_sharp, covectorAt_mpullbackWithin_openRetract']
  have hvM_md := mdiffAt_sharp_covectorAt G (mdiffAt_pushforwardOpenForm U hφ)
  let T_U := trivializationAt E (TangentSpace I : U → Type _) x
  let T_M := trivializationAt E (TangentSpace I : M → Type _) x.1
  have hM_c : MDifferentiableAt I 𝓘(ℝ, E)
      (fun z : M ↦ (T_M ⟨z, G.sharp z (covectorAt φM z)⟩).2) x.1 :=
    (mdifferentiableAt_section I (fun z : M ↦ G.sharp z (covectorAt φM z))).mp hvM_md
  have hsub_c := hM_c.comp x
    ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt.mdifferentiableAt one_ne_zero)
  rw [mdifferentiableAt_section]
  refine hsub_c.congr_of_eventuallyEq ?_
  filter_upwards [(T_U).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x),
    continuousAt_subtype_val.eventually
      ((T_M).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x.1)),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
    with y hyU hyM ht
  rw [hvU_eq y]; exact open_triv_coord_eq hyU hyM ht _

/-- Open restriction of a Galilei connection is a Galilei connection on `G.pullbackOpen U`. -/
theorem isGalileiConnection_pullbackOpen [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hconn : IsGalileiConnection G cov) (U : TopologicalSpace.Opens M) :
    IsGalileiConnection (G.pullbackOpen U) (pullbackOpenCovariantDerivative cov U) := by
  refine ⟨fun {x Y} hY u ↦ ?_, fun {x α β} hα hβ u ↦ ?_⟩
  · have heq : (fun y : U ↦ (G.pullbackOpen U).clockForm y ![Y y]) =
        (fun z : M ↦ G.clockForm z ![pushforwardOpenVec U Y z]) ∘ Subtype.val := funext fun y ↦ by
      rw [Function.comp_apply, GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply,
        pushforwardOpenVec_mem Y y.2]
      congr 1; ext i; fin_cases i; rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
    have hτM_md := mdiffAt_eval_clockForm G (mdiffAt_pushforwardOpenVec hY)
    rw [heq]
    have hcomp := mvfderiv_comp_apply x hτM_md
      ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt.mdifferentiableAt one_ne_zero) u
    rw [hcomp, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    have hc := hconn.clockForm_compat (mdiffAt_pushforwardOpenVec hY)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)
    rw [hc, GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply,
      pullbackOpenCovariantDerivative_apply]
    congr 1; ext i; fin_cases i; rw [TauCeti.Manifold.mfderiv_subtype_val]
    exact (ContinuousLinearEquiv.apply_symm_apply _ _).symm
  · let αM : RoughForm I M ℝ 1 := TauCeti.mpullbackWithin I I (openRetract' U x) (U : Set M) α
    let βM : RoughForm I M ℝ 1 := TauCeti.mpullbackWithin I I (openRetract' U x) (U : Set M) β
    have heq : (fun y : U ↦ (G.pullbackOpen U).spaceMetric y (covectorAt α y) (covectorAt β y)) =
        (fun z : M ↦ G.spaceMetric z (covectorAt αM z) (covectorAt βM z)) ∘ Subtype.val :=
      funext fun y ↦ by
        rw [Function.comp_apply, GalileiManifold.pullbackOpen_spaceMetric,
          pullbackOpenCometric_apply, covectorAt_mpullbackWithin_openRetract',
          covectorAt_mpullbackWithin_openRetract']
    have hαM := mdiffAt_pushforwardOpenForm U hα
    have hβM := mdiffAt_pushforwardOpenForm U hβ
    have hp_md := mdiffAt_pair_spaceMetric G hαM hβM
    rw [heq]
    have hcomp := mvfderiv_comp_apply x hp_md
      ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt.mdifferentiableAt one_ne_zero) u
    rw [hcomp, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      hconn.spaceMetric_compat hαM hβM (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)]
    have hsh_eq (φ : RoughForm I U ℝ 1) :
        pushforwardOpenVec U (fun y ↦ (G.pullbackOpen U).sharp y (covectorAt φ y)) =ᶠ[𝓝 x.1]
          fun z ↦ G.sharp z (covectorAt (TauCeti.mpullbackWithin I I (openRetract' U x)
            (U : Set M) φ) z) := by
      filter_upwards [U.isOpen.mem_nhds x.2] with z hz
      rw [pushforwardOpenVec_mem _ hz, GalileiManifold.pullbackOpen_sharp,
        ContinuousLinearEquiv.apply_symm_apply,
        ← covectorAt_mpullbackWithin_openRetract' U x φ ⟨z, hz⟩]
    have hcα_1 : MDiffAt (T% (fun z : M ↦ G.sharp z (covectorAt αM z))) x.1 :=
      mdiffAt_sharp_covectorAt G hαM
    have hcα_2 : MDiffAt (T% (pushforwardOpenVec U
        (fun y ↦ (G.pullbackOpen U).sharp y (covectorAt α y)))) x.1 :=
      mdiffAt_pushforwardOpenVec (mdiffAt_pullbackOpen_sharp_covectorAt G U α hα)
    have hcβ_1 : MDiffAt (T% (fun z : M ↦ G.sharp z (covectorAt βM z))) x.1 :=
      mdiffAt_sharp_covectorAt G hβM
    have hcβ_2 : MDiffAt (T% (pushforwardOpenVec U
        (fun y ↦ (G.pullbackOpen U).sharp y (covectorAt β y)))) x.1 :=
      mdiffAt_pushforwardOpenVec (mdiffAt_pullbackOpen_sharp_covectorAt G U β hβ)
    have hcα : cov (fun z ↦ G.sharp z (covectorAt αM z)) x.1 =
        cov (pushforwardOpenVec U (fun y ↦ (G.pullbackOpen U).sharp y (covectorAt α y))) x.1 :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcα_1 hcα_2 Filter.univ_mem
        (hsh_eq α).symm
    have hcβ : cov (fun z ↦ G.sharp z (covectorAt βM z)) x.1 =
        cov (pushforwardOpenVec U (fun y ↦ (G.pullbackOpen U).sharp y (covectorAt β y))) x.1 :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcβ_1 hcβ_2 Filter.univ_mem
        (hsh_eq β).symm
    rw [hcα, hcβ, covectorAt_mpullbackWithin_openRetract',
      covectorAt_mpullbackWithin_openRetract']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      pullbackOpenCovariantDerivative_apply]

/-- Naturality of the curvature tensor under restriction to an open submanifold `U`. -/
theorem curvatureTensor_pullbackOpen [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U : TopologicalSpace.Opens M) (x : U) (u w z : TangentSpace I x) :
    (pullbackOpenCovariantDerivative cov U).curvatureTensor x u w z =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov.curvatureTensor x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x z)) := by
  obtain ⟨X, hX, hu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, hz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  obtain ⟨XExt, W₁, hW₁, hxW₁, _, hXExt_sm, hXExt_eq⟩ :=
    exists_bump_extension_vectorField x.1 U.isOpen x.2 (contMDiffOn_pushforwardOpenVec U hX)
  obtain ⟨YExt, W₂, hW₂, hxW₂, _, hYExt_sm, hYExt_eq⟩ :=
    exists_bump_extension_vectorField x.1 U.isOpen x.2 (contMDiffOn_pushforwardOpenVec U hY)
  obtain ⟨ZExt, W₃, hW₃, hxW₃, _, hZExt_sm, hZExt_eq⟩ :=
    exists_bump_extension_vectorField x.1 U.isOpen x.2 (contMDiffOn_pushforwardOpenVec U hZ)
  have hXe : XExt =ᶠ[𝓝 x.1] pushforwardOpenVec U X :=
    Filter.eventuallyEq_of_mem (hW₁.mem_nhds hxW₁) hXExt_eq
  have hYe : YExt =ᶠ[𝓝 x.1] pushforwardOpenVec U Y :=
    Filter.eventuallyEq_of_mem (hW₂.mem_nhds hxW₂) hYExt_eq
  have hZe : ZExt =ᶠ[𝓝 x.1] pushforwardOpenVec U Z :=
    Filter.eventuallyEq_of_mem (hW₃.mem_nhds hxW₃) hZExt_eq
  have hXx : XExt x.1 = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (X x) := by
    rw [hXExt_eq x.1 hxW₁, pushforwardOpenVec_mem X x.2]
  have hYx : YExt x.1 = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (Y x) := by
    rw [hYExt_eq x.1 hxW₂, pushforwardOpenVec_mem Y x.2]
  have hZx : ZExt x.1 = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (Z x) := by
    rw [hZExt_eq x.1 hxW₃, pushforwardOpenVec_mem Z x.2]
  rw [← hu, ← hw, ← hz, ← hXx, ← hYx, ← hZx,
    (pullbackOpenCovariantDerivative cov U).curvatureTensor_apply x hX hY hZ,
    cov.curvatureTensor_apply x.1 hXExt_sm hYExt_sm hZExt_sm,
    CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply]
  have hcovZ_ev (W : ∀ y : U, TangentSpace I y) (hW : CMDiff ∞ (T% W))
      (WExt : ∀ z : M, TangentSpace I z) (hWExt : CMDiff ∞ (T% WExt))
      (hWe : WExt =ᶠ[𝓝 x.1] pushforwardOpenVec U W) :
      cov (fun z ↦ cov ZExt z (WExt z)) x.1 =
        cov (pushforwardOpenVec U
          (fun y ↦ (pullbackOpenCovariantDerivative cov U) Z y (W y))) x.1 := by
    have hc_ext : CMDiff ∞ (T% (fun z ↦ cov ZExt z (WExt z))) :=
      cov.contMDiff_apply (n := (⊤ : ℕ∞)) hWExt hZExt_sm
    have hc_U : CMDiff ∞ (T% (fun y ↦ (pullbackOpenCovariantDerivative cov U) Z y (W y))) :=
      (pullbackOpenCovariantDerivative cov U).contMDiff_apply (n := (⊤ : ℕ∞)) hW hZ
    refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hc_ext x.1).mdifferentiableAt (by simp))
      (mdiffAt_pushforwardOpenVec ((hc_U x).mdifferentiableAt (by simp)))
      Filter.univ_mem ?_
    filter_upwards [hW₃.mem_nhds hxW₃, hWe, U.isOpen.mem_nhds x.2] with z hzW₃ hzW hzU
    rw [pushforwardOpenVec_mem _ hzU]
    simp only [pullbackOpenCovariantDerivative_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hcovZ : cov ZExt z = cov (pushforwardOpenVec U Z) z :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hZExt_sm z).mdifferentiableAt (by simp))
        (mdiffAt_pushforwardOpenVec ((hZ ⟨z, hzU⟩).mdifferentiableAt (by simp)))
        Filter.univ_mem (Filter.eventuallyEq_of_mem (hW₃.mem_nhds hzW₃) hZExt_eq)
    rw [hcovZ, hzW, pushforwardOpenVec_mem W hzU]
  have hbr : mlieBracket I XExt YExt x.1 =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (mlieBracket I X Y x) := by
    rw [mlieBracket_pushforwardOpenVec U hX hY x]
    exact hXe.mlieBracket_vectorField_eq hYe
  have hZ_eq : cov ZExt x.1 = cov (pushforwardOpenVec U Z) x.1 :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hZExt_sm x.1).mdifferentiableAt (by simp))
      (mdiffAt_pushforwardOpenVec ((hZ x).mdifferentiableAt (by simp)))
      Filter.univ_mem hZe
  rw [hcovZ_ev Y hY YExt hYExt_sm hYe, hcovZ_ev X hX XExt hXExt_sm hXe, hbr, hZ_eq]
  simp only [pullbackOpenCovariantDerivative_apply, hXx, hYx, map_sub]

/-- Open restriction of a Newtonian connection is a Newtonian connection on `G.pullbackOpen U`. -/
theorem isNewtonianConnection_pullbackOpen [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnewt : IsNewtonianConnection G cov) (U : TopologicalSpace.Opens M) :
    IsNewtonianConnection (G.pullbackOpen U) (pullbackOpenCovariantDerivative cov U) := by
  refine ⟨isGalileiConnection_pullbackOpen hnewt.isGalilei U, ?_, ?_⟩
  · ext x u w
    rw [torsion_pullbackOpen, hnewt.torsion_eq_zero]
    simp only [Pi.zero_apply, zero_apply, map_zero]
  · intro x α β z u
    let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
    let αM : TangentSpace I x.1 →L[ℝ] ℝ := α ∘L e.symm.toContinuousLinearMap
    let βM : TangentSpace I x.1 →L[ℝ] ℝ := β ∘L e.symm.toContinuousLinearMap
    rw [curvatureTensor_pullbackOpen, curvatureTensor_pullbackOpen,
      GalileiManifold.pullbackOpen_sharp, GalileiManifold.pullbackOpen_sharp]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact hnewt.curvature_symm x.1 αM βM (e z) (e u)

/-- Naturality of the covariant space metric `h_♭` under open-submanifold restriction. -/
theorem covariantSpaceMetric_pullbackOpen [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (U : TopologicalSpace.Opens M)
    (hvU : (G.pullbackOpen U).IsUnitTimelike (pullbackOpenVectorField U v))
    (hvUs : CMDiff ∞ (T% (pullbackOpenVectorField U v)))
    (x : U) (u w : TangentSpace I x) :
    covariantSpaceMetric (G.pullbackOpen U) hvU hvUs x u w =
      covariantSpaceMetric G hv hvs x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w) := by
  let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
  let B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦
          (covariantSpaceMetric G hv hvs x.1 (e p)).comp e.toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext q; simp
        map_smul' := fun _ _ ↦ by ext q; simp }
  have hB (p q) : B p q = covariantSpaceMetric G hv hvs x.1 (e p) (e q) := rfl
  have hBv (p) : B p (pullbackOpenVectorField U v x) = 0 := by
    rw [hB, pullbackOpenVectorField_apply]
    dsimp only [e]
    rw [ContinuousLinearEquiv.apply_symm_apply, covariantSpaceMetric_timelike_right]
  have hBsharp (p) (β : TangentSpace I x →L[ℝ] ℝ) :
      B p ((G.pullbackOpen U).sharp x β) = β p - β (pullbackOpenVectorField U v x) *
        (G.pullbackOpen U).clockForm x ![p] := by
    rw [hB, GalileiManifold.pullbackOpen_sharp, pullbackOpenVectorField_apply,
      GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply]
    let βM : TangentSpace I x.1 →L[ℝ] ℝ := β ∘L e.symm.toContinuousLinearMap
    have h1 : e (e.symm (G.sharp x.1 βM)) = G.sharp x.1 βM :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    change B p (e.symm (G.sharp x.1 βM)) = _
    rw [hB, h1, covariantSpaceMetric_sharp]
    dsimp only [βM]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    have hτ_eq :
        G.clockForm x.1 ![e p] =
          G.clockForm x.1 (fun i ↦ mfderiv I I (Subtype.val : U → M) x (![p] i)) := by
      congr 1; ext i; fin_cases i; rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
    rw [hτ_eq]
  rw [← covariantSpaceMetric_unique (G.pullbackOpen U) hvU hvUs x B hBv hBsharp, hB]

/-- Naturality of the Newton--Coriolis two-form `Ω_v` under open-submanifold restriction. -/
theorem newtonCoriolisForm_pullbackOpen [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (U : TopologicalSpace.Opens M)
    (hvU : (G.pullbackOpen U).IsUnitTimelike (pullbackOpenVectorField U v))
    (hvUs : CMDiff ∞ (T% (pullbackOpenVectorField U v))) :
    newtonCoriolisForm (G.pullbackOpen U) hvU hvUs (pullbackOpenCovariantDerivative cov U) =
      TauCeti.mpullback I I (Subtype.val : U → M) (newtonCoriolisForm G hv hvs cov) := by
  ext x V
  rw [show V = ![V 0, V 1] from by ext i; fin_cases i <;> rfl,
    newtonCoriolisForm_apply, TauCeti.mpullback_apply]
  have hm : (fun i ↦ mfderiv I I (Subtype.val : U → M) x (![V 0, V 1] i)) =
      ![TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (V 0),
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (V 1)] := by
    ext i; fin_cases i <;> simp [TauCeti.Manifold.mfderiv_subtype_val] <;> rfl
  rw [hm, newtonCoriolisForm_apply,
    covariantSpaceMetric_pullbackOpen G hv hvs U hvU hvUs,
    covariantSpaceMetric_pullbackOpen G hv hvs U hvU hvUs]
  have hev : pushforwardOpenVec U (pullbackOpenVectorField U v) =ᶠ[𝓝 x.1] v := by
    filter_upwards [U.isOpen.mem_nhds x.2] with z hz
    rw [pushforwardOpenVec_mem _ hz, pullbackOpenVectorField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hc : cov (pushforwardOpenVec U (pullbackOpenVectorField U v)) x.1 = cov v x.1 :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdiffAt_pushforwardOpenVec (hvUs.mdifferentiable (by simp) x))
      (hvs.mdifferentiable (by simp) x.1) Filter.univ_mem hev
  simp only [pullbackOpenCovariantDerivative_apply, hc, ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
private lemma covectorAt_mpullback_subtype'
    (U : TopologicalSpace.Opens M) (φ : RoughForm I M ℝ 1) (y : U) :
    covectorAt (TauCeti.mpullback I I (Subtype.val : U → M) φ) y =
      covectorAt φ y.1 ∘L
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap := by
  ext w; rw [ContinuousLinearMap.comp_apply, covectorAt_apply, TauCeti.mpullback_apply,
    covectorAt_apply]
  congr 1; ext i; fin_cases i; rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl

omit [FiniteDimensional ℝ E] in
private lemma covectorAt_mpullback_subtype_comp_symm'
    (U : TopologicalSpace.Opens M) (φ : RoughForm I M ℝ 1) (y : U) :
    covectorAt (TauCeti.mpullback I I (Subtype.val : U → M) φ) y ∘L
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap =
      covectorAt φ y.1 := by
  rw [covectorAt_mpullback_subtype']
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma mdiffAt_pullbackOpen_sharp_mpullback [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n) (U : TopologicalSpace.Opens M) {xU : U}
    (φ : RoughForm I M ℝ 1)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (φ z)) xU.1) :
    MDiffAt (T% (fun y : U ↦ (G.pullbackOpen U).sharp y
      (covectorAt (TauCeti.mpullback I I (Subtype.val : U → M) φ) y))) xU := by
  have heqU (y : U) : (G.pullbackOpen U).sharp y
      (covectorAt (TauCeti.mpullback I I (Subtype.val : U → M) φ) y) =
      pullbackOpenVectorField U (fun z ↦ G.sharp z (covectorAt φ z)) y := by
    rw [GalileiManifold.pullbackOpen_sharp, pullbackOpenVectorField_apply,
      covectorAt_mpullback_subtype_comp_symm']
  have hM : MDiffAt (T% (pullbackOpenVectorField U
      (fun z ↦ G.sharp z (covectorAt φ z)))) xU :=
    mdiffAt_pullbackOpenVectorField U (mdiffAt_sharp_covectorAt G hφ)
  exact hM.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (heqU y)))

/-- A smooth connection whose open restrictions near every point are Newtonian is globally
Newtonian. -/
theorem isNewtonianConnection_of_forall_open_pullbackOpen [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hloc : ∀ x₀ : M, ∃ U : TopologicalSpace.Opens M, x₀ ∈ U ∧
      IsNewtonianConnection (G.pullbackOpen U) (pullbackOpenCovariantDerivative cov U)) :
    IsNewtonianConnection G cov := by
  refine ⟨⟨fun {x Y} hY u ↦ ?_, fun {x α β} hα hβ u ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨U, hxU, hnewt⟩ := hloc x
    let xU : U := ⟨x, hxU⟩
    let YU := pullbackOpenVectorField U Y
    let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU
    have hYU := mdiffAt_pullbackOpenVectorField U (x := xU) hY
    have hc := hnewt.isGalilei.clockForm_compat hYU (e.symm u)
    have h_fn : (fun y : U ↦ (G.pullbackOpen U).clockForm y ![YU y]) =
        (fun z : M ↦ G.clockForm z ![Y z]) ∘ Subtype.val := funext fun y ↦ by
      rw [Function.comp_apply, GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply]
      congr 1; ext i; fin_cases i
      dsimp only [YU]
      rw [TauCeti.Manifold.mfderiv_subtype_val, pullbackOpenVectorField_apply]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    have hf_md := mdiffAt_eval_clockForm G hY
    rw [h_fn] at hc
    have hsub := ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt (x := xU)).mdifferentiableAt
      one_ne_zero
    rw [mvfderiv_comp_apply xU hf_md hsub (e.symm u), TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe] at hc
    change mvfderiv I (fun z ↦ G.clockForm z ![Y z]) x (e (e.symm u)) = _ at hc
    rw [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hev : pushforwardOpenVec U YU =ᶠ[𝓝 x] Y := by
      filter_upwards [U.isOpen.mem_nhds hxU] with z hz
      dsimp only [YU]
      rw [pushforwardOpenVec_mem _ hz, pullbackOpenVectorField_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    have hcovY : cov (pushforwardOpenVec U YU) x = cov Y x :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (mdiffAt_pushforwardOpenVec hYU) hY Filter.univ_mem hev
    rw [hc, GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply,
      pullbackOpenCovariantDerivative_apply, hcovY]
    congr 1; ext i; rw [Fin.eq_zero i]
    dsimp only [e]
    simp only [Matrix.cons_val_zero, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  · obtain ⟨U, hxU, hnewt⟩ := hloc x
    let xU : U := ⟨x, hxU⟩
    let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU
    let αU : RoughForm I U ℝ 1 := TauCeti.mpullback I I (Subtype.val : U → M) α
    let βU : RoughForm I U ℝ 1 := TauCeti.mpullback I I (Subtype.val : U → M) β
    have hc := hnewt.isGalilei.spaceMetric_compat
      (mdiffAt_pullbackOpenForm U hα) (mdiffAt_pullbackOpenForm U hβ) (e.symm u)
    have h_fn : (fun y : U ↦ (G.pullbackOpen U).spaceMetric y (covectorAt αU y) (covectorAt βU y)) =
        (fun z : M ↦ G.spaceMetric z (covectorAt α z) (covectorAt β z)) ∘ Subtype.val :=
      funext fun y ↦ by
        rw [Function.comp_apply, GalileiManifold.pullbackOpen_spaceMetric,
          pullbackOpenCometric_apply, covectorAt_mpullback_subtype_comp_symm',
          covectorAt_mpullback_subtype_comp_symm']
    have hpair_md := mdiffAt_pair_spaceMetric G hα hβ
    rw [h_fn] at hc
    have hsub := ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt (x := xU)).mdifferentiableAt
      one_ne_zero
    rw [mvfderiv_comp_apply xU hpair_md hsub (e.symm u), TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe] at hc
    change mvfderiv I (fun z ↦ G.spaceMetric z (covectorAt α z) (covectorAt β z)) x
        (e (e.symm u)) = _ at hc
    rw [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hsh_eq (φ : RoughForm I M ℝ 1) :
        pushforwardOpenVec U (fun y ↦ (G.pullbackOpen U).sharp y
            (covectorAt (TauCeti.mpullback I I (Subtype.val : U → M) φ) y)) =ᶠ[𝓝 x]
          fun z ↦ G.sharp z (covectorAt φ z) := by
      filter_upwards [U.isOpen.mem_nhds hxU] with z hz
      rw [pushforwardOpenVec_mem _ hz, GalileiManifold.pullbackOpen_sharp,
        ContinuousLinearEquiv.apply_symm_apply, covectorAt_mpullback_subtype_comp_symm']
    have hcα_1 : MDiffAt (T% (pushforwardOpenVec U (fun y ↦
        (G.pullbackOpen U).sharp y (covectorAt αU y)))) x :=
      mdiffAt_pushforwardOpenVec (mdiffAt_pullbackOpen_sharp_mpullback G U (xU := xU) α hα)
    have hcα_2 : MDiffAt (T% (fun z : M ↦ G.sharp z (covectorAt α z))) x :=
      mdiffAt_sharp_covectorAt G hα
    have hcβ_1 : MDiffAt (T% (pushforwardOpenVec U (fun y ↦
        (G.pullbackOpen U).sharp y (covectorAt βU y)))) x :=
      mdiffAt_pushforwardOpenVec (mdiffAt_pullbackOpen_sharp_mpullback G U (xU := xU) β hβ)
    have hcβ_2 : MDiffAt (T% (fun z : M ↦ G.sharp z (covectorAt β z))) x :=
      mdiffAt_sharp_covectorAt G hβ
    have hcα : cov (pushforwardOpenVec U (fun y ↦ (G.pullbackOpen U).sharp y (covectorAt αU y))) x =
        cov (fun z ↦ G.sharp z (covectorAt α z)) x :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcα_1 hcα_2 Filter.univ_mem (hsh_eq α)
    have hcβ : cov (pushforwardOpenVec U (fun y ↦ (G.pullbackOpen U).sharp y (covectorAt βU y))) x =
        cov (fun z ↦ G.sharp z (covectorAt β z)) x :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcβ_1 hcβ_2 Filter.univ_mem (hsh_eq β)
    dsimp only [αU, βU, xU] at hcα hcβ
    rw [hc, covectorAt_mpullback_subtype', covectorAt_mpullback_subtype']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      pullbackOpenCovariantDerivative_apply, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [xU, e]
    rw [hcα, hcβ, ContinuousLinearEquiv.apply_symm_apply]
  · ext x u w
    obtain ⟨U, hxU, hnewt⟩ := hloc x
    let xU : U := ⟨x, hxU⟩
    let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU
    have ht := congrArg (fun f : ∀ y : U, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ]
        TangentSpace I y ↦ f xU (e.symm u) (e.symm w)) hnewt.torsion_eq_zero
    rw [torsion_pullbackOpen] at ht
    simp only [Pi.zero_apply, zero_apply] at ht
    have ht' := congrArg e ht
    dsimp only [xU, e] at ht'
    simpa only [Pi.zero_apply, zero_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
      using ht'
  · intro x α β z u
    obtain ⟨U, hxU, hnewt⟩ := hloc x
    let xU : U := ⟨x, hxU⟩
    let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU
    let αU : TangentSpace I xU →L[ℝ] ℝ := α ∘L e.toContinuousLinearMap
    let βU : TangentSpace I xU →L[ℝ] ℝ := β ∘L e.toContinuousLinearMap
    have hc := hnewt.curvature_symm xU αU βU (e.symm z) (e.symm u)
    rw [curvatureTensor_pullbackOpen, curvatureTensor_pullbackOpen,
      GalileiManifold.pullbackOpen_sharp, GalileiManifold.pullbackOpen_sharp] at hc
    have h_id (γ : TangentSpace I x →L[ℝ] ℝ) :
        (γ ∘L e.toContinuousLinearMap) ∘L e.symm.toContinuousLinearMap = γ := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [αU, βU] at hc
    rw [h_id α, h_id β] at hc
    dsimp only [xU, e] at hc
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hc

end OpenSubmanifoldConnection

end Papers.arxiv_2402_05105
