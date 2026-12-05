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

public import Papers.arxiv_2402_05105.OpenConnections

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Local Exactness of `Ω`, Extended-Torsion Equivalence, and Non-Flat Newtonian Gravity

This module completes the formalization of Subsection 4.2 (`\label{sec:comp_conn}`, lines
1009–1014) of von Blanckenburg and Schwartz (`arXiv:2402.05105v1`) under standard Lean axioms, and
constructs a non-flat Newtonian gravity connection demonstrating non-vacuity of
`IsNewtonianConnection`:

1. **Local primitive and Bargmann form shift (`exists_local_primitive_of_closed`,
   `BargmannForm.addSmoothForm`)**: extracts local primitives of closed forms via the manifold
   Poincaré lemma and shifts a Bargmann form by a smooth `1`-form.
2. **Inclusion pullback naturality (`contMDiff_pullbackInclusionVectorField`,
   `newtonCoriolisForm_pullbackInclusion`)**: relates vector fields and Newton--Coriolis forms
   across nested open submanifolds `W ≤ U`.
3. **Extended-torsion characterization
   (`isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero`,
   `isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero_of_isGalileiConnection`,
   `exists_open_bargmannForm_massTorsion_eq_zero_forall`)**: locally, Newtonian connections are
   precisely those Galilei connections whose extended torsion `(T, da + Ω)` with respect to some
   Bargmann form vanishes.
4. **Non-flat Newtonian gravity witness (`newtonianGravityConnection`,
   `isNewtonianConnection_newtonianGravityConnection`,
   `newtonianGravityConnection_curvatureTensor_ne_zero`)**: constructs the curved harmonic-potential
   connection `Γ^1_{00} = x^1` on `flatGalileiManifold hn` (`1 ≤ n`), proving it is a torsion-free
   Newtonian connection with `Ω_{v₀} = d(-(1/2)(x^1)^2 dt)` and `R(∂_1, ∂_t) ∂_t = ∂_1 ≠ 0`.

## Main declarations

- `Papers.arxiv_2402_05105.exists_local_primitive_of_closed`
- `Papers.arxiv_2402_05105.BargmannForm.addSmoothForm`
- `Papers.arxiv_2402_05105.contMDiff_pullbackInclusionVectorField`
- `Papers.arxiv_2402_05105.newtonCoriolisForm_pullbackInclusion`
- `Papers.arxiv_2402_05105.isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero`
- `isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero_of_isGalileiConnection`
  (in `Papers.arxiv_2402_05105`)
- `Papers.arxiv_2402_05105.exists_open_bargmannForm_massTorsion_eq_zero_forall`
- `Papers.arxiv_2402_05105.newtonianGravityConnection`
- `Papers.arxiv_2402_05105.isNewtonianConnection_newtonianGravityConnection`
- `Papers.arxiv_2402_05105.newtonianGravityConnection_curvatureTensor_ne_zero`

## Source correspondence

- `Gauge_trafo_Newton--Cartan.tex`:
  - `\label{sec:comp_conn}` (lines 1009–1014): local Poincaré equivalence between Newtonian
    connections and vanishing extended torsion `(T = 0, da + Ω = 0)`.

## Formalization Notes

None (all Subsection 4.2 claims verified directly as stated).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section LocalPrimitiveAndBargmannShift

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Local Poincaré lemma for closed differential forms of positive degree: a closed `C^r`
`(k + 1)`-form (`1 ≤ r`) on a Hausdorff smooth manifold is `dα` on an open neighborhood `W` of `x₀`
for a global `C^r` `k`-form `α`. -/
theorem exists_local_primitive_of_closed [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} (hr : 1 ≤ r)
    {k : ℕ} (φ : RoughForm I M ℝ (k + 1)) (hφ : IsSmoothForm I r φ)
    (hclosed : mextDeriv φ = 0) (x₀ : M) :
    ∃ (W : TopologicalSpace.Opens M) (α : RoughForm I M ℝ k),
      x₀ ∈ W ∧ IsSmoothForm I r α ∧ ∀ x ∈ W, mextDeriv α x = φ x := by
  obtain ⟨U, hU_nhds, α, hα_sm, hα_eq⟩ :=
    TauCeti.exists_mextDeriv_eq_nhds hr hφ (x := x₀)
      (Filter.Eventually.of_forall fun y ↦ by rw [hclosed]; rfl)
  refine ⟨⟨interior U, isOpen_interior⟩, α, mem_interior_iff_mem_nhds.mpr hU_nhds, hα_sm,
    fun x hx ↦ hα_eq x (interior_subset hx)⟩

/-- Shift a `BargmannForm` on `G` by a global `C^r` `1`-form `α` via `a_v ↦ a_v + α`. -/
def BargmannForm.addSmoothForm [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    (α : RoughForm I M ℝ 1) (hα : IsSmoothForm I r α) : BargmannForm G where
  one_le_reg := B.one_le_reg
  rep U v := B.rep U v + α
  rep_smooth hU hv hvs :=
    ContMDiffOn.add_section (B.rep_smooth hU hv hvs) ((isSmoothForm_def r α).mp hα).contMDiffOn
  rep_congr_at hU hU' hx hx' hv hv' hvs hvs' hvv' := by
    simp only [Pi.add_apply]
    rw [B.rep_congr_at hU hU' hx hx' hv hv' hvs hvs' hvv']
  milne_boost_law hU hx hv hv' hvs hvs' hβv hβsharp := by
    simp only [Pi.add_apply]
    rw [B.milne_boost_law hU hx hv hv' hvs hvs' hβv hβsharp]
    abel

@[simp]
theorem BargmannForm.addSmoothForm_rep [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    (α : RoughForm I M ℝ 1) (hα : IsSmoothForm I r α)
    (U : Set M) (v : ∀ x : M, TangentSpace I x) :
    (B.addSmoothForm α hα).rep U v = B.rep U v + α := by rfl

end LocalPrimitiveAndBargmannShift

section InclusionNaturality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
private lemma open_triv_coord_eq' [IsManifold I 1 M] {U : TopologicalSpace.Opens M} {x y : U}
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
/-- Pull back a tangent vector field `σ` defined on an open set `V ⊆ U` along the inclusion
`Opens.inclusion hWU : W → U` when `W = Subtype.val '' V`, preserving `C^s` regularity. -/
theorem contMDiff_pullbackInclusionVectorField [IsManifold I ∞ M] {s : ℕ∞}
    {W U : TopologicalSpace.Opens M} (hWU : W ≤ U) {V : Set U} (hV : IsOpen V)
    (hWV : ∀ w : W, TopologicalSpace.Opens.inclusion hWU w ∈ V)
    {σ : ∀ u : U, TangentSpace I u}
    (hσ : ContMDiffOn I I.tangent s (fun u : U ↦ (σ u : TangentBundle I U)) V) :
    let ιWU := TopologicalSpace.Opens.inclusion hWU
    let σW : ∀ w : W, TangentSpace I w := fun w ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w).symm
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιWU w) (σ (ιWU w)))
    ContMDiff I I.tangent s (fun w : W ↦ (σW w : TangentBundle I W)) := by
  intro ιWU σW w₀
  let u₀ := ιWU w₀
  have hσ_at : ContMDiffAt I 𝓘(ℝ, E) s
      (fun u : U ↦ (trivializationAt E (TangentSpace I : U → Type _) u₀ ⟨u, σ u⟩).2) u₀ :=
    (contMDiffAt_section_iff (F := E) (s := σ) u₀).mp (hσ.contMDiffAt (hV.mem_nhds (hWV w₀)))
  have hι : ContMDiff I I s ιWU := (contMDiff_inclusion hWU).of_le le_top
  have hcomp := hσ_at.comp w₀ (hι w₀)
  rw [contMDiffAt_section_iff]
  refine hcomp.congr_of_eventuallyEq ?_
  have hcont_ι : ContinuousAt ιWU w₀ := (hι w₀).continuousAt
  filter_upwards [
    (trivializationAt E (TangentSpace I : W → Type _) w₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : W → Type _) w₀),
    hcont_ι.eventually
      ((trivializationAt E (TangentSpace I : U → Type _) u₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) u₀)),
    continuousAt_subtype_val.eventually
      ((trivializationAt E (TangentSpace I : M → Type _) w₀.1).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) w₀.1)),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) w₀,
    hcont_ι.eventually
      (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) u₀)]
    with y hyW hyU hyM htW htU
  dsimp only [σW]
  have h1 := open_triv_coord_eq' (x := w₀) (y := y) hyW hyM htW
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιWU y) (σ (ιWU y)))
  have h2 := open_triv_coord_eq' (x := u₀) (y := ιWU y) hyU hyM htU
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιWU y) (σ (ιWU y)))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h2
  exact h1.trans h2.symm

private def openRetract'' (U : TopologicalSpace.Opens M) (x₀ : U) (y : M) : U := by
  classical
  exact if hy : y ∈ (U : Set M) then ⟨y, hy⟩ else x₀

private def pushforwardOpenVec'' (U : TopologicalSpace.Opens M)
    (w : ∀ x : U, TangentSpace I x) (y : M) : TangentSpace I y := by
  classical
  exact if hy : y ∈ (U : Set M) then
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (w ⟨y, hy⟩) else 0

omit [FiniteDimensional ℝ E] in
private lemma pushforwardOpenVec''_mem {U : TopologicalSpace.Opens M}
    (w : ∀ x : U, TangentSpace I x) {y : M} (hy : y ∈ (U : Set M)) :
    pushforwardOpenVec'' U w y =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (w ⟨y, hy⟩) :=
  dite_eq_left hy

omit [FiniteDimensional ℝ E] in
private lemma contMDiffAt_openRetract'' (U : TopologicalSpace.Opens M) (x₀ : U)
    {y : M} (hy : y ∈ (U : Set M)) :
    ContMDiffAt I I ⊤ (openRetract'' U x₀) y := by
  have hyeq : Subtype.val ∘ openRetract'' U x₀ =ᶠ[𝓝 y] id := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact congrArg Subtype.val (dite_eq_left hz)
  have hcont : ContinuousAt (openRetract'' U x₀) y :=
    (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.continuousAt_iff).mpr
      (continuousAt_id.congr_of_eventuallyEq hyeq)
  rw [contMDiffAt_iff]
  have hsec_y : openRetract'' U x₀ y = ⟨y, hy⟩ := dite_eq_left hy
  refine ⟨hcont, contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by
    simp [hsec_y, TopologicalSpace.Opens.chartAt_eq])⟩
  have hmem1 : (extChartAt I y).symm ⁻¹' (U : Set M) ∈ 𝓝[range I] extChartAt I y y :=
    (continuousAt_extChartAt_symm y).continuousWithinAt.preimage_mem_nhdsWithin
      (by rw [extChartAt_to_inv]; exact U.isOpen.mem_nhds hy)
  filter_upwards [hmem1, extChartAt_target_mem_nhdsWithin y, self_mem_nhdsWithin] with
    z hzU hzT _
  have hsecz : openRetract'' U x₀ ((extChartAt I y).symm z) =
      ⟨(extChartAt I y).symm z, hzU⟩ := dite_eq_left hzU
  dsimp only [writtenInExtChartAt, Function.comp_apply]
  rw [hsec_y, hsecz]
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, TopologicalSpace.Opens.chartAt_eq, id_eq]
  exact (extChartAt I y).right_inv hzT

omit [FiniteDimensional ℝ E] in
private lemma contMDiffOn_pushforwardOpenVec'' [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) {σ : ∀ x : U, TangentSpace I x} (hσ : CMDiff ∞ (T% σ)) :
    ContMDiffOn I I.tangent ∞ (fun y ↦ (pushforwardOpenVec'' U σ y : TangentBundle I M)) U := by
  intro y₀ hy₀; let x : U := ⟨y₀, hy₀⟩
  have hσ_at : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun z : U ↦ (trivializationAt E (TangentSpace I : U → Type _) x ⟨z, σ z⟩).2) x :=
    (contMDiffAt_section_iff (s := σ) x).mp (hσ x)
  have hret : ContMDiffAt I I ∞ (openRetract'' U x) x.1 :=
    (contMDiffAt_openRetract'' (I := I) U x x.2).of_le le_top
  have hret_x : openRetract'' U x x.1 = x := dite_eq_left x.2
  have hcomp : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun y : M ↦ (trivializationAt E (TangentSpace I : U → Type _) x
        ⟨openRetract'' U x y, σ (openRetract'' U x y)⟩).2) x.1 :=
    hσ_at.comp_of_eq hret hret_x
  refine ((contMDiffAt_section_iff (s := pushforwardOpenVec'' U σ) x.1).mpr
    (hcomp.congr_of_eventuallyEq ?_)).contMDiffWithinAt
  have hnhdsU : ∀ᶠ z : U in 𝓝 (openRetract'' U x x.1),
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
  have hsec_y : openRetract'' U x y = ⟨y, hy⟩ := dite_eq_left hy
  rw [hsec_y] at hyU ht ⊢
  rw [pushforwardOpenVec''_mem σ hy]
  have heq := open_triv_coord_eq' hyU hyM ht
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (σ ⟨y, hy⟩))
  rw [ContinuousLinearEquiv.symm_apply_apply] at heq; exact heq.symm

/-- Naturality of the Newton--Coriolis two-form under inclusion `W ≤ U` of open submanifolds. -/
theorem newtonCoriolisForm_pullbackInclusion [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    (G : GalileiManifold I M ⊤ n)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {W U : TopologicalSpace.Opens M} (hWU : W ≤ U)
    {vW : ∀ w : W, TangentSpace I w} {vU : ∀ u : U, TangentSpace I u}
    (hvW : (G.pullbackOpen W).IsUnitTimelike vW) (hvWs : CMDiff ∞ (T% vW))
    (hvU : (G.pullbackOpen U).IsUnitTimelike vU) (hvUs : CMDiff ∞ (T% vU))
    (hveq : ∀ w : W,
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w (vW w) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (TopologicalSpace.Opens.inclusion hWU w)
          (vU (TopologicalSpace.Opens.inclusion hWU w))) :
    newtonCoriolisForm (G.pullbackOpen W) hvW hvWs (pullbackOpenCovariantDerivative cov W) =
      TauCeti.mpullback I I (TopologicalSpace.Opens.inclusion hWU)
        (newtonCoriolisForm (G.pullbackOpen U) hvU hvUs
          (pullbackOpenCovariantDerivative cov U)) := by
  let ιWU := TopologicalSpace.Opens.inclusion hWU
  ext w V
  let wU := ιWU w
  let eW := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w
  let eU := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) wU
  let t : TangentSpace I w ≃L[ℝ] TangentSpace I wU := eW.trans eU.symm
  have hmV : (fun i ↦ mfderiv I I ιWU w (![V 0, V 1] i)) = ![t (V 0), t (V 1)] := by
    ext i; fin_cases i
    · change mfderiv I I ιWU w (V 0) = eU.symm (eW (V 0))
      rw [TauCeti.Manifold.mfderiv_inclusion_apply]
      dsimp only [eU, eW]
      rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    · change mfderiv I I ιWU w (V 1) = eU.symm (eW (V 1))
      rw [TauCeti.Manifold.mfderiv_inclusion_apply]
      dsimp only [eU, eW]
      rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  have hmetric (a b : TangentSpace I w) :
      covariantSpaceMetric (G.pullbackOpen W) hvW hvWs w a b =
        covariantSpaceMetric (G.pullbackOpen U) hvU hvUs wU (t a) (t b) := by
    let B : TangentSpace I w →L[ℝ] TangentSpace I w →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ (covariantSpaceMetric (G.pullbackOpen U) hvU hvUs wU (t p)).comp
            t.toContinuousLinearMap
          map_add' := fun _ _ ↦ by ext q; simp
          map_smul' := fun _ _ ↦ by ext q; simp }
    have hB (p q) : B p q = covariantSpaceMetric (G.pullbackOpen U) hvU hvUs wU (t p) (t q) := rfl
    have hBv (p) : B p (vW w) = 0 := by
      rw [hB, show t (vW w) = vU wU from by
          change eU.symm (eW (vW w)) = vU wU; rw [hveq w]; exact eU.symm_apply_apply _,
        covariantSpaceMetric_timelike_right]
    have hBsharp (p) (β : TangentSpace I w →L[ℝ] ℝ) :
        B p ((G.pullbackOpen W).sharp w β) =
          β p - β (vW w) * (G.pullbackOpen W).clockForm w ![p] := by
      let βU : TangentSpace I wU →L[ℝ] ℝ := β ∘L t.symm.toContinuousLinearMap
      have hsh : t ((G.pullbackOpen W).sharp w β) = (G.pullbackOpen U).sharp wU βU := by
        change eU.symm (eW ((G.pullbackOpen W).sharp w β)) = _
        rw [GalileiManifold.pullbackOpen_sharp, GalileiManifold.pullbackOpen_sharp,
          eW.apply_symm_apply]
        exact congrArg (fun γ : TangentSpace I wU.1 →L[ℝ] ℝ ↦ eU.symm (G.sharp wU.1 γ)) (by
          ext z
          dsimp only [βU]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
          congr 1
          refine (t.symm_apply_eq.mpr ?_).symm
          change eU.symm z = eU.symm (eW (eW.symm z))
          rw [eW.apply_symm_apply])
      rw [hB, hsh, covariantSpaceMetric_sharp]
      have hβp : βU (t p) = β p := by simp [βU]
      have hβv : βU (vU wU) = β (vW w) := by
        simp only [βU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        congr 1
        change eW.symm (eU (vU wU)) = vW w
        rw [← hveq w, eW.symm_apply_apply]
      have hτp : (G.pullbackOpen U).clockForm wU ![t p] = (G.pullbackOpen W).clockForm w ![p] := by
        rw [GalileiManifold.pullbackOpen_clockForm, GalileiManifold.pullbackOpen_clockForm,
          TauCeti.mpullback_apply, TauCeti.mpullback_apply]
        congr 1; ext i; fin_cases i
        rw [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.mfderiv_subtype_val]
        simp only [ContinuousLinearEquiv.coe_coe]
        change eU (eU.symm (eW p)) = eW p
        exact eU.apply_symm_apply (eW p)
      rw [hβp, hβv, hτp]
    rw [← covariantSpaceMetric_unique (G.pullbackOpen W) hvW hvWs w B hBv hBsharp, hB]
  obtain ⟨vExt, N, hN, hwN, _, hvExt_sm, hvExt_eq⟩ :=
    exists_bump_extension_vectorField w.1 W.isOpen w.2 (contMDiffOn_pushforwardOpenVec'' W hvWs)
  have hcov_eq (a : TangentSpace I w) :
      t ((pullbackOpenCovariantDerivative cov W) vW w a) =
        (pullbackOpenCovariantDerivative cov U) vU wU (t a) := by
    have hcovW := pullbackOpenCovariantDerivative_apply_of_eventuallyEq cov W
      (hvWs.mdifferentiable (by simp) w) ((hvExt_sm w.1).mdifferentiableAt (by simp))
      (Filter.eventuallyEq_of_mem ((continuousAt_subtype_val.preimage_mem_nhds
        (hN.mem_nhds hwN))) fun y hy ↦ by
        rw [hvExt_eq y.1 hy, pushforwardOpenVec''_mem vW y.2]) a
    have hevU : ∀ᶠ y : U in 𝓝 wU,
        vExt y.1 = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (vU y) := by
      have hsub : ∀ᶠ y : U in 𝓝 wU, y.1 ∈ N ∧ y.1 ∈ (W : Set M) :=
        Filter.inter_mem
          ((continuousAt_subtype_val (p := fun z : M ↦ z ∈ (U : Set M))).preimage_mem_nhds
            (hN.mem_nhds hwN))
          ((continuousAt_subtype_val (p := fun z : M ↦ z ∈ (U : Set M))).preimage_mem_nhds
            (W.isOpen.mem_nhds w.2))
      filter_upwards [hsub] with y ⟨hyN, hyW⟩
      rw [hvExt_eq y.1 hyN, pushforwardOpenVec''_mem vW hyW]
      have hvy := hveq ⟨y.1, hyW⟩
      have hinc : TopologicalSpace.Opens.inclusion hWU ⟨y.1, hyW⟩ = y := Subtype.ext rfl
      rw [hinc] at hvy; exact hvy
    have hcovU := pullbackOpenCovariantDerivative_apply_of_eventuallyEq cov U
      (hvUs.mdifferentiable (by simp) wU) ((hvExt_sm wU.1).mdifferentiableAt (by simp))
      hevU (t a)
    rw [hcovW, hcovU]
    change eU.symm (eW (eW.symm (cov vExt w.1 (eW a)))) =
      eU.symm (cov vExt wU.1 (eU (eU.symm (eW a))))
    rw [eW.apply_symm_apply, eU.apply_symm_apply]
  rw [show V = ![V 0, V 1] from by ext i; fin_cases i <;> rfl,
    newtonCoriolisForm_apply, TauCeti.mpullback_apply, hmV, newtonCoriolisForm_apply,
    hmetric ((pullbackOpenCovariantDerivative cov W) vW w (V 0)) (V 1),
    hmetric ((pullbackOpenCovariantDerivative cov W) vW w (V 1)) (V 0),
    hcov_eq (V 0), hcov_eq (V 1)]

end InclusionNaturality

private def bargmannFormOfFormTop1 {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₁ : GalileiManifold I N ((⊤ : ℕ∞) + 1) n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₁.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    BargmannForm (r := ⊤) G₁ :=
  (zeroBargmannForm G₁ le_top v₀ hv₀ hv₀s).addSmoothForm α hα

private lemma bargmannFormOfFormTop1_rep {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₁ : GalileiManifold I N ((⊤ : ℕ∞) + 1) n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₁.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    (bargmannFormOfFormTop1 G₁ v₀ hv₀ hv₀s α hα).rep univ v₀ = α := by
  dsimp only [bargmannFormOfFormTop1]
  rw [BargmannForm.addSmoothForm_rep, zeroBargmannForm_rep_self, zero_add]

private def bargmannFormOfFormTop {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₀ : GalileiManifold I N ⊤ n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₀.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    BargmannForm (r := ⊤) G₀ :=
  bargmannFormOfFormTop1 G₀ v₀ hv₀ hv₀s α hα

private lemma bargmannFormOfFormTop_rep {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₀ : GalileiManifold I N ⊤ n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₀.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    (bargmannFormOfFormTop G₀ v₀ hv₀ hv₀s α hα).rep univ v₀ = α :=
  bargmannFormOfFormTop1_rep G₀ v₀ hv₀ hv₀s α hα

section ExtendedTorsionEquivalence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- **Extended-torsion equivalence for Newtonian connections (Section 4.2, lines 1009–1014)**:
a smooth covariant derivative `cov` on `(M, τ, h)` is Newtonian if and only if around every point
`x₀ ∈ M` there exist an open neighborhood `W` of `x₀`, a Bargmann form `BW` on `G.pullbackOpen W`,
and a smooth unit timelike vector field `vW` on `W` such that `cov|_W` is a torsion-free Galilei
connection with vanishing mass torsion (`da + Ω = 0`). -/
theorem isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    IsNewtonianConnection G cov ↔
      ∀ x₀ : M, ∃ (W : TopologicalSpace.Opens M)
        (BW : BargmannForm (r := ⊤) (G.pullbackOpen W))
        (vW : ∀ y : W, TangentSpace I y)
        (hvW : (G.pullbackOpen W).IsUnitTimelike vW)
        (hvWs : CMDiff ∞ (T% vW)),
        x₀ ∈ W ∧
        IsGalileiConnection (G.pullbackOpen W) (pullbackOpenCovariantDerivative cov W) ∧
        (pullbackOpenCovariantDerivative cov W).torsion = 0 ∧
        massTorsion (G.pullbackOpen W) BW hvW hvWs (pullbackOpenCovariantDerivative cov W) = 0 := by
  constructor
  · intro hnewt x₀
    have : IsManifold I (∞ + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨U_fr, F, hU_fr, hx₀U_fr⟩ := G.exists_local_smooth_frame (r := ⊤) x₀
    let U : TopologicalSpace.Opens M := ⟨U_fr, hU_fr⟩
    let GU := G.pullbackOpen U
    let covU := pullbackOpenCovariantDerivative cov U
    have hnewtU : IsNewtonianConnection GU covU := isNewtonianConnection_pullbackOpen hnewt U
    let vU : ∀ y : U, TangentSpace I y := pullbackOpenVectorField U F.timelike
    have hvU : GU.IsUnitTimelike vU :=
      G.isUnitTimelike_pullbackOpenVectorField U F.timelike_unit
    have hvUs : CMDiff ∞ (T% vU) := contMDiff_pullbackOpenVectorField U F.timelike_smooth
    let ΩU := newtonCoriolisForm GU hvU hvUs covU
    have hΩU_sm : IsSmoothForm I ∞ ΩU := isSmoothForm_newtonCoriolisForm GU hvU hvUs covU
    have hΩU_cl : mextDeriv ΩU = 0 :=
      (isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero hvU hvUs
        hnewtU.isGalilei hnewtU.torsion_eq_zero).mp hnewtU
    obtain ⟨V, αU, hx₀V, hαU_sm, hαU_d⟩ := exists_local_primitive_of_closed (le_top : (1 : ℕ∞) ≤ ⊤)
      (-ΩU) hΩU_sm.neg (by rw [mextDeriv_neg, hΩU_cl, neg_zero]) ⟨x₀, hx₀U_fr⟩
    let W : TopologicalSpace.Opens M :=
      ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V V.isOpen⟩
    have hx₀W : x₀ ∈ W := ⟨⟨x₀, hx₀U_fr⟩, hx₀V, rfl⟩
    have hWU : W ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
    let ιWU := TopologicalSpace.Opens.inclusion hWU
    let vW : ∀ w : W, TangentSpace I w := pullbackOpenVectorField W F.timelike
    have hvW : (G.pullbackOpen W).IsUnitTimelike vW :=
      G.isUnitTimelike_pullbackOpenVectorField W (fun y hy ↦ F.timelike_unit y (hWU hy))
    have hvWs : CMDiff ∞ (T% vW) :=
      contMDiff_pullbackOpenVectorField W (F.timelike_smooth.mono hWU)
    have hveq (w : W) :
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w (vW w) =
          TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιWU w) (vU (ιWU w)) := by
      dsimp only [vW, vU]
      rw [pullbackOpenVectorField_apply, pullbackOpenVectorField_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hΩ_pull := newtonCoriolisForm_pullbackInclusion G cov hWU hvW hvWs hvU hvUs hveq
    let αW : RoughForm I W ℝ 1 := TauCeti.mpullback I I ιWU αU
    have hαW_sm : IsSmoothForm I ∞ αW :=
      (isSmoothForm_def ∞ αW).mpr fun w ↦
        ((isSmoothForm_def ∞ αU).mp hαU_sm).contMDiffAt.mpullback_form
          ((contMDiff_inclusion hWU).contMDiffAt (x := w)) le_top
    have hdαW : mextDeriv αW = -newtonCoriolisForm (G.pullbackOpen W) hvW hvWs
        (pullbackOpenCovariantDerivative cov W) := by
      rw [hΩ_pull]; ext w A
      dsimp only [αW]
      rw [← TauCeti.mpullback_inclusion_mextDeriv hWU αU, Pi.neg_apply,
        ContinuousAlternatingMap.neg_apply, TauCeti.mpullback_inclusion_apply,
        TauCeti.mpullback_inclusion_apply]
      have hwV : ιWU w ∈ V := by
        obtain ⟨y, hyV, hyw⟩ := w.2
        have hy_eq : y = ιWU w := Subtype.ext hyw
        rw [← hy_eq]; exact hyV
      have hd := hαU_d (ιWU w) hwV
      rw [Pi.neg_apply] at hd
      dsimp only [ΩU, GU, covU] at hd
      exact congrArg (fun φ ↦ φ A) hd
    let BW := bargmannFormOfFormTop (G.pullbackOpen W) vW hvW hvWs αW hαW_sm
    have hnewtW := isNewtonianConnection_pullbackOpen hnewt W
    have hBW_rep : BW.rep univ vW = αW :=
      bargmannFormOfFormTop_rep (G.pullbackOpen W) vW hvW hvWs αW hαW_sm
    refine ⟨W, BW, vW, hvW, hvWs, hx₀W, hnewtW.isGalilei, hnewtW.torsion_eq_zero, ?_⟩
    rw [massTorsion_def, hBW_rep, hdαW, neg_add_cancel]
  · intro hloc
    refine isNewtonianConnection_of_forall_open_pullbackOpen fun x₀ ↦ ?_
    obtain ⟨W, BW, vW, hvW, hvWs, hx₀W, hconnW, hTW, hmW⟩ := hloc x₀
    have ha_sm : IsSmoothForm I ∞ (BW.rep univ vW) :=
      (isSmoothForm_def ∞ _).mpr (contMDiffOn_univ.mp (BW.rep_smooth isOpen_univ
        (fun y _ ↦ hvW y trivial) hvWs.contMDiffOn))
    have hΩ_eq : newtonCoriolisForm (G.pullbackOpen W) hvW hvWs
        (pullbackOpenCovariantDerivative cov W) = -mextDeriv (BW.rep univ vW) := by
      rw [massTorsion_def] at hmW
      exact eq_neg_of_add_eq_zero_right hmW
    have hdΩ : mextDeriv (newtonCoriolisForm (G.pullbackOpen W) hvW hvWs
        (pullbackOpenCovariantDerivative cov W)) = 0 := by
      rw [hΩ_eq, mextDeriv_neg, mextDeriv_mextDeriv _
        ((isSmoothBundleForm_def 2 _).mpr ((isSmoothForm_def 2 _).mp
          (ha_sm.of_le (by simp)))), neg_zero]
    exact ⟨W, hx₀W,
      (isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero hvW hvWs hconnW hTW).mpr hdΩ⟩

/-- Extended-torsion characterization for a given smooth Galilei connection `cov`: `cov` is
Newtonian if and only if around every point there exist an open neighborhood `W`, a Bargmann form
`BW`, and a unit timelike field `vW` such that `cov|_W` has vanishing torsion and mass torsion. -/
theorem isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero_of_isGalileiConnection
    {n : ℕ} {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hconn : IsGalileiConnection G cov) :
    IsNewtonianConnection G cov ↔
      ∀ x₀ : M, ∃ (W : TopologicalSpace.Opens M)
        (BW : BargmannForm (r := ⊤) (G.pullbackOpen W))
        (vW : ∀ y : W, TangentSpace I y)
        (hvW : (G.pullbackOpen W).IsUnitTimelike vW)
        (hvWs : CMDiff ∞ (T% vW)),
        x₀ ∈ W ∧
        (pullbackOpenCovariantDerivative cov W).torsion = 0 ∧
        massTorsion (G.pullbackOpen W) BW hvW hvWs (pullbackOpenCovariantDerivative cov W) = 0 := by
  rw [isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero]
  constructor
  · intro h x₀
    obtain ⟨W, BW, vW, hvW, hvWs, hx₀W, _, hTW, hmW⟩ := h x₀
    exact ⟨W, BW, vW, hvW, hvWs, hx₀W, hTW, hmW⟩
  · intro h x₀
    obtain ⟨W, BW, vW, hvW, hvWs, hx₀W, hTW, hmW⟩ := h x₀
    exact ⟨W, BW, vW, hvW, hvWs, hx₀W, isGalileiConnection_pullbackOpen hconn W, hTW, hmW⟩

/-- Around any point `x₀` of a manifold with a Newtonian connection `cov`, there exist an open
neighborhood `W` of `x₀` and a Bargmann form `BW` on `G.pullbackOpen W` such that the mass
torsion of `cov|_W` with respect to `BW` and *every* smooth unit timelike vector field `v'` on `W`
vanishes. -/
theorem exists_open_bargmannForm_massTorsion_eq_zero_forall {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnewt : IsNewtonianConnection G cov) (x₀ : M) :
    ∃ (W : TopologicalSpace.Opens M) (BW : BargmannForm (r := ⊤) (G.pullbackOpen W)),
      x₀ ∈ W ∧ IsGalileiConnection (G.pullbackOpen W) (pullbackOpenCovariantDerivative cov W) ∧
      (pullbackOpenCovariantDerivative cov W).torsion = 0 ∧
      ∀ (v' : ∀ y : W, TangentSpace I y) (hv' : (G.pullbackOpen W).IsUnitTimelike v')
        (hv's : CMDiff ∞ (T% v')),
        massTorsion (G.pullbackOpen W) BW hv' hv's (pullbackOpenCovariantDerivative cov W) = 0 := by
  obtain ⟨W, BW, vW, hvW, hvWs, hx₀W, hconnW, hTW, hmW⟩ :=
    isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero.mp hnewt x₀
  refine ⟨W, BW, hx₀W, hconnW, hTW, fun v' hv' hv's ↦ ?_⟩
  rw [massTorsion_eq_of_torsion_eq_zero (G.pullbackOpen W) BW hvW hvWs hv' hv's hconnW hTW, hmW]

end ExtendedTorsionEquivalence

section NewtonianGravityWitness

variable {n : ℕ}

/-- `flatGalileiManifold hn` viewed at explicit regularity `⊤` for connection APIs. -/
def flatGalileiManifoldTop (hn : 1 ≤ n) :
    GalileiManifold 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ⊤ n :=
  flatGalileiManifold hn

/-- Coordinate timelike unit vector field `∂_t` on `GalileiModelSpacetime n`. -/
def flatModelTimelike (n : ℕ) (x : GalileiModelSpacetime n) :
    TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x :=
  ofModelVec x (timelikeBasisVec n)

private lemma flatGalilei_clockForm_apply (hn : 1 ≤ n) (x : GalileiModelSpacetime n)
    (u : Fin 1 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    (flatGalileiManifoldTop hn).clockForm x u = dtCovector n (toModelVec (u 0)) := by
  change (1 : ℝ) * modelDtForm n x u = dtCovector n (toModelVec (u 0))
  rw [one_mul, modelDtForm_apply]

private lemma flatGalilei_clockForm_eq (hn : 1 ≤ n) (x : GalileiModelSpacetime n) :
    (flatGalileiManifoldTop hn).clockForm x = modelDtForm n x := by
  ext u
  rw [flatGalilei_clockForm_apply, modelDtForm_apply]

private lemma flatGalilei_spaceMetric_eq (hn : 1 ≤ n) :
    (flatGalileiManifoldTop hn).spaceMetric = flatModelSpaceMetric n := rfl

private lemma dtCovector_apply' (w : GalileiModelSpacetime n) : dtCovector n w = w.1 := rfl
private lemma dxCovector_apply' (a : Fin n) (w : GalileiModelSpacetime n) :
    dxCovector a w = w.2.ofLp a := rfl
private lemma timelikeBasisVec_fst' : (timelikeBasisVec n).1 = 1 := rfl
private lemma timelikeBasisVec_snd' : (timelikeBasisVec n).2 = 0 := rfl
private lemma spacelikeBasisVec_fst' (a : Fin n) : (spacelikeBasisVec a).1 = 0 := rfl
private lemma spacelikeBasisVec_snd' (a : Fin n) :
    (spacelikeBasisVec a).2 = EuclideanSpace.single a 1 := rfl

/-- `flatModelTimelike n` is unit timelike on `flatGalileiManifoldTop hn`. -/
theorem flatModelTimelike_isUnitTimelike (hn : 1 ≤ n) :
    (flatGalileiManifoldTop hn).IsUnitTimelike (flatModelTimelike n) := by
  intro x _
  rw [flatGalilei_clockForm_apply]
  change dtCovector n (toModelVec (ofModelVec x (timelikeBasisVec n))) = 1
  rw [toModelVec_ofModelVec, dtCovector_apply', timelikeBasisVec_fst']

/-- `flatModelTimelike n` is `C^∞` on `GalileiModelSpacetime n`. -/
theorem flatModelTimelike_cmdiff (n : ℕ) :
    ContMDiff 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent ∞
      (fun x ↦ (flatModelTimelike n x :
        TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) :=
  contMDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn
    (V := fun y : GalileiModelSpacetime n ↦
      (flatModelTimelike n y : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y))).mpr
    contDiffOn_const)

private lemma dtCovector_timelike' : dtCovector n (timelikeBasisVec n) = 1 := rfl
private lemma dtCovector_spacelike' (a : Fin n) : dtCovector n (spacelikeBasisVec a) = 0 := rfl
private lemma dxCovector_timelike' (a : Fin n) : dxCovector a (timelikeBasisVec n) = 0 := rfl
private lemma dxCovector_spacelike' (a b : Fin n) :
    dxCovector a (spacelikeBasisVec b) = if b = a then 1 else 0 := by
  simp [dxCovector_apply', spacelikeBasisVec_snd', EuclideanSpace.single, eq_comm]

private lemma model_vec_decomp' (w : GalileiModelSpacetime n) :
    w = dtCovector n w • timelikeBasisVec n +
      ∑ a : Fin n, dxCovector a w • spacelikeBasisVec a := by
  ext i
  · simp [dtCovector_apply', timelikeBasisVec_fst', spacelikeBasisVec_fst', Prod.fst_sum]
  · simp [dxCovector_apply', timelikeBasisVec_snd', spacelikeBasisVec_snd', Prod.snd_sum,
      EuclideanSpace.single, Pi.single_apply]

private lemma flat_timelikeRiemannianMetric_apply (hn : 1 ≤ n)
    (x u₀ w₀ : GalileiModelSpacetime n) :
    timelikeRiemannianMetric (flatGalileiManifoldTop hn) (flatModelTimelike_isUnitTimelike hn)
        (flatModelTimelike_cmdiff n) x (ofModelVec x u₀) (ofModelVec x w₀) =
      dtCovector n u₀ * dtCovector n w₀ + ∑ a : Fin n, dxCovector a u₀ * dxCovector a w₀ := by
  let G := flatGalileiManifoldTop hn
  let hv₀ := flatModelTimelike_isUnitTimelike hn
  let hv₀s := flatModelTimelike_cmdiff n
  let v₀ := flatModelTimelike n
  let α₀ : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ :=
    ofModelCovector x (dtCovector n u₀ • dtCovector n +
      ∑ a : Fin n, dxCovector a u₀ • dxCovector a)
  have hα_t : α₀ (v₀ x) = dtCovector n u₀ := by
    simp [α₀, v₀, flatModelTimelike, dtCovector_timelike', dxCovector_timelike']
  have hα_sp (a : Fin n) : α₀ (ofModelVec x (spacelikeBasisVec a)) = dxCovector a u₀ := by
    simp [α₀, dtCovector_spacelike', dxCovector_spacelike']
  have hsharp : G.timelikeSharpEquiv (hv₀ x trivial) α₀ = ofModelVec x u₀ := by
    apply (Module.evalEquiv ℝ (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x)).injective
    ext β
    simp only [Module.evalEquiv_apply, GalileiManifold.timelikeSharpEquiv_apply, Dual.eval_apply]
    rw [map_add, map_smul, smul_eq_mul]
    have hsp : G.spaceMetric x α₀ β.toContinuousLinearMap =
        ∑ a : Fin n, dxCovector a u₀ *
          β.toContinuousLinearMap (ofModelVec x (spacelikeBasisVec a)) := by
      rw [show G.spaceMetric = flatModelSpaceMetric n from flatGalilei_spaceMetric_eq hn,
        flatModelSpaceMetric_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hα_sp a]
    change β.toContinuousLinearMap (G.sharp x α₀) + α₀ (v₀ x) * β.toContinuousLinearMap (v₀ x) =
      β.toContinuousLinearMap (ofModelVec x u₀)
    rw [G.apply_sharp, hsp, hα_t]
    conv_rhs =>
      rw [show ofModelVec x u₀ = dtCovector n u₀ • v₀ x +
          ∑ a : Fin n, dxCovector a u₀ • ofModelVec x (spacelikeBasisVec a) from by
        change u₀ = _; exact model_vec_decomp' u₀]
      rw [map_add, map_sum]; simp only [map_smul, smul_eq_mul]
    ring
  have hsymm : (G.timelikeSharpEquiv (hv₀ x trivial)).symm (ofModelVec x u₀) = α₀ :=
    (G.timelikeSharpEquiv (hv₀ x trivial)).symm_apply_eq.mpr hsharp.symm
  rw [timelikeRiemannianMetric_apply, timelikeMetricAt_apply, hsymm]
  simp only [α₀, ofModelCovector_apply, toModelVec_ofModelVec, add_apply,
    smul_apply, sum_apply, smul_eq_mul]

private lemma flat_leviCivita_const (hn : 1 ≤ n) (u₀ w₀ : GalileiModelSpacetime n)
    (x : GalileiModelSpacetime n) :
    (timelikeRiemannianMetric (flatGalileiManifoldTop hn) (flatModelTimelike_isUnitTimelike hn)
      (flatModelTimelike_cmdiff n)).leviCivitaConnection
        (fun y ↦ ofModelVec y u₀) x (ofModelVec x w₀) = 0 := by
  let G := flatGalileiManifoldTop hn
  let g := timelikeRiemannianMetric G (flatModelTimelike_isUnitTimelike hn)
    (flatModelTimelike_cmdiff n)
  have hconst_md (c : GalileiModelSpacetime n) :
      ContMDiff 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent ∞
        (fun y ↦ (ofModelVec y c :
          TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) :=
    contMDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn
      (V := fun z : GalileiModelSpacetime n ↦
        (ofModelVec z c : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) z))).mpr contDiffOn_const)
  refine (g.nondegenerate x).1 _ fun z₀ ↦ ?_
  have h2 := g.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
    ((hconst_md w₀ x).mdifferentiableAt (by simp))
    ((hconst_md u₀ x).mdifferentiableAt (by simp))
    ((hconst_md (toModelVec z₀) x).mdifferentiableAt (by simp))
  rw [g.koszul_apply] at h2
  have hd_zero (a b c : GalileiModelSpacetime n) :
      mvfderiv 𝓘(ℝ, GalileiModelSpacetime n)
        (fun y ↦ g y (ofModelVec y a) (ofModelVec y b)) x (ofModelVec x c) = 0 := by
    rw [show (fun y ↦ g y (ofModelVec y a) (ofModelVec y b)) =
        fun _ ↦ dtCovector n a * dtCovector n b + ∑ k : Fin n, dxCovector k a * dxCovector k b
      from funext fun y ↦ flat_timelikeRiemannianMetric_apply hn y a b, mvfderiv_const, zero_apply]
  have hbr_zero (a b : GalileiModelSpacetime n) :
      mlieBracket 𝓘(ℝ, GalileiModelSpacetime n)
        (fun y ↦ ofModelVec y a) (fun y ↦ ofModelVec y b) x = 0 :=
    VectorField.mlieBracket_const_model_space a b x
  rw [hd_zero u₀ (toModelVec z₀) w₀, hd_zero (toModelVec z₀) w₀ u₀, hd_zero w₀ u₀ (toModelVec z₀),
    hbr_zero w₀ u₀, hbr_zero w₀ (toModelVec z₀), hbr_zero u₀ (toModelVec z₀)] at h2
  simp only [map_zero, zero_apply, sub_zero, add_zero] at h2
  change g x (g.leviCivitaConnection (fun y ↦ ofModelVec y u₀) x (ofModelVec x w₀))
    (ofModelVec x (toModelVec z₀)) = 0
  linarith

private lemma flat_leviCivita_isGalilei (hn : 1 ≤ n) :
    IsGalileiConnection (flatGalileiManifoldTop hn)
      (timelikeRiemannianMetric (flatGalileiManifoldTop hn) (flatModelTimelike_isUnitTimelike hn)
        (flatModelTimelike_cmdiff n)).leviCivitaConnection := by
  let G := flatGalileiManifoldTop hn
  let hv₀ := flatModelTimelike_isUnitTimelike hn
  let hv₀s := flatModelTimelike_cmdiff n
  let g := timelikeRiemannianMetric G hv₀ hv₀s
  let nablag := g.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  let v₀ := flatModelTimelike n
  have hτ_compat : ∀ ⦃x : GalileiModelSpacetime n⦄
      ⦃Y : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y⦄,
      MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent
        (fun y ↦ (Y y : TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) x →
      ∀ u : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x,
        mvfderiv 𝓘(ℝ, GalileiModelSpacetime n) (fun y ↦ G.clockForm y ![Y y]) x u =
          G.clockForm x ![nablag Y x u] := by
    intro x Y hY u
    rw [show (fun y ↦ G.clockForm y ![Y y]) = fun y ↦ g y (Y y) (v₀ y) from
        funext fun y ↦ (timelikeRiemannianMetric_timelike_right G hv₀ hv₀s y (Y y)).symm,
      hlc.isMetricCompatible.mvfderiv_eq hY ((hv₀s x).mdifferentiableAt (by simp)) u,
      timelikeRiemannianMetric_timelike_right,
      show nablag v₀ x u = 0 from flat_leviCivita_const hn (timelikeBasisVec n) (toModelVec u) x,
      map_zero, add_zero]
  refine ⟨hτ_compat, fun x α β hα hβ u ↦ ?_⟩
  have hsharp_md {φ : RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 1}
      (hφ : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n)
        (𝓘(ℝ, GalileiModelSpacetime n).prod 𝓘(ℝ, GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ) y (φ y)) x) :
      MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent
        (fun y ↦ ((G.sharp y (covectorAt φ y) :
          TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y) :
          TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) x := by
    have hcov_md := (TauCeti.mdifferentiableAt_ofSubsingleton_iff
      (I := 𝓘(ℝ, GalileiModelSpacetime n)) (F := ℝ) (V := Bundle.Trivial _ ℝ)
      (α := fun y ↦ (covectorAt φ y : TangentSpace _ y →L[ℝ] Bundle.Trivial _ ℝ y))
      (x₀ := x)).mp (by
        simpa only [show ∀ y, ContinuousAlternatingMap.ofSubsingleton ℝ
          (TangentSpace _ y) (Bundle.Trivial _ ℝ y) 0 (covectorAt φ y) = φ y from
          fun y ↦ ofCovectorAt_covectorAt φ y] using hφ)
    have hval_md : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, ℝ)
        (fun y ↦ covectorAt φ y (v₀ y)) x := by
      have hsec := hcov_md.clm_bundle_apply ((hv₀s x).mdifferentiableAt (by simp))
      rw [mdifferentiableAt_section] at hsec
      simpa [Bundle.Trivial.eq_trivialization _ ℝ (trivializationAt ℝ (Trivial _ ℝ) x)] using hsec
    refine (mdifferentiableAt_add_section
      ((g.contMDiff_inverse.mdifferentiable (by simp) x).clm_bundle_apply hcov_md)
      (mdifferentiableAt_neg_section
        (hval_md.smul_section ((hv₀s x).mdifferentiableAt (by simp))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq ?_))
    change G.sharp y (covectorAt φ y) =
      (g y).inverse (covectorAt φ y) + -(covectorAt φ y (v₀ y) • v₀ y)
    rw [← sub_eq_add_neg]; refine eq_sub_of_add_eq ?_
    change G.sharp y (covectorAt φ y) + covectorAt φ y (v₀ y) • v₀ y =
      (g y).inverse (covectorAt φ y)
    rw [g.inverse_apply]
    dsimp only [g]
    exact (timelikeRiemannianMetric_sharp_apply G hv₀ hv₀s y (covectorAt φ y)).symm
  have hY_md := hsharp_md hα
  have hZ_md := hsharp_md hβ
  rw [show (fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y)) =
      fun y ↦ g y (G.sharp y (covectorAt α y)) (G.sharp y (covectorAt β y)) from
      funext fun y ↦ (timelikeRiemannianMetric_sharp_spaceMetric G hv₀ hv₀s y _ _).symm,
    hlc.isMetricCompatible.mvfderiv_eq hY_md hZ_md u]
  have heval {γ : RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 1}
      {W : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y}
      (hW : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent
        (fun y ↦ (W y : TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) x)
      (h0 : ∀ y, G.clockForm y ![W y] = 0) :
      g x (nablag W x u) (G.sharp x (covectorAt γ x)) = covectorAt γ x (nablag W x u) := by
    rw [timelikeRiemannianMetric_apply, timelikeMetricAt_sharp_right,
      show G.clockForm x ![nablag W x u] = 0 from by
        rw [← hτ_compat hW u, show (fun y ↦ G.clockForm y ![W y]) = fun _ ↦ (0 : ℝ) from
          funext h0, mvfderiv_const, zero_apply], mul_zero, sub_zero]
  rw [g.apply_comm x (G.sharp x (covectorAt α x)),
    heval hZ_md (fun y ↦ G.clockForm_sharp y _),
    heval hY_md (fun y ↦ G.clockForm_sharp y _), add_comm]

/-- Endomorphism-valued `1`-form `A_w u = x^1 dt(w) dt(u) ∂_1` defining `Γ^1_{00} = x^1`. -/
def gravityPerturbation (hn : 1 ≤ n) (x : GalileiModelSpacetime n) :
    TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ]
      TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ]
      TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x :=
  let a₀ : Fin n := ⟨0, hn⟩
  (x.2.ofLp a₀ • ofModelCovector x (dtCovector n)).smulRight
    ((ofModelCovector x (dtCovector n)).smulRight (ofModelVec x (spacelikeBasisVec a₀)))

@[simp]
theorem gravityPerturbation_apply (hn : 1 ≤ n) (x : GalileiModelSpacetime n)
    (w u : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    gravityPerturbation hn x w u =
      (dtCovector n (toModelVec w) * dtCovector n (toModelVec u) * x.2.ofLp ⟨0, hn⟩) •
        ofModelVec x (spacelikeBasisVec ⟨0, hn⟩) := by
  dsimp only [gravityPerturbation]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ofModelCovector_apply, smul_eq_mul,
    smul_smul]
  congr 1; ring

/-- **Newtonian gravity connection** (`Γ^1_{00} = x^1`) on `flatGalileiManifoldTop hn` (`1 ≤ n`),
modeling the quadratic gravitational potential `Φ(x) = (1/2) (x^1)^2` and demonstrating non-vacuity
of `IsNewtonianConnection` by exhibiting non-zero curvature `R(∂_1, ∂_t) ∂_t = ∂_1 ≠ 0`. -/
def newtonianGravityConnection (hn : 1 ≤ n) :
    CovariantDerivative 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n)
      (fun x : GalileiModelSpacetime n ↦ TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :=
  (timelikeRiemannianMetric (flatGalileiManifoldTop hn) (flatModelTimelike_isUnitTimelike hn)
    (flatModelTimelike_cmdiff n)).leviCivitaConnection.addOneForm (gravityPerturbation hn)

theorem newtonianGravityConnection_def (hn : 1 ≤ n) :
    newtonianGravityConnection hn =
      (timelikeRiemannianMetric (flatGalileiManifoldTop hn) (flatModelTimelike_isUnitTimelike hn)
        (flatModelTimelike_cmdiff n)).leviCivitaConnection.addOneForm (gravityPerturbation hn) := by
  rfl

instance instContMDiffCovariantDerivative_newtonianGravityConnection (hn : 1 ≤ n) :
    CovariantDerivative.ContMDiffCovariantDerivative (newtonianGravityConnection hn) ∞ := by
  let g := timelikeRiemannianMetric (flatGalileiManifoldTop hn)
    (flatModelTimelike_isUnitTimelike hn) (flatModelTimelike_cmdiff n)
  have hlc_cd := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let _ := hlc_cd
  have hA : ∀ (σ : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y),
      ContMDiff 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent ∞
        (fun y ↦ (σ y : TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) →
      ContMDiff 𝓘(ℝ, GalileiModelSpacetime n)
        (𝓘(ℝ, GalileiModelSpacetime n).prod
          𝓘(ℝ, GalileiModelSpacetime n →L[ℝ] GalileiModelSpacetime n)) ∞
        (fun y ↦ TotalSpace.mk' (GalileiModelSpacetime n →L[ℝ] GalileiModelSpacetime n)
          (E := fun z ↦ TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) z →L[ℝ]
            TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) z) y (gravityPerturbation hn y (σ y))) := by
    intro σ hσ
    rw [Manifold.contMDiff_hom_iff]; intro U hU
    have hσ_cd : ContDiff ℝ ∞ (fun y ↦ toModelVec (σ y)) :=
      contDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn
        (V := fun y : GalileiModelSpacetime n ↦
          (σ y : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y))).mp hσ.contMDiffOn)
    have hU_cd : ContDiff ℝ ∞ (fun y ↦ toModelVec (U y)) :=
      contDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn
        (V := fun y : GalileiModelSpacetime n ↦
          (U y : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y))).mp hU.contMDiffOn)
    have hx_cd : ContDiff ℝ ∞ (fun y : GalileiModelSpacetime n ↦ y.2.ofLp ⟨0, hn⟩) :=
      ((EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).contDiff (𝕜 := ℝ)).comp contDiff_snd
    have hprod_cd : ContDiff ℝ ∞ (fun y ↦
        (dtCovector n (toModelVec (σ y)) * dtCovector n (toModelVec (U y)) * y.2.ofLp ⟨0, hn⟩) •
          spacelikeBasisVec (⟨0, hn⟩ : Fin n)) :=
      ((((dtCovector n).contDiff.comp hσ_cd).mul ((dtCovector n).contDiff.comp hU_cd)).mul
        hx_cd).smul contDiff_const
    exact contMDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn
      (V := fun y : GalileiModelSpacetime n ↦
        (gravityPerturbation hn y (σ y) (U y) :
          TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y))).mpr
      (hprod_cd.contDiffOn.congr fun y _ ↦ by
        rw [gravityPerturbation_apply]; rfl))
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ_sm : ContMDiff 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent ∞
      (fun y ↦ (σ y : TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) :=
    fun x ↦ (hσ x (mem_univ x)).contMDiffAt univ_mem
  exact ((hlc_cd.contMDiff.contMDiff hσ).add_section
    (hA σ hσ_sm).contMDiffOn).congr fun y _ ↦ by
    simp only [newtonianGravityConnection_def, CovariantDerivative.addOneForm_apply]; rfl

/-- The Newton--Coriolis `2`-form of `newtonianGravityConnection hn` with respect to `v₀ = ∂_t`
is the exact `2`-form `d(-(1/2)(x^1)^2 dt) = x^1 dt ∧ dx^1`. -/
theorem newtonianGravityConnection_newtonCoriolisForm (hn : 1 ≤ n) :
    newtonCoriolisForm (flatGalileiManifoldTop hn) (flatModelTimelike_isUnitTimelike hn)
        (flatModelTimelike_cmdiff n) (newtonianGravityConnection hn) =
      mextDeriv (fun x : GalileiModelSpacetime n ↦
        (-(1 / 2 : ℝ) * (x.2.ofLp ⟨0, hn⟩) ^ 2) • modelDtForm n x) := by
  let G := flatGalileiManifoldTop hn
  let hv₀ := flatModelTimelike_isUnitTimelike hn
  let hv₀s := flatModelTimelike_cmdiff n
  let cov := newtonianGravityConnection hn
  let a₀ : Fin n := ⟨0, hn⟩
  let f : GalileiModelSpacetime n → ℝ := fun x ↦ -(1 / 2 : ℝ) * (x.2.ofLp a₀) ^ 2
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_const.mul
      ((((EuclideanSpace.proj a₀).contDiff (𝕜 := ℝ)).comp contDiff_snd).pow 2)
  have hf_deriv (x : GalileiModelSpacetime n)
      (u : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
      mvfderiv 𝓘(ℝ, GalileiModelSpacetime n) f x u =
        -(x.2.ofLp a₀ * dxCovector a₀ (toModelVec u)) := by
    let p : GalileiModelSpacetime n →L[ℝ] ℝ := dxCovector a₀
    have hp_md : HasFDerivAt p p x := p.hasFDerivAt
    have hder : (-(1 / 2 : ℝ)) • (p x • p + p x • p) = (-(x.2.ofLp a₀)) • p := by
      apply ContinuousLinearMap.ext; intro w
      simp only [smul_apply, add_apply, smul_eq_mul]
      rw [dxCovector_apply']
      ring
    have hsq : HasFDerivAt (fun y ↦ -(1 / 2 : ℝ) * (p y) ^ 2)
        ((-(x.2.ofLp a₀)) • p) x := by
      simpa only [sq, Pi.mul_apply, hder] using (hp_md.mul hp_md).const_mul (-(1 / 2 : ℝ))
    have heq : f = fun y ↦ -(1 / 2 : ℝ) * (p y) ^ 2 := rfl
    have hsm : (-(x.2.ofLp a₀) • p) (toModelVec u) =
        -(x.2.ofLp a₀ * dxCovector a₀ (toModelVec u)) := by
      rw [smul_apply, smul_eq_mul, neg_mul]
    rw [heq, mvfderiv_apply_eq_mfderiv_apply, (hsq.hasMFDerivAt).mfderiv]
    exact hsm
  have hdt_cl : mextDeriv (modelDtForm n) = 0 := by
    change mextDeriv (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, GalileiModelSpacetime n)
      (fun y : GalileiModelSpacetime n ↦ y.1))) = 0
    exact mextDeriv_mextDeriv_ofFunction
      (contDiff_fst (n := (2 : WithTop ℕ∞))).contMDiff
  ext x V
  rw [show V = ![V 0, V 1] from by ext i; fin_cases i <;> rfl]
  have hmd := mextDeriv_fun_smul_apply (hf_cd.contMDiff.mdifferentiable (by simp) x)
    ((isSmoothForm_modelDtForm n).contMDiff.mdifferentiable (by simp) x) (V 0) (V 1)
  rw [hdt_cl] at hmd
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, mul_zero, add_zero, hf_deriv] at hmd
  rw [newtonCoriolisForm_apply]
  have hcov_v₀ (z : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
      cov (flatModelTimelike n) x z =
        (dtCovector n (toModelVec z) * x.2.ofLp a₀) • ofModelVec x (spacelikeBasisVec a₀) := by
    dsimp only [cov]
    rw [newtonianGravityConnection_def, CovariantDerivative.addOneForm_apply, add_apply,
      show (timelikeRiemannianMetric (flatGalileiManifoldTop hn)
          (flatModelTimelike_isUnitTimelike hn)
          (flatModelTimelike_cmdiff n)).leviCivitaConnection (flatModelTimelike n) x z = 0 from
        flat_leviCivita_const hn (timelikeBasisVec n) (toModelVec z) x,
      zero_add, gravityPerturbation_apply]
    simp [flatModelTimelike, dtCovector_timelike']
    rfl
  have hh_sp (w : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
      covariantSpaceMetric G hv₀ hv₀s x (ofModelVec x (spacelikeBasisVec a₀)) w =
        dxCovector a₀ (toModelVec w) := by
    rw [covariantSpaceMetric_apply]
    have hτ1 : G.clockForm x ![ofModelVec x (spacelikeBasisVec a₀)] = 0 := by
      rw [show G = flatGalileiManifoldTop hn from rfl, flatGalilei_clockForm_apply,
        Matrix.cons_val_zero, toModelVec_ofModelVec, dtCovector_spacelike']
    rw [hτ1, zero_mul, sub_zero, show w = ofModelVec x (toModelVec w) from rfl,
      flat_timelikeRiemannianMetric_apply, dtCovector_spacelike', zero_mul, zero_add]
    refine (Finset.sum_eq_single a₀ (fun b _ hb ↦ by
        simp [dxCovector_spacelike' b a₀, hb.symm])
      (fun hab ↦ absurd (Finset.mem_univ a₀) hab)).trans ?_
    simp [dxCovector_spacelike' a₀ a₀]
  change covariantSpaceMetric G hv₀ hv₀s x (cov (flatModelTimelike n) x (V 0)) (V 1) -
    covariantSpaceMetric G hv₀ hv₀s x (cov (flatModelTimelike n) x (V 1)) (V 0) =
    mextDeriv (fun y ↦ f y • modelDtForm n y) x ![V 0, V 1]
  rw [hcov_v₀ (V 0), hcov_v₀ (V 1), map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, hh_sp (V 1), hh_sp (V 0), hmd, modelDtForm_apply, modelDtForm_apply]
  simp only [Matrix.cons_val_zero]
  ring

/-- `newtonianGravityConnection hn` is a genuine torsion-free Newtonian connection on
`flatGalileiManifold hn`. -/
theorem isNewtonianConnection_newtonianGravityConnection (hn : 1 ≤ n) :
    IsNewtonianConnection (flatGalileiManifold hn) (newtonianGravityConnection hn) := by
  let G := flatGalileiManifoldTop hn
  let hv₀ := flatModelTimelike_isUnitTimelike hn
  let hv₀s := flatModelTimelike_cmdiff n
  let cov := newtonianGravityConnection hn
  let g := timelikeRiemannianMetric G hv₀ hv₀s
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hfg := flat_leviCivita_isGalilei hn
  have hconn : IsGalileiConnection G cov := by
    refine ⟨fun {x Y} hY u ↦ ?_, fun {x α β} hα hβ u ↦ ?_⟩
    · rw [hfg.clockForm_compat hY u]
      dsimp only [cov, G]
      rw [newtonianGravityConnection_def, CovariantDerivative.addOneForm_apply, add_apply,
        ← covectorAt_apply, ← covectorAt_apply, map_add,
        covectorAt_apply, covectorAt_apply, gravityPerturbation_apply]
      have h0 (c : ℝ) : (flatGalileiManifoldTop hn).clockForm x
          ![c • ofModelVec x (spacelikeBasisVec ⟨0, hn⟩)] = 0 := by
        have hcf : (flatGalileiManifoldTop hn).clockForm x = modelDtForm n x :=
          flatGalilei_clockForm_eq hn x
        rw [hcf, modelDtForm_apply]
        change dtCovector n (c • spacelikeBasisVec ⟨0, hn⟩) = 0
        rw [map_smul, dtCovector_spacelike', smul_eq_mul, mul_zero]
      rw [h0 _, add_zero]
    · rw [hfg.spaceMetric_compat hα hβ u]
      dsimp only [cov, G]
      simp only [newtonianGravityConnection_def, CovariantDerivative.addOneForm_apply, add_apply,
        map_add]
      have hAsh (γ : RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 1) :
          gravityPerturbation hn x
            ((flatGalileiManifoldTop hn).sharp x (covectorAt γ x)) u = 0 := by
        rw [gravityPerturbation_apply]
        have hdt : dtCovector n
            (toModelVec ((flatGalileiManifoldTop hn).sharp x (covectorAt γ x))) = 0 := by
          have hc := (flatGalileiManifoldTop hn).clockForm_sharp x (covectorAt γ x)
          have hcf : (flatGalileiManifoldTop hn).clockForm x = modelDtForm n x :=
            flatGalilei_clockForm_eq hn x
          rw [hcf, modelDtForm_apply] at hc
          exact hc
        rw [hdt, zero_mul, zero_mul, zero_smul]
      rw [hAsh β, hAsh α, map_zero, map_zero, add_zero, add_zero]
  have hT : cov.torsion = 0 := by
    ext x u w
    have htl := congrArg (fun S : ∀ y, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y →L[ℝ]
        TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y →L[ℝ]
        TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y ↦ S x u w) hlc.torsion
    rw [g.leviCivitaConnection.torsion_apply_eq_extend u w, FiberBundle.extend_apply_self,
      FiberBundle.extend_apply_self] at htl
    rw [cov.torsion_apply_eq_extend u w]
    simp only [cov, newtonianGravityConnection_def, CovariantDerivative.addOneForm_apply,
      add_apply, FiberBundle.extend_apply_self, gravityPerturbation_apply, Pi.zero_apply,
      zero_apply]
    have htl' :
        g.leviCivitaConnection (FiberBundle.extend (GalileiModelSpacetime n) w) x u -
          g.leviCivitaConnection (FiberBundle.extend (GalileiModelSpacetime n) u) x w -
          mlieBracket 𝓘(ℝ, GalileiModelSpacetime n)
            (FiberBundle.extend (GalileiModelSpacetime n) u)
            (FiberBundle.extend (GalileiModelSpacetime n) w) x = 0 := by simpa using htl
    have hcomm : dtCovector n (toModelVec w) * dtCovector n (toModelVec u) * x.2.ofLp ⟨0, hn⟩ =
        dtCovector n (toModelVec u) * dtCovector n (toModelVec w) * x.2.ofLp ⟨0, hn⟩ := by ring
    dsimp only [g] at htl'
    rw [hcomm, ← htl']
    abel
  have hdΩ : mextDeriv (newtonCoriolisForm G hv₀ hv₀s cov) = 0 := by
    rw [newtonianGravityConnection_newtonCoriolisForm hn]
    have hf_sm : IsSmoothForm 𝓘(ℝ, GalileiModelSpacetime n) 2 (fun x : GalileiModelSpacetime n ↦
        (-(1 / 2 : ℝ) * (x.2.ofLp ⟨0, hn⟩) ^ 2) • modelDtForm n x) := by
      have hf2 : ContMDiff 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ) 2
          (fun x : GalileiModelSpacetime n ↦ -(1 / 2 : ℝ) * (x.2.ofLp ⟨0, hn⟩) ^ 2) :=
        (contDiff_const.mul
          ((((EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).contDiff (𝕜 := ℝ)).comp
            (contDiff_snd (n := (2 : WithTop ℕ∞)))).pow 2)).contMDiff
      exact ((isSmoothForm_modelDtForm n).of_le (by simp)).fun_smul hf2
    exact mextDeriv_mextDeriv _ ((isSmoothBundleForm_def 2 _).mpr ((isSmoothForm_def 2 _).mp hf_sm))
  exact (isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero hv₀ hv₀s hconn hT).mpr hdΩ

/-- Non-flatness of `newtonianGravityConnection hn`:
`R(∂_1, ∂_t) ∂_t = ∂_1 ≠ 0` at `0 : GalileiModelSpacetime n` (`1 ≤ n`). -/
theorem newtonianGravityConnection_curvatureTensor_ne_zero (hn : 1 ≤ n) :
    let a₀ : Fin n := ⟨0, hn⟩
    (newtonianGravityConnection hn).curvatureTensor 0
        (ofModelVec 0 (spacelikeBasisVec a₀))
        (ofModelVec 0 (timelikeBasisVec n))
        (ofModelVec 0 (timelikeBasisVec n)) =
      ofModelVec 0 (spacelikeBasisVec a₀) ∧
    (newtonianGravityConnection hn).curvatureTensor ≠ 0 := by
  intro a₀
  let G := flatGalileiManifoldTop hn
  let g := timelikeRiemannianMetric G (flatModelTimelike_isUnitTimelike hn)
    (flatModelTimelike_cmdiff n)
  let nablag := g.leviCivitaConnection
  let X : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y :=
    fun y ↦ ofModelVec y (spacelikeBasisVec a₀)
  let Y : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y :=
    fun y ↦ ofModelVec y (timelikeBasisVec n)
  have hconst_md (c : GalileiModelSpacetime n) :
      ContMDiff 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent ∞
        (fun y ↦ (ofModelVec y c :
          TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) :=
    contMDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn
      (V := fun z : GalileiModelSpacetime n ↦
        (ofModelVec z c : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) z))).mpr contDiffOn_const)
  have hX := hconst_md (spacelikeBasisVec a₀)
  have hY := hconst_md (timelikeBasisVec n)
  have hzero_md : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n)
      𝓘(ℝ, GalileiModelSpacetime n).tangent
      (fun y : GalileiModelSpacetime n ↦ ((0 : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y) :
        TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) 0 :=
    ((hconst_md 0 0).mdifferentiableAt (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq rfl))
  have hcov_op0 : CovariantDerivative.curvatureOperator nablag X Y Y 0 = 0 := by
    rw [CovariantDerivative.curvatureOperator_apply,
      show (fun y ↦ nablag Y y (Y y)) = 0 from
        funext fun y ↦ flat_leviCivita_const hn _ _ y,
      show (fun y ↦ nablag Y y (X y)) = 0 from
        funext fun y ↦ flat_leviCivita_const hn _ _ y,
      show mlieBracket 𝓘(ℝ, GalileiModelSpacetime n) X Y 0 = 0 from by
        change mlieBracket 𝓘(ℝ, GalileiModelSpacetime n)
          (fun _ : GalileiModelSpacetime n ↦ spacelikeBasisVec a₀)
          (fun _ : GalileiModelSpacetime n ↦ timelikeBasisVec n) 0 = 0
        exact VectorField.mlieBracket_const_model_space _ _ 0,
      nablag.isCovariantDerivativeOnUniv.zero trivial, map_zero]
    simp only [zero_apply, sub_zero]
  have hA_Y : (fun y ↦ gravityPerturbation hn y (Y y) (Y y)) =
      (fun y : GalileiModelSpacetime n ↦ y.2.ofLp a₀) • X := by
    ext y
    dsimp only [X, Y]
    rw [gravityPerturbation_apply]
    simp [a₀, dtCovector_timelike', mul_one, one_mul]
  have hA_X : (fun y ↦ gravityPerturbation hn y (Y y) (X y)) = 0 := by
    ext y
    dsimp only [X, Y]
    rw [gravityPerturbation_apply]
    simp [dtCovector_spacelike']
  have hx_md : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ)
      (fun y : GalileiModelSpacetime n ↦ y.2.ofLp a₀) 0 :=
    (((EuclideanSpace.proj a₀).contDiff (𝕜 := ℝ)).comp
      (contDiff_snd (n := ∞))).contMDiff.mdifferentiable (by simp) 0
  have hnabYX_md : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n)
      𝓘(ℝ, GalileiModelSpacetime n).tangent
      (fun y ↦ ((nablag Y y (X y) : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y) :
        TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) 0 :=
    hzero_md.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      TotalSpace.ext rfl (heq_of_eq (flat_leviCivita_const hn _ _ y)))
  have hnabYY_md : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n)
      𝓘(ℝ, GalileiModelSpacetime n).tangent
      (fun y ↦ ((nablag Y y (Y y) : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y) :
        TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) 0 :=
    hzero_md.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      TotalSpace.ext rfl (heq_of_eq (flat_leviCivita_const hn _ _ y)))
  have hAX_md : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n)
      𝓘(ℝ, GalileiModelSpacetime n).tangent
      (fun y ↦ ((gravityPerturbation hn y (Y y) (X y) :
        TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y) :
        TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) 0 :=
    hzero_md.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      TotalSpace.ext rfl (heq_of_eq (congrFun hA_X y)))
  have hAY_md : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n)
      𝓘(ℝ, GalileiModelSpacetime n).tangent
      (fun y ↦ ((gravityPerturbation hn y (Y y) (Y y) :
        TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y) :
        TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) 0 := by
    have hsm : MDifferentiableAt 𝓘(ℝ, GalileiModelSpacetime n)
        𝓘(ℝ, GalileiModelSpacetime n).tangent
        (fun y ↦ ((((fun z : GalileiModelSpacetime n ↦ z.2.ofLp a₀) • X) y :
          TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y) :
          TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) 0 :=
      hx_md.smul_section ((hX 0).mdifferentiableAt (by simp))
    refine hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      TotalSpace.ext rfl (heq_of_eq ?_))
    exact congrFun hA_Y y
  have hX_eval : (newtonianGravityConnection hn).curvatureTensor 0
      (ofModelVec 0 (spacelikeBasisVec a₀))
      (ofModelVec 0 (timelikeBasisVec n))
      (ofModelVec 0 (timelikeBasisVec n)) =
      ofModelVec 0 (spacelikeBasisVec a₀) := by
    change (newtonianGravityConnection hn).curvatureTensor 0 (X 0) (Y 0) (Y 0) = X 0
    rw [(newtonianGravityConnection hn).curvatureTensor_apply 0 hX hY hY,
      newtonianGravityConnection_def,
      CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero nablag
        g.isLeviCivitaConnection_leviCivitaConnection.torsion (gravityPerturbation hn)
        ((hX 0).mdifferentiableAt (by simp)) ((hY 0).mdifferentiableAt (by simp))
        hnabYX_md hnabYY_md hAX_md hAY_md,
      hcov_op0, zero_add, hA_Y, hA_X]
    have hleib := nablag.covariantDerivative_smul_section_apply hx_md
      ((hX 0).mdifferentiableAt (by simp)) (X 0)
    have hx0 : ((0 : GalileiModelSpacetime n).2.ofLp a₀) = 0 := rfl
    have hdx0 : mvfderiv 𝓘(ℝ, GalileiModelSpacetime n)
        (fun y : GalileiModelSpacetime n ↦ y.2.ofLp a₀) 0 (X 0) = 1 := by
      have hmf := ((dxCovector a₀).hasMFDerivAt (x := (0 : GalileiModelSpacetime n))).mfderiv
      rw [show (fun y : GalileiModelSpacetime n ↦ y.2.ofLp a₀) = dxCovector a₀ from rfl,
        mvfderiv_apply_eq_mfderiv_apply, hmf]
      change dxCovector a₀ (spacelikeBasisVec a₀) = 1
      simp [dxCovector_spacelike']
    rw [flat_leviCivita_const hn _ _ 0, hx0, zero_smul, zero_add, hdx0, one_smul] at hleib
    have hA0 (w u : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) 0) :
        gravityPerturbation hn 0 w u = 0 := by
      rw [gravityPerturbation_apply]
      have hx00 : ((0 : GalileiModelSpacetime n).2.ofLp ⟨0, hn⟩) = 0 := rfl
      rw [hx00, mul_zero, zero_smul]
    have hleib' : nablag ((fun y : GalileiModelSpacetime n ↦ y.2.ofLp a₀) • X) 0
        (ofModelVec 0 (spacelikeBasisVec a₀)) = X 0 := hleib
    simp only [hA0, nablag.isCovariantDerivativeOnUniv.zero trivial,
      zero_apply, sub_zero, add_zero]
    exact hleib'
  refine ⟨hX_eval, fun h0 ↦ ?_⟩
  have h0' := h0 ▸ hX_eval
  simp only [Pi.zero_apply, LinearMap.zero_apply] at h0'
  have h1 := congrArg (fun v : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) 0 ↦
    dxCovector a₀ (toModelVec v)) h0'
  have h0_lhs : dxCovector a₀
      (toModelVec (0 : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) (0 : GalileiModelSpacetime n))) =
      0 := map_zero _
  have h1_rhs : dxCovector a₀ (toModelVec (ofModelVec 0 (spacelikeBasisVec a₀))) = 1 := by
    simp [dxCovector_spacelike']
  exact zero_ne_one (h0_lhs.symm.trans (h1.trans h1_rhs))

end NewtonianGravityWitness

end Papers.arxiv_2402_05105
