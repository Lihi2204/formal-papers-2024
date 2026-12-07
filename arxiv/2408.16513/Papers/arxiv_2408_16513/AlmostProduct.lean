module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v2), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.Foliation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Pseudo-Riemannian Almost-Product Structures and Geometry of Distributions

This module formalizes Appendix A (`\label{app:distrib}`) of Blixt, Jiménez Cano, and Wojnar,
*Foliation-generating observers under Lorentz transformations* (`arXiv:2408.16513v2`), on any
finite-dimensional smooth pseudo-Riemannian manifold `(M, g)` using the canonical
`TauCeti.Manifold.ContMDiffNondegenerateMetric`, its Levi-Civita connection
`g.leviCivitaConnection`, and `TauCeti.IsInvolutiveDistribution` / `TauCeti.Foliation`.

## Main declarations

* `AlmostProductStructure`: smooth `(1,1)`-tensor field `P` with `P² = id` and
  `g(P u, P v) = g(u, v)`.
* `AlmostProductStructure.proj`, `AlmostProductStructure.perpProj`,
  `AlmostProductStructure.posDist`, `AlmostProductStructure.negDist`,
  `AlmostProductStructure.inducedMetric`: orthogonal projectors, complementary eigen-distributions,
  and induced metric `h`.
* `AlmostProductStructure.configTensor`, `AlmostProductStructure.configAntisym`,
  `AlmostProductStructure.configSym`, `AlmostProductStructure.configMeanCurv`,
  `AlmostProductStructure.configTracelessSym`: the configuration tensor `Q(X,Y) = Π_⊥(∇_{Π X}(Π Y))`
  and its decomposition `Q = A + S = A + Ŝ + (1/k) h ⊗ T`.
* `AlmostProductStructure.IsDistFoliation`, `AlmostProductStructure.IsDistGeodesic`,
  `AlmostProductStructure.IsDistMinimal`, `AlmostProductStructure.IsDistUmbilical`: geometric
  properties of the `+1`-distribution `D`.
* `AlmostProductStructure.isDistFoliation_iff_isInvolutiveDistribution` and
  `AlmostProductStructure.toFoliation`: equivalence with Frobenius involutivity and construction of
  a `TauCeti.Foliation`.
* `AlmostProductStructure.HasPropD1`, `AlmostProductStructure.HasPropD2`,
  `AlmostProductStructure.HasPropD3`, `AlmostProductStructure.HasPropF`,
  `AlmostProductStructure.HasPropF1`, `AlmostProductStructure.HasPropF2`,
  `AlmostProductStructure.HasPropF3`: Naveira and Gil-Medrano characterizations (`D₁`, `D₂`, `D₃`,
  `F`, `F₁`, `F₂`, `F₃`) and their equivalences.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v2`), Appendix A
  (`\label{app:distrib}`):
  - Eq. `\eqref{comp}` & projectors: `AlmostProductStructure`, `proj`, `perpProj`.
  - Configuration tensor `Q` & splitting `Q = A + Ŝ + (1/k) h ⊗ T`: `configTensor`,
    `configTensor_apply_eq_perpProj_cov`, `configTensor_eq_add`, `configSym_eq_add`.
  - Appendix A Definition (foliation / geodesic / minimal / umbilical): `IsDistFoliation`,
    `IsDistGeodesic`, `IsDistMinimal`, `IsDistUmbilical`.
  - Appendix A Theorem (`D₁`, `D₂`, `D₃` and `D₁ ↔ D₂ ∧ D₃`):
    `isDistGeodesic_iff_hasPropD1`, `isDistMinimal_iff_hasPropD2`,
    `isDistUmbilical_iff_hasPropD3`, `hasPropD1_iff_hasPropD2_and_hasPropD3`,
    `alphaForm_eq_sum_orthonormal`.
  - Appendix A Theorem (Gil-Medrano, `\label{calkow}`): `isDistFoliation_iff_hasPropF`,
    `gilMedrano_totallyGeodesic`, `gilMedrano_minimal`, `gilMedrano_totallyUmbilical`.

-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold Module TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff Manifold

namespace Papers.arxiv_2408_16513

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **pseudo-Riemannian almost-product structure** on `(M, g)` is a smooth `(1,1)`-tensor
field `P` satisfying `P² = id` and metric compatibility `g(P u, P v) = g(u, v)` at every point. -/
@[ext]
structure AlmostProductStructure
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- The underlying smooth endomorphism section `P` of the tangent bundle. -/
  toContMDiffSection :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯
  /-- Involution property `P² = id`. -/
  involutive (x : M) (v : TangentSpace I x) :
    toContMDiffSection x (toContMDiffSection x v) = v
  /-- Metric compatibility `g(P u, P v) = g(u, v)`. -/
  metric_compat (x : M) (u v : TangentSpace I x) :
    g x (toContMDiffSection x u) (toContMDiffSection x v) = g x u v

namespace AlmostProductStructure

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

instance : CoeFun (AlmostProductStructure g) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x where
  coe P := P.toContMDiffSection

/-- The underlying endomorphism section of `P` is smooth. -/
theorem contMDiff (P : AlmostProductStructure g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) :=
  P.toContMDiffSection.contMDiff

/-- The underlying endomorphism section of `P` is differentiable at every point. -/
theorem mdifferentiableAt (P : AlmostProductStructure g) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x :=
  (P.contMDiff.mdifferentiable (by simp)).mdifferentiableAt

@[simp]
theorem apply_apply (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P x (P x v) = v :=
  P.involutive x v

/-- `P` is self-adjoint with respect to `g`: `g(P u, v) = g(u, P v)`. -/
theorem metric_apply_left (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : g x (P x u) v = g x u (P x v) := by
  calc g x (P x u) v = g x (P x (P x u)) (P x v) := (P.metric_compat x (P x u) v).symm
    _ = g x u (P x v) := by rw [P.apply_apply]

/-- The opposite almost-product structure `-P`, swapping the `+1` and `-1` eigen-distributions. -/
def neg (P : AlmostProductStructure g) : AlmostProductStructure g where
  toContMDiffSection := -P.toContMDiffSection
  involutive x v := by
    change (-P.toContMDiffSection x) ((-P.toContMDiffSection x) v) = v
    simp [P.apply_apply]
  metric_compat x u v := by
    change g x ((-P.toContMDiffSection x) u) ((-P.toContMDiffSection x) v) = g x u v
    simp [P.metric_compat]

@[simp]
theorem neg_apply (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.neg x v = -P x v := by
  change (-P.toContMDiffSection x) v = -P x v
  simp

/-! ### 1. Orthogonal Projectors, Eigen-Distributions, and Induced Metric -/

/-- The projector `Π = (1/2)(id + P)` onto the `+1`-eigen-distribution `D`. -/
def proj (P : AlmostProductStructure g) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) + P x)

/-- The complementary projector `Π_⊥ = (1/2)(id - P)` onto the `-1`-eigen-distribution `D^⊥`. -/
def perpProj (P : AlmostProductStructure g) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x)

theorem proj_def (P : AlmostProductStructure g) (x : M) :
    P.proj x = (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) + P x) := by rfl

theorem perpProj_def (P : AlmostProductStructure g) (x : M) :
    P.perpProj x = (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x) := by rfl

theorem proj_apply (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.proj x v = (2⁻¹ : ℝ) • (v + P x v) := by
  simp [proj]

theorem perpProj_apply (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.perpProj x v = (2⁻¹ : ℝ) • (v - P x v) := by
  simp [perpProj]

/-- `Π + Π_⊥ = id`. -/
@[simp]
theorem proj_add_perpProj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.proj x v + P.perpProj x v = v := by
  simp only [proj_apply, perpProj_apply]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]
  norm_num

/-- `Π - Π_⊥ = P`. -/
@[simp]
theorem proj_sub_perpProj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.proj x v - P.perpProj x v = P x v := by
  simp only [proj_apply, perpProj_apply]
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ (P x v), smul_smul]
  norm_num

@[simp]
theorem apply_proj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P x (P.proj x v) = P.proj x v := by
  simp only [proj_apply, map_smul, map_add, P.apply_apply, add_comm]

@[simp]
theorem apply_perpProj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P x (P.perpProj x v) = -P.perpProj x v := by
  simp only [perpProj_apply, map_smul, map_sub, P.apply_apply, ← smul_neg, neg_sub]

@[simp]
theorem proj_proj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.proj x (P.proj x v) = P.proj x v := by
  rw [proj_apply, apply_proj, ← two_smul ℝ (P.proj x v), smul_smul]
  norm_num

@[simp]
theorem perpProj_perpProj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.perpProj x (P.perpProj x v) = P.perpProj x v := by
  rw [perpProj_apply, apply_perpProj, sub_neg_eq_add, ← two_smul ℝ (P.perpProj x v), smul_smul]
  norm_num

@[simp]
theorem proj_perpProj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.proj x (P.perpProj x v) = 0 := by
  rw [proj_apply, apply_perpProj, add_neg_cancel, smul_zero]

@[simp]
theorem perpProj_proj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.perpProj x (P.proj x v) = 0 := by
  rw [perpProj_apply, apply_proj, sub_self, smul_zero]

@[simp]
theorem neg_proj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.neg.proj x v = P.perpProj x v := by
  simp [proj_apply, perpProj_apply, sub_eq_add_neg]

@[simp]
theorem neg_perpProj (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.neg.perpProj x v = P.proj x v := by
  simp [proj_apply, perpProj_apply]

/-- `Π` is self-adjoint with respect to `g`. -/
theorem metric_proj_left (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : g x (P.proj x u) v = g x u (P.proj x v) := by
  simp only [proj_apply, map_smul, map_add, smul_apply, add_apply, P.metric_apply_left]

/-- `Π_⊥` is self-adjoint with respect to `g`. -/
theorem metric_perpProj_left (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : g x (P.perpProj x u) v = g x u (P.perpProj x v) := by
  simp only [perpProj_apply, map_smul, map_sub, smul_apply, sub_apply, P.metric_apply_left]

/-- The images of `Π` and `Π_⊥` are mutually `g`-orthogonal. -/
@[simp]
theorem metric_proj_perpProj (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : g x (P.proj x u) (P.perpProj x v) = 0 := by
  rw [P.metric_proj_left, P.proj_perpProj, map_zero]

@[simp]
theorem metric_perpProj_proj (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : g x (P.perpProj x u) (P.proj x v) = 0 := by
  rw [g.apply_comm, P.metric_proj_perpProj]

/-- The `+1`-eigen-distribution `D` of `P`. -/
def posDist (P : AlmostProductStructure g) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.range (P.proj x).toLinearMap

/-- The `-1`-eigen-distribution `D^⊥` of `P`. -/
def negDist (P : AlmostProductStructure g) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.range (P.perpProj x).toLinearMap

theorem mem_posDist_iff_proj (P : AlmostProductStructure g) {x : M} {v : TangentSpace I x} :
    v ∈ P.posDist x ↔ P.proj x v = v := by
  constructor
  · rintro ⟨w, rfl⟩; exact P.proj_proj x w
  · intro hv; exact ⟨v, hv⟩

theorem mem_negDist_iff_perpProj (P : AlmostProductStructure g) {x : M} {v : TangentSpace I x} :
    v ∈ P.negDist x ↔ P.perpProj x v = v := by
  constructor
  · rintro ⟨w, rfl⟩; exact P.perpProj_perpProj x w
  · intro hv; exact ⟨v, hv⟩

theorem mem_posDist_iff (P : AlmostProductStructure g) {x : M} {v : TangentSpace I x} :
    v ∈ P.posDist x ↔ P x v = v := by
  rw [P.mem_posDist_iff_proj]
  constructor
  · intro hv; rw [← hv, P.apply_proj]
  · intro hv; simp [proj_apply, hv, ← two_smul ℝ v, smul_smul]

theorem mem_negDist_iff (P : AlmostProductStructure g) {x : M} {v : TangentSpace I x} :
    v ∈ P.negDist x ↔ P x v = -v := by
  rw [P.mem_negDist_iff_perpProj]
  constructor
  · intro hv; rw [← hv, P.apply_perpProj]
  · intro hv; simp [perpProj_apply, hv, ← two_smul ℝ v, smul_smul]

theorem mem_posDist_iff_perpProj_eq_zero (P : AlmostProductStructure g)
    {x : M} {v : TangentSpace I x} : v ∈ P.posDist x ↔ P.perpProj x v = 0 := by
  rw [P.mem_posDist_iff_proj]
  constructor
  · intro hv; rw [← hv, P.perpProj_proj]
  · intro hv
    have hsum := P.proj_add_perpProj x v
    rw [hv, add_zero] at hsum; exact hsum

theorem mem_negDist_iff_proj_eq_zero (P : AlmostProductStructure g)
    {x : M} {v : TangentSpace I x} : v ∈ P.negDist x ↔ P.proj x v = 0 := by
  rw [P.mem_negDist_iff_perpProj]
  constructor
  · intro hv; rw [← hv, P.proj_perpProj]
  · intro hv
    have hsum := P.proj_add_perpProj x v
    rw [hv, zero_add] at hsum; exact hsum

@[simp]
theorem proj_mem_posDist (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.proj x v ∈ P.posDist x :=
  (P.mem_posDist_iff_proj).mpr (P.proj_proj x v)

@[simp]
theorem perpProj_mem_negDist (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.perpProj x v ∈ P.negDist x :=
  (P.mem_negDist_iff_perpProj).mpr (P.perpProj_perpProj x v)

@[simp]
theorem neg_posDist (P : AlmostProductStructure g) (x : M) :
    P.neg.posDist x = P.negDist x := by
  ext v; simp [mem_posDist_iff, mem_negDist_iff, neg_eq_iff_eq_neg]

@[simp]
theorem neg_negDist (P : AlmostProductStructure g) (x : M) :
    P.neg.negDist x = P.posDist x := by
  ext v; simp [mem_posDist_iff, mem_negDist_iff]

/-- Direct-sum decomposition `T_x M = D_x ⊕ D_x^⊥`. -/
theorem isCompl_posDist_negDist (P : AlmostProductStructure g) (x : M) :
    IsCompl (P.posDist x) (P.negDist x) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot, P.mem_posDist_iff_proj,
      P.mem_negDist_iff_proj_eq_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.symm.trans h2, fun hv ↦ by simp [hv]⟩
  · ext v
    simp only [Submodule.mem_top, iff_true]
    rw [← P.proj_add_perpProj x v]
    exact Submodule.add_mem_sup (P.proj_mem_posDist x v) (P.perpProj_mem_negDist x v)

/-- `D^⊥` is the exact `g`-orthogonal complement of `D`. -/
theorem mem_negDist_iff_forall_ortho (P : AlmostProductStructure g)
    {x : M} {v : TangentSpace I x} :
    v ∈ P.negDist x ↔ ∀ w ∈ P.posDist x, g x v w = 0 := by
  constructor
  · intro hv w hw
    rw [← (P.mem_negDist_iff_perpProj).mp hv, ← (P.mem_posDist_iff_proj).mp hw]
    exact P.metric_perpProj_proj x v w
  · intro hv
    rw [P.mem_negDist_iff_proj_eq_zero]
    refine (g.nondegenerate x).1 (P.proj x v) fun w ↦ ?_
    change g x (P.proj x v) w = 0
    rw [P.metric_proj_left]
    exact hv (P.proj x w) (P.proj_mem_posDist x w)

/-- `D` is the exact `g`-orthogonal complement of `D^⊥`. -/
theorem mem_posDist_iff_forall_ortho (P : AlmostProductStructure g)
    {x : M} {v : TangentSpace I x} :
    v ∈ P.posDist x ↔ ∀ w ∈ P.negDist x, g x v w = 0 := by
  simpa [neg_posDist, neg_negDist] using P.neg.mem_negDist_iff_forall_ortho (x := x) (v := v)

/-- A vector in `D^⊥` vanishes iff it is `g`-orthogonal to all of `D^⊥`. -/
theorem eq_zero_of_mem_negDist_of_forall_ortho (P : AlmostProductStructure g)
    {x : M} {v : TangentSpace I x} (hv : v ∈ P.negDist x)
    (h : ∀ w ∈ P.negDist x, g x v w = 0) : v = 0 := by
  refine (g.nondegenerate x).1 v fun w ↦ ?_
  change g x v w = 0
  rw [← P.proj_add_perpProj x w, map_add]
  have h1 : g x v (P.proj x w) = 0 :=
    (P.mem_negDist_iff_forall_ortho).mp hv _ (P.proj_mem_posDist x w)
  have h2 : g x v (P.perpProj x w) = 0 := h _ (P.perpProj_mem_negDist x w)
  rw [h1, h2, add_zero]

/-- Smoothness of applying `P` to a differentiable vector field. -/
theorem mdifferentiableAt_apply (P : AlmostProductStructure g)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% (fun y ↦ P y (Y y))) x :=
  (P.mdifferentiableAt x).clm_bundle_apply hY

/-- Smoothness of applying `Π` to a differentiable vector field. -/
theorem mdifferentiableAt_proj (P : AlmostProductStructure g)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% (fun y ↦ P.proj y (Y y))) x := by
  have h : (fun y ↦ TotalSpace.mk' E y (P.proj y (Y y))) =
      (fun y ↦ TotalSpace.mk' E y (((fun _ : M ↦ (2⁻¹ : ℝ)) • (Y + fun z ↦ P z (Y z))) y)) := by
    ext y
    · rfl
    · simp [proj_apply]
  change MDiffAt (fun y ↦ TotalSpace.mk' E y (P.proj y (Y y))) x
  rw [h]
  exact mdifferentiableAt_const.smul_section (mdifferentiableAt_add_section hY
    (P.mdifferentiableAt_apply hY))

/-- The induced metric `h(u, v) = g(Π u, Π v)` on `D`, as a bilinear form on `T_x M`. -/
def inducedMetric (P : AlmostProductStructure g) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.comp (P.proj x).toLinearMap (P.proj x).toLinearMap

theorem inducedMetric_def (P : AlmostProductStructure g) (x : M) :
    P.inducedMetric x = (g x).toBilinForm.comp (P.proj x).toLinearMap (P.proj x).toLinearMap := by
  rfl

@[simp]
theorem inducedMetric_apply (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : P.inducedMetric x u v = g x (P.proj x u) (P.proj x v) := by
  simp [inducedMetric]

theorem inducedMetric_comm (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : P.inducedMetric x u v = P.inducedMetric x v u := by
  simp [g.apply_comm]

theorem inducedMetric_apply_eq_of_mem (P : AlmostProductStructure g) {x : M}
    {u v : TangentSpace I x} (hu : u ∈ P.posDist x) (hv : v ∈ P.posDist x) :
    P.inducedMetric x u v = g x u v := by
  simp [(P.mem_posDist_iff_proj).mp hu, (P.mem_posDist_iff_proj).mp hv]

/-! ### 2. Covariant Derivative of `P` and Configuration Tensor `Q` -/

section LeviCivita

variable [FiniteDimensional ℝ E]

/-- The Levi-Civita covariant derivative `(∇_u P) v` of an almost-product structure `P`. -/
def covDeriv (P : AlmostProductStructure g) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  g.leviCivitaConnection.hom g.leviCivitaConnection P x

theorem covDeriv_def (P : AlmostProductStructure g) (x : M) :
    P.covDeriv x = g.leviCivitaConnection.hom g.leviCivitaConnection P x := by rfl

/-- Evaluation of `(∇_u P) (Y x)` on a differentiable vector field `Y`. -/
theorem covDeriv_apply (P : AlmostProductStructure g) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    P.covDeriv x u (Y x) =
      g.leviCivitaConnection (fun y ↦ P y (Y y)) x u - P x (g.leviCivitaConnection Y x u) :=
  CovariantDerivative.hom_apply g.leviCivitaConnection g.leviCivitaConnection
    (P.mdifferentiableAt x) hY u

/-- `P` anticommutes with `∇_u P`: `P ((∇_u P) v) = -(∇_u P) (P v)`. -/
theorem apply_covDeriv_eq_neg_covDeriv_apply (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) :
    P x (P.covDeriv x u v) = -P.covDeriv x u (P x v) := by
  let s := FiberBundle.extend E v
  have hs : MDiffAt (T% s) x := mdifferentiableAt_extend I E v
  have hPs : MDiffAt (T% (fun y ↦ P y (s y))) x := P.mdifferentiableAt_apply hs
  have h1 := P.covDeriv_apply hs u
  have h2 := P.covDeriv_apply hPs u
  have hPP : (fun y ↦ P y (P y (s y))) = s := by ext y; exact P.apply_apply y (s y)
  rw [hPP] at h2
  have hsx : s x = v := extend_apply_self ..
  rw [hsx] at h1 h2
  have h3 : P x (P.covDeriv x u v) =
      P x (g.leviCivitaConnection (fun y ↦ P y (s y)) x u) -
        g.leviCivitaConnection s x u := by
    rw [h1, map_sub, P.apply_apply]
  rw [h3, h2, neg_sub]

/-- For `v ∈ D_x`, `(∇_u P) v` lies in `D_x^⊥`. -/
theorem covDeriv_mem_negDist (P : AlmostProductStructure g) {x : M}
    (u : TangentSpace I x) {v : TangentSpace I x} (hv : v ∈ P.posDist x) :
    P.covDeriv x u v ∈ P.negDist x := by
  rw [P.mem_negDist_iff, P.apply_covDeriv_eq_neg_covDeriv_apply, (P.mem_posDist_iff).mp hv]

/-- For `v ∈ D_x`, `2 Π_⊥(∇_u Y) = (∇_u P)(Y x)` whenever `Y` is a smooth section of `D`. -/
theorem covDeriv_apply_eq_two_perpProj (P : AlmostProductStructure g)
    {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hYD : ∀ᶠ y in nhds x, Y y ∈ P.posDist y) (u : TangentSpace I x) :
    P.covDeriv x u (Y x) = (2 : ℝ) • P.perpProj x (g.leviCivitaConnection Y x u) := by
  rw [P.covDeriv_apply hY u]
  have heq : (fun y ↦ P y (Y y)) =ᶠ[nhds x] Y :=
    hYD.mono fun y hy ↦ (P.mem_posDist_iff).mp hy
  have hcov : g.leviCivitaConnection (fun y ↦ P y (Y y)) x u =
      g.leviCivitaConnection Y x u := by
    have h := g.leviCivitaConnection.isCovariantDerivativeOn.congr_of_eventuallyEq
      (P.mdifferentiableAt_apply hY) hY Filter.univ_mem heq
    exact DFunLike.congr_fun h u
  rw [hcov, perpProj_apply, smul_smul]
  norm_num

/-- `(∇_u P)` is `g`-self-adjoint: `g((∇_u P) v, w) = g(v, (∇_u P) w)`. -/
theorem metric_covDeriv_left (P : AlmostProductStructure g) (x : M)
    (u v w : TangentSpace I x) :
    g x (P.covDeriv x u v) w = g x v (P.covDeriv x u w) := by
  let sv := FiberBundle.extend E v
  let sw := FiberBundle.extend E w
  have hsv : MDiffAt (T% sv) x := mdifferentiableAt_extend I E v
  have hsw : MDiffAt (T% sw) x := mdifferentiableAt_extend I E w
  have hPsv : MDiffAt (T% (fun y ↦ P y (sv y))) x := P.mdifferentiableAt_apply hsv
  have hPsw : MDiffAt (T% (fun y ↦ P y (sw y))) x := P.mdifferentiableAt_apply hsw
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have h1 := hmc.mvfderiv_eq hPsv hsw u
  have h2 := hmc.mvfderiv_eq hsv hPsw u
  have hfun : (fun y ↦ g y (P y (sv y)) (sw y)) = fun y ↦ g y (sv y) (P y (sw y)) := by
    ext y; exact P.metric_apply_left y (sv y) (sw y)
  rw [hfun] at h1
  have hvx : sv x = v := extend_apply_self ..
  have hwx : sw x = w := extend_apply_self ..
  have h12 : g x (g.leviCivitaConnection (fun y ↦ P y (sv y)) x u) w +
      g x (P x v) (g.leviCivitaConnection sw x u) =
      g x (g.leviCivitaConnection sv x u) (P x w) +
      g x v (g.leviCivitaConnection (fun y ↦ P y (sw y)) x u) := by
    rw [← hvx, ← hwx]; exact h1.symm.trans h2
  have hcv := P.covDeriv_apply hsv u
  have hcw := P.covDeriv_apply hsw u
  rw [hvx] at hcv
  rw [hwx] at hcw
  rw [hcv, hcw]
  simp only [map_sub, sub_apply]
  rw [P.metric_apply_left x (g.leviCivitaConnection sv x u) w,
    P.metric_apply_left x v (g.leviCivitaConnection sw x u)] at *
  linarith

/-- The **configuration tensor** `Q(u, v) = (1/2) (∇_{Π u} P)(Π v) = Π_⊥(∇_{Π u}(Π v))`. -/
def configTensor (P : AlmostProductStructure g) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (2⁻¹ : ℝ) • P.covDeriv x (P.proj x u) (P.proj x v))
    (fun u₁ u₂ v ↦ by simp [smul_add])
    (fun c u v ↦ by rw [map_smul, map_smul, smul_apply, smul_comm])
    (fun u v₁ v₂ ↦ by simp [smul_add])
    (fun c u v ↦ by rw [map_smul, map_smul, smul_comm])

@[simp]
theorem configTensor_apply (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) :
    P.configTensor x u v = (2⁻¹ : ℝ) • P.covDeriv x (P.proj x u) (P.proj x v) := by
  simp [configTensor]

/-- `Q(u, v)` always lies in `D^⊥`. -/
theorem configTensor_mem_negDist (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : P.configTensor x u v ∈ P.negDist x := by
  rw [configTensor_apply]
  exact Submodule.smul_mem _ _ (P.covDeriv_mem_negDist (P.proj x u) (P.proj_mem_posDist x v))

/-- Coordinate-free identity `Q(X, Y) = Π_⊥(∇_{Π X}(Π Y))` on differentiable vector fields. -/
theorem configTensor_apply_eq_perpProj_cov (P : AlmostProductStructure g)
    {X Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    P.configTensor x (X x) (Y x) =
      P.perpProj x (g.leviCivitaConnection (fun y ↦ P.proj y (Y y)) x (P.proj x (X x))) := by
  have hPY : MDiffAt (T% (fun y ↦ P.proj y (Y y))) x := P.mdifferentiableAt_proj hY
  have hmem : ∀ᶠ y in nhds x, P.proj y (Y y) ∈ P.posDist y :=
    Filter.Eventually.of_forall fun y ↦ P.proj_mem_posDist y (Y y)
  rw [configTensor_apply, P.covDeriv_apply_eq_two_perpProj hPY hmem (P.proj x (X x)), smul_smul]
  norm_num

/-- For `A, B ∈ D_x`, `(∇_A P) B = 2 Q(A, B)`. -/
theorem covDeriv_eq_two_configTensor_of_mem (P : AlmostProductStructure g) {x : M}
    {a b : TangentSpace I x} (ha : a ∈ P.posDist x) (hb : b ∈ P.posDist x) :
    P.covDeriv x a b = (2 : ℝ) • P.configTensor x a b := by
  rw [configTensor_apply, (P.mem_posDist_iff_proj).mp ha, (P.mem_posDist_iff_proj).mp hb, smul_smul]
  norm_num

/-- Antisymmetric part `A(u, v) = (1/2)(Q(u, v) - Q(v, u))` of `Q`. -/
def configAntisym (P : AlmostProductStructure g) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (2⁻¹ : ℝ) • (P.configTensor x - (P.configTensor x).flip)

/-- Symmetric part `S(u, v) = (1/2)(Q(u, v) + Q(v, u))` of `Q`. -/
def configSym (P : AlmostProductStructure g) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (2⁻¹ : ℝ) • (P.configTensor x + (P.configTensor x).flip)

@[simp]
theorem configAntisym_apply (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) :
    P.configAntisym x u v = (2⁻¹ : ℝ) • (P.configTensor x u v - P.configTensor x v u) := by
  simp [configAntisym]

@[simp]
theorem configSym_apply (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) :
    P.configSym x u v = (2⁻¹ : ℝ) • (P.configTensor x u v + P.configTensor x v u) := by
  simp [configSym]

/-- Decomposition `Q = A + S`. -/
theorem configTensor_eq_add (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) :
    P.configTensor x u v = P.configAntisym x u v + P.configSym x u v := by
  simp only [configAntisym_apply, configSym_apply]
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ _, smul_smul]
  norm_num

theorem configAntisym_mem_negDist (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : P.configAntisym x u v ∈ P.negDist x := by
  rw [configAntisym_apply]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _ (P.configTensor_mem_negDist x u v) (P.configTensor_mem_negDist x v u))

theorem configSym_mem_negDist (P : AlmostProductStructure g) (x : M)
    (u v : TangentSpace I x) : P.configSym x u v ∈ P.negDist x := by
  rw [configSym_apply]
  exact Submodule.smul_mem _ _
    (Submodule.add_mem _ (P.configTensor_mem_negDist x u v) (P.configTensor_mem_negDist x v u))

/-- The trace vector `T = tr_g(S) = g^{μν} S_{μν}` (mean curvature vector of `D`). -/
def configMeanCurv (P : AlmostProductStructure g) (x : M) : TangentSpace I x :=
  (g x).toBilinForm.metricContract (g.nondegenerate x) (P.configSym x)

theorem configMeanCurv_def (P : AlmostProductStructure g) (x : M) :
    P.configMeanCurv x =
      (g x).toBilinForm.metricContract (g.nondegenerate x) (P.configSym x) := by rfl

/-- `T = tr_g(Q)` as well, since `A` is antisymmetric and `g` is symmetric. -/
theorem configMeanCurv_eq_metricContract_configTensor (P : AlmostProductStructure g) (x : M) :
    P.configMeanCurv x =
      (g x).toBilinForm.metricContract (g.nondegenerate x) (P.configTensor x) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [configMeanCurv_def,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _ b,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _ b]
  have hflip : ∑ i, P.configTensor x (b i) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) =
      ∑ i, P.configTensor x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) := by
    have h1 := LinearMap.BilinForm.metricContract_eq_sum_dualBasis_symm (g.symm x)
      (g.nondegenerate x) (P.configTensor x) b
    have h2 := LinearMap.BilinForm.metricContract_eq_sum_dualBasis (g x).toBilinForm
      (g.nondegenerate x) (P.configTensor x) b
    exact h1.symm.trans h2
  simp_rw [configSym_apply]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, hflip, ← two_smul ℝ _, smul_smul]
  norm_num

/-- The mean curvature vector `T` always lies in `D^⊥`. -/
@[simp]
theorem configMeanCurv_mem_negDist (P : AlmostProductStructure g) (x : M) :
    P.configMeanCurv x ∈ P.negDist x := by
  rw [configMeanCurv_def,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _
      (Module.finBasis ℝ (TangentSpace I x))]
  exact Submodule.sum_mem _ fun i _ ↦ P.configSym_mem_negDist x _ _

/-- The traceless symmetric part `Ŝ(u, v) = S(u, v) - (1/k) h(u, v) T` for a `k`-distribution. -/
def configTracelessSym (P : AlmostProductStructure g) (k : ℕ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  P.configSym x -
    ((k : ℝ)⁻¹ : ℝ) •
      ((P.inducedMetric x).compr₂
        ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight (P.configMeanCurv x)))

@[simp]
theorem configTracelessSym_apply (P : AlmostProductStructure g) (k : ℕ) (x : M)
    (u v : TangentSpace I x) :
    P.configTracelessSym k x u v =
      P.configSym x u v - ((k : ℝ)⁻¹ * P.inducedMetric x u v) • P.configMeanCurv x := by
  simp [configTracelessSym, mul_smul]

/-- Decomposition `S(u, v) = Ŝ(u, v) + (1/k) h(u, v) T`. -/
theorem configSym_eq_add (P : AlmostProductStructure g) (k : ℕ) (x : M)
    (u v : TangentSpace I x) :
    P.configSym x u v =
      P.configTracelessSym k x u v + ((k : ℝ)⁻¹ * P.inducedMetric x u v) • P.configMeanCurv x := by
  simp

/-- Full decomposition `Q(u, v) = A(u, v) + Ŝ(u, v) + (1/k) h(u, v) T`. -/
theorem configTensor_eq_decomp (P : AlmostProductStructure g) (k : ℕ) (x : M)
    (u v : TangentSpace I x) :
    P.configTensor x u v =
      P.configAntisym x u v + P.configTracelessSym k x u v +
        ((k : ℝ)⁻¹ * P.inducedMetric x u v) • P.configMeanCurv x := by
  rw [P.configTensor_eq_add x u v, P.configSym_eq_add k x u v, add_assoc]

/-- Trace of the induced metric `h` equals `finrank ℝ (posDist P x)`. -/
theorem metricTrace_inducedMetric (P : AlmostProductStructure g) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (P.inducedMetric x) =
      (Module.finrank ℝ (P.posDist x) : ℝ) := by
  have hcomp : P.inducedMetric x =
      (g x).toBilinForm.compLeft (P.proj x).toLinearMap := by
    ext u v
    simp only [inducedMetric_apply, LinearMap.BilinForm.compLeft_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.toBilinForm_apply]
    rw [P.metric_proj_left, P.proj_proj, P.metric_proj_left]
  rw [hcomp, LinearMap.BilinForm.metricTrace_compLeft]
  let bpos := Module.finBasis ℝ (P.posDist x)
  let bneg := Module.finBasis ℝ (P.negDist x)
  have hc := P.isCompl_posDist_negDist x
  let b : Module.Basis (Fin (finrank ℝ (P.posDist x)) ⊕ Fin (finrank ℝ (P.negDist x))) ℝ
      (TangentSpace I x) :=
    (bpos.prod bneg).map (Submodule.prodEquivOfIsCompl (P.posDist x) (P.negDist x) hc)
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hleft : ∀ i : Fin (finrank ℝ (P.posDist x)),
      LinearMap.toMatrix b b (P.proj x).toLinearMap (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = (bpos i : TangentSpace I x) := by
      simp [b, Basis.prod_apply]
    have hpi : (P.proj x).toLinearMap (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]; exact (P.mem_posDist_iff_proj).mp (bpos i).2
    rw [hpi, b.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j : Fin (finrank ℝ (P.negDist x)),
      LinearMap.toMatrix b b (P.proj x).toLinearMap (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (bneg j : TangentSpace I x) := by
      simp [b, Basis.prod_apply]
    have hpj : (P.proj x).toLinearMap (b (Sum.inr j)) = 0 := by
      rw [hbj]; exact (P.mem_negDist_iff_proj_eq_zero).mp (bneg j).2
    rw [hpj, map_zero, Finsupp.zero_apply]
  simp [hleft, hright]

/-- `Ŝ` is indeed traceless when `k = finrank ℝ (posDist P x) ≠ 0`. -/
theorem metricContract_configTracelessSym (P : AlmostProductStructure g) {k : ℕ} {x : M}
    (hk : finrank ℝ (P.posDist x) = k) (hk0 : k ≠ 0) :
    (g x).toBilinForm.metricContract (g.nondegenerate x) (P.configTracelessSym k x) = 0 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _ b]
  have hsum : ∑ i, P.configTracelessSym k x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) =
      P.configMeanCurv x -
        ((k : ℝ)⁻¹ * (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (P.inducedMetric x)) • P.configMeanCurv x := by
    simp only [configTracelessSym_apply, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.mul_sum]
    congr 1
    · rw [configMeanCurv_def, LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _ b]
    · rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _ b]
  rw [hsum, P.metricTrace_inducedMetric x, hk]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [inv_mul_cancel₀ hkR, one_smul, sub_self]

/-! ### 3. Geometric Properties of Distributions (Appendix A Definition & Theorems) -/

/-- `D` is a **foliation** (vanishing antisymmetric configuration tensor) if `A = 0`. -/
def IsDistFoliation (P : AlmostProductStructure g) : Prop :=
  ∀ x : M, P.configAntisym x = 0

/-- `D` is **geodesic** if `S = 0`. -/
def IsDistGeodesic (P : AlmostProductStructure g) : Prop :=
  ∀ x : M, P.configSym x = 0

/-- `D` is **minimal** if `T = 0`. -/
def IsDistMinimal (P : AlmostProductStructure g) : Prop :=
  ∀ x : M, P.configMeanCurv x = 0

/-- `D` is **umbilical** (of rank `k`) if `Ŝ = 0`. -/
def IsDistUmbilical (P : AlmostProductStructure g) (k : ℕ) : Prop :=
  ∀ x : M, P.configTracelessSym k x = 0

theorem isDistFoliation_def (P : AlmostProductStructure g) :
    P.IsDistFoliation ↔ ∀ x : M, P.configAntisym x = 0 := Iff.rfl

theorem isDistGeodesic_def (P : AlmostProductStructure g) :
    P.IsDistGeodesic ↔ ∀ x : M, P.configSym x = 0 := Iff.rfl

theorem isDistMinimal_def (P : AlmostProductStructure g) :
    P.IsDistMinimal ↔ ∀ x : M, P.configMeanCurv x = 0 := Iff.rfl

theorem isDistUmbilical_def (P : AlmostProductStructure g) (k : ℕ) :
    P.IsDistUmbilical k ↔ ∀ x : M, P.configTracelessSym k x = 0 := Iff.rfl

/-- Geodesic implies minimal and umbilical, and conversely. -/
theorem isDistGeodesic_iff_minimal_and_umbilical (P : AlmostProductStructure g) (k : ℕ) :
    P.IsDistGeodesic ↔ P.IsDistMinimal ∧ P.IsDistUmbilical k := by
  constructor
  · intro hgeo
    have hmin : P.IsDistMinimal := fun x ↦ by
      rw [configMeanCurv_def, hgeo x,
        LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _
          (Module.finBasis ℝ (TangentSpace I x))]
      simp
    refine ⟨hmin, fun x ↦ ?_⟩
    ext u v
    simp [hgeo x, hmin x]
  · rintro ⟨hmin, humb⟩ x
    ext u v
    rw [P.configSym_eq_add k x u v, humb x, hmin x]
    simp

/-- **Frobenius / Involutivity Equivalence**: `A = 0` holds iff the `+1`-distribution `D` is
involutive (`TauCeti.IsInvolutiveDistribution`). -/
theorem isDistFoliation_iff_isInvolutiveDistribution (P : AlmostProductStructure g) :
    P.IsDistFoliation ↔ IsInvolutiveDistribution I P.posDist := by
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  constructor
  · intro hfol
    rw [isInvolutiveDistribution_iff]
    intro U hU V W hV hW hVD hWD x hx
    rw [P.mem_posDist_iff_perpProj_eq_zero]
    have hV' : MDiffAt (T% V) x := (hV x hx).mdifferentiableAt (hU.mem_nhds hx)
    have hW' : MDiffAt (T% W) x := (hW x hx).mdifferentiableAt (hU.mem_nhds hx)
    have hbr : mlieBracket I V W x =
        g.leviCivitaConnection W x (V x) - g.leviCivitaConnection V x (W x) :=
      ((CovariantDerivative.isTorsionFree_iff _).mp ht hV' hW').symm
    have hVeq : (fun y ↦ P.proj y (V y)) =ᶠ[nhds x] V :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (P.mem_posDist_iff_proj).mp (hVD y hy)
    have hWeq : (fun y ↦ P.proj y (W y)) =ᶠ[nhds x] W :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (P.mem_posDist_iff_proj).mp (hWD y hy)
    have hcovW : g.leviCivitaConnection (fun y ↦ P.proj y (W y)) x (P.proj x (V x)) =
        g.leviCivitaConnection W x (V x) := by
      rw [(P.mem_posDist_iff_proj).mp (hVD x hx)]
      exact DFunLike.congr_fun
        (g.leviCivitaConnection.isCovariantDerivativeOn.congr_of_eventuallyEq
          (P.mdifferentiableAt_proj hW') hW' Filter.univ_mem hWeq) (V x)
    have hcovV : g.leviCivitaConnection (fun y ↦ P.proj y (V y)) x (P.proj x (W x)) =
        g.leviCivitaConnection V x (W x) := by
      rw [(P.mem_posDist_iff_proj).mp (hWD x hx)]
      exact DFunLike.congr_fun
        (g.leviCivitaConnection.isCovariantDerivativeOn.congr_of_eventuallyEq
          (P.mdifferentiableAt_proj hV') hV' Filter.univ_mem hVeq) (W x)
    rw [hbr, map_sub, ← hcovW, ← hcovV, ← P.configTensor_apply_eq_perpProj_cov hW',
      ← P.configTensor_apply_eq_perpProj_cov hV']
    have hA : P.configAntisym x (V x) (W x) = 0 := by rw [hfol x]; rfl
    rw [configAntisym_apply] at hA
    exact (smul_eq_zero.mp hA).resolve_left (by norm_num)
  · intro hinv x
    ext u v
    rw [configAntisym_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    let su := FiberBundle.extend E (P.proj x u)
    let sv := FiberBundle.extend E (P.proj x v)
    let V : Π y : M, TangentSpace I y := fun y ↦ P.proj y (su y)
    let W : Π y : M, TangentSpace I y := fun y ↦ P.proj y (sv y)
    obtain ⟨s₁, hs₁, hsu⟩ := FiberBundle.exists_mdifferentiableOn_extend I E (P.proj x u)
    obtain ⟨s₂, hs₂, hsv⟩ := FiberBundle.exists_mdifferentiableOn_extend I E (P.proj x v)
    let U := interior s₁ ∩ interior s₂
    have hU : IsOpen U := isOpen_interior.inter isOpen_interior
    have hxU : x ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hs₁, mem_interior_iff_mem_nhds.mpr hs₂⟩
    have hsuU : ∀ y ∈ U, MDiffAt (T% su) y := fun y hy ↦
      (hsu y (interior_subset hy.1)).mdifferentiableAt (mem_interior_iff_mem_nhds.mp hy.1)
    have hsvU : ∀ y ∈ U, MDiffAt (T% sv) y := fun y hy ↦
      (hsv y (interior_subset hy.2)).mdifferentiableAt (mem_interior_iff_mem_nhds.mp hy.2)
    have hV : MDiff[U] (T% V) := fun y hy ↦
      (P.mdifferentiableAt_proj (hsuU y hy)).mdifferentiableWithinAt
    have hW : MDiff[U] (T% W) := fun y hy ↦
      (P.mdifferentiableAt_proj (hsvU y hy)).mdifferentiableWithinAt
    have hmem := hinv.mlieBracket_mem hU hV hW
      (fun y _ ↦ P.proj_mem_posDist y (su y)) (fun y _ ↦ P.proj_mem_posDist y (sv y)) hxU
    have hperp0 : P.perpProj x (mlieBracket I V W x) = 0 :=
      (P.mem_posDist_iff_perpProj_eq_zero).mp hmem
    have hbr : mlieBracket I V W x =
        g.leviCivitaConnection W x (V x) - g.leviCivitaConnection V x (W x) :=
      ((CovariantDerivative.isTorsionFree_iff _).mp ht
        (P.mdifferentiableAt_proj (hsuU x hxU)) (P.mdifferentiableAt_proj (hsvU x hxU))).symm
    have hsu_x : su x = P.proj x u := extend_apply_self ..
    have hsv_x : sv x = P.proj x v := extend_apply_self ..
    have hQ1 : P.configTensor x u v = P.perpProj x (g.leviCivitaConnection W x (V x)) := by
      have h := P.configTensor_apply_eq_perpProj_cov (X := su) (Y := sv) (hsvU x hxU)
      have h1 : P.configTensor x (su x) (sv x) = P.configTensor x u v := by
        rw [hsu_x, hsv_x, configTensor_apply, configTensor_apply, P.proj_proj, P.proj_proj]
      rw [h1] at h
      exact h
    have hQ2 : P.configTensor x v u = P.perpProj x (g.leviCivitaConnection V x (W x)) := by
      have h := P.configTensor_apply_eq_perpProj_cov (X := sv) (Y := su) (hsuU x hxU)
      have h1 : P.configTensor x (sv x) (su x) = P.configTensor x v u := by
        rw [hsu_x, hsv_x, configTensor_apply, configTensor_apply, P.proj_proj, P.proj_proj]
      rw [h1] at h
      exact h
    rw [hQ1, hQ2, ← map_sub, ← hbr, hperp0, smul_zero]

/-- An almost-product structure with `IsDistFoliation` and smooth rank-`k` distribution `D`
defines a canonical `TauCeti.Foliation I ∞ M k`. -/
def toFoliation (P : AlmostProductStructure g) {k : ℕ}
    (hD : IsContMDiffDistribution I ∞ k P.posDist) (hfol : P.IsDistFoliation) :
    have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
    Foliation I ∞ M k :=
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  { one_le := by simp
    distribution := P.posDist
    isContMDiffDistribution := hD
    isInvolutiveDistribution := (P.isDistFoliation_iff_isInvolutiveDistribution).mp hfol }

/-! ### 4. Naveira and Gil-Medrano Characterizations (`D₁`, `D₂`, `D₃`, `F`, `F₁`, `F₂`, `F₃`) -/

/-- The 1-form `α(X) = 2 g(T, X)` associated with an almost-product structure `P`. -/
def alphaForm (P : AlmostProductStructure g) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (2 : ℝ) • (g x (P.configMeanCurv x))

@[simp]
theorem alphaForm_apply (P : AlmostProductStructure g) (x : M) (v : TangentSpace I x) :
    P.alphaForm x v = 2 * g x (P.configMeanCurv x) v := by
  simp [alphaForm]

/-- Pseudo-orthonormal frame formula for `α`:
`α(X) = ∑ a, ε a * g((∇_{e a} P)(e a), X)` for any pseudo-orthonormal basis of `D_x`. -/
theorem alphaForm_eq_sum_pseudoOrthonormal (P : AlmostProductStructure g) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (P.posDist x)) (ε : ι → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (he : ∀ a b, g x (e a) (e b) = if a = b then ε a else 0) (v : TangentSpace I x) :
    P.alphaForm x v = ∑ a, ε a * g x (P.covDeriv x (e a) (e a)) v := by
  have hnd_neg : ((g x).toBilinForm.restrict (P.negDist x)).Nondegenerate := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · ext
      exact P.eq_zero_of_mem_negDist_of_forall_ortho w.2 fun z hz ↦ hw ⟨z, hz⟩
    · ext
      exact P.eq_zero_of_mem_negDist_of_forall_ortho w.2 fun z hz ↦ by
        rw [g.apply_comm]; exact hw ⟨z, hz⟩
  let bneg := Module.finBasis ℝ (P.negDist x)
  let dneg := ((g x).toBilinForm.restrict (P.negDist x)).dualBasis hnd_neg bneg
  have hc := P.isCompl_posDist_negDist x
  let b : Module.Basis (ι ⊕ Fin (finrank ℝ (P.negDist x))) ℝ (TangentSpace I x) :=
    (e.prod bneg).map (Submodule.prodEquivOfIsCompl (P.posDist x) (P.negDist x) hc)
  have hd_eq : ∀ i : ι ⊕ Fin (finrank ℝ (P.negDist x)),
      (g x).toBilinForm.dualBasis (g.nondegenerate x) b i =
        match i with
        | Sum.inl a => ε a • (e a : TangentSpace I x)
        | Sum.inr r => (dneg r : TangentSpace I x) := by
    intro i
    apply sub_eq_zero.mp
    refine (g.nondegenerate x).1 _ fun w ↦ ?_
    change g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i - _) w = 0
    rw [map_sub, sub_apply, sub_eq_zero]
    rw [← b.sum_repr w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, smul_eq_mul]
    congr 1
    have hL : g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b j) =
        if i = j then 1 else 0 := by
      simpa [eq_comm] using LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b i j
    rw [hL]
    cases i with
    | inl a =>
      cases j with
      | inl a' =>
        have hba : b (Sum.inl a') = (e a' : TangentSpace I x) := by simp [b, Basis.prod_apply]
        rw [hba, map_smul, smul_apply, smul_eq_mul, he a a']
        by_cases haa' : a = a'
        · subst haa'; simp [← sq, hε a]
        · simp [haa']
      | inr r' =>
        have hbr : b (Sum.inr r') = (bneg r' : TangentSpace I x) := by simp [b, Basis.prod_apply]
        rw [hbr, map_smul, smul_apply, smul_eq_mul,
          (P.mem_posDist_iff_forall_ortho).mp (e a).2 _ (bneg r').2, mul_zero]
        simp
    | inr r =>
      cases j with
      | inl a' =>
        have hba : b (Sum.inl a') = (e a' : TangentSpace I x) := by simp [b, Basis.prod_apply]
        rw [hba, (P.mem_negDist_iff_forall_ortho).mp (dneg r).2 _ (e a').2]
        simp
      | inr r' =>
        have hbr : b (Sum.inr r') = (bneg r' : TangentSpace I x) := by simp [b, Basis.prod_apply]
        rw [hbr]
        have hd := LinearMap.BilinForm.apply_dualBasis_left hnd_neg bneg r r'
        simpa [eq_comm] using hd.symm
  rw [alphaForm_apply, P.configMeanCurv_eq_metricContract_configTensor x,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _ b, map_sum,
    sum_apply, Finset.mul_sum, Fintype.sum_sum_type]
  have hzero : ∑ r : Fin (finrank ℝ (P.negDist x)),
      2 * g x (P.configTensor x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b (Sum.inr r))
        (b (Sum.inr r))) v = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hbr : b (Sum.inr r) = (bneg r : TangentSpace I x) := by simp [b, Basis.prod_apply]
    rw [hbr, configTensor_apply, (P.mem_negDist_iff_proj_eq_zero).mp (bneg r).2, map_zero,
      smul_zero, map_zero, zero_apply, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hba : b (Sum.inl a) = (e a : TangentSpace I x) := by simp [b, Basis.prod_apply]
  rw [hd_eq (Sum.inl a), hba, map_smul, LinearMap.smul_apply,
    P.covDeriv_eq_two_configTensor_of_mem (e a).2 (e a).2, map_smul, map_smul,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Orthonormal frame formula for `α`: `α(X) = ∑ a, g((∇_{e a} P)(e a), X)` when `{e_a}` is an
orthonormal basis of `D_x`. -/
theorem alphaForm_eq_sum_orthonormal (P : AlmostProductStructure g) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (P.posDist x))
    (he : ∀ a b, g x (e a) (e b) = if a = b then 1 else 0) (v : TangentSpace I x) :
    P.alphaForm x v = ∑ a, g x (P.covDeriv x (e a) (e a)) v := by
  simpa using P.alphaForm_eq_sum_pseudoOrthonormal e (fun _ ↦ 1) (fun _ ↦ by norm_num) he v

/-- Naveira property `D₁`: `(∇_A P) A = 0` for all `A ∈ D`. -/
def HasPropD1 (P : AlmostProductStructure g) : Prop :=
  ∀ (x : M) (a : TangentSpace I x), a ∈ P.posDist x → P.covDeriv x a a = 0

/-- Naveira property `D₂`: `α(X) = 0` for all `X ∈ D^⊥`. -/
def HasPropD2 (P : AlmostProductStructure g) : Prop :=
  ∀ (x : M) (w : TangentSpace I x), w ∈ P.negDist x → P.alphaForm x w = 0

/-- Naveira property `D₃` (for a `k`-distribution):
`g((∇_A P) B, X) + g((∇_B P) A, X) = (2/k) g(A, B) α(X)` for all `A, B ∈ D`, `X ∈ D^⊥`. -/
def HasPropD3 (P : AlmostProductStructure g) (k : ℕ) : Prop :=
  ∀ (x : M) (a b w : TangentSpace I x), a ∈ P.posDist x → b ∈ P.posDist x → w ∈ P.negDist x →
    g x (P.covDeriv x a b) w + g x (P.covDeriv x b a) w =
      (2 / (k : ℝ)) * g x a b * P.alphaForm x w

/-- Gil-Medrano property `F`: `(∇_A P) B = (∇_B P) A` for all `A, B ∈ D`. -/
def HasPropF (P : AlmostProductStructure g) : Prop :=
  ∀ (x : M) (a b : TangentSpace I x), a ∈ P.posDist x → b ∈ P.posDist x →
    P.covDeriv x a b = P.covDeriv x b a

/-- Gil-Medrano property `F₁`: `F ∧ D₁`. -/
def HasPropF1 (P : AlmostProductStructure g) : Prop := P.HasPropF ∧ P.HasPropD1

/-- Gil-Medrano property `F₂`: `F ∧ D₂`. -/
def HasPropF2 (P : AlmostProductStructure g) : Prop := P.HasPropF ∧ P.HasPropD2

/-- Gil-Medrano property `F₃`: `F ∧ D₃`. -/
def HasPropF3 (P : AlmostProductStructure g) (k : ℕ) : Prop := P.HasPropF ∧ P.HasPropD3 k

/-- **Geodesic characterization (`D₁`)**: `D` is geodesic (`S = 0`) iff `(∇_A P) A = 0` for all
`A ∈ D`. -/
theorem isDistGeodesic_iff_hasPropD1 (P : AlmostProductStructure g) :
    P.IsDistGeodesic ↔ P.HasPropD1 := by
  constructor
  · intro hgeo x a ha
    have hS : P.configSym x a a = 0 := by rw [hgeo x]; rfl
    rw [configSym_apply, ← two_smul ℝ _, smul_smul] at hS
    have hQ : P.configTensor x a a = 0 := by
      simpa using hS
    rw [P.covDeriv_eq_two_configTensor_of_mem ha ha, hQ, smul_zero]
  · intro hD1 x
    ext u v
    rw [configSym_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    have hadd := hD1 x (P.proj x u + P.proj x v)
      (Submodule.add_mem _ (P.proj_mem_posDist x u) (P.proj_mem_posDist x v))
    have hu := hD1 x (P.proj x u) (P.proj_mem_posDist x u)
    have hv := hD1 x (P.proj x v) (P.proj_mem_posDist x v)
    have hpol : P.covDeriv x (P.proj x u) (P.proj x v) +
        P.covDeriv x (P.proj x v) (P.proj x u) = 0 := by
      simp only [map_add, add_apply, hu, hv, zero_add, add_zero] at hadd
      rw [add_comm]
      exact hadd
    simp only [configTensor_apply, ← smul_add, hpol, smul_zero]

/-- **Minimal characterization (`D₂`)**: `D` is minimal (`T = 0`) iff `α(X) = 0` for all
`X ∈ D^⊥`. -/
theorem isDistMinimal_iff_hasPropD2 (P : AlmostProductStructure g) :
    P.IsDistMinimal ↔ P.HasPropD2 := by
  constructor
  · intro hmin x w _
    simp [alphaForm_apply, hmin x]
  · intro hD2 x
    refine P.eq_zero_of_mem_negDist_of_forall_ortho (P.configMeanCurv_mem_negDist x) fun w hw ↦ ?_
    have h := hD2 x w hw
    rw [alphaForm_apply] at h
    linarith

/-- **Umbilical characterization (`D₃`)**: `D` is umbilical (`Ŝ = 0`) iff `D` has property `D₃`. -/
theorem isDistUmbilical_iff_hasPropD3 (P : AlmostProductStructure g) (k : ℕ) :
    P.IsDistUmbilical k ↔ P.HasPropD3 k := by
  constructor
  · intro humb x a b w ha hb _
    have h0 : P.configTracelessSym k x a b = 0 := by rw [humb x]; rfl
    have hg0 : g x (P.configTracelessSym k x a b) w = 0 := by rw [h0, map_zero]; rfl
    rw [configTracelessSym_apply, map_sub, sub_apply, sub_eq_zero] at hg0
    rw [configSym_apply, P.inducedMetric_apply_eq_of_mem ha hb,
      P.covDeriv_eq_two_configTensor_of_mem ha hb, P.covDeriv_eq_two_configTensor_of_mem hb ha,
      alphaForm_apply] at *
    simp only [map_smul, map_add, smul_apply, add_apply, smul_eq_mul] at hg0 ⊢
    ring_nf at hg0 ⊢
    linarith
  · intro hD3 x
    ext u v
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    have hmem : P.configTracelessSym k x u v ∈ P.negDist x := by
      rw [configTracelessSym_apply]
      exact Submodule.sub_mem _ (P.configSym_mem_negDist x u v)
        (Submodule.smul_mem _ _ (P.configMeanCurv_mem_negDist x))
    refine P.eq_zero_of_mem_negDist_of_forall_ortho hmem fun w hw ↦ ?_
    have h := hD3 x (P.proj x u) (P.proj x v) w
      (P.proj_mem_posDist x u) (P.proj_mem_posDist x v) hw
    rw [P.covDeriv_eq_two_configTensor_of_mem (P.proj_mem_posDist x u) (P.proj_mem_posDist x v),
      P.covDeriv_eq_two_configTensor_of_mem (P.proj_mem_posDist x v) (P.proj_mem_posDist x u),
      alphaForm_apply] at h
    rw [configTracelessSym_apply, configSym_apply, inducedMetric_apply]
    have hQ1 : P.configTensor x (P.proj x u) (P.proj x v) = P.configTensor x u v := by
      rw [configTensor_apply, configTensor_apply, P.proj_proj, P.proj_proj]
    have hQ2 : P.configTensor x (P.proj x v) (P.proj x u) = P.configTensor x v u := by
      rw [configTensor_apply, configTensor_apply, P.proj_proj, P.proj_proj]
    rw [hQ1, hQ2] at h
    simp only [map_sub, map_smul, map_add, sub_apply, smul_apply, add_apply, smul_eq_mul] at h ⊢
    ring_nf at h ⊢
    linarith

/-- `D₁ ↔ D₂ ∧ D₃`. -/
theorem hasPropD1_iff_hasPropD2_and_hasPropD3 (P : AlmostProductStructure g) (k : ℕ) :
    P.HasPropD1 ↔ P.HasPropD2 ∧ P.HasPropD3 k := by
  rw [← P.isDistGeodesic_iff_hasPropD1, ← P.isDistMinimal_iff_hasPropD2,
    ← P.isDistUmbilical_iff_hasPropD3]
  exact P.isDistGeodesic_iff_minimal_and_umbilical k

/-- **Gil-Medrano Property `F`**: `D` is a foliation (`A = 0`) iff `(∇_A P) B = (∇_B P) A` for
all `A, B ∈ D`. -/
theorem isDistFoliation_iff_hasPropF (P : AlmostProductStructure g) :
    P.IsDistFoliation ↔ P.HasPropF := by
  constructor
  · intro hfol x a b ha hb
    have hA : P.configAntisym x a b = 0 := by rw [hfol x]; rfl
    rw [configAntisym_apply] at hA
    have hsub : P.configTensor x a b - P.configTensor x b a = 0 :=
      (smul_eq_zero.mp hA).resolve_left (by norm_num)
    rw [P.covDeriv_eq_two_configTensor_of_mem ha hb, P.covDeriv_eq_two_configTensor_of_mem hb ha,
      sub_eq_zero.mp hsub]
  · intro hF x
    ext u v
    rw [configAntisym_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      configTensor_apply, configTensor_apply,
      hF x (P.proj x u) (P.proj x v) (P.proj_mem_posDist x u) (P.proj_mem_posDist x v),
      sub_self, smul_zero]

/-- **Gil-Medrano characterization (`F₁`)**: `D` is a totally geodesic foliation iff `P` has
property `F₁`. -/
theorem gilMedrano_totallyGeodesic (P : AlmostProductStructure g) :
    (P.IsDistFoliation ∧ P.IsDistGeodesic) ↔ P.HasPropF1 :=
  and_congr P.isDistFoliation_iff_hasPropF P.isDistGeodesic_iff_hasPropD1

/-- **Gil-Medrano characterization (`F₂`)**: `D` is a minimal foliation iff `P` has property `F₂`.
-/
theorem gilMedrano_minimal (P : AlmostProductStructure g) :
    (P.IsDistFoliation ∧ P.IsDistMinimal) ↔ P.HasPropF2 :=
  and_congr P.isDistFoliation_iff_hasPropF P.isDistMinimal_iff_hasPropD2

/-- **Gil-Medrano characterization (`F₃`)**: `D` is a totally umbilical foliation iff `P` has
property `F₃`. -/
theorem gilMedrano_totallyUmbilical (P : AlmostProductStructure g) (k : ℕ) :
    (P.IsDistFoliation ∧ P.IsDistUmbilical k) ↔ P.HasPropF3 k :=
  and_congr P.isDistFoliation_iff_hasPropF (P.isDistUmbilical_iff_hasPropD3 k)

end LeviCivita

end AlmostProductStructure

end Papers.arxiv_2408_16513
