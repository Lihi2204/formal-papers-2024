module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v1), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2408_16513.AlmostProduct

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Observer Fields, Kinematic Characteristics, and Theorems 2.2--2.3

This module formalizes observer `n`-fields, their associated almost-product structures, the
kinematic characteristics of Definition 2.1 (`\label{defkinem}`), the covariant derivative
decomposition `\eqref{eq:decom_Du}`, and Theorems 2.2 and 2.3 (`\label{th:condit}`) of Blixt,
Jiménez Cano, and Wojnar, *Foliation-generating observers under Lorentz transformations*
(`arXiv:2408.16513v1`), on any smooth pseudo-Riemannian manifold `(M, g)` modelled on a real
normed space `E` using `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `g.leviCivitaConnection`,
`TauCeti.Manifold.divVec`, `TauCeti.Manifold.TimeOrientation`, and `AlmostProductStructure`.

## Main declarations

* `bilinNormSq`: the full metric contraction `B_{μν} B^{μν}` of a bilinear form `B` on `T_x M`,
  with dual-basis, orthogonal-basis, pseudo-orthonormal-basis, and inverse-matrix evaluation
  formulas.
* `ObserverField`: a smooth unit timelike vector field `u` (`g(u, u) = -1`), together with its
  `TimeOrientation` and associated `AlmostProductStructure` `P v = v + 2 g(u, v) u`.
* `ObserverField.spatialDist`, `ObserverField.timelikeDist`, `ObserverField.spatialProj`: the
  orthogonal `(n - 1)`- and `1`-distributions and the spatial projector `h = g + u♭ ⊗ u♭`.
* `ObserverField.accel`, `ObserverField.expansion`, `ObserverField.vorticity`,
  `ObserverField.extrinsicCurv`, `ObserverField.shear`, `ObserverField.vorticityScalar`,
  `ObserverField.shearScalar`: the kinematic characteristics of Definition 2.1.
* `ObserverField.metric_covDeriv_eq_decomp`: the kinematic decomposition `\eqref{eq:decom_Du}`.
* `ObserverField.almostProduct_configTensor_apply`,
  `ObserverField.almostProduct_configAntisym_apply`,
  `ObserverField.almostProduct_configSym_apply`, `ObserverField.almostProduct_configMeanCurv`,
  `ObserverField.almostProduct_configTracelessSym`, `ObserverField.timelike_configTensor_apply`:
  exact identification of the almost-product configuration tensors with the kinematic quantities.
* `ObserverField.timelikeDist_isDistFoliation`, `ObserverField.timelikeDist_isDistGeodesic_iff`,
  `ObserverField.timelikeDist_totallyGeodesic_of_accel_eq_zero`: Theorem 2.2.
* `ObserverField.spatialDist_isDistMinimal_iff`, `ObserverField.spatialDist_isDistUmbilical_iff`,
  `ObserverField.spatialDist_isDistGeodesic_iff`, `ObserverField.spatialDist_isDistFoliation_iff`,
  `ObserverField.spatialDist_isInvolutiveDistribution_iff`,
  `ObserverField.spatialDist_totallyGeodesicFoliation_iff`,
  `ObserverField.spatialDist_minimalFoliation_iff`,
  `ObserverField.spatialDist_totallyUmbilicalFoliation_iff`: Theorem 2.3 (`\label{th:condit}`).

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v1`):
  - Sec. 2.2.1--2.2.2 & Appendix A Eq. (879): `ObserverField`, `ObserverField.almostProduct`,
    `ObserverField.spatialDist`, `ObserverField.timelikeDist`.
  - Sec. 2.2.3, Definition 2.1 (`\label{defkinem}`): `spatialProj`, `accel`, `expansion`,
    `vorticity`, `shear`, `extrinsicCurv`.
  - Sec. 2.2.3, Theorem 2.2: `timelikeDist_isDistFoliation`, `timelikeDist_isDistGeodesic_iff`,
    `timelikeDist_totallyGeodesic_of_accel_eq_zero`.
  - Sec. 2.2.3, Theorem 2.3 (`\label{th:condit}`): `spatialDist_isDistMinimal_iff`,
    `spatialDist_isDistUmbilical_iff`, `spatialDist_isDistGeodesic_iff`,
    `spatialDist_isDistFoliation_iff`, `spatialDist_isInvolutiveDistribution_iff`, and the
    foliation-type equivalences.
  - Sec. 2.2.4, Eq. `\eqref{eq:decom_Du}`: `metric_covDeriv_eq_decomp`.
  - Sec. 4.3, Eqs. (555)--(556): `bilinNormSq`, `vorticityScalar`, `shearScalar`.

-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold Module TauCeti TauCeti.Manifold
open scoped Bundle ContDiff Manifold

namespace Papers.arxiv_2408_16513

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Bilinear Form Metric Contraction `B_{μν} B^{μν}` -/

section BilinNormSq

variable [FiniteDimensional ℝ E]

/-- The full metric contraction `B_{μν} B^{μν}` of a bilinear form `B` on `T_x M`, defined
coordinate-freely as `tr((metricOp Bᵀ) ∘ (metricOp B))`. This agrees with `B_{μν} B^{μν}` for
both symmetric and antisymmetric bilinear forms. -/
def bilinNormSq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    (((g x).toBilinForm.metricOp (g.nondegenerate x) B.flip).comp
      ((g x).toBilinForm.metricOp (g.nondegenerate x) B))

theorem bilinNormSq_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinNormSq g x B =
      LinearMap.trace ℝ (TangentSpace I x)
        (((g x).toBilinForm.metricOp (g.nondegenerate x) B.flip).comp
          ((g x).toBilinForm.metricOp (g.nondegenerate x) B)) := by
  rfl

@[simp]
theorem bilinNormSq_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    bilinNormSq g x 0 = 0 := by
  simp [bilinNormSq, LinearMap.BilinForm.metricOp_zero]

@[simp]
theorem bilinNormSq_neg (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinNormSq g x (-B) = bilinNormSq g x B := by
  have hflip : (-B).flip = -B.flip := by ext u v; simp
  simp [bilinNormSq, hflip, LinearMap.BilinForm.metricOp_neg]

theorem bilinNormSq_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (c : ℝ)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinNormSq g x (c • B) = c ^ 2 * bilinNormSq g x B := by
  have hflip : (c • B).flip = c • B.flip := by ext u v; simp
  rw [bilinNormSq_def, hflip, LinearMap.BilinForm.metricOp_smul,
    LinearMap.BilinForm.metricOp_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    map_smul, smul_eq_mul, sq, bilinNormSq_def]

theorem bilinNormSq_flip (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinNormSq g x B.flip = bilinNormSq g x B := by
  have hff : B.flip.flip = B := by ext u v; simp
  rw [bilinNormSq_def, hff, bilinNormSq_def]
  exact LinearMap.trace_mul_comm ℝ _ _

/-- Dual-basis formula for `bilinNormSq`: `B_{μν} B^{μν} = ∑ i, ∑ j, B (b i) (b j) * B (d i) (d j)`
where `d` is the `g`-dual basis to `b`. -/
theorem bilinNormSq_eq_sum_dualBasis (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    bilinNormSq g x B =
      ∑ i, ∑ j, B (b i) (b j) *
        B ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) := by
  let L := (g x).toBilinForm.metricOp (g.nondegenerate x) B
  let L' := (g x).toBilinForm.metricOp (g.nondegenerate x) B.flip
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [bilinNormSq_def, ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm
    (g.nondegenerate x), LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x)
    (g.nondegenerate x) _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (g x).toBilinForm (L' (L (b i))) (d i) = _
  rw [LinearMap.BilinForm.apply_metricOp_apply]
  change B (d i) (L (b i)) = _
  have hL : L (b i) = ∑ j, B (b i) (b j) • d j := by
    conv_lhs => rw [← d.sum_repr (L (b i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.apply_metricOp_apply]
  rw [hL, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Formula for `bilinNormSq` given any basis `b` and explicit `g`-dual family `d`. -/
theorem bilinNormSq_eq_sum_of_dual (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (b : Module.Basis ι ℝ (TangentSpace I x))
    (d : ι → TangentSpace I x) (hd : ∀ i j, g x (b i) (d j) = if i = j then 1 else 0) :
    bilinNormSq g x B = ∑ i, ∑ j, B (b i) (b j) * B (d i) (d j) := by
  have hd_eq : ((g x).toBilinForm.dualBasis (g.nondegenerate x) b : ι → TangentSpace I x) = d :=
    (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate x) b d).2 fun i j ↦ by
      change g x (d i) (b j) = if j = i then 1 else 0
      rw [g.apply_comm, hd j i]
  rw [bilinNormSq_eq_sum_dualBasis g B b, hd_eq]

/-- Formula for `bilinNormSq` in any orthogonal basis with nonzero diagonal entries `c i`. -/
theorem bilinNormSq_eq_sum_orthogonal (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (b : Module.Basis ι ℝ (TangentSpace I x))
    (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then c i else 0) :
    bilinNormSq g x B = ∑ i, ∑ j, (c i)⁻¹ * (c j)⁻¹ * (B (b i) (b j)) ^ 2 := by
  have hd : ∀ i j, g x (b i) ((c j)⁻¹ • b j) = if i = j then 1 else 0 := by
    intro i j
    rw [map_smul, smul_eq_mul, hb i j]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (hc i)
    · simp
  rw [bilinNormSq_eq_sum_of_dual g B b (fun i ↦ (c i)⁻¹ • b i) hd]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Pseudo-orthonormal basis formula: `bilinNormSq g x B = ∑ i, ∑ j, ε i * ε j * (B (b i) (b j))²`.
-/
theorem bilinNormSq_eq_sum_pseudoOrthonormal (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (b : Module.Basis ι ℝ (TangentSpace I x))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    bilinNormSq g x B = ∑ i, ∑ j, ε i * ε j * (B (b i) (b j)) ^ 2 := by
  have hne : ∀ i, ε i ≠ 0 := fun i hi ↦ by have h := hε i; rw [hi] at h; norm_num at h
  have hinv : ∀ i, (ε i)⁻¹ = ε i := fun i ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hε i)
  rw [bilinNormSq_eq_sum_orthogonal g B b ε hne hb]
  simp_rw [hinv]

/-- Inverse-matrix coordinate formula for `bilinNormSq`:
`B_{μν} B^{μν} = ∑ i, ∑ j, ∑ k, ∑ l, gInv i k * gInv j l * B (b i) (b j) * B (b k) (b l)`. -/
theorem bilinNormSq_eq_sum_invMatrix (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (b : Module.Basis ι ℝ (TangentSpace I x))
    (gInv : ι → ι → ℝ)
    (hgInv : ∀ i j, ∑ k, gInv i k * g x (b k) (b j) = if i = j then 1 else 0) :
    bilinNormSq g x B =
      ∑ i, ∑ j, ∑ k, ∑ l, gInv i k * gInv j l * B (b i) (b j) * B (b k) (b l) := by
  let d : ι → TangentSpace I x := fun i ↦ ∑ k, gInv i k • b k
  have hd : ∀ i j, g x (b i) (d j) = if i = j then 1 else 0 := by
    intro i j
    simp only [d, map_sum, map_smul, smul_eq_mul]
    calc ∑ k, gInv j k * g x (b i) (b k)
        = ∑ k, gInv j k * g x (b k) (b i) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [g.apply_comm]
      _ = if j = i then 1 else 0 := hgInv j i
      _ = if i = j then 1 else 0 := by simp only [eq_comm]
  rw [bilinNormSq_eq_sum_of_dual g B b d hd]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hBdd : B (d i) (d j) = ∑ k, ∑ l, gInv i k * gInv j l * B (b k) (b l) := by
    simp only [d, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hBdd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

end BilinNormSq

/-! ### 2. Observer `n`-Fields and Associated Almost-Product Structure -/

/-- A smooth **observer `n`-field** on `(M, g)` is a smooth unit timelike tangent vector field `u`
satisfying `g(u, u) = -1` everywhere. -/
@[ext]
structure ObserverField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- The underlying smooth tangent vector field `u`. -/
  toContMDiffSection : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯
  /-- Unit timelike normalization `g(u, u) = -1`. -/
  norm_sq (x : M) : g x (toContMDiffSection x) (toContMDiffSection x) = -1

namespace ObserverField

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

instance : CoeFun (ObserverField g) fun _ ↦ (x : M) → TangentSpace I x where
  coe u := u.toContMDiffSection

/-- The underlying vector field of an observer is smooth. -/
theorem contMDiff (u : ObserverField g) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M ↦ TotalSpace.mk' E x (u x)) :=
  u.toContMDiffSection.contMDiff

/-- The underlying vector field of an observer is differentiable at every point. -/
theorem mdifferentiableAt (u : ObserverField g) (x : M) :
    MDiffAt (T% (u : Π y : M, TangentSpace I y)) x :=
  (u.contMDiff.mdifferentiable (by simp)).mdifferentiableAt

/-- Unit timelike normalization `g(u x, u x) = -1`. -/
@[simp]
theorem apply_norm_sq (u : ObserverField g) (x : M) : g x (u x) (u x) = -1 :=
  u.norm_sq x

/-- An observer vector is timelike at every point. -/
theorem isTimelikeVector (u : ObserverField g) (x : M) : IsTimelikeVector g x (u x) := by
  rw [isTimelikeVector_iff, u.apply_norm_sq x]
  norm_num

/-- An observer vector never vanishes. -/
theorem apply_ne_zero (u : ObserverField g) (x : M) : u x ≠ 0 :=
  (u.isTimelikeVector x).ne_zero

/-- The canonical `TimeOrientation` induced by an observer field. -/
def toTimeOrientation (u : ObserverField g) : TimeOrientation g where
  timeField := u.toContMDiffSection
  timelike x := (isTimelikeVector_iff g x (u x)).mp (u.isTimelikeVector x)

@[simp]
theorem toTimeOrientation_apply (u : ObserverField g) (x : M) :
    u.toTimeOrientation x = u x := by rfl

private theorem contMDiff_almostProductSection (u : ObserverField g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x) +
          (2 : ℝ) • ((g x (u x)).smulRight (u x)))) := by
  intro x
  have hcov : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (g y (u y))) x :=
    (g.contMDiff x).clm_bundle_apply (u.contMDiff x)
  have hu : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M ↦ TotalSpace.mk' E y (u y)) x := u.contMDiff x
  rw [contMDiffAt_section_iff] at hcov hu ⊢
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  have hrank : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y : M ↦ (ContinuousLinearMap.smulRightL ℝ E E
        ((trivializationAt (E →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] ℝ) x
          (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ)
            y (g y (u y)))).2))
        ((trivializationAt E (TangentSpace I) x
          (TotalSpace.mk' E y (u y))).2)) x :=
    ((ContinuousLinearMap.smulRightL ℝ E E).contDiff.comp_contMDiffAt hcov).clm_apply hu
  have hscale : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y : M ↦ ((2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] E))
        ((ContinuousLinearMap.smulRightL ℝ E E
          ((trivializationAt (E →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] ℝ) x
            (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ)
              y (g y (u y)))).2))
          ((trivializationAt E (TangentSpace I) x
            (TotalSpace.mk' E y (u y))).2))) x :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] E)).contDiff.comp_contMDiffAt hrank
  have hsum : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y : M ↦ ContinuousLinearMap.id ℝ E +
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] E))
          ((ContinuousLinearMap.smulRightL ℝ E E
            ((trivializationAt (E →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] ℝ) x
              (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ)
                y (g y (u y)))).2))
            ((trivializationAt E (TangentSpace I) x
              (TotalSpace.mk' E y (u y))).2))) x :=
    contMDiffAt_const.add hscale
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  ext w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, add_apply,
    ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Trivial.fiberBundle_trivializationAt',
    map_add, map_smul, smul_smul, ContinuousLinearMap.smulRightL_apply_apply]
  rw [(trivializationAt E (TangentSpace I) x).continuousLinearMapAt_symmL hy w]
  congr 1
  have htriv (r : ℝ) : (Trivial.trivialization M ℝ).continuousLinearMapAt ℝ y r = r := by
    change (Trivial.trivialization M ℝ).linearMapAt ℝ y r = r
    rw [(Trivial.trivialization M ℝ).coe_linearMapAt_of_mem (Set.mem_univ y)]
    rfl
  rw [htriv]
  change (2 * g y (u y) _) • (trivializationAt E (TangentSpace I) x).linearMapAt ℝ y (u y) = _
  rw [(trivializationAt E (TangentSpace I) x).coe_linearMapAt_of_mem hy]

/-- The almost-product structure `P^α_β = δ^α_β + 2 u^α u_β` associated to an observer field `u`.
-/
def almostProduct (u : ObserverField g) : AlmostProductStructure g where
  toContMDiffSection :=
    ⟨fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x) +
        (2 : ℝ) • ((g x (u x)).smulRight (u x)),
      u.contMDiff_almostProductSection⟩
  involutive x v := by
    change (ContinuousLinearMap.id ℝ (TangentSpace I x) +
      (2 : ℝ) • ((g x (u x)).smulRight (u x)))
        ((ContinuousLinearMap.id ℝ (TangentSpace I x) +
          (2 : ℝ) • ((g x (u x)).smulRight (u x))) v) = v
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, u.apply_norm_sq x]
    module
  metric_compat x v w := by
    change g x ((ContinuousLinearMap.id ℝ (TangentSpace I x) +
        (2 : ℝ) • ((g x (u x)).smulRight (u x))) v)
      ((ContinuousLinearMap.id ℝ (TangentSpace I x) +
        (2 : ℝ) • ((g x (u x)).smulRight (u x))) w) = g x v w
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul, u.apply_norm_sq x,
      g.apply_comm x v (u x)]
    ring

theorem almostProduct_apply (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.almostProduct x v = v + (2 * g x (u x) v) • u x := by
  change (ContinuousLinearMap.id ℝ (TangentSpace I x) +
    (2 : ℝ) • ((g x (u x)).smulRight (u x))) v = v + (2 * g x (u x) v) • u x
  simp [smul_smul]

theorem almostProduct_proj_apply (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.almostProduct.proj x v = v + g x (u x) v • u x := by
  rw [AlmostProductStructure.proj_apply, u.almostProduct_apply]
  module

theorem almostProduct_perpProj_apply (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.almostProduct.perpProj x v = (-g x (u x) v) • u x := by
  rw [AlmostProductStructure.perpProj_apply, u.almostProduct_apply]
  module

theorem almostProduct_inducedMetric_apply (u : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    u.almostProduct.inducedMetric x v w = g x v w + g x (u x) v * g x (u x) w := by
  rw [AlmostProductStructure.inducedMetric_apply, u.almostProduct_proj_apply,
    u.almostProduct_proj_apply]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, u.apply_norm_sq x,
    g.apply_comm x v (u x)]
  ring

/-- The orthogonal spatial `(n - 1)`-distribution `D = u^⊥` associated to an observer `u`. -/
def spatialDist (u : ObserverField g) (x : M) : Submodule ℝ (TangentSpace I x) :=
  u.almostProduct.posDist x

/-- The `1`-dimensional timelike distribution `D^⊥ = span{u}` associated to an observer `u`. -/
def timelikeDist (u : ObserverField g) (x : M) : Submodule ℝ (TangentSpace I x) :=
  u.almostProduct.negDist x

theorem spatialDist_def (u : ObserverField g) (x : M) :
    u.spatialDist x = u.almostProduct.posDist x := by rfl

theorem timelikeDist_def (u : ObserverField g) (x : M) :
    u.timelikeDist x = u.almostProduct.negDist x := by rfl

theorem mem_spatialDist_iff (u : ObserverField g) {x : M} {v : TangentSpace I x} :
    v ∈ u.spatialDist x ↔ g x (u x) v = 0 := by
  rw [spatialDist_def, u.almostProduct.mem_posDist_iff_perpProj_eq_zero,
    u.almostProduct_perpProj_apply, smul_eq_zero, neg_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (u.apply_ne_zero x), Or.inl⟩

theorem mem_timelikeDist_iff (u : ObserverField g) {x : M} {v : TangentSpace I x} :
    v ∈ u.timelikeDist x ↔ ∃ c : ℝ, v = c • u x := by
  rw [timelikeDist_def, u.almostProduct.mem_negDist_iff_perpProj, u.almostProduct_perpProj_apply]
  constructor
  · intro hv; exact ⟨-g x (u x) v, hv.symm⟩
  · rintro ⟨c, rfl⟩
    simp [u.apply_norm_sq x]

theorem self_mem_timelikeDist (u : ObserverField g) (x : M) : u x ∈ u.timelikeDist x :=
  (u.mem_timelikeDist_iff).mpr ⟨1, (one_smul ℝ _).symm⟩

theorem timelikeDist_eq_span (u : ObserverField g) (x : M) :
    u.timelikeDist x = Submodule.span ℝ {u x} := by
  ext v
  rw [u.mem_timelikeDist_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

theorem finrank_timelikeDist (u : ObserverField g) (x : M) :
    Module.finrank ℝ (u.timelikeDist x) = 1 := by
  rw [u.timelikeDist_eq_span x]
  exact finrank_span_singleton (u.apply_ne_zero x)

/-- Direct-sum decomposition `T_x M = D_x ⊕ D_x^⊥` of the tangent space at `x`. -/
theorem isCompl_spatialDist_timelikeDist (u : ObserverField g) (x : M) :
    IsCompl (u.spatialDist x) (u.timelikeDist x) :=
  u.almostProduct.isCompl_posDist_negDist x

theorem one_le_finrank [FiniteDimensional ℝ E] (u : ObserverField g) (x : M) :
    1 ≤ Module.finrank ℝ E := by
  have hle : Module.finrank ℝ (u.timelikeDist x) ≤ Module.finrank ℝ (TangentSpace I x) :=
    Submodule.finrank_le (u.timelikeDist x)
  rw [u.finrank_timelikeDist x] at hle
  exact hle

theorem finrank_spatialDist [FiniteDimensional ℝ E] (u : ObserverField g) (x : M) :
    Module.finrank ℝ (u.spatialDist x) = Module.finrank ℝ E - 1 := by
  have hsum : Module.finrank ℝ (u.spatialDist x) + Module.finrank ℝ (u.timelikeDist x) =
      Module.finrank ℝ (TangentSpace I x) :=
    Submodule.finrank_add_eq_of_isCompl (u.isCompl_spatialDist_timelikeDist x)
  rw [u.finrank_timelikeDist x] at hsum
  change Module.finrank ℝ (u.spatialDist x) + 1 = Module.finrank ℝ E at hsum
  omega

/-! ### 3. Kinematic Characteristics (Definition 2.1) and Decomposition `\eqref{eq:decom_Du}` -/

/-- The spatial metric / projector tensor `h_{μν} = g_{μν} + u_μ u_ν`. -/
def spatialProj (u : ObserverField g) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  u.almostProduct.inducedMetric x

theorem spatialProj_eq_inducedMetric (u : ObserverField g) (x : M) :
    u.spatialProj x = u.almostProduct.inducedMetric x := by rfl

theorem spatialProj_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.spatialProj x v w = g x v w + g x (u x) v * g x (u x) w :=
  u.almostProduct_inducedMetric_apply x v w

theorem spatialProj_comm (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.spatialProj x v w = u.spatialProj x w v :=
  u.almostProduct.inducedMetric_comm x v w

@[simp]
theorem spatialProj_apply_self_left (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.spatialProj x (u x) v = 0 := by
  rw [u.spatialProj_apply, u.apply_norm_sq x]
  ring

@[simp]
theorem spatialProj_apply_self_right (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.spatialProj x v (u x) = 0 := by
  rw [u.spatialProj_comm, u.spatialProj_apply_self_left]

theorem metricTrace_spatialProj [FiniteDimensional ℝ E] (u : ObserverField g) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (u.spatialProj x) =
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
  rw [u.spatialProj_eq_inducedMetric, u.almostProduct.metricTrace_inducedMetric x,
    ← u.spatialDist_def, u.finrank_spatialDist x]

section Kinematics

variable [FiniteDimensional ℝ E]

/-- Differentiation of `g(u, u) = -1` gives `g(∇_v u, u) = 0`. -/
@[simp]
theorem metric_covDeriv_self (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    g x (g.leviCivitaConnection u x v) (u x) = 0 := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have h := hmc.mvfderiv_eq (u.mdifferentiableAt x) (u.mdifferentiableAt x) v
  have hconst : (fun y ↦ g y (u y) (u y)) = fun _ ↦ (-1 : ℝ) := funext u.apply_norm_sq
  rw [hconst, mvfderiv_const, zero_apply,
    g.apply_comm x (u x) (g.leviCivitaConnection u x v)] at h
  linarith

/-- Differentiation of `g(u, u) = -1` gives `g(u, ∇_v u) = 0`. -/
@[simp]
theorem metric_self_covDeriv (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    g x (u x) (g.leviCivitaConnection u x v) = 0 := by
  rw [g.apply_comm, u.metric_covDeriv_self]

/-- The **acceleration vector** `\dot{u}^μ = u^ρ ∇_ρ u^μ`. -/
def accel (u : ObserverField g) (x : M) : TangentSpace I x :=
  g.leviCivitaConnection u x (u x)

theorem accel_def (u : ObserverField g) (x : M) :
    u.accel x = g.leviCivitaConnection u x (u x) := by rfl

@[simp]
theorem metric_accel_self (u : ObserverField g) (x : M) : g x (u x) (u.accel x) = 0 :=
  u.metric_self_covDeriv x (u x)

@[simp]
theorem metric_self_accel (u : ObserverField g) (x : M) : g x (u.accel x) (u x) = 0 :=
  u.metric_covDeriv_self x (u x)

theorem accel_mem_spatialDist (u : ObserverField g) (x : M) : u.accel x ∈ u.spatialDist x :=
  (u.mem_spatialDist_iff).mpr (u.metric_accel_self x)

/-- On a Lorentzian manifold, any nonzero acceleration vector is spacelike. -/
theorem isSpacelikeVector_accel_of_ne_zero {n : ℕ} (hg : IsLorentzianMetric n g)
    (u : ObserverField g) {x : M} (ha : u.accel x ≠ 0) :
    IsSpacelikeVector g x (u.accel x) :=
  (isSpacelikeVector_iff g x (u.accel x)).mpr <|
    hg.pos_of_ortho_timelike ((isTimelikeVector_iff g x (u x)).mp (u.isTimelikeVector x))
      (u.metric_accel_self x) ha

/-- The **expansion scalar** `\Theta = ∇_ρ u^ρ`. -/
def expansion (u : ObserverField g) (x : M) : ℝ :=
  divVec g.leviCivitaConnection u x

theorem expansion_def (u : ObserverField g) (x : M) :
    u.expansion x = divVec g.leviCivitaConnection u x := by rfl

/-- Fundamental projection identity:
`g(∇_{Π w} u, Π v) = g(∇_w u, v) + g(\dot{u}, v) g(u, w)`. -/
theorem metric_covDeriv_proj_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    g x (g.leviCivitaConnection u x (u.almostProduct.proj x w)) (u.almostProduct.proj x v) =
      g x (g.leviCivitaConnection u x w) v + g x (u.accel x) v * g x (u x) w := by
  simp only [u.almostProduct_proj_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    u.metric_covDeriv_self, accel_def]
  ring

/-- The **vorticity tensor** `ω_{μν} = ∇_{[ν} u_{μ]} + \dot{u}_{[μ} u_{ν]}`. -/
def vorticity (u : ObserverField g) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection u x w) v -
      g x (g.leviCivitaConnection u x v) w +
      g x (u.accel x) v * g x (u x) w - g x (u.accel x) w * g x (u x) v))
    (fun v₁ v₂ w ↦ by simp only [map_add, add_apply]; ring)
    (fun c v w ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun v w₁ w₂ ↦ by simp only [map_add, add_apply]; ring)
    (fun c v w ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)

theorem vorticity_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.vorticity x v w = (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection u x w) v -
      g x (g.leviCivitaConnection u x v) w +
      g x (u.accel x) v * g x (u x) w - g x (u.accel x) w * g x (u x) v) := by rfl

theorem vorticity_apply_proj (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.vorticity x v w = (2⁻¹ : ℝ) *
      (g x (g.leviCivitaConnection u x (u.almostProduct.proj x w)) (u.almostProduct.proj x v) -
        g x (g.leviCivitaConnection u x (u.almostProduct.proj x v))
          (u.almostProduct.proj x w)) := by
  rw [u.vorticity_apply, u.metric_covDeriv_proj_apply x v w, u.metric_covDeriv_proj_apply x w v]
  ring

theorem vorticity_antisymm (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.vorticity x v w = -u.vorticity x w v := by
  rw [u.vorticity_apply, u.vorticity_apply]
  ring

@[simp]
theorem vorticity_apply_self_left (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.vorticity x (u x) v = 0 := by
  rw [u.vorticity_apply, u.metric_covDeriv_self, u.metric_self_accel, u.apply_norm_sq, accel_def]
  ring

@[simp]
theorem vorticity_apply_self_right (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.vorticity x v (u x) = 0 := by
  rw [u.vorticity_antisymm, u.vorticity_apply_self_left, neg_zero]

/-- The **extrinsic curvature / expansion tensor** `K_{μν} = ∇_{(ν} u_{μ)} + \dot{u}_{(μ} u_{ν)}`
(the symmetric part of the spatially projected covariant derivative). -/
def extrinsicCurv (u : ObserverField g) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection u x w) v +
      g x (g.leviCivitaConnection u x v) w +
      g x (u.accel x) v * g x (u x) w + g x (u.accel x) w * g x (u x) v))
    (fun v₁ v₂ w ↦ by simp only [map_add, add_apply]; ring)
    (fun c v w ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun v w₁ w₂ ↦ by simp only [map_add, add_apply]; ring)
    (fun c v w ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)

theorem extrinsicCurv_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.extrinsicCurv x v w = (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection u x w) v +
      g x (g.leviCivitaConnection u x v) w +
      g x (u.accel x) v * g x (u x) w + g x (u.accel x) w * g x (u x) v) := by rfl

theorem extrinsicCurv_apply_proj (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.extrinsicCurv x v w = (2⁻¹ : ℝ) *
      (g x (g.leviCivitaConnection u x (u.almostProduct.proj x w)) (u.almostProduct.proj x v) +
        g x (g.leviCivitaConnection u x (u.almostProduct.proj x v))
          (u.almostProduct.proj x w)) := by
  rw [u.extrinsicCurv_apply, u.metric_covDeriv_proj_apply x v w, u.metric_covDeriv_proj_apply x w v]
  ring

theorem extrinsicCurv_symm (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.extrinsicCurv x v w = u.extrinsicCurv x w v := by
  rw [u.extrinsicCurv_apply, u.extrinsicCurv_apply]
  ring

@[simp]
theorem extrinsicCurv_apply_self_left (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.extrinsicCurv x (u x) v = 0 := by
  rw [u.extrinsicCurv_apply, u.metric_covDeriv_self, u.metric_self_accel, u.apply_norm_sq,
    accel_def]
  ring

@[simp]
theorem extrinsicCurv_apply_self_right (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.extrinsicCurv x v (u x) = 0 := by
  rw [u.extrinsicCurv_symm, u.extrinsicCurv_apply_self_left]

/-- The metric trace of `K_{μν}` equals the expansion scalar `\Theta`. -/
theorem metricTrace_extrinsicCurv (u : ObserverField g) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (u.extrinsicCurv x) = u.expansion x := by
  have hK : u.extrinsicCurv x =
      (2⁻¹ : ℝ) • ((g x).toBilinForm.compRight (g.leviCivitaConnection u x).toLinearMap +
        (g x).toBilinForm.compLeft (g.leviCivitaConnection u x).toLinearMap +
        (g x (u.accel x)).toLinearMap.smulRight (g x (u x)).toLinearMap +
        (g x (u x)).toLinearMap.smulRight (g x (u.accel x)).toLinearMap) := by
    ext v w
    simp only [u.extrinsicCurv_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.BilinForm.compRight_apply, LinearMap.BilinForm.compLeft_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    rw [g.apply_comm x v (g.leviCivitaConnection u x w)]
    ring
  rw [hK, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_compRight (g.symm x), LinearMap.BilinForm.metricTrace_compLeft,
    LinearMap.BilinForm.metricTrace_smulRight, LinearMap.BilinForm.metricTrace_smulRight]
  have hsharp_u : (g x).toBilinForm.metricSharp (g.nondegenerate x) (g x (u x)).toLinearMap =
      u x := by
    rw [eq_comm, LinearMap.BilinForm.eq_metricSharp_iff]
    intro w; rfl
  have hsharp_a : (g x).toBilinForm.metricSharp (g.nondegenerate x) (g x (u.accel x)).toLinearMap =
      u.accel x := by
    rw [eq_comm, LinearMap.BilinForm.eq_metricSharp_iff]
    intro w; rfl
  rw [hsharp_u, hsharp_a, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    u.metric_self_accel x, u.metric_accel_self x, expansion_def, divVec_def]
  ring

/-- The **shear tensor** `σ_{μν} = ∇_{(ν} u_{μ)} + \dot{u}_{(μ} u_{ν)} - (n - 1)⁻¹ Θ h_{μν}`. -/
def shear (u : ObserverField g) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  u.extrinsicCurv x -
    (((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x) • u.spatialProj x

theorem shear_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.shear x v w =
      (2⁻¹ : ℝ) * (g x (g.leviCivitaConnection u x w) v +
        g x (g.leviCivitaConnection u x v) w +
        g x (u.accel x) v * g x (u x) w + g x (u.accel x) w * g x (u x) v) -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * u.spatialProj x v w := by
  simp [shear, extrinsicCurv_apply, mul_assoc]

theorem extrinsicCurv_eq_shear_add (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.extrinsicCurv x v w = u.shear x v w +
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * u.spatialProj x v w := by
  rw [u.shear_apply, u.extrinsicCurv_apply]
  ring

theorem shear_apply_proj (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.shear x v w = (2⁻¹ : ℝ) *
      (g x (g.leviCivitaConnection u x (u.almostProduct.proj x w)) (u.almostProduct.proj x v) +
        g x (g.leviCivitaConnection u x (u.almostProduct.proj x v)) (u.almostProduct.proj x w)) -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * u.spatialProj x v w := by
  rw [shear, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, u.extrinsicCurv_apply_proj]

theorem shear_symm (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.shear x v w = u.shear x w v := by
  rw [u.shear_apply, u.shear_apply, u.spatialProj_comm]
  ring

@[simp]
theorem shear_apply_self_left (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.shear x (u x) v = 0 := by
  simp [shear]

@[simp]
theorem shear_apply_self_right (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    u.shear x v (u x) = 0 := by
  simp [shear]

/-- The shear tensor is traceless with respect to `g`. -/
theorem metricTrace_shear (u : ObserverField g) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (u.shear x) = 0 := by
  by_cases h2 : 2 ≤ Module.finrank ℝ E
  · rw [shear, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
      u.metricTrace_extrinsicCurv x, u.metricTrace_spatialProj x]
    have hne : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
    ring
  · have h1 : Module.finrank ℝ E = 1 := le_antisymm (by omega) (u.one_le_finrank x)
    have hbot : u.spatialDist x = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [u.finrank_spatialDist x, h1])
    have hproj0 : ∀ v : TangentSpace I x, u.almostProduct.proj x v = 0 := fun v ↦ by
      have hmem : u.almostProduct.proj x v ∈ u.spatialDist x := u.almostProduct.proj_mem_posDist x v
      rwa [hbot, Submodule.mem_bot] at hmem
    have hK0 : u.extrinsicCurv x = 0 := by
      ext v w; rw [u.extrinsicCurv_apply_proj, hproj0 v, hproj0 w]; simp
    have hΘ0 : u.expansion x = 0 := by
      rw [← u.metricTrace_extrinsicCurv x, hK0, LinearMap.BilinForm.metricTrace_zero]
    have hσ0 : u.shear x = 0 := by rw [shear, hK0, hΘ0]; simp
    rw [hσ0, LinearMap.BilinForm.metricTrace_zero]

/-- The **vorticity scalar** `ω = √(ω_{μν} ω^{μν})`. -/
def vorticityScalar (u : ObserverField g) (x : M) : ℝ :=
  Real.sqrt (bilinNormSq g x (u.vorticity x))

/-- The **shear scalar** `σ = √(σ_{μν} σ^{μν})`. -/
def shearScalar (u : ObserverField g) (x : M) : ℝ :=
  Real.sqrt (bilinNormSq g x (u.shear x))

theorem vorticityScalar_def (u : ObserverField g) (x : M) :
    u.vorticityScalar x = Real.sqrt (bilinNormSq g x (u.vorticity x)) := by rfl

theorem shearScalar_def (u : ObserverField g) (x : M) :
    u.shearScalar x = Real.sqrt (bilinNormSq g x (u.shear x)) := by rfl

theorem vorticityScalar_nonneg (u : ObserverField g) (x : M) : 0 ≤ u.vorticityScalar x :=
  Real.sqrt_nonneg _

theorem shearScalar_nonneg (u : ObserverField g) (x : M) : 0 ≤ u.shearScalar x :=
  Real.sqrt_nonneg _

theorem vorticityScalar_eq_zero_of_vorticity_eq_zero (u : ObserverField g) {x : M}
    (h : u.vorticity x = 0) : u.vorticityScalar x = 0 := by
  rw [vorticityScalar_def, h, bilinNormSq_zero, Real.sqrt_zero]

theorem shearScalar_eq_zero_of_shear_eq_zero (u : ObserverField g) {x : M}
    (h : u.shear x = 0) : u.shearScalar x = 0 := by
  rw [shearScalar_def, h, bilinNormSq_zero, Real.sqrt_zero]

/-- **Kinematic decomposition** of `∇_ρ u_μ`:
`g(∇_w u, v) = ω(v, w) + σ(v, w) + (n - 1)⁻¹ Θ h(v, w) - g(\dot{u}, v) g(u, w)`. -/
theorem metric_covDeriv_eq_decomp (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    g x (g.leviCivitaConnection u x w) v =
      u.vorticity x v w + u.shear x v w +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ * u.expansion x * u.spatialProj x v w -
        g x (u.accel x) v * g x (u x) w := by
  rw [u.vorticity_apply, u.shear_apply]
  ring

/-- Expression for the acceleration covector in terms of the antisymmetrized covariant derivative:
`g(\dot{u}, v) = g(∇_u u, v) - g(∇_v u, u)`. -/
theorem metric_accel_eq_sub_covDeriv (u : ObserverField g) (x : M) (v : TangentSpace I x) :
    g x (u.accel x) v =
      g x (g.leviCivitaConnection u x (u x)) v - g x (g.leviCivitaConnection u x v) (u x) := by
  rw [accel_def, u.metric_covDeriv_self, sub_zero]

/-- If `∇_w u_v = ∇_v u_w` at `x` (e.g. `d(u♭) = 0`), then the acceleration vanishes at `x`. -/
theorem accel_eq_zero_of_covDeriv_symm (u : ObserverField g) {x : M}
    (h : ∀ v w, g x (g.leviCivitaConnection u x w) v = g x (g.leviCivitaConnection u x v) w) :
    u.accel x = 0 := by
  refine (g.nondegenerate x).1 (u.accel x) fun v ↦ ?_
  change g x (u.accel x) v = 0
  rw [accel_def, h v (u x), u.metric_covDeriv_self]

/-- If `∇_w u_v = ∇_v u_w` at `x`, then the vorticity vanishes at `x`. -/
theorem vorticity_eq_zero_of_covDeriv_symm (u : ObserverField g) {x : M}
    (h : ∀ v w, g x (g.leviCivitaConnection u x w) v = g x (g.leviCivitaConnection u x v) w) :
    u.vorticity x = 0 := by
  have ha : u.accel x = 0 := u.accel_eq_zero_of_covDeriv_symm h
  ext v w
  rw [u.vorticity_apply, h v w, ha]
  simp

/-- If `∇_w u_v = ∇_v u_w` at `x`, then both the acceleration and vorticity vanish at `x`. -/
theorem vorticity_eq_zero_of_antisym_covDeriv_eq_zero (u : ObserverField g) {x : M}
    (h : ∀ v w, g x (g.leviCivitaConnection u x w) v = g x (g.leviCivitaConnection u x v) w) :
    u.accel x = 0 ∧ u.vorticity x = 0 :=
  ⟨u.accel_eq_zero_of_covDeriv_symm h, u.vorticity_eq_zero_of_covDeriv_symm h⟩

/-! ### 4. Link to Almost-Product Configuration Tensor and Theorems 2.2--2.3 -/

/-- The configuration tensor of `u.almostProduct` is `Q(v, w) = g(∇_{Π v} u, Π w) • u`. -/
theorem almostProduct_configTensor_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.almostProduct.configTensor x v w =
      (g x (g.leviCivitaConnection u x (u.almostProduct.proj x v))
        (u.almostProduct.proj x w)) • u x := by
  let sw := FiberBundle.extend E w
  have hsw : MDiffAt (T% sw) x := mdifferentiableAt_extend I E w
  have hsw_x : sw x = w := extend_apply_self ..
  let sv := FiberBundle.extend E v
  have hsv_x : sv x = v := extend_apply_self ..
  have hQ := u.almostProduct.configTensor_apply_eq_perpProj_cov (X := sv) (Y := sw) hsw
  rw [hsv_x, hsw_x, u.almostProduct_perpProj_apply] at hQ
  rw [hQ]
  congr 1
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hPsw : MDiffAt (T% (fun y ↦ u.almostProduct.proj y (sw y))) x :=
    u.almostProduct.mdifferentiableAt_proj hsw
  have hd := hmc.mvfderiv_eq (u.mdifferentiableAt x) hPsw (u.almostProduct.proj x v)
  have hzero : (fun y ↦ g y (u y) (u.almostProduct.proj y (sw y))) = fun _ ↦ (0 : ℝ) := by
    ext y
    exact (u.mem_spatialDist_iff).mp (u.almostProduct.proj_mem_posDist y (sw y))
  rw [hzero, mvfderiv_const, zero_apply, hsw_x] at hd
  linarith

/-- The antisymmetric configuration tensor `A` equals `(-ω) ⊗ u`. -/
theorem almostProduct_configAntisym_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.almostProduct.configAntisym x v w = (-u.vorticity x v w) • u x := by
  rw [AlmostProductStructure.configAntisym_apply, u.almostProduct_configTensor_apply,
    u.almostProduct_configTensor_apply, ← sub_smul, smul_smul, u.vorticity_apply_proj]
  congr 1
  ring

/-- The symmetric configuration tensor `S` equals `K ⊗ u`. -/
theorem almostProduct_configSym_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.almostProduct.configSym x v w = u.extrinsicCurv x v w • u x := by
  rw [AlmostProductStructure.configSym_apply, u.almostProduct_configTensor_apply,
    u.almostProduct_configTensor_apply, ← add_smul, smul_smul, u.extrinsicCurv_apply_proj]
  congr 1
  ring

/-- The mean curvature vector `T` of the spatial distribution equals `\Theta • u`. -/
theorem almostProduct_configMeanCurv (u : ObserverField g) (x : M) :
    u.almostProduct.configMeanCurv x = u.expansion x • u x := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [AlmostProductStructure.configMeanCurv_def,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _ b]
  simp_rw [u.almostProduct_configSym_apply]
  rw [← Finset.sum_smul, ← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _ b,
    u.metricTrace_extrinsicCurv x]

/-- The traceless symmetric configuration tensor `Ŝ` equals `σ ⊗ u`. -/
theorem almostProduct_configTracelessSym (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.almostProduct.configTracelessSym (Module.finrank ℝ E - 1) x v w = u.shear x v w • u x := by
  rw [AlmostProductStructure.configTracelessSym_apply, u.almostProduct_configSym_apply,
    u.almostProduct_configMeanCurv, ← u.spatialProj_eq_inducedMetric, smul_smul, ← sub_smul,
    u.extrinsicCurv_eq_shear_add x v w]
  congr 1
  ring

/-- The configuration tensor of the timelike `1`-distribution `D^⊥ = span{u}` is
`Q_⊥(v, w) = (g(u, v) g(u, w)) • \dot{u}`. -/
theorem timelike_configTensor_apply (u : ObserverField g) (x : M) (v w : TangentSpace I x) :
    u.almostProduct.neg.configTensor x v w = (g x (u x) v * g x (u x) w) • u.accel x := by
  let sw := FiberBundle.extend E w
  have hsw : MDiffAt (T% sw) x := mdifferentiableAt_extend I E w
  have hsw_x : sw x = w := extend_apply_self ..
  let sv := FiberBundle.extend E v
  have hsv_x : sv x = v := extend_apply_self ..
  have hQ := u.almostProduct.neg.configTensor_apply_eq_perpProj_cov (X := sv) (Y := sw) hsw
  rw [hsv_x, hsw_x, AlmostProductStructure.neg_perpProj, AlmostProductStructure.neg_proj] at hQ
  rw [hQ]
  let f : M → ℝ := fun y ↦ -g y (u y) (sw y)
  have hf_eq :
      (fun y ↦ u.almostProduct.neg.proj y (sw y)) = f • (u : Π y : M, TangentSpace I y) := by
    funext y
    rw [AlmostProductStructure.neg_proj, u.almostProduct_perpProj_apply]
    rfl
  have hg_diff : MDiffAt (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (g y)) x :=
    (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  have hguw : MDiffAt (fun y : M ↦ g y (u y) (sw y)) x :=
    ((mdifferentiableAt_totalSpace I _).mp
      (hg_diff.clm_bundle_apply₂ (u.mdifferentiableAt x) hsw)).2
  have hf : MDiffAt f x := hguw.neg
  have hproj_u : u.almostProduct.proj x (u x) = 0 := by
    rw [u.almostProduct_proj_apply, u.apply_norm_sq x, neg_one_smul, add_neg_cancel]
  rw [hf_eq,
    g.leviCivitaConnection.covariantDerivative_smul_section_apply hf (u.mdifferentiableAt x),
    u.almostProduct_perpProj_apply, map_add, map_smul, map_smul, map_smul, map_smul, hproj_u,
    smul_zero, add_zero, smul_smul, ← accel_def,
    (u.almostProduct.mem_posDist_iff_proj).mp (u.accel_mem_spatialDist x)]
  simp only [f, hsw_x, neg_mul_neg, mul_comm]

/-- The timelike `1`-distribution `span{u}` is always a foliation (`A_⊥ = 0`). -/
theorem timelikeDist_isDistFoliation (u : ObserverField g) :
    u.almostProduct.neg.IsDistFoliation := by
  rw [AlmostProductStructure.isDistFoliation_def]
  intro x
  ext v w
  rw [AlmostProductStructure.configAntisym_apply, u.timelike_configTensor_apply,
    u.timelike_configTensor_apply, mul_comm (g x (u x) w), sub_self, smul_zero]
  rfl

/-- The timelike `1`-distribution `span{u}` is always involutive
(`TauCeti.IsInvolutiveDistribution`). -/
theorem timelikeDist_isInvolutiveDistribution (u : ObserverField g) :
    IsInvolutiveDistribution I u.timelikeDist := by
  have h := (u.almostProduct.neg.isDistFoliation_iff_isInvolutiveDistribution).mp
    u.timelikeDist_isDistFoliation
  have hdist : u.almostProduct.neg.posDist = u.timelikeDist := funext fun x ↦
    u.almostProduct.neg_posDist x
  rwa [hdist] at h

/-- The timelike `1`-distribution is geodesic iff `\dot{u} = 0`. -/
theorem timelikeDist_isDistGeodesic_iff (u : ObserverField g) :
    u.almostProduct.neg.IsDistGeodesic ↔ ∀ x : M, u.accel x = 0 := by
  rw [AlmostProductStructure.isDistGeodesic_def]
  constructor
  · intro hgeo x
    have h := congrArg (fun T ↦ T (u x) (u x)) (hgeo x)
    simp only [AlmostProductStructure.configSym_apply, u.timelike_configTensor_apply,
      u.apply_norm_sq x, LinearMap.zero_apply] at h
    have h2 : (-1 * -1 : ℝ) = 1 := by norm_num
    rw [h2, one_smul, ← two_smul ℝ _, smul_smul] at h
    simpa using h
  · intro ha x
    ext v w
    simp [AlmostProductStructure.configSym_apply, u.timelike_configTensor_apply, ha x]

/-- The timelike `1`-distribution is a totally geodesic foliation if `\dot{u} = 0`. -/
theorem timelikeDist_totallyGeodesic_of_accel_eq_zero (u : ObserverField g)
    (ha : ∀ x : M, u.accel x = 0) :
    u.almostProduct.neg.IsDistFoliation ∧ u.almostProduct.neg.IsDistGeodesic :=
  ⟨u.timelikeDist_isDistFoliation, (u.timelikeDist_isDistGeodesic_iff).mpr ha⟩

/-- The timelike `1`-distribution is a totally geodesic foliation iff `\dot{u} = 0`. -/
theorem timelikeDist_totallyGeodesic_iff (u : ObserverField g) :
    (u.almostProduct.neg.IsDistFoliation ∧ u.almostProduct.neg.IsDistGeodesic) ↔
      ∀ x : M, u.accel x = 0 :=
  ⟨fun h ↦ (u.timelikeDist_isDistGeodesic_iff).mp h.2,
    u.timelikeDist_totallyGeodesic_of_accel_eq_zero⟩

/-- The spatial `(n - 1)`-distribution is minimal iff `\Theta = 0`. -/
theorem spatialDist_isDistMinimal_iff (u : ObserverField g) :
    u.almostProduct.IsDistMinimal ↔ ∀ x : M, u.expansion x = 0 := by
  rw [AlmostProductStructure.isDistMinimal_def]
  refine forall_congr' fun x ↦ ?_
  rw [u.almostProduct_configMeanCurv x, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (u.apply_ne_zero x), Or.inl⟩

/-- The spatial `(n - 1)`-distribution is umbilical iff `σ = 0`. -/
theorem spatialDist_isDistUmbilical_iff (u : ObserverField g) :
    u.almostProduct.IsDistUmbilical (Module.finrank ℝ E - 1) ↔ ∀ x : M, u.shear x = 0 := by
  rw [AlmostProductStructure.isDistUmbilical_def]
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h
    ext v w
    have h0 := congrArg (fun T ↦ T v w) h
    rw [u.almostProduct_configTracelessSym, LinearMap.zero_apply, LinearMap.zero_apply,
      smul_eq_zero] at h0
    exact h0.resolve_right (u.apply_ne_zero x)
  · intro h
    ext v w
    simp [u.almostProduct_configTracelessSym, h]

/-- The spatial `(n - 1)`-distribution is geodesic iff `σ = 0` and `\Theta = 0`. -/
theorem spatialDist_isDistGeodesic_iff (u : ObserverField g) :
    u.almostProduct.IsDistGeodesic ↔
      (∀ x : M, u.shear x = 0) ∧ (∀ x : M, u.expansion x = 0) := by
  rw [u.almostProduct.isDistGeodesic_iff_minimal_and_umbilical (Module.finrank ℝ E - 1),
    u.spatialDist_isDistMinimal_iff, u.spatialDist_isDistUmbilical_iff, and_comm]

/-- The spatial `(n - 1)`-distribution is a foliation (`A = 0`) iff `ω = 0`. -/
theorem spatialDist_isDistFoliation_iff (u : ObserverField g) :
    u.almostProduct.IsDistFoliation ↔ ∀ x : M, u.vorticity x = 0 := by
  rw [AlmostProductStructure.isDistFoliation_def]
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h
    ext v w
    have h0 := congrArg (fun T ↦ T v w) h
    rw [u.almostProduct_configAntisym_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      smul_eq_zero, neg_eq_zero] at h0
    exact h0.resolve_right (u.apply_ne_zero x)
  · intro h
    ext v w
    simp [u.almostProduct_configAntisym_apply, h]

/-- Frobenius involutivity: the spatial `(n - 1)`-distribution is involutive
(`TauCeti.IsInvolutiveDistribution`) iff `ω = 0`. -/
theorem spatialDist_isInvolutiveDistribution_iff (u : ObserverField g) :
    IsInvolutiveDistribution I u.spatialDist ↔ ∀ x : M, u.vorticity x = 0 := by
  rw [← u.spatialDist_isDistFoliation_iff]
  exact (u.almostProduct.isDistFoliation_iff_isInvolutiveDistribution).symm

/-- Totally geodesic foliation: the spatial distribution is a totally geodesic foliation iff
`ω = 0`, `σ = 0`, and `\Theta = 0`. -/
theorem spatialDist_totallyGeodesicFoliation_iff (u : ObserverField g) :
    (u.almostProduct.IsDistFoliation ∧ u.almostProduct.IsDistGeodesic) ↔
      (∀ x : M, u.vorticity x = 0) ∧ (∀ x : M, u.shear x = 0) ∧ (∀ x : M, u.expansion x = 0) :=
  and_congr u.spatialDist_isDistFoliation_iff u.spatialDist_isDistGeodesic_iff

/-- Minimal foliation: the spatial distribution is a minimal foliation iff `ω = 0` and
`\Theta = 0`. -/
theorem spatialDist_minimalFoliation_iff (u : ObserverField g) :
    (u.almostProduct.IsDistFoliation ∧ u.almostProduct.IsDistMinimal) ↔
      (∀ x : M, u.vorticity x = 0) ∧ (∀ x : M, u.expansion x = 0) :=
  and_congr u.spatialDist_isDistFoliation_iff u.spatialDist_isDistMinimal_iff

/-- Totally umbilical foliation: the spatial distribution is a totally umbilical foliation iff
`ω = 0` and `σ = 0`. -/
theorem spatialDist_totallyUmbilicalFoliation_iff (u : ObserverField g) :
    (u.almostProduct.IsDistFoliation ∧
      u.almostProduct.IsDistUmbilical (Module.finrank ℝ E - 1)) ↔
      (∀ x : M, u.vorticity x = 0) ∧ (∀ x : M, u.shear x = 0) :=
  and_congr u.spatialDist_isDistFoliation_iff u.spatialDist_isDistUmbilical_iff

end Kinematics

end ObserverField

end Papers.arxiv_2408_16513
