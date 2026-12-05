module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v1),
   https://arxiv.org/abs/2403.02862v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02862.KelvinChristoffel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Set.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# HDG Formulation, Mesh Skeleton, Broken Finite Element Spaces, and Weak Consistency

Section 3 of Ha Pham, Florian Faucher, and Hélène Barucq, *Numerical investigation of
stabilization in the Hybridizable Discontinuous Galerkin method for linear anisotropic elastic
equation* (`arXiv:2403.02862v1`), formalized under standard Lean axioms.

## Main declarations

- Continuous time-harmonic systems: `scalarGrad`, `symGrad_const_smul`,
  `IsDisplacementStressSystem`, `IsVelocityStressSystem`, `IsElastostaticSystem`,
  `IsStiffnessElastodynamicSystem`, `isDisplacementStress_iff_velocity`,
  `isDisplacementStress_zero_iff`, `isDisplacementStress_iff_stiffness`.
- Conforming 3D mesh skeleton, jumps, and strong problems: `FaceKind`, `realVecToComplex`,
  `MeshSkeleton`, `skeleton_face_partition`, `vecJump`, `tractionJump`, `tractionJump_of_neg`,
  `meshVecJump`, `meshTractionJump`, `meshTractionJump_eq_sub_mulVec`, `IsStrongLocalSolution`,
  `IsTransmissionConservative`, `IsStrongBoundarySolution`, `meshVecJump_eq_zero_of_strongLocal`.
- Broken polynomial spaces, numerical traction, integration by parts, and weak HDG consistency:
  `polySpace3`, `finrank_polySpace3`, `evalSpace3`, `localPolySpace`, `brokenDispSpace`,
  `brokenStressSpace`, `hybridTraceSpace`, `hybridTraceZeroDirichlet`, `numericalTraction`,
  `numericalTraction_of_eq`, `numericalTraction_add_eq_tractionJump_sub`,
  `integral_matDiv_add_matContract_eq_boundary`, `IsWeakLocalHDGSolution`,
  `IsWeakGlobalHDGSolution`, `weak_motion_numericalTraction_iff`, `weak_hdg_of_strong_solution`.
- Concrete 3D two-cube mesh with all 6 faces per cube and all four boundary kinds inhabited:
  `twoBoxMesh`.

## Source correspondence

- `sections/03-formulation.tex`: `\label{Formulation::sec}`,
  `\label{homDirc_cond}`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2403_02862
open Matrix Elasticity MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Elementwise

/-! ### 1. Continuous Time-Harmonic First-Order Elastodynamic Systems -/

/-- Spatial gradient $(\nabla g)_j = \partial_j g$ of a scalar field on $\mathbb{R}^3$. -/
noncomputable def scalarGrad {𝕜 : Type*} [RCLike 𝕜] (g : Space3 → 𝕜) (x : Space3) : Fin 3 → 𝕜 :=
  fun j ↦ fderiv ℝ g x (EuclideanSpace.single j 1)
theorem scalarGrad_def {𝕜 : Type*} [RCLike 𝕜] (g : Space3 → 𝕜) (x : Space3) :
    scalarGrad g x = fun j ↦ fderiv ℝ g x (EuclideanSpace.single j 1) := by rfl
@[simp, grind =] theorem scalarGrad_apply {𝕜 : Type*} [RCLike 𝕜] (g : Space3 → 𝕜) (x : Space3)
    (j : Fin 3) : scalarGrad g x j = fderiv ℝ g x (EuclideanSpace.single j 1) := by rfl
@[simp] theorem scalarGrad_const {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (x : Space3) :
    scalarGrad (fun _ ↦ c) x = 0 := by ext j; simp [scalarGrad_apply]

theorem scalarGrad_const_smul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (g : Space3 → 𝕜) (x : Space3) :
    scalarGrad (fun y ↦ c * g y) x = c • scalarGrad g x := by
  ext j; simp only [scalarGrad_apply, Pi.smul_apply, ← smul_eq_mul]
  exact DFunLike.congr_fun (congr_fun (fderiv_const_smul_field (𝕜 := ℝ) c (f := g)) x)
    (EuclideanSpace.single j 1)

theorem scalarGrad_sum {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι) (g : ι → Space3 → 𝕜) (x : Space3)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    scalarGrad (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, scalarGrad (g i) x := by
  ext j; simp only [scalarGrad_apply, Finset.sum_apply]
  rw [fderiv_fun_sum hg, FunLike.coe_sum, Finset.sum_apply]

theorem scalarGrad_star (g : Space3 → ℂ) (x : Space3) :
    scalarGrad (fun y ↦ star (g y)) x = star (scalarGrad g x) := by
  ext j; simp only [scalarGrad_apply, Pi.star_apply]
  exact DFunLike.congr_fun (Complex.conjCLE.comp_fderiv (f := g) (x := x)) _

theorem continuous_scalarGrad {𝕜 : Type*} [RCLike 𝕜] {g : Space3 → 𝕜} (hg : ContDiff ℝ 1 g) :
    Continuous (scalarGrad g) :=
  continuous_pi fun _ ↦ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem vecGrad_const_smul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (u : Space3 → Fin 3 → 𝕜)
    (x : Space3) : vecGrad (fun y ↦ c • u y) x = c • vecGrad u x := by
  ext i j; simp only [vecGrad_apply, Matrix.smul_apply, Pi.smul_apply]
  exact DFunLike.congr_fun (congr_fun (fderiv_const_smul_field (𝕜 := ℝ) c (f := fun y ↦ u y i)) x)
    (EuclideanSpace.single j 1)

/-- Homogeneity $\nabla^{\mathfrak{s}}(c \mathbf{u}) = c \nabla^{\mathfrak{s}}\mathbf{u}$. -/
theorem symGrad_const_smul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (u : Space3 → Fin 3 → 𝕜) (x : Space3) :
    symGrad (fun y ↦ c • u y) x = c • symGrad u x := by
  rw [symGrad_def, symGrad_def, vecGrad_const_smul, transpose_smul, ← smul_add, smul_comm]

section ContinuousSystems
variable (Ω : Set Space3) (ω : ℂ) (rho : Space3 → ℂ) (S C : Space3 → FourthOrderGen ℂ)
  (f u v : Space3 → Fin 3 → ℂ) (σ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)

/-- First-order time-harmonic displacement–stress elastodynamic system in compliance form. -/
def IsDisplacementStressSystem : Prop :=
  ∀ x ∈ Ω, -(ω ^ 2 * rho x) • u x - matDiv σ x = f x ∧ tensorAct (S x) (σ x) = symGrad u x
theorem isDisplacementStressSystem_def : IsDisplacementStressSystem Ω ω rho S f u σ =
    (∀ x ∈ Ω, -(ω ^ 2 * rho x) • u x - matDiv σ x = f x ∧ tensorAct (S x) (σ x) = symGrad u x) := by
  rfl

/-- First-order velocity–stress system ($\mathbf{v} = -\mathrm{i}\omega\mathbf{u}$). -/
def IsVelocityStressSystem : Prop :=
  ∀ x ∈ Ω, -(Complex.I * ω * rho x) • v x - matDiv σ x = f x ∧
    -(Complex.I * ω) • tensorAct (S x) (σ x) = symGrad v x
theorem isVelocityStressSystem_def : IsVelocityStressSystem Ω ω rho S f v σ =
    (∀ x ∈ Ω, -(Complex.I * ω * rho x) • v x - matDiv σ x = f x ∧
      -(Complex.I * ω) • tensorAct (S x) (σ x) = symGrad v x) := by rfl

/-- First-order elastostatic system ($\omega = 0$). -/
def IsElastostaticSystem : Prop :=
  ∀ x ∈ Ω, -matDiv σ x = f x ∧ tensorAct (S x) (σ x) = symGrad u x
theorem isElastostaticSystem_def : IsElastostaticSystem Ω S f u σ =
    (∀ x ∈ Ω, -matDiv σ x = f x ∧ tensorAct (S x) (σ x) = symGrad u x) := by rfl

/-- Stiffness-tensor form $\boldsymbol{\sigma} = \mathbf{C}\nabla^{\mathfrak{s}}\mathbf{u}$. -/
def IsStiffnessElastodynamicSystem : Prop :=
  ∀ x ∈ Ω, -(ω ^ 2 * rho x) • u x - matDiv σ x = f x ∧ σ x = tensorAct (C x) (symGrad u x)
theorem isStiffnessElastodynamicSystem_def : IsStiffnessElastodynamicSystem Ω ω rho C f u σ =
    (∀ x ∈ Ω, -(ω ^ 2 * rho x) • u x - matDiv σ x = f x ∧ σ x = tensorAct (C x) (symGrad u x)) := by
  rfl

/-- Equivalence with velocity–stress form under $\mathbf{v} = (-\mathrm{i}\omega)\mathbf{u}$. -/
theorem isDisplacementStress_iff_velocity {Ω : Set Space3} {ω : ℂ} (hω : ω ≠ 0) :
    IsDisplacementStressSystem Ω ω rho S f u σ ↔
      IsVelocityStressSystem Ω ω rho S f (fun x ↦ (-(Complex.I * ω)) • u x) σ := by
  have hc : -(Complex.I * ω) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hω)
  refine forall₂_congr fun x _ ↦ and_congr ?_ ?_
  · rw [smul_smul, show -(Complex.I * ω * rho x) * -(Complex.I * ω) = -(ω ^ 2 * rho x) by
      linear_combination rho x * ω ^ 2 * Complex.I_sq]
  · rw [symGrad_const_smul, neg_smul]; exact ⟨fun h ↦ by rw [h, neg_smul],
      fun h ↦ smul_right_injective _ hc (by simpa [neg_smul] using h)⟩

/-- Reduction of the displacement–stress system at $\omega = 0$ to elastostatics. -/
@[simp] theorem isDisplacementStress_zero_iff :
    IsDisplacementStressSystem Ω 0 rho S f u σ ↔ IsElastostaticSystem Ω S f u σ := by
  simp only [isDisplacementStressSystem_def, isElastostaticSystem_def, sq, zero_mul, neg_zero,
    zero_smul, zero_sub]

/-- Equivalence between compliance and stiffness systems under pointwise Hooke inversion. -/
theorem isDisplacementStress_iff_stiffness {Ω : Set Space3} (ω : ℂ) (rho : Space3 → ℂ)
    {C S : Space3 → FourthOrderGen ℂ} (hCS : ∀ x ∈ Ω, IsInverseHookePair (C x) (S x)) :
    ((∀ x ∈ Ω, (σ x).IsSymm) ∧ IsDisplacementStressSystem Ω ω rho S f u σ) ↔
      IsStiffnessElastodynamicSystem Ω ω rho C f u σ := by
  refine ⟨fun ⟨hσ, hsys⟩ x hx ↦ ?_, fun hsys ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · exact ⟨(hsys x hx).1, by
      rw [← (hsys x hx).2, ((isInverseHookePair_def _ _).mp (hCS x hx)).2.2.2 (σ x) (hσ x hx)]⟩
  · exact (hsys x hx).2 ▸ isSymm_tensorAct ((isInverseHookePair_def _ _).mp (hCS x hx)).1 _
  · exact ⟨(hsys x hx).1, by rw [(hsys x hx).2,
      ((isInverseHookePair_def _ _).mp (hCS x hx)).2.2.1 _ (isSymm_symGrad u x)]⟩
end ContinuousSystems

/-! ### 2. Conforming Mesh Skeleton, Jumps, and Strong Local / Boundary Problems -/

/-- Classification of mesh skeleton faces into interior, Neumann, Dirichlet, and Robin regions. -/
inductive FaceKind : Type | interior | neumann | dirichlet | robin deriving DecidableEq, Repr

/-- Real-to-complex embedding of spatial 3-vectors. -/
def realVecToComplex (ν : Fin 3 → ℝ) : Fin 3 → ℂ := fun i ↦ (ν i : ℂ)
theorem realVecToComplex_def (ν : Fin 3 → ℝ) : realVecToComplex ν = fun i ↦ (ν i : ℂ) := by rfl
@[simp, grind =] theorem realVecToComplex_apply (ν : Fin 3 → ℝ) (i : Fin 3) :
    realVecToComplex ν i = (ν i : ℂ) := by rfl
@[simp] theorem realVecToComplex_neg (ν : Fin 3 → ℝ) :
    realVecToComplex (-ν) = -realVecToComplex ν := by ext i; simp [realVecToComplex_apply]
theorem continuous_realVecToComplex : Continuous realVecToComplex :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)

/-- Conforming finite element mesh and face skeleton over $\mathbb{R}^3$ equipped with compact
elements and faces, boundary covering $\partial K^e = \bigcup_\ell \mathsf{F}^{(e,\ell)}$,
element Gauss–Green divergence law, and interior/boundary face incidence properties. -/
structure MeshSkeleton (Elem Face : Type*) where
  /-- Computational domain $\Omega_h$. -/ domain : Set Space3
  /-- Element subdomains $K^e$. -/ elemSet : Elem → Set Space3
  /-- Face subsets $\mathsf{F}^k$. -/ faceSet : Face → Set Space3
  /-- Compactness of each element $K^e$. -/ isCompact_elem : ∀ e, IsCompact (elemSet e)
  /-- Compactness of each face $\mathsf{F}^k$. -/ isCompact_face : ∀ f, IsCompact (faceSet f)
  /-- Element volume measure. -/ elemMeasure : Elem → Measure Space3
  /-- Face surface measure. -/ faceMeasure : Face → Measure Space3
  /-- Finite element volume $\mu_e(K^e) < \infty$. -/
  elemMeasure_lt_top : ∀ e, elemMeasure e (elemSet e) < ⊤
  /-- Finite face area $\sigma_k(\mathsf{F}^k) < \infty$. -/
  faceMeasure_lt_top : ∀ f, faceMeasure f (faceSet f) < ⊤
  /-- Covering $\Omega_h = \bigcup_e K^e$. -/ union_elemSet : (⋃ e, elemSet e) = domain
  /-- Non-overlapping interiors. -/ pairwiseDisjoint_interior :
    Pairwise fun e₁ e₂ ↦ Disjoint (interior (elemSet e₁)) (interior (elemSet e₂))
  /-- Face boundary/interior kind. -/ faceKind : Face → FaceKind
  /-- Number $\mathsf{n}_{\mathrm{face}}^e$ of local faces. -/ numLocalFaces : Elem → ℕ
  /-- Local-to-global face map. -/ localFace : (e : Elem) → Fin (numLocalFaces e) → Face
  /-- Distinctness of local faces. -/ localFace_injective : ∀ e, Function.Injective (localFace e)
  /-- Element boundary decomposition $\partial K^e = \bigcup_\ell \mathsf{F}^{(e,\ell)}$. -/
  frontier_elem : ∀ e, frontier (elemSet e) = ⋃ ℓ, faceSet (localFace e ℓ)
  /-- Outward normal $\boldsymbol{\nu}^{(e,\ell)}$ on local face $\ell$ of element $e$. -/
  outwardNormal : (e : Elem) → Fin (numLocalFaces e) → Space3 → Fin 3 → ℝ
  /-- Unit normal $|\boldsymbol{\nu}^{(e,\ell)}|^2 = 1$. -/
  outwardNormal_unit : ∀ e ℓ x, outwardNormal e ℓ x ⬝ᵥ outwardNormal e ℓ x = 1
  /-- Element Gauss–Green / Stokes divergence theorem on $K^e$. -/
  integral_div_elem : ∀ (e : Elem) (F : Space3 → Fin 3 → ℂ), ContDiff ℝ 1 F →
    (∫ x in elemSet e,
        (∑ j : Fin 3, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1)) ∂(elemMeasure e)) =
      ∑ ℓ, ∫ x in faceSet (localFace e ℓ),
        (F x ⬝ᵥ realVecToComplex (outwardNormal e ℓ x)) ∂(faceMeasure (localFace e ℓ))
  /-- Positive-side element $e^+$. -/ posElem : {f : Face // faceKind f = .interior} → Elem
  /-- Positive index. -/ posLocalIdx : (f : {f : Face // faceKind f = .interior}) →
    Fin (numLocalFaces (posElem f))
  /-- Negative-side element $e^-$. -/ negElem : {f : Face // faceKind f = .interior} → Elem
  /-- Negative index. -/ negLocalIdx : (f : {f : Face // faceKind f = .interior}) →
    Fin (numLocalFaces (negElem f))
  /-- Distinctness $e^+ \neq e^-$. -/ posElem_ne_negElem : ∀ f, posElem f ≠ negElem f
  /-- Positive incidence. -/ localFace_pos : ∀ f, localFace (posElem f) (posLocalIdx f) = f.1
  /-- Negative incidence. -/ localFace_neg : ∀ f, localFace (negElem f) (negLocalIdx f) = f.1
  /-- Exhaustiveness of the two element incidences of each interior face. -/
  interior_incidence_iff : ∀ (f : {f : Face // faceKind f = .interior}) (e : Elem)
    (ℓ : Fin (numLocalFaces e)), localFace e ℓ = f.1 ↔
      (⟨e, ℓ⟩ : Σ e', Fin (numLocalFaces e')) = ⟨posElem f, posLocalIdx f⟩ ∨
      (⟨e, ℓ⟩ : Σ e', Fin (numLocalFaces e')) = ⟨negElem f, negLocalIdx f⟩
  /-- Unique element-face incidence for every boundary face $\mathsf{F} \in \Sigma_\partial$. -/
  boundary_incidence_unique : ∀ f, faceKind f ≠ .interior →
    ∃! p : Σ e, Fin (numLocalFaces e), localFace p.1 p.2 = f
  /-- Opposite outward normals $\boldsymbol{\nu}^- = -\boldsymbol{\nu}^+$ across interior faces. -/
  outwardNormal_neg : ∀ f x,
    outwardNormal (negElem f) (negLocalIdx f) x = -outwardNormal (posElem f) (posLocalIdx f) x

section MeshBVP
variable {Elem Face : Type*} (M : MeshSkeleton Elem Face)

/-- Measurability of every compact element $K^e \subseteq \mathbb{R}^3$. -/
theorem MeshSkeleton.measurableSet_elem (e : Elem) : MeasurableSet (M.elemSet e) :=
  (M.isCompact_elem e).isClosed.measurableSet

/-- Measurability of every compact face $\mathsf{F}^k \subseteq \mathbb{R}^3$. -/
theorem MeshSkeleton.measurableSet_face (f : Face) : MeasurableSet (M.faceSet f) :=
  (M.isCompact_face f).isClosed.measurableSet

private theorem integrableOn_of_isCompact_lt_top {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {s : Set Space3} (hs : IsCompact s) {μ : Measure Space3}
    (hμ : μ s < ⊤) {g : Space3 → E} (hg : ContinuousOn g s) : IntegrableOn g s μ := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hg
  exact IntegrableOn.of_bound hμ (hg.aestronglyMeasurable hs.isClosed.measurableSet) C
    ((ae_restrict_mem hs.isClosed.measurableSet).mono fun x hx ↦ hC x hx)

/-- Continuous functions on compact element $K^e$ are integrable with respect to `elemMeasure`. -/
theorem MeshSkeleton.integrableOn_elem {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (e : Elem) {g : Space3 → E} (hg : ContinuousOn g (M.elemSet e)) :
    IntegrableOn g (M.elemSet e) (M.elemMeasure e) :=
  integrableOn_of_isCompact_lt_top (M.isCompact_elem e) (M.elemMeasure_lt_top e) hg

/-- Continuous functions on compact face $\mathsf{F}^k$ are integrable with respect to
`faceMeasure`. -/
theorem MeshSkeleton.integrableOn_face {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (f : Face) {g : Space3 → E} (hg : ContinuousOn g (M.faceSet f)) :
    IntegrableOn g (M.faceSet f) (M.faceMeasure f) :=
  integrableOn_of_isCompact_lt_top (M.isCompact_face f) (M.faceMeasure_lt_top f) hg

/-- Interior face set $\Sigma_{\mathrm{int}}$. -/
def intFaces : Set Face := {f | M.faceKind f = .interior}
/-- Boundary face set $\Sigma_\partial$. -/
def boundaryFaces : Set Face := {f | M.faceKind f ≠ .interior}
/-- Neumann boundary face set $\Sigma_{\mathrm{N}}$. -/
def neumannFaces : Set Face := {f | M.faceKind f = .neumann}
/-- Dirichlet boundary face set $\Sigma_{\mathrm{D}}$. -/
def dirichletFaces : Set Face := {f | M.faceKind f = .dirichlet}
/-- Robin / absorbing boundary face set $\Sigma_\infty$. -/
def robinFaces : Set Face := {f | M.faceKind f = .robin}

/-- Partition of $\Sigma_h$ into $\Sigma_{\mathrm{int}}$ and $\Sigma_\partial =
\Sigma_{\mathrm{N}} \cup \Sigma_{\mathrm{D}} \cup \Sigma_\infty$. -/
theorem skeleton_face_partition :
    intFaces M ∪ boundaryFaces M = Set.univ ∧ Disjoint (intFaces M) (boundaryFaces M) ∧
      boundaryFaces M = neumannFaces M ∪ dirichletFaces M ∪ robinFaces M ∧
      Disjoint (neumannFaces M) (dirichletFaces M) ∧ Disjoint (neumannFaces M) (robinFaces M) ∧
      Disjoint (dirichletFaces M) (robinFaces M) := by
  refine ⟨by ext f; simp [intFaces, boundaryFaces]; tauto,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1, ?_, ?_, ?_, ?_⟩
  · ext f; simp only [boundaryFaces, neumannFaces, dirichletFaces, robinFaces, Set.mem_union]
    change M.faceKind f ≠ .interior ↔
      (M.faceKind f = .neumann ∨ M.faceKind f = .dirichlet) ∨ M.faceKind f = .robin
    cases M.faceKind f <;> simp
  all_goals rw [Set.disjoint_left]; intro f h1 h2; change M.faceKind f = _ at h1 h2; cases h1 ▸ h2

/-- Vector jump $\llbracket \mathbf{v} \rrbracket = \mathbf{v}^+ - \mathbf{v}^-$. -/
def vecJump {R : Type*} [Sub R] (vPos vNeg : Fin 3 → R) : Fin 3 → R := vPos - vNeg
theorem vecJump_def {R : Type*} [Sub R] (vPos vNeg : Fin 3 → R) :
    vecJump vPos vNeg = vPos - vNeg := by rfl

/-- Normal-traction jump $\llbracket \boldsymbol{\chi}\boldsymbol{\nu} \rrbracket$. -/
def tractionJump {R : Type*} [CommSemiring R] (χPos χNeg : Matrix (Fin 3) (Fin 3) R)
    (νPos νNeg : Fin 3 → R) : Fin 3 → R := χPos *ᵥ νPos + χNeg *ᵥ νNeg
theorem tractionJump_def {R : Type*} [CommSemiring R] (χPos χNeg : Matrix (Fin 3) (Fin 3) R)
    (νPos νNeg : Fin 3 → R) : tractionJump χPos χNeg νPos νNeg = χPos *ᵥ νPos + χNeg *ᵥ νNeg := by
  rfl

/-- Traction jump identity for opposite normals. -/
theorem tractionJump_of_neg {R : Type*} [CommRing R] (χPos χNeg : Matrix (Fin 3) (Fin 3) R)
    {νPos νNeg : Fin 3 → R} (hν : νNeg = -νPos) :
    tractionJump χPos χNeg νPos νNeg = (χPos - χNeg) *ᵥ νPos := by
  rw [tractionJump_def, hν, mulVec_neg, sub_mulVec, sub_eq_add_neg]

/-- Mesh vector jump $\llbracket \mathbf{v} \rrbracket$ on an interior face of `M`. -/
def meshVecJump (v : Elem → Space3 → Fin 3 → ℂ) (f : {f : Face // M.faceKind f = .interior})
    (x : Space3) : Fin 3 → ℂ := vecJump (v (M.posElem f) x) (v (M.negElem f) x)
theorem meshVecJump_def (v : Elem → Space3 → Fin 3 → ℂ) (f : {f : Face // M.faceKind f = .interior})
    (x : Space3) : meshVecJump M v f x = vecJump (v (M.posElem f) x) (v (M.negElem f) x) := by rfl

/-- Mesh traction jump $\llbracket \boldsymbol{\chi}\boldsymbol{\nu} \rrbracket$ on `M`. -/
def meshTractionJump (χ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (f : {f : Face // M.faceKind f = .interior}) (x : Space3) : Fin 3 → ℂ :=
  tractionJump (χ (M.posElem f) x) (χ (M.negElem f) x)
    (realVecToComplex (M.outwardNormal (M.posElem f) (M.posLocalIdx f) x))
    (realVecToComplex (M.outwardNormal (M.negElem f) (M.negLocalIdx f) x))
theorem meshTractionJump_def (χ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (f : {f : Face // M.faceKind f = .interior}) (x : Space3) :
    meshTractionJump M χ f x = tractionJump (χ (M.posElem f) x) (χ (M.negElem f) x)
      (realVecToComplex (M.outwardNormal (M.posElem f) (M.posLocalIdx f) x))
      (realVecToComplex (M.outwardNormal (M.negElem f) (M.negLocalIdx f) x)) := by rfl

/-- Interior traction jump identity on `M`. -/
theorem meshTractionJump_eq_sub_mulVec (χ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (f : {f : Face // M.faceKind f = .interior}) (x : Space3) :
    meshTractionJump M χ f x = (χ (M.posElem f) x - χ (M.negElem f) x) *ᵥ
      realVecToComplex (M.outwardNormal (M.posElem f) (M.posLocalIdx f) x) :=
  tractionJump_of_neg _ _ (by rw [M.outwardNormal_neg, realVecToComplex_neg])

section StrongForms
variable (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ)
  (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (f gD : Space3 → Fin 3 → ℂ)
  (u : Elem → Space3 → Fin 3 → ℂ) (σ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
  (lam : Face → Space3 → Fin 3 → ℂ)

/-- Strong local BVP on element $K^e$ with Dirichlet trace $\boldsymbol{\lambda}_{\mathbf{u}}$. -/
def IsStrongLocalSolution (e : Elem) : Prop :=
  (∀ x ∈ M.elemSet e, -(ω ^ 2 * rho x) • u e x - matDiv (σ e) x = f x ∧
    tensorAct (S x) (σ e x) = symGrad (u e) x) ∧
  ∀ ℓ, ∀ x ∈ M.faceSet (M.localFace e ℓ), u e x = lam (M.localFace e ℓ) x
theorem isStrongLocalSolution_def (e : Elem) :
    IsStrongLocalSolution M ω rho S f u σ lam e =
      ((∀ x ∈ M.elemSet e, -(ω ^ 2 * rho x) • u e x - matDiv (σ e) x = f x ∧
        tensorAct (S x) (σ e x) = symGrad (u e) x) ∧
      ∀ ℓ, ∀ x ∈ M.faceSet (M.localFace e ℓ), u e x = lam (M.localFace e ℓ) x) := by rfl

/-- Interior transmission condition on $\Sigma_{\mathrm{int}}$. -/
def IsTransmissionConservative : Prop :=
  ∀ f : {f : Face // M.faceKind f = .interior}, ∀ x ∈ M.faceSet f.1, meshTractionJump M σ f x = 0
theorem isTransmissionConservative_def : IsTransmissionConservative M σ =
    (∀ f : {f : Face // M.faceKind f = .interior}, ∀ x ∈ M.faceSet f.1,
      meshTractionJump M σ f x = 0) := by rfl

/-- Strong Dirichlet, Neumann, and Robin boundary conditions on $\Sigma_\partial$. -/
def IsStrongBoundarySolution : Prop :=
  (∀ f, M.faceKind f = .dirichlet → ∀ x ∈ M.faceSet f, lam f x = gD x) ∧
  (∀ e ℓ, M.faceKind (M.localFace e ℓ) = .neumann → ∀ x ∈ M.faceSet (M.localFace e ℓ),
    σ e x *ᵥ realVecToComplex (M.outwardNormal e ℓ x) = 0) ∧
  (∀ e ℓ, M.faceKind (M.localFace e ℓ) = .robin → ∀ x ∈ M.faceSet (M.localFace e ℓ),
    σ e x *ᵥ realVecToComplex (M.outwardNormal e ℓ x) =
      -(Complex.I * ω) • (Z x *ᵥ lam (M.localFace e ℓ) x))
theorem isStrongBoundarySolution_def : IsStrongBoundarySolution M ω Z gD σ lam =
    ((∀ f, M.faceKind f = .dirichlet → ∀ x ∈ M.faceSet f, lam f x = gD x) ∧
    (∀ e ℓ, M.faceKind (M.localFace e ℓ) = .neumann → ∀ x ∈ M.faceSet (M.localFace e ℓ),
      σ e x *ᵥ realVecToComplex (M.outwardNormal e ℓ x) = 0) ∧
    (∀ e ℓ, M.faceKind (M.localFace e ℓ) = .robin → ∀ x ∈ M.faceSet (M.localFace e ℓ),
      σ e x *ᵥ realVecToComplex (M.outwardNormal e ℓ x) =
        -(Complex.I * ω) • (Z x *ᵥ lam (M.localFace e ℓ) x))) := by rfl

variable {M ω rho S f u σ lam}

/-- Single-valued trace implies $\llbracket \mathbf{u} \rrbracket = 0$ on interior faces. -/
theorem meshVecJump_eq_zero_of_strongLocal (hloc : ∀ e, IsStrongLocalSolution M ω rho S f u σ lam e)
    (fInt : {f : Face // M.faceKind f = .interior}) {x : Space3} (hx : x ∈ M.faceSet fInt.1) :
    meshVecJump M u fInt x = 0 := by
  have hpos := (hloc (M.posElem fInt)).2 (M.posLocalIdx fInt) x (by rwa [M.localFace_pos])
  have hneg := (hloc (M.negElem fInt)).2 (M.negLocalIdx fInt) x (by rwa [M.localFace_neg])
  rw [meshVecJump_def, vecJump_def, hpos, hneg, M.localFace_pos, M.localFace_neg, sub_self]
end StrongForms
end MeshBVP

/-! ### 3. Broken Polynomial Spaces, Integration by Parts, and Weak HDG Consistency -/

/-- Space $\mathcal{P}^k$ of three-variable complex polynomials of total degree at most $k$. -/
noncomputable abbrev polySpace3 (k : ℕ) : Submodule ℂ (MvPolynomial (Fin 3) ℂ) :=
  MvPolynomial.restrictTotalDegree (Fin 3) ℂ k
@[simp, grind =] theorem mem_polySpace3_iff (k : ℕ) (p : MvPolynomial (Fin 3) ℂ) :
    p ∈ polySpace3 k ↔ p.totalDegree ≤ k := MvPolynomial.mem_restrictTotalDegree (Fin 3) k p

/-- Complex dimension $\dim_{\mathbb{C}} \mathcal{P}^k = \binom{k + 3}{3}$. -/
theorem finrank_polySpace3 (k : ℕ) : Module.finrank ℂ (polySpace3 k) = (k + 3).choose 3 := by
  simpa using TauCeti.finrank_restrictTotalDegree (Fin 3) ℂ k

/-- Evaluation of $p \in \mathbb{C}[x_0, x_1, x_2]$ at $x \in \mathbb{R}^3$. -/
noncomputable def evalSpace3 (p : MvPolynomial (Fin 3) ℂ) (x : Space3) : ℂ :=
  MvPolynomial.eval (fun i ↦ (x i : ℂ)) p
theorem evalSpace3_def (p : MvPolynomial (Fin 3) ℂ) (x : Space3) :
    evalSpace3 p x = MvPolynomial.eval (fun i ↦ (x i : ℂ)) p := by rfl

/-- Submodule $\mathcal{P}^k(D)$ of scalar functions agreeing on $D$ with `polySpace3 k`. -/
noncomputable def localPolySpace (D : Set Space3) (k : ℕ) : Submodule ℂ (Space3 → ℂ) where
  carrier := {g | ∃ p ∈ polySpace3 k, ∀ x ∈ D, g x = evalSpace3 p x}
  zero_mem' := ⟨0, (polySpace3 k).zero_mem, fun _ _ ↦ by simp [evalSpace3_def]⟩
  add_mem' := fun ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩ ↦ ⟨p₁ + p₂, (polySpace3 k).add_mem hp₁ hp₂,
    fun x hx ↦ by simp [evalSpace3_def, h₁ x hx, h₂ x hx]⟩
  smul_mem' := fun c _ ⟨p, hp, h⟩ ↦ ⟨c • p, (polySpace3 k).smul_mem c hp,
    fun x hx ↦ by simp [evalSpace3_def, h x hx]⟩
@[simp, grind =] theorem mem_localPolySpace_iff (D : Set Space3) (k : ℕ) (g : Space3 → ℂ) :
    g ∈ localPolySpace D k ↔ ∃ p ∈ polySpace3 k, ∀ x ∈ D, g x = evalSpace3 p x := by rfl

section WeakHDG
variable {Elem Face : Type*} (M : MeshSkeleton Elem Face)

/-- Broken vector displacement finite element space $U_h$ of degree $k$. -/
noncomputable def brokenDispSpace (k : ℕ) : Submodule ℂ (Elem → Space3 → Fin 3 → ℂ) where
  carrier := {u | ∀ e I, (fun x ↦ u e x I) ∈ localPolySpace (M.elemSet e) k}
  zero_mem' _ _ := (localPolySpace _ k).zero_mem
  add_mem' h₁ h₂ e I := (localPolySpace _ k).add_mem (h₁ e I) (h₂ e I)
  smul_mem' c _ h e I := (localPolySpace _ k).smul_mem c (h e I)
@[simp] theorem mem_brokenDispSpace_iff (k : ℕ) (u : Elem → Space3 → Fin 3 → ℂ) :
    u ∈ brokenDispSpace M k ↔ ∀ e I, (fun x ↦ u e x I) ∈ localPolySpace (M.elemSet e) k := by rfl

/-- Broken symmetric $3 \times 3$ matrix stress finite element space $V_h$ of degree $k$. -/
noncomputable def brokenStressSpace (k : ℕ) :
    Submodule ℂ (Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {v | ∀ e, (∀ x ∈ M.elemSet e, (v e x).IsSymm) ∧
    ∀ I J, (fun x ↦ v e x I J) ∈ localPolySpace (M.elemSet e) k}
  zero_mem' _ := ⟨fun _ _ ↦ isSymm_zero, fun _ _ ↦ (localPolySpace _ k).zero_mem⟩
  add_mem' h₁ h₂ e := ⟨fun x hx ↦ ((h₁ e).1 x hx).add ((h₂ e).1 x hx),
    fun I J ↦ (localPolySpace _ k).add_mem ((h₁ e).2 I J) ((h₂ e).2 I J)⟩
  smul_mem' c _ h e := ⟨fun x hx ↦ ((h e).1 x hx).smul c,
    fun I J ↦ (localPolySpace _ k).smul_mem c ((h e).2 I J)⟩
@[simp] theorem mem_brokenStressSpace_iff (k : ℕ) (v : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ) :
    v ∈ brokenStressSpace M k ↔ ∀ e, (∀ x ∈ M.elemSet e, (v e x).IsSymm) ∧
      ∀ I J, (fun x ↦ v e x I J) ∈ localPolySpace (M.elemSet e) k := by rfl

/-- Hybrid skeletal displacement trace finite element space $M_h$ of degree $k$. -/
noncomputable def hybridTraceSpace (k : ℕ) : Submodule ℂ (Face → Space3 → Fin 3 → ℂ) where
  carrier := {w | ∀ f I, (fun x ↦ w f x I) ∈ localPolySpace (M.faceSet f) k}
  zero_mem' _ _ := (localPolySpace _ k).zero_mem
  add_mem' h₁ h₂ f I := (localPolySpace _ k).add_mem (h₁ f I) (h₂ f I)
  smul_mem' c _ h f I := (localPolySpace _ k).smul_mem c (h f I)
@[simp] theorem mem_hybridTraceSpace_iff (k : ℕ) (w : Face → Space3 → Fin 3 → ℂ) :
    w ∈ hybridTraceSpace M k ↔ ∀ f I, (fun x ↦ w f x I) ∈ localPolySpace (M.faceSet f) k := by rfl

/-- Homogeneous-Dirichlet hybrid trace subspace $M_h^0 \subseteq M_h$. -/
noncomputable def hybridTraceZeroDirichlet (k : ℕ) : Submodule ℂ (Face → Space3 → Fin 3 → ℂ) where
  carrier := {w | w ∈ hybridTraceSpace M k ∧
    ∀ f, M.faceKind f = .dirichlet → ∀ x ∈ M.faceSet f, w f x = 0}
  zero_mem' := ⟨(hybridTraceSpace M k).zero_mem, fun _ _ _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨(hybridTraceSpace M k).add_mem h₁.1 h₂.1,
    fun f hf x hx ↦ by simp [h₁.2 f hf x hx, h₂.2 f hf x hx]⟩
  smul_mem' c _ h := ⟨(hybridTraceSpace M k).smul_mem c h.1,
    fun f hf x hx ↦ by simp [h.2 f hf x hx]⟩
@[simp] theorem mem_hybridTraceZeroDirichlet_iff (k : ℕ) (w : Face → Space3 → Fin 3 → ℂ) :
    w ∈ hybridTraceZeroDirichlet M k ↔ w ∈ hybridTraceSpace M k ∧
      ∀ f, M.faceKind f = .dirichlet → ∀ x ∈ M.faceSet f, w f x = 0 := by rfl

/-- Numerical traction trace $\widehat{\boldsymbol{\sigma}\boldsymbol{\nu}}$. -/
def numericalTraction {R : Type*} [CommRing R] (σ : Matrix (Fin 3) (Fin 3) R) (ν : Fin 3 → R)
    (τ : Matrix (Fin 3) (Fin 3) R) (u lam : Fin 3 → R) : Fin 3 → R := σ *ᵥ ν - τ *ᵥ (u - lam)
theorem numericalTraction_def {R : Type*} [CommRing R] (σ : Matrix (Fin 3) (Fin 3) R)
    (ν : Fin 3 → R) (τ : Matrix (Fin 3) (Fin 3) R) (u lam : Fin 3 → R) :
    numericalTraction σ ν τ u lam = σ *ᵥ ν - τ *ᵥ (u - lam) := by rfl

/-- Exact-trace consistency when $\mathbf{u} = \boldsymbol{\lambda}_{\mathbf{u}}$. -/
@[simp] theorem numericalTraction_of_eq {R : Type*} [CommRing R] (σ : Matrix (Fin 3) (Fin 3) R)
    (ν : Fin 3 → R) (τ : Matrix (Fin 3) (Fin 3) R) {u lam : Fin 3 → R} (h : u = lam) :
    numericalTraction σ ν τ u lam = σ *ᵥ ν := by
  rw [numericalTraction_def, h, sub_self, mulVec_zero, sub_zero]

/-- Sum of numerical tractions across an interior interface in terms of the exact traction jump. -/
theorem numericalTraction_add_eq_tractionJump_sub {R : Type*} [CommRing R]
    (σPos σNeg : Matrix (Fin 3) (Fin 3) R) (νPos νNeg : Fin 3 → R)
    (τPos τNeg : Matrix (Fin 3) (Fin 3) R) (uPos uNeg lam : Fin 3 → R) :
    numericalTraction σPos νPos τPos uPos lam + numericalTraction σNeg νNeg τNeg uNeg lam =
      tractionJump σPos σNeg νPos νNeg - (τPos *ᵥ (uPos - lam) + τNeg *ᵥ (uNeg - lam)) := by
  simp only [numericalTraction_def, tractionJump_def]; abel

/-- For symmetric $A$, $\mathbf{v} \cdot A \cdot \mathbf{w} = \mathbf{w} \cdot (A \mathbf{v})$. -/
theorem vecMatVec_symm_swap {R : Type*} [CommSemiring R] {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A.IsSymm) (v w : Fin 3 → R) : vecMatVec v A w = w ⬝ᵥ (A *ᵥ v) := by
  simp only [vecMatVec_eq_sum, dotProduct, mulVec, Fin.sum_univ_three]
  rw [hA.apply 1 0, hA.apply 2 0, hA.apply 2 1]; ring

private theorem matContract_symGrad_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsSymm)
    (u : Space3 → Fin 3 → ℂ) (x : Space3) :
    matContract A (symGrad u x) = matContract A (vecGrad u x) := by
  simp only [matContract_def, symGrad_def, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    smul_eq_mul, Fin.sum_univ_three]
  rw [hA.apply 1 0, hA.apply 2 0, hA.apply 2 1]; field_simp [two_ne_zero]; ring

private theorem cont_sum3 {X : Type*} [TopologicalSpace X] {g : Fin 3 → X → ℂ}
    (hg : ∀ i, Continuous (g i)) : Continuous fun x ↦ ∑ i, g i x := by
  simp only [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private theorem contDiff_matrix_entry {A : Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ContDiff ℝ 1 A) (i j : Fin 3) : ContDiff ℝ 1 (fun x ↦ A x i j) :=
  contDiff_pi.mp (contDiff_pi.mp hA i) j

private theorem contDiff_vec_entry {w : Space3 → Fin 3 → ℂ} (hw : ContDiff ℝ 1 w) (i : Fin 3) :
    ContDiff ℝ 1 (fun x ↦ w x i) := contDiff_pi.mp hw i

private theorem contDiff_map_star {Ψ : Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hΨ : ContDiff ℝ 1 Ψ) :
    ContDiff ℝ 1 (fun x ↦ (Ψ x).map star) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
    Complex.conjCLE.contDiff.comp (contDiff_matrix_entry hΨ i j)

private theorem continuous_matDiv {A : Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hA : ContDiff ℝ 1 A) :
    Continuous (matDiv A) := by
  refine continuous_pi fun i ↦ ?_
  simp_rw [matDiv_apply]
  exact cont_sum3 fun j ↦
    ((contDiff_matrix_entry hA i j).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_vecGrad {w : Space3 → Fin 3 → ℂ} (hw : ContDiff ℝ 1 w) :
    Continuous (vecGrad w) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [vecGrad_apply]
  exact ((contDiff_vec_entry hw i).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_vecMatVec {v w : Space3 → Fin 3 → ℂ}
    {A : Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hv : Continuous v) (hA : Continuous A)
    (hw : Continuous w) : Continuous fun x ↦ vecMatVec (v x) (A x) (w x) := by
  simp only [vecMatVec_eq_sum]
  exact cont_sum3 fun i ↦ cont_sum3 fun j ↦
    ((continuous_apply i |>.comp hv).mul
      (continuous_apply j |>.comp (continuous_apply i |>.comp hA))).mul
      (continuous_apply j |>.comp hw)

/-- Matrix–vector integration by parts on element $K^e$, proved directly from the element
divergence law `M.integral_div_elem` and the Leibniz rule `HasFDerivAt.mul`. -/
theorem integral_matDiv_add_matContract_eq_boundary (e : Elem)
    {A : Space3 → Matrix (Fin 3) (Fin 3) ℂ} {w : Space3 → Fin 3 → ℂ}
    (hA : ContDiff ℝ 1 A) (hw : ContDiff ℝ 1 w) :
    (∫ x in M.elemSet e, w x ⬝ᵥ matDiv A x ∂(M.elemMeasure e)) +
      (∫ x in M.elemSet e, matContract (A x) (vecGrad w x) ∂(M.elemMeasure e)) =
      ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (w x) (A x) (realVecToComplex (M.outwardNormal e ℓ x))
        ∂(M.faceMeasure (M.localFace e ℓ)) := by
  let F : Space3 → Fin 3 → ℂ := fun y j ↦ ∑ i : Fin 3, A y i j * w y i
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun j ↦
    ContDiff.sum fun i _ ↦ (contDiff_matrix_entry hA i j).mul (contDiff_vec_entry hw i)
  have hdiv : ∀ x, (∑ j : Fin 3, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1)) =
      w x ⬝ᵥ matDiv A x + matContract (A x) (vecGrad w x) := fun x ↦ by
    have hj : ∀ j : Fin 3, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) =
        ∑ i : Fin 3, (A x i j * fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1) +
          w x i * fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1)) := fun j ↦ by
      have hsum : HasFDerivAt (fun y ↦ F y j)
          (∑ i : Fin 3, ((A x i j) • fderiv ℝ (fun y ↦ w y i) x +
            (w x i) • fderiv ℝ (fun y ↦ A y i j) x)) x :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((contDiff_matrix_entry hA i j).differentiable one_ne_zero x).hasFDerivAt.mul
            ((contDiff_vec_entry hw i).differentiable one_ne_zero x).hasFDerivAt
      rw [hsum.fderiv]; simp
    simp only [hj, dotProduct, matDiv_apply, matContract_def, vecGrad_apply, Fin.sum_univ_three]
    ring
  have hint1 : IntegrableOn (fun x ↦ w x ⬝ᵥ matDiv A x) (M.elemSet e) (M.elemMeasure e) :=
    M.integrableOn_elem e ((hw.continuous.dotProduct (continuous_matDiv hA)).continuousOn)
  have hint2 : IntegrableOn (fun x ↦ matContract (A x) (vecGrad w x))
      (M.elemSet e) (M.elemMeasure e) :=
    M.integrableOn_elem e <| Continuous.continuousOn <| by
      simp only [matContract_def]
      exact cont_sum3 fun i ↦ cont_sum3 fun j ↦
        ((contDiff_matrix_entry hA i j).continuous).mul
          (continuous_apply j |>.comp (continuous_apply i |>.comp (continuous_vecGrad hw)))
  rw [← integral_add hint1 hint2]; simp_rw [← hdiv, M.integral_div_elem e F hF]
  refine Finset.sum_congr rfl fun ℓ _ ↦
    setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ ?_
  simp only [F, dotProduct, vecMatVec_eq_sum, Fin.sum_univ_three]; ring

section WeakEquations
variable (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ)
  (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (f gD : Space3 → Fin 3 → ℂ)
  (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
  (u : Elem → Space3 → Fin 3 → ℂ) (σ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
  (lam ξ : Face → Space3 → Fin 3 → ℂ)

/-- Weak local HDG variational equations on element $K^e$ against $(\boldsymbol{\phi}, \Psi)$. -/
def IsWeakLocalHDGSolution (e : Elem) (φ : Space3 → Fin 3 → ℂ)
    (Ψ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (-(ω ^ 2) * ∫ x in M.elemSet e, rho x * (u e x ⬝ᵥ star (φ x)) ∂(M.elemMeasure e) -
      ∫ x in M.elemSet e, matDiv (σ e) x ⬝ᵥ star (φ x) ∂(M.elemMeasure e) +
      ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (star (φ x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x)
        ∂(M.faceMeasure (M.localFace e ℓ)) =
    ∫ x in M.elemSet e, f x ⬝ᵥ star (φ x) ∂(M.elemMeasure e)) ∧
  (∫ x in M.elemSet e, tensorBilin (σ e x) (S x) ((Ψ x).map star) ∂(M.elemMeasure e) =
    -(∫ x in M.elemSet e, u e x ⬝ᵥ matDiv (fun y ↦ (Ψ y).map star) x ∂(M.elemMeasure e)) +
      ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) ((Ψ x).map star)
          (lam (M.localFace e ℓ) x) ∂(M.faceMeasure (M.localFace e ℓ)))

theorem isWeakLocalHDGSolution_def (e : Elem) (φ : Space3 → Fin 3 → ℂ)
    (Ψ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) :
    IsWeakLocalHDGSolution M ω rho S f τ u σ lam e φ Ψ =
      ((-(ω ^ 2) * ∫ x in M.elemSet e, rho x * (u e x ⬝ᵥ star (φ x)) ∂(M.elemMeasure e) -
          ∫ x in M.elemSet e, matDiv (σ e) x ⬝ᵥ star (φ x) ∂(M.elemMeasure e) +
          ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
            vecMatVec (star (φ x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x)
            ∂(M.faceMeasure (M.localFace e ℓ)) =
        ∫ x in M.elemSet e, f x ⬝ᵥ star (φ x) ∂(M.elemMeasure e)) ∧
      (∫ x in M.elemSet e, tensorBilin (σ e x) (S x) ((Ψ x).map star) ∂(M.elemMeasure e) =
        -(∫ x in M.elemSet e, u e x ⬝ᵥ matDiv (fun y ↦ (Ψ y).map star) x ∂(M.elemMeasure e)) +
          ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
            vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) ((Ψ x).map star)
              (lam (M.localFace e ℓ) x) ∂(M.faceMeasure (M.localFace e ℓ)))) := by rfl

/-- Local element-face contribution to the weak transmission and Neumann equation
`\label{intface_neu_HDGprob}`. -/
noncomputable def intNeuFaceTerm (e : Elem) (ℓ : Fin (M.numLocalFaces e)) : ℂ :=
  if M.faceKind (M.localFace e ℓ) = .interior ∨ M.faceKind (M.localFace e ℓ) = .neumann then
    ∫ x in M.faceSet (M.localFace e ℓ),
      (vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (σ e x) (star (ξ (M.localFace e ℓ) x)) -
        vecMatVec (star (ξ (M.localFace e ℓ) x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x))
      ∂(M.faceMeasure (M.localFace e ℓ)) else 0

theorem intNeuFaceTerm_def (e : Elem) (ℓ : Fin (M.numLocalFaces e)) :
    intNeuFaceTerm M τ u σ lam ξ e ℓ =
      if M.faceKind (M.localFace e ℓ) = .interior ∨ M.faceKind (M.localFace e ℓ) = .neumann then
        ∫ x in M.faceSet (M.localFace e ℓ),
          (vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (σ e x)
              (star (ξ (M.localFace e ℓ) x)) -
            vecMatVec (star (ξ (M.localFace e ℓ) x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x))
          ∂(M.faceMeasure (M.localFace e ℓ)) else 0 := by rfl

/-- Weak global HDG transmission, Neumann, Robin, and Dirichlet variational equations. -/
def IsWeakGlobalHDGSolution [Fintype Elem] : Prop :=
  (∑ e, ∑ ℓ, intNeuFaceTerm M τ u σ lam ξ e ℓ) = 0 ∧
  (∑ e, ∑ ℓ, if M.faceKind (M.localFace e ℓ) = .robin then ∫ x in M.faceSet (M.localFace e ℓ),
      (vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (σ e x) (star (ξ (M.localFace e ℓ) x)) -
        vecMatVec (star (ξ (M.localFace e ℓ) x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x) +
        (Complex.I * ω) * vecMatVec (star (ξ (M.localFace e ℓ) x)) (Z x)
          (lam (M.localFace e ℓ) x)) ∂(M.faceMeasure (M.localFace e ℓ)) else 0) = 0 ∧
  (∑ e, ∑ ℓ, if M.faceKind (M.localFace e ℓ) = .dirichlet then ∫ x in M.faceSet (M.localFace e ℓ),
      (lam (M.localFace e ℓ) x - gD x) ⬝ᵥ star (ξ (M.localFace e ℓ) x)
      ∂(M.faceMeasure (M.localFace e ℓ)) else 0) = 0

theorem isWeakGlobalHDGSolution_def [Fintype Elem] :
    IsWeakGlobalHDGSolution M ω Z gD τ u σ lam ξ =
      ((∑ e, ∑ ℓ, intNeuFaceTerm M τ u σ lam ξ e ℓ) = 0 ∧
      (∑ e, ∑ ℓ, if M.faceKind (M.localFace e ℓ) = .robin then ∫ x in M.faceSet (M.localFace e ℓ),
          (vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (σ e x)
              (star (ξ (M.localFace e ℓ) x)) -
            vecMatVec (star (ξ (M.localFace e ℓ) x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x) +
            (Complex.I * ω) * vecMatVec (star (ξ (M.localFace e ℓ) x)) (Z x)
              (lam (M.localFace e ℓ) x)) ∂(M.faceMeasure (M.localFace e ℓ)) else 0) = 0 ∧
      (∑ e, ∑ ℓ, if M.faceKind (M.localFace e ℓ) = .dirichlet then
          ∫ x in M.faceSet (M.localFace e ℓ),
            (lam (M.localFace e ℓ) x - gD x) ⬝ᵥ star (ξ (M.localFace e ℓ) x)
            ∂(M.faceMeasure (M.localFace e ℓ)) else 0) = 0) := by rfl

/-- Forward and inverse integration-by-parts equivalence between the numerical-traction weak motion
equation and `\label{app_local_usig_Hdg::eqnmot}`. -/
theorem weak_motion_numericalTraction_iff (e : Elem)
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    {u : Elem → Space3 → Fin 3 → ℂ} {σ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    {lam : Face → Space3 → Fin 3 → ℂ} {φ : Space3 → Fin 3 → ℂ}
    (hσ_reg : ContDiff ℝ 1 (σ e)) (hσ : ∀ x, (σ e x).IsSymm) (hφ : ContDiff ℝ 1 φ)
    (hu : Continuous (u e)) (hlam : ∀ ℓ, Continuous (lam (M.localFace e ℓ)))
    (hτ : ∀ ℓ, Continuous (τ e ℓ)) (hν : ∀ ℓ, Continuous (M.outwardNormal e ℓ)) :
    (-(ω ^ 2) * ∫ x in M.elemSet e, rho x * (u e x ⬝ᵥ star (φ x)) ∂(M.elemMeasure e) +
        ∫ x in M.elemSet e,
          matContract (σ e x) (symGrad (fun y ↦ star (φ y)) x) ∂(M.elemMeasure e) -
        ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
          numericalTraction (σ e x) (realVecToComplex (M.outwardNormal e ℓ x)) (τ e ℓ x)
            (u e x) (lam (M.localFace e ℓ) x) ⬝ᵥ star (φ x)
          ∂(M.faceMeasure (M.localFace e ℓ)) =
      ∫ x in M.elemSet e, f x ⬝ᵥ star (φ x) ∂(M.elemMeasure e)) ↔
    (-(ω ^ 2) * ∫ x in M.elemSet e, rho x * (u e x ⬝ᵥ star (φ x)) ∂(M.elemMeasure e) -
        ∫ x in M.elemSet e, matDiv (σ e) x ⬝ᵥ star (φ x) ∂(M.elemMeasure e) +
        ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
          vecMatVec (star (φ x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x)
          ∂(M.faceMeasure (M.localFace e ℓ)) =
      ∫ x in M.elemSet e, f x ⬝ᵥ star (φ x) ∂(M.elemMeasure e)) := by
  have hφ_bar : ContDiff ℝ 1 (fun y ↦ star (φ y)) :=
    contDiff_pi.mpr fun i ↦ Complex.conjCLE.contDiff.comp (contDiff_vec_entry hφ i)
  have hibp := integral_matDiv_add_matContract_eq_boundary M e hσ_reg hφ_bar
  have hsym : ∫ x in M.elemSet e,
      matContract (σ e x) (symGrad (fun y ↦ star (φ y)) x) ∂(M.elemMeasure e) =
      ∫ x in M.elemSet e,
        matContract (σ e x) (vecGrad (fun y ↦ star (φ y)) x) ∂(M.elemMeasure e) :=
    setIntegral_congr_fun (M.measurableSet_elem e) fun x _ ↦
      matContract_symGrad_of_isSymm (hσ x) _ x
  have hdiv_comm : ∫ x in M.elemSet e, star (φ x) ⬝ᵥ matDiv (σ e) x ∂(M.elemMeasure e) =
      ∫ x in M.elemSet e, matDiv (σ e) x ⬝ᵥ star (φ x) ∂(M.elemMeasure e) :=
    setIntegral_congr_fun (M.measurableSet_elem e) fun x _ ↦ dotProduct_comm _ _
  have hface : ∀ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
      numericalTraction (σ e x) (realVecToComplex (M.outwardNormal e ℓ x)) (τ e ℓ x)
        (u e x) (lam (M.localFace e ℓ) x) ⬝ᵥ star (φ x) ∂(M.faceMeasure (M.localFace e ℓ)) =
      (∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (star (φ x)) (σ e x) (realVecToComplex (M.outwardNormal e ℓ x))
        ∂(M.faceMeasure (M.localFace e ℓ))) -
      ∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (star (φ x)) (τ e ℓ x) (u e x - lam (M.localFace e ℓ) x)
        ∂(M.faceMeasure (M.localFace e ℓ)) := fun ℓ ↦ by
    have h1 : IntegrableOn (fun x ↦ vecMatVec (star (φ x)) (σ e x)
        (realVecToComplex (M.outwardNormal e ℓ x))) (M.faceSet (M.localFace e ℓ))
        (M.faceMeasure (M.localFace e ℓ)) :=
      M.integrableOn_face (M.localFace e ℓ) ((continuous_vecMatVec hφ_bar.continuous
        hσ_reg.continuous (continuous_realVecToComplex.comp (hν ℓ))).continuousOn)
    have h2 : IntegrableOn (fun x ↦ vecMatVec (star (φ x)) (τ e ℓ x)
        (u e x - lam (M.localFace e ℓ) x)) (M.faceSet (M.localFace e ℓ))
        (M.faceMeasure (M.localFace e ℓ)) :=
      M.integrableOn_face (M.localFace e ℓ) ((continuous_vecMatVec hφ_bar.continuous
        (hτ ℓ) (hu.sub (hlam ℓ))).continuousOn)
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ ?_
    rw [numericalTraction_def, sub_dotProduct, dotProduct_comm _ (star (φ x)),
      dotProduct_comm _ (star (φ x)), ← vecMatVec_def, ← vecMatVec_def]
  simp_rw [hsym, hface, Finset.sum_sub_distrib]
  rw [hdiv_comm] at hibp
  exact ⟨fun h ↦ by linear_combination h - hibp, fun h ↦ by linear_combination h + hibp⟩

/-- Consistency of the HDG variational formulation for every stabilization $\boldsymbol{\tau}$
under standard $C^1$ / $C^0$ regularity on the mesh skeleton. -/
theorem weak_hdg_of_strong_solution [Fintype Elem] [Finite Face]
    {rho : Space3 → ℂ} (hrho : Continuous rho)
    {S : Space3 → FourthOrderGen ℂ} (hS : ∀ x, IsElasticSymm (S x))
    {u : Elem → Space3 → Fin 3 → ℂ} (hu : ∀ e, ContDiff ℝ 1 (u e))
    {σ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hσ_reg : ∀ e, ContDiff ℝ 1 (σ e))
    (hσ : ∀ e x, (σ e x).IsSymm) (hν : ∀ e ℓ, Continuous (M.outwardNormal e ℓ))
    (hloc : ∀ e, IsStrongLocalSolution M ω rho S f u σ lam e)
    (htrans : IsTransmissionConservative M σ) (hbc : IsStrongBoundarySolution M ω Z gD σ lam)
    {φ : Elem → Space3 → Fin 3 → ℂ} (hφ : ∀ e, Continuous (φ e))
    {Ψ : Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hΨ_reg : ∀ e, ContDiff ℝ 1 (Ψ e))
    (hΨ : ∀ e x, (Ψ e x).IsSymm) {ξ : Face → Space3 → Fin 3 → ℂ} (hξ : ∀ k, Continuous (ξ k)) :
    (∀ e, IsWeakLocalHDGSolution M ω rho S f τ u σ lam e (φ e) (Ψ e)) ∧
      IsWeakGlobalHDGSolution M ω Z gD τ u σ lam ξ := by
  have hf0 : ∀ (k : Face) (g : Space3 → ℂ), (∀ x ∈ M.faceSet k, g x = 0) →
      ∫ x in M.faceSet k, g x ∂(M.faceMeasure k) = 0 := fun k g hg ↦ by
    rw [setIntegral_congr_fun (M.measurableSet_face k) (g := fun _ ↦ (0 : ℂ)) hg, integral_zero]
  refine ⟨fun e ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hφ_bar : Continuous fun x ↦ star (φ e x) := continuous_star.comp (hφ e)
    have hint1 : IntegrableOn (fun x ↦ rho x * (u e x ⬝ᵥ star (φ e x)))
        (M.elemSet e) (M.elemMeasure e) :=
      M.integrableOn_elem e ((hrho.mul ((hu e).continuous.dotProduct hφ_bar)).continuousOn)
    have hint2 : IntegrableOn (fun x ↦ matDiv (σ e) x ⬝ᵥ star (φ e x))
        (M.elemSet e) (M.elemMeasure e) :=
      M.integrableOn_elem e (((continuous_matDiv (hσ_reg e)).dotProduct hφ_bar).continuousOn)
    rw [Finset.sum_eq_zero fun ℓ _ ↦ hf0 _ _ fun x hx ↦ by simp [vecMatVec_def, (hloc e).2 ℓ x hx],
      add_zero, ← integral_const_mul, ← integral_sub (hint1.const_mul _) hint2]
    refine setIntegral_congr_fun (M.measurableSet_elem e) fun x hx ↦ ?_
    rw [← ((hloc e).1 x hx).1, sub_dotProduct, neg_smul, neg_dotProduct, smul_dotProduct,
      smul_eq_mul]; ring
  · have hΨbar_symm : ∀ x, ((Ψ e x).map star).IsSymm := fun x ↦ by
      ext i j; simp [(hΨ e x).apply i j]
    have hibp := integral_matDiv_add_matContract_eq_boundary M e
      (contDiff_map_star (hΨ_reg e)) (hu e)
    have hbd : (∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (u e x) ((Ψ e x).map star) (realVecToComplex (M.outwardNormal e ℓ x))
        ∂(M.faceMeasure (M.localFace e ℓ))) =
        ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
          vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) ((Ψ e x).map star)
            (lam (M.localFace e ℓ) x) ∂(M.faceMeasure (M.localFace e ℓ)) :=
      Finset.sum_congr rfl fun ℓ _ ↦ setIntegral_congr_fun (M.measurableSet_face _) fun x hx ↦ by
        rw [vecMatVec_symm_swap (hΨbar_symm x), ← vecMatVec_def, (hloc e).2 ℓ x hx]
    rw [setIntegral_congr_fun (M.measurableSet_elem e)
      (g := fun x ↦ matContract ((Ψ e x).map star) (vecGrad (u e) x)) fun x hx ↦ by
        rw [tensorBilin_comm (hS x), tensorBilin_def, ((hloc e).1 x hx).2,
          matContract_symGrad_of_isSymm (hΨbar_symm x)]]
    linear_combination hibp + hbd
  · classical
    cases nonempty_fintype Face
    rw [← Fintype.sum_sigma', ← Finset.sum_fiberwise_of_maps_to
      (g := fun p : Σ e : Elem, Fin (M.numLocalFaces e) ↦ M.localFace p.1 p.2)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases hk : M.faceKind k with
    | robin | dirichlet =>
      exact Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_filter] at hp; simp [intNeuFaceTerm, hp.2, hk]
    | neumann =>
      refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_filter] at hp
      have hkind : M.faceKind (M.localFace p.1 p.2) = .neumann := by rw [hp.2, hk]
      simp only [intNeuFaceTerm, hkind, reduceCtorEq, or_true, ↓reduceIte]
      exact hf0 _ _ fun x hx ↦ by
        rw [vecMatVec_symm_swap (hσ p.1 x), hbc.2.1 p.1 p.2 hkind x hx, (hloc p.1).2 p.2 x hx]
        simp [vecMatVec_def]
    | interior =>
      let fInt : {f : Face // M.faceKind f = .interior} := ⟨k, hk⟩
      let pPos : Σ e : Elem, Fin (M.numLocalFaces e) := ⟨M.posElem fInt, M.posLocalIdx fInt⟩
      let pNeg : Σ e : Elem, Fin (M.numLocalFaces e) := ⟨M.negElem fInt, M.negLocalIdx fInt⟩
      have hpne : pPos ≠ pNeg := fun h ↦ M.posElem_ne_negElem fInt (congrArg Sigma.fst h)
      have hfib : Finset.filter (fun p : Σ e, Fin (M.numLocalFaces e) ↦ M.localFace p.1 p.2 = k)
          Finset.univ = {pPos, pNeg} := by
        ext ⟨e, ℓ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; exact M.interior_incidence_iff fInt e ℓ
      have hsimp : ∀ p : Σ e, Fin (M.numLocalFaces e), M.localFace p.1 p.2 = k →
          intNeuFaceTerm M τ u σ lam ξ p.1 p.2 = ∫ x in M.faceSet k, star (ξ k x) ⬝ᵥ
            (σ p.1 x *ᵥ realVecToComplex (M.outwardNormal p.1 p.2 x)) ∂(M.faceMeasure k) := by
        intro p hp; have hkind : M.faceKind (M.localFace p.1 p.2) = .interior := by rw [hp, hk]
        simp only [intNeuFaceTerm, hkind, true_or, ↓reduceIte]; rw [hp]
        refine setIntegral_congr_fun (M.measurableSet_face k) fun x hx ↦ ?_
        have htr := (hloc p.1).2 p.2 x (by rwa [hp]); rw [hp] at htr
        rw [vecMatVec_symm_swap (hσ p.1 x), htr, sub_self]; simp [vecMatVec_def]
      have hint_side : ∀ p : Σ e, Fin (M.numLocalFaces e),
          IntegrableOn (fun x ↦ star (ξ k x) ⬝ᵥ
            (σ p.1 x *ᵥ realVecToComplex (M.outwardNormal p.1 p.2 x)))
            (M.faceSet k) (M.faceMeasure k) := fun p ↦ by
        simp_rw [← vecMatVec_def]
        exact M.integrableOn_face k ((continuous_vecMatVec (continuous_star.comp (hξ k))
          (hσ_reg p.1).continuous (continuous_realVecToComplex.comp (hν p.1 p.2))).continuousOn)
      rw [hfib, Finset.sum_pair hpne, hsimp pPos (M.localFace_pos fInt),
        hsimp pNeg (M.localFace_neg fInt), ← integral_add (hint_side pPos) (hint_side pNeg)]
      exact hf0 k _ fun x hx ↦ by
        rw [← dotProduct_add]; change star (ξ k x) ⬝ᵥ meshTractionJump M σ fInt x = 0
        rw [htrans fInt x hx, dotProduct_zero]
  · refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
    split_ifs with hk; swap; · rfl
    exact hf0 _ _ fun x hx ↦ by
      rw [vecMatVec_symm_swap (hσ e x), hbc.2.2 e ℓ hk x hx, (hloc e).2 ℓ x hx]
      simp [vecMatVec_def, dotProduct_smul, smul_eq_mul]
  · refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
    split_ifs with hk; swap; · rfl
    exact hf0 _ _ fun x hx ↦ by simp [hbc.1 (M.localFace e ℓ) hk x hx]
end WeakEquations
end WeakHDG

/-! ### 4. Concrete 3D Two-Cube Mesh Skeleton with All Six Faces per Cube -/

private def boxLo : Fin 2 → Fin 3 → ℝ | 0 => ![-1, 0, 0] | 1 => ![0, 0, 0]
private def boxHi : Fin 2 → Fin 3 → ℝ | 0 => ![0, 1, 1] | 1 => ![1, 1, 1]
private theorem boxLo_lt_boxHi (e : Fin 2) (i : Fin 3) : boxLo e i < boxHi e i := by
  fin_cases e <;> fin_cases i <;> norm_num [boxLo, boxHi]
private theorem boxLo_le_boxHi (e : Fin 2) : boxLo e ≤ boxHi e := fun i ↦ (boxLo_lt_boxHi e i).le

private def localAxis : Fin 6 → Fin 3 | 0 | 1 => 0 | 2 | 3 => 1 | 4 | 5 => 2
private def localIsFront : Fin 6 → Bool | 0 | 2 | 4 => true | 1 | 3 | 5 => false
private def localNormalVec (ℓ : Fin 6) : Fin 3 → ℝ :=
  if localIsFront ℓ then Pi.single (localAxis ℓ) 1 else -Pi.single (localAxis ℓ) 1
private noncomputable def boxFaceEmbed (e : Fin 2) (ℓ : Fin 6) (u : Fin 2 → ℝ) : Space3 :=
  let i := localAxis ℓ
  WithLp.toLp 2 (i.insertNth (if localIsFront ℓ then boxHi e i else boxLo e i) u)
private def boxFaceRect (e : Fin 2) (ℓ : Fin 6) : Set (Fin 2 → ℝ) :=
  Set.Icc (boxLo e ∘ (localAxis ℓ).succAbove) (boxHi e ∘ (localAxis ℓ).succAbove)

private theorem continuous_boxFaceEmbed (e : Fin 2) (ℓ : Fin 6) :
    Continuous (boxFaceEmbed e ℓ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  fin_cases ℓ <;> fin_cases j <;>
    dsimp only [boxFaceEmbed, localAxis, localIsFront, Fin.insertNth_zero, Fin.succAbove,
      Fin.castSucc_zero, Fin.lt_def] <;> fun_prop

private def twoBoxElem (e : Fin 2) : Set Space3 := WithLp.ofLp ⁻¹' Set.Icc (boxLo e) (boxHi e)

private theorem interior_twoBoxElem (e : Fin 2) :
    interior (twoBoxElem e) =
      WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i ↦ Set.Ioo (boxLo e i) (boxHi e i)) := by
  let h : Space3 ≃ₜ (Fin 3 → ℝ) := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).toHomeomorph
  change interior (h ⁻¹' Set.Icc (boxLo e) (boxHi e)) = _
  rw [← h.preimage_interior, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
  simp only [interior_Icc]; rfl

private theorem frontier_twoBoxElem_eq (e : Fin 2) :
    frontier (twoBoxElem e) = ⋃ ℓ : Fin 6, boxFaceEmbed e ℓ '' boxFaceRect e ℓ := by
  let h : Space3 ≃ₜ (Fin 3 → ℝ) := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).toHomeomorph
  have hfr : frontier (twoBoxElem e) = WithLp.ofLp ⁻¹' (Set.Icc (boxLo e) (boxHi e) \
      Set.pi Set.univ (fun i ↦ Set.Ioo (boxLo e i) (boxHi e i))) := by
    change frontier (h ⁻¹' Set.Icc (boxLo e) (boxHi e)) = _
    rw [← h.preimage_frontier, frontier, isClosed_Icc.closure_eq, ← Set.pi_univ_Icc,
      interior_pi_set Set.finite_univ]
    simp only [interior_Icc, Set.pi_univ_Icc]; rfl
  rw [hfr]; ext x
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_Icc, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_Ioo, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnot⟩
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    let u : Fin 2 → ℝ := fun m ↦ x (i.succAbove m)
    have hside : x i = boxLo e i ∨ x i = boxHi e i := by
      by_cases h1 : boxLo e i < x i
      · exact Or.inr (le_antisymm (hhi i) (hi h1))
      · exact Or.inl (le_antisymm (not_lt.mp h1) (hlo i))
    have hex : ∀ (ℓ : Fin 6), localAxis ℓ = i →
        (if localIsFront ℓ then boxHi e i else boxLo e i) = x i →
        ∃ u' ∈ boxFaceRect e ℓ, boxFaceEmbed e ℓ u' = x := by
      intro ℓ hax hc; subst hax
      refine ⟨u, ⟨fun m ↦ hlo _, fun m ↦ hhi _⟩, ?_⟩
      have hx' : (localAxis ℓ).insertNth (α := fun _ ↦ ℝ) (x (localAxis ℓ)) u = WithLp.ofLp x :=
        Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
      ext j; simpa [boxFaceEmbed, hc] using congr_fun hx' j
    fin_cases i
    · exact hside.elim (fun h0 ↦ ⟨1, hex 1 rfl h0.symm⟩) (fun h0 ↦ ⟨0, hex 0 rfl h0.symm⟩)
    · exact hside.elim (fun h1 ↦ ⟨3, hex 3 rfl h1.symm⟩) (fun h1 ↦ ⟨2, hex 2 rfl h1.symm⟩)
    · exact hside.elim (fun h2 ↦ ⟨5, hex 5 rfl h2.symm⟩) (fun h2 ↦ ⟨4, hex 4 rfl h2.symm⟩)
  · rintro ⟨ℓ, u, ⟨hulo, huhi⟩, rfl⟩
    set i := localAxis ℓ
    set c := if localIsFront ℓ then boxHi e i else boxLo e i
    have hc_mem : boxLo e i ≤ c ∧ c ≤ boxHi e i := by
      dsimp only [c]; split_ifs
      · exact ⟨boxLo_le_boxHi e i, le_rfl⟩
      · exact ⟨le_rfl, boxLo_le_boxHi e i⟩
    refine ⟨⟨?_, ?_⟩, fun h ↦ ?_⟩
    · rw [Pi.le_def, Fin.forall_iff_succAbove i]
      exact ⟨by simpa [boxFaceEmbed, i, c] using hc_mem.1,
        fun m ↦ by simpa [boxFaceEmbed, i, c] using hulo m⟩
    · rw [Pi.le_def, Fin.forall_iff_succAbove i]
      exact ⟨by simpa [boxFaceEmbed, i, c] using hc_mem.2,
        fun m ↦ by simpa [boxFaceEmbed, i, c] using huhi m⟩
    · have hi := h i
      have hx_eq : (boxFaceEmbed e ℓ u : Fin 3 → ℝ) i = c := by simp [boxFaceEmbed, i, c]
      rw [hx_eq] at hi; dsimp only [c] at hi
      split_ifs at hi
      · exact lt_irrefl _ hi.2
      · exact lt_irrefl _ hi.1

private noncomputable def boxFaceMeasure (e : Fin 2) (ℓ : Fin 6) : Measure Space3 :=
  Measure.map (boxFaceEmbed e ℓ) (volume.restrict (boxFaceRect e ℓ))

private theorem setIntegral_boxFace (e : Fin 2) (ℓ : Fin 6) {g : Space3 → ℂ} (hg : Continuous g) :
    ∫ x in boxFaceEmbed e ℓ '' boxFaceRect e ℓ, g x ∂(boxFaceMeasure e ℓ) =
      ∫ u in boxFaceRect e ℓ, g (boxFaceEmbed e ℓ u) := by
  have hmeas_rect : MeasurableSet (boxFaceRect e ℓ) := measurableSet_Icc
  have hmeas_face : MeasurableSet (boxFaceEmbed e ℓ '' boxFaceRect e ℓ) :=
    (isCompact_Icc.image (continuous_boxFaceEmbed e ℓ)).isClosed.measurableSet
  have hrest : (boxFaceMeasure e ℓ).restrict (boxFaceEmbed e ℓ '' boxFaceRect e ℓ) =
      boxFaceMeasure e ℓ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]; change (boxFaceMeasure e ℓ) (boxFaceEmbed e ℓ '' boxFaceRect e ℓ)ᶜ = 0
    rw [boxFaceMeasure, Measure.map_apply (continuous_boxFaceEmbed e ℓ).measurable hmeas_face.compl,
      Measure.restrict_apply' hmeas_rect]
    have hempty : boxFaceEmbed e ℓ ⁻¹' (boxFaceEmbed e ℓ '' boxFaceRect e ℓ)ᶜ ∩
        boxFaceRect e ℓ = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_image,
        Set.mem_empty_iff_false, iff_false, not_and]; exact fun hnot hu ↦ hnot ⟨u, hu, rfl⟩
    rw [hempty, measure_empty]
  rw [hrest, boxFaceMeasure, integral_map (continuous_boxFaceEmbed e ℓ).measurable.aemeasurable
    hg.aestronglyMeasurable]

private theorem integral_div_twoBoxElem (e : Fin 2) (F : Space3 → Fin 3 → ℂ)
    (hF : ContDiff ℝ 1 F) :
    (∫ x in twoBoxElem e,
        (∑ j : Fin 3, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1))) =
      ∑ ℓ : Fin 6, ∫ x in boxFaceEmbed e ℓ '' boxFaceRect e ℓ,
        (F x ⬝ᵥ realVecToComplex (localNormalVec ℓ)) ∂(boxFaceMeasure e ℓ) := by
  let eL : Space3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
  let f : Fin 3 → (Fin 3 → ℝ) → ℂ := fun j y ↦ F (eL.symm y) j
  let f' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℂ := fun j y ↦
    (fderiv ℝ (fun z ↦ F z j) (eL.symm y)).comp (eL.symm : (Fin 3 → ℝ) →L[ℝ] Space3)
  have Hc : ∀ j, ContinuousOn (f j) (Set.Icc (boxLo e) (boxHi e)) :=
    fun j ↦ ((contDiff_vec_entry hF j).comp eL.symm.contDiff).continuous.continuousOn
  have Hd : ∀ y ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (boxLo e i) (boxHi e i)) \ (∅ : Set (Fin 3 → ℝ)),
      ∀ j, HasFDerivAt (f j) (f' j y) y := fun y _ j ↦
    (((contDiff_vec_entry hF j).differentiable one_ne_zero (eL.symm y)).hasFDerivAt).comp y
      eL.symm.hasFDerivAt
  have hdiv_cont : Continuous fun y : Fin 3 → ℝ ↦ ∑ j : Fin 3, f' j y (Pi.single j 1) :=
    cont_sum3 fun j ↦
      (((contDiff_vec_entry hF j).continuous_fderiv one_ne_zero).comp eL.symm.continuous).clm_apply
        continuous_const
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' (boxLo e) (boxHi e)
    (boxLo_le_boxHi e) f f' ∅ Set.countable_empty Hc Hd
    (hdiv_cont.continuousOn.integrableOn_compact isCompact_Icc)
  have hlhs : (∫ x in twoBoxElem e,
      (∑ j : Fin 3, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1))) =
      ∫ y in Set.Icc (boxLo e) (boxHi e), ∑ j : Fin 3, f' j y (Pi.single j 1) := by
    rw [twoBoxElem, ← he_vol.setIntegral_preimage_emb he_emb]
    refine setIntegral_congr_fun (measurableSet_Icc.preimage he_emb.measurable) fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : eL.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by
      ext m; simp [eL, EuclideanSpace.single]
    simp [f', eL.symm_apply_apply, hsingle]
  rw [hlhs, hdiv, Fin.sum_univ_three]
  have hface : ∀ ℓ : Fin 6,
      ∫ x in boxFaceEmbed e ℓ '' boxFaceRect e ℓ,
        (F x ⬝ᵥ realVecToComplex (localNormalVec ℓ)) ∂(boxFaceMeasure e ℓ) =
      if localIsFront ℓ then
        ∫ u in boxFaceRect e ℓ, f (localAxis ℓ) ((localAxis ℓ).insertNth (boxHi e (localAxis ℓ)) u)
      else
        -(∫ u in boxFaceRect e ℓ,
          f (localAxis ℓ) ((localAxis ℓ).insertNth (boxLo e (localAxis ℓ)) u)) := fun ℓ ↦ by
    rw [setIntegral_boxFace e ℓ (hF.continuous.dotProduct continuous_const)]
    fin_cases ℓ <;>
      simp [localIsFront, localAxis, localNormalVec, boxFaceEmbed, f, eL, dotProduct,
        Fin.sum_univ_three, integral_neg]
  simp_rw [hface]
  simp only [Fin.sum_univ_six, localIsFront, localAxis, boxFaceRect, ↓reduceIte,
    Bool.false_eq_true]
  ring

private def twoBoxRep : Fin 11 → Fin 2 × Fin 6
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0)
  | 3 => (0, 2) | 4 => (0, 3) | 5 => (0, 4) | 6 => (0, 5)
  | 7 => (1, 2) | 8 => (1, 3) | 9 => (1, 4) | 10 => (1, 5)

private def twoBoxLocalFace : Fin 2 → Fin 6 → Fin 11
  | 0 => ![0, 1, 3, 4, 5, 6]
  | 1 => ![2, 0, 7, 8, 9, 10]

/-- Boundary/interior face classification for the 11 global faces of `twoBoxMesh`. -/
def twoBoxFaceKind : Fin 11 → FaceKind
  | 0 => .interior | 1 => .dirichlet | 2 => .robin | _ => .neumann

private theorem boxFaceEmbed_shared : boxFaceEmbed 1 1 = boxFaceEmbed 0 0 := by
  ext u j; fin_cases j <;> rfl

private theorem boxFaceRect_shared : boxFaceRect 1 1 = boxFaceRect 0 0 := by
  have h1 : boxLo 1 ∘ Fin.succ = boxLo 0 ∘ Fin.succ := by ext m; fin_cases m <;> rfl
  have h2 : boxHi 1 ∘ Fin.succ = boxHi 0 ∘ Fin.succ := by ext m; fin_cases m <;> rfl
  simp only [boxFaceRect, localAxis, Fin.succAbove_zero, h1, h2]

private theorem twoBox_faceSet_local (e : Fin 2) (ℓ : Fin 6) :
    (let r := twoBoxRep (twoBoxLocalFace e ℓ); boxFaceEmbed r.1 r.2 '' boxFaceRect r.1 r.2) =
      boxFaceEmbed e ℓ '' boxFaceRect e ℓ := by
  fin_cases e <;> fin_cases ℓ <;>
    simp [twoBoxLocalFace, twoBoxRep, boxFaceEmbed_shared, boxFaceRect_shared]

private theorem twoBox_faceMeasure_local (e : Fin 2) (ℓ : Fin 6) :
    (let r := twoBoxRep (twoBoxLocalFace e ℓ); boxFaceMeasure r.1 r.2) = boxFaceMeasure e ℓ := by
  fin_cases e <;> fin_cases ℓ <;>
    simp [twoBoxLocalFace, twoBoxRep, boxFaceMeasure, boxFaceEmbed_shared, boxFaceRect_shared]

private theorem boxFaceMeasure_apply_self (e : Fin 2) (ℓ : Fin 6) :
    boxFaceMeasure e ℓ (boxFaceEmbed e ℓ '' boxFaceRect e ℓ) = 1 := by
  have hmr : MeasurableSet (boxFaceRect e ℓ) := measurableSet_Icc
  have hmf : MeasurableSet (boxFaceEmbed e ℓ '' boxFaceRect e ℓ) :=
    (isCompact_Icc.image (continuous_boxFaceEmbed e ℓ)).isClosed.measurableSet
  rw [boxFaceMeasure, Measure.map_apply (continuous_boxFaceEmbed e ℓ).measurable hmf,
    Measure.restrict_apply' hmr, Set.inter_eq_right.mpr (Set.subset_preimage_image _ _),
    boxFaceRect, Real.volume_Icc_pi]
  fin_cases e <;> fin_cases ℓ <;>
    simp [Fin.prod_univ_two, Fin.succAbove, Fin.lt_def, localAxis, boxLo, boxHi]

/-- Concrete 3D conforming mesh skeleton of two adjacent unit cubes
$K^0 = [-1, 0] \times [0, 1]^2$ and $K^1 = [0, 1]^3$ with all 6 faces per cube (11 global faces:
face `0` shared `.interior`, face `1` `.dirichlet`, face `2` `.robin`, and faces `3..10`
`.neumann`). -/
noncomputable def twoBoxMesh : MeshSkeleton (Fin 2) (Fin 11) where
  domain := twoBoxElem 0 ∪ twoBoxElem 1
  elemSet := twoBoxElem
  faceSet k := boxFaceEmbed (twoBoxRep k).1 (twoBoxRep k).2 ''
    boxFaceRect (twoBoxRep k).1 (twoBoxRep k).2
  isCompact_elem e := by
    let h : Space3 ≃ₜ (Fin 3 → ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).toHomeomorph
    exact h.isCompact_preimage.mpr isCompact_Icc
  isCompact_face _ := isCompact_Icc.image (continuous_boxFaceEmbed _ _)
  elemMeasure _ := volume
  faceMeasure k := boxFaceMeasure (twoBoxRep k).1 (twoBoxRep k).2
  elemMeasure_lt_top e := by
    rw [twoBoxElem, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    fin_cases e <;> simp [Fin.prod_univ_three, boxLo, boxHi]
  faceMeasure_lt_top k := by rw [boxFaceMeasure_apply_self]; exact ENNReal.one_lt_top
  union_elemSet := by ext x; simp [Fin.exists_fin_two]
  pairwiseDisjoint_interior e₁ e₂ hne := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [interior_twoBoxElem] at hx₁ hx₂
    fin_cases e₁ <;> fin_cases e₂
    · exact hne rfl
    · have h1 := (hx₁ 0 (Set.mem_univ 0)).2; have h2 := (hx₂ 0 (Set.mem_univ 0)).1
      simp only [boxHi, boxLo, cons_val_zero] at h1 h2; linarith
    · have h1 := (hx₁ 0 (Set.mem_univ 0)).1; have h2 := (hx₂ 0 (Set.mem_univ 0)).2
      simp only [boxHi, boxLo, cons_val_zero] at h1 h2; linarith
    · exact hne rfl
  faceKind := twoBoxFaceKind
  numLocalFaces _ := 6
  localFace := twoBoxLocalFace
  localFace_injective e ℓ₁ ℓ₂ h := by
    fin_cases e <;> fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [twoBoxLocalFace] at h <;> rfl
  frontier_elem e := by
    rw [frontier_twoBoxElem_eq e]
    exact Set.iUnion_congr fun ℓ ↦ (twoBox_faceSet_local e ℓ).symm
  outwardNormal _ ℓ _ := localNormalVec ℓ
  outwardNormal_unit _ ℓ _ := by
    fin_cases ℓ <;> simp [localNormalVec, localIsFront, localAxis, dotProduct, Fin.sum_univ_three]
  integral_div_elem e F hF := by
    rw [integral_div_twoBoxElem e F hF]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [twoBox_faceSet_local e ℓ, twoBox_faceMeasure_local e ℓ]
  posElem _ := 0
  posLocalIdx _ := 0
  negElem _ := 1
  negLocalIdx _ := 1
  posElem_ne_negElem _ := by decide
  localFace_pos := fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [twoBoxFaceKind] at hk; rfl
  localFace_neg := fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [twoBoxFaceKind] at hk; rfl
  interior_incidence_iff := by
    rintro ⟨k, hk⟩ e ℓ; fin_cases k <;> simp [twoBoxFaceKind] at hk
    fin_cases e <;> fin_cases ℓ <;> simp [twoBoxLocalFace]
  boundary_incidence_unique k hk := by
    refine ⟨⟨(twoBoxRep k).1, (twoBoxRep k).2⟩, ?_, ?_⟩
    · fin_cases k <;> simp [twoBoxFaceKind] at hk <;> rfl
    · rintro ⟨e, ℓ⟩ h
      fin_cases k <;> simp [twoBoxFaceKind] at hk <;>
        fin_cases e <;> fin_cases ℓ <;> simp [twoBoxLocalFace] at h <;> rfl
  outwardNormal_neg _ _ := by
    ext i; fin_cases i <;> simp [localNormalVec, localIsFront, localAxis]

@[simp] theorem twoBoxMesh_numLocalFaces (e : Fin 2) : twoBoxMesh.numLocalFaces e = 6 := by rfl
@[simp] theorem twoBoxMesh_faceKind (k : Fin 11) : twoBoxMesh.faceKind k = twoBoxFaceKind k := by
  rfl

theorem twoBoxMesh_faceKind_eq_dirichlet_iff (k : Fin 11) :
    twoBoxMesh.faceKind k = .dirichlet ↔ k = 1 := by fin_cases k <;> simp [twoBoxFaceKind]

theorem twoBoxMesh_faceKind_eq_robin_iff (k : Fin 11) :
    twoBoxMesh.faceKind k = .robin ↔ k = 2 := by fin_cases k <;> simp [twoBoxFaceKind]

theorem twoBoxMesh_localFace_eq_one_iff (e : Fin 2) (ℓ : Fin (twoBoxMesh.numLocalFaces e)) :
    twoBoxMesh.localFace e ℓ = 1 ↔ e = 0 ∧ ℓ.1 = 1 := by
  rcases ℓ with ⟨ℓval, hℓ⟩
  have hℓ6 : ℓval < 6 := hℓ
  suffices ∀ m : Fin 6, twoBoxLocalFace e m = 1 ↔ e = 0 ∧ m.1 = 1 from this ⟨ℓval, hℓ6⟩
  intro m; fin_cases e <;> fin_cases m <;> simp [twoBoxLocalFace]

theorem twoBoxMesh_surjective_localFace (k : Fin 11) :
    ∃ (e : Fin 2) (ℓ : Fin (twoBoxMesh.numLocalFaces e)), twoBoxMesh.localFace e ℓ = k := by
  refine ⟨(twoBoxRep k).1, ⟨(twoBoxRep k).2.1, (twoBoxRep k).2.2⟩, ?_⟩
  fin_cases k <;> rfl

theorem twoBoxMesh_outwardNormal_const (e : Fin 2) (ℓ : Fin (twoBoxMesh.numLocalFaces e)) :
    ∃ ν₀ : Fin 3 → ℝ, ∀ x, twoBoxMesh.outwardNormal e ℓ x = ν₀ :=
  ⟨localNormalVec ⟨ℓ.1, ℓ.2⟩, fun _ ↦ rfl⟩

theorem continuous_twoBoxMesh_outwardNormal (e : Fin 2) (ℓ : Fin (twoBoxMesh.numLocalFaces e)) :
    Continuous (twoBoxMesh.outwardNormal e ℓ) := continuous_const

@[simp] theorem twoBoxMesh_elemReal (e : Fin 2) :
    (twoBoxMesh.elemMeasure e).real (twoBoxMesh.elemSet e) = 1 := by
  dsimp only [twoBoxMesh, twoBoxElem]
  rw [Measure.real_def, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  fin_cases e <;> simp [Fin.prod_univ_three, boxLo, boxHi]

@[simp] theorem twoBoxMesh_faceReal (k : Fin 11) :
    (twoBoxMesh.faceMeasure k).real (twoBoxMesh.faceSet k) = 1 := by
  dsimp only [twoBoxMesh]
  rw [Measure.real_def, boxFaceMeasure_apply_self, ENNReal.toReal_one]

end Papers.arxiv_2403_02862
