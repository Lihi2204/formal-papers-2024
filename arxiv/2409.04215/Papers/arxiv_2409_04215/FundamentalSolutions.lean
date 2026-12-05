module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Alex H. Barnett, Anna-Karin
   Tornberg, "A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility
   Problems", arXiv:2409.04215, https://arxiv.org/abs/2409.04215. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.Uniqueness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Flux
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Multi-Body Exterior BVPs, Fundamental Solutions, and Sphere Flux Laws

This module formalizes, under standard Lean axioms, the continuous boundary value problems,
fundamental solutions, Method of Fundamental Solutions (MFS) proxy representations, and exact
off-center spherical Gauss, traction-force, and traction-torque laws for the three-dimensional
Laplace capacitance/elastance and Stokes resistance/mobility problems in Broms, Barnett, and
Tornberg (`arXiv:2409.04215`).

## Main declarations

* `Papers.arxiv_2409_04215.multiBodyUnion`, `Papers.arxiv_2409_04215.multiBodyBoundary`,
  `Papers.arxiv_2409_04215.multiBodyExt`, `Papers.arxiv_2409_04215.IsDisjointBoundedBodies`,
  `Papers.arxiv_2409_04215.sphereBodies`: three-dimensional multi-body exterior geometry.
* `Papers.arxiv_2409_04215.IsExteriorLaplaceDirichletSol`,
  `Papers.arxiv_2409_04215.IsConstBoundaryPotential`,
  `Papers.arxiv_2409_04215.sphereNetCharge`: exterior Laplace BVP and spherical net charge.
* `Papers.arxiv_2409_04215.laplaceKernel3D`, `Papers.arxiv_2409_04215.laplaceBodyPotential`,
  `Papers.arxiv_2409_04215.laplaceMfsPotential`,
  `Papers.arxiv_2409_04215.sphereNetCharge_laplaceMfsPotential`: Laplace kernel, MFS potentials,
  and off-center spherical Gauss's law.
* `Papers.arxiv_2409_04215.IsExteriorStokesDirichletSol`,
  `Papers.arxiv_2409_04215.isHomogeneousStokesOn_add_background_and_slip`: exterior Stokes BVP
  and background-flow / slip superposition.
* `Papers.arxiv_2409_04215.stokesletMatrix`, `Papers.arxiv_2409_04215.pressureKernel3D`,
  `Papers.arxiv_2409_04215.stokesMfsVel`, `Papers.arxiv_2409_04215.stokesMfsPress`,
  `Papers.arxiv_2409_04215.isHomogeneousStokesOn_stokesMfs`: Stokeslet and pressure kernels,
  dilation/orthogonal equivariance, and MFS Stokes PDE satisfaction and decay.
* `Papers.arxiv_2409_04215.cauchyStress_stokeslet_three`,
  `Papers.arxiv_2409_04215.cross_sub_cauchyStress_stokeslet_eq_zero`,
  `Papers.arxiv_2409_04215.sphereOutwardTractionForce`,
  `Papers.arxiv_2409_04215.sphereFluidForce`, `Papers.arxiv_2409_04215.sphereFluidTorque`,
  `Papers.arxiv_2409_04215.sphereFluidForce_stokesMfs`,
  `Papers.arxiv_2409_04215.sphereFluidTorque_stokesMfs`,
  `Papers.arxiv_2409_04215.sphereOutwardTractionForce_stokeslet_ne`: pointwise Stokeslet stress,
  off-center spherical hydrodynamic force and torque laws, and outward-normal sign counterexample.

## Source correspondence

* Section 1.1, eqs. (1)–(5) (`mfs_mobility.tex`, lines 315–368): `multiBodyUnion`, `multiBodyExt`,
  `IsDisjointBoundedBodies`, `IsExteriorLaplaceDirichletSol`, `IsConstBoundaryPotential`,
  `sphereNetCharge`.
* Section 1.2, eqs. (6)–(10) and Remark 3 (`mfs_mobility.tex`, lines 369–421):
  `IsExteriorStokesDirichletSol`, `isHomogeneousStokesOn_add_background_and_slip`,
  `sphereOutwardTractionForce`, `sphereFluidForce`, `sphereFluidTorque`.
* Section 2.1, eqs. (11), (15)–(17) (`mfs_mobility.tex`, lines 461–523): `laplaceKernel3D`,
  `laplaceMfsPotential`, `harmonicOnNhd_laplaceMfsPotential`, `sphereNetCharge_laplaceMfsPotential`.
* Section 2.2–2.3, eqs. (18)–(20), (24), (28), and Remark 4
  (`\label{congruent}`, `mfs_mobility.tex`, lines 537–807): `stokesletMatrix`, `pressureKernel3D`,
  `stokesMfsVel`, `stokesMfsPress`, `isHomogeneousStokesOn_stokesMfs`, `sphereFluidForce_stokesMfs`,
  `sphereFluidTorque_stokesMfs`, `laplaceKernel3D_smul_pos`, `stokesletMatrix_smul_pos`,
  `stokesletMatrix_orth_conj`.

## Formalization Notes

* In `arXiv:2409.04215` (`mfs_mobility.tex`, Section 1.2, lines 388–397, eqs. (8)–(9)), with
  $\mathbf{n}$ pointing outward from $\Omega^{(k)}$ into the fluid (Section 1.1, line 347),
  $\int_{\partial\Omega^{(k)}} (\sigma \cdot \mathbf{n})\,\mathrm{d}S$ is the force exerted by the
  fluid *on* the particle, opposite to the force exerted by the particle (and its interior
  Stokeslets) *on* the fluid used in eq. (24) (`\label{force_eq}`, line 583) and positive
  definiteness of $R$ (line 413); compare eq. (4). For $F = e_1$ at $0 \in B(0, 1)$,
  `sphereOutwardTractionForce` equals $-F \ne F$ (`sphereOutwardTractionForce_stokeslet_ne`), while
  `sphereFluidForce` and `sphereFluidTorque` satisfy `sphereFluidForce_stokesMfs` and
  `sphereFluidTorque_stokesMfs`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace Papers.arxiv_2409_04215

/-- Reducible alias for three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Multi-body three-dimensional domain geometry -/

/-- Union $\Omega = \bigcup_k \Omega^{(k)}$ of $P$ three-dimensional particle domains. -/
def multiBodyUnion {P : ℕ} (Ω : Fin P → Set Vec3) : Set Vec3 := ⋃ k, Ω k

/-- Definitional unfolding of `multiBodyUnion`. -/
theorem multiBodyUnion_def {P : ℕ} (Ω : Fin P → Set Vec3) : multiBodyUnion Ω = ⋃ k, Ω k := rfl

/-- Membership characterization for `multiBodyUnion`. -/
@[simp, grind =]
theorem mem_multiBodyUnion {P : ℕ} {Ω : Fin P → Set Vec3} {x : Vec3} :
    x ∈ multiBodyUnion Ω ↔ ∃ k, x ∈ Ω k := mem_iUnion

/-- Union $\partial\Omega = \bigcup_k \partial\Omega^{(k)}$ of the $P$ particle boundaries. -/
def multiBodyBoundary {P : ℕ} (Ω : Fin P → Set Vec3) : Set Vec3 := ⋃ k, frontier (Ω k)

/-- Definitional unfolding of `multiBodyBoundary`. -/
theorem multiBodyBoundary_def {P : ℕ} (Ω : Fin P → Set Vec3) :
    multiBodyBoundary Ω = ⋃ k, frontier (Ω k) := rfl

/-- Membership characterization for `multiBodyBoundary`. -/
@[simp, grind =]
theorem mem_multiBodyBoundary {P : ℕ} {Ω : Fin P → Set Vec3} {x : Vec3} :
    x ∈ multiBodyBoundary Ω ↔ ∃ k, x ∈ frontier (Ω k) := mem_iUnion

/-- Exterior domain $E = \mathbb{R}^3 \setminus \overline{\Omega}$ outside the $P$ bodies. -/
def multiBodyExt {P : ℕ} (Ω : Fin P → Set Vec3) : Set Vec3 := (closure (multiBodyUnion Ω))ᶜ

/-- Definitional unfolding of `multiBodyExt`. -/
theorem multiBodyExt_def {P : ℕ} (Ω : Fin P → Set Vec3) :
    multiBodyExt Ω = (closure (multiBodyUnion Ω))ᶜ := rfl

/-- Membership characterization for `multiBodyExt`. -/
@[simp, grind =]
theorem mem_multiBodyExt {P : ℕ} {Ω : Fin P → Set Vec3} {x : Vec3} :
    x ∈ multiBodyExt Ω ↔ x ∉ closure (multiBodyUnion Ω) := Iff.rfl

/-- Nonempty bounded open domains $\Omega^{(k)} \subset \mathbb{R}^3$ with disjoint closures. -/
def IsDisjointBoundedBodies {P : ℕ} (Ω : Fin P → Set Vec3) : Prop :=
  (∀ k, IsOpen (Ω k)) ∧ (∀ k, Bornology.IsBounded (Ω k)) ∧
    (∀ k, (Ω k).Nonempty) ∧ Pairwise fun k₁ k₂ ↦ Disjoint (closure (Ω k₁)) (closure (Ω k₂))

/-- Definitional equality for `IsDisjointBoundedBodies`. -/
theorem isDisjointBoundedBodies_def {P : ℕ} (Ω : Fin P → Set Vec3) :
    IsDisjointBoundedBodies Ω = ((∀ k, IsOpen (Ω k)) ∧ (∀ k, Bornology.IsBounded (Ω k)) ∧
      (∀ k, (Ω k).Nonempty) ∧ Pairwise fun k₁ k₂ ↦ Disjoint (closure (Ω k₁)) (closure (Ω k₂))) :=
  rfl

/-- Equivalence characterization of `IsDisjointBoundedBodies`. -/
@[simp, grind =]
theorem isDisjointBoundedBodies_iff {P : ℕ} {Ω : Fin P → Set Vec3} :
    IsDisjointBoundedBodies Ω ↔ (∀ k, IsOpen (Ω k)) ∧ (∀ k, Bornology.IsBounded (Ω k)) ∧
      (∀ k, (Ω k).Nonempty) ∧ Pairwise fun k₁ k₂ ↦ Disjoint (closure (Ω k₁)) (closure (Ω k₂)) :=
  Iff.rfl

/-- The closure of `multiBodyUnion Ω` equals the union of individual closures. -/
theorem closure_multiBodyUnion {P : ℕ} (Ω : Fin P → Set Vec3) :
    closure (multiBodyUnion Ω) = ⋃ k, closure (Ω k) := closure_iUnion_of_finite Ω

/-- The exterior domain `multiBodyExt Ω` is open in $\mathbb{R}^3$. -/
theorem isOpen_multiBodyExt {P : ℕ} (Ω : Fin P → Set Vec3) : IsOpen (multiBodyExt Ω) :=
  isClosed_closure.isOpen_compl

/-- Exterior points $x \in \mathbb{R}^3 \setminus \overline{\Omega}$ are distinct from interior
points $y \in \Omega^{(k)}$. -/
theorem not_mem_closure_of_mem_multiBodyExt {P : ℕ} {Ω : Fin P → Set Vec3} {x y : Vec3}
    (hx : x ∈ multiBodyExt Ω) {k : Fin P} (hy : y ∈ Ω k) : x ≠ y := by
  rintro rfl; exact hx (by rw [closure_multiBodyUnion, mem_iUnion]; exact ⟨k, subset_closure hy⟩)

/-- Concrete multi-sphere family $\Omega^{(k)} = B(c^{(k)}, R^{(k)}) \subset \mathbb{R}^3$. -/
def sphereBodies {P : ℕ} (c : Fin P → Vec3) (R : Fin P → ℝ) (k : Fin P) : Set Vec3 :=
  Metric.ball (c k) (R k)

/-- Definitional unfolding of `sphereBodies`. -/
theorem sphereBodies_def {P : ℕ} (c : Fin P → Vec3) (R : Fin P → ℝ) (k : Fin P) :
    sphereBodies c R k = Metric.ball (c k) (R k) := rfl

/-- Well-separated open Euclidean balls of positive radii satisfy `IsDisjointBoundedBodies`. -/
theorem isDisjointBoundedBodies_sphereBodies {P : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ}
    (hR : ∀ k, 0 < R k) (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂)) :
    IsDisjointBoundedBodies (sphereBodies c R) := by
  refine ⟨fun _ ↦ Metric.isOpen_ball, fun _ ↦ Metric.isBounded_ball,
    fun k ↦ Metric.nonempty_ball.mpr (hR k), fun k₁ k₂ hk ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦ ?_⟩
  have d₁ := mem_closedBall.mp (closure_ball_subset_closedBall h₁)
  have d₂ := mem_closedBall.mp (closure_ball_subset_closedBall h₂)
  rw [dist_comm x (c k₁)] at d₁; linarith [dist_triangle (c k₁) x (c k₂), hsep hk]

/-- Any point in sphere ball $k' \ne k$ satisfies $R^{(k)} < \mathrm{dist}(y, c^{(k)})$. -/
theorem lt_dist_of_mem_other_sphereBody {P : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ}
    (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂)) {k k' : Fin P} (hk : k ≠ k')
    {y : Vec3} (hy : y ∈ Metric.ball (c k') (R k')) : R k < dist y (c k) := by
  rw [dist_comm y (c k)]
  linarith [dist_triangle (c k) y (c k'), hsep hk, Metric.mem_ball.mp hy]

/-! ### Continuous exterior Laplace Dirichlet, capacitance, and elastance formulations -/

/-- Classical solution predicate for the exterior Laplace Dirichlet BVP on `multiBodyExt Ω`. -/
def IsExteriorLaplaceDirichletSol {P : ℕ} (Ω : Fin P → Set Vec3) (η u : Vec3 → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u (multiBodyExt Ω) ∧
    (∀ k, ∀ x ∈ frontier (Ω k), u x = η x) ∧ Filter.Tendsto u (Filter.cocompact Vec3) (nhds 0)

/-- Definitional equality for `IsExteriorLaplaceDirichletSol`. -/
theorem isExteriorLaplaceDirichletSol_def {P : ℕ} (Ω : Fin P → Set Vec3) (η u : Vec3 → ℝ) :
    IsExteriorLaplaceDirichletSol Ω η u = (InnerProductSpace.HarmonicOnNhd u (multiBodyExt Ω) ∧
      (∀ k, ∀ x ∈ frontier (Ω k), u x = η x) ∧ Filter.Tendsto u (Filter.cocompact Vec3) (nhds 0)) :=
  rfl

/-- Equivalence characterization of `IsExteriorLaplaceDirichletSol`. -/
@[simp, grind =]
theorem isExteriorLaplaceDirichletSol_iff {P : ℕ} {Ω : Fin P → Set Vec3} {η u : Vec3 → ℝ} :
    IsExteriorLaplaceDirichletSol Ω η u ↔ InnerProductSpace.HarmonicOnNhd u (multiBodyExt Ω) ∧
      (∀ k, ∀ x ∈ frontier (Ω k), u x = η x) ∧ Filter.Tendsto u (Filter.cocompact Vec3) (nhds 0) :=
  Iff.rfl

/-- Predicate asserting that $u$ takes constant voltage $\phi^{(k)}$ on $\partial\Omega^{(k)}$. -/
def IsConstBoundaryPotential {P : ℕ} (Ω : Fin P → Set Vec3) (φ : Fin P → ℝ) (u : Vec3 → ℝ) : Prop :=
  ∀ k, ∀ x ∈ frontier (Ω k), u x = φ k

/-- Definitional equality for `IsConstBoundaryPotential`. -/
theorem isConstBoundaryPotential_def {P : ℕ} (Ω : Fin P → Set Vec3) (φ : Fin P → ℝ)
    (u : Vec3 → ℝ) : IsConstBoundaryPotential Ω φ u = (∀ k, ∀ x ∈ frontier (Ω k), u x = φ k) := rfl

/-- Equivalence characterization of `IsConstBoundaryPotential`. -/
@[simp, grind =]
theorem isConstBoundaryPotential_iff {P : ℕ} {Ω : Fin P → Set Vec3} {φ : Fin P → ℝ}
    {u : Vec3 → ℝ} : IsConstBoundaryPotential Ω φ u ↔ ∀ k, ∀ x ∈ frontier (Ω k), u x = φ k :=
  Iff.rfl

/-- Spherical net-charge surface integral
$q = -\int_{\partial B(c, R)} (\mathbf{n} \cdot \nabla u)\,\mathrm{d}S$. -/
def sphereNetCharge (c : Vec3) (R : ℝ) (u : Vec3 → ℝ) : ℝ :=
  -(R ^ 2 * ∫ z : Metric.sphere (0 : Vec3) 1,
    fderiv ℝ u (c + R • (z : Vec3)) (z : Vec3) ∂(MeasureTheory.volume : Measure Vec3).toSphere)

/-- Definitional unfolding of `sphereNetCharge`. -/
theorem sphereNetCharge_def (c : Vec3) (R : ℝ) (u : Vec3 → ℝ) :
    sphereNetCharge c R u = -(R ^ 2 * ∫ z : Metric.sphere (0 : Vec3) 1,
      fderiv ℝ u (c + R • (z : Vec3)) (z : Vec3)
      ∂(MeasureTheory.volume : Measure Vec3).toSphere) := rfl

/-- Homogeneity of `sphereNetCharge` under real scalar multiplication. -/
theorem sphereNetCharge_smul (c : Vec3) (R a : ℝ) (u : Vec3 → ℝ) :
    sphereNetCharge c R (a • u) = a * sphereNetCharge c R u := by
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1, fderiv ℝ (a • u) (c + R • (z : Vec3)) (z : Vec3) =
      a * fderiv ℝ u (c + R • (z : Vec3)) (z : Vec3) := fun z ↦ by
    rw [fderiv_const_smul_field]; rfl
  rw [sphereNetCharge_def, sphereNetCharge_def]; simp_rw [hpt]; rw [integral_const_mul]; ring

private lemma sphere_shift_mem {c : Vec3} {R : ℝ} {U : Set Vec3} (hsph : Metric.sphere c |R| ⊆ U)
    (z : Metric.sphere (0 : Vec3) 1) : c + R • (z : Vec3) ∈ U :=
  hsph (by rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere z,
    mul_one, Real.norm_eq_abs])

private lemma sphere_subset_compl_singleton {c y : Vec3} {R : ℝ} (hR : 0 < R) (hne : dist y c ≠ R) :
    Metric.sphere c |R| ⊆ ({y}ᶜ : Set Vec3) := by
  rw [abs_of_pos hR]; intro x hx hxy; rw [mem_singleton_iff] at hxy; subst hxy
  exact hne (mem_sphere.mp hx)

private lemma sphere_subset_compl_proxies {P N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ}
    (hR : ∀ k, 0 < R k) (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k)) (k : Fin P) :
    IsOpen (⋂ (k' : Fin P) (j : Fin N), ({Y k' j}ᶜ : Set Vec3)) ∧
      Metric.sphere (c k) |R k| ⊆ ⋂ (k' : Fin P) (j : Fin N), ({Y k' j}ᶜ : Set Vec3) := by
  refine ⟨isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_compl_singleton,
    ?_⟩
  rw [abs_of_pos (hR k)]; intro x hx; simp only [mem_iInter, mem_compl_singleton_iff]
  intro k' j hxy; subst hxy
  rcases eq_or_ne k k' with rfl | hne
  · exact (Metric.mem_ball.mp (hY k j)).ne (mem_sphere.mp hx)
  · exact (lt_dist_of_mem_other_sphereBody hsep hne (hY k' j)).ne' (mem_sphere.mp hx)

private lemma integrable_toSphere_finset_sum {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) {f : ι → Metric.sphere (0 : Vec3) 1 → E}
    (hf : ∀ i ∈ s, Integrable (f i) (volume : Measure Vec3).toSphere) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) (volume : Measure Vec3).toSphere := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_toSphere_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → Metric.sphere (0 : Vec3) 1 → E}
    (hf : ∀ i ∈ s, Integrable (f i) (volume : Measure Vec3).toSphere) :
    (∫ z : Metric.sphere (0 : Vec3) 1, ∑ i ∈ s, f i z ∂(volume : Measure Vec3).toSphere) =
      ∑ i ∈ s, ∫ z : Metric.sphere (0 : Vec3) 1, f i z ∂(volume : Measure Vec3).toSphere := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, Integrable (f i) (volume : Measure Vec3).toSphere :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_toSphere_finset_sum s hfs),
      ih hfs]

/-- Finite-sum linearity of `sphereNetCharge` on an open neighborhood of the sphere. -/
theorem sphereNetCharge_sum {ι : Type*} (s : Finset ι) {c : Vec3} {R : ℝ} {U : Set Vec3}
    (hU : IsOpen U) (hsph : Metric.sphere c |R| ⊆ U) (u : ι → Vec3 → ℝ)
    (hu : ∀ i ∈ s, ContDiffOn ℝ 1 (u i) U) :
    sphereNetCharge c R (fun x ↦ ∑ i ∈ s, u i x) = ∑ i ∈ s, sphereNetCharge c R (u i) := by
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      fderiv ℝ (fun x ↦ ∑ i ∈ s, u i x) (c + R • (z : Vec3)) (z : Vec3) =
        ∑ i ∈ s, fderiv ℝ (u i) (c + R • (z : Vec3)) (z : Vec3) := fun z ↦ by
    rw [fderiv_fun_sum fun i hi ↦
      ((hu i hi).contDiffAt (hU.mem_nhds (sphere_shift_mem hsph z))).differentiableAt one_ne_zero]
    simp
  have hint : ∀ i ∈ s, Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
      fderiv ℝ (u i) (c + R • (z : Vec3)) (z : Vec3)) (volume : Measure Vec3).toSphere :=
    fun i hi ↦
      (((hu i hi).continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous
        (continuous_const.add (continuous_subtype_val.const_smul R))
        (sphere_shift_mem hsph) |>.clm_apply continuous_subtype_val).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp only [sphereNetCharge_def]; simp_rw [hpt]
  rw [integral_toSphere_finset_sum s hint, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-! ### Three-dimensional Laplace fundamental solution and MFS potentials -/

/-- Three-dimensional Laplace fundamental solution $G(x, y) = \frac{1}{4\pi \|x - y\|}$ via
`TauCeti.newtonianKernel 3`. -/
def laplaceKernel3D (x y : Vec3) : ℝ := TauCeti.newtonianKernel 3 (x - y)

/-- Definitional unfolding of `laplaceKernel3D`. -/
theorem laplaceKernel3D_def (x y : Vec3) :
    laplaceKernel3D x y = TauCeti.newtonianKernel 3 (x - y) := rfl

/-- Symmetry $G(x, y) = G(y, x)$ of `laplaceKernel3D`. -/
theorem laplaceKernel3D_comm (x y : Vec3) : laplaceKernel3D x y = laplaceKernel3D y x :=
  TauCeti.newtonianKernel_sub_comm 3 x y

/-- Diagonal vanishing $G(x, x) = 0$ of the totalized Laplace kernel. -/
@[simp, grind =]
theorem laplaceKernel3D_self (x : Vec3) : laplaceKernel3D x x = 0 := by
  rw [laplaceKernel3D_def, sub_self, TauCeti.newtonianKernel_zero]

/-- Explicit formula $G(x, y) = \frac{1}{4\pi \|x - y\|}$ for $x \ne y$. -/
theorem laplaceKernel3D_eq_inv_four_pi_norm {x y : Vec3} (hxy : x ≠ y) :
    laplaceKernel3D x y = 1 / (4 * Real.pi * ‖x - y‖) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [laplaceKernel3D_def, TauCeti.newtonianKernel_three]; field_simp [hpos.ne', Real.pi_ne_zero]

/-- Positive dilation scaling $G(\kappa x, \kappa y) = \kappa^{-1} G(x, y)$ for $\kappa > 0$. -/
theorem laplaceKernel3D_smul_pos {κ : ℝ} (hκ : 0 < κ) (x y : Vec3) :
    laplaceKernel3D (κ • x) (κ • y) = κ⁻¹ * laplaceKernel3D x y := by
  rw [laplaceKernel3D_def, laplaceKernel3D_def, ← smul_sub, TauCeti.newtonianKernel_smul,
    Real.norm_of_nonneg hκ.le, show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

/-- Away from $y$, `x ↦ laplaceKernel3D x y` is harmonic at $x$. -/
theorem harmonicAt_laplaceKernel3D {x y : Vec3} (hxy : x ≠ y) :
    InnerProductSpace.HarmonicAt (fun z ↦ laplaceKernel3D z y) x :=
  TauCeti.harmonicAt_newtonianKernel_sub 3 hxy

/-- Far-field decay $\lim_{\|x\| \to \infty} G(x, y) = 0$ along the cocompact filter. -/
theorem tendsto_laplaceKernel3D_cocompact (y : Vec3) :
    Filter.Tendsto (fun x ↦ laplaceKernel3D x y) (Filter.cocompact Vec3) (nhds 0) := by
  have hnorm_sub : Tendsto (fun x : Vec3 ↦ ‖x - y‖) (cocompact Vec3) atTop :=
    tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x y)
      (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
  have h := tendsto_inv_atTop_zero.comp
    (hnorm_sub.const_mul_atTop (by positivity : 0 < 4 * Real.pi))
  exact h.congr fun x ↦ by
    rw [Function.comp_apply, laplaceKernel3D_def, TauCeti.newtonianKernel_three]

/-- Single-body Laplace MFS potential $\sum_j \alpha_j G(x, y_j)$. -/
def laplaceBodyPotential {N : ℕ} (Y : Fin N → Vec3) (α : Fin N → ℝ) (x : Vec3) : ℝ :=
  ∑ j : Fin N, α j * laplaceKernel3D x (Y j)

/-- Definitional unfolding of `laplaceBodyPotential`. -/
theorem laplaceBodyPotential_def {N : ℕ} (Y : Fin N → Vec3) (α : Fin N → ℝ) (x : Vec3) :
    laplaceBodyPotential Y α x = ∑ j : Fin N, α j * laplaceKernel3D x (Y j) := rfl

/-- Multi-body Laplace MFS potential $\sum_{k=1}^P \sum_{j=1}^N \alpha_j^{(k)} G(x, y_j^{(k)})$. -/
def laplaceMfsPotential {P N : ℕ} (Y : Fin P → Fin N → Vec3) (α : Fin P → Fin N → ℝ) (x : Vec3) :
    ℝ := ∑ k : Fin P, laplaceBodyPotential (Y k) (α k) x

/-- Definitional unfolding of `laplaceMfsPotential`. -/
theorem laplaceMfsPotential_def {P N : ℕ} (Y : Fin P → Fin N → Vec3) (α : Fin P → Fin N → ℝ)
    (x : Vec3) : laplaceMfsPotential Y α x = ∑ k : Fin P, laplaceBodyPotential (Y k) (α k) x := rfl

private lemma harmonicAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ} {x : Vec3}
    (hf : ∀ i ∈ s, HarmonicAt (f i) x) : HarmonicAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_zero_finset_sum {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [← add_zero (0 : E)]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- When $y_j^{(k)} \in \Omega^{(k)}$, `laplaceMfsPotential Y α` is harmonic in a neighborhood of
`multiBodyExt Ω`. -/
theorem harmonicOnNhd_laplaceMfsPotential {P N : ℕ} {Ω : Fin P → Set Vec3}
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Ω k) (α : Fin P → Fin N → ℝ) :
    InnerProductSpace.HarmonicOnNhd (laplaceMfsPotential Y α) (multiBodyExt Ω) := fun _ hx ↦
  harmonicAt_finset_sum Finset.univ fun k _ ↦
    harmonicAt_finset_sum Finset.univ fun j _ ↦
      (harmonicAt_laplaceKernel3D (not_mem_closure_of_mem_multiBodyExt hx (hY k j))).const_smul

/-- Pointwise vanishing $\Delta u(x) = 0$ of `laplaceMfsPotential Y α` on `multiBodyExt Ω`. -/
theorem laplacian_laplaceMfsPotential_eq_zero {P N : ℕ} {Ω : Fin P → Set Vec3}
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Ω k) (α : Fin P → Fin N → ℝ)
    {x : Vec3} (hx : x ∈ multiBodyExt Ω) : Δ (laplaceMfsPotential Y α) x = 0 :=
  (harmonicOnNhd_laplaceMfsPotential hY α x hx).2.self_of_nhds

/-- Far-field decay $\lim_{\|x\| \to \infty} u(x) = 0$ of `laplaceMfsPotential Y α`. -/
theorem tendsto_laplaceMfsPotential_cocompact {P N : ℕ} (Y : Fin P → Fin N → Vec3)
    (α : Fin P → Fin N → ℝ) :
    Filter.Tendsto (laplaceMfsPotential Y α) (Filter.cocompact Vec3) (nhds 0) :=
  tendsto_zero_finset_sum Finset.univ fun k _ ↦
    tendsto_zero_finset_sum Finset.univ fun j _ ↦ by
      rw [← mul_zero (α k j)]; exact (tendsto_laplaceKernel3D_cocompact (Y k j)).const_mul (α k j)

/-! ### Unified spherical flux laws for degree-$(-3)$ homogeneous radial pole fields -/

private lemma sphere_three_area :
    (volume : Measure Vec3).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    ← TauCeti.PDE.unitSphereArea_def, TauCeti.PDE.unitSphereArea_three]

private lemma pointwiseDiv_homogNegThree_smul_sub {ψ : Vec3 → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 ψ ({0}ᶜ : Set Vec3))
    (hψ_hom : ∀ s : ℝ, 0 < s → ∀ q : Vec3, ψ (s • q) = s⁻¹ ^ 3 * ψ q)
    {p z : Vec3} (hz : z ≠ p) :
    TauCeti.PDE.pointwiseDiv (fun w : Vec3 ↦ ψ (w - p) • (w - p)) z = 0 := by
  set q := z - p
  have hq : q ≠ 0 := sub_ne_zero.mpr hz
  have hdiff_ψ : DifferentiableAt ℝ ψ q := (hψ_cd.contDiffAt
    (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hq))).differentiableAt one_ne_zero
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ ψ (t • q)) (fderiv ℝ ψ q q) 1 := by
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ q) ((1 : ℝ) • q) := by
      rw [one_smul]; exact hdiff_ψ.hasFDerivAt
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using
      (h1.comp (1 : ℝ) ((hasFDerivAt_id (1 : ℝ)).smul_const q)).hasDerivAt
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ t ^ (-3 : ℝ) * ψ q) (-3 * ψ q) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl one_ne_zero)).mul_const (ψ q)
  have hev : (fun t : ℝ ↦ ψ (t • q)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t ^ (-3 : ℝ) * ψ q := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    rw [hψ_hom t ht q, Real.rpow_neg ht.le, Real.rpow_ofNat, inv_pow]
  have heuler : fderiv ℝ ψ q q = -3 * ψ q := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_comp_sub (f := fun r : Vec3 ↦ ψ r • r),
    ← TauCeti.PDE.pointwiseDiv_apply]
  change TauCeti.PDE.pointwiseDiv (fun r : Vec3 ↦ ψ r • id r) q = 0
  rw [TauCeti.PDE.pointwiseDiv_smul hdiff_ψ differentiableAt_id, inner_gradient_left, id_eq, heuler,
    TauCeti.PDE.pointwiseDiv_id, finrank_euclideanSpace_fin, Nat.cast_ofNat]; ring

private lemma sphereFlux_homogNegThree_of_lt {ψ : Vec3 → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 ψ ({0}ᶜ : Set Vec3))
    (hψ_hom : ∀ s : ℝ, 0 < s → ∀ q : Vec3, ψ (s • q) = s⁻¹ ^ 3 * ψ q)
    {p : Vec3} {R : ℝ} (hR : 0 < R) (hpR : ‖p‖ < R) :
    R ^ 2 * (∫ z : Metric.sphere (0 : Vec3) 1,
        ⟪ψ (R • (z : Vec3) - p) • (R • (z : Vec3) - p), (z : Vec3)⟫_ℝ
        ∂(volume : Measure Vec3).toSphere) =
      ∫ z : Metric.sphere (0 : Vec3) 1, ψ (z : Vec3) ∂(volume : Measure Vec3).toSphere := by
  let a : ℝ := (‖p‖ + R) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [norm_nonneg p]
  have ha_R : a < R := by dsimp [a]; linarith
  have hp_a : ‖p‖ < a := by dsimp [a]; linarith
  let W : Vec3 → Vec3 := fun w ↦ ψ (w - p) • (w - p)
  have hmaps : MapsTo (fun w : Vec3 ↦ w - p) {w | a < ‖w‖} ({0}ᶜ : Set Vec3) := fun w hw ↦
    mem_compl_singleton_iff.mpr (sub_ne_zero.mpr fun hwp ↦ by
      rw [hwp] at hw; exact absurd hw (not_lt.mpr hp_a.le))
  have hW_cd : ContDiffOn ℝ 1 W {w | a < ‖w‖} :=
    (hψ_cd.comp (contDiffOn_id.sub contDiffOn_const) hmaps).smul
      (contDiffOn_id.sub contDiffOn_const)
  have hconst : ∀ s, R ≤ s →
      s ^ 2 * (∫ z : Metric.sphere (0 : Vec3) 1,
          ⟪W (s • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) =
        R ^ 2 * (∫ z : Metric.sphere (0 : Vec3) 1,
          ⟪W (R • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) := fun s hRs ↦ by
    have hann := TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three ha_pos ha_R hRs hW_cd
    have hzero : (∫ x in {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ s}, TauCeti.PDE.pointwiseDiv W x) = 0 :=
      (setIntegral_congr_fun (TauCeti.PDE.isClosed_annulus R s).measurableSet fun x hx ↦
        pointwiseDiv_homogNegThree_smul_sub hψ_cd hψ_hom fun hxp ↦ by
          rw [hxp] at hx; linarith [hx.1]).trans (integral_zero _ _)
    linarith
  let K : Set Vec3 := {q | (1 / 2 : ℝ) ≤ ‖q‖ ∧ ‖q‖ ≤ 2}
  have hK_sub : K ⊆ ({0}ᶜ : Set Vec3) := fun q hq hq0 ↦ by
    rw [mem_singleton_iff] at hq0; subst hq0; have h12 := hq.1; simp at h12; linarith
  obtain ⟨B, hB⟩ := (TauCeti.PDE.isCompact_annulus (1 / 2) 2).exists_bound_of_continuousOn
    (hψ_cd.continuousOn.mono hK_sub)
  have hmem_K : ∀ {s : ℝ}, 2 * (‖p‖ + 1) < s → ∀ z : Metric.sphere (0 : Vec3) 1,
      (z : Vec3) - s⁻¹ • p ∈ K := fun {s} hs z ↦ by
    have hs_pos : 0 < s := by linarith [norm_nonneg p]
    have hsp : ‖s⁻¹ • p‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_le_iff₀ hs_pos]
      linarith
    refine ⟨by have hlb := norm_sub_norm_le (z : Vec3) (s⁻¹ • p)
               rw [norm_eq_of_mem_sphere z] at hlb; linarith,
      (norm_sub_le _ _).trans (by rw [norm_eq_of_mem_sphere z]; linarith)⟩
  have hrew : (fun s : ℝ ↦ s ^ 2 * ∫ z : Metric.sphere (0 : Vec3) 1,
      ⟪W (s • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) =ᶠ[atTop]
      fun s : ℝ ↦ ∫ z : Metric.sphere (0 : Vec3) 1,
        ψ ((z : Vec3) - s⁻¹ • p) * ⟪(z : Vec3) - s⁻¹ • p, (z : Vec3)⟫_ℝ
        ∂(volume : Measure Vec3).toSphere := by
    filter_upwards [eventually_gt_atTop (max R (2 * (‖p‖ + 1)))] with s hs
    have hs_pos : 0 < s := hR.trans (lt_of_le_of_lt (le_max_left _ _) hs)
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hdiff : s • (z : Vec3) - p = s • ((z : Vec3) - s⁻¹ • p) := by
      rw [smul_sub, smul_inv_smul₀ hs_pos.ne']
    dsimp only [W]; rw [hdiff, hψ_hom s hs_pos, real_inner_smul_left, real_inner_smul_left]
    field_simp [hs_pos.ne']
  have hlim : Tendsto (fun s : ℝ ↦ ∫ z : Metric.sphere (0 : Vec3) 1,
      ψ ((z : Vec3) - s⁻¹ • p) * ⟪(z : Vec3) - s⁻¹ • p, (z : Vec3)⟫_ℝ
      ∂(volume : Measure Vec3).toSphere) atTop
      (𝓝 (∫ z : Metric.sphere (0 : Vec3) 1, ψ (z : Vec3) ∂(volume : Measure Vec3).toSphere)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ 2 * |B|) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop (2 * (‖p‖ + 1))] with s hs
      have hsub_c : Continuous fun z : Metric.sphere (0 : Vec3) 1 ↦ (z : Vec3) - s⁻¹ • p :=
        continuous_subtype_val.sub continuous_const
      exact ((hψ_cd.continuousOn.comp_continuous hsub_c fun z ↦
        hK_sub (hmem_K hs z)).mul (hsub_c.inner continuous_subtype_val)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (2 * (‖p‖ + 1))] with s hs
      refine ae_of_all _ fun z ↦ ?_
      have hzK := hmem_K hs z; rw [Real.norm_eq_abs, abs_mul]
      have h1 : |ψ ((z : Vec3) - s⁻¹ • p)| ≤ |B| := (hB _ hzK).trans (le_abs_self B)
      have h2 : |⟪(z : Vec3) - s⁻¹ • p, (z : Vec3)⟫_ℝ| ≤ 2 :=
        (abs_real_inner_le_norm _ _).trans (by rw [norm_eq_of_mem_sphere z, mul_one]; exact hzK.2)
      nlinarith [abs_nonneg (ψ ((z : Vec3) - s⁻¹ • p)), abs_nonneg B]
    · refine ae_of_all _ fun z ↦ ?_
      have hz0 : (z : Vec3) ≠ 0 := by
        intro h0; have := norm_eq_of_mem_sphere z; rw [h0, norm_zero] at this; norm_num at this
      have hsub_t := (tendsto_const_nhds (x := (z : Vec3))).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const p)
      rw [zero_smul, sub_zero] at hsub_t
      have hψ_at : ContinuousAt ψ (z : Vec3) := hψ_cd.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hz0))
      have hm1 : ψ (z : Vec3) * ⟪(z : Vec3), (z : Vec3)⟫_ℝ = ψ (z : Vec3) := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow, mul_one]
      rw [← hm1]
      exact (hψ_at.tendsto.comp hsub_t).mul (hsub_t.inner (tendsto_const_nhds (x := (z : Vec3))))
  exact tendsto_const_nhds_iff.mp
    ((hlim.congr' hrew.symm).congr' ((eventually_ge_atTop R).mono fun s hs ↦ hconst s hs))

private lemma sphereFlux_homogNegThree_of_gt {ψ : Vec3 → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 ψ ({0}ᶜ : Set Vec3))
    (hψ_hom : ∀ s : ℝ, 0 < s → ∀ q : Vec3, ψ (s • q) = s⁻¹ ^ 3 * ψ q)
    {p : Vec3} {R : ℝ} (hR : 0 < R) (hpR : R < ‖p‖) :
    R ^ 2 * (∫ z : Metric.sphere (0 : Vec3) 1,
        ⟪ψ (R • (z : Vec3) - p) • (R • (z : Vec3) - p), (z : Vec3)⟫_ℝ
        ∂(volume : Measure Vec3).toSphere) = 0 := by
  let W : Vec3 → Vec3 := fun w ↦ ψ (w - p) • (w - p)
  have hmaps_ball : MapsTo (fun w : Vec3 ↦ w - p) (Metric.ball 0 ‖p‖) ({0}ᶜ : Set Vec3) :=
    fun w hw ↦ mem_compl_singleton_iff.mpr (sub_ne_zero.mpr fun hwp ↦ by
      rw [hwp] at hw; exact (lt_irrefl ‖p‖) (mem_ball_zero_iff.mp hw))
  have hW_cd : ContDiffOn ℝ 1 W (Metric.ball 0 ‖p‖) :=
    (hψ_cd.comp (contDiffOn_id.sub contDiffOn_const) hmaps_ball).smul
      (contDiffOn_id.sub contDiffOn_const)
  obtain ⟨Φ, hΦ_cd, -, hΦ_one_nhds, -, htsupp⟩ :=
    (isCompact_closedBall (0 : Vec3) R).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball hpR)
  let W₁ : Vec3 → Vec3 := fun z ↦ Φ z • W z
  have hW₁_cd : ContDiff ℝ 1 W₁ :=
    hW_cd.contDiff_smul_of_tsupport_subset Metric.isOpen_ball (hΦ_cd.of_le (by simp)).contDiffOn
      htsupp
  have hW₁_eq_nhds : ∀ z ∈ Metric.closedBall (0 : Vec3) R, W₁ =ᶠ[𝓝 z] W := fun z hz ↦ by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hΦ_one_nhds hz)] with w hw
    dsimp only [W₁]; rw [mem_singleton_iff.mp (mem_preimage.mp hw), one_smul]
  have hΦ_one : ∀ z ∈ Metric.closedBall (0 : Vec3) R, Φ z = 1 :=
    fun z hz ↦ mem_singleton_iff.mp (mem_preimage.mp (interior_subset (hΦ_one_nhds hz)))
  have hconst : ∀ r₁, 0 < r₁ → r₁ ≤ R →
      r₁ ^ 2 * (∫ z : Metric.sphere (0 : Vec3) 1,
          ⟪W (r₁ • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) =
        R ^ 2 * (∫ z : Metric.sphere (0 : Vec3) 1,
          ⟪W (R • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) := by
    intro r₁ hr₁ hr₁R
    have hann := TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three
      (a := r₁ / 2) (by positivity) (by linarith) hr₁R hW₁_cd.contDiffOn
    have hdiv_zero : (∫ x in {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}, TauCeti.PDE.pointwiseDiv W₁ x) = 0 := by
      refine (setIntegral_congr_fun (TauCeti.PDE.isClosed_annulus r₁ R).measurableSet
        fun x hx ↦ ?_).trans (integral_zero _ _)
      rw [TauCeti.PDE.pointwiseDiv_apply,
        (hW₁_eq_nhds x (mem_closedBall_zero_iff.mpr hx.2)).fderiv_eq,
        ← TauCeti.PDE.pointwiseDiv_apply]
      exact pointwiseDiv_homogNegThree_smul_sub hψ_cd hψ_hom fun hxp ↦ by
        rw [hxp] at hx; linarith [hx.2]
    have hsph_eq : ∀ s : ℝ, 0 < s → s ≤ R →
        (∫ z : Metric.sphere (0 : Vec3) 1,
            ⟪W₁ (s • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) =
          ∫ z : Metric.sphere (0 : Vec3) 1,
            ⟪W (s • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere :=
      fun s hs hsR ↦ integral_congr_ae (ae_of_all _ fun z ↦ by
        have hmem : s • (z : Vec3) ∈ Metric.closedBall (0 : Vec3) R := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere z, mul_one,
            Real.norm_of_nonneg hs.le]; exact hsR
        simp [W₁, hΦ_one _ hmem])
    rw [hdiv_zero, hsph_eq R hR le_rfl, hsph_eq r₁ hr₁ hr₁R] at hann; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
    (hW_cd.continuousOn.mono (Metric.closedBall_subset_ball hpR))
  have htend_bd : Tendsto (fun r₁ : ℝ ↦ r₁ ^ 2 * (4 * Real.pi * |M|)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r₁ : ℝ ↦ r₁ ^ 2 * (4 * Real.pi * |M|) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_const_nhds_iff.mp (squeeze_zero_norm' ?_ htend_bd)
  filter_upwards [Ioc_mem_nhdsGT hR] with r₁ ⟨hr₁, hr₁R⟩
  rw [← hconst r₁ hr₁ hr₁R, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hr₁),
    ← Real.norm_eq_abs]
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1, ‖⟪W (r₁ • (z : Vec3)), (z : Vec3)⟫_ℝ‖ ≤ |M| :=
    fun z ↦ by
      rw [Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (W (r₁ • (z : Vec3))) (z : Vec3)
      rw [norm_eq_of_mem_sphere z, mul_one] at hcs
      have hmem : r₁ • (z : Vec3) ∈ Metric.closedBall (0 : Vec3) R := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere z, mul_one,
          Real.norm_of_nonneg hr₁.le]; exact hr₁R
      exact hcs.trans ((hM _ hmem).trans (le_abs_self M))
  have hint := (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_eq
    (by rw [sphere_three_area])
  exact (mul_le_mul_of_nonneg_left hint (sq_nonneg r₁)).trans_eq (by ring)

/-! ### Off-center spherical Gauss's law for `laplaceKernel3D` and `laplaceMfsPotential` -/

private lemma fderiv_laplaceKernel3D_eq_inner (c y : Vec3) (R : ℝ)
    (z : Metric.sphere (0 : Vec3) 1) :
    fderiv ℝ (fun x ↦ laplaceKernel3D x y) (c + R • (z : Vec3)) (z : Vec3) =
      ⟪((-(4 * Real.pi)⁻¹ * (‖R • (z : Vec3) - (y - c)‖ ^ 3)⁻¹)) •
        (R • (z : Vec3) - (y - c)), (z : Vec3)⟫_ℝ := by
  have hvol : volume.real (Metric.ball (0 : Vec3) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]; exact ENNReal.toReal_ofReal (by positivity)
  rw [funext (fun x ↦ laplaceKernel3D_def x y),
    TauCeti.fderiv_newtonianKernel_sub_apply 3 (by decide) (c + R • (z : Vec3)) y (z : Vec3),
    hvol, show c + R • (z : Vec3) - y = R • (z : Vec3) - (y - c) by abel, real_inner_smul_left]
  push_cast; rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]; field_simp [Real.pi_ne_zero]

private lemma contDiffOn_laplacePsi :
    ContDiffOn ℝ 1 (fun q : Vec3 ↦ -(4 * Real.pi)⁻¹ * (‖q‖ ^ 3)⁻¹) ({0}ᶜ : Set Vec3) :=
  fun _ hq ↦ (contDiffAt_const.mul
    (((contDiffAt_norm ℝ (mem_compl_singleton_iff.mp hq)).pow 3).inv
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hq))))).contDiffWithinAt

private lemma homog_laplacePsi (s : ℝ) (hs : 0 < s) (q : Vec3) :
    -(4 * Real.pi)⁻¹ * (‖s • q‖ ^ 3)⁻¹ = s⁻¹ ^ 3 * (-(4 * Real.pi)⁻¹ * (‖q‖ ^ 3)⁻¹) := by
  rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, mul_inv, inv_pow]; ring

/-- **Off-center spherical Gauss's law (interior source).** For $R > 0$ and *any* $y \in B(c, R)$,
the net charge of `x ↦ laplaceKernel3D x y` across $\partial B(c, R)$ equals $1$. -/
theorem sphereNetCharge_laplaceKernel3D_of_mem_ball {c y : Vec3} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ Metric.ball c R) : sphereNetCharge c R (fun x ↦ laplaceKernel3D x y) = 1 := by
  have hpR : ‖y - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
  rw [sphereNetCharge_def]; simp_rw [fderiv_laplaceKernel3D_eq_inner c y R]
  rw [sphereFlux_homogNegThree_of_lt contDiffOn_laplacePsi homog_laplacePsi hR hpR]
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      -(4 * Real.pi)⁻¹ * (‖(z : Vec3)‖ ^ 3)⁻¹ = -(4 * Real.pi)⁻¹ := fun z ↦ by
    rw [norm_eq_of_mem_sphere z, one_pow, inv_one, mul_one]
  simp_rw [hpt]; rw [integral_const, sphere_three_area, smul_eq_mul]; field_simp [Real.pi_ne_zero]

/-- **Off-center spherical Gauss's law (exterior source).** For $R > 0$ and
$R < \mathrm{dist}(y, c)$, the net charge of `x ↦ laplaceKernel3D x y` vanishes. -/
theorem sphereNetCharge_laplaceKernel3D_of_outside_closedBall {c y : Vec3} {R : ℝ} (hR : 0 < R)
    (hy : R < dist y c) : sphereNetCharge c R (fun x ↦ laplaceKernel3D x y) = 0 := by
  have hpR : R < ‖y - c‖ := by simpa [dist_eq_norm] using hy
  rw [sphereNetCharge_def]; simp_rw [fderiv_laplaceKernel3D_eq_inner c y R]
  rw [sphereFlux_homogNegThree_of_gt contDiffOn_laplacePsi homog_laplacePsi hR hpR, neg_zero]

/-- **Multi-sphere MFS net-charge extraction via Gauss's law.** On well-separated spheres with
interior proxy points $y_j^{(k)} \in B(c^{(k)}, R^{(k)})$, `sphereNetCharge` on sphere $k$ equals
$\sum_{j=1}^N \alpha_j^{(k)}$. -/
theorem sphereNetCharge_laplaceMfsPotential {P N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ}
    (hR : ∀ k, 0 < R k) (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k))
    (α : Fin P → Fin N → ℝ) (k : Fin P) :
    sphereNetCharge (c k) (R k) (laplaceMfsPotential Y α) = ∑ j : Fin N, α k j := by
  obtain ⟨hU_open, hsph_U⟩ := sphere_subset_compl_proxies hR hsep hY k
  let U : Set Vec3 := ⋂ (k' : Fin P) (j : Fin N), ({Y k' j}ᶜ : Set Vec3)
  have hterm_cd : ∀ (k' : Fin P) (j : Fin N),
      ContDiffOn ℝ 1 (fun x ↦ α k' j * laplaceKernel3D x (Y k' j)) U := fun k' j x hx ↦ by
    simp only [U, mem_iInter, mem_compl_singleton_iff] at hx
    exact (((harmonicAt_laplaceKernel3D (hx k' j)).1.const_smul (α k' j)).of_le
      (by norm_num)).contDiffWithinAt
  rw [show laplaceMfsPotential Y α = fun x ↦ ∑ k' : Fin P, laplaceBodyPotential (Y k') (α k') x
      from rfl,
    sphereNetCharge_sum Finset.univ hU_open hsph_U (fun k' ↦ laplaceBodyPotential (Y k') (α k'))
      (fun k' _ ↦ ContDiffOn.sum fun j _ ↦ hterm_cd k' j)]
  have hbody_eq : ∀ k' : Fin P, sphereNetCharge (c k) (R k) (laplaceBodyPotential (Y k') (α k')) =
      if k' = k then ∑ j : Fin N, α k j else 0 := fun k' ↦ by
    rw [show laplaceBodyPotential (Y k') (α k') =
        fun x ↦ ∑ j : Fin N, α k' j * laplaceKernel3D x (Y k' j) from rfl,
      sphereNetCharge_sum Finset.univ hU_open hsph_U
        (fun j x ↦ α k' j * laplaceKernel3D x (Y k' j)) (fun j _ ↦ hterm_cd k' j)]
    split_ifs with hk'
    · subst hk'
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change sphereNetCharge (c k') (R k') ((α k' j) • fun x ↦ laplaceKernel3D x (Y k' j)) = _
      rw [sphereNetCharge_smul, sphereNetCharge_laplaceKernel3D_of_mem_ball (hR k') (hY k' j),
        mul_one]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      change sphereNetCharge (c k) (R k) ((α k' j) • fun x ↦ laplaceKernel3D x (Y k' j)) = 0
      rw [sphereNetCharge_smul, sphereNetCharge_laplaceKernel3D_of_outside_closedBall (hR k)
        (lt_dist_of_mem_other_sphereBody hsep (Ne.symm hk') (hY k' j)), mul_zero]
  simp_rw [hbody_eq]; rw [Finset.sum_ite_eq' Finset.univ k]; simp

/-! ### Continuous exterior Stokes Dirichlet BVP and background/slip superposition -/

/-- Classical solution predicate for the exterior Stokes Dirichlet BVP on `multiBodyExt Ω`. -/
def IsExteriorStokesDirichletSol {P : ℕ} (Ω : Fin P → Set Vec3) (μ : ℝ) (g u : Vec3 → Vec3)
    (p : Vec3 → ℝ) : Prop :=
  TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ u p ∧
    (∀ k, ∀ x ∈ frontier (Ω k), u x = g x) ∧ Filter.Tendsto u (Filter.cocompact Vec3) (nhds 0)

/-- Definitional equality for `IsExteriorStokesDirichletSol`. -/
theorem isExteriorStokesDirichletSol_def {P : ℕ} (Ω : Fin P → Set Vec3) (μ : ℝ)
    (g u : Vec3 → Vec3) (p : Vec3 → ℝ) :
    IsExteriorStokesDirichletSol Ω μ g u p =
      (TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ u p ∧
        (∀ k, ∀ x ∈ frontier (Ω k), u x = g x) ∧
        Filter.Tendsto u (Filter.cocompact Vec3) (nhds 0)) := rfl

/-- Equivalence characterization of `IsExteriorStokesDirichletSol`. -/
@[simp, grind =]
theorem isExteriorStokesDirichletSol_iff {P : ℕ} {Ω : Fin P → Set Vec3} {μ : ℝ}
    {g u : Vec3 → Vec3} {p : Vec3 → ℝ} :
    IsExteriorStokesDirichletSol Ω μ g u p ↔
      TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ u p ∧
        (∀ k, ∀ x ∈ frontier (Ω k), u x = g x) ∧
        Filter.Tendsto u (Filter.cocompact Vec3) (nhds 0) := Iff.rfl

/-- **Background-flow and active-slip superposition.** Superposing a whole-space homogeneous Stokes
flow $(u_\infty, p_\infty)$ with a disturbance solution for boundary data
$g_{\mathrm{rbm}} + u_{\mathrm{slip}} - u_\infty$ yields an exterior Stokes flow matching
$g_{\mathrm{rbm}} + u_{\mathrm{slip}}$ on $\partial\Omega^{(k)}$ and approaching $u_\infty$ at
infinity. -/
theorem isHomogeneousStokesOn_add_background_and_slip {P : ℕ} {Ω : Fin P → Set Vec3} {μ : ℝ}
    {g_rbm u_slip u_inf u : Vec3 → Vec3} {p_inf p : Vec3 → ℝ}
    (hinf : TauCeti.PDE.IsHomogeneousStokesOn Set.univ μ u_inf p_inf)
    (hsol : IsExteriorStokesDirichletSol Ω μ (fun x ↦ g_rbm x + u_slip x - u_inf x) u p) :
    TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ (u + u_inf) (p + p_inf) ∧
      (∀ k, ∀ x ∈ frontier (Ω k), (u + u_inf) x = g_rbm x + u_slip x) ∧
      Filter.Tendsto ((u + u_inf) - u_inf) (Filter.cocompact Vec3) (nhds 0) := by
  have hsum : TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ (u + u_inf) (p + p_inf) := by
    rw [TauCeti.PDE.isHomogeneousStokesOn_iff]
    have h0 := (TauCeti.PDE.isHomogeneousStokesOn_iff.mp hsol.1).add (isOpen_multiBodyExt Ω)
      (TauCeti.PDE.isHomogeneousStokesOn_iff.mp (hinf.mono (Set.subset_univ _)))
    rwa [add_zero] at h0
  refine ⟨hsum, fun k x hx ↦ ?_, by rw [add_sub_cancel_right]; exact hsol.2.2⟩
  simp only [Pi.add_apply, hsol.2.1 k x hx, sub_add_cancel]

/-! ### Three-dimensional Stokeslet matrix, pressure kernel, and MFS fields -/

/-- Three-dimensional Stokeslet $3 \times 3$ matrix tensor
$G(x, y) = \frac{1}{8\pi \mu \|x - y\|}\left(I_3 + \frac{(x - y)(x - y)^T}{\|x - y\|^2}\right)$
($0$ on $x = y$). -/
def stokesletMatrix (μ : ℝ) (x y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  if x = y then 0 else (8 * Real.pi * μ * ‖x - y‖)⁻¹ •
    (1 + (‖x - y‖ ^ 2)⁻¹ • Matrix.vecMulVec (x - y).ofLp (x - y).ofLp)

/-- Definitional unfolding of `stokesletMatrix`. -/
theorem stokesletMatrix_def (μ : ℝ) (x y : Vec3) :
    stokesletMatrix μ x y = if x = y then 0 else (8 * Real.pi * μ * ‖x - y‖)⁻¹ •
      (1 + (‖x - y‖ ^ 2)⁻¹ • Matrix.vecMulVec (x - y).ofLp (x - y).ofLp) := rfl

/-- On the diagonal $x = y$, `stokesletMatrix` evaluates to $0$. -/
@[simp, grind =]
theorem stokesletMatrix_self (μ : ℝ) (x : Vec3) : stokesletMatrix μ x x = 0 := by
  simp [stokesletMatrix_def]

/-- Off-diagonal formula for `stokesletMatrix` ($x \ne y$). -/
theorem stokesletMatrix_of_ne (μ : ℝ) {x y : Vec3} (hxy : x ≠ y) :
    stokesletMatrix μ x y = (8 * Real.pi * μ * ‖x - y‖)⁻¹ •
      (1 + (‖x - y‖ ^ 2)⁻¹ • Matrix.vecMulVec (x - y).ofLp (x - y).ofLp) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hxy

/-- Symmetry $(G(x, y))^T = G(x, y)$ of `stokesletMatrix`. -/
theorem transpose_stokesletMatrix (μ : ℝ) (x y : Vec3) :
    (stokesletMatrix μ x y)ᵀ = stokesletMatrix μ x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hvmv : (Matrix.vecMulVec (x - y).ofLp (x - y).ofLp)ᵀ =
        Matrix.vecMulVec (x - y).ofLp (x - y).ofLp := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [stokesletMatrix_of_ne μ hxy, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_smul, hvmv]

/-- Three-dimensional Stokes pressure vector kernel $\Pi(x, y) = \frac{2 (x - y)}{\|x - y\|^3}$. -/
def pressureKernel3D (x y : Vec3) : Vec3 := (2 / ‖x - y‖ ^ 3) • (x - y)

/-- Definitional unfolding of `pressureKernel3D`. -/
theorem pressureKernel3D_def (x y : Vec3) : pressureKernel3D x y = (2 / ‖x - y‖ ^ 3) • (x - y) :=
  rfl

/-- Diagonal vanishing $\Pi(x, x) = 0$ of `pressureKernel3D`. -/
@[simp, grind =]
theorem pressureKernel3D_self (x : Vec3) : pressureKernel3D x x = 0 := by
  simp [pressureKernel3D_def]

/-- Exact bridge from `stokesletMatrix μ x y *ᵥ β` to `TauCeti.PDE.stokesletVel 3 μ`. -/
theorem stokesletMatrix_mulVec_eq_stokesletVel (μ : ℝ) (x y : Vec3) (β : Fin 3 → ℝ) :
    WithLp.toLp 2 (stokesletMatrix μ x y *ᵥ β) =
      TauCeti.PDE.stokesletVel 3 μ (WithLp.toLp 2 β) (x - y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [stokesletMatrix_of_ne μ hxy, TauCeti.PDE.stokesletVel_three,
      Real.rpow_neg (norm_nonneg (x - y)), Real.rpow_ofNat]
    have hdot : (x - y).ofLp ⬝ᵥ β = ⟪x - y, WithLp.toLp 2 β⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hvmv : Matrix.vecMulVec (x - y).ofLp (x - y).ofLp *ᵥ β =
        (⟪x - y, WithLp.toLp 2 β⟫_ℝ) • (x - y).ofLp := by
      ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
        smul_eq_mul, ← hdot]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    ext i; simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hvmv, Pi.smul_apply,
      Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_inv]; ring

/-- Exact bridge from $\frac{1}{8\pi} \langle \Pi(x, y), \beta \rangle$ to
`TauCeti.PDE.stokesletPress 3`. -/
theorem inner_pressureKernel3D_eq_stokesletPress (x y : Vec3) (β : Fin 3 → ℝ) :
    (8 * Real.pi)⁻¹ * ⟪pressureKernel3D x y, WithLp.toLp 2 β⟫_ℝ =
      TauCeti.PDE.stokesletPress 3 (WithLp.toLp 2 β) (x - y) := by
  rw [pressureKernel3D_def, TauCeti.PDE.stokesletPress_three, real_inner_smul_left,
    Real.rpow_neg (norm_nonneg (x - y)), Real.rpow_ofNat]; ring

/-- Positive dilation homogeneity $G(\kappa x, \kappa y) = \kappa^{-1} G(x, y)$ for $\kappa > 0$. -/
theorem stokesletMatrix_smul_pos (μ : ℝ) {κ : ℝ} (hκ : 0 < κ) (x y : Vec3) :
    stokesletMatrix μ (κ • x) (κ • y) = κ⁻¹ • stokesletMatrix μ x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hκxy : κ • x ≠ κ • y := fun h ↦ hxy (smul_right_injective _ hκ.ne' h)
    have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
    rw [stokesletMatrix_of_ne μ hκxy, stokesletMatrix_of_ne μ hxy, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hκ.le]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul]; field_simp [hκ.ne', hnorm_ne]

private lemma norm_toLp_mulVec_of_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (R *ᵥ v) : Vec3)‖ = ‖(WithLp.toLp 2 v : Vec3)‖ := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (A := R)).mp hR
  have hsq : ‖(WithLp.toLp 2 (R *ᵥ v) : Vec3)‖ ^ 2 = ‖(WithLp.toLp 2 v : Vec3)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, hRtR, Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (R *ᵥ v) : Vec3), norm_nonneg (WithLp.toLp 2 v : Vec3)]

/-- Orthogonal equivariance $G(R x, R y) = R\,G(x, y)\,R^T$ for $R \in \mathrm{O}(3)$. -/
theorem stokesletMatrix_orth_conj (μ : ℝ) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x y : Vec3) :
    stokesletMatrix μ (WithLp.toLp 2 (R *ᵥ x.ofLp)) (WithLp.toLp 2 (R *ᵥ y.ofLp)) =
      R * stokesletMatrix μ x y * Rᵀ := by
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := R)).mp hR
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hsub : (WithLp.toLp 2 (R *ᵥ x.ofLp) : Vec3) - WithLp.toLp 2 (R *ᵥ y.ofLp) =
        WithLp.toLp 2 (R *ᵥ (x - y).ofLp) := by ext i; simp [Matrix.mulVec_sub]
    have hnorm : ‖(WithLp.toLp 2 (R *ᵥ x.ofLp) : Vec3) - WithLp.toLp 2 (R *ᵥ y.ofLp)‖ =
        ‖x - y‖ := by rw [hsub, norm_toLp_mulVec_of_mem_orthogonalGroup hR]
    have hRxy : (WithLp.toLp 2 (R *ᵥ x.ofLp) : Vec3) ≠ WithLp.toLp 2 (R *ᵥ y.ofLp) := fun heq ↦
      hxy (sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hnorm, heq, sub_self, norm_zero])))
    have hvmv : Matrix.vecMulVec (R *ᵥ (x - y).ofLp) (R *ᵥ (x - y).ofLp) =
        R * Matrix.vecMulVec (x - y).ofLp (x - y).ofLp * Rᵀ := by
      ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply]
      calc (∑ a, R i a * (x - y).ofLp a) * (∑ b, R j b * (x - y).ofLp b)
          = ∑ a, ∑ b, (R i a * (x - y).ofLp a) * (R j b * (x - y).ofLp b) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ b, ∑ a, R i a * ((x - y).ofLp a * (x - y).ofLp b) * R j b := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ b, (∑ a, R i a * ((x - y).ofLp a * (x - y).ofLp b)) * R j b :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    rw [stokesletMatrix_of_ne μ hRxy, stokesletMatrix_of_ne μ hxy, hnorm,
      congrArg WithLp.ofLp hsub, hvmv]
    calc (8 * Real.pi * μ * ‖x - y‖)⁻¹ •
          (1 + (‖x - y‖ ^ 2)⁻¹ • (R * Matrix.vecMulVec (x - y).ofLp (x - y).ofLp * Rᵀ))
        = (8 * Real.pi * μ * ‖x - y‖)⁻¹ • (R * 1 * Rᵀ + R * ((‖x - y‖ ^ 2)⁻¹ •
            Matrix.vecMulVec (x - y).ofLp (x - y).ofLp) * Rᵀ) := by
          rw [Matrix.mul_one, hRRt, Matrix.mul_smul, Matrix.smul_mul]
      _ = R * ((8 * Real.pi * μ * ‖x - y‖)⁻¹ •
            (1 + (‖x - y‖ ^ 2)⁻¹ • Matrix.vecMulVec (x - y).ofLp (x - y).ofLp)) * Rᵀ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul]

/-- Single-body Stokeslet MFS velocity $(\mathcal{S}^{(k)} \lambda^{(k)})(x)$. -/
def stokesBodyVel {N : ℕ} (μ : ℝ) (Y : Fin N → Vec3) (lam : Fin N × Fin 3 → ℝ) (x : Vec3) : Vec3 :=
  ∑ j : Fin N, WithLp.toLp 2 (stokesletMatrix μ x (Y j) *ᵥ fun α ↦ lam (j, α))

/-- Definitional unfolding of `stokesBodyVel`. -/
theorem stokesBodyVel_def {N : ℕ} (μ : ℝ) (Y : Fin N → Vec3) (lam : Fin N × Fin 3 → ℝ) (x : Vec3) :
    stokesBodyVel μ Y lam x =
      ∑ j : Fin N, WithLp.toLp 2 (stokesletMatrix μ x (Y j) *ᵥ fun α ↦ lam (j, α)) := rfl

/-- Multi-body Stokeslet MFS velocity $\sum_{k, j} G(x, y_j^{(k)}) \lambda_j^{(k)}$. -/
def stokesMfsVel {P N : ℕ} (μ : ℝ) (Y : Fin P → Fin N → Vec3) (lam : Fin P → Fin N × Fin 3 → ℝ)
    (x : Vec3) : Vec3 := ∑ k : Fin P, stokesBodyVel μ (Y k) (lam k) x

/-- Definitional unfolding of `stokesMfsVel`. -/
theorem stokesMfsVel_def {P N : ℕ} (μ : ℝ) (Y : Fin P → Fin N → Vec3)
    (lam : Fin P → Fin N × Fin 3 → ℝ) (x : Vec3) :
    stokesMfsVel μ Y lam x = ∑ k : Fin P, stokesBodyVel μ (Y k) (lam k) x := rfl

/-- Single-body Stokeslet MFS pressure $\frac{1}{8\pi} \sum_j \langle \Pi(x, y_j), \lambda_j
\rangle$. -/
def stokesBodyPress {N : ℕ} (Y : Fin N → Vec3) (lam : Fin N × Fin 3 → ℝ) (x : Vec3) : ℝ :=
  (8 * Real.pi)⁻¹ * ∑ j : Fin N, ⟪pressureKernel3D x (Y j), WithLp.toLp 2 fun α ↦ lam (j, α)⟫_ℝ

/-- Definitional unfolding of `stokesBodyPress`. -/
theorem stokesBodyPress_def {N : ℕ} (Y : Fin N → Vec3) (lam : Fin N × Fin 3 → ℝ) (x : Vec3) :
    stokesBodyPress Y lam x = (8 * Real.pi)⁻¹ *
      ∑ j : Fin N, ⟪pressureKernel3D x (Y j), WithLp.toLp 2 fun α ↦ lam (j, α)⟫_ℝ := rfl

/-- Multi-body Stokeslet MFS pressure $p(x) = \sum_{k=1}^P p^{(k)}(x)$. -/
def stokesMfsPress {P N : ℕ} (Y : Fin P → Fin N → Vec3) (lam : Fin P → Fin N × Fin 3 → ℝ)
    (x : Vec3) : ℝ := ∑ k : Fin P, stokesBodyPress (Y k) (lam k) x

/-- Definitional unfolding of `stokesMfsPress`. -/
theorem stokesMfsPress_def {P N : ℕ} (Y : Fin P → Fin N → Vec3) (lam : Fin P → Fin N × Fin 3 → ℝ)
    (x : Vec3) : stokesMfsPress Y lam x = ∑ k : Fin P, stokesBodyPress (Y k) (lam k) x := rfl

/-- Expresses `stokesBodyVel` as a sum of translated `TauCeti.PDE.stokesletVel 3` fields. -/
theorem stokesBodyVel_eq_sum_stokesletVel {N : ℕ} (μ : ℝ) (Y : Fin N → Vec3)
    (lam : Fin N × Fin 3 → ℝ) (x : Vec3) : stokesBodyVel μ Y lam x =
      ∑ j : Fin N, TauCeti.PDE.stokesletVel 3 μ (WithLp.toLp 2 fun α ↦ lam (j, α)) (x - Y j) :=
  Finset.sum_congr rfl fun j _ ↦ stokesletMatrix_mulVec_eq_stokesletVel μ x (Y j) _

/-- Expresses `stokesBodyPress` as a sum of translated `TauCeti.PDE.stokesletPress 3` fields. -/
theorem stokesBodyPress_eq_sum_stokesletPress {N : ℕ} (Y : Fin N → Vec3)
    (lam : Fin N × Fin 3 → ℝ) (x : Vec3) : stokesBodyPress Y lam x =
      ∑ j : Fin N, TauCeti.PDE.stokesletPress 3 (WithLp.toLp 2 fun α ↦ lam (j, α)) (x - Y j) := by
  rw [stokesBodyPress_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ inner_pressureKernel3D_eq_stokesletPress x (Y j) _

private lemma isHomogeneousStokesOn_stokeslet_sub {μ : ℝ} (hμ : 0 < μ) (F y : Vec3) :
    TauCeti.PDE.IsHomogeneousStokesOn ({y}ᶜ : Set Vec3) μ
      (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)) := by
  have hmaps : MapsTo (fun x : Vec3 ↦ x - y) ({y}ᶜ : Set Vec3) ({0}ᶜ : Set Vec3) :=
    fun _ hx ↦ mem_compl_singleton_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx))
  rw [TauCeti.PDE.isHomogeneousStokesOn_iff, TauCeti.PDE.isClassicalStokesSolutionOn_iff]
  refine ⟨((TauCeti.PDE.contDiffOn_stokesletVel 3 μ F).of_le (by simp)).comp
      (contDiffOn_id.sub contDiffOn_const) hmaps,
    ((TauCeti.PDE.contDiffOn_stokesletPress 3 F).differentiableOn (by simp)).comp
      (differentiableOn_id.sub (differentiableOn_const y)) hmaps, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_comp_sub, ← TauCeti.PDE.pointwiseDiv_apply]
    exact TauCeti.PDE.pointwiseDiv_stokesletVel 3 μ F
      (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx))
  · have hxy : x - y ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx)
    have hlap : Δ (fun z ↦ TauCeti.PDE.stokesletVel 3 μ F (z - y)) x =
        Δ (TauCeti.PDE.stokesletVel 3 μ F) (x - y) := by
      simpa [sub_eq_add_neg] using
        congrFun (TauCeti.laplacian_comp_add_right (TauCeti.PDE.stokesletVel 3 μ F) (-y)) x
    have hgrad : ∇ (fun z ↦ TauCeti.PDE.stokesletPress 3 F (z - y)) x =
        ∇ (TauCeti.PDE.stokesletPress 3 F) (x - y) := by simp only [gradient, fderiv_comp_sub]
    rw [TauCeti.PDE.stokesResidual_def, hlap, hgrad, ← TauCeti.PDE.stokesResidual_def,
      TauCeti.PDE.stokesResidual_stokeslet (by decide : 3 ≤ 3) hμ F hxy]; rfl

private lemma isHomogeneousStokesOn_finset_sum {ι : Type*} (s : Finset ι) {U : Set Vec3}
    (hU : IsOpen U) {μ : ℝ} {u : ι → Vec3 → Vec3} {p : ι → Vec3 → ℝ}
    (h : ∀ i ∈ s, TauCeti.PDE.IsHomogeneousStokesOn U μ (u i) (p i)) :
    TauCeti.PDE.IsHomogeneousStokesOn U μ (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TauCeti.PDE.isHomogeneousStokesOn_const U μ (0 : Vec3) 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_sol := TauCeti.PDE.isHomogeneousStokesOn_iff.mp (h a (Finset.mem_insert_self a s))
    have hs_sol := TauCeti.PDE.isHomogeneousStokesOn_iff.mp
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    rw [TauCeti.PDE.isHomogeneousStokesOn_iff]
    have hsum := ha_sol.add hU hs_sol; rw [add_zero] at hsum; exact hsum

/-- **Classical homogeneous Stokes PDE satisfaction for the multi-body Stokeslet MFS field.** -/
theorem isHomogeneousStokesOn_stokesMfs {P N : ℕ} {Ω : Fin P → Set Vec3} {μ : ℝ} (hμ : 0 < μ)
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Ω k) (lam : Fin P → Fin N × Fin 3 → ℝ) :
    TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ
      (stokesMfsVel μ Y lam) (stokesMfsPress Y lam) := by
  have hopen := isOpen_multiBodyExt Ω
  rw [funext (stokesMfsVel_def μ Y lam), funext (stokesMfsPress_def Y lam)]
  refine isHomogeneousStokesOn_finset_sum Finset.univ hopen fun k _ ↦ ?_
  rw [funext (stokesBodyVel_eq_sum_stokesletVel μ (Y k) (lam k)),
    funext (stokesBodyPress_eq_sum_stokesletPress (Y k) (lam k))]
  exact isHomogeneousStokesOn_finset_sum Finset.univ hopen fun j _ ↦
    (isHomogeneousStokesOn_stokeslet_sub hμ _ (Y k j)).mono fun _ hx ↦
      mem_compl_singleton_iff.mpr (not_mem_closure_of_mem_multiBodyExt hx (hY k j))

private lemma tendsto_sub_cocompact (y : Vec3) :
    Tendsto (fun x : Vec3 ↦ x - y) (cocompact Vec3) (cocompact Vec3) := by
  rw [hasBasis_cocompact.tendsto_right_iff]; intro K hK
  filter_upwards [(hK.image (continuous_id.add continuous_const)).compl_mem_cocompact] with x hx hm
  exact hx ⟨x - y, hm, sub_add_cancel x y⟩

/-- Far-field velocity decay $\lim_{\|x\| \to \infty} u(x) = 0$ of `stokesMfsVel μ Y lam`. -/
theorem tendsto_stokesMfsVel_cocompact {P N : ℕ} {μ : ℝ} (hμ : 0 < μ) (Y : Fin P → Fin N → Vec3)
    (lam : Fin P → Fin N × Fin 3 → ℝ) :
    Filter.Tendsto (stokesMfsVel μ Y lam) (Filter.cocompact Vec3) (nhds 0) :=
  tendsto_zero_finset_sum Finset.univ fun k _ ↦ by
    rw [funext (stokesBodyVel_eq_sum_stokesletVel μ (Y k) (lam k))]
    exact tendsto_zero_finset_sum Finset.univ fun j _ ↦
      (TauCeti.PDE.tendsto_stokesletVel_cocompact (by decide : 3 ≤ 3) hμ _).comp
        (tendsto_sub_cocompact (Y k j))

/-- Far-field pressure decay $\lim_{\|x\| \to \infty} p(x) = 0$ of `stokesMfsPress Y lam`. -/
theorem tendsto_stokesMfsPress_cocompact {P N : ℕ} (Y : Fin P → Fin N → Vec3)
    (lam : Fin P → Fin N × Fin 3 → ℝ) :
    Filter.Tendsto (stokesMfsPress Y lam) (Filter.cocompact Vec3) (nhds 0) :=
  tendsto_zero_finset_sum Finset.univ fun k _ ↦ by
    rw [funext (stokesBodyPress_eq_sum_stokesletPress (Y k) (lam k))]
    exact tendsto_zero_finset_sum Finset.univ fun j _ ↦
      (TauCeti.PDE.tendsto_stokesletPress_cocompact (by decide : 2 ≤ 3) _).comp
        (tendsto_sub_cocompact (Y k j))

/-! ### Pointwise three-dimensional Stokeslet Cauchy stress and off-center sphere traction laws -/

private lemma fderiv_stokesletVel_three_apply (μ : ℝ) (F : Vec3) {x : Vec3} (hx : x ≠ 0)
    (v : Vec3) : fderiv ℝ (TauCeti.PDE.stokesletVel 3 μ F) x v = (8 * Real.pi * μ)⁻¹ •
      ((-(‖x‖ ^ (-3 : ℝ) * ⟪x, v⟫_ℝ)) • F + (‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ) • v +
        (‖x‖ ^ (-3 : ℝ) * ⟪F, v⟫_ℝ - 3 * ‖x‖ ^ (-5 : ℝ) * ⟪x, F⟫_ℝ * ⟪x, v⟫_ℝ) • x) := by
  have h1 : HasFDerivAt (fun y : Vec3 ↦ ‖y‖⁻¹ • F)
      ((((-1 : ℝ) * ‖x‖ ^ (-3 : ℝ)) • innerSL ℝ x).smulRight F) x := by
    rw [show (fun y : Vec3 ↦ ‖y‖⁻¹ • F) = fun y ↦ ‖y‖ ^ (-1 : ℝ) • F from
      funext fun y ↦ by rw [Real.rpow_neg_one]]
    refine (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx).smul_const F |>.congr_fderiv ?_
    ext w; simp [show (-1 : ℝ) - 2 = -3 by norm_num]
  have h2 : HasFDerivAt (fun y : Vec3 ↦ (‖y‖ ^ (-3 : ℝ) * ⟪y, F⟫_ℝ) • y)
      ((‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ) • ContinuousLinearMap.id ℝ Vec3 +
        (((-3 : ℝ) * ‖x‖ ^ (-5 : ℝ) * ⟪x, F⟫_ℝ) • innerSL ℝ x +
          ‖x‖ ^ (-3 : ℝ) • innerSL ℝ F).smulRight x) x := by
    refine ((TauCeti.PDE.hasFDerivAt_dipole (-3 : ℝ) F hx).smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext w; simp [show (-3 : ℝ) - 2 = -5 by norm_num, add_comm]
  have hd : HasFDerivAt (TauCeti.PDE.stokesletVel 3 μ F) _ x :=
    ((h1.add h2).const_smul (8 * Real.pi * μ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ TauCeti.PDE.stokesletVel_three μ F y)
  rw [hd.fderiv]; ext i; simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul]; ring

/-- **Pointwise radial Cauchy stress traction of the three-dimensional Stokeslet.** -/
theorem cauchyStress_stokeslet_three {μ : ℝ} (hμ : 0 < μ) (F : Vec3) {x : Vec3} (hx : x ≠ 0)
    (n : Vec3) : TauCeti.PDE.cauchyStress μ
      (TauCeti.PDE.stokesletVel 3 μ F) (TauCeti.PDE.stokesletPress 3 F) x n =
      (-(3 * ⟪x, F⟫_ℝ * ⟪x, n⟫_ℝ / (4 * Real.pi * ‖x‖ ^ 5))) • x := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.PDE.cauchyStress_apply, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    fderiv_stokesletVel_three_apply μ F hx n, fderiv_stokesletVel_three_apply μ F hx v,
    TauCeti.PDE.stokesletPress_three, Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat,
    Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
  rw [real_inner_comm n F, real_inner_comm v F, real_inner_comm n x]
  field_simp [hxn, hμ.ne', Real.pi_ne_zero]; ring

private lemma cauchyStress_stokeslet_sub_three {μ : ℝ} (hμ : 0 < μ) (F : Vec3) {x y : Vec3}
    (hxy : x ≠ y) (n : Vec3) : TauCeti.PDE.cauchyStress μ
      (fun z ↦ TauCeti.PDE.stokesletVel 3 μ F (z - y))
      (fun z ↦ TauCeti.PDE.stokesletPress 3 F (z - y)) x n =
      (-(3 * ⟪x - y, F⟫_ℝ * ⟪x - y, n⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 5))) • (x - y) := by
  have hsub : TauCeti.PDE.cauchyStress μ (fun z ↦ TauCeti.PDE.stokesletVel 3 μ F (z - y))
      (fun z ↦ TauCeti.PDE.stokesletPress 3 F (z - y)) x n =
      TauCeti.PDE.cauchyStress μ (TauCeti.PDE.stokesletVel 3 μ F)
        (TauCeti.PDE.stokesletPress 3 F) (x - y) n := by
    simp only [TauCeti.PDE.cauchyStress_apply, fderiv_comp_sub]
  rw [hsub, cauchyStress_stokeslet_three hμ F (sub_ne_zero.mpr hxy) n]

/-- **Pointwise zero moment about the Stokeslet pole:** $(x - y) \times (\sigma \cdot n) = 0$. -/
theorem cross_sub_cauchyStress_stokeslet_eq_zero {μ : ℝ} (hμ : 0 < μ) (F : Vec3) {x y : Vec3}
    (hxy : x ≠ y) (n : Vec3) : (x - y).ofLp ⨯₃
      (TauCeti.PDE.cauchyStress μ (fun z ↦ TauCeti.PDE.stokesletVel 3 μ F (z - y))
        (fun z ↦ TauCeti.PDE.stokesletPress 3 F (z - y)) x n).ofLp = 0 := by
  rw [cauchyStress_stokeslet_sub_three hμ F hxy n]
  change (x - y).ofLp ⨯₃ (_ • (x - y).ofLp) = 0; rw [LinearMap.map_smul, cross_self, smul_zero]

/-- Literal outward-normal spherical traction force integral
$\int_{\partial B(c, R)} (\sigma(y) \cdot \mathbf{n}(y))\,\mathrm{d}S_y$. -/
def sphereOutwardTractionForce (c : Vec3) (R μ : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) : Vec3 :=
  R ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
    TauCeti.PDE.cauchyStress μ u p (c + R • (z : Vec3)) (z : Vec3)
    ∂(MeasureTheory.volume : Measure Vec3).toSphere

/-- Definitional unfolding of `sphereOutwardTractionForce`. -/
theorem sphereOutwardTractionForce_def (c : Vec3) (R μ : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) :
    sphereOutwardTractionForce c R μ u p = R ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
      TauCeti.PDE.cauchyStress μ u p (c + R • (z : Vec3)) (z : Vec3)
      ∂(MeasureTheory.volume : Measure Vec3).toSphere := rfl

/-- Hydrodynamic force $f = -\int_{\partial B(c, R)} (\sigma(y) \cdot \mathbf{n}(y))\,\mathrm{d}S_y$
exerted *by* the spherical body *on* the exterior fluid. -/
def sphereFluidForce (c : Vec3) (R μ : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) : Vec3 :=
  -sphereOutwardTractionForce c R μ u p

/-- Definitional unfolding of `sphereFluidForce`. -/
theorem sphereFluidForce_def (c : Vec3) (R μ : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) :
    sphereFluidForce c R μ u p = -sphereOutwardTractionForce c R μ u p := rfl

/-- Hydrodynamic torque $t = -\int_{\partial B(c, R)} (y - c) \times (\sigma(y) \cdot
\mathbf{n}(y))\,\mathrm{d}S_y$ exerted *by* the spherical body *on* the exterior fluid. -/
def sphereFluidTorque (c : Vec3) (R μ : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) : Vec3 :=
  -(R ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
    WithLp.toLp 2 (((c + R • (z : Vec3)) - c).ofLp ⨯₃
      (TauCeti.PDE.cauchyStress μ u p (c + R • (z : Vec3)) (z : Vec3)).ofLp)
    ∂(MeasureTheory.volume : Measure Vec3).toSphere)

/-- Definitional unfolding of `sphereFluidTorque`. -/
theorem sphereFluidTorque_def (c : Vec3) (R μ : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) :
    sphereFluidTorque c R μ u p = -(R ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
      WithLp.toLp 2 (((c + R • (z : Vec3)) - c).ofLp ⨯₃
        (TauCeti.PDE.cauchyStress μ u p (c + R • (z : Vec3)) (z : Vec3)).ofLp)
      ∂(MeasureTheory.volume : Measure Vec3).toSphere) := rfl

/-! ### Off-center Stokeslet sphere traction and torque integrals -/

private lemma integral_sphere_inner_mul_inner (F e : Vec3) :
    ∫ z : Metric.sphere (0 : Vec3) 1,
      ⟪(z : Vec3), F⟫_ℝ * ⟪(z : Vec3), e⟫_ℝ ∂(volume : Measure Vec3).toSphere =
        (4 * Real.pi / 3) * ⟪F, e⟫_ℝ := by
  let A : Set Vec3 := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have h1 := TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three (a := 1 / 4) (r₁ := 1 / 2) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) (W := id) contDiffOn_id
  have hdiv_id : (∫ x in A, TauCeti.PDE.pointwiseDiv (id : Vec3 → Vec3) x) = 3 * volume.real A := by
    simp_rw [TauCeti.PDE.pointwiseDiv_id, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hflux_id : ∀ r : ℝ, (∫ z : Metric.sphere (0 : Vec3) 1,
      ⟪(id : Vec3 → Vec3) (r • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) =
      4 * Real.pi * r := fun r ↦ by
    have hpt : ∀ z : Metric.sphere (0 : Vec3) 1, ⟪r • (z : Vec3), (z : Vec3)⟫_ℝ = r := fun z ↦ by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow,
        mul_one]
    simp_rw [id_eq, hpt]; rw [integral_const, sphere_three_area, smul_eq_mul]
  rw [hdiv_id, hflux_id 1, hflux_id (1 / 2)] at h1
  let L : Vec3 →L[ℝ] Vec3 := (innerSL ℝ F).smulRight e
  have h2 := TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three (a := 1 / 4) (r₁ := 1 / 2) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) (W := L) L.contDiff.contDiffOn
  have hdiv_L : ∀ x : Vec3, TauCeti.PDE.pointwiseDiv (L : Vec3 → Vec3) x = ⟪F, e⟫_ℝ := fun x ↦ by
    rw [TauCeti.PDE.pointwiseDiv_apply, L.fderiv]; dsimp [L]
    rw [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]; rfl
  have hint_L : (∫ x in A, TauCeti.PDE.pointwiseDiv (L : Vec3 → Vec3) x) =
      volume.real A * ⟪F, e⟫_ℝ := by simp_rw [hdiv_L]; rw [setIntegral_const, smul_eq_mul]
  let I : ℝ := ∫ z : Metric.sphere (0 : Vec3) 1,
    ⟪(z : Vec3), F⟫_ℝ * ⟪(z : Vec3), e⟫_ℝ ∂(volume : Measure Vec3).toSphere
  have hflux_L : ∀ r : ℝ, (∫ z : Metric.sphere (0 : Vec3) 1,
      ⟪L (r • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) = r * I := fun r ↦ by
    have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
        ⟪L (r • (z : Vec3)), (z : Vec3)⟫_ℝ = r * (⟪(z : Vec3), F⟫_ℝ * ⟪(z : Vec3), e⟫_ℝ) :=
      fun z ↦ by dsimp [L]; rw [real_inner_smul_right, real_inner_smul_left,
        real_inner_comm F (z : Vec3), real_inner_comm e (z : Vec3)]; ring
    simp_rw [hpt]; exact integral_const_mul r _
  rw [hint_L, hflux_L 1, hflux_L (1 / 2)] at h2
  have hvol : volume.real A = (7 / 6 : ℝ) * Real.pi := by linarith
  rw [hvol] at h2; dsimp [I] at h2; linarith

private def stokesStressPsi (F e q : Vec3) : ℝ :=
  -(3 / (4 * Real.pi)) * ((‖q‖ ^ 5)⁻¹ * ⟪q, F⟫_ℝ * ⟪q, e⟫_ℝ)

private lemma contDiffOn_stokesStressPsi (F e : Vec3) :
    ContDiffOn ℝ 1 (stokesStressPsi F e) ({0}ᶜ : Set Vec3) := fun q hq ↦ by
  have hq0 : q ≠ 0 := mem_compl_singleton_iff.mp hq
  exact (contDiffAt_const.mul (((((contDiffAt_norm ℝ hq0).pow 5).inv
    (pow_ne_zero 5 (norm_ne_zero_iff.mpr hq0))).mul (contDiffAt_id.inner ℝ contDiffAt_const)).mul
    (contDiffAt_id.inner ℝ contDiffAt_const))).contDiffWithinAt

private lemma homog_stokesStressPsi (F e : Vec3) (s : ℝ) (hs : 0 < s) (q : Vec3) :
    stokesStressPsi F e (s • q) = s⁻¹ ^ 3 * stokesStressPsi F e q := by
  dsimp [stokesStressPsi]
  rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, real_inner_smul_left, real_inner_smul_left]
  field_simp [hs.ne']

private lemma continuous_sphere_cauchyStress {c : Vec3} {R μ : ℝ} {U : Set Vec3}
    (hU : IsOpen U) (hsph : Metric.sphere c |R| ⊆ U) {u : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hp : ContinuousOn p U) :
    Continuous fun z : Metric.sphere (0 : Vec3) 1 ↦
      TauCeti.PDE.cauchyStress μ u p (c + R • (z : Vec3)) (z : Vec3) := by
  have hshift : Continuous fun z : Metric.sphere (0 : Vec3) 1 ↦ c + R • (z : Vec3) :=
    continuous_const.add (continuous_subtype_val.const_smul R)
  have hfd := (hu.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous hshift
    (sphere_shift_mem hsph)
  have hadj := (ContinuousLinearMap.adjoint : (Vec3 →L[ℝ] Vec3) ≃ₗᵢ⋆[ℝ] _).continuous.comp hfd
  have h1 := ((hp.comp_continuous hshift (sphere_shift_mem hsph)).smul continuous_subtype_val).neg
  have h2 := ((hfd.clm_apply continuous_subtype_val).add
    (hadj.clm_apply continuous_subtype_val)).const_smul μ
  exact (h1.add h2).congr fun z ↦ (TauCeti.PDE.cauchyStress_apply _ _ _ _ _).symm

private lemma integrable_sphere_stokeslet {c y : Vec3} {R μ : ℝ}
    (hsph : Metric.sphere c |R| ⊆ ({y}ᶜ : Set Vec3)) (F : Vec3) :
    Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ TauCeti.PDE.cauchyStress μ
      (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)) (c + R • (z : Vec3)) (z : Vec3))
      (volume : Measure Vec3).toSphere := by
  have hmaps : MapsTo (fun x : Vec3 ↦ x - y) ({y}ᶜ : Set Vec3) ({0}ᶜ : Set Vec3) :=
    fun _ hx ↦ mem_compl_singleton_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx))
  exact (continuous_sphere_cauchyStress isOpen_compl_singleton hsph
    (((TauCeti.PDE.contDiffOn_stokesletVel 3 μ F).of_le (by simp)).comp
      (contDiffOn_id.sub contDiffOn_const) hmaps)
    ((TauCeti.PDE.contDiffOn_stokesletPress 3 F).continuousOn.comp
      (continuousOn_id.sub continuousOn_const) hmaps)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma inner_sphereOutwardTractionForce_stokeslet {c y : Vec3} {R μ : ℝ} (hμ : 0 < μ)
    (hsph : Metric.sphere c |R| ⊆ ({y}ᶜ : Set Vec3)) (F e : Vec3) :
    ⟪sphereOutwardTractionForce c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)), e⟫_ℝ =
      R ^ 2 * ∫ z : Metric.sphere (0 : Vec3) 1,
        ⟪stokesStressPsi F e (R • (z : Vec3) - (y - c)) • (R • (z : Vec3) - (y - c)),
          (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere := by
  let u : Vec3 → Vec3 := fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y)
  let pr : Vec3 → ℝ := fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)
  have hint := integrable_sphere_stokeslet (μ := μ) hsph F
  change ⟪sphereOutwardTractionForce c R μ u pr, e⟫_ℝ = _
  rw [sphereOutwardTractionForce_def, real_inner_smul_left, real_inner_comm e]
  change R ^ 2 * (innerSL ℝ e) (∫ z : Metric.sphere (0 : Vec3) 1,
      TauCeti.PDE.cauchyStress μ u pr (c + R • (z : Vec3)) (z : Vec3)
      ∂(volume : Measure Vec3).toSphere) = _
  rw [← (innerSL ℝ e).integral_comp_comm hint]
  refine congrArg (R ^ 2 * ·) (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  have hne : c + R • (z : Vec3) ≠ y := mem_compl_singleton_iff.mp (sphere_shift_mem hsph z)
  dsimp only []
  rw [innerSL_apply_apply, real_inner_comm _ e, TauCeti.PDE.inner_cauchyStress_eq,
    real_inner_comm (z : Vec3), cauchyStress_stokeslet_sub_three hμ F hne e,
    show c + R • (z : Vec3) - y = R • (z : Vec3) - (y - c) by abel]
  refine congrArg (fun a : ℝ ↦ ⟪(z : Vec3), a • (R • (z : Vec3) - (y - c))⟫_ℝ) ?_
  dsimp [stokesStressPsi]; ring

/-- **Off-center spherical outward traction force of an interior Stokeslet.** -/
theorem sphereOutwardTractionForce_stokeslet_of_mem_ball {c y : Vec3} {R μ : ℝ} (hR : 0 < R)
    (hμ : 0 < μ) (hy : y ∈ Metric.ball c R) (F : Vec3) :
    sphereOutwardTractionForce c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)) = -F := by
  have hpR : ‖y - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
  have hsph := sphere_subset_compl_singleton hR (Metric.mem_ball.mp hy).ne
  refine ext_inner_right ℝ fun e ↦ ?_
  rw [inner_sphereOutwardTractionForce_stokeslet hμ hsph F e,
    sphereFlux_homogNegThree_of_lt (contDiffOn_stokesStressPsi F e)
      (homog_stokesStressPsi F e) hR hpR, inner_neg_left]
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1, stokesStressPsi F e (z : Vec3) =
      (-(3 / (4 * Real.pi))) * (⟪(z : Vec3), F⟫_ℝ * ⟪(z : Vec3), e⟫_ℝ) := fun z ↦ by
    dsimp [stokesStressPsi]; rw [norm_eq_of_mem_sphere z, one_pow, inv_one]; ring
  simp_rw [hpt]; rw [integral_const_mul, integral_sphere_inner_mul_inner F e]
  field_simp [Real.pi_ne_zero]

/-- **Off-center spherical hydrodynamic force of an interior Stokeslet.** -/
theorem sphereFluidForce_stokeslet_of_mem_ball {c y : Vec3} {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (hy : y ∈ Metric.ball c R) (F : Vec3) :
    sphereFluidForce c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)) = F := by
  rw [sphereFluidForce_def, sphereOutwardTractionForce_stokeslet_of_mem_ball hR hμ hy F, neg_neg]

/-- **Off-center spherical hydrodynamic force of an exterior Stokeslet.** -/
theorem sphereFluidForce_stokeslet_of_outside_closedBall {c y : Vec3} {R μ : ℝ} (hR : 0 < R)
    (hμ : 0 < μ) (hy : R < dist y c) (F : Vec3) :
    sphereFluidForce c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)) = 0 := by
  have hpR : R < ‖y - c‖ := by simpa [dist_eq_norm] using hy
  have hsph := sphere_subset_compl_singleton hR hy.ne'
  have hout : sphereOutwardTractionForce c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)) = 0 := by
    refine ext_inner_right ℝ fun e ↦ ?_
    rw [inner_sphereOutwardTractionForce_stokeslet hμ hsph F e,
      sphereFlux_homogNegThree_of_gt (contDiffOn_stokesStressPsi F e)
        (homog_stokesStressPsi F e) hR hpR, inner_zero_left]
  rw [sphereFluidForce_def, hout, neg_zero]

private def crossLeftCLM (a : Vec3) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (a.ofLp ⨯₃ v.ofLp)
      map_add' := fun v w ↦ by ext i; simp
      map_smul' := fun r v ↦ by ext i; simp }

private def crossBilinCLM : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := crossLeftCLM
      map_add' := fun a b ↦ by
        ext v i; change ((a + b).ofLp ⨯₃ v.ofLp) i = (a.ofLp ⨯₃ v.ofLp + b.ofLp ⨯₃ v.ofLp) i
        rw [show (a + b).ofLp = a.ofLp + b.ofLp from rfl, LinearMap.map_add₂]
      map_smul' := fun r a ↦ by
        ext v i; change ((r • a).ofLp ⨯₃ v.ofLp) i = (r • (a.ofLp ⨯₃ v.ofLp)) i
        rw [show (r • a).ofLp = r • a.ofLp from rfl, LinearMap.map_smul₂] }

private lemma sphereFluidTorque_stokeslet_eq_cross_force {c y : Vec3} {R μ : ℝ} (hμ : 0 < μ)
    (hsph : Metric.sphere c |R| ⊆ ({y}ᶜ : Set Vec3)) (F : Vec3) :
    (sphereFluidTorque c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y))).ofLp =
      (y - c).ofLp ⨯₃ (sphereFluidForce c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
        (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y))).ofLp := by
  let u : Vec3 → Vec3 := fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y)
  let pr : Vec3 → ℝ := fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)
  have hint := integrable_sphere_stokeslet (μ := μ) hsph F
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      WithLp.toLp 2 (((c + R • (z : Vec3)) - c).ofLp ⨯₃
        (TauCeti.PDE.cauchyStress μ u pr (c + R • (z : Vec3)) (z : Vec3)).ofLp) =
      crossLeftCLM (y - c)
        (TauCeti.PDE.cauchyStress μ u pr (c + R • (z : Vec3)) (z : Vec3)) := fun z ↦ by
    have hne : c + R • (z : Vec3) ≠ y := mem_compl_singleton_iff.mp (sphere_shift_mem hsph z)
    have hsplit : ((c + R • (z : Vec3)) - c).ofLp =
        ((c + R • (z : Vec3)) - y).ofLp + (y - c).ofLp := by ext i; simp
    ext i; change (((c + R • (z : Vec3)) - c).ofLp ⨯₃ _) i = ((y - c).ofLp ⨯₃ _) i
    rw [hsplit, LinearMap.map_add₂,
      cross_sub_cauchyStress_stokeslet_eq_zero hμ F hne (z : Vec3), zero_add]
  have heq : sphereFluidTorque c R μ u pr = crossLeftCLM (y - c) (sphereFluidForce c R μ u pr) := by
    rw [sphereFluidTorque_def, sphereFluidForce_def, sphereOutwardTractionForce_def]
    simp_rw [hpt]; rw [(crossLeftCLM (y - c)).integral_comp_comm hint, map_neg, map_smul]
  rw [heq]; rfl

/-- **Off-center spherical hydrodynamic torque of an interior Stokeslet.** -/
theorem sphereFluidTorque_stokeslet_of_mem_ball {c y : Vec3} {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (hy : y ∈ Metric.ball c R) (F : Vec3) :
    (sphereFluidTorque c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y))).ofLp = (y - c).ofLp ⨯₃ F.ofLp :=
  (sphereFluidTorque_stokeslet_eq_cross_force hμ
    (sphere_subset_compl_singleton hR (Metric.mem_ball.mp hy).ne) F).trans
    (congrArg _ (congrArg WithLp.ofLp (sphereFluidForce_stokeslet_of_mem_ball hR hμ hy F)))

/-- **Off-center spherical hydrodynamic torque of an exterior Stokeslet.** -/
theorem sphereFluidTorque_stokeslet_of_outside_closedBall {c y : Vec3} {R μ : ℝ} (hR : 0 < R)
    (hμ : 0 < μ) (hy : R < dist y c) (F : Vec3) :
    sphereFluidTorque c R μ (fun x ↦ TauCeti.PDE.stokesletVel 3 μ F (x - y))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 F (x - y)) = 0 := by
  ext i; change (sphereFluidTorque c R μ _ _).ofLp i = 0
  rw [sphereFluidTorque_stokeslet_eq_cross_force hμ (sphere_subset_compl_singleton hR hy.ne') F,
    sphereFluidForce_stokeslet_of_outside_closedBall hR hμ hy F]
  change ((y - c).ofLp ⨯₃ (0 : Fin 3 → ℝ)) i = 0; rw [map_zero, Pi.zero_apply]

/-! ### Multi-sphere Stokeslet MFS force and torque extraction and sign counterexample -/

private lemma cauchyStress_finset_sum {ι : Type*} (s : Finset ι) (μ : ℝ) (x v : Vec3)
    {u : ι → Vec3 → Vec3} (p : ι → Vec3 → ℝ) (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) :
    TauCeti.PDE.cauchyStress μ (fun z ↦ ∑ i ∈ s, u i z) (fun z ↦ ∑ i ∈ s, p i z) x v =
      ∑ i ∈ s, TauCeti.PDE.cauchyStress μ (u i) (p i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change TauCeti.PDE.cauchyStress μ (0 : Vec3 → Vec3) (0 : Vec3 → ℝ) x v = 0
    rw [TauCeti.PDE.cauchyStress_zero, zero_apply]
  | insert a s ha ih =>
    have hua := hu a (Finset.mem_insert_self a s)
    have hus : ∀ i ∈ s, DifferentiableAt ℝ (u i) x := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hsum_d : DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, u i z) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hus i hi
    simp_rw [Finset.sum_insert ha]; rw [← ih hus]
    set u_s : Vec3 → Vec3 := fun z ↦ ∑ i ∈ s, u i z
    set p_s : Vec3 → ℝ := fun z ↦ ∑ i ∈ s, p i z
    change TauCeti.PDE.cauchyStress μ (u a + u_s) (p a + p_s) x v = _
    rw [TauCeti.PDE.cauchyStress_apply, TauCeti.PDE.cauchyStress_apply,
      TauCeti.PDE.cauchyStress_apply, fderiv_add hua hsum_d, map_add, add_apply, add_apply,
      Pi.add_apply]; module

private lemma sphereTractionMap_sum {ι : Type*} (s : Finset ι) {c : Vec3} {R μ : ℝ} {U : Set Vec3}
    (hU : IsOpen U) (hsph : Metric.sphere c |R| ⊆ U)
    {L : Metric.sphere (0 : Vec3) 1 → Vec3 →L[ℝ] Vec3} (hL : Continuous L)
    {u : ι → Vec3 → Vec3} {p : ι → Vec3 → ℝ}
    (hu : ∀ i ∈ s, ContDiffOn ℝ 1 (u i) U) (hp : ∀ i ∈ s, ContinuousOn (p i) U) :
    -(R ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
        L z (TauCeti.PDE.cauchyStress μ (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x)
          (c + R • (z : Vec3)) (z : Vec3)) ∂(volume : Measure Vec3).toSphere) =
      ∑ i ∈ s, -(R ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
        L z (TauCeti.PDE.cauchyStress μ (u i) (p i) (c + R • (z : Vec3)) (z : Vec3))
          ∂(volume : Measure Vec3).toSphere) := by
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      L z (TauCeti.PDE.cauchyStress μ (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x)
        (c + R • (z : Vec3)) (z : Vec3)) =
      ∑ i ∈ s, L z (TauCeti.PDE.cauchyStress μ (u i) (p i) (c + R • (z : Vec3)) (z : Vec3)) :=
    fun z ↦ by
      rw [cauchyStress_finset_sum s μ (c + R • (z : Vec3)) (z : Vec3) p fun i hi ↦
        ((hu i hi).contDiffAt (hU.mem_nhds (sphere_shift_mem hsph z))).differentiableAt one_ne_zero,
        map_sum]
  have hint : ∀ i ∈ s, Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
      L z (TauCeti.PDE.cauchyStress μ (u i) (p i) (c + R • (z : Vec3)) (z : Vec3)))
      (volume : Measure Vec3).toSphere := fun i hi ↦
    (hL.clm_apply (continuous_sphere_cauchyStress hU hsph (hu i hi)
      (hp i hi))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [hpt]; rw [integral_toSphere_finset_sum s hint, Finset.smul_sum, ← Finset.sum_neg_distrib]

private lemma stokesMfs_sphere_sum {P N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ} (μ : ℝ)
    (hR : ∀ k, 0 < R k) (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k))
    (lam : Fin P → Fin N × Fin 3 → ℝ) (k : Fin P)
    {L : Metric.sphere (0 : Vec3) 1 → Vec3 →L[ℝ] Vec3} (hL : Continuous L) :
    -(R k ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
        L z (TauCeti.PDE.cauchyStress μ (stokesMfsVel μ Y lam) (stokesMfsPress Y lam)
          (c k + R k • (z : Vec3)) (z : Vec3)) ∂(volume : Measure Vec3).toSphere) =
      ∑ k' : Fin P, ∑ j : Fin N, -(R k ^ 2 • ∫ z : Metric.sphere (0 : Vec3) 1,
        L z (TauCeti.PDE.cauchyStress μ
          (fun x ↦ TauCeti.PDE.stokesletVel 3 μ (WithLp.toLp 2 fun β ↦ lam k' (j, β)) (x - Y k' j))
          (fun x ↦ TauCeti.PDE.stokesletPress 3 (WithLp.toLp 2 fun β ↦ lam k' (j, β)) (x - Y k' j))
          (c k + R k • (z : Vec3)) (z : Vec3)) ∂(volume : Measure Vec3).toSphere) := by
  obtain ⟨hU_open, hsph_U⟩ := sphere_subset_compl_proxies hR hsep hY k
  let U : Set Vec3 := ⋂ (k' : Fin P) (j : Fin N), ({Y k' j}ᶜ : Set Vec3)
  have hmaps : ∀ k' j, MapsTo (fun x : Vec3 ↦ x - Y k' j) U ({0}ᶜ : Set Vec3) := fun k' j x hx ↦ by
    simp only [U, mem_iInter, mem_compl_singleton_iff] at hx
    exact mem_compl_singleton_iff.mpr (sub_ne_zero.mpr (hx k' j))
  let F_vec : Fin P → Fin N → Vec3 := fun k' j ↦ WithLp.toLp 2 fun β ↦ lam k' (j, β)
  have hu_cd : ∀ k' j, ContDiffOn ℝ 1
      (fun x ↦ TauCeti.PDE.stokesletVel 3 μ (F_vec k' j) (x - Y k' j)) U := fun k' j ↦
    ((TauCeti.PDE.contDiffOn_stokesletVel 3 μ _).of_le (by simp)).comp
      (contDiffOn_id.sub contDiffOn_const) (hmaps k' j)
  have hp_cont : ∀ k' j, ContinuousOn
      (fun x ↦ TauCeti.PDE.stokesletPress 3 (F_vec k' j) (x - Y k' j)) U := fun k' j ↦
    (TauCeti.PDE.contDiffOn_stokesletPress 3 _).continuousOn.comp
      (continuousOn_id.sub continuousOn_const) (hmaps k' j)
  have hu_eq : stokesMfsVel μ Y lam = fun x ↦ ∑ k' : Fin P, ∑ j : Fin N,
      TauCeti.PDE.stokesletVel 3 μ (F_vec k' j) (x - Y k' j) :=
    funext fun x ↦ (stokesMfsVel_def μ Y lam x).trans
      (Finset.sum_congr rfl fun k' _ ↦ stokesBodyVel_eq_sum_stokesletVel μ (Y k') (lam k') x)
  have hp_eq : stokesMfsPress Y lam = fun x ↦ ∑ k' : Fin P, ∑ j : Fin N,
      TauCeti.PDE.stokesletPress 3 (F_vec k' j) (x - Y k' j) :=
    funext fun x ↦ (stokesMfsPress_def Y lam x).trans
      (Finset.sum_congr rfl fun k' _ ↦ stokesBodyPress_eq_sum_stokesletPress (Y k') (lam k') x)
  rw [hu_eq, hp_eq, sphereTractionMap_sum Finset.univ hU_open hsph_U hL
    (fun k' _ ↦ ContDiffOn.sum fun j _ ↦ hu_cd k' j)
    (fun k' _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦ hp_cont k' j)]
  exact Finset.sum_congr rfl fun k' _ ↦ sphereTractionMap_sum Finset.univ hU_open hsph_U hL
    (fun j _ ↦ hu_cd k' j) (fun j _ ↦ hp_cont k' j)

/-- **Multi-sphere Stokeslet MFS hydrodynamic force extraction.** On well-separated spheres with
interior proxy points $y_j^{(k)} \in B(c^{(k)}, R^{(k)})$, the `α`-component of `sphereFluidForce`
on sphere $k$ equals $\sum_{j=1}^N \lambda_j^{(k), \alpha}$. -/
theorem sphereFluidForce_stokesMfs {P N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ} {μ : ℝ}
    (hR : ∀ k, 0 < R k) (hμ : 0 < μ)
    (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k))
    (lam : Fin P → Fin N × Fin 3 → ℝ) (k : Fin P) (α : Fin 3) :
    (sphereFluidForce (c k) (R k) μ (stokesMfsVel μ Y lam) (stokesMfsPress Y lam)).ofLp α =
      ∑ j : Fin N, lam k (j, α) := by
  have hsum := stokesMfs_sphere_sum μ hR hsep hY lam k
    (L := fun _ ↦ ContinuousLinearMap.id ℝ Vec3) continuous_const
  simp only [ContinuousLinearMap.id_apply, ← sphereOutwardTractionForce_def,
    ← sphereFluidForce_def] at hsum
  have hterm : ∀ k' : Fin P, (∑ j : Fin N, sphereFluidForce (c k) (R k) μ
      (fun x ↦ TauCeti.PDE.stokesletVel 3 μ (WithLp.toLp 2 fun β ↦ lam k' (j, β)) (x - Y k' j))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 (WithLp.toLp 2 fun β ↦ lam k' (j, β)) (x - Y k' j))) =
      if k' = k then ∑ j : Fin N, (WithLp.toLp 2 fun β ↦ lam k (j, β) : Vec3) else 0 := fun k' ↦ by
    split_ifs with hk'
    · subst hk'; exact Finset.sum_congr rfl fun j _ ↦
        sphereFluidForce_stokeslet_of_mem_ball (hR k') hμ (hY k' j) _
    · exact Finset.sum_eq_zero fun j _ ↦ sphereFluidForce_stokeslet_of_outside_closedBall (hR k) hμ
        (lt_dist_of_mem_other_sphereBody hsep (Ne.symm hk') (hY k' j)) _
  rw [hsum]; simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ k]; simp

/-- **Multi-sphere Stokeslet MFS hydrodynamic torque extraction.** On well-separated spheres with
interior proxy points $y_j^{(k)} \in B(c^{(k)}, R^{(k)})$, `sphereFluidTorque` about $c^{(k)}$ on
sphere $k$ equals $\sum_{j=1}^N (y_j^{(k)} - c^{(k)}) \times \lambda_j^{(k)}$. -/
theorem sphereFluidTorque_stokesMfs {P N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ} {μ : ℝ}
    (hR : ∀ k, 0 < R k) (hμ : 0 < μ)
    (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k))
    (lam : Fin P → Fin N × Fin 3 → ℝ) (k : Fin P) :
    (sphereFluidTorque (c k) (R k) μ (stokesMfsVel μ Y lam) (stokesMfsPress Y lam)).ofLp =
      ∑ j : Fin N, (Y k j - c k).ofLp ⨯₃ fun α ↦ lam k (j, α) := by
  have hL : Continuous fun z : Metric.sphere (0 : Vec3) 1 ↦
      crossBilinCLM ((c k + R k • (z : Vec3)) - c k) := crossBilinCLM.continuous.comp
    ((continuous_const.add (continuous_subtype_val.const_smul (R k))).sub continuous_const)
  have hlhs : sphereFluidTorque (c k) (R k) μ (stokesMfsVel μ Y lam) (stokesMfsPress Y lam) =
      ∑ k' : Fin P, ∑ j : Fin N, sphereFluidTorque (c k) (R k) μ
        (fun x ↦ TauCeti.PDE.stokesletVel 3 μ (WithLp.toLp 2 fun β ↦ lam k' (j, β)) (x - Y k' j))
        (fun x ↦ TauCeti.PDE.stokesletPress 3 (WithLp.toLp 2 fun β ↦ lam k' (j, β))
          (x - Y k' j)) := stokesMfs_sphere_sum μ hR hsep hY lam k hL
  have hterm : ∀ k' : Fin P, (∑ j : Fin N, sphereFluidTorque (c k) (R k) μ
      (fun x ↦ TauCeti.PDE.stokesletVel 3 μ (WithLp.toLp 2 fun β ↦ lam k' (j, β)) (x - Y k' j))
      (fun x ↦ TauCeti.PDE.stokesletPress 3 (WithLp.toLp 2 fun β ↦ lam k' (j, β)) (x - Y k' j))) =
      if k' = k then ∑ j : Fin N, (WithLp.toLp 2 ((Y k j - c k).ofLp ⨯₃ fun α ↦ lam k (j, α)) :
        Vec3) else 0 := fun k' ↦ by
    split_ifs with hk'
    · subst hk'; refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext α; exact congrFun (sphereFluidTorque_stokeslet_of_mem_ball (hR k') hμ (hY k' j) _) α
    · exact Finset.sum_eq_zero fun j _ ↦
        sphereFluidTorque_stokeslet_of_outside_closedBall (hR k) hμ
          (lt_dist_of_mem_other_sphereBody hsep (Ne.symm hk') (hY k' j)) _
  rw [hlhs]; simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ k]; ext α; simp

/-- **Sign-discrepancy witness for the literal outward-normal traction integral.** For the unit
sphere $B(0, 1) \subset \mathbb{R}^3$ ($R = 1$, $\mu = 1$) with a unit Stokeslet $F = e_1 \ne 0$ at
the origin, `sphereOutwardTractionForce` evaluates to $-F$ and is strictly unequal to $+F$. -/
theorem sphereOutwardTractionForce_stokeslet_ne :
    let F : Vec3 := EuclideanSpace.single 0 1
    sphereOutwardTractionForce 0 1 1
        (TauCeti.PDE.stokesletVel 3 1 F) (TauCeti.PDE.stokesletPress 3 F) = -F ∧
      sphereOutwardTractionForce 0 1 1
        (TauCeti.PDE.stokesletVel 3 1 F) (TauCeti.PDE.stokesletPress 3 F) ≠ F := by
  intro F
  have hmem : (0 : Vec3) ∈ Metric.ball (0 : Vec3) 1 := by simp
  have heq : sphereOutwardTractionForce 0 1 1
      (TauCeti.PDE.stokesletVel 3 1 F) (TauCeti.PDE.stokesletPress 3 F) = -F := by
    simpa [sub_zero] using
      sphereOutwardTractionForce_stokeslet_of_mem_ball zero_lt_one zero_lt_one hmem F
  refine ⟨heq, ?_⟩; rw [heq]; intro hcontra
  have h0 : (-F) 0 = F 0 := congrArg (fun v : Vec3 ↦ v 0) hcontra
  simp [F] at h0; linarith

end Papers.arxiv_2409_04215

end
