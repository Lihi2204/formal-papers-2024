module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpPoincare
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Cartesian Meshes, Piecewise-Constant Projections, and Dyadic Mesh Hierarchies

This module formalizes uniform Cartesian meshes $\mathcal{T}_H$, piecewise-constant spaces
$\mathbb{Q}^0(\mathcal{T}_H)$, the $L^2$-orthogonal projections $\Pi_H$, and nested dyadic mesh
hierarchies $\{\mathcal{T}_\ell\}_{\ell=0}^L$ from Sections 1, 2.1, and 3.3 of `arXiv:2407.18671`.

## Main declarations

* `CartesianMesh`: finite partition of an open set $\Omega \subset \mathbb{R}^{n+1}$ (up to
  measure zero) into open coordinate cubes of side length $H > 0$.
* `CartesianMesh.cellIndicator`, `CartesianMesh.piecewiseConstSpace`, `CartesianMesh.l2Proj`:
  cell indicator functions $\chi_T \in L^2(\Omega)$, piecewise-constant space
  $\mathbb{Q}^0(\mathcal{T}_H)$, and $L^2$-orthogonal projection $\Pi_H$.
* `CartesianMesh.norm_l2Proj_le`, `CartesianMesh.norm_sub_l2Proj_le`,
  `CartesianMesh.norm_sum_l2Proj_sq_eq`: $L^2$-contraction, sharp cellwise Neumann–Poincaré
  estimate $\|u - \Pi_H u\|_{L^2(\Omega)} \le (H / \pi) \|\nabla u\|_{L^2(\Omega)}$, and
  Gram-matrix identity $\|\sum_j c_j \Pi_H f_j\|_{L^2(\Omega)}^2 = H^{n+1} \mathbf{c}^T \mathbf{P}^T
  \mathbf{P} \mathbf{c}$.
* `DyadicMeshHierarchy`: nested dyadic Cartesian meshes with $H_\ell = H_0 / 2^\ell$, $2^{n+1}$
  children per coarse cell, integral additivity, and nested piecewise-constant spaces.

## Source correspondence

Formalizes the Cartesian mesh hierarchy of Section 2.1 and the projection estimates
`L2norm-lower-bound-lincomb-L2projections`, `L2-proj-reduced-norm-condition`, and
`L2-complementary-projection-L2norm-condition` of `arXiv:2407.18671`.

## Formalization notes

None.
-/

public section

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace Function TauCeti FiniteElement

namespace Papers.arxiv_2407_18671

private lemma coeFn_finset_sum_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type*} (s : Finset κ) (f : κ → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simpa using hx
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
      rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

/-! ### Uniform Cartesian meshes and $L^2$-projections -/

/-- A uniform Cartesian mesh $\mathcal{T}_H$ of $\Omega \subset \mathbb{R}^{n+1}$ with mesh size
$H > 0$: a finite pairwise-disjoint collection of open cubes of side length $H$ covering $\Omega$
up to a set of Lebesgue measure zero. -/
structure CartesianMesh {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (H : ℝ)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Positivity of the mesh size $H > 0$. -/
  meshSize_pos : 0 < H
  /-- Lower corner of each mesh cell. -/
  lo : ι → Fin (n + 1) → ℝ
  /-- Upper corner of each mesh cell. -/
  hi : ι → Fin (n + 1) → ℝ
  /-- Every cell is a coordinate cube of side length $H$. -/
  side_eq : ∀ i k, hi i k - lo i k = H
  /-- Every open cell lies inside $\Omega$. -/
  cell_le : ∀ i, FiniteElement.openBox (lo i) (hi i) ≤ Ω
  /-- Distinct cells are pairwise disjoint. -/
  pairwise_disjoint :
    Pairwise (Disjoint on fun i ↦ (FiniteElement.openBox (lo i) (hi i) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))))
  /-- The union of cells covers $\Omega$ up to a null set. -/
  ae_cover :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
      ⋃ i, (FiniteElement.openBox (lo i) (hi i) : Set (EuclideanSpace ℝ (Fin (n + 1))))) = 0

namespace CartesianMesh

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H : ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh Ω H ι)

/-- The open box cell $T_i \in \mathcal{T}_H$. -/
def cell (i : ι) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  FiniteElement.openBox (M.lo i) (M.hi i)

theorem cell_def (i : ι) : M.cell i = FiniteElement.openBox (M.lo i) (M.hi i) := by rfl

theorem cell_le_dom (i : ι) : M.cell i ≤ Ω := M.cell_le i

theorem cell_subset_dom (i : ι) :
    (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  SetLike.coe_subset_coe.mpr (M.cell_le i)

theorem lo_lt_hi (i : ι) (k : Fin (n + 1)) : M.lo i k < M.hi i k := by
  linarith [M.side_eq i k, M.meshSize_pos]

theorem boxMeshSize_cell (i : ι) : FiniteElement.boxMeshSize (M.lo i) (M.hi i) = H := by
  simp only [FiniteElement.boxMeshSize_def, Finset.univ_nonempty, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun k _ ↦ (M.side_eq i k).le
  · exact le_trans (M.side_eq i 0).ge (Finset.le_sup' (fun k ↦ M.hi i k - M.lo i k)
      (Finset.mem_univ (0 : Fin (n + 1))))

theorem volume_cell (i : ι) :
    volume (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ENNReal.ofReal (H ^ (n + 1)) := by
  rw [cell_def, FiniteElement.volume_openBox_of_le (fun k ↦ (M.lo_lt_hi i k).le)]
  simp [M.side_eq]

theorem volume_real_cell (i : ι) :
    volume.real (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) = H ^ (n + 1) := by
  rw [Measure.real, M.volume_cell, ENNReal.toReal_ofReal (pow_nonneg M.meshSize_pos.le _)]

theorem volume_cell_ne_top (i : ι) :
    volume (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ∞ := by
  rw [M.volume_cell]; exact ENNReal.ofReal_ne_top

theorem volume_restrict_cell_ne_top (i : ι) :
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ∞ := by
  rw [Measure.restrict_apply (M.cell i).isOpen.measurableSet,
    inter_eq_left.mpr (M.cell_subset_dom i)]
  exact M.volume_cell_ne_top i

theorem isFiniteMeasure_cell (i : ι) :
    IsFiniteMeasure (volume.restrict (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (M.volume_cell_ne_top i).lt_top⟩

/-- The integral over $\Omega$ decomposes as the sum of integrals over all cells $T_i$. -/
theorem setIntegral_eq_sum_cells {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF : IntegrableOn F (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x =
      ∑ i : ι, ∫ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x := by
  have hsub : (⋃ i : ι, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    iUnion_subset fun i ↦ M.cell_subset_dom i
  have hae : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume]
      ⋃ i : ι, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [ae_eq_set]
    refine ⟨M.ae_cover, ?_⟩
    rw [sdiff_eq_empty.mpr hsub, measure_empty]
  have hunion : (⋃ i : ι, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      ⋃ i ∈ (Finset.univ : Finset ι), (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x; simp
  rw [setIntegral_congr_set hae, hunion]
  exact integral_biUnion_finset Finset.univ
    (fun i _ ↦ (M.cell i).isOpen.measurableSet)
    (fun i _ j _ hij ↦ M.pairwise_disjoint hij)
    (fun i _ ↦ hF.mono_set (M.cell_subset_dom i))

/-- The indicator function $\chi_{T_i} \in L^2(\Omega)$ of cell $T_i$. -/
noncomputable def cellIndicator (i : ι) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  indicatorConstLp 2 (M.cell i).isOpen.measurableSet (M.volume_restrict_cell_ne_top i) (1 : ℝ)

theorem cellIndicator_coeFn_ae (i : ι) :
    (M.cellIndicator i : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- Inner product with $\chi_{T_i}$ equals the cell integral $\int_{T_i} f\,\mathrm{d}x$. -/
theorem inner_cellIndicator_eq_setIntegral
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (i : ι) :
    ⟪f, M.cellIndicator i⟫_ℝ =
      ∫ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪(f : _ → ℝ) x, (M.cellIndicator i : _ → ℝ) x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun x ↦ f x) := by
    filter_upwards [M.cellIndicator_coeFn_ae i] with x hx
    rw [hx]
    by_cases hxi : x ∈ (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))
    · simp [hxi]
    · simp [hxi]
  rw [integral_congr_ae hcongr, integral_indicator (M.cell i).isOpen.measurableSet,
    Measure.restrict_restrict (M.cell i).isOpen.measurableSet,
    inter_eq_left.mpr (M.cell_subset_dom i)]

/-- Orthogonality and norm of cell indicators:
$(\chi_{T_i}, \chi_{T_j})_{L^2(\Omega)} = H^{n+1} \delta_{ij}$. -/
theorem inner_cellIndicator_eq (i j : ι) :
    ⟪M.cellIndicator i, M.cellIndicator j⟫_ℝ = if i = j then H ^ (n + 1) else 0 := by
  rw [M.inner_cellIndicator_eq_setIntegral]
  have hcongr : (M.cellIndicator i : _ → ℝ) =ᵐ[
      volume.restrict (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom j) (M.cellIndicator_coeFn_ae i)
  rw [integral_congr_ae hcongr, integral_indicator (M.cell i).isOpen.measurableSet,
    Measure.restrict_restrict (M.cell i).isOpen.measurableSet, setIntegral_const, smul_eq_mul,
    mul_one]
  split_ifs with hij
  · subst hij; rw [inter_self, M.volume_real_cell]
  · have hdisj : (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅ :=
      (M.pairwise_disjoint hij).inter_eq
    rw [hdisj, Measure.real, measure_empty, ENNReal.toReal_zero]

theorem norm_cellIndicator_sq (i : ι) : ‖M.cellIndicator i‖ ^ 2 = H ^ (n + 1) := by
  rw [← real_inner_self_eq_norm_sq, M.inner_cellIndicator_eq]
  simp

/-- The cell indicators $\{\chi_T : T \in \mathcal{T}_H\}$ are linearly independent in
$L^2(\Omega)$. -/
theorem linearIndependent_cellIndicator : LinearIndependent ℝ M.cellIndicator := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congr_arg (fun v ↦ ⟪v, M.cellIndicator i⟫_ℝ) hc
  simp only [sum_inner, real_inner_smul_left, inner_zero_left, M.inner_cellIndicator_eq,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ M.meshSize_pos.ne')

/-- The piecewise-constant finite element space
$\mathbb{Q}^0(\mathcal{T}_H) = \mathrm{span}\{\chi_T : T \in \mathcal{T}_H\} \subset L^2(\Omega)$.
-/
noncomputable def piecewiseConstSpace :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :=
  Submodule.span ℝ (Set.range M.cellIndicator)

theorem cellIndicator_mem_piecewiseConstSpace (i : ι) :
    M.cellIndicator i ∈ M.piecewiseConstSpace :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The $L^2$-orthogonal projection $\Pi_H : L^2(\Omega) \to \mathbb{Q}^0(\mathcal{T}_H)$ defined
by cellwise averages $\Pi_H f = \sum_{T \in \mathcal{T}_H} \bigl(\fint_T f\bigr)\chi_T$. -/
noncomputable def l2Proj
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ∑ i : ι, (⨍ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x) • M.cellIndicator i

theorem l2Proj_def (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    M.l2Proj f =
      ∑ i : ι,
        (⨍ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x) • M.cellIndicator i := by
  rfl

theorem l2Proj_mem_piecewiseConstSpace
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    M.l2Proj f ∈ M.piecewiseConstSpace :=
  Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (M.cellIndicator_mem_piecewiseConstSpace i)

/-- Norm squared of any linear combination of cell indicators:
$\|\sum_i c_i \chi_{T_i}\|_{L^2(\Omega)}^2 = H^{n+1} \sum_i c_i^2$. -/
theorem norm_sum_smul_cellIndicator_sq (c : ι → ℝ) :
    ‖∑ i : ι, c i • M.cellIndicator i‖ ^ 2 = H ^ (n + 1) * ∑ i : ι, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, M.inner_cellIndicator_eq,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem inner_l2Proj_cellIndicator
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (i : ι) :
    ⟪M.l2Proj f, M.cellIndicator i⟫_ℝ = ⟪f, M.cellIndicator i⟫_ℝ := by
  rw [l2Proj_def, sum_inner]
  simp only [real_inner_smul_left, M.inner_cellIndicator_eq, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [M.inner_cellIndicator_eq_setIntegral, setAverage_eq, smul_eq_mul, M.volume_real_cell]
  field_simp [pow_ne_zero (n + 1) M.meshSize_pos.ne']

/-- Galerkin orthogonality of $\Pi_H$: $(f - \Pi_H f, g)_{L^2(\Omega)} = 0$ for all
$g \in \mathbb{Q}^0(\mathcal{T}_H)$. -/
theorem inner_sub_l2Proj_eq_zero_of_mem
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hg : g ∈ M.piecewiseConstSpace) :
    ⟪f - M.l2Proj f, g⟫_ℝ = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      rw [inner_sub_left, M.inner_l2Proj_cellIndicator, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

theorem l2Proj_add (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    M.l2Proj (f + g) = M.l2Proj f + M.l2Proj g := by
  rw [l2Proj_def, l2Proj_def, l2Proj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  congr 1
  simp only [setAverage_eq, ← M.inner_cellIndicator_eq_setIntegral, inner_add_left, smul_add]

theorem l2Proj_smul (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    M.l2Proj (c • f) = c • M.l2Proj f := by
  rw [l2Proj_def, l2Proj_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hcoe : ((c • f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
      volume.restrict (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ c * (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom i) (Lp.coeFn_smul c f)
  rw [setAverage_eq, setAverage_eq, integral_congr_ae hcoe, integral_const_mul, smul_eq_mul,
    smul_eq_mul]
  ring

theorem l2Proj_sub (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    M.l2Proj (f - g) = M.l2Proj f - M.l2Proj g := by
  rw [sub_eq_add_neg, M.l2Proj_add, ← neg_one_smul ℝ g, M.l2Proj_smul, neg_one_smul,
    ← sub_eq_add_neg]

@[simp] theorem l2Proj_zero : M.l2Proj 0 = 0 := by
  simpa using M.l2Proj_smul 0 0

theorem l2Proj_sum {κ : Type*} (s : Finset κ)
    (f : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    M.l2Proj (∑ j ∈ s, f j) = ∑ j ∈ s, M.l2Proj (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, M.l2Proj_add, ih, Finset.sum_insert ha]

theorem l2Proj_cellIndicator (i : ι) : M.l2Proj (M.cellIndicator i) = M.cellIndicator i := by
  rw [l2Proj_def]
  have havg : ∀ j : ι,
      (⨍ x in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        (M.cellIndicator i : _ → ℝ) x) = if i = j then 1 else 0 := by
    intro j
    rw [setAverage_eq, smul_eq_mul, ← M.inner_cellIndicator_eq_setIntegral,
      M.inner_cellIndicator_eq, M.volume_real_cell]
    split_ifs
    · field_simp [pow_ne_zero (n + 1) M.meshSize_pos.ne']
    · simp
  simp_rw [havg]
  simp

theorem l2Proj_eq_self_of_mem
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hg : g ∈ M.piecewiseConstSpace) : M.l2Proj g = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨i, rfl⟩; exact M.l2Proj_cellIndicator i
  | zero => simp
  | add x y _ _ hx hy => rw [M.l2Proj_add, hx, hy]
  | smul c x _ hx => rw [M.l2Proj_smul, hx]

/-- Characterization of $\Pi_H f = 0$: all cell integrals vanish. -/
theorem l2Proj_eq_zero_iff
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    M.l2Proj f = 0 ↔
      ∀ i : ι, ∫ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x = 0 := by
  constructor
  · intro h i
    have hi := M.inner_l2Proj_cellIndicator f i
    rw [h, inner_zero_left, M.inner_cellIndicator_eq_setIntegral] at hi
    exact hi.symm
  · intro h
    rw [l2Proj_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [setAverage_eq, h i, smul_zero, zero_smul]

/-- Pythagorean decomposition $\|f\|_{L^2(\Omega)}^2 = \|\Pi_H f\|_{L^2(\Omega)}^2 +
\|f - \Pi_H f\|_{L^2(\Omega)}^2$. -/
theorem norm_l2Proj_sq_add_norm_sub_l2Proj_sq
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ‖M.l2Proj f‖ ^ 2 + ‖f - M.l2Proj f‖ ^ 2 = ‖f‖ ^ 2 := by
  have horth : ⟪f - M.l2Proj f, M.l2Proj f⟫_ℝ = 0 :=
    M.inner_sub_l2Proj_eq_zero_of_mem f (M.l2Proj_mem_piecewiseConstSpace f)
  have h : ‖(f - M.l2Proj f) + M.l2Proj f‖ ^ 2 =
      ‖f - M.l2Proj f‖ ^ 2 + ‖M.l2Proj f‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; ring
  rw [sub_add_cancel] at h
  linarith

/-- Contraction property of $\Pi_H$: $\|\Pi_H f\|_{L^2(\Omega)} \le \|f\|_{L^2(\Omega)}$
(Eq. `L2-proj-reduced-norm-condition`). -/
theorem norm_l2Proj_le
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ‖M.l2Proj f‖ ≤ ‖f‖ := by
  have hsq : ‖M.l2Proj f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    linarith [M.norm_l2Proj_sq_add_norm_sub_l2Proj_sq f, sq_nonneg ‖f - M.l2Proj f‖]
  nlinarith [norm_nonneg (M.l2Proj f), norm_nonneg f]

/-- Cellwise a.e. identity for $\Pi_H f$: on cell $T_i$, $\Pi_H f$ equals the cell average
$\fint_{T_i} f$. -/
theorem l2Proj_coeFn_ae_cell
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (i : ι) :
    ∀ᵐ x ∂volume.restrict (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (M.l2Proj f : _ → ℝ) x =
        ⨍ y in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f y := by
  have hsum : (M.l2Proj f : _ → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ ∑ j : ι,
        (⨍ y in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))), f y) *
          (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [l2Proj_def]
    have h1 := coeFn_finset_sum_lp Finset.univ
      (fun j : ι ↦
        (⨍ y in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))), f y) • M.cellIndicator j)
    have h2 : ∀ j : ι,
        (((⨍ y in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))), f y) •
            M.cellIndicator j : Lp ℝ 2 _) : _ → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ (⨍ y in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))), f y) *
          (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x :=
      fun j ↦ by
        filter_upwards [Lp.coeFn_smul
            (⨍ y in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))), f y) (M.cellIndicator j),
          M.cellIndicator_coeFn_ae j] with x hxs hxi
        simp [hxs, hxi]
    have hall := ae_all_iff.mpr h2
    filter_upwards [h1, hall] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun j _ ↦ hx2 j
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom i) hsum,
      ae_restrict_mem (M.cell i).isOpen.measurableSet] with x hx hxi
  rw [hx]
  rw [Finset.sum_eq_single i]
  · simp [hxi]
  · intro j _ hji
    have hnot : x ∉ (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Set.disjoint_left.mp (M.pairwise_disjoint hji.symm) hxi
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Sharp cellwise Neumann–Poincaré projection estimate**
(Eq. `L2-complementary-projection-L2norm-condition`): for every $u \in H^1(\Omega)$,
$\|u - \Pi_H u\|_{L^2(\Omega)} \le \frac{H}{\pi} \|\nabla u\|_{L^2(\Omega)}$. -/
theorem norm_sub_l2Proj_le (u : W1p volume Ω 2) :
    ‖W1p.value u - M.l2Proj (W1p.value u)‖ ≤ (H / π) * ‖W1p.gradient u‖ := by
  have hsq : ‖W1p.value u - M.l2Proj (W1p.value u)‖ ^ 2 ≤
      ((H / π) * ‖W1p.gradient u‖) ^ 2 := by
    have hlhs_sq : ‖W1p.value u - M.l2Proj (W1p.value u)‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ((W1p.value u - M.l2Proj (W1p.value u) : _ → ℝ) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
    rw [mul_pow, hlhs_sq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hval_int : IntegrableOn
        (fun x ↦ ((W1p.value u - M.l2Proj (W1p.value u) : _ → ℝ) x) ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      (Lp.memLp (W1p.value u - M.l2Proj (W1p.value u))).integrable_sq
    have hgrad_int : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      have h0 := TauCeti.PDE.integrable_norm_jetField_snd_sq u
      simp only [TauCeti.PDE.jetField_apply] at h0
      exact h0
    rw [M.setIntegral_eq_sum_cells hval_int, M.setIntegral_eq_sum_cells hgrad_int,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let u_i : W1p volume (M.cell i) 2 := W1p.restrictL (M.cell_le i) u
    have hval_i : W1p.value u_i =ᵐ[
        volume.restrict (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))] W1p.value u :=
      W1p.value_restrictL_ae (M.cell_le i) u
    have hgrad_i : W1p.gradient u_i =ᵐ[
        volume.restrict (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))] W1p.gradient u :=
      W1p.gradient_restrictL_ae (M.cell_le i) u
    have havg_eq :
        ⨍ y in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value u_i y =
        ⨍ y in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value u y := by
      simp only [setAverage_eq]
      rw [integral_congr_ae hval_i]
    have hlhs : ∫ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ((W1p.value u - M.l2Proj (W1p.value u) : _ → ℝ) x) ^ 2 =
        ∫ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (W1p.value u_i x -
            ⨍ y in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value u_i y) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom i)
          (Lp.coeFn_sub (W1p.value u) (M.l2Proj (W1p.value u))),
        M.l2Proj_coeFn_ae_cell (W1p.value u) i, hval_i] with x hsub hproj hvi
      rw [hsub, Pi.sub_apply, hproj, hvi, havg_eq]
    have hrhs :
        ∫ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient u x‖ ^ 2 =
          ‖W1p.gradient u_i‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_i] with x hx
      rw [hx]
    rw [hlhs, hrhs]
    have hnp := Sobolev.setIntegral_value_sub_average_sq_le_openBox (M.lo_lt_hi i) u_i
    rw [M.boxMeshSize_cell i] at hnp
    exact hnp
  nlinarith [norm_nonneg (W1p.value u - M.l2Proj (W1p.value u)),
    mul_nonneg (div_nonneg M.meshSize_pos.le Real.pi_pos.le) (norm_nonneg (W1p.gradient u))]

/-- Gram-matrix identity for projected basis functions
(Eq. `L2norm-lower-bound-lincomb-L2projections`):
$\|\sum_j c_j \Pi_H f_j\|_{L^2(\Omega)}^2 = H^{n+1} \mathbf{c}^T \mathbf{P}^T \mathbf{P}
\mathbf{c}$, where $\mathbf{P}_{ij} = \fint_{T_i} f_j$. -/
theorem norm_sum_l2Proj_sq_eq {κ : Type*} [Fintype κ]
    (f : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (c : κ → ℝ) :
    ‖∑ j : κ, c j • M.l2Proj (f j)‖ ^ 2 =
      H ^ (n + 1) *
        (c ⬝ᵥ ((Matrix.of fun (i : ι) (j : κ) ↦
            ⨍ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f j x)ᵀ *
          Matrix.of fun (i : ι) (j : κ) ↦
            ⨍ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f j x) *ᵥ c) := by
  let P : Matrix ι κ ℝ :=
    Matrix.of fun i j ↦ ⨍ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), f j x
  have hsum : ∑ j : κ, c j • M.l2Proj (f j) =
      ∑ i : ι, (P *ᵥ c) i • M.cellIndicator i := by
    simp_rw [l2Proj_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum, M.norm_sum_smul_cellIndicator_sq]
  congr 1
  change ∑ i : ι, (P *ᵥ c) i ^ 2 = c ⬝ᵥ (Pᵀ * P) *ᵥ c
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

end CartesianMesh

/-! ### Dyadic Cartesian mesh hierarchy -/

/-- A nested dyadic hierarchy $\{\mathcal{T}_\ell\}_{\ell=0}^L$ of uniform Cartesian meshes on
$\Omega \subset \mathbb{R}^{n+1}$ with mesh sizes $H_\ell = H_0 / 2^\ell$, where each cell of
$\mathcal{T}_{\ell-1}$ is partitioned up to measure zero into $2^{n+1}$ child cells of
$\mathcal{T}_\ell$. -/
structure DyadicMeshHierarchy {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (H₀ : ℝ) (L : ℕ) where
  /-- Index type of cells at level $\ell$. -/
  Idx : Fin (L + 1) → Type
  /-- Finiteness of the cell index set at every level. -/
  fintypeIdx : ∀ ℓ, Fintype (Idx ℓ)
  /-- Decidable equality on cell indices at every level. -/
  decEqIdx : ∀ ℓ, DecidableEq (Idx ℓ)
  /-- The uniform Cartesian mesh $\mathcal{T}_\ell$ of mesh size $H_0 / 2^\ell$. -/
  mesh : ∀ ℓ : Fin (L + 1),
    @CartesianMesh n Ω (H₀ / (2 : ℝ) ^ (ℓ : ℕ)) (Idx ℓ) (fintypeIdx ℓ) (decEqIdx ℓ)
  /-- Parent cell map $\mathcal{T}_{\ell+1} \to \mathcal{T}_\ell$. -/
  parent : ∀ ℓ : Fin L, Idx ℓ.succ → Idx ℓ.castSucc
  /-- Each child cell is contained in its parent cell. -/
  child_le_parent : ∀ (ℓ : Fin L) (K : Idx ℓ.succ),
    (mesh ℓ.succ).cell K ≤ (mesh ℓ.castSucc).cell (parent ℓ K)
  /-- Every coarse cell has exactly $2^{n+1}$ children. -/
  card_children : ∀ (ℓ : Fin L) (T : Idx ℓ.castSucc),
    @Finset.card _ (@Finset.filter _ (fun K ↦ parent ℓ K = T)
      (fun K ↦ (decEqIdx ℓ.castSucc) (parent ℓ K) T) (@Finset.univ _ (fintypeIdx ℓ.succ))) =
      2 ^ (n + 1)
  /-- The children of each coarse cell cover it up to a null set. -/
  ae_cover_parent : ∀ (ℓ : Fin L) (T : Idx ℓ.castSucc),
    volume (((mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
      ⋃ K ∈ {K : Idx ℓ.succ | parent ℓ K = T},
        ((mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1))))) = 0

namespace DyadicMeshHierarchy

variable {n L : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H₀ : ℝ}

/-- Fintype instance for cell indices of a dyadic mesh hierarchy. -/
instance instFintypeIdx (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) :
    Fintype (ℋ.Idx ℓ) :=
  ℋ.fintypeIdx ℓ

/-- DecidableEq instance for cell indices of a dyadic mesh hierarchy. -/
instance instDecidableEqIdx (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) :
    DecidableEq (ℋ.Idx ℓ) :=
  ℋ.decEqIdx ℓ

/-- Mesh size $H_\ell = H_0 / 2^\ell$ at level $\ell$. -/
noncomputable def meshSize (_ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) : ℝ :=
  H₀ / (2 : ℝ) ^ (ℓ : ℕ)

theorem meshSize_def (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) :
    ℋ.meshSize ℓ = H₀ / (2 : ℝ) ^ (ℓ : ℕ) := by rfl

theorem meshSize_pos (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) :
    0 < ℋ.meshSize ℓ := (ℋ.mesh ℓ).meshSize_pos

/-- Dyadic halving relation $H_\ell = 2 H_{\ell+1}$. -/
theorem meshSize_castSucc_eq_two_mul_succ (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L) :
    ℋ.meshSize ℓ.castSucc = 2 * ℋ.meshSize ℓ.succ := by
  simp only [meshSize_def, Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

/-- The set of children $\mathrm{ref}(T)$ of a coarse cell $T \in \mathcal{T}_\ell$. -/
def children (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L) (T : ℋ.Idx ℓ.castSucc) :
    Finset (ℋ.Idx ℓ.succ) :=
  Finset.univ.filter fun K ↦ ℋ.parent ℓ K = T

theorem mem_children_iff (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L)
    (T : ℋ.Idx ℓ.castSucc) (K : ℋ.Idx ℓ.succ) :
    K ∈ ℋ.children ℓ T ↔ ℋ.parent ℓ K = T := by
  simp [children]

theorem card_children_eq (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L) (T : ℋ.Idx ℓ.castSucc) :
    (ℋ.children ℓ T).card = 2 ^ (n + 1) :=
  ℋ.card_children ℓ T

/-- Element count doubling: $N_{\ell+1} = 2^{n+1} N_\ell$. -/
theorem card_idx_succ (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L) :
    Fintype.card (ℋ.Idx ℓ.succ) = 2 ^ (n + 1) * Fintype.card (ℋ.Idx ℓ.castSucc) := by
  have hpart : (Finset.univ : Finset (ℋ.Idx ℓ.succ)) =
      Finset.univ.biUnion (fun T : ℋ.Idx ℓ.castSucc ↦ ℋ.children ℓ T) := by
    ext K; simp [mem_children_iff]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ℋ.Idx ℓ.castSucc))
      (fun T ↦ ℋ.children ℓ T) := by
    intro T₁ _ T₂ _ hne
    change Disjoint (ℋ.children ℓ T₁) (ℋ.children ℓ T₂)
    rw [Finset.disjoint_left]
    intro K h1 h2
    rw [mem_children_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  calc
    Fintype.card (ℋ.Idx ℓ.succ) = (Finset.univ : Finset (ℋ.Idx ℓ.succ)).card := rfl
    _ = (Finset.univ.biUnion (fun T ↦ ℋ.children ℓ T)).card := by rw [hpart]
    _ = ∑ T : ℋ.Idx ℓ.castSucc, (ℋ.children ℓ T).card := Finset.card_biUnion hdisj
    _ = ∑ _T : ℋ.Idx ℓ.castSucc, 2 ^ (n + 1) := by simp [card_children_eq]
    _ = 2 ^ (n + 1) * Fintype.card (ℋ.Idx ℓ.castSucc) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Fine-minus-coarse degree of freedom count:
$N_{\ell+1} - N_\ell = (2^{n+1} - 1) N_\ell$. -/
theorem card_idx_succ_sub (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L) :
    Fintype.card (ℋ.Idx ℓ.succ) - Fintype.card (ℋ.Idx ℓ.castSucc) =
      (2 ^ (n + 1) - 1) * Fintype.card (ℋ.Idx ℓ.castSucc) := by
  rw [ℋ.card_idx_succ, Nat.sub_mul, one_mul]

/-- The integral over a coarse cell equals the sum of integrals over its $2^{n+1}$ children. -/
theorem setIntegral_parent_eq_sum_children (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L)
    (T : ℋ.Idx ℓ.castSucc) {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF : IntegrableOn F ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x =
      ∑ K ∈ ℋ.children ℓ T,
        ∫ x in ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x := by
  have hsub :
      (⋃ K ∈ ℋ.children ℓ T,
        ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1))))) ⊆
      ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    refine iUnion₂_subset fun K hK ↦ ?_
    rw [mem_children_iff] at hK
    simpa [hK] using SetLike.coe_subset_coe.mpr (ℋ.child_le_parent ℓ K)
  have hunion_eq :
      (⋃ K ∈ ℋ.children ℓ T,
        ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      ⋃ K ∈ {K : ℋ.Idx ℓ.succ | ℋ.parent ℓ K = T},
        ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x; simp [mem_children_iff]
  have hae : ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume]
      ⋃ K ∈ ℋ.children ℓ T,
        ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [hunion_eq]; exact ℋ.ae_cover_parent ℓ T
    · rw [sdiff_eq_empty.mpr hsub, measure_empty]
  rw [setIntegral_congr_set hae]
  exact integral_biUnion_finset (ℋ.children ℓ T)
    (fun K _ ↦ ((ℋ.mesh ℓ.succ).cell K).isOpen.measurableSet)
    (fun K₁ _ K₂ _ hne ↦ (ℋ.mesh ℓ.succ).pairwise_disjoint hne)
    (fun K hK ↦ hF.mono_set (by
      rw [mem_children_iff] at hK
      simpa [hK] using SetLike.coe_subset_coe.mpr (ℋ.child_le_parent ℓ K)))

/-- If $F$ is integrable on $\Omega$ and has zero integral over every cell of level $q$, then it
has zero integral over every cell of any coarser level $p \le q$. -/
theorem setIntegral_eq_zero_of_le (ℋ : DyadicMeshHierarchy Ω H₀ L)
    {p q : Fin (L + 1)} (hpq : p ≤ q)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF : IntegrableOn F (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hzero : ∀ K : ℋ.Idx q,
      ∫ x in ((ℋ.mesh q).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x = 0)
    (T : ℋ.Idx p) :
    ∫ x in ((ℋ.mesh p).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hpq)
  induction k generalizing p with
  | zero =>
      have hpq' : p = q := Fin.ext (by omega)
      subst hpq'
      exact hzero T
  | succ k ih =>
      have hp_lt : (p : ℕ) < L := by omega
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Fin L, p = ℓ.castSucc := ⟨⟨p, hp_lt⟩, Fin.ext rfl⟩
      have hsucc_le : ℓ.succ ≤ q := by
        rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc] at hk ⊢; omega
      have hsucc_hk : (q : ℕ) = (ℓ.succ : ℕ) + k := by
        simp only [Fin.val_succ, Fin.val_castSucc] at hk ⊢; omega
      rw [ℋ.setIntegral_parent_eq_sum_children ℓ T
        (hF.mono_set ((ℋ.mesh ℓ.castSucc).cell_subset_dom T))]
      exact Finset.sum_eq_zero fun K _ ↦ ih hsucc_le K hsucc_hk

/-- A coarse cell indicator is the sum of its $2^{n+1}$ child cell indicators in $L^2(\Omega)$. -/
theorem cellIndicator_parent_eq_sum_children (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L)
    (T : ℋ.Idx ℓ.castSucc) :
    (ℋ.mesh ℓ.castSucc).cellIndicator T =
      ∑ K ∈ ℋ.children ℓ T, (ℋ.mesh ℓ.succ).cellIndicator K := by
  refine Lp.ext ?_
  have hsum := coeFn_finset_sum_lp (ℋ.children ℓ T)
    (fun K ↦ (ℋ.mesh ℓ.succ).cellIndicator K)
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ K : ℋ.Idx ℓ.succ,
        ((ℋ.mesh ℓ.succ).cellIndicator K : _ → ℝ) x =
          ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun _ ↦ (1 : ℝ)) x :=
    ae_all_iff.mpr fun K ↦ (ℋ.mesh ℓ.succ).cellIndicator_coeFn_ae K
  have hnull : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      x ∉ ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        ⋃ K ∈ ℋ.children ℓ T,
          ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [ae_iff]
    simp only [not_not]
    have hunion :
        (⋃ K ∈ ℋ.children ℓ T,
          ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
        ⋃ K ∈ {K : ℋ.Idx ℓ.succ | ℋ.parent ℓ K = T},
          ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      ext x; simp [mem_children_iff]
    rw [hunion]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (ℋ.ae_cover_parent ℓ T).le)
      (by simp)
  filter_upwards [(ℋ.mesh ℓ.castSucc).cellIndicator_coeFn_ae T, hsum, hall, hnull] with
    x hT hS hK hN
  rw [hT, hS]
  have hrew : ∑ K ∈ ℋ.children ℓ T, ((ℋ.mesh ℓ.succ).cellIndicator K : _ → ℝ) x =
      ∑ K ∈ ℋ.children ℓ T,
        ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun _ ↦ (1 : ℝ)) x :=
    Finset.sum_congr rfl fun K _ ↦ hK K
  rw [hrew]
  by_cases hxT : x ∈ ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1))))
  · simp only [hxT, indicator_of_mem]
    have hxU : x ∈ ⋃ K ∈ ℋ.children ℓ T,
        ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      by_contra hnot; exact hN ⟨hxT, hnot⟩
    rcases mem_iUnion₂.mp hxU with ⟨K₀, hK₀, hxK₀⟩
    symm
    rw [Finset.sum_eq_single K₀]
    · simp [hxK₀]
    · intro K _ hne
      have hnot : x ∉ ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
        Set.disjoint_left.mp ((ℋ.mesh ℓ.succ).pairwise_disjoint hne.symm) hxK₀
      simp [hnot]
    · intro h; exact absurd hK₀ h
  · simp only [hxT, not_false_eq_true, indicator_of_notMem]
    symm
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    have hK_le : ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [mem_children_iff] at hK
      simpa [hK] using SetLike.coe_subset_coe.mpr (ℋ.child_le_parent ℓ K)
    have hnot : x ∉ ((ℋ.mesh ℓ.succ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      fun h ↦ hxT (hK_le h)
    simp [hnot]

/-- Monotonicity of piecewise-constant spaces across levels:
$\mathbb{Q}^0(\mathcal{T}_p) \subseteq \mathbb{Q}^0(\mathcal{T}_q)$ for $p \le q$. -/
theorem piecewiseConstSpace_mono (ℋ : DyadicMeshHierarchy Ω H₀ L)
    {p q : Fin (L + 1)} (hpq : p ≤ q) :
    (ℋ.mesh p).piecewiseConstSpace ≤ (ℋ.mesh q).piecewiseConstSpace := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hpq)
  induction k generalizing p with
  | zero =>
      have hpq' : p = q := Fin.ext (by omega)
      subst hpq'; exact le_rfl
  | succ k ih =>
      have hp_lt : (p : ℕ) < L := by omega
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Fin L, p = ℓ.castSucc := ⟨⟨p, hp_lt⟩, Fin.ext rfl⟩
      have hsucc_le : ℓ.succ ≤ q := by
        rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc] at hk ⊢; omega
      have hsucc_hk : (q : ℕ) = (ℓ.succ : ℕ) + k := by
        simp only [Fin.val_succ, Fin.val_castSucc] at hk ⊢; omega
      refine le_trans ?_ (ih hsucc_le hsucc_hk)
      rw [CartesianMesh.piecewiseConstSpace, Submodule.span_le]
      rintro _ ⟨T, rfl⟩
      rw [ℋ.cellIndicator_parent_eq_sum_children ℓ T]
      exact Submodule.sum_mem _ fun K _ ↦
        (ℋ.mesh ℓ.succ).cellIndicator_mem_piecewiseConstSpace K

end DyadicMeshHierarchy

end Papers.arxiv_2407_18671
