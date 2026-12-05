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

public import Papers.arxiv_2407_18671.Defs
public import Papers.arxiv_2407_18671.MeshHierarchy
public import Papers.arxiv_2407_18671.PatchTrace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Normed.Module.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coarse Space, Global and Local $a$-Orthogonality, Localization Error, and Patch Overlap

This module formalizes the multiscale coarse space $\mathcal{V}_H$, global $a$-orthogonality
across dyadic levels via $\ker(\mathbf{D}^{(\ell)})$, the localization error bound in terms of
the conormal derivative functional (Lemma 2.2), local $a$-orthogonality and partial-overlap
inner-product representation (Section 2.3 and Remark 2.4), and symmetric finite-overlap bounds
for single-level and multi-level hierarchical patches from `arXiv:2407.18671`.

## Main declarations

* `coarseSpace`, `coarseSolOp`, `coarseSolOp_l2Proj_eq_fineSolOp`, `coarseSpace_mono`:
  the ideal multiscale space $\mathcal{V}_H = \mathrm{span}\{\mathcal{A}_h^{-1}\chi_T\}$,
  its Galerkin solution operator $\mathcal{A}_H^{-1}$ satisfying
  $\mathcal{A}_H^{-1} \circ \Pi_H = \mathcal{A}_h^{-1} \circ \Pi_H$, and nestedness across
  dyadic levels.
* `globalOrthMatrix`, `energyForm_fineSolOp_sum_eq`, `energyForm_eq_zero_of_setIntegral_eq_zero`,
  `globalOrthMatrix_mulVec_eq_zero_iff`, `rank_globalOrthMatrix_le`,
  `finrank_ker_globalOrthMatrix_ge`: global $a$-orthogonality matrices $\mathbf{D}^{(\ell)}$
  and kernel dimension lower bound $(2^{n+1} - 1) N_{\ell - 1}$.
* `energyForm_localization_error_eq_conormalFunctional`, `abs_energyForm_localization_error_le`,
  `localization_error_bound_conormalDer`, `extendW1p0_localSol_eq_fineSol_of_conormal_eq_zero`:
  Lemma 2.2 bounding $\|\mathcal{E}_\omega(\bar{\psi}_g) - \psi_g\|_a$ by the $X_\omega'$-norm
  of the conormal derivative functional $\gamma_{\bar{\psi}_g}$.
* `DyadicMeshHierarchy.levelBasisCount`, `patchIndex`, `localOrthMatrix`,
  `localOrthMatrix_mulVec_eq_zero_iff`, `energyForm_localSol_eq_conormal_of_zero_coarse_integral`,
  `energyForm_extendW1p0_localSol_eq_zero_of_le`,
  `abs_energyForm_localSol_le_of_zero_coarse_integral`: practical local basis indexing, local
  orthogonality system $\mathbf{D}^{(\ell, J_i)}\mathbf{c} = \mathbf{0}$, and Remark 2.4.
* `CartesianMesh.mem_patchCells_comm`, `CartesianMesh.sum_indicator_patchDomain_le_max_card`,
  `DyadicMeshHierarchy.hierPatch_overlap_le_mul_levels`,
  `DyadicMeshHierarchy.hierPatch_overlap_ae_le_mul_levels`,
  `EllipticCoefficient.sum_norm_restrictL2_sq_hierPatch_le`: patch symmetry and multi-level
  overlap bounds $\le N_E L$ for $1 \le L$.

## Source correspondence

Formalizes Section 1 (`Coarse-problem-def`), Section 2.1 (`ss-Orth-bases`, `Alpha-def-1`,
`Global-a-orth-sufficient-cond`), Section 2.2 (`Lemma-Localization-Error-bound-conormalDer`,
`Loc-Error-bound-conormalDer`), Section 2.3 (`sec:practical_basis`, `Alpha-local`,
`linsys-mat-form`, `rmk:a-Inner-Product-value`), and the combinatorial patch-overlap estimate
used in Section 4 (`Rf-bound`) of `arXiv:2407.18671`.
-/

public section

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE FiniteElement

namespace Papers.arxiv_2407_18671

/-! ### Section 1: Coarse space $\mathcal{V}_H$ and $\mathcal{A}_H^{-1} \circ \Pi_H$ -/

section CoarseSpace

variable {n : ℕ} (E : EllipticCoefficient n)
  (Vh : Submodule ℝ (W1p volume E.domain 2))
  (hVh : Vh ≤ W1p0 volume E.domain 2)
  (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))

/-- The ideal coarse multiscale space
$\mathcal{V}_H = \mathrm{span}\{\mathcal{A}_h^{-1} \chi_T : T \in \mathcal{T}_H\} \subseteq V_h$.
-/
noncomputable def coarseSpace {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) : Submodule ℝ (W1p volume E.domain 2) :=
  Submodule.span ℝ (Set.range fun T : ι ↦ (E.galerkinSolOp Vh hVh hVh_cl (M.cellIndicator T)).1)

theorem coarseSpace_def {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) :
    coarseSpace E Vh hVh hVh_cl M =
      Submodule.span ℝ
        (Set.range fun T : ι ↦ (E.galerkinSolOp Vh hVh hVh_cl (M.cellIndicator T)).1) := by
  rfl

theorem coarseSpace_le_fine {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) :
    coarseSpace E Vh hVh hVh_cl M ≤ Vh := by
  rw [coarseSpace_def, Submodule.span_le]
  rintro _ ⟨T, rfl⟩
  exact (E.galerkinSolOp Vh hVh hVh_cl (M.cellIndicator T)).2

theorem coarseSpace_le_w1p0 {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) :
    coarseSpace E Vh hVh hVh_cl M ≤ W1p0 volume E.domain 2 :=
  (coarseSpace_le_fine E Vh hVh hVh_cl M).trans hVh

theorem finiteDimensional_coarseSpace {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) :
    FiniteDimensional ℝ (coarseSpace E Vh hVh hVh_cl M) := by
  rw [coarseSpace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem isClosed_coarseSpace {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) :
    IsClosed (coarseSpace E Vh hVh hVh_cl M : Set (W1p volume E.domain 2)) := by
  have : FiniteDimensional ℝ (coarseSpace E Vh hVh hVh_cl M) :=
    finiteDimensional_coarseSpace E Vh hVh hVh_cl M
  exact Submodule.isClosed_of_finiteDimensional _

/-- The coarse Galerkin solution operator $\mathcal{A}_H^{-1} : L^2(\Omega) \to \mathcal{V}_H$
(Eq. `Coarse-problem-def`). -/
noncomputable def coarseSolOp {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    coarseSpace E Vh hVh hVh_cl M :=
  E.galerkinSolOp (coarseSpace E Vh hVh hVh_cl M)
    (coarseSpace_le_w1p0 E Vh hVh hVh_cl M)
    (isClosed_coarseSpace E Vh hVh hVh_cl M) f

theorem coarseSolOp_def {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CartesianMesh E.domain H ι) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    coarseSolOp E Vh hVh hVh_cl M f =
      E.galerkinSolOp (coarseSpace E Vh hVh hVh_cl M)
        (coarseSpace_le_w1p0 E Vh hVh hVh_cl M)
        (isClosed_coarseSpace E Vh hVh hVh_cl M) f := by
  rfl

/-- If $g \in \mathbb{Q}^0(\mathcal{T}_H)$, then $\mathcal{A}_h^{-1} g \in \mathcal{V}_H$. -/
theorem galerkinSolOp_mem_coarseSpace_of_mem_piecewiseConstSpace
    {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh E.domain H ι)
    {g : Lp ℝ 2 (volume.restrict E.domSet)} (hg : g ∈ M.piecewiseConstSpace) :
    (E.galerkinSolOp Vh hVh hVh_cl g).1 ∈ coarseSpace E Vh hVh hVh_cl M := by
  rw [← M.l2Proj_eq_self_of_mem hg, M.l2Proj_def, E.galerkinSolOp_sum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun T _ ↦ ?_
  rw [E.galerkinSolOp_smul, SetLike.val_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- On piecewise-constant right-hand sides $g \in \mathbb{Q}^0(\mathcal{T}_H)$, the coarse and
fine solution operators coincide: $\mathcal{A}_H^{-1} g = \mathcal{A}_h^{-1} g$. -/
theorem coarseSolOp_eq_fineSolOp_of_mem_piecewiseConstSpace
    {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh E.domain H ι)
    {g : Lp ℝ 2 (volume.restrict E.domSet)} (hg : g ∈ M.piecewiseConstSpace) :
    (coarseSolOp E Vh hVh hVh_cl M g).1 = (E.galerkinSolOp Vh hVh hVh_cl g).1 := by
  let u : coarseSpace E Vh hVh hVh_cl M :=
    ⟨(E.galerkinSolOp Vh hVh hVh_cl g).1,
      galerkinSolOp_mem_coarseSpace_of_mem_piecewiseConstSpace E Vh hVh hVh_cl M hg⟩
  have hu : u = coarseSolOp E Vh hVh hVh_cl M g := by
    rw [coarseSolOp_def]
    refine E.eq_galerkinSolOp (coarseSpace E Vh hVh hVh_cl M)
      (coarseSpace_le_w1p0 E Vh hVh hVh_cl M) (isClosed_coarseSpace E Vh hVh hVh_cl M)
      fun v hv ↦ ?_
    exact E.energyForm_galerkinSolOp_eq Vh hVh hVh_cl g
      (coarseSpace_le_fine E Vh hVh hVh_cl M hv)
  exact (congrArg Subtype.val hu).symm

/-- Exact coarse-projection identity (Section 1):
$\mathcal{A}_H^{-1}(\Pi_H f) = \mathcal{A}_h^{-1}(\Pi_H f)$ for all $f \in L^2(\Omega)$. -/
theorem coarseSolOp_l2Proj_eq_fineSolOp
    {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh E.domain H ι)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    (coarseSolOp E Vh hVh hVh_cl M (M.l2Proj f)).1 =
      (E.galerkinSolOp Vh hVh hVh_cl (M.l2Proj f)).1 :=
  coarseSolOp_eq_fineSolOp_of_mem_piecewiseConstSpace E Vh hVh hVh_cl M
    (M.l2Proj_mem_piecewiseConstSpace f)

/-- Monotonicity of coarse spaces across a dyadic mesh hierarchy:
$\mathcal{V}_p \subseteq \mathcal{V}_q$ for $p \le q$. -/
theorem coarseSpace_mono {H₀ : ℝ} {L : ℕ} (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    {p q : Fin (L + 1)} (hpq : p ≤ q) :
    coarseSpace E Vh hVh hVh_cl (ℋ.mesh p) ≤ coarseSpace E Vh hVh hVh_cl (ℋ.mesh q) := by
  rw [coarseSpace_def, Submodule.span_le]
  rintro _ ⟨T, rfl⟩
  exact galerkinSolOp_mem_coarseSpace_of_mem_piecewiseConstSpace E Vh hVh hVh_cl (ℋ.mesh q)
    (ℋ.piecewiseConstSpace_mono hpq ((ℋ.mesh p).cellIndicator_mem_piecewiseConstSpace T))

end CoarseSpace

/-! ### Section 2.1: Global $a$-orthogonality across levels and $\ker(\mathbf{D}^{(\ell)})$ -/

section GlobalOrthogonality

variable {n L : ℕ} {H₀ : ℝ} (E : EllipticCoefficient n)
  (Vh : Submodule ℝ (W1p volume E.domain 2))
  (hVh : Vh ≤ W1p0 volume E.domain 2)
  (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))

/-- The global inter-level orthogonality matrix $\mathbf{D}^{(\ell)} \in \mathbb{R}^{N_{\ell-1}
\times N_\ell}$ (Eq. `Alpha-def-1`), with entries
$\alpha_{T, K} = \int_T \mathcal{A}_h^{-1} \chi_K\,\mathrm{d}x$. -/
noncomputable def globalOrthMatrix (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) :
    Matrix (ℋ.Idx ℓ.castSucc) (ℋ.Idx ℓ.succ) ℝ :=
  Matrix.of fun T K ↦
    ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value (E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ℓ.succ).cellIndicator K)).1 x

theorem globalOrthMatrix_def (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) :
    globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ =
      Matrix.of fun T K ↦
        ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ℓ.succ).cellIndicator K)).1 x := by
  rfl

@[simp] theorem globalOrthMatrix_apply (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    (T : ℋ.Idx ℓ.castSucc) (K : ℋ.Idx ℓ.succ) :
    globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ T K =
      ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ℓ.succ).cellIndicator K)).1 x := by
  rfl

/-- Energy pairing of a fine Galerkin response to a $\mathbb{Q}^0(\mathcal{T}_p)$ combination with
any $v \in V_h$ (Eq. `Lev1-ort-cond-start1`):
$a(\mathcal{A}_h^{-1}(\sum_T c_T \chi_T), v) = \sum_T c_T \int_T v\,\mathrm{d}x$. -/
theorem energyForm_fineSolOp_sum_eq (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (p : Fin (L + 1)) (c : ℋ.Idx p → ℝ) {v : W1p volume E.domain 2} (hv : v ∈ Vh) :
    E.energyForm
        (E.galerkinSolOp Vh hVh hVh_cl (∑ T : ℋ.Idx p, c T • (ℋ.mesh p).cellIndicator T)).1 v =
      ∑ T : ℋ.Idx p,
        c T * ∫ x in ((ℋ.mesh p).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value v x := by
  rw [E.energyForm_galerkinSolOp_eq Vh hVh hVh_cl _ hv, sum_inner]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm, (ℋ.mesh p).inner_cellIndicator_eq_setIntegral]

/-- Sufficient vanishing-cell-integral condition for inter-level $a$-orthogonality
(Eq. `intT-phi-equ-0`): if $v \in V_h$ has zero integral over every cell of $\mathcal{T}_q$,
then $a(\mathcal{A}_h^{-1} g, v) = 0$ for every $p \le q$ and $g \in \mathbb{Q}^0(\mathcal{T}_p)$.
-/
theorem energyForm_eq_zero_of_setIntegral_eq_zero (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    {p q : Fin (L + 1)} (hpq : p ≤ q) {v : W1p volume E.domain 2} (hv : v ∈ Vh)
    (hzero : ∀ T : ℋ.Idx q,
      ∫ x in ((ℋ.mesh q).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value v x = 0)
    {g : Lp ℝ 2 (volume.restrict E.domSet)} (hg : g ∈ (ℋ.mesh p).piecewiseConstSpace) :
    E.energyForm (E.galerkinSolOp Vh hVh hVh_cl g).1 v = 0 := by
  have : IsFiniteMeasure (volume.restrict E.domSet) := E.isFiniteMeasure
  have hint : IntegrableOn (W1p.value v) E.domSet :=
    (Lp.memLp (W1p.value v)).integrable one_le_two
  rw [← (ℋ.mesh p).l2Proj_eq_self_of_mem hg, (ℋ.mesh p).l2Proj_def,
    energyForm_fineSolOp_sum_eq E Vh hVh hVh_cl ℋ p _ hv]
  exact Finset.sum_eq_zero fun T _ ↦ by rw [ℋ.setIntegral_eq_zero_of_le hpq hint hzero T, mul_zero]

private theorem submodule_coe_sum_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (S : Submodule ℝ M) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → S) :
    ((∑ i ∈ s, c i • u i : S) : M) = ∑ i ∈ s, c i • (u i : M) := by
  simp

/-- Entrywise formula for $\mathbf{D}^{(\ell)} \mathbf{c}$ as cell integrals of
$\mathcal{A}_h^{-1}(\sum_K c_K \chi_K)$. -/
theorem globalOrthMatrix_mulVec_apply (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    (c : ℋ.Idx ℓ.succ → ℝ) (T : ℋ.Idx ℓ.castSucc) :
    (globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ *ᵥ c) T =
      ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (E.galerkinSolOp Vh hVh hVh_cl
          (∑ K : ℋ.Idx ℓ.succ, c K • (ℋ.mesh ℓ.succ).cellIndicator K)).1 x := by
  have hsol :
      (E.galerkinSolOp Vh hVh hVh_cl
        (∑ K : ℋ.Idx ℓ.succ, c K • (ℋ.mesh ℓ.succ).cellIndicator K)).1 =
      ∑ K : ℋ.Idx ℓ.succ,
        c K • (E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ℓ.succ).cellIndicator K)).1 := by
    have hsum :
        E.galerkinSolOp Vh hVh hVh_cl
          (∑ K : ℋ.Idx ℓ.succ, c K • (ℋ.mesh ℓ.succ).cellIndicator K) =
        ∑ K : ℋ.Idx ℓ.succ,
          c K • E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ℓ.succ).cellIndicator K) :=
      (E.galerkinSolOp_sum Vh hVh hVh_cl Finset.univ _).trans
        (Finset.sum_congr rfl fun K _ ↦ E.galerkinSolOp_smul Vh hVh hVh_cl (c K) _)
    exact (congrArg Subtype.val hsum).trans (submodule_coe_sum_smul Vh Finset.univ c _)
  rw [← (ℋ.mesh ℓ.castSucc).inner_cellIndicator_eq_setIntegral, hsol, ← W1p.valueL_apply,
    map_sum, sum_inner]
  simp only [Matrix.mulVec, dotProduct, globalOrthMatrix_apply]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [map_smul, W1p.valueL_apply, real_inner_smul_left,
    (ℋ.mesh ℓ.castSucc).inner_cellIndicator_eq_setIntegral, mul_comm]

/-- Equivalence between the linear system $\mathbf{D}^{(\ell)} \mathbf{c} = \mathbf{0}$ and
vanishing coarse-cell integrals (Eqs. `Alpha-def-1` and `Global-a-orth-sufficient-cond`). -/
theorem globalOrthMatrix_mulVec_eq_zero_iff (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    (c : ℋ.Idx ℓ.succ → ℝ) :
    globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ *ᵥ c = 0 ↔
      ∀ T : ℋ.Idx ℓ.castSucc,
        ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (E.galerkinSolOp Vh hVh hVh_cl
            (∑ K : ℋ.Idx ℓ.succ, c K • (ℋ.mesh ℓ.succ).cellIndicator K)).1 x = 0 := by
  rw [funext_iff]
  refine forall_congr' fun T ↦ ?_
  rw [Pi.zero_apply, globalOrthMatrix_mulVec_apply]

/-- Corollary: any $\mathbf{c} \in \ker(\mathbf{D}^{(\ell)})$ generates a function $a$-orthogonal
to $\mathcal{V}_p$ for every $p \le \ell - 1$. -/
theorem energyForm_eq_zero_of_globalOrthMatrix_mulVec_eq_zero
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) {c : ℋ.Idx ℓ.succ → ℝ}
    (hc : globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ *ᵥ c = 0)
    {p : Fin (L + 1)} (hp : p ≤ ℓ.castSucc)
    {g : Lp ℝ 2 (volume.restrict E.domSet)} (hg : g ∈ (ℋ.mesh p).piecewiseConstSpace) :
    E.energyForm (E.galerkinSolOp Vh hVh hVh_cl g).1
      (E.galerkinSolOp Vh hVh hVh_cl
        (∑ K : ℋ.Idx ℓ.succ, c K • (ℋ.mesh ℓ.succ).cellIndicator K)).1 = 0 :=
  energyForm_eq_zero_of_setIntegral_eq_zero E Vh hVh hVh_cl ℋ hp
    (E.galerkinSolOp Vh hVh hVh_cl _).2
    ((globalOrthMatrix_mulVec_eq_zero_iff E Vh hVh hVh_cl ℋ ℓ c).mp hc) hg

/-- Rank bound $\mathrm{rank}(\mathbf{D}^{(\ell)}) \le N_{\ell - 1}$ (Section 2.1). -/
theorem rank_globalOrthMatrix_le (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) :
    (globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ).rank ≤ Fintype.card (ℋ.Idx ℓ.castSucc) :=
  Matrix.rank_le_card_height _

/-- Kernel dimension lower bound (Section 2.1):
$\dim \ker(\mathbf{D}^{(\ell)}) \ge (2^{n+1} - 1) N_{\ell - 1}$. -/
theorem finrank_ker_globalOrthMatrix_ge (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) :
    (2 ^ (n + 1) - 1) * Fintype.card (ℋ.Idx ℓ.castSucc) ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ))) := by
  have hnull :=
    LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ))
  have hrank :
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ))) =
        (globalOrthMatrix E Vh hVh hVh_cl ℋ ℓ).rank := rfl
  have hdom : Module.finrank ℝ (ℋ.Idx ℓ.succ → ℝ) = Fintype.card (ℋ.Idx ℓ.succ) :=
    Module.finrank_fintype_fun_eq_card ℝ
  have hle := rank_globalOrthMatrix_le E Vh hVh hVh_cl ℋ ℓ
  have hsub := ℋ.card_idx_succ_sub ℓ
  omega

end GlobalOrthogonality

/-! ### Section 2.2: Lemma 2.2 — Localization error bound via conormal derivative -/

section LocalizationError

variable {n : ℕ} (E : EllipticCoefficient n)
  {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
  (Vh : Submodule ℝ (W1p volume E.domain 2))
  (hVh : Vh ≤ W1p0 volume E.domain 2)
  (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
  (Vtilde : Submodule ℝ (W1p volume ω 2))
  (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))

/-- Residual representation of the localization error against any $v \in V_h$ (proof of Lemma 2.2):
$a(\mathcal{E}_\omega(\bar{\psi}_g) - \psi_g, v) =
\langle \gamma_{\bar{\psi}_g}, \mathrm{tr}_\Sigma(v|_\omega) \rangle$. -/
theorem energyForm_localization_error_eq_conormalFunctional
    (hrest : ∀ v ∈ Vh, W1p.restrictL hω v ∈ Vtilde)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {v : W1p volume E.domain 2} (hv : v ∈ Vh) :
    E.energyForm
        (((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1) v =
      E.conormalFunctional hω Vtilde hclosed g
        (traceMap Vtilde ⟨W1p.restrictL hω v, hrest v hv⟩) := by
  have hsub := E.energyForm_sub_left
    ((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)
    (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1 v
  have hext := E.energyForm_extendW1p0_left hω (E.localSolW1p0 hω Vtilde hclosed g) v
  have hgal := E.energyForm_galerkinSolOp_eq Vh hVh hVh_cl (E.extendL2 hω g) hv
  have hinn := E.inner_extendL2_value hω g v
  have hcon := E.conormalFunctional_apply_traceMap hω Vtilde hclosed g
    ⟨W1p.restrictL hω v, hrest v hv⟩
  have hleft :
      E.energyForm
          ((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) : W1p0 volume E.domain 2) :
            W1p volume E.domain 2) v =
        (E.restrict ω hω).energyForm (E.localSolOp hω Vtilde hclosed g).1 (W1p.restrictL hω v) :=
    hext.trans (congrArg (fun u ↦ (E.restrict ω hω).energyForm u (W1p.restrictL hω v))
      (E.coe_localSolW1p0 hω Vtilde hclosed g))
  have hright :
      E.energyForm (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1 v =
        ⟪g, W1p.value (W1p.restrictL hω v)⟫_ℝ :=
    hgal.trans hinn
  exact hsub.trans ((congrArg₂ (· - ·) hleft hright).trans hcon.symm)

/-- Energy pairing bound for the localization error against any $v \in V_h$ (proof of Lemma 2.2):
$|a(\mathcal{E}_\omega(\bar{\psi}_g) - \psi_g, v)| \le
\|\gamma_{\bar{\psi}_g}\|_{X_\omega'} \|v|_\omega\|_{H^1(\omega)}$. -/
theorem abs_energyForm_localization_error_le
    (hrest : ∀ v ∈ Vh, W1p.restrictL hω v ∈ Vtilde)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {v : W1p volume E.domain 2} (hv : v ∈ Vh) :
    |E.energyForm
        (((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1) v| ≤
      ‖E.conormalFunctional hω Vtilde hclosed g‖ * ‖W1p.restrictL hω v‖ := by
  have heq := energyForm_localization_error_eq_conormalFunctional E hω Vh hVh hVh_cl Vtilde hclosed
    hrest g hv
  exact (congrArg abs heq).le.trans
    ((E.abs_conormalFunctional_apply_le hω Vtilde hclosed g _).trans
      (mul_le_mul_of_nonneg_left (norm_traceMap_le Vtilde ⟨W1p.restrictL hω v, hrest v hv⟩)
        (ContinuousLinearMap.opNorm_nonneg _)))

private theorem extendW1p0_localSolW1p0_mem
    (hext : ∀ u (hu : u ∈ localZeroSpace Vtilde),
      ((E.extendW1p0 hω ⟨u, localZeroSpace_le_right Vtilde hu⟩ :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
      W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh := by
  have hloc_eq :
      E.localSolW1p0 hω Vtilde hclosed g =
        ⟨(E.localSolOp hω Vtilde hclosed g).1,
          localZeroSpace_le_right Vtilde (E.localSolOp hω Vtilde hclosed g).2⟩ :=
    Subtype.ext (E.coe_localSolW1p0 hω Vtilde hclosed g)
  have hext_eq :
      ((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      ((E.extendW1p0 hω ⟨(E.localSolOp hω Vtilde hclosed g).1,
        localZeroSpace_le_right Vtilde (E.localSolOp hω Vtilde hclosed g).2⟩ :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) :=
    congrArg (fun u : W1p0 volume ω 2 ↦
      ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2)) hloc_eq
  exact hext_eq.symm ▸
    hext (E.localSolOp hω Vtilde hclosed g).1 (E.localSolOp hω Vtilde hclosed g).2

private theorem norm_w1p_le_of_mem_w1p0 {n : ℕ} (E : EllipticCoefficient n)
    {u : W1p volume E.domain 2} (hu : u ∈ (w1p0Submodule volume E.domain 2).toSubmodule) :
    ‖u‖ ≤ ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) * E.energyNorm u :=
  E.norm_w1p_le_one_add_diam_div_pi_sqrt_alpha_mul_energyNorm ⟨u, hu⟩

private theorem eq_zero_of_energyNorm_eq_zero_of_mem_w1p0 {n : ℕ} (E : EllipticCoefficient n)
    {u : W1p volume E.domain 2} (hu : u ∈ (w1p0Submodule volume E.domain 2).toSubmodule)
    (h0 : E.energyNorm u = 0) : u = 0 :=
  congrArg Subtype.val ((E.energyNorm_eq_zero_iff ⟨u, hu⟩).mp h0)

private theorem localization_error_bound_aux {n : ℕ} (E : EllipticCoefficient n)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    {e : W1p volume E.domain 2} (he : e ∈ (w1p0Submodule volume E.domain 2).toSubmodule)
    {C : ℝ} (hC : 0 ≤ C) (hpair : |E.energyForm e e| ≤ C * ‖W1p.restrictL hω e‖) :
    E.energyNorm e ≤ ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) * C := by
  have hsq : E.energyNorm e ^ 2 ≤
      (((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) * C) * E.energyNorm e :=
    calc
      E.energyNorm e ^ 2 = E.energyForm e e := E.energyNorm_sq e
      _ ≤ |E.energyForm e e| := le_abs_self _
      _ ≤ C * ‖W1p.restrictL hω e‖ := hpair
      _ ≤ C * ‖e‖ := mul_le_mul_of_nonneg_left (W1p.norm_restrictL_le hω e) hC
      _ ≤ C * (((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) * E.energyNorm e) :=
            mul_le_mul_of_nonneg_left (norm_w1p_le_of_mem_w1p0 E he) hC
      _ = (((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) * C) * E.energyNorm e := by ring
  by_cases h0 : E.energyNorm e = 0
  · rw [h0]
    exact mul_nonneg
      (div_nonneg (add_nonneg zero_le_one (div_nonneg Metric.diam_nonneg Real.pi_pos.le))
        (Real.sqrt_nonneg _)) hC
  · have hpos : 0 < E.energyNorm e := lt_of_le_of_ne (E.energyNorm_nonneg e) (Ne.symm h0)
    nlinarith

/-- **Lemma 2.2** (`Lemma-Localization-Error-bound-conormalDer`, Eq. `Loc-Error-bound-conormalDer`):
the energy-norm localization error satisfies
$\|\mathcal{E}_\omega(\bar{\psi}_g) - \psi_g\|_a \le
\frac{1 + \mathrm{diam}(\Omega)/\pi}{\sqrt{\alpha}} \|\gamma_{\bar{\psi}_g}\|_{X_\omega'}$. -/
theorem localization_error_bound_conormalDer
    (hrest : ∀ v ∈ Vh, W1p.restrictL hω v ∈ Vtilde)
    (hext : ∀ u (hu : u ∈ localZeroSpace Vtilde),
      ((E.extendW1p0 hω ⟨u, localZeroSpace_le_right Vtilde hu⟩ :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.energyNorm
        (((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1) ≤
      ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
        ‖E.conormalFunctional hω Vtilde hclosed g‖ := by
  have he_Vh :
      (((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1) ∈ Vh :=
    Vh.sub_mem (extendW1p0_localSolW1p0_mem E hω Vh Vtilde hclosed hext g)
      (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).2
  exact localization_error_bound_aux E hω (hVh he_Vh)
    (ContinuousLinearMap.opNorm_nonneg (E.conormalFunctional hω Vtilde hclosed g))
    (abs_energyForm_localization_error_le E hω Vh hVh hVh_cl Vtilde hclosed hrest g he_Vh)

private theorem eq_of_abs_energyForm_sub_le_zero {n : ℕ} (E : EllipticCoefficient n)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    {u v : W1p volume E.domain 2} (huv : u - v ∈ (w1p0Submodule volume E.domain 2).toSubmodule)
    {r : ℝ} (hpair : |E.energyForm (u - v) (u - v)| ≤ r * ‖W1p.restrictL hω (u - v)‖)
    (hr : r = 0) : u = v := by
  have hle : E.energyNorm (u - v) ≤ 0 := by
    have h0 := localization_error_bound_aux E hω huv (hr ▸ le_rfl) hpair
    rwa [hr, mul_zero] at h0
  exact sub_eq_zero.mp (eq_zero_of_energyNorm_eq_zero_of_mem_w1p0 E huv
    (le_antisymm hle (E.energyNorm_nonneg _)))

/-- Corollary of Lemma 2.2: if $\|\gamma_{\bar{\psi}_g}\|_{X_\omega'} = 0$, then
$\mathcal{E}_\omega(\bar{\psi}_g) = \psi_g$. -/
theorem extendW1p0_localSol_eq_fineSol_of_conormal_eq_zero
    (hrest : ∀ v ∈ Vh, W1p.restrictL hω v ∈ Vtilde)
    (hext : ∀ u (hu : u ∈ localZeroSpace Vtilde),
      ((E.extendW1p0 hω ⟨u, localZeroSpace_le_right Vtilde hu⟩ :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hγ : ‖E.conormalFunctional hω Vtilde hclosed g‖ = 0) :
    ((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1 := by
  have he_Vh :
      (((E.extendW1p0 hω (E.localSolW1p0 hω Vtilde hclosed g) :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).1) ∈ Vh :=
    Vh.sub_mem (extendW1p0_localSolW1p0_mem E hω Vh Vtilde hclosed hext g)
      (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hω g)).2
  exact eq_of_abs_energyForm_sub_le_zero E hω (hVh he_Vh)
    (abs_energyForm_localization_error_le E hω Vh hVh hVh_cl Vtilde hclosed hrest g he_Vh) hγ

end LocalizationError

/-! ### Section 2.3: Practical hierarchical basis, local $a$-orthogonality, and Remark 2.4 -/

namespace CartesianMesh

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H : ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh Ω H ι)

/-- Any mesh cell not listed in `S` is disjoint from the open patch domain `M.patchDomain S`. -/
theorem disjoint_cell_patchDomain_of_notMem {S : Finset ι} {i : ι} (hi : i ∉ S) :
    Disjoint (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hpos : 0 < volume ((M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    ((M.cell i).isOpen.inter (M.patchDomain S).isOpen).measure_pos volume
      (Set.nonempty_iff_ne_empty.mpr hne)
  have hsub : (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        ⋃ j ∈ S, (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro x ⟨hxi, hxS⟩
    refine ⟨hxS, fun hxU ↦ ?_⟩
    rcases mem_iUnion₂.mp hxU with ⟨j, hj, hxj⟩
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [M.cell_def] at hxi hxj
    exact Set.disjoint_left.mp (M.pairwise_disjoint hij) hxi hxj
  exact hpos.ne' (measure_mono_null hsub (M.volume_patchDomain_sdiff_biUnion_eq_zero S))

/-- The cells contained in the open patch domain `M.patchDomain S` are precisely `S`. -/
theorem cellsIn_patchDomain (S : Finset ι) : M.cellsIn (M.patchDomain S) = S := by
  refine Finset.Subset.antisymm ?_ (M.subset_cellsIn_patchDomain S)
  intro i hi
  by_contra hnot
  rcases M.cell_nonempty i with ⟨x, hx⟩
  exact Set.disjoint_left.mp (M.disjoint_cell_patchDomain_of_notMem hnot) hx
    (SetLike.coe_subset_coe.mpr ((M.mem_cellsIn_iff _ _).mp hi) hx)

end CartesianMesh

namespace DyadicMeshHierarchy

variable {n L : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H₀ : ℝ}

/-- The number of hierarchical basis functions $N_\ell^b$ at level $\ell$ (Section 2.3):
$N_0$ at $\ell = 0$ and $(2^{n+1} - 1) N_{\ell - 1}$ for $\ell > 0$. -/
def levelBasisCount (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) : ℕ :=
  if ℓ.1 = 0 then Fintype.card (ℋ.Idx 0)
  else (2 ^ (n + 1) - 1) * Fintype.card (ℋ.Idx (coarseLevel ℓ))

@[simp] theorem levelBasisCount_zero (ℋ : DyadicMeshHierarchy Ω H₀ L) :
    ℋ.levelBasisCount 0 = Fintype.card (ℋ.Idx 0) := by
  simp [levelBasisCount]

@[simp] theorem levelBasisCount_succ (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin L) :
    ℋ.levelBasisCount ℓ.succ = (2 ^ (n + 1) - 1) * Fintype.card (ℋ.Idx ℓ.castSucc) := by
  simp [levelBasisCount, coarseLevel_succ]

/-- The total number of hierarchical basis functions across all levels equals $N_L$. -/
theorem sum_levelBasisCount (ℋ : DyadicMeshHierarchy Ω H₀ L) :
    ∑ ℓ : Fin (L + 1), ℋ.levelBasisCount ℓ = Fintype.card (ℋ.Idx (Fin.last L)) := by
  have hstep : ∀ k : ℕ, (hk : k ≤ L) →
      ∑ ℓ ∈ (Finset.univ : Finset (Fin (L + 1))).filter (fun ℓ : Fin (L + 1) ↦ (ℓ : ℕ) ≤ k),
          ℋ.levelBasisCount ℓ =
        Fintype.card (ℋ.Idx ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hfilt : (Finset.univ : Finset (Fin (L + 1))).filter
            (fun ℓ : Fin (L + 1) ↦ (ℓ : ℕ) ≤ 0) = {0} := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero, Nat.le_zero]
        rw [hfilt, Finset.sum_singleton, levelBasisCount_zero]; rfl
    | succ k ih =>
        intro hk
        let ℓk : Fin L := ⟨k, hk⟩
        have hfilt :
            (Finset.univ : Finset (Fin (L + 1))).filter
                (fun ℓ : Fin (L + 1) ↦ (ℓ : ℕ) ≤ k + 1) =
              insert ℓk.succ ((Finset.univ : Finset (Fin (L + 1))).filter
                (fun ℓ : Fin (L + 1) ↦ (ℓ : ℕ) ≤ k)) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.val_succ, ℓk]
          omega
        have hnotmem : ℓk.succ ∉
            (Finset.univ : Finset (Fin (L + 1))).filter (fun ℓ : Fin (L + 1) ↦ (ℓ : ℕ) ≤ k) := by
          simp [ℓk]
        rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hk), levelBasisCount_succ]
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        have h1 : (2 ^ (n + 1) - 1) * Fintype.card (ℋ.Idx ℓk.castSucc) +
            Fintype.card (ℋ.Idx ℓk.castSucc) =
            2 ^ (n + 1) * Fintype.card (ℋ.Idx ℓk.castSucc) := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos)]
        exact h1.trans (ℋ.card_idx_succ ℓk).symm
  have hall : (Finset.univ : Finset (Fin (L + 1))).filter
      (fun ℓ : Fin (L + 1) ↦ (ℓ : ℕ) ≤ L) = Finset.univ := by
    ext ℓ; simp [Nat.le_of_lt_succ ℓ.isLt]
  simpa [hall, Fin.last] using hstep L le_rfl

end DyadicMeshHierarchy

/-- Zero-indexed patch assignment $J_i$ (Section 2.3): maps basis index $i$ at level $\ell$ in
dimension $d$ to its supporting coarse-cell index $i$ at $\ell = 0$ and
$\lfloor i / (2^d - 1) \rfloor$ for $\ell \ge 1$. -/
def patchIndex (d ℓ i : ℕ) : ℕ :=
  if ℓ = 0 then i else i / (2 ^ d - 1)

@[simp] theorem patchIndex_zero (d i : ℕ) : patchIndex d 0 i = i := by
  simp [patchIndex]

theorem patchIndex_succ (d ℓ i : ℕ) : patchIndex d (ℓ + 1) i = i / (2 ^ d - 1) := by
  simp [patchIndex]

theorem patchIndex_lt_of_lt_mul {d ℓ N i : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    (hi : i < (2 ^ d - 1) * N) : patchIndex d ℓ i < N := by
  have hℓ0 : ℓ ≠ 0 := by omega
  have hM : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hd)
    omega
  simp only [patchIndex, hℓ0, ↓reduceIte]
  exact (Nat.div_lt_iff_lt_mul hM).mpr (by rwa [mul_comm])

/-- At any level $\ell \ge 1$ in dimension $d \ge 1$, every coarse patch $k < N$ hosts exactly
$2^d - 1$ basis indices $i < (2^d - 1) N$ with `patchIndex d ℓ i = k`. -/
theorem card_filter_patchIndex_eq {d ℓ N k : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hk : k < N) :
    ((Finset.range ((2 ^ d - 1) * N)).filter (fun i ↦ patchIndex d ℓ i = k)).card =
      2 ^ d - 1 := by
  set M : ℕ := 2 ^ d - 1
  have hM : 0 < M := by
    have : 2 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hd)
    omega
  have hℓ0 : ℓ ≠ 0 := by omega
  have hset : (Finset.range (M * N)).filter (fun i ↦ patchIndex d ℓ i = k) =
      Finset.Ico (k * M) ((k + 1) * M) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, patchIndex, hℓ0, ↓reduceIte]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨Nat.div_mul_le_self i M, by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hM⟩
    · rintro ⟨h1, h2⟩
      refine ⟨lt_of_lt_of_le h2 (by rw [mul_comm M N]; exact Nat.mul_le_mul_right M hk), ?_⟩
      exact Nat.le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr (by simpa [mul_comm] using h2)))
        ((Nat.le_div_iff_mul_le hM).mpr h1)
  rw [hset, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

section LocalOrthogonality

variable {n L : ℕ} {H₀ : ℝ} (E : EllipticCoefficient n)

private theorem inner_restrictL2_cellIndicator_eq_setIntegral
    {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh E.domain H ι)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (f : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {T : ι} (hT : T ∈ M.cellsIn ω) :
    ⟪f, E.restrictL2 hω (M.cellIndicator T)⟫_ℝ =
      ∫ x in (M.cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x := by
  rw [← E.inner_extendL2_left hω f (M.cellIndicator T), M.inner_cellIndicator_eq_setIntegral]
  have hTle : (M.cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    SetLike.coe_subset_coe.mpr ((M.mem_cellsIn_iff ω T).mp hT)
  refine integral_congr_ae ?_
  have h1 := ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom T)
    (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hω) f)
  filter_upwards [h1, ae_restrict_mem (M.cell T).isOpen.measurableSet] with x hx hxT
  rw [E.extendL2_apply, hx, indicator_of_mem (hTle hxT)]

/-- The local inter-level orthogonality matrix $\mathbf{D}^{(\ell, \omega)}$ (Eqs. `Alpha-local`,
`linsys-mat-form`) on $\omega \subseteq \Omega$, with entries
$\alpha_{T, K}^{(\omega)} = \int_T \mathcal{A}_{h,\omega}^{-1}(\chi_K|_\omega)\,\mathrm{d}x$. -/
noncomputable def localOrthMatrix (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2))) :
    Matrix ((ℋ.mesh ℓ.castSucc).cellsIn ω) ((ℋ.mesh ℓ.succ).cellsIn ω) ℝ :=
  Matrix.of fun T K ↦
    ∫ x in ((ℋ.mesh ℓ.castSucc).cell T.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value (E.localSolOp hω Vtilde hclosed
        (E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 x

theorem localOrthMatrix_def (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2))) :
    localOrthMatrix E ℋ ℓ hω Vtilde hclosed =
      Matrix.of fun T K ↦
        ∫ x in ((ℋ.mesh ℓ.castSucc).cell T.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (E.localSolOp hω Vtilde hclosed
            (E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 x := by
  rfl

@[simp] theorem localOrthMatrix_apply (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (T : (ℋ.mesh ℓ.castSucc).cellsIn ω) (K : (ℋ.mesh ℓ.succ).cellsIn ω) :
    localOrthMatrix E ℋ ℓ hω Vtilde hclosed T K =
      ∫ x in ((ℋ.mesh ℓ.castSucc).cell T.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (E.localSolOp hω Vtilde hclosed
          (E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 x := by
  rfl

private theorem value_sum_smul {n : ℕ} {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → W1p volume ω 2) :
    W1p.value (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • W1p.value (u i) := by
  rw [← W1p.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, W1p.valueL_apply]

/-- Equivalence between the local orthogonality system $\mathbf{D}^{(\ell, \omega)}\mathbf{c} = 0$
and vanishing integrals over all coarse cells inside $\omega$
(Eqs. `varphi-zero-integral`, `linsys-coeffs-local`, and `linsys-mat-form`). -/
theorem localOrthMatrix_mulVec_eq_zero_iff (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (c : (ℋ.mesh ℓ.succ).cellsIn ω → ℝ) :
    localOrthMatrix E ℋ ℓ hω Vtilde hclosed *ᵥ c = 0 ↔
      ∀ T : (ℋ.mesh ℓ.castSucc).cellsIn ω,
        ∫ x in ((ℋ.mesh ℓ.castSucc).cell T.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (E.localSolOp hω Vtilde hclosed
            (∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
              c K • E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 x = 0 := by
  have hsol :
      (E.localSolOp hω Vtilde hclosed
        (∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
          c K • E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 =
      ∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
        c K • (E.localSolOp hω Vtilde hclosed
          (E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 := by
    have hsum :
        E.localSolOp hω Vtilde hclosed
          (∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
            c K • E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1)) =
        ∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
          c K • E.localSolOp hω Vtilde hclosed
            (E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1)) :=
      (E.localSolOp_sum hω Vtilde hclosed Finset.univ _).trans
        (Finset.sum_congr rfl fun K _ ↦ E.localSolOp_smul hω Vtilde hclosed (c K) _)
    exact (congrArg Subtype.val hsum).trans
      (submodule_coe_sum_smul (localZeroSpace Vtilde) Finset.univ c _)
  have hval_sum :
      W1p.value (E.localSolOp hω Vtilde hclosed
        (∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
          c K • E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 =
      ∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
        c K • W1p.value (E.localSolOp hω Vtilde hclosed
          (E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 :=
    (congrArg W1p.value hsol).trans (value_sum_smul Finset.univ c _)
  rw [funext_iff]
  refine forall_congr' fun T ↦ ?_
  have hval :
      (localOrthMatrix E ℋ ℓ hω Vtilde hclosed *ᵥ c) T =
        ∫ x in ((ℋ.mesh ℓ.castSucc).cell T.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (E.localSolOp hω Vtilde hclosed
            (∑ K : (ℋ.mesh ℓ.succ).cellsIn ω,
              c K • E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1 x := by
    rw [← inner_restrictL2_cellIndicator_eq_setIntegral E (ℋ.mesh ℓ.castSucc) hω _ T.2,
      hval_sum, sum_inner]
    simp only [Matrix.mulVec, dotProduct, localOrthMatrix_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hK := inner_restrictL2_cellIndicator_eq_setIntegral E (ℋ.mesh ℓ.castSucc) hω
      (W1p.value (E.localSolOp hω Vtilde hclosed
        (E.restrictL2 hω ((ℋ.mesh ℓ.succ).cellIndicator K.1))).1) T.2
    rw [real_inner_smul_left, hK, mul_comm]
  exact (Iff.of_eq (congrArg ((localOrthMatrix E ℋ ℓ hω Vtilde hclosed *ᵥ c) T = ·)
    (Pi.zero_apply T))).trans (Iff.of_eq (congrArg (· = 0) hval))

/-- If $u \in H^1_0(\omega)$ on a patch $\omega = \mathrm{patchDomain}(S)$ of level $q$ has zero
integral over every cell in $\mathcal{T}_{q, \omega}$, then its zero-extension
$\mathcal{E}_\omega u$ has zero integral over every cell of $\mathcal{T}_q$. -/
theorem setIntegral_extendW1p0_eq_zero_of_cellsIn (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (q : Fin (L + 1)) (S : Finset (ℋ.Idx q))
    (u : W1p0 volume ((ℋ.mesh q).patchDomain S) 2)
    (hzero : ∀ T ∈ (ℋ.mesh q).cellsIn ((ℋ.mesh q).patchDomain S),
      ∫ x in ((ℋ.mesh q).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (u : W1p volume ((ℋ.mesh q).patchDomain S) 2) x = 0)
    (T : ℋ.Idx q) :
    ∫ x in ((ℋ.mesh q).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value ((E.extendW1p0 ((ℋ.mesh q).patchDomain_le_dom S) u :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) x = 0 := by
  let ω := (ℋ.mesh q).patchDomain S
  let hω : ω ≤ E.domain := (ℋ.mesh q).patchDomain_le_dom S
  have hval_ae :
      (W1p.value ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict E.domSet]
        (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.value (u : W1p volume ω 2) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    rw [E.extendW1p0_apply, W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hω) (W1p.value (u : W1p volume ω 2))
  have hval_T := ae_restrict_of_ae_restrict_of_subset ((ℋ.mesh q).cell_subset_dom T) hval_ae
  by_cases hT : T ∈ S
  · have hTle : ((ℋ.mesh q).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      SetLike.coe_subset_coe.mpr ((ℋ.mesh q).cell_le_patchDomain hT)
    have hcongr :
        (W1p.value ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) :
          EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
            volume.restrict ((ℋ.mesh q).cell T : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          (W1p.value (u : W1p volume ω 2) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
      filter_upwards [hval_T, ae_restrict_mem ((ℋ.mesh q).cell T).isOpen.measurableSet] with
        x hx hxT
      exact hx.trans (indicator_of_mem (hTle hxT) _)
    rw [integral_congr_ae hcongr]
    exact hzero T ((ℋ.mesh q).subset_cellsIn_patchDomain S hT)
  · have hdisj := (ℋ.mesh q).disjoint_cell_patchDomain_of_notMem hT
    have hcongr :
        (W1p.value ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) :
          EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
            volume.restrict ((ℋ.mesh q).cell T : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          fun _ ↦ 0 := by
      filter_upwards [hval_T, ae_restrict_mem ((ℋ.mesh q).cell T).isOpen.measurableSet] with
        x hx hxT
      exact hx.trans (indicator_of_notMem (Set.disjoint_left.mp hdisj hxT) _)
    rw [integral_congr_ae hcongr, integral_zero]

/-- **Remark 2.4** (`rmk:a-Inner-Product-value`, exact form): for $p \le \ell - 1$, a coarse local
solution $\hat{\varphi}_p = \mathcal{E}_{\omega_p}(\mathcal{A}_{h,\omega_p}^{-1} g_p)$ with
$g_p = \sum_{T \in \mathcal{T}_{p,\omega_p}} c_T \chi_T|_{\omega_p}$, and any
$\hat{\varphi}_\ell \in H^1_0(\Omega)$ whose integrals over all cells of $\mathcal{T}_{\ell - 1}$
vanish and whose restriction lies in $\widetilde{V}_{h,\omega_p}$,
$a(\hat{\varphi}_\ell, \hat{\varphi}_p) =
\langle \gamma_{\bar{\psi}_p}, \mathrm{tr}_\Sigma(\hat{\varphi}_\ell|_{\omega_p}) \rangle$. -/
theorem energyForm_localSol_eq_conormal_of_zero_coarse_integral
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) {p : Fin (L + 1)} (hp : p ≤ ℓ.castSucc)
    {ωp : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hωp : ωp ≤ E.domain)
    (Vtilde_p : Submodule ℝ (W1p volume ωp 2))
    (hcl_p : IsClosed (Vtilde_p : Set (W1p volume ωp 2)))
    (cp : (ℋ.mesh p).cellsIn ωp → ℝ)
    (φℓ : W1p0 volume E.domain 2)
    (hzero : ∀ T : ℋ.Idx ℓ.castSucc,
      ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (φℓ : W1p volume E.domain 2) x = 0)
    (hmem : W1p.restrictL hωp (φℓ : W1p volume E.domain 2) ∈ Vtilde_p) :
    let gp := ∑ T : (ℋ.mesh p).cellsIn ωp,
      cp T • E.restrictL2 hωp ((ℋ.mesh p).cellIndicator T.1)
    E.energyForm (φℓ : W1p volume E.domain 2)
        ((E.extendW1p0 hωp (E.localSolW1p0 hωp Vtilde_p hcl_p gp) :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      E.conormalFunctional hωp Vtilde_p hcl_p gp
        (traceMap Vtilde_p ⟨W1p.restrictL hωp (φℓ : W1p volume E.domain 2), hmem⟩) := by
  intro gp
  have h1 := E.energyForm_extendW1p0_right hωp (φℓ : W1p volume E.domain 2)
    (E.localSolW1p0 hωp Vtilde_p hcl_p gp)
  have h2 := (E.restrict ωp hωp).energyForm_symm
    (W1p.restrictL hωp (φℓ : W1p volume E.domain 2)) (E.localSolOp hωp Vtilde_p hcl_p gp).1
  have h3 := E.conormalFunctional_apply_traceMap hωp Vtilde_p hcl_p gp
    ⟨W1p.restrictL hωp (φℓ : W1p volume E.domain 2), hmem⟩
  have hinner : ⟪gp, W1p.value (W1p.restrictL hωp (φℓ : W1p volume E.domain 2))⟫_ℝ = 0 := by
    have : IsFiniteMeasure (volume.restrict E.domSet) := E.isFiniteMeasure
    have hint : IntegrableOn (W1p.value (φℓ : W1p volume E.domain 2)) E.domSet :=
      (Lp.memLp (W1p.value (φℓ : W1p volume E.domain 2))).integrable one_le_two
    dsimp only [gp]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm,
      inner_restrictL2_cellIndicator_eq_setIntegral E (ℋ.mesh p) hωp _ T.2]
    have hTle : ((ℋ.mesh p).cell T.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        (ωp : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      SetLike.coe_subset_coe.mpr (((ℋ.mesh p).mem_cellsIn_iff ωp T.1).mp T.2)
    have hval := ae_restrict_of_ae_restrict_of_subset hTle
      (W1p.value_restrictL_ae hωp (φℓ : W1p volume E.domain 2))
    rw [integral_congr_ae hval, ℋ.setIntegral_eq_zero_of_le hp hint hzero T.1, mul_zero]
  have hleft :
      E.energyForm (φℓ : W1p volume E.domain 2)
          ((E.extendW1p0 hωp (E.localSolW1p0 hωp Vtilde_p hcl_p gp) :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) =
        (E.restrict ωp hωp).energyForm (E.localSolOp hωp Vtilde_p hcl_p gp).1
          (W1p.restrictL hωp (φℓ : W1p volume E.domain 2)) :=
    (h1.trans (congrArg ((E.restrict ωp hωp).energyForm
      (W1p.restrictL hωp (φℓ : W1p volume E.domain 2)))
      (E.coe_localSolW1p0 hωp Vtilde_p hcl_p gp))).trans h2
  have hright :
      E.conormalFunctional hωp Vtilde_p hcl_p gp
          (traceMap Vtilde_p ⟨W1p.restrictL hωp (φℓ : W1p volume E.domain 2), hmem⟩) =
        (E.restrict ωp hωp).energyForm (E.localSolOp hωp Vtilde_p hcl_p gp).1
          (W1p.restrictL hωp (φℓ : W1p volume E.domain 2)) :=
    h3.trans ((congrArg ((E.restrict ωp hωp).energyForm
      (E.localSolOp hωp Vtilde_p hcl_p gp).1
      (W1p.restrictL hωp (φℓ : W1p volume E.domain 2)) - ·) hinner).trans (sub_zero _))
  exact hleft.trans hright.symm

private theorem mem_localZeroSpace_iff {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (Vtilde : Submodule ℝ (W1p volume ω 2)) {v : W1p volume ω 2} :
    v ∈ localZeroSpace Vtilde ↔ v ∈ Vtilde ∧ v ∈ W1p0 volume ω 2 := by
  rw [localZeroSpace_def]
  rfl

/-- Exact local $a$-orthogonality (Section 2.3): when
$\hat{\varphi}_\ell = \mathcal{E}_{\omega_\ell} u$ is supported inside $\omega_p$
($\omega_\ell \le \omega_p$) and has vanishing integrals over $\mathcal{T}_{\ell - 1}$,
$a(\hat{\varphi}_\ell, \hat{\varphi}_p) = 0$. -/
theorem energyForm_extendW1p0_localSol_eq_zero_of_le
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) {p : Fin (L + 1)} (hp : p ≤ ℓ.castSucc)
    {ωp ωℓ : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hωp : ωp ≤ E.domain) (hωℓ : ωℓ ≤ E.domain) (hsub : ωℓ ≤ ωp)
    (Vtilde_p : Submodule ℝ (W1p volume ωp 2))
    (hcl_p : IsClosed (Vtilde_p : Set (W1p volume ωp 2)))
    (cp : (ℋ.mesh p).cellsIn ωp → ℝ)
    (u : W1p0 volume ωℓ 2)
    (hzero : ∀ T : ℋ.Idx ℓ.castSucc,
      ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value ((E.extendW1p0 hωℓ u : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) x = 0)
    (hmem : W1p.restrictL hωp ((E.extendW1p0 hωℓ u : W1p0 volume E.domain 2) :
      W1p volume E.domain 2) ∈ Vtilde_p) :
    let gp := ∑ T : (ℋ.mesh p).cellsIn ωp,
      cp T • E.restrictL2 hωp ((ℋ.mesh p).cellIndicator T.1)
    E.energyForm
        ((E.extendW1p0 hωℓ u : W1p0 volume E.domain 2) : W1p volume E.domain 2)
        ((E.extendW1p0 hωp (E.localSolW1p0 hωp Vtilde_p hcl_p gp) :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) = 0 := by
  intro gp
  have hmain := energyForm_localSol_eq_conormal_of_zero_coarse_integral E ℋ ℓ hp hωp Vtilde_p
    hcl_p cp (E.extendW1p0 hωℓ u) hzero hmem
  have hext_eq :
      E.extendW1p0 hωℓ u = W1p0.extendByZeroL hωp (W1p0.extendByZeroL hsub u) :=
    (E.extendW1p0_apply hωℓ u).trans (W1p0.extendByZeroL_extendByZeroL hsub hωp u).symm
  have hres :
      W1p.restrictL hωp ((E.extendW1p0 hωℓ u : W1p0 volume E.domain 2) : W1p volume E.domain 2) =
        (W1p0.extendByZeroL hsub u : W1p volume ωp 2) :=
    (congrArg (fun w : W1p0 volume E.domain 2 ↦
      W1p.restrictL hωp (w : W1p volume E.domain 2)) hext_eq).trans
      (W1p0.restrictL_extendByZeroL hωp (W1p0.extendByZeroL hsub u))
  have hmem0 :
      W1p.restrictL hωp ((E.extendW1p0 hωℓ u : W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈
        W1p0 volume ωp 2 :=
    Eq.mpr (congrArg (· ∈ W1p0 volume ωp 2) hres) (W1p0.extendByZeroL hsub u).2
  have htr : traceMap Vtilde_p ⟨W1p.restrictL hωp ((E.extendW1p0 hωℓ u :
      W1p0 volume E.domain 2) : W1p volume E.domain 2), hmem⟩ = 0 :=
    (traceMap_eq_zero_iff Vtilde_p _).mpr ((mem_localZeroSpace_iff Vtilde_p).mpr ⟨hmem, hmem0⟩)
  exact hmain.trans ((congrArg (E.conormalFunctional hωp Vtilde_p hcl_p gp) htr).trans (map_zero _))

/-- Decay bound for **Remark 2.4**:
$|a(\hat{\varphi}_\ell, \hat{\varphi}_p)| \le
\|\gamma_{\bar{\psi}_p}\|_{X_{\omega_p}'} \frac{1 + \mathrm{diam}(\Omega)/\pi}{\sqrt{\alpha}}
\|\hat{\varphi}_\ell\|_a$. -/
theorem abs_energyForm_localSol_le_of_zero_coarse_integral
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L) {p : Fin (L + 1)} (hp : p ≤ ℓ.castSucc)
    {ωp : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hωp : ωp ≤ E.domain)
    (Vtilde_p : Submodule ℝ (W1p volume ωp 2))
    (hcl_p : IsClosed (Vtilde_p : Set (W1p volume ωp 2)))
    (cp : (ℋ.mesh p).cellsIn ωp → ℝ)
    (φℓ : W1p0 volume E.domain 2)
    (hzero : ∀ T : ℋ.Idx ℓ.castSucc,
      ∫ x in ((ℋ.mesh ℓ.castSucc).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (φℓ : W1p volume E.domain 2) x = 0)
    (hmem : W1p.restrictL hωp (φℓ : W1p volume E.domain 2) ∈ Vtilde_p) :
    let gp := ∑ T : (ℋ.mesh p).cellsIn ωp,
      cp T • E.restrictL2 hωp ((ℋ.mesh p).cellIndicator T.1)
    |E.energyForm (φℓ : W1p volume E.domain 2)
        ((E.extendW1p0 hωp (E.localSolW1p0 hωp Vtilde_p hcl_p gp) :
          W1p0 volume E.domain 2) : W1p volume E.domain 2)| ≤
      ‖E.conormalFunctional hωp Vtilde_p hcl_p gp‖ *
        ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
        E.energyNorm (φℓ : W1p volume E.domain 2) := by
  intro gp
  have hmain := energyForm_localSol_eq_conormal_of_zero_coarse_integral E ℋ ℓ hp hωp Vtilde_p
    hcl_p cp φℓ hzero hmem
  have hγ := ContinuousLinearMap.opNorm_nonneg (E.conormalFunctional hωp Vtilde_p hcl_p gp)
  calc
    |E.energyForm (φℓ : W1p volume E.domain 2)
        ((E.extendW1p0 hωp (E.localSolW1p0 hωp Vtilde_p hcl_p gp) :
          W1p0 volume E.domain 2) : W1p volume E.domain 2)|
        = |E.conormalFunctional hωp Vtilde_p hcl_p gp
            (traceMap Vtilde_p ⟨W1p.restrictL hωp (φℓ : W1p volume E.domain 2), hmem⟩)| :=
          congrArg abs hmain
    _ ≤ ‖E.conormalFunctional hωp Vtilde_p hcl_p gp‖ *
            ‖traceMap Vtilde_p ⟨W1p.restrictL hωp (φℓ : W1p volume E.domain 2), hmem⟩‖ :=
          E.abs_conormalFunctional_apply_le hωp Vtilde_p hcl_p gp _
    _ ≤ ‖E.conormalFunctional hωp Vtilde_p hcl_p gp‖ *
          ‖W1p.restrictL hωp (φℓ : W1p volume E.domain 2)‖ :=
          mul_le_mul_of_nonneg_left (norm_traceMap_le Vtilde_p _) hγ
    _ ≤ ‖E.conormalFunctional hωp Vtilde_p hcl_p gp‖ * ‖(φℓ : W1p volume E.domain 2)‖ :=
          mul_le_mul_of_nonneg_left (W1p.norm_restrictL_le hωp _) hγ
    _ ≤ ‖E.conormalFunctional hωp Vtilde_p hcl_p gp‖ *
          (((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
            E.energyNorm (φℓ : W1p volume E.domain 2)) :=
          mul_le_mul_of_nonneg_left
            (E.norm_w1p_le_one_add_diam_div_pi_sqrt_alpha_mul_energyNorm φℓ) hγ
    _ = ‖E.conormalFunctional hωp Vtilde_p hcl_p gp‖ *
          ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
          E.energyNorm (φℓ : W1p volume E.domain 2) := (mul_assoc _ _ _).symm

end LocalOrthogonality

/-! ### Section 5: Patch symmetry and multi-level overlap bounds -/

namespace CartesianMesh

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H : ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh Ω H ι)

private theorem mem_patchCells_succ_of_inter {j i k : ι} {m : ℕ}
    (hji : (M.cellClosure j ∩ M.cellClosure i).Nonempty)
    (hk : k ∈ M.patchCells i m) : k ∈ M.patchCells j (m + 1) := by
  induction m generalizing k with
  | zero =>
      rw [M.mem_patchCells_zero] at hk
      subst hk
      rw [M.mem_patchCells_succ]
      exact ⟨j, M.mem_patchCells_self j 0, by simpa only [inter_comm] using hji⟩
  | succ m ih =>
      rw [M.mem_patchCells_succ] at hk ⊢
      rcases hk with ⟨r, hr, hkr⟩
      exact ⟨r, ih hr, hkr⟩

private theorem mem_patchCells_symm {j k : ι} {m : ℕ}
    (h : k ∈ M.patchCells j m) : j ∈ M.patchCells k m := by
  induction m generalizing k with
  | zero => rw [M.mem_patchCells_zero] at h ⊢; exact h.symm
  | succ m ih =>
      rw [M.mem_patchCells_succ] at h
      rcases h with ⟨i, hi, hki⟩
      exact M.mem_patchCells_succ_of_inter hki (ih hi)

/-- Symmetry of $m$-th order cell patches: $T_k \subset \omega_j^{(m)} \iff T_j \subset
\omega_k^{(m)}$. -/
theorem mem_patchCells_comm {j k : ι} {m : ℕ} :
    k ∈ M.patchCells j m ↔ j ∈ M.patchCells k m :=
  ⟨M.mem_patchCells_symm, M.mem_patchCells_symm⟩

/-- Pointwise single-level patch overlap bound: every $x \in \Omega$ belongs to at most
$\max_j \#(\mathrm{patchCells}_j^{(m)})$ open patch domains. -/
theorem sum_indicator_patchDomain_le_max_card (m : ℕ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∑ j : ι,
      (M.patchDomain (M.patchCells j m) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤
      Finset.univ.sup (fun j : ι ↦ (M.patchCells j m).card) := by
  classical
  let Jx : Finset ι := Finset.univ.filter fun j ↦
    x ∈ (M.patchDomain (M.patchCells j m) : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      ⋂ j ∈ Jx, (M.patchDomain (M.patchCells j m) : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hU_pos : 0 < volume U :=
    (Ω.isOpen.inter (isOpen_biInter_finset fun j _ ↦
      (M.patchDomain (M.patchCells j m)).isOpen)).measure_pos volume
      ⟨x, hx, mem_iInter₂.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2⟩
  have hnot_sub : ¬ U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
      ⋃ k : ι, (M.cell k : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro hsub
    have hcov : volume ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        ⋃ k : ι, (M.cell k : Set (EuclideanSpace ℝ (Fin (n + 1))))) = 0 := by
      simpa only [M.cell_def] using M.ae_cover
    exact hU_pos.ne' (measure_mono_null hsub hcov)
  obtain ⟨y, hyU, hynot⟩ := Set.not_subset.mp hnot_sub
  have hy_union : y ∈ ⋃ k : ι, (M.cell k : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    by_contra hnot; exact hynot ⟨hyU.1, hnot⟩
  rcases mem_iUnion.mp hy_union with ⟨k, hyk⟩
  have hJx_sub : Jx ⊆ M.patchCells k m := by
    intro j hj
    have hyj := mem_iInter₂.mp hyU.2 j hj
    have hk_in : k ∈ M.patchCells j m := by
      by_contra hnot
      exact Set.disjoint_left.mp (M.disjoint_cell_patchDomain_of_notMem hnot) hyk hyj
    exact M.mem_patchCells_comm.mp hk_in
  have hsum : (∑ j : ι,
      (M.patchDomain (M.patchCells j m) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) = Jx.card := by
    simp only [Set.indicator, Jx, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hsum]
  exact (Finset.card_le_card hJx_sub).trans
    (Finset.le_sup (f := fun j : ι ↦ (M.patchCells j m).card) (Finset.mem_univ k))

/-- Almost-everywhere form of the single-level patch overlap bound. -/
theorem sum_indicator_patchDomain_ae_le_max_card (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (∑ j : ι,
        (M.patchDomain (M.patchCells j m) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤
        Finset.univ.sup (fun j : ι ↦ (M.patchCells j m).card) := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact M.sum_indicator_patchDomain_le_max_card m hx

end CartesianMesh

namespace DyadicMeshHierarchy

variable {n L : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H₀ : ℝ}

private theorem cast_patchDomain_eq (ℋ : DyadicMeshHierarchy Ω H₀ L)
    {p q : Fin (L + 1)} (hpq : p = q) (j : ℋ.Idx p) (m : ℕ) :
    (ℋ.mesh p).patchDomain ((ℋ.mesh p).patchCells j m) =
      (ℋ.mesh q).patchDomain ((ℋ.mesh q).patchCells (hpq ▸ j) m) := by
  subst hpq; rfl

private theorem mul_card_patchCells_le_of_NE (ℋ : DyadicMeshHierarchy Ω H₀ L) (m N_E : ℕ)
    (hNE : ∀ (ℓ : Fin (L + 1)) (j : ℋ.Idx (coarseLevel ℓ)),
      ((ℋ.mesh ℓ).cellsIn (ℋ.hierPatchDomain ℓ j m)).card ≤ N_E)
    (ℓ : Fin L) (j : ℋ.Idx ℓ.castSucc) :
    2 ^ (n + 1) * ((ℋ.mesh ℓ.castSucc).patchCells j m).card ≤ N_E := by
  let S := (ℋ.mesh ℓ.castSucc).patchCells j m
  have hsub : S.biUnion (fun T ↦ ℋ.children ℓ T) ⊆
      (ℋ.mesh ℓ.succ).cellsIn ((ℋ.mesh ℓ.castSucc).patchDomain S) := by
    intro K hK
    rcases Finset.mem_biUnion.mp hK with ⟨T, hT, hKT⟩
    rw [CartesianMesh.mem_cellsIn_iff]
    rw [mem_children_iff] at hKT
    exact (ℋ.child_le_parent ℓ K).trans
      (by simpa [hKT] using (ℋ.mesh ℓ.castSucc).cell_le_patchDomain hT)
  have hdisj : Set.PairwiseDisjoint (S : Set (ℋ.Idx ℓ.castSucc)) (fun T ↦ ℋ.children ℓ T) := by
    intro T₁ _ T₂ _ hne
    change Disjoint (ℋ.children ℓ T₁) (ℋ.children ℓ T₂)
    rw [Finset.disjoint_left]
    intro K h1 h2
    rw [mem_children_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  have h1 : 2 ^ (n + 1) * S.card ≤
      ((ℋ.mesh ℓ.succ).cellsIn ((ℋ.mesh ℓ.castSucc).patchDomain S)).card :=
    calc
      2 ^ (n + 1) * S.card = ∑ _T ∈ S, 2 ^ (n + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ T ∈ S, (ℋ.children ℓ T).card := by simp [card_children_eq]
      _ = (S.biUnion (fun T ↦ ℋ.children ℓ T)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((ℋ.mesh ℓ.succ).cellsIn ((ℋ.mesh ℓ.castSucc).patchDomain S)).card :=
          Finset.card_le_card hsub
  have hpq : ℓ.castSucc = coarseLevel ℓ.succ := (coarseLevel_succ ℓ).symm
  have hdom : (ℋ.mesh ℓ.castSucc).patchDomain S = ℋ.hierPatchDomain ℓ.succ (hpq ▸ j) m := by
    rw [hierPatchDomain_def, hierPatchCells_def]; exact ℋ.cast_patchDomain_eq hpq j m
  rw [hdom] at h1
  exact h1.trans (hNE ℓ.succ (hpq ▸ j))

private theorem mul_card_patchDomain_le_of_eq (ℋ : DyadicMeshHierarchy Ω H₀ L) (m N_E : ℕ)
    (hNE : ∀ (ℓ : Fin (L + 1)) (j : ℋ.Idx (coarseLevel ℓ)),
      ((ℋ.mesh ℓ).cellsIn (ℋ.hierPatchDomain ℓ j m)).card ≤ N_E)
    (p : Fin (L + 1)) (ℓ : Fin L) (hp : coarseLevel p = ℓ.castSucc)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    2 ^ (n + 1) *
        (∑ j : ℋ.Idx (coarseLevel p),
          (ℋ.hierPatchDomain p j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤ N_E := by
  simp_rw [hierPatchDomain_def, hierPatchCells_def]
  have hle := (ℋ.mesh (coarseLevel p)).sum_indicator_patchDomain_le_max_card m hx
  have hbound : ∀ j : ℋ.Idx (coarseLevel p),
      2 ^ (n + 1) * ((ℋ.mesh (coarseLevel p)).patchCells j m).card ≤ N_E := by
    intro j
    have hcard : ((ℋ.mesh (coarseLevel p)).patchCells j m).card =
        ((ℋ.mesh ℓ.castSucc).patchCells (hp ▸ j) m).card := by
      generalize hq : coarseLevel p = q at hp j; subst hp; rfl
    rw [hcard]
    exact ℋ.mul_card_patchCells_le_of_NE m N_E hNE ℓ (hp ▸ j)
  by_cases hemp : (Finset.univ : Finset (ℋ.Idx (coarseLevel p))).Nonempty
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup _ hemp
      (fun j : ℋ.Idx (coarseLevel p) ↦ ((ℋ.mesh (coarseLevel p)).patchCells j m).card)
    exact (Nat.mul_le_mul_left _ hle).trans (hj₀ ▸ hbound j₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, mul_zero]
    exact Nat.zero_le _

/-- Pointwise multi-level hierarchical patch overlap bound for $1 \le L$: every $x \in \Omega$ is
covered by at most $N_E L$ hierarchical basis functions across all levels $\ell = 0, \dots, L$
(counting $1$ basis function per coarse cell at $\ell = 0$ and $2^{n+1} - 1$ per coarse cell at
$\ell \ge 1$). -/
theorem hierPatch_overlap_le_mul_levels (ℋ : DyadicMeshHierarchy Ω H₀ L) (hL : 1 ≤ L)
    (m N_E : ℕ)
    (hNE : ∀ (ℓ : Fin (L + 1)) (j : ℋ.Idx (coarseLevel ℓ)),
      ((ℋ.mesh ℓ).cellsIn (ℋ.hierPatchDomain ℓ j m)).card ≤ N_E)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∑ j : ℋ.Idx (coarseLevel (0 : Fin (L + 1))),
        (ℋ.hierPatchDomain 0 j m :
          Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) +
      ∑ ℓ : Fin L, (2 ^ (n + 1) - 1) *
        (∑ j : ℋ.Idx (coarseLevel ℓ.succ),
          (ℋ.hierPatchDomain ℓ.succ j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤
      N_E * L := by
  set D : ℕ := 2 ^ (n + 1)
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (by positivity)
  have h0 := ℋ.mul_card_patchDomain_le_of_eq m N_E hNE 0 ⟨0, hL⟩
    (by rw [coarseLevel_zero]; rfl) hx
  have hs := fun ℓ : Fin L ↦
    ℋ.mul_card_patchDomain_le_of_eq m N_E hNE ℓ.succ ℓ (coarseLevel_succ ℓ) hx
  refine Nat.le_of_mul_le_mul_left ?_ hD_pos
  have hmul :
      D * ((∑ j : ℋ.Idx (coarseLevel (0 : Fin (L + 1))),
          (ℋ.hierPatchDomain 0 j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) +
        ∑ ℓ : Fin L, (D - 1) *
          (∑ j : ℋ.Idx (coarseLevel ℓ.succ),
            (ℋ.hierPatchDomain ℓ.succ j m :
              Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x)) ≤
      N_E + ∑ _ℓ : Fin L, (D - 1) * N_E := by
    rw [mul_add]
    refine Nat.add_le_add h0 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    calc
      D * ((D - 1) * _) = (D - 1) * (D * _) := by ring
      _ ≤ (D - 1) * N_E := Nat.mul_le_mul_left _ (hs ℓ)
  have hrhs : N_E + ∑ _ℓ : Fin L, (D - 1) * N_E ≤ D * (N_E * L) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by norm_num)
    calc
      N_E + L * ((D - 1) * N_E)
          ≤ L * N_E + L * ((D - 1) * N_E) := Nat.add_le_add_right (Nat.le_mul_of_pos_left N_E hL) _
      _ = L * (N_E + (D - 1) * N_E) := by rw [← mul_add]
      _ = L * (D * N_E) := by
            congr 1
            rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left N_E hD1)]
      _ = D * (N_E * L) := by ring
  exact hmul.trans hrhs

/-- Pointwise multi-level hierarchical patch overlap bound valid for all $L \in \mathbb{N}$
(including $L = 0$): multiplicity is at most $N_E (L + 1)$. -/
theorem hierPatch_overlap_le_mul_levels_add_one (ℋ : DyadicMeshHierarchy Ω H₀ L)
    (m N_E : ℕ)
    (hNE : ∀ (ℓ : Fin (L + 1)) (j : ℋ.Idx (coarseLevel ℓ)),
      ((ℋ.mesh ℓ).cellsIn (ℋ.hierPatchDomain ℓ j m)).card ≤ N_E)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∑ j : ℋ.Idx (coarseLevel (0 : Fin (L + 1))),
        (ℋ.hierPatchDomain 0 j m :
          Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) +
      ∑ ℓ : Fin L, (2 ^ (n + 1) - 1) *
        (∑ j : ℋ.Idx (coarseLevel ℓ.succ),
          (ℋ.hierPatchDomain ℓ.succ j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤
      N_E * (L + 1) := by
  have h0 :
      (∑ j : ℋ.Idx (coarseLevel (0 : Fin (L + 1))),
        (ℋ.hierPatchDomain 0 j m :
          Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤ N_E := by
    simp_rw [hierPatchDomain_def, hierPatchCells_def]
    have hle := (ℋ.mesh (coarseLevel (0 : Fin (L + 1)))).sum_indicator_patchDomain_le_max_card m hx
    refine hle.trans (Finset.sup_le fun j _ ↦ ?_)
    have hcard : ((ℋ.mesh (coarseLevel (0 : Fin (L + 1)))).patchCells j m).card =
        ((ℋ.mesh 0).cellsIn (ℋ.hierPatchDomain 0 j m)).card := by
      rw [hierPatchDomain_def, hierPatchCells_def]
      have hcz : coarseLevel (0 : Fin (L + 1)) = 0 := coarseLevel_zero
      generalize hq : coarseLevel (0 : Fin (L + 1)) = q at hcz j
      subst hcz
      rw [CartesianMesh.cellsIn_patchDomain]
    rw [hcard]; exact hNE 0 j
  have hs : ∀ ℓ : Fin L,
      (2 ^ (n + 1) - 1) *
        (∑ j : ℋ.Idx (coarseLevel ℓ.succ),
          (ℋ.hierPatchDomain ℓ.succ j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤ N_E :=
    fun ℓ ↦ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
      (ℋ.mul_card_patchDomain_le_of_eq m N_E hNE ℓ.succ ℓ (coarseLevel_succ ℓ) hx)
  calc
    _ ≤ N_E + ∑ _ℓ : Fin L, N_E := Nat.add_le_add h0 (Finset.sum_le_sum fun ℓ _ ↦ hs ℓ)
    _ = N_E * (L + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Almost-everywhere multi-level hierarchical patch overlap bound for $1 \le L$: for a.e.
$x \in \Omega$, at most $N_E L$ hierarchical basis functions have patches containing $x$. -/
theorem hierPatch_overlap_ae_le_mul_levels (ℋ : DyadicMeshHierarchy Ω H₀ L) (hL : 1 ≤ L)
    (m N_E : ℕ)
    (hNE : ∀ (ℓ : Fin (L + 1)) (j : ℋ.Idx (coarseLevel ℓ)),
      ((ℋ.mesh ℓ).cellsIn (ℋ.hierPatchDomain ℓ j m)).card ≤ N_E) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (∑ j : ℋ.Idx (coarseLevel (0 : Fin (L + 1))),
          (ℋ.hierPatchDomain 0 j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) +
        ∑ ℓ : Fin L, (2 ^ (n + 1) - 1) *
          (∑ j : ℋ.Idx (coarseLevel ℓ.succ),
            (ℋ.hierPatchDomain ℓ.succ j m :
              Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) ≤
        N_E * L := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact ℋ.hierPatch_overlap_le_mul_levels hL m N_E hNE hx

end DyadicMeshHierarchy

namespace EllipticCoefficient

variable {n L : ℕ} {H₀ : ℝ} (E : EllipticCoefficient n)

private theorem card_sigma_hierPatch_le
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (m : ℕ)
    {κ : Fin (L + 1) → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (patchOf : ∀ ℓ : Fin (L + 1), κ ℓ → ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ))
    (h0 : ∀ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel (0 : Fin (L + 1))),
      (Finset.univ.filter fun i : κ 0 ↦ patchOf 0 i = j).card ≤ 1)
    (hsucc : ∀ (ℓ : Fin L) (j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ.succ)),
      (Finset.univ.filter fun i : κ ℓ.succ ↦ patchOf ℓ.succ i = j).card ≤ 2 ^ (n + 1) - 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (Set.toFinite {p : Σ ℓ : Fin (L + 1), κ ℓ |
        x ∈ (ℋ.hierPatchDomain p.1 (patchOf p.1 p.2) m :
          Set (EuclideanSpace ℝ (Fin (n + 1))))}).toFinset.card ≤
      (∑ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel (0 : Fin (L + 1))),
          (ℋ.hierPatchDomain 0 j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) +
        ∑ ℓ : Fin L, (2 ^ (n + 1) - 1) *
          (∑ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ.succ),
            (ℋ.hierPatchDomain ℓ.succ j m :
              Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) := by
  classical
  have hlevel : ∀ (ℓ : Fin (L + 1)) (c : ℕ)
      (hc : ∀ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ),
        (Finset.univ.filter fun i : κ ℓ ↦ patchOf ℓ i = j).card ≤ c),
      (Finset.univ.filter fun i : κ ℓ ↦
        x ∈ (ℋ.hierPatchDomain ℓ (patchOf ℓ i) m :
          Set (EuclideanSpace ℝ (Fin (n + 1))))).card ≤
      c * ∑ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ),
        (ℋ.hierPatchDomain ℓ j m :
          Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x := by
    intro ℓ c hc
    let Jx := Finset.univ.filter fun j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ) ↦
      x ∈ (ℋ.hierPatchDomain ℓ j m : Set (EuclideanSpace ℝ (Fin (n + 1))))
    have hsub : (Finset.univ.filter fun i : κ ℓ ↦
        x ∈ (ℋ.hierPatchDomain ℓ (patchOf ℓ i) m : Set (EuclideanSpace ℝ (Fin (n + 1))))) ⊆
        Jx.biUnion (fun j ↦ Finset.univ.filter fun i : κ ℓ ↦ patchOf ℓ i = j) := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨patchOf ℓ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hsum_Jx :
        (∑ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ),
          (ℋ.hierPatchDomain ℓ j m :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℕ)) x) = Jx.card := by
      simp only [Set.indicator, Jx, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum_Jx]
    calc
      _ ≤ (Jx.biUnion (fun j ↦ Finset.univ.filter fun i : κ ℓ ↦ patchOf ℓ i = j)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Jx, (Finset.univ.filter fun i : κ ℓ ↦ patchOf ℓ i = j).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Jx, c := Finset.sum_le_sum fun j _ ↦ hc j
      _ = c * Jx.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hfilt :
      (Set.toFinite {p : Σ ℓ : Fin (L + 1), κ ℓ |
        x ∈ (ℋ.hierPatchDomain p.1 (patchOf p.1 p.2) m :
          Set (EuclideanSpace ℝ (Fin (n + 1))))}).toFinset =
      Finset.univ.sigma (fun ℓ : Fin (L + 1) ↦
        Finset.univ.filter fun i : κ ℓ ↦
          x ∈ (ℋ.hierPatchDomain ℓ (patchOf ℓ i) m :
            Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    ext ⟨ℓ, i⟩; simp
  rw [hfilt, Finset.card_sigma, Fin.sum_univ_succ]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun ℓ _ ↦ hlevel ℓ.succ _ (hsucc ℓ))
  simpa only [one_mul] using hlevel 0 1 h0

/-- Multi-level $L^2$-restriction overlap bound for $1 \le L$ (Eq. `Rf-bound`):
$\sum_{\ell=0}^L \sum_i \|f|_{\omega_{J_i}^{(\ell, m)}}\|_{L^2}^2 \le N_E L \|f\|_{L^2(\Omega)}^2$.
-/
theorem sum_norm_restrictL2_sq_hierPatch_le
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (hL : 1 ≤ L) (m N_E : ℕ)
    (hNE : ∀ (ℓ : Fin (L + 1)) (j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ)),
      ((ℋ.mesh ℓ).cellsIn (ℋ.hierPatchDomain ℓ j m)).card ≤ N_E)
    {κ : Fin (L + 1) → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (patchOf : ∀ ℓ : Fin (L + 1), κ ℓ → ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ))
    (h0 : ∀ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel (0 : Fin (L + 1))),
      (Finset.univ.filter fun i : κ 0 ↦ patchOf 0 i = j).card ≤ 1)
    (hsucc : ∀ (ℓ : Fin L) (j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ.succ)),
      (Finset.univ.filter fun i : κ ℓ.succ ↦ patchOf ℓ.succ i = j).card ≤ 2 ^ (n + 1) - 1)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ∑ ℓ : Fin (L + 1), ∑ i : κ ℓ,
        ‖E.restrictL2 (ℋ.hierPatchDomain_le_dom ℓ (patchOf ℓ i) m) f‖ ^ 2 ≤
      ((N_E * L : ℕ) : ℝ) * ‖f‖ ^ 2 := by
  let g : (Σ ℓ : Fin (L + 1), κ ℓ) → ℝ :=
    fun p ↦ ‖E.restrictL2 (ℋ.hierPatchDomain_le_dom p.1 (patchOf p.1 p.2) m) f‖ ^ 2
  change ∑ ℓ : Fin (L + 1), ∑ i : κ ℓ, g ⟨ℓ, i⟩ ≤ _
  rw [← Fintype.sum_sigma g]
  exact E.sum_norm_restrictL2_sq_le_overlap
    (fun p : Σ ℓ : Fin (L + 1), κ ℓ ↦ ℋ.hierPatchDomain p.1 (patchOf p.1 p.2) m)
    (fun p ↦ ℋ.hierPatchDomain_le_dom p.1 (patchOf p.1 p.2) m)
    (fun x hx ↦ (E.card_sigma_hierPatch_le ℋ m patchOf h0 hsucc x).trans
      (ℋ.hierPatch_overlap_le_mul_levels hL m N_E hNE hx)) f

/-- Multi-level $L^2$-restriction overlap bound valid for all $L \in \mathbb{N}$:
$\sum_{\ell=0}^L \sum_i \|f|_{\omega_{J_i}^{(\ell, m)}}\|_{L^2}^2 \le
N_E (L + 1) \|f\|_{L^2(\Omega)}^2$. -/
theorem sum_norm_restrictL2_sq_hierPatch_le_add_one
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (m N_E : ℕ)
    (hNE : ∀ (ℓ : Fin (L + 1)) (j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ)),
      ((ℋ.mesh ℓ).cellsIn (ℋ.hierPatchDomain ℓ j m)).card ≤ N_E)
    {κ : Fin (L + 1) → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (patchOf : ∀ ℓ : Fin (L + 1), κ ℓ → ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ))
    (h0 : ∀ j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel (0 : Fin (L + 1))),
      (Finset.univ.filter fun i : κ 0 ↦ patchOf 0 i = j).card ≤ 1)
    (hsucc : ∀ (ℓ : Fin L) (j : ℋ.Idx (DyadicMeshHierarchy.coarseLevel ℓ.succ)),
      (Finset.univ.filter fun i : κ ℓ.succ ↦ patchOf ℓ.succ i = j).card ≤ 2 ^ (n + 1) - 1)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ∑ ℓ : Fin (L + 1), ∑ i : κ ℓ,
        ‖E.restrictL2 (ℋ.hierPatchDomain_le_dom ℓ (patchOf ℓ i) m) f‖ ^ 2 ≤
      ((N_E * (L + 1) : ℕ) : ℝ) * ‖f‖ ^ 2 := by
  let g : (Σ ℓ : Fin (L + 1), κ ℓ) → ℝ :=
    fun p ↦ ‖E.restrictL2 (ℋ.hierPatchDomain_le_dom p.1 (patchOf p.1 p.2) m) f‖ ^ 2
  change ∑ ℓ : Fin (L + 1), ∑ i : κ ℓ, g ⟨ℓ, i⟩ ≤ _
  rw [← Fintype.sum_sigma g]
  exact E.sum_norm_restrictL2_sq_le_overlap
    (fun p : Σ ℓ : Fin (L + 1), κ ℓ ↦ ℋ.hierPatchDomain p.1 (patchOf p.1 p.2) m)
    (fun p ↦ ℋ.hierPatchDomain_le_dom p.1 (patchOf p.1 p.2) m)
    (fun x hx ↦ (E.card_sigma_hierPatch_le ℋ m patchOf h0 hsucc x).trans
      (ℋ.hierPatch_overlap_le_mul_levels_add_one m N_E hNE hx)) f

end EllipticCoefficient

end Papers.arxiv_2407_18671
