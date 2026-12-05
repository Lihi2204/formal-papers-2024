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
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Patch Geometry, Extension-by-Zero Identities, and Quotient Trace Space

This module formalizes the recursive $m$-th order patch geometry $\omega_j^{(\ell,m)}$ and
$\widetilde{\omega}_j^{(\ell,m)}$, extension-by-zero and restriction identities for the energy
bilinear form and $L^2$ inner product, overlap bounds for patch families, the quotient trace space
$X_\omega = \widetilde{V}_{h,\omega} / V_{h,\omega}$ with its quotient norm $\|\cdot\|_{X_\omega}$,
and the conormal derivative functional $\gamma_{\bar\psi_g} \in X_\omega'$ from Sections 2.2 and
3.1 of `arXiv:2407.18671`.

## Main declarations

* `CartesianMesh.cellClosure`, `CartesianMesh.patchCells`, `CartesianMesh.patchDomain`,
  `CartesianMesh.cellsIn`, `CartesianMesh.volume_patchDomain_sdiff_biUnion_eq_zero`: open patch
  domains and recursive $m$-th order cell patches on Cartesian meshes.
* `DyadicMeshHierarchy.coarseLevel`, `DyadicMeshHierarchy.hierPatchCells`,
  `DyadicMeshHierarchy.hierPatchDomain`, `DyadicMeshHierarchy.lodPatchCells`,
  `DyadicMeshHierarchy.lodPatchDomain`: hierarchical patches $\omega_j^{(\ell,m)}$ and LOD patches
  $\widetilde{\omega}_j^{(\ell,m)}$.
* `EllipticCoefficient.extendW1p0`, `EllipticCoefficient.extendL2`,
  `EllipticCoefficient.restrictL2`: extension-by-zero and restriction operators with energy-form,
  $L^2$-inner-product, disjoint-support, and finite-overlap bounds.
* `localZeroSpace`, `localZeroIn`, `TraceSpace`, `traceMap`, `norm_traceMap_le`,
  `norm_traceMap_eq_sInf`: quotient trace space $X_\omega = \widetilde{V}_{h,\omega} / V_{h,\omega}$
  and its quotient norm characterization.
* `EllipticCoefficient.localSolOp`, `EllipticCoefficient.conormalFunctional`,
  `EllipticCoefficient.conormalFunctional_apply_traceMap`,
  `EllipticCoefficient.norm_conormalFunctional_eq_sSup`: local Galerkin solution operator and
  conormal derivative functional $\gamma_{\bar\psi_g} \in X_\omega'$ with its dual norm.

## Source correspondence

Formalizes Section 2.2 (`ss-basis-local`, `trace-norm-continuity`, `Def-Conormal-Der`,
`ConormalDer-Norm-definition`) and Section 3.1 (`Stable-SLOD-subsection`) of `arXiv:2407.18671`.
-/

public section

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE FiniteElement

namespace Papers.arxiv_2407_18671

/-! ### Open patches and recursive $m$-th order patches -/

namespace CartesianMesh

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H : ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] (M : CartesianMesh Ω H ι)

/-- The closed mesh cell $\overline{T}_i \subset \mathbb{R}^{n+1}$. -/
def cellClosure (i : ι) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  closure (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))

theorem cellClosure_def (i : ι) :
    M.cellClosure i = closure (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by rfl

theorem cell_subset_cellClosure (i : ι) :
    (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ M.cellClosure i :=
  subset_closure

theorem cell_nonempty (i : ι) :
    (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty := by
  rw [M.cell_def]
  exact FiniteElement.nonempty_openBox (M.lo_lt_hi i)

theorem cellClosure_nonempty (i : ι) : (M.cellClosure i).Nonempty :=
  (M.cell_nonempty i).mono (M.cell_subset_cellClosure i)

/-- The recursive $m$-th order cell patch around cell $T_j$: layer $0$ is $\{j\}$, and layer
$m + 1$ consists of all cells whose closure intersects the closure of a cell in layer $m$. -/
noncomputable def patchCells (M : CartesianMesh Ω H ι) (j : ι) : ℕ → Finset ι
  | 0 => {j}
  | m + 1 =>
      @Finset.filter ι
        (fun k ↦ ∃ i ∈ patchCells M j m, (M.cellClosure k ∩ M.cellClosure i).Nonempty)
        (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp] theorem patchCells_zero (j : ι) : M.patchCells j 0 = {j} := by
  rw [patchCells]

theorem mem_patchCells_zero {j k : ι} : k ∈ M.patchCells j 0 ↔ k = j := by
  simp

theorem mem_patchCells_succ {j k : ι} {m : ℕ} :
    k ∈ M.patchCells j (m + 1) ↔
      ∃ i ∈ M.patchCells j m, (M.cellClosure k ∩ M.cellClosure i).Nonempty := by
  rw [patchCells]
  simp

theorem subset_patchCells_succ (j : ι) (m : ℕ) :
    M.patchCells j m ⊆ M.patchCells j (m + 1) := by
  intro k hk
  rw [M.mem_patchCells_succ]
  exact ⟨k, hk, by simpa only [inter_self] using M.cellClosure_nonempty k⟩

theorem patchCells_mono (j : ι) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    M.patchCells j m₁ ⊆ M.patchCells j m₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (M.subset_patchCells_succ j _)

theorem mem_patchCells_self (j : ι) (m : ℕ) : j ∈ M.patchCells j m :=
  M.patchCells_mono j (Nat.zero_le m) (by simp)

theorem patchCells_nonempty (j : ι) (m : ℕ) : (M.patchCells j m).Nonempty :=
  ⟨j, M.mem_patchCells_self j m⟩

/-- The open patch domain associated with a finite set of mesh cells $S \subseteq \mathcal{T}_H$:
the interior of $\bigcup_{T \in S} \overline{T}$ intersected with $\Omega$. -/
def patchDomain (S : Finset ι) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨interior (⋃ i ∈ S, M.cellClosure i) ∩ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    isOpen_interior.inter Ω.isOpen⟩

theorem patchDomain_def (S : Finset ι) :
    (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      interior (⋃ i ∈ S, M.cellClosure i) ∩ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rfl

theorem patchDomain_le_dom (S : Finset ι) : M.patchDomain S ≤ Ω :=
  SetLike.coe_subset_coe.mp (by rw [patchDomain_def]; exact inter_subset_right)

theorem cell_le_patchDomain {S : Finset ι} {i : ι} (hi : i ∈ S) :
    M.cell i ≤ M.patchDomain S := by
  change (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
    (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))
  rw [M.patchDomain_def]
  refine subset_inter ?_ (M.cell_subset_dom i)
  refine interior_maximal ?_ (M.cell i).isOpen
  exact (M.cell_subset_cellClosure i).trans
    (subset_biUnion_of_mem (u := fun k ↦ M.cellClosure k) hi)

theorem patchDomain_mono {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    M.patchDomain S₁ ≤ M.patchDomain S₂ := by
  change (M.patchDomain S₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
    (M.patchDomain S₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))
  rw [M.patchDomain_def, M.patchDomain_def]
  refine inter_subset_inter_left _ (interior_mono ?_)
  exact biUnion_subset_biUnion_left fun i hi ↦ h hi

theorem patchDomain_nonempty {S : Finset ι} (hS : S.Nonempty) :
    (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty := by
  rcases hS with ⟨i, hi⟩
  exact (M.cell_nonempty i).mono (SetLike.coe_subset_coe.mpr (M.cell_le_patchDomain hi))

/-- The open patch domain differs from the union of its open constituent cells by a set of
Lebesgue measure zero. -/
theorem volume_patchDomain_sdiff_biUnion_eq_zero (S : Finset ι) :
    volume ((M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
      ⋃ i ∈ S, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))) = 0 := by
  have hsub : (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        ⋃ i ∈ S, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      ⋃ i ∈ S, frontier (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro x hx
    have hxU : x ∈ ⋃ i ∈ S, M.cellClosure i :=
      interior_subset (by rw [M.patchDomain_def] at hx; exact hx.1.1)
    rcases mem_iUnion₂.mp hxU with ⟨i, hi, hxi⟩
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    have hnot : x ∉ (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun hmem ↦
      hx.2 (mem_iUnion₂.mpr ⟨i, hi, hmem⟩)
    rw [frontier, (M.cell i).isOpen.interior_eq]
    exact ⟨hxi, hnot⟩
  refine measure_mono_null hsub ?_
  have hle : volume (⋃ i ∈ S, frontier (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
      ∑ i ∈ S, volume (frontier (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    measure_biUnion_finset_le S _
  refine le_antisymm (hle.trans_eq ?_) bot_le
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hconv : Convex ℝ (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [M.cell_def]; exact FiniteElement.convex_openBox (M.lo i) (M.hi i)
  exact hconv.addHaar_frontier volume

/-- Any integral over a patch domain decomposes as the sum of integrals over its cells. -/
theorem setIntegral_patchDomain_eq_sum (S : Finset ι)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF : IntegrableOn F (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫ x in (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x =
      ∑ i ∈ S, ∫ x in (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))), F x := by
  have hsub : (⋃ i ∈ S, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))) ⊆
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    iUnion₂_subset fun i hi ↦ SetLike.coe_subset_coe.mpr (M.cell_le_patchDomain hi)
  have hae : (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume]
      ⋃ i ∈ S, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [ae_eq_set]
    exact ⟨M.volume_patchDomain_sdiff_biUnion_eq_zero S,
      by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  rw [setIntegral_congr_set hae]
  refine integral_biUnion_finset S
    (fun i _ ↦ (M.cell i).isOpen.measurableSet)
    (fun i _ j _ hij ↦ ?_)
    (fun i hi ↦ hF.mono_set (SetLike.coe_subset_coe.mpr (M.cell_le_patchDomain hi)))
  change Disjoint (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1))))
  rw [M.cell_def i, M.cell_def j]
  exact M.pairwise_disjoint hij

/-- The restricted cell set $\mathcal{T}_{H,\omega} = \{T \in \mathcal{T}_H : T \subseteq \omega\}$
for an open subdomain $\omega$. -/
noncomputable def cellsIn (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Finset ι :=
  @Finset.filter ι (fun i ↦ M.cell i ≤ ω) (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem mem_cellsIn_iff (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (i : ι) :
    i ∈ M.cellsIn ω ↔ M.cell i ≤ ω := by
  rw [cellsIn]
  simp

theorem subset_cellsIn_patchDomain (S : Finset ι) :
    S ⊆ M.cellsIn (M.patchDomain S) := fun _ hi ↦
  (M.mem_cellsIn_iff _ _).mpr (M.cell_le_patchDomain hi)

end CartesianMesh

namespace DyadicMeshHierarchy

variable {n L : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H₀ : ℝ}

/-- The coarse patch level $\ell - \min\{\ell, 1\}$ used for hierarchical patches
$\omega_j^{(\ell,m)}$: equals $0$ when $\ell = 0$ and $\ell - 1$ when $\ell \ge 1$. -/
def coarseLevel (ℓ : Fin (L + 1)) : Fin (L + 1) :=
  if h : 0 < (ℓ : ℕ) then ⟨(ℓ : ℕ) - 1, by omega⟩ else 0

theorem coarseLevel_zero : coarseLevel (0 : Fin (L + 1)) = 0 := by
  simp [coarseLevel]

theorem coarseLevel_succ (ℓ : Fin L) : coarseLevel ℓ.succ = ℓ.castSucc := by
  ext
  simp [coarseLevel]

theorem coarseLevel_le (ℓ : Fin (L + 1)) : coarseLevel ℓ ≤ ℓ := by
  rw [Fin.le_iff_val_le_val]
  unfold coarseLevel
  split_ifs <;> simp

/-- The cell set of the $m$-th order hierarchical patch $\omega_j^{(\ell,m)}$ around
$T_j \in \mathcal{T}_{\ell - \min\{\ell, 1\}}$. -/
noncomputable def hierPatchCells (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx (coarseLevel ℓ)) (m : ℕ) : Finset (ℋ.Idx (coarseLevel ℓ)) :=
  (ℋ.mesh (coarseLevel ℓ)).patchCells j m

theorem hierPatchCells_def (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx (coarseLevel ℓ)) (m : ℕ) :
    ℋ.hierPatchCells ℓ j m = (ℋ.mesh (coarseLevel ℓ)).patchCells j m := by rfl

/-- The open domain of the $m$-th order hierarchical patch $\omega_j^{(\ell,m)} \subseteq \Omega$.
-/
noncomputable def hierPatchDomain (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx (coarseLevel ℓ)) (m : ℕ) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ℋ.mesh (coarseLevel ℓ)).patchDomain (ℋ.hierPatchCells ℓ j m)

theorem hierPatchDomain_def (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx (coarseLevel ℓ)) (m : ℕ) :
    ℋ.hierPatchDomain ℓ j m =
      (ℋ.mesh (coarseLevel ℓ)).patchDomain (ℋ.hierPatchCells ℓ j m) := by rfl

theorem hierPatchDomain_le_dom (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx (coarseLevel ℓ)) (m : ℕ) :
    ℋ.hierPatchDomain ℓ j m ≤ Ω :=
  (ℋ.mesh (coarseLevel ℓ)).patchDomain_le_dom _

theorem hierPatchDomain_nonempty (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx (coarseLevel ℓ)) (m : ℕ) :
    (ℋ.hierPatchDomain ℓ j m : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty :=
  (ℋ.mesh (coarseLevel ℓ)).patchDomain_nonempty
    ((ℋ.mesh (coarseLevel ℓ)).patchCells_nonempty j m)

/-- The cell set of the $m$-th order LOD patch $\widetilde{\omega}_j^{(\ell,m)}$ around
$T_j \in \mathcal{T}_\ell$. -/
noncomputable def lodPatchCells (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx ℓ) (m : ℕ) : Finset (ℋ.Idx ℓ) :=
  (ℋ.mesh ℓ).patchCells j m

theorem lodPatchCells_def (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx ℓ) (m : ℕ) :
    ℋ.lodPatchCells ℓ j m = (ℋ.mesh ℓ).patchCells j m := by rfl

/-- The open domain of the $m$-th order LOD patch
$\widetilde{\omega}_j^{(\ell,m)} \subseteq \Omega$. -/
noncomputable def lodPatchDomain (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx ℓ) (m : ℕ) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ℋ.mesh ℓ).patchDomain (ℋ.lodPatchCells ℓ j m)

theorem lodPatchDomain_def (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx ℓ) (m : ℕ) :
    ℋ.lodPatchDomain ℓ j m = (ℋ.mesh ℓ).patchDomain (ℋ.lodPatchCells ℓ j m) := by rfl

theorem lodPatchDomain_le_dom (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx ℓ) (m : ℕ) :
    ℋ.lodPatchDomain ℓ j m ≤ Ω :=
  (ℋ.mesh ℓ).patchDomain_le_dom _

theorem lodPatchDomain_nonempty (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1))
    (j : ℋ.Idx ℓ) (m : ℕ) :
    (ℋ.lodPatchDomain ℓ j m : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty :=
  (ℋ.mesh ℓ).patchDomain_nonempty ((ℋ.mesh ℓ).patchCells_nonempty j m)

end DyadicMeshHierarchy

/-! ### Extension-by-zero and restriction identities for `EllipticCoefficient` -/

namespace EllipticCoefficient

variable {n : ℕ} (E : EllipticCoefficient n)

/-- Zero-extension operator $\mathcal{E}_\omega : H^1_0(\omega) \to H^1_0(\Omega)$. -/
noncomputable def extendW1p0 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain) :
    W1p0 volume ω 2 →L[ℝ] W1p0 volume E.domain 2 :=
  W1p0.extendByZeroL hω

theorem extendW1p0_def {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain) :
    E.extendW1p0 hω = W1p0.extendByZeroL hω := by rfl

@[simp] theorem extendW1p0_apply {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (u : W1p0 volume ω 2) :
    E.extendW1p0 hω u = W1p0.extendByZeroL hω u := by rfl

/-- Zero-extension linear isometry $\mathcal{E}_\omega : L^2(\omega) \to L^2(\Omega)$. -/
noncomputable def extendL2 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain) :
    Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict E.domSet) :=
  TauCeti.extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hω)

theorem extendL2_def {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain) :
    E.extendL2 hω =
      TauCeti.extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hω) := by
  rfl

@[simp] theorem extendL2_apply {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.extendL2 hω g =
      TauCeti.extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hω) g := by rfl

/-- Restriction operator $L^2(\Omega) \to L^2(\omega)$ for an open subdomain $\omega \subseteq
\Omega$. -/
noncomputable def restrictL2 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain) :
    Lp ℝ 2 (volume.restrict E.domSet) →L[ℝ]
      Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hω) le_rfl)

theorem restrictL2_def {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain) :
    E.restrictL2 hω =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by simpa using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hω) le_rfl) := by
  rfl

theorem restrictL2_coeFn_ae {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    (E.restrictL2 hω f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
        volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hω) le_rfl) f

theorem restrictL2_value {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (v : W1p volume E.domain 2) :
    E.restrictL2 hω (W1p.value v) = W1p.value (W1p.restrictL hω v) := by
  rw [W1p.value_restrictL, restrictL2_def]

theorem norm_restrictL2_le {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ‖E.restrictL2 hω f‖ ≤ ‖f‖ := by
  have hop : ‖E.restrictL2 hω‖ ≤ 1 := by
    rw [restrictL2_def]
    simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (c := 1) (by simp)
      (by simpa using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hω) le_rfl)
  calc
    ‖E.restrictL2 hω f‖ ≤ ‖E.restrictL2 hω‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Helper rewriting `(E.restrict ω hω).energyForm u v` as a set integral over `ω`. -/
private theorem restrict_energyForm_eq_setIntegral {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (u v : W1p volume ω 2) :
    (E.restrict ω hω).energyForm u v =
      ∫ x in (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        matrixBilinearForm (E.coeff x) (W1p.gradient v x) (W1p.gradient u x) := by
  have h1 := (E.restrict ω hω).energyForm_def u v
  have h2 := energyFormH1_zero_zero_eq_setIntegral (mu := volume) (Omega := ω) E.coeff u v
  exact h1.trans h2

/-- Energy compatibility for zero-extension on the left:
$a(\mathcal{E}_\omega u, v) = a_\omega(u, v|_\omega)$. -/
theorem energyForm_extendW1p0_left {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (u : W1p0 volume ω 2) (v : W1p volume E.domain 2) :
    E.energyForm ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) v =
      (E.restrict ω hω).energyForm (u : W1p volume ω 2) (W1p.restrictL hω v) := by
  have h1 := E.energyForm_def
    ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) v
  have h2 := energyFormH1_zero_zero_eq_setIntegral (mu := volume) (Omega := E.domain) E.coeff
    ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) v
  have h3 := E.restrict_energyForm_eq_setIntegral hω (u : W1p volume ω 2) (W1p.restrictL hω v)
  have hgrad_ext :
      (W1p.gradient ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict E.domSet]
        (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (u : W1p volume ω 2) :
            EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [extendW1p0_apply, W1p0.gradient_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hω) (W1p.gradient (u : W1p volume ω 2))
  have hcongr1 :
      (fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient v x)
          (W1p.gradient ((E.extendW1p0 hω u : W1p0 volume E.domain 2) :
            W1p volume E.domain 2) x)) =ᵐ[volume.restrict E.domSet]
        (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient v x)
            (W1p.gradient (u : W1p volume ω 2) x)) := by
    filter_upwards [hgrad_ext] with x hx
    rw [hx]
    by_cases hxw : x ∈ (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    · simp [hxw]
    · simp [hxw]
  have hint_eq :
      ∫ x in (E.domain : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          matrixBilinearForm (E.coeff x) (W1p.gradient v x)
            (W1p.gradient ((E.extendW1p0 hω u : W1p0 volume E.domain 2) :
              W1p volume E.domain 2) x) =
        ∫ x in (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          matrixBilinearForm (E.coeff x) (W1p.gradient (W1p.restrictL hω v) x)
            (W1p.gradient (u : W1p volume ω 2) x) := by
    have ha := integral_congr_ae hcongr1
    have hb := integral_indicator (μ := volume.restrict E.domSet)
      (f := fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient v x)
        (W1p.gradient (u : W1p volume ω 2) x)) ω.isOpen.measurableSet
    have hc : (volume.restrict E.domSet).restrict
        (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [Measure.restrict_restrict ω.isOpen.measurableSet,
        inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hω)]
    have hd :
        ∫ x in (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            matrixBilinearForm (E.coeff x) (W1p.gradient v x)
              (W1p.gradient (u : W1p volume ω 2) x) =
          ∫ x in (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            matrixBilinearForm (E.coeff x) (W1p.gradient (W1p.restrictL hω v) x)
              (W1p.gradient (u : W1p volume ω 2) x) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hω v] with x hx
      rw [hx]
    exact ha.trans (hb.trans ((congrArg (fun μ ↦ ∫ x, matrixBilinearForm (E.coeff x)
      (W1p.gradient v x) (W1p.gradient (u : W1p volume ω 2) x) ∂μ) hc).trans hd))
  exact (h1.trans h2).trans (hint_eq.trans h3.symm)

/-- Energy compatibility for zero-extension on the right:
$a(v, \mathcal{E}_\omega u) = a_\omega(v|_\omega, u)$. -/
theorem energyForm_extendW1p0_right {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (v : W1p volume E.domain 2) (u : W1p0 volume ω 2) :
    E.energyForm v ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      (E.restrict ω hω).energyForm (W1p.restrictL hω v) (u : W1p volume ω 2) := by
  have hsymm := (E.restrict ω hω).energyForm_symm (u : W1p volume ω 2) (W1p.restrictL hω v)
  exact (E.energyForm_symm _ _).trans ((E.energyForm_extendW1p0_left hω u v).trans hsymm)

/-- Isometric preservation of the energy form under zero-extension:
$a(\mathcal{E}_\omega u, \mathcal{E}_\omega v) = a_\omega(u, v)$. -/
theorem energyForm_extendW1p0_extendW1p0 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (u v : W1p0 volume ω 2) :
    E.energyForm ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2)
        ((E.extendW1p0 hω v : W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      (E.restrict ω hω).energyForm (u : W1p volume ω 2) (v : W1p volume ω 2) := by
  have hres : W1p.restrictL hω
      ((E.extendW1p0 hω v : W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      (v : W1p volume ω 2) := by
    rw [extendW1p0_apply]
    exact W1p0.restrictL_extendByZeroL hω v
  exact (E.energyForm_extendW1p0_left hω u _).trans
    (congrArg ((E.restrict ω hω).energyForm (u : W1p volume ω 2)) hres)

/-- Preservation of the energy norm under zero-extension:
$\|\mathcal{E}_\omega u\|_a = \|u\|_{a_\omega}$. -/
theorem energyNorm_extendW1p0 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (u : W1p0 volume ω 2) :
    E.energyNorm ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      (E.restrict ω hω).energyNorm (u : W1p volume ω 2) := by
  have h1 := E.energyNorm_def ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2)
  have h2 := (E.restrict ω hω).energyNorm_def (u : W1p volume ω 2)
  exact h1.trans ((congrArg Real.sqrt (E.energyForm_extendW1p0_extendW1p0 hω u u)).trans h2.symm)

/-- Monotonicity of the quadratic energy form under restriction:
$a_\omega(v|_\omega, v|_\omega) \le a(v, v)$. -/
theorem energyForm_restrict_le {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (v : W1p volume E.domain 2) :
    (E.restrict ω hω).energyForm (W1p.restrictL hω v) (W1p.restrictL hω v) ≤
      E.energyForm v v := by
  rw [E.restrict_energyForm_eq_setIntegral hω, E.energyForm_def,
    energyFormH1_zero_zero_eq_setIntegral]
  have hcongr :
      (fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient (W1p.restrictL hω v) x)
          (W1p.gradient (W1p.restrictL hω v) x)) =ᵐ[
            volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient v x) (W1p.gradient v x) := by
    filter_upwards [W1p.gradient_restrictL_ae hω v] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr]
  have hint : IntegrableOn
      (fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient v x) (W1p.gradient v x)) E.domSet := by
    have h0 := integrable_energyIntegrand_jetField E.memLp_energyIntegrand v v
    change Integrable _ (volume.restrict E.domSet)
    simpa [jetField_apply] using h0
  have hnonneg : ∀ᵐ x ∂volume.restrict E.domSet,
      0 ≤ matrixBilinearForm (E.coeff x) (W1p.gradient v x) (W1p.gradient v x) := by
    filter_upwards [ae_restrict_mem E.domain.isOpen.measurableSet] with x hx
    rw [matrixBilinearForm_self]
    exact E.elliptic.quadraticForm_nonneg hx (W1p.gradient v x)
  exact setIntegral_mono_set hint hnonneg
    (Filter.Eventually.of_forall (SetLike.coe_subset_coe.mpr hω))

/-- Monotonicity of the energy norm under restriction:
$\|v|_\omega\|_{a_\omega} \le \|v\|_a$. -/
theorem energyNorm_restrict_le {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (v : W1p volume E.domain 2) :
    (E.restrict ω hω).energyNorm (W1p.restrictL hω v) ≤ E.energyNorm v := by
  have h1 := (E.restrict ω hω).energyNorm_def (W1p.restrictL hω v)
  have h2 := E.energyNorm_def v
  exact (le_of_eq h1).trans ((Real.sqrt_le_sqrt (E.energyForm_restrict_le hω v)).trans
    (le_of_eq h2.symm))

/-- Adjointness of $L^2$ zero-extension and restriction:
$(\mathcal{E}_\omega g, v)_{L^2(\Omega)} = (g, v|_\omega)_{L^2(\omega)}$. -/
theorem inner_extendL2_left {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : Lp ℝ 2 (volume.restrict E.domSet)) :
    ⟪E.extendL2 hω g, v⟫_ℝ = ⟪g, E.restrictL2 hω v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr :
      (fun x ↦ ⟪(E.extendL2 hω g : _ → ℝ) x, (v : _ → ℝ) x⟫_ℝ) =ᵐ[volume.restrict E.domSet]
        (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun x ↦ ⟪(g : _ → ℝ) x, (v : _ → ℝ) x⟫_ℝ) := by
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
      ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hω) g] with x hx
    rw [extendL2_apply, hx]
    by_cases hxw : x ∈ (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    · simp [hxw]
    · simp [hxw]
  rw [integral_congr_ae hcongr, integral_indicator ω.isOpen.measurableSet,
    Measure.restrict_restrict ω.isOpen.measurableSet,
    inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hω)]
  refine integral_congr_ae ?_
  filter_upwards [E.restrictL2_coeFn_ae hω v] with x hx
  rw [hx]

/-- Inner-product compatibility between $L^2(\omega)$ zero-extension and `W1p` restriction:
$(\mathcal{E}_\omega g, v)_{L^2(\Omega)} = (g, v|_\omega)_{L^2(\omega)}$. -/
theorem inner_extendL2_value {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : W1p volume E.domain 2) :
    ⟪E.extendL2 hω g, W1p.value v⟫_ℝ = ⟪g, W1p.value (W1p.restrictL hω v)⟫_ℝ := by
  rw [E.inner_extendL2_left hω g (W1p.value v), E.restrictL2_value hω v]

/-- Inner-product compatibility between $L^2(\Omega)$ restriction and $H^1_0(\omega)$
zero-extension: $(f, \mathcal{E}_\omega u)_{L^2(\Omega)} = (f|_\omega, u)_{L^2(\omega)}$. -/
theorem inner_value_extendW1p0 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) (u : W1p0 volume ω 2) :
    ⟪f, W1p.value ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2)⟫_ℝ =
      ⟪E.restrictL2 hω f, W1p.value (u : W1p volume ω 2)⟫_ℝ := by
  have hval : W1p.value ((E.extendW1p0 hω u : W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      E.extendL2 hω (W1p.value (u : W1p volume ω 2)) :=
    (W1p0.value_extendByZeroL hω u).trans (E.extendL2_apply hω _).symm
  rw [hval, real_inner_comm, E.inner_extendL2_left hω, real_inner_comm]

/-- Disjointly supported zero-extended $H^1_0$ functions are $a$-orthogonal:
$a(\mathcal{E}_{\omega_1} u, \mathcal{E}_{\omega_2} v) = 0$ whenever $\omega_1 \cap \omega_2 =
\emptyset$. -/
theorem energyForm_extendW1p0_eq_zero_of_disjoint
    {ω₁ ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω₁ : ω₁ ≤ E.domain) (hω₂ : ω₂ ≤ E.domain)
    (hdisj : Disjoint (ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (ω₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p0 volume ω₁ 2) (v : W1p0 volume ω₂ 2) :
    E.energyForm ((E.extendW1p0 hω₁ u : W1p0 volume E.domain 2) : W1p volume E.domain 2)
      ((E.extendW1p0 hω₂ v : W1p0 volume E.domain 2) : W1p volume E.domain 2) = 0 := by
  refine (E.energyForm_extendW1p0_left hω₁ u _).trans ?_
  refine (E.restrict_energyForm_eq_setIntegral hω₁ _ _).trans ?_
  have hgrad_dom :
      (W1p.gradient ((E.extendW1p0 hω₂ v : W1p0 volume E.domain 2) : W1p volume E.domain 2) :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict E.domSet]
        (ω₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (v : W1p volume ω₂ 2) :
            EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [extendW1p0_apply, W1p0.gradient_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
      ω₂.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hω₂) (W1p.gradient (v : W1p volume ω₂ 2))
  have hgrad :
      (W1p.gradient ((E.extendW1p0 hω₂ v : W1p0 volume E.domain 2) : W1p volume E.domain 2) :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict (ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ 0 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hω₁) hgrad_dom
    filter_upwards [h1, ae_restrict_mem ω₁.isOpen.measurableSet] with x hx hx1
    have hx2 : x ∉ (ω₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Set.disjoint_left.mp hdisj hx1
    exact hx.trans (indicator_of_notMem hx2 _)
  have hcongr :
      (fun x ↦ matrixBilinearForm (E.coeff x)
          (W1p.gradient (W1p.restrictL hω₁
            ((E.extendW1p0 hω₂ v : W1p0 volume E.domain 2) : W1p volume E.domain 2)) x)
          (W1p.gradient (u : W1p volume ω₁ 2) x)) =ᵐ[
            volume.restrict (ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ 0 := by
    filter_upwards [W1p.gradient_restrictL_ae hω₁
        ((E.extendW1p0 hω₂ v : W1p0 volume E.domain 2) : W1p volume E.domain 2), hgrad]
      with x hxr hxg
    rw [hxr, hxg]
    simp
  rw [integral_congr_ae hcongr, integral_zero]

/-- Overlap bound for a family of open subdomains with pointwise multiplicity at most $M$:
$\sum_i \|f|_{\omega_i}\|_{L^2(\omega_i)}^2 \le M \|f\|_{L^2(\Omega)}^2$. -/
theorem sum_norm_restrictL2_sq_le_overlap {κ : Type*} [Fintype κ]
    (ω : κ → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hω : ∀ i, ω i ≤ E.domain)
    {M : ℕ}
    (hoverlap : ∀ x ∈ E.domSet,
      (Set.toFinite {i : κ | x ∈ (ω i : Set (EuclideanSpace ℝ (Fin (n + 1))))}).toFinset.card ≤ M)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ∑ i : κ, ‖E.restrictL2 (hω i) f‖ ^ 2 ≤ (M : ℝ) * ‖f‖ ^ 2 := by
  classical
  have hterm : ∀ i : κ, ‖E.restrictL2 (hω i) f‖ ^ 2 =
      ∫ x in E.domSet,
        (ω i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun y ↦ ((f : _ → ℝ) y) ^ 2) x := by
    intro i
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_indicator (ω i).isOpen.measurableSet,
      Measure.restrict_restrict (ω i).isOpen.measurableSet,
      inter_eq_left.mpr (SetLike.coe_subset_coe.mpr (hω i))]
    refine integral_congr_ae ?_
    filter_upwards [E.restrictL2_coeFn_ae (hω i) f] with x hx
    rw [hx]
    simp [sq]
  have hint_f : Integrable (fun x ↦ ((f : _ → ℝ) x) ^ 2) (volume.restrict E.domSet) :=
    (Lp.memLp f).integrable_sq
  have hint_i : ∀ i : κ, Integrable
      ((ω i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun y ↦ ((f : _ → ℝ) y) ^ 2))
      (volume.restrict E.domSet) := fun i ↦
    hint_f.indicator (ω i).isOpen.measurableSet
  have hrhs : (M : ℝ) * ‖f‖ ^ 2 =
      ∫ x in E.domSet, (M : ℝ) * ((f : _ → ℝ) x) ^ 2 := by
    rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_i i), hrhs]
  refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
    (hint_f.const_mul (M : ℝ)) ?_
  filter_upwards [ae_restrict_mem E.domain.isOpen.measurableSet] with x hx
  let s : Finset κ :=
    (Set.toFinite {i : κ | x ∈ (ω i : Set (EuclideanSpace ℝ (Fin (n + 1))))}).toFinset
  have hsum_ind :
      (∑ i : κ, (ω i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun y ↦ ((f : _ → ℝ) y) ^ 2) x) =
        (s.card : ℝ) * ((f : _ → ℝ) x) ^ 2 := by
    have hfilt : s = Finset.univ.filter (fun i : κ ↦
        x ∈ (ω i : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
      ext i; simp [s]
    simp only [Set.indicator]
    rw [hfilt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ind]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hoverlap x hx)) (sq_nonneg _)

/-- Overlap bound for the restricted energy norm over a family of open subdomains with pointwise
multiplicity at most $M$:
$\sum_i \|v|_{\omega_i}\|_{a_{\omega_i}}^2 \le M \|v\|_a^2$. -/
theorem sum_energyNorm_restrict_sq_le_overlap {κ : Type*} [Fintype κ]
    (ω : κ → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hω : ∀ i, ω i ≤ E.domain)
    {M : ℕ}
    (hoverlap : ∀ x ∈ E.domSet,
      (Set.toFinite {i : κ | x ∈ (ω i : Set (EuclideanSpace ℝ (Fin (n + 1))))}).toFinset.card ≤ M)
    (v : W1p volume E.domain 2) :
    ∑ i : κ, (E.restrict (ω i) (hω i)).energyNorm (W1p.restrictL (hω i) v) ^ 2 ≤
      (M : ℝ) * E.energyNorm v ^ 2 := by
  classical
  let q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient v x) (W1p.gradient v x)
  have hint_q : Integrable q (volume.restrict E.domSet) := by
    have h0 := integrable_energyIntegrand_jetField E.memLp_energyIntegrand v v
    simpa [q, jetField_apply] using h0
  have hterm : ∀ i : κ,
      (E.restrict (ω i) (hω i)).energyNorm (W1p.restrictL (hω i) v) ^ 2 =
        ∫ x in E.domSet, (ω i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q x := by
    intro i
    have hsq := (E.restrict (ω i) (hω i)).energyNorm_sq (W1p.restrictL (hω i) v)
    rw [hsq, E.restrict_energyForm_eq_setIntegral (hω i),
      integral_indicator (ω i).isOpen.measurableSet,
      Measure.restrict_restrict (ω i).isOpen.measurableSet,
      inter_eq_left.mpr (SetLike.coe_subset_coe.mpr (hω i))]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae (hω i) v] with x hx
    dsimp only [q]
    rw [hx]
  have hint_i : ∀ i : κ,
      Integrable ((ω i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q)
        (volume.restrict E.domSet) := fun i ↦
    hint_q.indicator (ω i).isOpen.measurableSet
  have hrhs : (M : ℝ) * E.energyNorm v ^ 2 = ∫ x in E.domSet, (M : ℝ) * q x := by
    rw [E.energyNorm_sq, E.energyForm_def, energyFormH1_zero_zero_eq_setIntegral,
      integral_const_mul]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_i i), hrhs]
  refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
    (hint_q.const_mul (M : ℝ)) ?_
  filter_upwards [ae_restrict_mem E.domain.isOpen.measurableSet] with x hx
  have hq_nonneg : 0 ≤ q x := by
    dsimp only [q]
    rw [matrixBilinearForm_self]
    exact E.elliptic.quadraticForm_nonneg hx (W1p.gradient v x)
  let s : Finset κ :=
    (Set.toFinite {i : κ | x ∈ (ω i : Set (EuclideanSpace ℝ (Fin (n + 1))))}).toFinset
  have hsum_ind :
      (∑ i : κ, (ω i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q x) =
        (s.card : ℝ) * q x := by
    have hfilt : s = Finset.univ.filter (fun i : κ ↦
        x ∈ (ω i : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
      ext i; simp [s]
    simp only [Set.indicator]
    rw [hfilt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ind]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hoverlap x hx)) hq_nonneg

end EllipticCoefficient

/-! ### Quotient trace space $X_\omega = \widetilde{V}_{h,\omega} / V_{h,\omega}$ -/

section TraceSpace

variable {n : ℕ} {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The local zero-trace subspace $V_{h,\omega} = \widetilde{V}_{h,\omega} \cap H^1_0(\omega)$
as a submodule of $H^1(\omega)$. -/
noncomputable def localZeroSpace (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    Submodule ℝ (W1p volume ω 2) :=
  Vtilde ⊓ (w1p0Submodule volume ω 2).toSubmodule

theorem localZeroSpace_def (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    localZeroSpace Vtilde = Vtilde ⊓ (w1p0Submodule volume ω 2).toSubmodule := by rfl

theorem localZeroSpace_le_right (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    localZeroSpace Vtilde ≤ (w1p0Submodule volume ω 2).toSubmodule :=
  inf_le_right

theorem localZeroSpace_le_left (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    localZeroSpace Vtilde ≤ Vtilde :=
  inf_le_left

theorem isClosed_localZeroSpace {Vtilde : Submodule ℝ (W1p volume ω 2)}
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2))) :
    IsClosed (localZeroSpace Vtilde : Set (W1p volume ω 2)) :=
  hclosed.inter (w1p0Submodule volume ω 2).isClosed

/-- The local zero-trace subspace $V_{h,\omega}$ viewed as a submodule of
$\widetilde{V}_{h,\omega}$. -/
noncomputable def localZeroIn (Vtilde : Submodule ℝ (W1p volume ω 2)) : Submodule ℝ Vtilde :=
  (w1p0Submodule volume ω 2).toSubmodule.comap Vtilde.subtype

theorem localZeroIn_def (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    localZeroIn Vtilde = (w1p0Submodule volume ω 2).toSubmodule.comap Vtilde.subtype := by rfl

@[simp] theorem mem_localZeroIn_iff {Vtilde : Submodule ℝ (W1p volume ω 2)} (v : Vtilde) :
    v ∈ localZeroIn Vtilde ↔ (v : W1p volume ω 2) ∈ localZeroSpace Vtilde := by
  constructor
  · intro hv; exact ⟨v.2, hv⟩
  · intro hv; exact hv.2

/-- The local zero-trace subspace $V_{h,\omega}$ is always closed inside $\widetilde{V}_{h,\omega}$
because $H^1_0(\omega)$ is closed in $H^1(\omega)$. -/
instance isClosed_localZeroIn (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    IsClosed (localZeroIn Vtilde : Set Vtilde) := by
  change IsClosed (((Subtype.val : Vtilde → W1p volume ω 2)) ⁻¹'
    ((w1p0Submodule volume ω 2 : Set (W1p volume ω 2))))
  exact (w1p0Submodule volume ω 2).isClosed.preimage continuous_subtype_val

/-- The quotient trace space $X_\omega = \widetilde{V}_{h,\omega} / V_{h,\omega}$, canonically
equipped with Mathlib's quotient `NormedAddCommGroup` and `NormedSpace ℝ` structure. -/
abbrev TraceSpace (ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (Vtilde : Submodule ℝ (W1p volume ω 2)) : Type :=
  Vtilde ⧸ localZeroIn Vtilde

private theorem surjective_mkQL_generic {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) : Function.Surjective S.mkQL := by
  intro w
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective S w
  exact ⟨v, Submodule.mkQL_apply S v⟩

private theorem norm_mkQL_eq_sInf_generic {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (v : E) :
    ‖S.mkQL v‖ = sInf {r : ℝ | ∃ u : E, S.mkQL u = S.mkQL v ∧ r = ‖u‖} := by
  let T : Set ℝ := {r : ℝ | ∃ u : E, S.mkQL u = S.mkQL v ∧ r = ‖u‖}
  have hne : T.Nonempty := ⟨‖v‖, v, rfl, rfl⟩
  have hbdd : BddBelow T := ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [← hu, Submodule.mkQL_apply]
    exact Submodule.Quotient.norm_mk_le S u
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hlt⟩ := Submodule.Quotient.norm_mk_lt (S := S) (S.mkQL v) hε
    have hu' : S.mkQL u = S.mkQL v := by rw [Submodule.mkQL_apply]; exact hu
    exact (csInf_le hbdd ⟨u, hu', rfl⟩).trans hlt.le

private theorem liftQL_mkQL_apply_generic {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (f : StrongDual ℝ E) (h : S ≤ f.ker) (v : E) :
    S.liftQL f h (S.mkQL v) = f v := by
  rw [Submodule.mkQL_apply, Submodule.liftQL_apply]
  exact Submodule.liftQ_apply S f.toLinearMap v

/-- The continuous linear trace quotient map
$\mathrm{tr}_\Sigma : \widetilde{V}_{h,\omega} \to X_\omega$. -/
noncomputable def traceMap (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    Vtilde →L[ℝ] TraceSpace ω Vtilde :=
  (localZeroIn Vtilde).mkQL

theorem traceMap_def (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    traceMap Vtilde = (localZeroIn Vtilde).mkQL := by rfl

@[simp] theorem traceMap_apply (Vtilde : Submodule ℝ (W1p volume ω 2)) (v : Vtilde) :
    traceMap Vtilde v = Submodule.Quotient.mk v :=
  Submodule.mkQL_apply (localZeroIn Vtilde) v

theorem traceMap_surjective (Vtilde : Submodule ℝ (W1p volume ω 2)) :
    Function.Surjective (traceMap Vtilde) :=
  surjective_mkQL_generic (localZeroIn Vtilde)

theorem traceMap_eq_zero_iff (Vtilde : Submodule ℝ (W1p volume ω 2)) (v : Vtilde) :
    traceMap Vtilde v = 0 ↔ (v : W1p volume ω 2) ∈ localZeroSpace Vtilde := by
  rw [traceMap_apply, Submodule.Quotient.mk_eq_zero, mem_localZeroIn_iff]

/-- Continuity of the trace operator (Eq. `trace-norm-continuity`):
$\|\mathrm{tr}_\Sigma v\|_{X_\omega} \le \|v\|_{H^1(\omega)}$ for all
$v \in \widetilde{V}_{h,\omega}$. -/
theorem norm_traceMap_le (Vtilde : Submodule ℝ (W1p volume ω 2)) (v : Vtilde) :
    ‖traceMap Vtilde v‖ ≤ ‖(v : W1p volume ω 2)‖ := by
  rw [traceMap_apply, Submodule.norm_coe]
  exact Submodule.Quotient.norm_mk_le (localZeroIn Vtilde) v

/-- Infimum characterization of the quotient trace norm:
$\|\mathrm{tr}_\Sigma v\|_{X_\omega} = \inf \{\|u\|_{H^1(\omega)} : u \in \widetilde{V}_{h,\omega},
\mathrm{tr}_\Sigma u = \mathrm{tr}_\Sigma v\}$. -/
theorem norm_traceMap_eq_sInf (Vtilde : Submodule ℝ (W1p volume ω 2)) (v : Vtilde) :
    ‖traceMap Vtilde v‖ =
      sInf {r : ℝ | ∃ u : Vtilde, traceMap Vtilde u = traceMap Vtilde v ∧
        r = ‖(u : W1p volume ω 2)‖} := by
  have h := norm_mkQL_eq_sInf_generic (localZeroIn Vtilde) v
  refine h.trans (congrArg sInf ?_)
  ext r
  simp only [mem_ofPred_eq, Submodule.norm_coe, traceMap_def]

end TraceSpace

/-! ### Local Galerkin solution operator and conormal derivative functional -/

namespace EllipticCoefficient

variable {n : ℕ} (E : EllipticCoefficient n)

/-- The local Galerkin solution operator
$\mathcal{A}_{h,\omega}^{-1} : L^2(\omega) \to V_{h,\omega}$ on a closed subspace
$\widetilde{V}_{h,\omega} \subseteq H^1(\omega)$. -/
noncomputable def localSolOp {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    localZeroSpace Vtilde :=
  (E.restrict ω hω).galerkinSolOp (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
    (isClosed_localZeroSpace hclosed) g

theorem localSolOp_def {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.localSolOp hω Vtilde hclosed g =
      (E.restrict ω hω).galerkinSolOp (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
        (isClosed_localZeroSpace hclosed) g := by rfl

/-- The local Galerkin solution viewed as an element of $H^1_0(\omega)$. -/
noncomputable def localSolW1p0 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    W1p0 volume ω 2 :=
  ⟨(E.localSolOp hω Vtilde hclosed g).1,
    localZeroSpace_le_right Vtilde (E.localSolOp hω Vtilde hclosed g).2⟩

@[simp] theorem coe_localSolW1p0 {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (E.localSolW1p0 hω Vtilde hclosed g : W1p volume ω 2) =
      (E.localSolOp hω Vtilde hclosed g).1 := by rfl

theorem energyForm_localSolOp_eq {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {v : W1p volume ω 2} (hv : v ∈ localZeroSpace Vtilde) :
    (E.restrict ω hω).energyForm (E.localSolOp hω Vtilde hclosed g).1 v =
      ⟪g, W1p.value v⟫_ℝ :=
  (E.restrict ω hω).energyForm_galerkinSolOp_eq (localZeroSpace Vtilde)
    (localZeroSpace_le_right Vtilde) (isClosed_localZeroSpace hclosed) g hv

theorem localSolOp_add {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.localSolOp hω Vtilde hclosed (g₁ + g₂) =
      E.localSolOp hω Vtilde hclosed g₁ + E.localSolOp hω Vtilde hclosed g₂ :=
  (E.restrict ω hω).galerkinSolOp_add (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
    (isClosed_localZeroSpace hclosed) g₁ g₂

theorem localSolOp_smul {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (c : ℝ) (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.localSolOp hω Vtilde hclosed (c • g) = c • E.localSolOp hω Vtilde hclosed g :=
  (E.restrict ω hω).galerkinSolOp_smul (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
    (isClosed_localZeroSpace hclosed) c g

@[simp] theorem localSolOp_zero {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2))) :
    E.localSolOp hω Vtilde hclosed 0 = 0 :=
  (E.restrict ω hω).galerkinSolOp_zero (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
    (isClosed_localZeroSpace hclosed)

theorem localSolOp_sum {κ : Type*} {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (s : Finset κ) (g : κ → Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.localSolOp hω Vtilde hclosed (∑ i ∈ s, g i) =
      ∑ i ∈ s, E.localSolOp hω Vtilde hclosed (g i) :=
  (E.restrict ω hω).galerkinSolOp_sum (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
    (isClosed_localZeroSpace hclosed) s g

/-- Helper constructing the continuous residual functional on a submodule `Vtilde ⊆ H¹(ω)`
directly from `W1p.valueL` and `energyFormH1L`. -/
private noncomputable def residualCLMOn (E' : EllipticCoefficient n)
    (Vtilde : Submodule ℝ (W1p volume E'.domain 2))
    (u : W1p volume E'.domain 2)
    (g : Lp ℝ 2 (volume.restrict E'.domSet)) :
    StrongDual ℝ Vtilde :=
  let aL : StrongDual ℝ (W1p volume E'.domain 2) :=
    energyFormH1L E'.memLp_energyIntegrand u
  let gL : StrongDual ℝ (W1p volume E'.domain 2) :=
    (innerSL ℝ g).comp W1p.valueL
  (aL - gL).comp Vtilde.subtypeL

private theorem residualCLMOn_apply (E' : EllipticCoefficient n)
    (Vtilde : Submodule ℝ (W1p volume E'.domain 2))
    (u : W1p volume E'.domain 2)
    (g : Lp ℝ 2 (volume.restrict E'.domSet)) (v : Vtilde) :
    residualCLMOn E' Vtilde u g v = E'.energyForm u v.1 - ⟪g, W1p.value v.1⟫_ℝ := by
  simp only [residualCLMOn, ContinuousLinearMap.comp_apply, sub_apply,
    Submodule.coe_subtypeL, Submodule.subtype_apply, energyFormH1L_apply, innerSL_apply_apply,
    W1p.valueL_apply, E'.energyForm_def]

private theorem localZeroIn_le_ker_residualCLMOn (E' : EllipticCoefficient n)
    (Vtilde : Submodule ℝ (W1p volume E'.domain 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume E'.domain 2)))
    (g : Lp ℝ 2 (volume.restrict E'.domSet)) :
    localZeroIn Vtilde ≤
      (residualCLMOn E' Vtilde
        (E'.galerkinSolOp (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
          (isClosed_localZeroSpace hclosed) g).1 g).ker := by
  intro v hv
  rw [LinearMap.mem_ker]
  change residualCLMOn E' Vtilde _ g v = 0
  rw [residualCLMOn_apply,
    E'.energyForm_galerkinSolOp_eq (localZeroSpace Vtilde) (localZeroSpace_le_right Vtilde)
      (isClosed_localZeroSpace hclosed) g ((mem_localZeroIn_iff v).mp hv), sub_self]

/-- The conormal derivative functional $\gamma_{\bar\psi_g} \in X_\omega'$
(Eq. `Def-Conormal-Der`), defined on $X_\omega = \widetilde{V}_{h,\omega} / V_{h,\omega}$ by
$\langle \gamma_{\bar\psi_g}, \mathrm{tr}_\Sigma v \rangle = a_\omega(\bar\psi_g, v) -
(g, v)_{L^2(\omega)}$. -/
noncomputable def conormalFunctional {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    StrongDual ℝ (TraceSpace ω Vtilde) :=
  let E' := E.restrict ω hω
  (localZeroIn Vtilde).liftQL
    (residualCLMOn E' Vtilde (E.localSolOp hω Vtilde hclosed g).1 g)
    (localZeroIn_le_ker_residualCLMOn E' Vtilde hclosed g)

/-- Evaluation of the conormal derivative functional on a trace element
(Eq. `Def-Conormal-Der`):
$\langle \gamma_{\bar\psi_g}, \mathrm{tr}_\Sigma v \rangle = a_\omega(\bar\psi_g, v) -
(g, v)_{L^2(\omega)}$. -/
theorem conormalFunctional_apply_traceMap {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (v : Vtilde) :
    E.conormalFunctional hω Vtilde hclosed g (traceMap Vtilde v) =
      (E.restrict ω hω).energyForm (E.localSolOp hω Vtilde hclosed g).1 v.1 -
        ⟪g, W1p.value v.1⟫_ℝ :=
  (liftQL_mkQL_apply_generic (localZeroIn Vtilde)
    (residualCLMOn (E.restrict ω hω) Vtilde (E.localSolOp hω Vtilde hclosed g).1 g)
    (localZeroIn_le_ker_residualCLMOn (E.restrict ω hω) Vtilde hclosed g) v).trans
    (residualCLMOn_apply (E.restrict ω hω) Vtilde (E.localSolOp hω Vtilde hclosed g).1 g v)

/-- Dual-norm bound $|\langle \gamma_{\bar\psi_g}, w \rangle| \le
\|\gamma_{\bar\psi_g}\|_{X_\omega'} \|w\|_{X_\omega}$. -/
theorem abs_conormalFunctional_apply_le {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TraceSpace ω Vtilde) :
    |E.conormalFunctional hω Vtilde hclosed g w| ≤
      ‖E.conormalFunctional hω Vtilde hclosed g‖ * ‖w‖ := by
  simpa only [Real.norm_eq_abs] using
    ContinuousLinearMap.le_opNorm (E.conormalFunctional hω Vtilde hclosed g) w

/-- Generic dual-norm supremum formula for any bounded linear functional on a nontrivial normed
space. -/
private theorem strongDual_norm_eq_sSup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] (γ : StrongDual ℝ X) :
    ‖γ‖ = sSup {r : ℝ | ∃ w : X, w ≠ 0 ∧ r = γ w / ‖w‖} := by
  let S : Set ℝ := {r : ℝ | ∃ w : X, w ≠ 0 ∧ r = γ w / ‖w‖}
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : X)
    exact ⟨γ w / ‖w‖, w, hw, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨‖γ‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine (div_le_iff₀ hwpos).mpr ?_
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using γ.le_opNorm w)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound γ ?_ fun w ↦ ?_
    · obtain ⟨w₀, hw₀⟩ := exists_ne (0 : X)
      have hwpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
      by_cases hγ : 0 ≤ γ w₀
      · exact (div_nonneg hγ hwpos.le).trans (le_csSup hbdd ⟨w₀, hw₀, rfl⟩)
      · have hneg : 0 ≤ γ (-w₀) := by rw [map_neg]; linarith
        have hmem : γ (-w₀) / ‖-w₀‖ ∈ S := ⟨-w₀, neg_ne_zero.mpr hw₀, rfl⟩
        exact (div_nonneg hneg (norm_nonneg _)).trans (le_csSup hbdd hmem)
    · by_cases hw : w = 0
      · simp [hw]
      · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have hmem : γ (-w) / ‖-w‖ ∈ S := ⟨-w, neg_ne_zero.mpr hw, rfl⟩
          have hle := le_csSup hbdd hmem
          rw [map_neg, norm_neg, neg_div] at hle
          have hmul := (le_div_iff₀ hwpos).mp (neg_le.mp hle)
          linarith
        · have hmem : γ w / ‖w‖ ∈ S := ⟨w, hw, rfl⟩
          exact (div_le_iff₀ hwpos).mp (le_csSup hbdd hmem)
  · refine csSup_le hne ?_
    rintro _ ⟨w, hw, rfl⟩
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    exact (div_le_iff₀ hwpos).mpr
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using γ.le_opNorm w))

/-- Dual-norm supremum characterization (Eq. `ConormalDer-Norm-definition`):
$\|\gamma_{\bar\psi_g}\|_{X_\omega'} = \sup_{w \in X_\omega \setminus \{0\}}
\frac{\langle \gamma_{\bar\psi_g}, w \rangle}{\|w\|_{X_\omega}}$ when $X_\omega$ is nontrivial. -/
theorem norm_conormalFunctional_eq_sSup {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    [Nontrivial (TraceSpace ω Vtilde)]
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ‖E.conormalFunctional hω Vtilde hclosed g‖ =
      sSup {r : ℝ | ∃ w : TraceSpace ω Vtilde, w ≠ 0 ∧
        r = E.conormalFunctional hω Vtilde hclosed g w / ‖w‖} :=
  strongDual_norm_eq_sSup (E.conormalFunctional hω Vtilde hclosed g)

private theorem clm_add_eq_of_surjective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : X →L[ℝ] Y) (hq : Function.Surjective q)
    {φ φ₁ φ₂ : StrongDual ℝ Y} (h : ∀ x : X, φ (q x) = φ₁ (q x) + φ₂ (q x)) : φ = φ₁ + φ₂ := by
  ext y
  obtain ⟨x, rfl⟩ := hq y
  exact (h x).trans (add_apply φ₁ φ₂ (q x)).symm

private theorem clm_smul_eq_of_surjective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : X →L[ℝ] Y) (hq : Function.Surjective q)
    (c : ℝ) {φ ψ : StrongDual ℝ Y} (h : ∀ x : X, φ (q x) = c * ψ (q x)) : φ = c • ψ := by
  ext y
  obtain ⟨x, rfl⟩ := hq y
  exact (h x).trans (by rw [smul_apply, smul_eq_mul])

private theorem clm_zero_eq_of_surjective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : X →L[ℝ] Y) (hq : Function.Surjective q)
    {φ : StrongDual ℝ Y} (h : ∀ x : X, φ (q x) = 0) : φ = 0 := by
  ext y
  obtain ⟨x, rfl⟩ := hq y
  exact (h x).trans (zero_apply (q x)).symm

private theorem conormalFunctional_add_aux (E' : EllipticCoefficient n)
    (W : Submodule ℝ (W1p volume E'.domain 2))
    (hW : W ≤ W1p0 volume E'.domain 2) (hclosed : IsClosed (W : Set (W1p volume E'.domain 2)))
    (g₁ g₂ : Lp ℝ 2 (volume.restrict E'.domSet)) (v : W1p volume E'.domain 2) :
    E'.energyForm (E'.galerkinSolOp W hW hclosed (g₁ + g₂)).1 v - ⟪g₁ + g₂, W1p.value v⟫_ℝ =
      (E'.energyForm (E'.galerkinSolOp W hW hclosed g₁).1 v - ⟪g₁, W1p.value v⟫_ℝ) +
      (E'.energyForm (E'.galerkinSolOp W hW hclosed g₂).1 v - ⟪g₂, W1p.value v⟫_ℝ) := by
  have hsol : (E'.galerkinSolOp W hW hclosed (g₁ + g₂)).1 =
      (E'.galerkinSolOp W hW hclosed g₁).1 + (E'.galerkinSolOp W hW hclosed g₂).1 :=
    congrArg Subtype.val (E'.galerkinSolOp_add W hW hclosed g₁ g₂)
  rw [hsol, E'.energyForm_add_left, inner_add_left]
  ring

private theorem conormalFunctional_smul_aux (E' : EllipticCoefficient n)
    (W : Submodule ℝ (W1p volume E'.domain 2))
    (hW : W ≤ W1p0 volume E'.domain 2) (hclosed : IsClosed (W : Set (W1p volume E'.domain 2)))
    (c : ℝ) (g : Lp ℝ 2 (volume.restrict E'.domSet)) (v : W1p volume E'.domain 2) :
    E'.energyForm (E'.galerkinSolOp W hW hclosed (c • g)).1 v - ⟪c • g, W1p.value v⟫_ℝ =
      c * (E'.energyForm (E'.galerkinSolOp W hW hclosed g).1 v - ⟪g, W1p.value v⟫_ℝ) := by
  have hsol : (E'.galerkinSolOp W hW hclosed (c • g)).1 =
      c • (E'.galerkinSolOp W hW hclosed g).1 :=
    congrArg Subtype.val (E'.galerkinSolOp_smul W hW hclosed c g)
  rw [hsol, E'.energyForm_smul_left, real_inner_smul_left]
  ring

private theorem conormalFunctional_zero_aux (E' : EllipticCoefficient n)
    (W : Submodule ℝ (W1p volume E'.domain 2))
    (hW : W ≤ W1p0 volume E'.domain 2) (hclosed : IsClosed (W : Set (W1p volume E'.domain 2)))
    (v : W1p volume E'.domain 2) :
    E'.energyForm (E'.galerkinSolOp W hW hclosed 0).1 v - ⟪(0 : Lp ℝ 2 _), W1p.value v⟫_ℝ = 0 := by
  have h0 : (E'.galerkinSolOp W hW hclosed 0).1 = 0 :=
    congrArg Subtype.val (E'.galerkinSolOp_zero W hW hclosed)
  rw [h0, E'.energyForm_zero_left, inner_zero_left, sub_self]

theorem conormalFunctional_add {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.conormalFunctional hω Vtilde hclosed (g₁ + g₂) =
      E.conormalFunctional hω Vtilde hclosed g₁ +
        E.conormalFunctional hω Vtilde hclosed g₂ := by
  refine clm_add_eq_of_surjective (traceMap Vtilde) (traceMap_surjective Vtilde) fun v ↦ ?_
  have h1 := E.conormalFunctional_apply_traceMap hω Vtilde hclosed (g₁ + g₂) v
  have h2 := E.conormalFunctional_apply_traceMap hω Vtilde hclosed g₁ v
  have h3 := E.conormalFunctional_apply_traceMap hω Vtilde hclosed g₂ v
  exact h1.trans ((conormalFunctional_add_aux (E.restrict ω hω) (localZeroSpace Vtilde)
    (localZeroSpace_le_right Vtilde) (isClosed_localZeroSpace hclosed) g₁ g₂ v.1).trans
    (congrArg₂ (· + ·) h2.symm h3.symm))

theorem conormalFunctional_smul {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (c : ℝ) (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.conormalFunctional hω Vtilde hclosed (c • g) =
      c • E.conormalFunctional hω Vtilde hclosed g := by
  refine clm_smul_eq_of_surjective (traceMap Vtilde) (traceMap_surjective Vtilde) c fun v ↦ ?_
  have h1 := E.conormalFunctional_apply_traceMap hω Vtilde hclosed (c • g) v
  have h2 := E.conormalFunctional_apply_traceMap hω Vtilde hclosed g v
  exact h1.trans ((conormalFunctional_smul_aux (E.restrict ω hω) (localZeroSpace Vtilde)
    (localZeroSpace_le_right Vtilde) (isClosed_localZeroSpace hclosed) c g v.1).trans
    (congrArg (c * ·) h2.symm))

@[simp] theorem conormalFunctional_zero {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2))) :
    E.conormalFunctional hω Vtilde hclosed 0 = 0 := by
  refine clm_zero_eq_of_surjective (traceMap Vtilde) (traceMap_surjective Vtilde) fun v ↦ ?_
  exact (E.conormalFunctional_apply_traceMap hω Vtilde hclosed 0 v).trans
    (conormalFunctional_zero_aux (E.restrict ω hω) (localZeroSpace Vtilde)
      (localZeroSpace_le_right Vtilde) (isClosed_localZeroSpace hclosed) v.1)

private theorem map_finset_sum_of_add_zero {α β κ : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (F : α → β) (hzero : F 0 = 0) (hadd : ∀ x y, F (x + y) = F x + F y)
    (s : Finset κ) (g : κ → α) :
    F (∑ i ∈ s, g i) = ∑ i ∈ s, F (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hzero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]

theorem conormalFunctional_sum {κ : Type*} {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (Vtilde : Submodule ℝ (W1p volume ω 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))
    (s : Finset κ) (g : κ → Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.conormalFunctional hω Vtilde hclosed (∑ i ∈ s, g i) =
      ∑ i ∈ s, E.conormalFunctional hω Vtilde hclosed (g i) :=
  map_finset_sum_of_add_zero (E.conormalFunctional hω Vtilde hclosed)
    (E.conormalFunctional_zero hω Vtilde hclosed)
    (E.conormalFunctional_add hω Vtilde hclosed) s g

end EllipticCoefficient

end Papers.arxiv_2407_18671
