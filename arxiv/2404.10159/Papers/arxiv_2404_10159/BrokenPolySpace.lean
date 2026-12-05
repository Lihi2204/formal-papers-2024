module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.PeriodicDGMesh
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Broken Polynomial Spaces, Periodic Traces, and Interface Jumps

Formalizes the DG broken finite element spaces $V^{h,k}$ of `\eqref{eq:poly_space}`,
cube-to-torus measure preservation and cellwise integral splitting, cellwise polynomial
differentiation, periodic inside/outside facet traces (`⁻`/`⁺`) with directional limits matching
`\eqref{eq:u^h_pbc}`, and facet average/jump operators `\eqref{eq:avg_jmp}`. Partner-involution
bilinear identities and continuous gluing live in `BrokenPolyGluing`.

## Main declarations

- `measurePreserving_toUnitAddTorus_unitCubeOpen`, `sum_setIntegral_cellOpen_eq_unitCubeOpen`,
  `sum_setIntegral_cellOpen_comp_toUnitAddTorus`.
- `BrokenPoly`, `brokenL2Inner`, `evalBroken`, `evalBroken_mem_brokenPolySubmodule`,
  `evalBroken_memLp_unitCubeOpen`, `inner_eq_setIntegral_evalBroken`, `partialDerivBroken`.
- `traceMinus`, `tracePlus`, `facetAvg`, `facetJump`, `openFacet_partner_mapsTo`,
  `tendsto_evalBroken_sub_normal_eq_traceMinus`, `tendsto_evalBroken_add_normal_eq_tracePlus`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Torus Measure Pushforward and Cellwise Integral Decomposition -/

section MeasurePartition

private lemma volume_inner_hyperplane_eq_zero {n : E3} (hn : n ≠ 0) (c : ℝ) :
    volume {x : E3 | ⟪x, n⟫ = c} = 0 := by
  let S : AffineSubspace ℝ E3 := AffineSubspace.mk' ((c / ‖n‖ ^ 2) • n) (ℝ ∙ n)ᗮ
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : (c / ‖n‖ ^ 2) • n + n ∈ (S : Set E3) := by rw [htop]; trivial
    rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hmem
    have hadd : (c / ‖n‖ ^ 2) • n + n -ᵥ (c / ‖n‖ ^ 2) • n = n := by simp [vsub_eq_sub]
    rw [hadd, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hmem
    exact hn (norm_eq_zero.mp (sq_eq_zero_iff.mp hmem))
  have h_eq : {x : E3 | ⟪x, n⟫ = c} = (S : Set E3) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, S, AffineSubspace.mem_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_left, vsub_eq_sub, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, sub_eq_zero]
    have hnorm : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    constructor
    · intro hx; rw [hx]; field_simp [hnorm]
    · intro hx; rw [hx]; field_simp [hnorm]
  rw [h_eq]
  exact MeasureTheory.Measure.addHaar_affineSubspace volume S hS_ne_top

/-- `toUnitAddTorus` pushes `volume.restrict unitCubeOpen` on `E3` forward to Haar `volume`
on `T3`. -/
theorem measurePreserving_toUnitAddTorus_unitCubeOpen :
    MeasurePreserving (toUnitAddTorus (d := 3))
      ((volume : Measure E3).restrict unitCubeOpen) (volume : Measure T3) := by
  let S_oo : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
  let S_oc : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) (0 + 1)
  have hS_oo_eq : unitCubeOpen = @WithLp.ofLp 2 (Fin 3 → ℝ) ⁻¹' S_oo := by
    ext x; simp [S_oo, mem_unitCubeOpen_iff]
  have hae_oo_oc : S_oo =ᵐ[volume] S_oc := by
    have hsub1 : S_oo \ S_oc = ∅ := by
      rw [Set.sdiff_eq_empty]
      intro y hy i _
      exact ⟨(hy i trivial).1, (hy i trivial).2.le.trans (by norm_num)⟩
    have hsub2 : S_oc \ S_oo ⊆ ⋃ i : Fin 3, {y : Fin 3 → ℝ | y i = 1} := by
      intro y hy
      simp only [S_oc, S_oo, zero_add, Set.mem_sdiff, Set.mem_pi, Set.mem_univ,
        true_implies, Set.mem_Ioc, Set.mem_Ioo, not_forall, not_and, not_lt] at hy
      obtain ⟨hyoc, i, hi⟩ := hy
      exact Set.mem_iUnion.mpr ⟨i, le_antisymm (hyoc i).2 (hi (hyoc i).1)⟩
    have hnull2 : volume (S_oc \ S_oo) = 0 := by
      refine measure_mono_null hsub2 (measure_iUnion_null fun i ↦ ?_)
      have hpre' : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' {y : Fin 3 → ℝ | y i = 1} =
          {x : E3 | ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = 1} := by
        ext x; simp [EuclideanSpace.inner_single_right]
      have hmeas : MeasurableSet {y : Fin 3 → ℝ | y i = 1} :=
        isClosed_eq (continuous_apply i) continuous_const |>.measurableSet
      rw [← (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage hmeas.nullMeasurableSet,
        hpre']
      exact volume_inner_hyperplane_eq_zero (by simp) 1
    exact MeasureTheory.ae_eq_set.mpr ⟨by simp [hsub1], hnull2⟩
  have hmp_ofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ))
      ((volume : Measure E3).restrict unitCubeOpen)
      ((volume : Measure (Fin 3 → ℝ)).restrict S_oc) := by
    rw [hS_oo_eq]
    have hmp := (PiLp.volume_preserving_ofLp (ι := Fin 3)).restrict_preimage
      (s := S_oo) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    rwa [Measure.restrict_congr_set hae_oo_oc] at hmp
  have hpi : (volume : Measure (Fin 3 → ℝ)).restrict S_oc =
      Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (0 + 1)) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hmp_pi : MeasurePreserving (fun y : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ (y i : UnitAddCircle))
      ((volume : Measure (Fin 3 → ℝ)).restrict S_oc) (volume : Measure T3) := by
    rw [hpi]
    exact measurePreserving_pi _ _ fun _ ↦ UnitAddCircle.measurePreserving_mk 0
  have hcomp : toUnitAddTorus (d := 3) =
      (fun y : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ (y i : UnitAddCircle)) ∘
        (@WithLp.ofLp 2 (Fin 3 → ℝ)) := by
    ext x i
    rw [Function.comp_apply, MeasureTheory.toUnitAddTorus_apply]
  rw [hcomp]
  exact hmp_pi.comp hmp_ofLp

namespace PeriodicPolyhedralPartition

variable (T : PeriodicPolyhedralPartition)

/-- Membership in `T.cellOpen K` in terms of half-space inner products. -/
theorem mem_cellOpen_iff {K : T.Cell} {x : E3} :
    x ∈ T.cellOpen K ↔ ∀ j : T.facetIdx K, ⟪x, T.normal K j⟫ < T.threshold K j := by
  rw [PeriodicPolyhedralPartition.cellOpen_def, TauCeti.mem_openPolyhedron_iff]

/-- Membership in `T.cellClosed K` in terms of closed half-space inner products. -/
theorem mem_cellClosed_iff {K : T.Cell} {x : E3} :
    x ∈ T.cellClosed K ↔ ∀ j : T.facetIdx K, ⟪x, T.normal K j⟫ ≤ T.threshold K j := by
  rw [PeriodicPolyhedralPartition.cellClosed_def, TauCeti.mem_closedPolyhedron_iff]

/-- Every open cell `T.cellOpen K` is nonempty. -/
theorem cellOpen_nonempty' (K : T.Cell) : (T.cellOpen K).Nonempty := by
  rw [PeriodicPolyhedralPartition.cellOpen_def]
  exact T.cellOpen_nonempty K

/-- Every open cell `T.cellOpen K` is contained in `unitCubeOpen`. -/
theorem cellOpen_subset' (K : T.Cell) : T.cellOpen K ⊆ unitCubeOpen := by
  rw [PeriodicPolyhedralPartition.cellOpen_def]
  exact T.cellOpen_subset K

/-- Pairwise disjointness of `T.cellOpen K` across cells. -/
theorem pairwise_disjoint_cellOpen : Pairwise (Function.onFun Disjoint T.cellOpen) := by
  intro K₁ K₂ hne
  change Disjoint (T.cellOpen K₁) (T.cellOpen K₂)
  rw [PeriodicPolyhedralPartition.cellOpen_def, PeriodicPolyhedralPartition.cellOpen_def]
  exact T.pairwise_disjoint hne

/-- Closed cells cover `unitCubeClosed`. -/
theorem cover_cellClosed : unitCubeClosed = ⋃ K : T.Cell, T.cellClosed K := by
  simp_rw [PeriodicPolyhedralPartition.cellClosed_def]
  exact T.cover_closed

/-- Every open facet `T.openFacet K i` is nonempty. -/
theorem openFacet_nonempty' (K : T.Cell) (i : T.facetIdx K) : (T.openFacet K i).Nonempty := by
  rw [PeriodicPolyhedralPartition.openFacet_def]
  exact T.openFacet_nonempty K i

/-- Partner translation maps `T.facet K i` into its partner facet. -/
theorem facet_partner_mapsTo' (K : T.Cell) (i : T.facetIdx K) :
    MapsTo (fun x ↦ x + intShiftE3 (T.shift K i)) (T.facet K i)
      (T.facet (T.partner K i).1 (T.partner K i).2) := by
  rw [PeriodicPolyhedralPartition.facet_def, PeriodicPolyhedralPartition.facet_def]
  exact T.facet_partner_mapsTo K i

/-- The boundary `cellClosed K \ cellOpen K` of each polyhedral cell has Lebesgue measure zero. -/
theorem volume_cellClosed_sdiff_cellOpen (K : T.Cell) :
    volume (T.cellClosed K \ T.cellOpen K) = 0 := by
  have hsub : T.cellClosed K \ T.cellOpen K ⊆
      ⋃ i : T.facetIdx K, {x : E3 | ⟪x, T.normal K i⟫ = T.threshold K i} := by
    intro x ⟨hc, ho⟩
    rw [T.mem_cellClosed_iff] at hc
    rw [T.mem_cellOpen_iff, not_forall] at ho
    obtain ⟨i, hi⟩ := ho
    exact Set.mem_iUnion.mpr ⟨i, le_antisymm (hc i) (not_lt.mp hi)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact volume_inner_hyperplane_eq_zero (fun h0 ↦ by simpa [h0] using T.normal_unit K i) _

/-- The open cells `T.cellOpen K` cover `unitCubeOpen` up to a Lebesgue null set. -/
theorem volume_unitCubeOpen_sdiff_iUnion_cellOpen :
    volume (unitCubeOpen \ ⋃ K : T.Cell, T.cellOpen K) = 0 := by
  have hsub : unitCubeOpen \ ⋃ K : T.Cell, T.cellOpen K ⊆
      ⋃ K : T.Cell, (T.cellClosed K \ T.cellOpen K) := by
    intro x ⟨hxU, hxnot⟩
    have hxC : x ∈ unitCubeClosed := unitCubeOpen_subset_unitCubeClosed hxU
    rw [T.cover_cellClosed, Set.mem_iUnion] at hxC
    obtain ⟨K, hKC⟩ := hxC
    exact Set.mem_iUnion.mpr ⟨K, hKC, fun hxO ↦ hxnot (Set.mem_iUnion.mpr ⟨K, hxO⟩)⟩
  exact measure_mono_null hsub (measure_iUnion_null fun K ↦ T.volume_cellClosed_sdiff_cellOpen K)

/-- Sum of cell integrals equals the integral over `unitCubeOpen`. -/
theorem sum_setIntegral_cellOpen_eq_unitCubeOpen {g : E3 → ℝ}
    (hg : IntegrableOn g unitCubeOpen volume) :
    ∑ K : T.Cell, ∫ x in T.cellOpen K, g x = ∫ x in unitCubeOpen, g x := by
  have h_sum := MeasureTheory.integral_biUnion_finset Finset.univ
    (fun K _ ↦ T.measurableSet_cellOpen K)
    (fun K₁ _ K₂ _ hne ↦ T.pairwise_disjoint_cellOpen hne)
    (fun K _ ↦ hg.mono_set (T.cellOpen_subset' K))
  have h_union_eq : (⋃ K ∈ (Finset.univ : Finset T.Cell), T.cellOpen K) =
      ⋃ K : T.Cell, T.cellOpen K := by simp
  rw [h_union_eq] at h_sum
  have hae_set : (⋃ K : T.Cell, T.cellOpen K) =ᵐ[volume] unitCubeOpen := by
    have hsub : (⋃ K : T.Cell, T.cellOpen K) \ unitCubeOpen = ∅ := by
      rw [Set.sdiff_eq_empty]
      exact Set.iUnion_subset T.cellOpen_subset'
    exact MeasureTheory.ae_eq_set.mpr
      ⟨by simp [hsub], T.volume_unitCubeOpen_sdiff_iUnion_cellOpen⟩
  rw [← h_sum, MeasureTheory.setIntegral_congr_set hae_set]

/-- Sum of cell integrals of a periodic lift `f ∘ toUnitAddTorus` equals `∫ y : T3, f y`. -/
theorem sum_setIntegral_cellOpen_comp_toUnitAddTorus {f : T3 → ℝ} (hf : Integrable f volume) :
    ∑ K : T.Cell, ∫ x in T.cellOpen K, f (toUnitAddTorus x) = ∫ y : T3, f y := by
  have hg : IntegrableOn (fun x : E3 ↦ f (toUnitAddTorus x)) unitCubeOpen volume := by
    rw [IntegrableOn]
    exact (measurePreserving_toUnitAddTorus_unitCubeOpen.integrable_comp
      hf.aestronglyMeasurable).mpr hf
  rw [T.sum_setIntegral_cellOpen_eq_unitCubeOpen hg]
  have hmap := measurePreserving_toUnitAddTorus_unitCubeOpen.map_eq
  change ∫ x, f (toUnitAddTorus x) ∂((volume : Measure E3).restrict unitCubeOpen) = ∫ y : T3, f y
  rw [← hmap, integral_map]
  · exact MeasureTheory.continuous_toUnitAddTorus.measurable.aemeasurable
  · rw [hmap]; exact hf.aestronglyMeasurable

end PeriodicPolyhedralPartition

end MeasurePartition

/-! ### Section 2: Broken Polynomial Space $\mathbf{V}^{h,k}$ and $L^2$ Inner Product -/

section BrokenPolyDef

/-- Element of the discontinuous piecewise polynomial space $V^{h,k}$ on `T`: a polynomial
`cellPoly K ∈ localPolySpace kind k` on each polyhedral cell `K : T.Cell`. -/
@[ext]
structure BrokenPoly (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (k : ℕ) where
  /-- Polynomial restriction on each mesh cell $K \in \mathcal{T}^h$. -/
  cellPoly : T.Cell → localPolySpace kind k

variable {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {k : ℕ}

instance instZeroBrokenPoly : Zero (BrokenPoly T kind k) := ⟨⟨fun _ ↦ 0⟩⟩
instance instAddBrokenPoly : Add (BrokenPoly T kind k) :=
  ⟨fun u v ↦ ⟨fun K ↦ u.cellPoly K + v.cellPoly K⟩⟩
instance instNegBrokenPoly : Neg (BrokenPoly T kind k) := ⟨fun u ↦ ⟨fun K ↦ -u.cellPoly K⟩⟩
instance instSubBrokenPoly : Sub (BrokenPoly T kind k) :=
  ⟨fun u v ↦ ⟨fun K ↦ u.cellPoly K - v.cellPoly K⟩⟩
instance instSMulNatBrokenPoly : SMul ℕ (BrokenPoly T kind k) :=
  ⟨fun c u ↦ ⟨fun K ↦ c • u.cellPoly K⟩⟩
instance instSMulIntBrokenPoly : SMul ℤ (BrokenPoly T kind k) :=
  ⟨fun c u ↦ ⟨fun K ↦ c • u.cellPoly K⟩⟩
instance instSMulRealBrokenPoly : SMul ℝ (BrokenPoly T kind k) :=
  ⟨fun c u ↦ ⟨fun K ↦ c • u.cellPoly K⟩⟩

@[simp] lemma cellPoly_zero (K : T.Cell) : (0 : BrokenPoly T kind k).cellPoly K = 0 := rfl
@[simp] lemma cellPoly_add (u v : BrokenPoly T kind k) (K : T.Cell) :
    (u + v).cellPoly K = u.cellPoly K + v.cellPoly K := rfl
@[simp] lemma cellPoly_neg (u : BrokenPoly T kind k) (K : T.Cell) :
    (-u).cellPoly K = -u.cellPoly K := rfl
@[simp] lemma cellPoly_sub (u v : BrokenPoly T kind k) (K : T.Cell) :
    (u - v).cellPoly K = u.cellPoly K - v.cellPoly K := rfl
@[simp] lemma cellPoly_smul (c : ℝ) (u : BrokenPoly T kind k) (K : T.Cell) :
    (c • u).cellPoly K = c • u.cellPoly K := rfl

instance instAddCommGroupBrokenPoly : AddCommGroup (BrokenPoly T kind k) where
  add_assoc a b c := by ext K : 2; exact add_assoc _ _ _
  zero_add a := by ext K : 2; exact zero_add _
  add_zero a := by ext K : 2; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext K : 2; exact zero_nsmul _
  nsmul_succ n a := by ext K : 2; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext K : 2; exact zero_zsmul _
  zsmul_succ' n a := by ext K : 2; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext K : 2; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext K : 2; exact neg_add_cancel _
  add_comm a b := by ext K : 2; exact add_comm _ _
  sub_eq_add_neg a b := by ext K : 2; exact sub_eq_add_neg _ _

instance instModuleBrokenPoly : Module ℝ (BrokenPoly T kind k) where
  one_smul a := by ext K : 2; exact one_smul ℝ _
  mul_smul c d a := by ext K : 2; exact mul_smul c d _
  smul_zero c := by ext K : 2; exact smul_zero c
  smul_add c a b := by ext K : 2; exact smul_add c _ _
  add_smul c d a := by ext K : 2; exact add_smul c d _
  zero_smul a := by ext K : 2; exact zero_smul ℝ _

/-- Linear equivalence between `BrokenPoly T kind k` and cell-indexed local polynomials. -/
def brokenPolyEquiv (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (k : ℕ) :
    BrokenPoly T kind k ≃ₗ[ℝ] (∀ _ : T.Cell, localPolySpace kind k) where
  toFun u := u.cellPoly
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalBrokenPoly :
    FiniteDimensional ℝ (BrokenPoly T kind k) :=
  (brokenPolyEquiv T kind k).symm.finiteDimensional

private lemma integrableOn_cellPoly_mul (K : T.Cell) (p q : localPolySpace kind k) :
    IntegrableOn (fun x : E3 ↦ (p : E3 → ℝ) x * (q : E3 → ℝ) x) (T.cellOpen K) volume :=
  (((contDiff_of_mem_localPolySpace p.2).continuous.mul
    (contDiff_of_mem_localPolySpace q.2).continuous).continuousOn.integrableOn_compact
      (T.isCompact_cellClosed K)).mono_set
        (by rw [← T.closure_cellOpen_eq K]; exact subset_closure)

/-- $L^2(\mathcal{T}^h)$ inner product on `BrokenPoly T kind k`. -/
def brokenL2Inner (u v : BrokenPoly T kind k) : ℝ :=
  ∑ K : T.Cell, ∫ x in T.cellOpen K, (u.cellPoly K : E3 → ℝ) x * (v.cellPoly K : E3 → ℝ) x

lemma brokenL2Inner_def (u v : BrokenPoly T kind k) :
    brokenL2Inner u v =
      ∑ K : T.Cell, ∫ x in T.cellOpen K, (u.cellPoly K : E3 → ℝ) x * (v.cellPoly K : E3 → ℝ) x :=
  by rfl

lemma brokenL2Inner_self_eq_zero_iff (u : BrokenPoly T kind k) :
    brokenL2Inner u u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    ext K x
    have hnonneg : ∀ K' ∈ (Finset.univ : Finset T.Cell),
        0 ≤ ∫ y in T.cellOpen K', (u.cellPoly K' : E3 → ℝ) y * (u.cellPoly K' : E3 → ℝ) y :=
      fun K' _ ↦ setIntegral_nonneg (T.measurableSet_cellOpen K') fun y _ ↦ mul_self_nonneg _
    have hK0 :
        ∫ y in T.cellOpen K, (u.cellPoly K : E3 → ℝ) y * (u.cellPoly K : E3 → ℝ) y = 0 := by
      rw [brokenL2Inner_def] at hu
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hu K (Finset.mem_univ K)
    have hcont : Continuous (fun y : E3 ↦ (u.cellPoly K : E3 → ℝ) y ^ 2) :=
      (contDiff_of_mem_localPolySpace (u.cellPoly K).2).continuous.pow 2
    have hsq_int : ∫ y in T.cellOpen K, (u.cellPoly K : E3 → ℝ) y ^ 2 = 0 := by
      simpa [sq] using hK0
    have hint : IntegrableOn (fun y : E3 ↦ (u.cellPoly K : E3 → ℝ) y ^ 2) (T.cellOpen K) volume :=
      by simpa [sq] using integrableOn_cellPoly_mul K (u.cellPoly K) (u.cellPoly K)
    have hvanish : ∀ y ∈ T.cellOpen K, (u.cellPoly K : E3 → ℝ) y = 0 := by
      have hae : (fun y : E3 ↦ (u.cellPoly K : E3 → ℝ) y ^ 2) =ᵐ[volume.restrict (T.cellOpen K)]
          0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦ sq_nonneg _) hint).mp hsq_int
      intro y hy
      by_contra hne
      have hpos : 0 < (u.cellPoly K : E3 → ℝ) y ^ 2 := sq_pos_of_ne_zero hne
      have hopen : IsOpen (T.cellOpen K ∩ {z | 0 < (u.cellPoly K : E3 → ℝ) z ^ 2}) :=
        (T.isOpen_cellOpen K).inter (isOpen_lt continuous_const hcont)
      have hmeas_pos : 0 < volume (T.cellOpen K ∩ {z | 0 < (u.cellPoly K : E3 → ℝ) z ^ 2}) :=
        hopen.measure_pos volume ⟨y, hy, hpos⟩
      have hnull : volume (T.cellOpen K ∩ {z | 0 < (u.cellPoly K : E3 → ℝ) z ^ 2}) = 0 := by
        have hsub : T.cellOpen K ∩ {z | 0 < (u.cellPoly K : E3 → ℝ) z ^ 2} ⊆
            T.cellOpen K ∩ {z | (u.cellPoly K : E3 → ℝ) z ^ 2 ≠ 0} :=
          fun z ⟨hzO, hzpos⟩ ↦ ⟨hzO, hzpos.ne'⟩
        refine measure_mono_null hsub ?_
        have hae' : ∀ᵐ z ∂(volume.restrict (T.cellOpen K)),
            (u.cellPoly K : E3 → ℝ) z ^ 2 = 0 := hae
        rw [ae_iff] at hae'
        rwa [Measure.restrict_apply' (T.measurableSet_cellOpen K), Set.inter_comm] at hae'
      exact hmeas_pos.ne' hnull
    have hzero_poly := eq_zero_of_eqOn_open_of_mem_localPolySpace (u.cellPoly K).2
      (T.isOpen_cellOpen K) (T.cellOpen_nonempty' K) hvanish
    exact congrFun hzero_poly x
  · rintro rfl
    simp [brokenL2Inner_def]

lemma brokenL2Inner_symm (u v : BrokenPoly T kind k) :
    starRingEnd ℝ (brokenL2Inner v u) = brokenL2Inner u v := by
  simp only [brokenL2Inner_def, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun K _ ↦ setIntegral_congr_fun (T.measurableSet_cellOpen K)
    fun x _ ↦ mul_comm _ _

lemma brokenL2Inner_re_nonneg (u : BrokenPoly T kind k) :
    0 ≤ RCLike.re (brokenL2Inner u u) := by
  simp only [brokenL2Inner_def, RCLike.re_to_real]
  exact Finset.sum_nonneg fun K _ ↦ setIntegral_nonneg (T.measurableSet_cellOpen K)
    fun x _ ↦ mul_self_nonneg _

lemma brokenL2Inner_add_left (u₁ u₂ v : BrokenPoly T kind k) :
    brokenL2Inner (u₁ + u₂) v = brokenL2Inner u₁ v + brokenL2Inner u₂ v := by
  simp only [brokenL2Inner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have h1 := integrableOn_cellPoly_mul K (u₁.cellPoly K) (v.cellPoly K)
  have h2 := integrableOn_cellPoly_mul K (u₂.cellPoly K) (v.cellPoly K)
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
  change ((u₁.cellPoly K : E3 → ℝ) x + (u₂.cellPoly K : E3 → ℝ) x) * (v.cellPoly K : E3 → ℝ) x =
    (u₁.cellPoly K : E3 → ℝ) x * (v.cellPoly K : E3 → ℝ) x +
      (u₂.cellPoly K : E3 → ℝ) x * (v.cellPoly K : E3 → ℝ) x
  ring

lemma brokenL2Inner_smul_left (u v : BrokenPoly T kind k) (r : ℝ) :
    brokenL2Inner (r • u) v = starRingEnd ℝ r * brokenL2Inner u v := by
  simp only [brokenL2Inner_def, RCLike.conj_to_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
  change (r * (u.cellPoly K : E3 → ℝ) x) * (v.cellPoly K : E3 → ℝ) x =
    r * ((u.cellPoly K : E3 → ℝ) x * (v.cellPoly K : E3 → ℝ) x)
  ring

/-- Inner product core structure on `BrokenPoly T kind k` induced by `brokenL2Inner`. -/
local instance instInnerProductSpaceCoreBrokenPoly :
    InnerProductSpace.Core ℝ (BrokenPoly T kind k) where
  inner := brokenL2Inner
  conj_inner_symm := brokenL2Inner_symm
  re_inner_nonneg := brokenL2Inner_re_nonneg
  add_left := brokenL2Inner_add_left
  smul_left := brokenL2Inner_smul_left
  definite u hu := (brokenL2Inner_self_eq_zero_iff u).mp hu

instance instNormedAddCommGroupBrokenPoly : NormedAddCommGroup (BrokenPoly T kind k) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance instInnerProductSpaceBrokenPoly : InnerProductSpace ℝ (BrokenPoly T kind k) :=
  InnerProductSpace.ofCore _

/-- Inner product on `BrokenPoly T kind k` agrees with `brokenL2Inner`. -/
@[simp]
theorem inner_brokenPoly_eq (u v : BrokenPoly T kind k) :
    ⟪u, v⟫ = brokenL2Inner u v := by rfl

/-- Squared norm on `BrokenPoly T kind k` equals the sum of cell $L^2(K)$ squared norms. -/
theorem norm_sq_brokenPoly_eq (u : BrokenPoly T kind k) :
    ‖u‖ ^ 2 = ∑ K : T.Cell, ∫ x in T.cellOpen K, ((u.cellPoly K : E3 → ℝ) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_brokenPoly_eq, brokenL2Inner_def]
  refine Finset.sum_congr rfl fun K _ ↦ setIntegral_congr_fun (T.measurableSet_cellOpen K)
    fun x _ ↦ (sq _).symm

/-- Pointwise evaluation of a broken polynomial on `E3` (zero outside open cells). -/
def evalBroken (v : BrokenPoly T kind k) (x : E3) : ℝ :=
  ∑ K : T.Cell, Set.indicator (T.cellOpen K) (v.cellPoly K : E3 → ℝ) x

lemma evalBroken_def (v : BrokenPoly T kind k) (x : E3) :
    evalBroken v x = ∑ K : T.Cell, Set.indicator (T.cellOpen K) (v.cellPoly K : E3 → ℝ) x :=
  by rfl

/-- On each open cell `T.cellOpen K`, `evalBroken v` agrees pointwise with `v.cellPoly K`. -/
theorem evalBroken_eq_on_cellOpen (v : BrokenPoly T kind k) (K : T.Cell) {x : E3}
    (hx : x ∈ T.cellOpen K) :
    evalBroken v x = (v.cellPoly K : E3 → ℝ) x := by
  rw [evalBroken_def, Finset.sum_eq_single K]
  · simp [hx]
  · intro K' _ hne
    have hnot : x ∉ T.cellOpen K' :=
      fun hx' ↦ Set.disjoint_left.mp (T.pairwise_disjoint_cellOpen hne.symm) hx hx'
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ K) hmem

/-- `evalBroken` is additive in `v`. -/
theorem evalBroken_add (u v : BrokenPoly T kind k) (x : E3) :
    evalBroken (u + v) x = evalBroken u x + evalBroken v x := by
  simp only [evalBroken_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hx : x ∈ T.cellOpen K <;> simp [hx]

/-- `evalBroken` is homogeneous in `v`. -/
theorem evalBroken_smul (c : ℝ) (v : BrokenPoly T kind k) (x : E3) :
    evalBroken (c • v) x = c * evalBroken v x := by
  simp only [evalBroken_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hx : x ∈ T.cellOpen K <;> simp [hx]

/-- `evalBroken v` belongs to the canonical `FiniteElement.brokenPolySubmodule` on `T.cellOpen`. -/
theorem evalBroken_mem_brokenPolySubmodule (v : BrokenPoly T kind k) :
    evalBroken v ∈
      FiniteElement.brokenPolySubmodule volume (polyDegreeBound kind k) T.cellOpen := by
  rw [FiniteElement.mem_brokenPolySubmodule_iff]
  intro K
  refine ⟨(v.cellPoly K : E3 → ℝ), localPolySpace_le_polyFunSubmodule kind k (v.cellPoly K).2, ?_⟩
  filter_upwards [ae_restrict_mem (T.measurableSet_cellOpen K)] with x hx
  exact evalBroken_eq_on_cellOpen v K hx

/-- `evalBroken v` is measurable and square-integrable on `unitCubeOpen`. -/
theorem evalBroken_memLp_unitCubeOpen (v : BrokenPoly T kind k) :
    MemLp (evalBroken v) 2 (volume.restrict unitCubeOpen) := by
  change MemLp (fun x ↦ ∑ K ∈ Finset.univ,
    Set.indicator (T.cellOpen K) (v.cellPoly K : E3 → ℝ) x) 2 (volume.restrict unitCubeOpen)
  refine MeasureTheory.memLp_finsetSum Finset.univ fun K _ ↦ ?_
  have hcont : Continuous (v.cellPoly K : E3 → ℝ) :=
    (contDiff_of_mem_localPolySpace (v.cellPoly K).2).continuous
  obtain ⟨M, hM⟩ := (T.isCompact_cellClosed K).exists_bound_of_continuousOn hcont.continuousOn
  have hsub_closed : T.cellOpen K ⊆ T.cellClosed K := by
    rw [← T.closure_cellOpen_eq K]
    exact subset_closure
  have hfin : IsFiniteMeasure (volume.restrict (T.cellOpen K)) :=
    ⟨by simpa using (measure_mono hsub_closed).trans_lt (T.isCompact_cellClosed K).measure_lt_top⟩
  have hmem : MemLp (v.cellPoly K : E3 → ℝ) 2 (volume.restrict (T.cellOpen K)) :=
    MemLp.of_bound hcont.aestronglyMeasurable M
      (ae_restrict_of_forall_mem (T.measurableSet_cellOpen K) fun x hx ↦ hM x (hsub_closed hx))
  have hind : MemLp (Set.indicator (T.cellOpen K) (v.cellPoly K : E3 → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict (T.measurableSet_cellOpen K).nullMeasurableSet).mpr hmem
  exact hind.mono_measure Measure.restrict_le_self

/-- Inner product on `BrokenPoly` equals the $L^2((0, 1)^3)$ integral of `evalBroken`. -/
theorem inner_eq_setIntegral_evalBroken (u v : BrokenPoly T kind k) :
    ⟪u, v⟫ = ∫ x in unitCubeOpen, evalBroken u x * evalBroken v x := by
  rw [inner_brokenPoly_eq, brokenL2Inner_def]
  have hint : IntegrableOn (fun x ↦ evalBroken u x * evalBroken v x) unitCubeOpen volume :=
    (evalBroken_memLp_unitCubeOpen u).integrable_mul (evalBroken_memLp_unitCubeOpen v)
  rw [← T.sum_setIntegral_cellOpen_eq_unitCubeOpen hint]
  refine Finset.sum_congr rfl fun K _ ↦ setIntegral_congr_fun (T.measurableSet_cellOpen K)
    fun x hx ↦ ?_
  rw [evalBroken_eq_on_cellOpen u K hx, evalBroken_eq_on_cellOpen v K hx]

/-- Cellwise partial derivative $\partial_i v \in V^{h,k}$ of a broken polynomial. -/
def partialDerivBroken (i : Fin 3) : BrokenPoly T kind k →ₗ[ℝ] BrokenPoly T kind k where
  toFun v := ⟨fun K ↦
    ⟨fun x ↦ fderiv ℝ (v.cellPoly K : E3 → ℝ) x (EuclideanSpace.single i (1 : ℝ)),
      partialDeriv_mem_localPolySpace (v.cellPoly K).2 i⟩⟩
  map_add' u v := by
    ext K x
    have hu := (contDiff_of_mem_localPolySpace (u.cellPoly K).2).differentiable (by simp) x
    have hv := (contDiff_of_mem_localPolySpace (v.cellPoly K).2).differentiable (by simp) x
    simpa [cellPoly_add] using congrArg
      (fun L : E3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i (1 : ℝ))) (fderiv_add hu hv)
  map_smul' c u := by
    ext K x
    have hu := (contDiff_of_mem_localPolySpace (u.cellPoly K).2).differentiable (by simp) x
    simpa [cellPoly_smul] using congrArg
      (fun L : E3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i (1 : ℝ))) (fderiv_const_smul hu c)

@[simp]
theorem cellPoly_partialDerivBroken_apply (i : Fin 3) (v : BrokenPoly T kind k) (K : T.Cell)
    (x : E3) :
    ((partialDerivBroken i v).cellPoly K : E3 → ℝ) x =
      fderiv ℝ (v.cellPoly K : E3 → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- On degree $k = 0$, every cellwise partial derivative vanishes. -/
theorem partialDerivBroken_zero_eq_zero (i : Fin 3) (v : BrokenPoly T kind 0) :
    partialDerivBroken i v = 0 := by
  ext K x
  exact partialDeriv_eq_zero_of_mem_localPolySpace_zero (v.cellPoly K).2 i x

end BrokenPolyDef

/-! ### Section 3: Facet Traces (`⁻`/`⁺`), Averages (`avg`), Jumps (`jmp`), and Limits -/

section TracesAndJumps

variable {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {k : ℕ}

/-- Inside trace $v^-$ on facet `(K, i)`. -/
def traceMinus (v : BrokenPoly T kind k) (K : T.Cell) (_i : T.facetIdx K) (x : E3) : ℝ :=
  (v.cellPoly K : E3 → ℝ) x

/-- Outside periodic trace $v^+$ on facet `(K, i)` evaluated on the partner cell. -/
def tracePlus (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) : ℝ :=
  (v.cellPoly (T.partner K i).1 : E3 → ℝ) (x + intShiftE3 (T.shift K i))

/-- Facet average $\avg{v} = \frac{1}{2}(v^+ + v^-)$ (`\eqref{eq:avg_jmp}`). -/
def facetAvg (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) : ℝ :=
  (1 / 2 : ℝ) * (tracePlus v K i x + traceMinus v K i x)

/-- Facet jump $\jmp{v} = v^+ - v^-$ (`\eqref{eq:avg_jmp}`). -/
def facetJump (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) : ℝ :=
  tracePlus v K i x - traceMinus v K i x

lemma traceMinus_def (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    traceMinus v K i x = (v.cellPoly K : E3 → ℝ) x := by rfl

lemma tracePlus_def (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    tracePlus v K i x =
      (v.cellPoly (T.partner K i).1 : E3 → ℝ) (x + intShiftE3 (T.shift K i)) := by rfl

lemma facetAvg_def (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetAvg v K i x = (1 / 2 : ℝ) * (tracePlus v K i x + traceMinus v K i x) := by rfl

lemma facetJump_def (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetJump v K i x = tracePlus v K i x - traceMinus v K i x := by rfl

@[simp] lemma traceMinus_zero (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    traceMinus (0 : BrokenPoly T kind k) K i x = 0 := by simp [traceMinus_def]

@[simp] lemma tracePlus_zero (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    tracePlus (0 : BrokenPoly T kind k) K i x = 0 := by simp [tracePlus_def]

@[simp] lemma facetAvg_zero (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetAvg (0 : BrokenPoly T kind k) K i x = 0 := by simp [facetAvg_def]

@[simp] lemma facetJump_zero (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetJump (0 : BrokenPoly T kind k) K i x = 0 := by simp [facetJump_def]

@[simp] lemma traceMinus_add (u v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    traceMinus (u + v) K i x = traceMinus u K i x + traceMinus v K i x := by simp [traceMinus_def]

@[simp] lemma tracePlus_add (u v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    tracePlus (u + v) K i x = tracePlus u K i x + tracePlus v K i x := by simp [tracePlus_def]

@[simp] lemma facetAvg_add (u v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetAvg (u + v) K i x = facetAvg u K i x + facetAvg v K i x := by
  simp [facetAvg_def]; ring

@[simp] lemma facetJump_add (u v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetJump (u + v) K i x = facetJump u K i x + facetJump v K i x := by
  simp [facetJump_def]; ring

@[simp] lemma traceMinus_smul (c : ℝ) (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    traceMinus (c • v) K i x = c * traceMinus v K i x := by simp [traceMinus_def]

@[simp] lemma tracePlus_smul (c : ℝ) (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    tracePlus (c • v) K i x = c * tracePlus v K i x := by simp [tracePlus_def]

@[simp] lemma facetAvg_smul (c : ℝ) (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    facetAvg (c • v) K i x = c * facetAvg v K i x := by
  simp [facetAvg_def]; ring

@[simp] lemma facetJump_smul (c : ℝ) (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    facetJump (c • v) K i x = c * facetJump v K i x := by
  simp [facetJump_def]; ring

lemma continuous_traceMinus (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) :
    Continuous (traceMinus v K i) :=
  (contDiff_of_mem_localPolySpace (v.cellPoly K).2).continuous

lemma continuous_tracePlus (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) :
    Continuous (tracePlus v K i) :=
  ((contDiff_of_mem_localPolySpace (v.cellPoly (T.partner K i).1).2).continuous).comp
    (continuous_id.add continuous_const)

lemma continuous_facetAvg (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) :
    Continuous (facetAvg v K i) :=
  continuous_const.mul ((continuous_tracePlus v K i).add (continuous_traceMinus v K i))

lemma continuous_facetJump (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K) :
    Continuous (facetJump v K i) :=
  (continuous_tracePlus v K i).sub (continuous_traceMinus v K i)

/-- Periodic partner translation maps `T.openFacet K i` into `T.openFacet (partner K i)`. -/
theorem openFacet_partner_mapsTo (T : PeriodicPolyhedralPartition) (K : T.Cell)
    (i : T.facetIdx K) :
    MapsTo (fun x ↦ x + intShiftE3 (T.shift K i)) (T.openFacet K i)
      (T.openFacet (T.partner K i).1 (T.partner K i).2) := by
  intro x hx
  let p := T.partner K i
  let K' := p.1
  let i' := p.2
  let y := x + intShiftE3 (T.shift K i)
  rw [PeriodicPolyhedralPartition.openFacet_def,
    TauCeti.openPolyhedronFacet_eq_of_nonempty (T.cellOpen_nonempty K)] at hx
  have hx_facet : x ∈ T.facet K i := by
    rw [T.facet_eq_closed_inter K i, Set.mem_inter_iff, T.mem_cellClosed_iff,
      TauCeti.mem_polyhedronHyperplane_iff]
    exact ⟨fun j ↦ if hji : j = i then (hji ▸ hx.1).le else (hx.2 j hji).le, hx.1⟩
  have hy_facet : y ∈ T.facet K' i' := T.facet_partner_mapsTo' K i hx_facet
  rw [PeriodicPolyhedralPartition.openFacet_def,
    TauCeti.openPolyhedronFacet_eq_of_nonempty (T.cellOpen_nonempty K')]
  rw [T.facet_eq_closed_inter K' i', Set.mem_inter_iff, T.mem_cellClosed_iff,
    TauCeti.mem_polyhedronHyperplane_iff] at hy_facet
  refine ⟨hy_facet.2, fun j' hj' ↦ ?_⟩
  have hle : ⟪y, T.normal K' j'⟫ ≤ T.threshold K' j' := hy_facet.1 j'
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hne_neg : T.normal K' j' ≠ -T.normal K' i' := by
    intro hneg
    obtain ⟨w, hw⟩ := T.cellOpen_nonempty K'
    rw [TauCeti.mem_openPolyhedron_iff] at hw
    have hw1 := hw i'
    have hw2 := hw j'
    have hci' : ⟪y, T.normal K' i'⟫ = T.threshold K' i' := hy_facet.2
    rw [hneg, inner_neg_right] at hw2 heq
    linarith
  have hne_pos : T.normal K' j' ≠ T.normal K' i' := T.normal_pairwise K' hj'
  let α := ⟪T.normal K' j', T.normal K' i'⟫
  let v := T.normal K' j' - α • T.normal K' i'
  have hv_i' : ⟪v, T.normal K' i'⟫ = 0 := by
    simp [v, α, inner_sub_left, real_inner_smul_left, T.normal_unit K' i']
  have hv_i : ⟪v, T.normal K i⟫ = 0 := by
    have h1 : ⟪v, -T.normal K i⟫ = 0 := (T.normal_partner K i) ▸ hv_i'
    simpa [inner_neg_right] using h1
  have hv_j' : 0 < ⟪v, T.normal K' j'⟫ := by
    have hnorm_v : 0 < ‖v‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      intro hv0
      have hcomb : T.normal K' j' = α • T.normal K' i' := sub_eq_zero.mp hv0
      have hnorm : |α| = 1 := by
        have h1 := T.normal_unit K' j'
        rw [hcomb, norm_smul, Real.norm_eq_abs, T.normal_unit K' i', mul_one] at h1
        exact h1
      rcases abs_eq zero_le_one |>.mp hnorm with h1 | hm1
      · exact hne_pos (by rw [hcomb, h1, one_smul])
      · exact hne_neg (by rw [hcomb, hm1, neg_one_smul])
    have hsq : ‖v‖ ^ 2 = ⟪v, T.normal K' j'⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rhs; rw [show v = T.normal K' j' - α • T.normal K' i' from rfl]
      rw [inner_sub_right, inner_smul_right, hv_i', mul_zero, sub_zero]
    exact hsq ▸ hnorm_v
  have hpos_set : (Finset.univ.filter fun j : T.facetIdx K ↦ j ≠ i).Nonempty ∨
      ∀ j : T.facetIdx K, j = i := by
    by_cases h : (Finset.univ.filter fun j : T.facetIdx K ↦ j ≠ i).Nonempty
    · exact Or.inl h
    · exact Or.inr fun j ↦ by
        by_contra hj
        exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have ht_exists : ∃ t > (0 : ℝ), ∀ j : T.facetIdx K, j ≠ i →
      ⟪x + t • v, T.normal K j⟫ < T.threshold K j := by
    rcases hpos_set with hne | hall
    · let g : T.facetIdx K → ℝ := fun j ↦
        (T.threshold K j - ⟪x, T.normal K j⟫) / (|⟪v, T.normal K j⟫| + 1)
      let M := (Finset.univ.filter fun j : T.facetIdx K ↦ j ≠ i).inf' hne g
      have hM : 0 < M := (Finset.lt_inf'_iff _).mpr fun j hj ↦ by
        exact div_pos (sub_pos.mpr (hx.2 j (Finset.mem_filter.mp hj).2)) (by positivity)
      refine ⟨M / 2, by linarith, fun j hj ↦ ?_⟩
      have hle_j : M ≤ g j := Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have h1 : (M / 2) * |⟪v, T.normal K j⟫| < T.threshold K j - ⟪x, T.normal K j⟫ := by
        have hpos_gap : 0 < T.threshold K j - ⟪x, T.normal K j⟫ := sub_pos.mpr (hx.2 j hj)
        have hden : 0 < |⟪v, T.normal K j⟫| + 1 := by positivity
        have hmul : M * (|⟪v, T.normal K j⟫| + 1) ≤ T.threshold K j - ⟪x, T.normal K j⟫ :=
          (le_div_iff₀ hden).mp hle_j
        nlinarith [abs_nonneg ⟪v, T.normal K j⟫]
      rw [inner_add_left, real_inner_smul_left]
      have h2 : (M / 2) * ⟪v, T.normal K j⟫ ≤ (M / 2) * |⟪v, T.normal K j⟫| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      linarith
    · exact ⟨1, one_pos, fun j hj ↦ absurd (hall j) hj⟩
  obtain ⟨t, ht_pos, ht⟩ := ht_exists
  have hxt_facet : x + t • v ∈ T.facet K i := by
    rw [T.facet_eq_closed_inter K i, Set.mem_inter_iff, T.mem_cellClosed_iff,
      TauCeti.mem_polyhedronHyperplane_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; simp [inner_add_left, real_inner_smul_left, hv_i, hx.1]
      · exact (ht j hji).le
    · simp [inner_add_left, real_inner_smul_left, hv_i, hx.1]
  have hyt_facet : y + t • v ∈ T.facet K' i' := by
    have heq_shift : y + t • v = (x + t • v) + intShiftE3 (T.shift K i) := by dsimp [y]; abel
    rw [heq_shift]
    exact T.facet_partner_mapsTo' K i hxt_facet
  rw [T.facet_eq_closed_inter K' i', Set.mem_inter_iff, T.mem_cellClosed_iff] at hyt_facet
  have hyt_le : ⟪y + t • v, T.normal K' j'⟫ ≤ T.threshold K' j' := hyt_facet.1 j'
  rw [inner_add_left, real_inner_smul_left, heq] at hyt_le
  linarith [mul_pos ht_pos hv_j']

/-- Limit characterization of `traceMinus` matching `\eqref{eq:u^h_pbc}`: approaching
`x ∈ openFacet` from inside cell `K` gives `traceMinus`. -/
theorem tendsto_evalBroken_sub_normal_eq_traceMinus (v : BrokenPoly T kind k) (K : T.Cell)
    (i : T.facetIdx K) {x : E3} (hx : x ∈ T.openFacet K i) :
    Tendsto (fun ε : ℝ ↦ evalBroken v (x - ε • T.normal K i)) (𝓝[>] 0)
      (𝓝 (traceMinus v K i x)) := by
  rw [PeriodicPolyhedralPartition.openFacet_def,
    TauCeti.openPolyhedronFacet_eq_of_nonempty (T.cellOpen_nonempty K)] at hx
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x - ε • T.normal K i ∈ T.cellOpen K := by
    have hlt_j : ∀ j : T.facetIdx K, j ≠ i →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x - ε • T.normal K i, T.normal K j⟫ < T.threshold K j := by
      intro j hj
      have hcont : ContinuousAt (fun ε : ℝ ↦ ⟪x - ε • T.normal K i, T.normal K j⟫) 0 :=
        ((continuous_const.sub (continuous_id.smul continuous_const)).inner
          continuous_const).continuousAt
      have h0 : ⟪x - (0 : ℝ) • T.normal K i, T.normal K j⟫ < T.threshold K j := by
        simpa using hx.2 j hj
      exact (hcont.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    have hlt_i : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ⟪x - ε • T.normal K i, T.normal K i⟫ < T.threshold K i := by
      refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_
      simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        T.normal_unit K i, one_pow, mul_one, hx.1]
      linarith
    have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : T.facetIdx K,
        ⟪x - ε • T.normal K i, T.normal K j⟫ < T.threshold K j := by
      rw [eventually_all]
      intro j
      by_cases hji : j = i
      · subst hji; exact hlt_i
      · exact hlt_j j hji
    exact hall.mono fun ε hε ↦ (T.mem_cellOpen_iff).mpr hε
  have hcongr : (fun ε : ℝ ↦ evalBroken v (x - ε • T.normal K i)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (v.cellPoly K : E3 → ℝ) (x - ε • T.normal K i) :=
    hev.mono fun ε hε ↦ evalBroken_eq_on_cellOpen v K hε
  have hcont : Tendsto (fun ε : ℝ ↦ (v.cellPoly K : E3 → ℝ) (x - ε • T.normal K i)) (𝓝[>] 0)
      (𝓝 (traceMinus v K i x)) := by
    have hc : Continuous (fun ε : ℝ ↦ (v.cellPoly K : E3 → ℝ) (x - ε • T.normal K i)) :=
      (contDiff_of_mem_localPolySpace (v.cellPoly K).2).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const))
    have h0 : (v.cellPoly K : E3 → ℝ) (x - (0 : ℝ) • T.normal K i) = traceMinus v K i x := by
      simp [traceMinus_def]
    exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact hcont.congr' hcongr.symm

/-- Limit characterization of `tracePlus` matching `\eqref{eq:u^h_pbc}`: approaching `x ∈ openFacet`
from outside `K` into the periodic partner cell gives `tracePlus`. -/
theorem tendsto_evalBroken_add_normal_eq_tracePlus (v : BrokenPoly T kind k) (K : T.Cell)
    (i : T.facetIdx K) {x : E3} (hx : x ∈ T.openFacet K i) :
    Tendsto (fun ε : ℝ ↦ evalBroken v (x + ε • T.normal K i + intShiftE3 (T.shift K i)))
      (𝓝[>] 0) (𝓝 (tracePlus v K i x)) := by
  let p := T.partner K i
  let y := x + intShiftE3 (T.shift K i)
  have hy : y ∈ T.openFacet p.1 p.2 := openFacet_partner_mapsTo T K i hx
  have hsub := tendsto_evalBroken_sub_normal_eq_traceMinus v p.1 p.2 hy
  have h_eq : ∀ ε : ℝ, y - ε • T.normal p.1 p.2 =
      x + ε • T.normal K i + intShiftE3 (T.shift K i) := by
    intro ε
    dsimp [y, p]
    rw [T.normal_partner K i, smul_neg, sub_neg_eq_add]
    abel
  simp_rw [← h_eq]
  simpa [traceMinus_def, tracePlus_def, y, p] using hsub

end TracesAndJumps

end Papers.arxiv_2404_10159
