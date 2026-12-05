module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.DegreeImplications
public import Papers.arxiv_2403_15595.SubspaceDegrees

import TauCeti.Topology.ConnectedComponents

/-!
# General Properties of Hyperspaces of Non-$n$-Cut Sets

Formalizes `\label{contentions}`, and `\label{ccnncn}` of `arXiv:2403.15595v1` under
standard Lean axioms. Note: `\label{colocalclosed}` (and item 5 of `\label{ccnncn}`) assumes
`[T2Space X]` so compact $A \in 2^X$ is closed and ambient/subspace interiors agree on $A^c$.
-/

public section

namespace Papers.arxiv_2403_15595
open Set Function TopologicalSpace

section RestrictAndContentions
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {m n : ℕ}

/-- Restrict `A : NonemptyCompacts X` to a compact nonempty subset of `↥((A : Set X) ∪ K)`. -/
def restrictNonemptyCompacts (A : NonemptyCompacts X) (K : Set X) :
    NonemptyCompacts ↥((A : Set X) ∪ K) where
  carrier := (Subtype.val : ↥((A : Set X) ∪ K) → X) ⁻¹' (A : Set X)
  isCompact' := Topology.IsInducing.subtypeVal.isCompact_iff.mpr <| by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr subset_union_left]; exact A.isCompact
  nonempty' := let ⟨a, ha⟩ := A.nonempty; ⟨⟨a, Or.inl ha⟩, ha⟩

lemma restrictNonemptyCompacts_def (A : NonemptyCompacts X) (K : Set X) :
    (restrictNonemptyCompacts A K : Set ↥((A : Set X) ∪ K)) =
      (Subtype.val : ↥((A : Set X) ∪ K) → X) ⁻¹' (A : Set X) := by rfl
@[simp, grind =] lemma coe_restrictNonemptyCompacts (A : NonemptyCompacts X) (K : Set X) :
    (restrictNonemptyCompacts A K : Set ↥((A : Set X) ∪ K)) =
      (Subtype.val : ↥((A : Set X) ∪ K) → X) ⁻¹' (A : Set X) := by rfl
@[simp, grind =] lemma mem_restrictNonemptyCompacts_iff {A : NonemptyCompacts X} {K : Set X}
    {x : ↥((A : Set X) ∪ K)} : x ∈ restrictNonemptyCompacts A K ↔ (x : X) ∈ (A : Set X) := Iff.rfl

lemma restrictNonemptyCompacts_coe_eq_univ_iff {A : NonemptyCompacts X} {K : Set X} :
    (restrictNonemptyCompacts A K : Set ↥((A : Set X) ∪ K)) = univ ↔ K ⊆ (A : Set X) := by
  rw [coe_restrictNonemptyCompacts, eq_univ_iff_forall]
  exact ⟨fun h k hk ↦ h ⟨k, Or.inr hk⟩, fun h ⟨_, hx⟩ ↦ hx.elim id fun hxk ↦ h hxk⟩

/-- When `K ⊆ (A : Set X)ᶜ`, `(restrictNonemptyCompacts A K)ᶜ` in `↥((A : Set X) ∪ K)` is
homeomorphic to `K`. -/
def compl_coe_restrictNonemptyCompacts_homeomorph {A : NonemptyCompacts X} {K : Set X}
    (hK : K ⊆ (A : Set X)ᶜ) :
    ↥((restrictNonemptyCompacts A K : Set ↥((A : Set X) ∪ K))ᶜ) ≃ₜ K where
  toFun x := ⟨x.1.1, x.1.2.resolve_left fun hxA ↦ x.2 (mem_restrictNonemptyCompacts_iff.mpr hxA)⟩
  invFun k := ⟨⟨k.1, Or.inr k.2⟩, fun hkA ↦ hK k.2 (mem_restrictNonemptyCompacts_iff.mp hkA)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp, grind =] lemma compl_coe_restrictNonemptyCompacts_homeomorph_apply
    {A : NonemptyCompacts X} {K : Set X} (hK : K ⊆ (A : Set X)ᶜ)
    (x : ↥((restrictNonemptyCompacts A K : Set ↥((A : Set X) ∪ K))ᶜ)) :
    (compl_coe_restrictNonemptyCompacts_homeomorph hK x : X) = (x : X) := by rfl
@[simp, grind =] lemma compl_coe_restrictNonemptyCompacts_homeomorph_symm_apply
    {A : NonemptyCompacts X} {K : Set X} (hK : K ⊆ (A : Set X)ᶜ) (k : K) :
    (((compl_coe_restrictNonemptyCompacts_homeomorph hK).symm k :
      ↥((restrictNonemptyCompacts A K : Set ↥((A : Set X) ∪ K))ᶜ)) : X) = (k : X) := by rfl

/-- Connectivity degree predicate associated to a `NonCutFamily`. -/
def NonCutFamily.IsDeg (H : NonCutFamily) (W : Type*) [TopologicalSpace W] (n : ℕ) : Prop :=
  match H with
  | .cc => IsDegQ1 W n | .nwc => IsDegQ2 W n | .nb => IsDegQ3 W n | .nbo => IsDegQo W n
  | .nbStar => IsDegQ4 W n | .shore => IsDegQ5 W n | .nsc => IsDegQ6 W n | .nc => IsDegQ7 W n

@[simp, grind =] lemma NonCutFamily.isDeg_cc : NonCutFamily.cc.IsDeg Y n ↔ IsDegQ1 Y n := by rfl
@[simp, grind =] lemma NonCutFamily.isDeg_nwc : NonCutFamily.nwc.IsDeg Y n ↔ IsDegQ2 Y n := by rfl
@[simp, grind =] lemma NonCutFamily.isDeg_nb : NonCutFamily.nb.IsDeg Y n ↔ IsDegQ3 Y n := by rfl
@[simp, grind =] lemma NonCutFamily.isDeg_nbo : NonCutFamily.nbo.IsDeg Y n ↔ IsDegQo Y n := by rfl
@[simp, grind =] lemma NonCutFamily.isDeg_nbStar :
    NonCutFamily.nbStar.IsDeg Y n ↔ IsDegQ4 Y n := by rfl
@[simp, grind =] lemma NonCutFamily.isDeg_shore :
    NonCutFamily.shore.IsDeg Y n ↔ IsDegQ5 Y n := by rfl
@[simp, grind =] lemma NonCutFamily.isDeg_nsc : NonCutFamily.nsc.IsDeg Y n ↔ IsDegQ6 Y n := by rfl
@[simp, grind =] lemma NonCutFamily.isDeg_nc : NonCutFamily.nc.IsDeg Y n ↔ IsDegQ7 Y n := by rfl

lemma NonCutFamily.isDeg_congr (H : NonCutFamily) (e : Y ≃ₜ Z) : H.IsDeg Y n ↔ H.IsDeg Z n := by
  cases H; exacts [isDegQ1_congr e, isDegQ2_congr e, isDegQ3_congr e, isDegQo_congr e,
    isDegQ4_congr e, isDegQ5_congr e, isDegQ6_congr e, isDegQ7_congr e]

lemma mem_nonCutHyperspace_iff (H : NonCutFamily) {A : NonemptyCompacts X} :
    A ∈ nonCutHyperspace X H n ↔ (A : Set X) = univ ∨ H.IsDeg ↥(A : Set X)ᶜ n := by
  cases H
  · rw [nonCutHyperspace_cc, mem_ccHyperspace_iff, NonCutFamily.isDeg_cc]
  · rw [nonCutHyperspace_nwc, mem_nwcHyperspace_iff, NonCutFamily.isDeg_nwc]
  · rw [nonCutHyperspace_nb, mem_nbHyperspace_iff, NonCutFamily.isDeg_nb]
  · rw [nonCutHyperspace_nbo, mem_nboHyperspace_iff, NonCutFamily.isDeg_nbo]
  · rw [nonCutHyperspace_nbStar, mem_nbStarHyperspace_iff, NonCutFamily.isDeg_nbStar]
  · rw [nonCutHyperspace_shore, mem_shoreHyperspace_iff, NonCutFamily.isDeg_shore]
  · rw [nonCutHyperspace_nsc, mem_nscHyperspace_iff, NonCutFamily.isDeg_nsc]
  · rw [nonCutHyperspace_nc, mem_ncHyperspace_iff_or_isDegQ7, NonCutFamily.isDeg_nc]

/-- Membership of `restrictNonemptyCompacts A K` in `nonCutHyperspace` equals `H.IsDeg K m`
whenever `K ⊆ (A : Set X)ᶜ` is nonempty. -/
theorem restrictNonemptyCompacts_mem_nonCutHyperspace_iff (H : NonCutFamily)
    {A : NonemptyCompacts X} {K : Set X} (hK : K ⊆ (A : Set X)ᶜ) (hKne : K.Nonempty) {m : ℕ} :
    restrictNonemptyCompacts A K ∈ nonCutHyperspace ↥((A : Set X) ∪ K) H m ↔ H.IsDeg K m := by
  rw [mem_nonCutHyperspace_iff, restrictNonemptyCompacts_coe_eq_univ_iff,
    or_iff_right (fun hKA ↦ let ⟨k, hk⟩ := hKne; hK hk (hKA hk))]
  exact H.isDeg_congr (compl_coe_restrictNonemptyCompacts_homeomorph hK)
theorem restrictNonemptyCompacts_mem_nonCutHyperspace_one_iff (H : NonCutFamily)
    {A : NonemptyCompacts X} {K : Set X} (hK : K ⊆ (A : Set X)ᶜ) (hKne : K.Nonempty) :
    restrictNonemptyCompacts A K ∈ nonCutHyperspace ↥((A : Set X) ∪ K) H 1 ↔ H.IsDeg K 1 :=
  restrictNonemptyCompacts_mem_nonCutHyperspace_iff H hK hKne

/-- Monotonicity of `nonCutHyperspace X H n` in `n` (`\label{contentions}` part 1). -/
theorem nonCutHyperspace_mono (H : NonCutFamily) (hmn : m ≤ n) :
    nonCutHyperspace X H m ⊆ nonCutHyperspace X H n := by
  intro A hA; rw [mem_nonCutHyperspace_iff] at hA ⊢; refine hA.imp id ?_
  cases H; exacts [IsDegQ1.mono hmn, IsDegQ2.mono hmn, IsDegQ3.mono hmn, IsDegQo.mono hmn,
    IsDegQ4.mono hmn, IsDegQ5.mono hmn, IsDegQ6.mono hmn, IsDegQ7.mono hmn]
theorem nonCutHyperspace_subset_succ (H : NonCutFamily) (n : ℕ) :
    nonCutHyperspace X H n ⊆ nonCutHyperspace X H (n + 1) :=
  nonCutHyperspace_mono H (Nat.le_succ n)

theorem ccHyperspace_subset_nwcHyperspace : ccHyperspace X n ⊆ nwcHyperspace X n :=
  fun _ hA ↦ mem_nwcHyperspace_iff.mpr ((mem_ccHyperspace_iff.mp hA).imp id IsDegQ1.isDegQ2)
theorem nwcHyperspace_subset_nbHyperspace : nwcHyperspace X n ⊆ nbHyperspace X n :=
  fun _ hA ↦ mem_nbHyperspace_iff.mpr ((mem_nwcHyperspace_iff.mp hA).imp id IsDegQ2.isDegQ3)
theorem nbHyperspace_subset_nbStarHyperspace : nbHyperspace X n ⊆ nbStarHyperspace X n :=
  fun _ hA ↦ mem_nbStarHyperspace_iff.mpr ((mem_nbHyperspace_iff.mp hA).imp id IsDegQ3.isDegQ4)
theorem nbStarHyperspace_subset_shoreHyperspace : nbStarHyperspace X n ⊆ shoreHyperspace X n :=
  fun _ hA ↦ mem_shoreHyperspace_iff.mpr ((mem_nbStarHyperspace_iff.mp hA).imp id IsDegQ4.isDegQ5)
theorem shoreHyperspace_subset_nscHyperspace : shoreHyperspace X n ⊆ nscHyperspace X n :=
  fun _ hA ↦ mem_nscHyperspace_iff.mpr ((mem_shoreHyperspace_iff.mp hA).imp id IsDegQ5.isDegQ6)
theorem nscHyperspace_subset_ncHyperspace : nscHyperspace X n ⊆ ncHyperspace X n :=
  fun _ hA ↦ mem_ncHyperspace_iff_or_isDegQ7.mpr
    ((mem_nscHyperspace_iff.mp hA).imp id IsDegQ6.isDegQ7)
theorem ccHyperspace_subset_nboHyperspace : ccHyperspace X n ⊆ nboHyperspace X n :=
  fun _ hA ↦ mem_nboHyperspace_iff.mpr ((mem_ccHyperspace_iff.mp hA).imp id IsDegQ1.isDegQo)
theorem nboHyperspace_subset_nbStarHyperspace : nboHyperspace X n ⊆ nbStarHyperspace X n :=
  fun _ hA ↦ mem_nbStarHyperspace_iff.mpr ((mem_nboHyperspace_iff.mp hA).imp id IsDegQo.isDegQ4)
theorem nbStarHyperspace_subset_nbHyperspace_succ :
    nbStarHyperspace X n ⊆ nbHyperspace X (n + 1) :=
  fun _ hA ↦ mem_nbHyperspace_iff.mpr
    ((mem_nbStarHyperspace_iff.mp hA).imp id IsDegQ4.isDegQ3_succ)

/-- Main linear chain of hyperspace inclusions (`\label{contentions}` part 2). -/
theorem contentions_chain (n : ℕ) :
    ccHyperspace X n ⊆ nwcHyperspace X n ∧ nwcHyperspace X n ⊆ nbHyperspace X n ∧
    nbHyperspace X n ⊆ nbStarHyperspace X n ∧ nbStarHyperspace X n ⊆ shoreHyperspace X n ∧
    shoreHyperspace X n ⊆ nscHyperspace X n ∧ nscHyperspace X n ⊆ ncHyperspace X n :=
  ⟨ccHyperspace_subset_nwcHyperspace, nwcHyperspace_subset_nbHyperspace,
    nbHyperspace_subset_nbStarHyperspace, nbStarHyperspace_subset_shoreHyperspace,
    shoreHyperspace_subset_nscHyperspace, nscHyperspace_subset_ncHyperspace⟩

/-- Combined statement of all four hyperspace containment relations in `\label{contentions}`. -/
theorem contentions (n : ℕ) :
    (∀ H : NonCutFamily, nonCutHyperspace X H n ⊆ nonCutHyperspace X H (n + 1)) ∧
    (ccHyperspace X n ⊆ nwcHyperspace X n ∧ nwcHyperspace X n ⊆ nbHyperspace X n ∧
      nbHyperspace X n ⊆ nbStarHyperspace X n ∧ nbStarHyperspace X n ⊆ shoreHyperspace X n ∧
      shoreHyperspace X n ⊆ nscHyperspace X n ∧ nscHyperspace X n ⊆ ncHyperspace X n) ∧
    (ccHyperspace X n ⊆ nboHyperspace X n ∧ nboHyperspace X n ⊆ nbStarHyperspace X n) ∧
    nbStarHyperspace X n ⊆ nbHyperspace X (n + 1) :=
  ⟨fun H ↦ nonCutHyperspace_subset_succ H n, contentions_chain n,
    ⟨ccHyperspace_subset_nboHyperspace, nboHyperspace_subset_nbStarHyperspace⟩,
    nbStarHyperspace_subset_nbHyperspace_succ⟩

theorem ccHyperspace_subset_nonCutHyperspace (H : NonCutFamily) (n : ℕ) :
    ccHyperspace X n ⊆ nonCutHyperspace X H n := fun _ hA ↦
  (mem_nonCutHyperspace_iff H).mpr <| (mem_ccHyperspace_iff.mp hA).imp id fun h ↦ by
    cases H; exacts [h, h.isDegQ2, h.isDegQ2.isDegQ3, h.isDegQo, h.isDegQo.isDegQ4,
      h.isDegQo.isDegQ4.isDegQ5, h.isDegQo.isDegQ4.isDegQ5.isDegQ6,
      h.isDegQo.isDegQ4.isDegQ5.isDegQ6.isDegQ7]
theorem nonCutHyperspace_subset_ncHyperspace (H : NonCutFamily) (n : ℕ) :
    nonCutHyperspace X H n ⊆ ncHyperspace X n := fun _ hA ↦
  mem_ncHyperspace_iff_or_isDegQ7.mpr <| ((mem_nonCutHyperspace_iff H).mp hA).imp id fun h ↦ by
    cases H; exacts [h.isDegQ2.isDegQ3.isDegQ4.isDegQ5.isDegQ6.isDegQ7,
      h.isDegQ3.isDegQ4.isDegQ5.isDegQ6.isDegQ7, h.isDegQ4.isDegQ5.isDegQ6.isDegQ7,
      h.isDegQ4.isDegQ5.isDegQ6.isDegQ7, h.isDegQ5.isDegQ6.isDegQ7, h.isDegQ6.isDegQ7,
      h.isDegQ7, h]
end RestrictAndContentions

section MainResults
private lemma ncard_range_le_card {ι α : Type*} [Fintype ι] (f : ι → α) :
    (range f).ncard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (Set.ncard_image_le (toFinite univ)).trans (by simp)
private lemma singleton_of_ncard_le_one {α : Type*} {B : Set α} (h1 : B.Nonempty) (h2 : B.Finite)
    (h3 : B.ncard ≤ 1) : ∃ b : α, B = {b} :=
  Set.ncard_eq_one.mp (le_antisymm h3 ((Set.ncard_pos h2).mpr h1))
private noncomputable def connectedComponentHomeomorphConnectedComponentIn
    {W : Type*} [TopologicalSpace W] {S : Set W} {x : W} (hx : x ∈ S) :
    ↥(connectedComponent (⟨x, hx⟩ : S)) ≃ₜ ↥(connectedComponentIn S x) :=
  ((Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
    (Homeomorph.setCongr (by rw [connectedComponentIn_eq_image hx]; ext w; simp))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma isContinuum_union_local {K L : Set Y} (hK : IsContinuum K) (hL : IsContinuum L)
    (hKL : (K ∩ L).Nonempty) : IsContinuum (K ∪ L) :=
  ⟨hK.nonempty.mono subset_union_left, hK.isCompact.union hL.isCompact,
    hK.nonempty.mono subset_union_left, hK.isPreconnected.union' hKL hL.isPreconnected⟩

private lemma isOpen_connectedComponent_of_finite [Finite (ConnectedComponents Y)] (y : Y) :
    IsOpen (connectedComponent y) := by
  have : DiscreteTopology (ConnectedComponents Y) := Finite.instDiscreteTopology
  have heq : connectedComponent y = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk y} :=
    Set.ext fun _ ↦ ⟨ConnectedComponents.coe_eq_coe'.mpr, ConnectedComponents.coe_eq_coe'.mp⟩
  exact heq ▸ (isOpen_discrete _).preimage ConnectedComponents.continuous_coe

/-- Forward inclusion `CC_{2^X} ⊆ ⋃_{n ≥ 1} CC_n(X)` holds in any topological space. -/
theorem colocalclosed_subset :
    ccClosedHyperspace X ⊆ ⋃ (n : ℕ) (_ : 1 ≤ n), ccHyperspace X n := by
  intro A hA; rcases mem_ccClosedHyperspace_iff.mp hA with hAu | ⟨B, hBA, hcov⟩
  · exact mem_iUnion₂.mpr ⟨1, le_rfl, mem_ccHyperspace_iff.mpr (Or.inl hAu)⟩
  · choose D hD_cont hD_sub h_int hDB using fun y : ↥(A : Set X)ᶜ ↦ hcov y.1 y.2
    obtain ⟨t, ht_cov⟩ := B.isCompact.elim_finite_subcover (fun y ↦ interior (D y))
      (fun _ ↦ isOpen_interior) fun b hb ↦
        mem_iUnion.mpr ⟨⟨b, disjoint_left.mp hBA hb⟩, h_int ⟨b, disjoint_left.mp hBA hb⟩⟩
    let pick : ↥(A : Set X)ᶜ → X := fun y ↦ (hDB y).some
    have ht_ne : t.Nonempty := by
      by_contra ht_e; rw [Finset.not_nonempty_iff_eq_empty.mp ht_e] at ht_cov
      exact B.nonempty.elim fun b hb ↦ by simpa using ht_cov hb
    have hB₀_sub : pick '' (t : Set ↥(A : Set X)ᶜ) ⊆ (A : Set X)ᶜ := by
      rintro _ ⟨y, -, rfl⟩; exact disjoint_left.mp hBA (hDB y).some_mem.2
    let B' : Set ↥(A : Set X)ᶜ := (Subtype.val : ↥(A : Set X)ᶜ → X) ⁻¹' (pick '' t)
    have hB'_card : B'.ncard ≤ t.card := by
      rw [← Set.ncard_image_of_injective B' Subtype.val_injective, Subtype.image_preimage_coe,
        inter_eq_right.mpr hB₀_sub]
      exact (Set.ncard_image_le t.finite_toSet).trans (by rw [ncard_coe_finset])
    refine mem_iUnion₂.mpr ⟨t.card, ht_ne.card_pos, mem_ccHyperspace_iff.mpr (Or.inr
      (isDegQ1_iff.mpr ⟨B', let ⟨b, hb⟩ := ht_ne.to_set.image pick; ⟨⟨b, hB₀_sub hb⟩, hb⟩,
        (t.finite_toSet.image pick).preimage Subtype.val_injective.injOn, hB'_card, fun z ↦ ?_⟩))⟩
    obtain ⟨y, hy_t, hy_b⟩ := mem_iUnion₂.mp (ht_cov (hDB z).some_mem.2)
    exact ⟨Subtype.val ⁻¹' (D z ∪ D y), (isContinuum_preimage_val_iff
      (union_subset (hD_sub z) (hD_sub y))).mpr (isContinuum_union_local (hD_cont z) (hD_cont y)
        ⟨pick z, (hDB z).some_mem.1, interior_subset hy_b⟩),
      mem_interior.mpr ⟨Subtype.val ⁻¹' interior (D z ∪ D y), preimage_mono interior_subset,
        isOpen_interior.preimage continuous_subtype_val, interior_mono subset_union_left (h_int z)⟩,
      ⟨⟨pick y, hB₀_sub ⟨y, hy_t, rfl⟩⟩, ⟨y, hy_t, rfl⟩, Or.inr (hDB y).some_mem.1⟩⟩

/-- Union characterization of `ccClosedHyperspace`. -/
theorem colocalclosed [T2Space X] :
    ccClosedHyperspace X = ⋃ (n : ℕ) (_ : 1 ≤ n), ccHyperspace X n := by
  refine Subset.antisymm colocalclosed_subset fun A hA ↦ ?_
  obtain ⟨n, -, hAn⟩ := mem_iUnion₂.mp hA; rw [mem_ccClosedHyperspace_iff]
  refine (mem_ccHyperspace_iff.mp hAn).imp id fun hQ1 ↦ ?_
  obtain ⟨B, hB_ne, hB_fin, hBA, -, hcov⟩ :=
    (isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mp hQ1
  exact ⟨⟨⟨B, hB_fin.isCompact⟩, hB_ne⟩, disjoint_compl_left.mono_left hBA, fun y hy ↦
    let ⟨D, hD_cont, hD_sub, hy_int, hBD⟩ := hcov y hy
    ⟨D, hD_cont, hD_sub, hy_int, by rwa [inter_comm]⟩⟩

/-- In a connected space, degree $n$-$Q1$ collapses to $1$-$Q1$. -/
theorem isDegQ1_one_of_connectedSpace [ConnectedSpace Y] {n : ℕ} (h : IsDegQ1 Y n) :
    IsDegQ1 Y 1 := by
  obtain ⟨B, hB_ne, -, -, hB⟩ := isDegQ1_iff.mp h
  let X_ : Y → Set Y := fun b ↦ {y | ∃ D : Set Y, IsContinuum D ∧ b ∈ D ∧ y ∈ interior D}
  have hX_open : ∀ b, IsOpen (X_ b) := fun b ↦ isOpen_iff_forall_mem_open.mpr
    fun y ⟨D, hD, hb, hy⟩ ↦ ⟨interior D, fun _ hz ↦ ⟨D, hD, hb, hz⟩, isOpen_interior, hy⟩
  have hX_sub : ∀ {b c}, (X_ b ∩ X_ c).Nonempty → X_ c ⊆ X_ b := by
    rintro b c ⟨y, ⟨D, hD, hbD, hyD⟩, ⟨E, hE, hcE, hyE⟩⟩ z ⟨F, hF, hcF, hzF⟩
    exact ⟨(D ∪ E) ∪ F, isContinuum_union_local (isContinuum_union_local hD hE
      ⟨y, interior_subset hyD, interior_subset hyE⟩) hF ⟨c, Or.inr hcE, hcF⟩,
      Or.inl (Or.inl hbD), interior_mono subset_union_right hzF⟩
  have hX_eq : ∀ {b c}, (X_ b ∩ X_ c).Nonempty → X_ b = X_ c := fun hbc ↦
    Subset.antisymm (hX_sub ⟨hbc.some, hbc.some_mem.2, hbc.some_mem.1⟩) (hX_sub hbc)
  obtain ⟨y₀⟩ := hB_ne.to_subtype; obtain ⟨D₀, hD₀, hy₀, b₀, -, hb₀D₀⟩ := hB y₀.1
  have hcompl : (⋃ c ∈ {c ∈ B | X_ c ≠ X_ b₀}, X_ c) = (X_ b₀)ᶜ := by
    ext z; refine ⟨fun hzV hz₀ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨c, ⟨-, hne⟩, hzc⟩ := mem_iUnion₂.mp hzV; exact hne (hX_eq ⟨z, hzc, hz₀⟩)
    · obtain ⟨D, hD, hy, b, hbB, hbD⟩ := hB z
      exact mem_iUnion₂.mpr ⟨b, ⟨hbB, fun hEq ↦ hz (hEq ▸ ⟨D, hD, hbD, hy⟩)⟩, D, hD, hbD, hy⟩
  have hXb₀ : X_ b₀ = univ := IsClopen.eq_univ
    ⟨isOpen_compl_iff.mp (hcompl ▸ isOpen_biUnion fun c _ ↦ hX_open c), hX_open b₀⟩
    ⟨y₀.1, D₀, hD₀, hb₀D₀, hy₀⟩
  exact isDegQ1_iff.mpr ⟨{b₀}, singleton_nonempty b₀, finite_singleton b₀, (ncard_singleton b₀).le,
    fun y ↦ let ⟨D, hD, hb, hy⟩ := hXb₀.symm ▸ mem_univ y; ⟨D, hD, hy, ⟨b₀, rfl, hb⟩⟩⟩

/-- Lemma `\label{lemaCCn}`: if $A \in CC_n(X)$ and $X \setminus A$ is connected, then
$A \in CC_1(X)$. -/
theorem lemaCCn {A : NonemptyCompacts X} {n : ℕ} (hA : A ∈ ccHyperspace X n)
    (hconn : IsConnected (A : Set X)ᶜ) : A ∈ ccHyperspace X 1 := by
  rw [mem_ccHyperspace_iff] at hA ⊢
  exact hA.imp id fun hQ1 ↦ @isDegQ1_one_of_connectedSpace _ _ (Subtype.connectedSpace hconn) n hQ1

/-- Each connected component of an $n$-$Q1$ space is $1$-$Q1$. -/
theorem isDegQ1_connectedComponent {n : ℕ} (h : IsDegQ1 Y n) (y : Y) :
    IsDegQ1 (connectedComponent y) 1 := by
  obtain ⟨B, -, hB_fin, hB_card, hB⟩ := isDegQ1_iff.mp h
  have : ConnectedSpace (connectedComponent y) :=
    Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨D₀, hD₀, hy₀, b₀, hb₀B, hb₀D₀⟩ := hB y
  let B' : Set (connectedComponent y) := Subtype.val ⁻¹' B
  have hB'_card : B'.ncard ≤ n := by
    rw [← Set.ncard_image_of_injective B' Subtype.val_injective, Subtype.image_preimage_coe]
    exact (Set.ncard_le_ncard inter_subset_right hB_fin).trans hB_card
  refine isDegQ1_one_of_connectedSpace (isDegQ1_iff.mpr
    ⟨B', ⟨⟨b₀, hD₀.isPreconnected.subset_connectedComponent (interior_subset hy₀) hb₀D₀⟩, hb₀B⟩,
      hB_fin.preimage Subtype.val_injective.injOn, hB'_card, fun z ↦ ?_⟩)
  obtain ⟨D, hD, hzD, b, hbB, hbD⟩ := hB z.1
  have hDC : D ⊆ connectedComponent y := (connectedComponent_eq z.2).symm ▸
    hD.isPreconnected.subset_connectedComponent (interior_subset hzD)
  exact ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDC).mpr hD,
    mem_interior.mpr ⟨Subtype.val ⁻¹' interior D, preimage_mono interior_subset,
      isOpen_interior.preimage continuous_subtype_val, hzD⟩, ⟨⟨b, hDC hbD⟩, hbB, hbD⟩⟩

/-- Component-wise $1$-$Q1$ conclusion of `\label{foreachcomp}`. -/
theorem foreachcomp_isDegQ1 {A : NonemptyCompacts X} {n : ℕ} (hA : A ∈ ccHyperspace X n)
    {x : X} (hx : x ∈ (A : Set X)ᶜ) : IsDegQ1 (connectedComponentIn (A : Set X)ᶜ x) 1 :=
  (isDegQ1_congr (connectedComponentHomeomorphConnectedComponentIn hx)).mp <|
    isDegQ1_connectedComponent
      ((mem_ccHyperspace_iff.mp hA).resolve_left fun h ↦ by simp [h] at hx) ⟨x, hx⟩

/-- Theorem `\label{foreachcomp}`: if $A \in CC_n(X)$ and $K$ is a component of $X \setminus A$,
then $A \in CC_1(A \cup K)$. -/
theorem foreachcomp {A : NonemptyCompacts X} {n : ℕ} (hA : A ∈ ccHyperspace X n)
    {x : X} (hx : x ∈ (A : Set X)ᶜ) :
    let K := connectedComponentIn (A : Set X)ᶜ x
    restrictNonemptyCompacts A K ∈ ccHyperspace ↥((A : Set X) ∪ K) 1 := by
  intro K; rw [← nonCutHyperspace_cc, restrictNonemptyCompacts_mem_nonCutHyperspace_one_iff .cc
    (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hx⟩, NonCutFamily.isDeg_cc]
  exact foreachcomp_isDegQ1 hA hx

private lemma inj_of_surj_enatCard {α : Type*} {n : ℕ} [Finite α]
    (hcard : ENat.card (ConnectedComponents Y) = n) (hα : Nat.card α ≤ n)
    {φ : α → ConnectedComponents Y} (hφ : Surjective φ) : Injective φ := by
  have : Finite (ConnectedComponents Y) := ENat.card_lt_top.mp (hcard ▸ WithTop.coe_lt_top n)
  exact (hφ.bijective_of_nat_card_le (by
    rwa [← ENat.toNat_card (ConnectedComponents Y), hcard, ENat.toNat_natCast])).injective
private lemma inter_connectedComponent_singleton {n : ℕ}
    (hcard : ENat.card (ConnectedComponents Y) = n) {B : Set Y} (hB_fin : B.Finite)
    (hB_card : B.ncard ≤ n) (hmeet : ∀ y : Y, (B ∩ connectedComponent y).Nonempty) (y : Y) :
    ∃ b ∈ connectedComponent y, ∀ ⦃b' : Y⦄, b' ∈ B → b' ∈ connectedComponent y → b' = b := by
  have : Finite B := hB_fin.to_subtype
  have hφ_inj := inj_of_surj_enatCard hcard (Nat.card_coe_set_eq B ▸ hB_card)
    (φ := fun b : B ↦ ConnectedComponents.mk b.1) fun c ↦ by
      obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨b, hbB, hbw⟩ := hmeet w; exact ⟨⟨b, hbB⟩, ConnectedComponents.coe_eq_coe'.mpr hbw⟩
  obtain ⟨b₀, hb₀B, hb₀y⟩ := hmeet y
  exact ⟨b₀, hb₀y, fun b' hb'B hb'y ↦ congrArg Subtype.val <| hφ_inj (a₁ := ⟨b', hb'B⟩)
    (a₂ := ⟨b₀, hb₀B⟩) (ConnectedComponents.coe_eq_coe'.mpr <| by
      rw [connectedComponent_eq hb₀y] at hb'y; exact hb'y)⟩
private lemma compact_preimage_component {n : ℕ} (hcard : ENat.card (ConnectedComponents Y) = n)
    {D : Set Y} (hD_comp : IsCompact D) (hD_card : ENat.card (ConnectedComponents D) ≤ n)
    (hD_meet : ∀ c : ConnectedComponents Y, (D ∩ ConnectedComponents.mk ⁻¹' {c}).Nonempty)
    (y : Y) : let D' : Set (connectedComponent y) := Subtype.val ⁻¹' D
      D'.Nonempty ∧ IsCompact D' ∧ ENat.card (ConnectedComponents D') ≤ 1 := by
  intro D'
  have : Finite (ConnectedComponents D) :=
    ENat.card_lt_top.mp (hD_card.trans_lt (WithTop.coe_lt_top n))
  have hφ_inj := inj_of_surj_enatCard hcard
    (ENat.toNat_card (ConnectedComponents D) ▸ ENat.toNat_le_of_le_natCast hD_card)
    (φ := continuous_subtype_val.connectedComponentsMap) fun c ↦ let ⟨d, hdD, hdc⟩ := hD_meet c
      ⟨ConnectedComponents.mk ⟨d, hdD⟩, mem_singleton_iff.mp (mem_preimage.mp hdc)⟩
  obtain ⟨d₀, hd₀D, hd₀y⟩ := hD_meet (ConnectedComponents.mk y)
  have hd₀_mem : d₀ ∈ connectedComponent y :=
    ConnectedComponents.coe_eq_coe'.mp (mem_singleton_iff.mp (mem_preimage.mp hd₀y))
  have hDc : IsConnected (D ∩ connectedComponent y) :=
    (Subset.antisymm
      (fun d ⟨hdD, hdC⟩ ↦ ⟨⟨d, hdD⟩, ConnectedComponents.coe_eq_coe'.mp (hφ_inj
        (ConnectedComponents.coe_eq_coe'.mpr ((connectedComponent_eq hd₀_mem).symm ▸ hdC))), rfl⟩)
      (by rintro _ ⟨d, hd, rfl⟩; exact ⟨d.2, (connectedComponent_eq hd₀_mem) ▸
            continuous_subtype_val.mapsTo_connectedComponent ⟨d₀, hd₀D⟩ hd⟩) :
      D ∩ connectedComponent y = Subtype.val '' connectedComponent (⟨d₀, hd₀D⟩ : D)) ▸
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hD'_img : (Subtype.val : connectedComponent y → Y) '' D' = D ∩ connectedComponent y := by
    rw [Subtype.image_preimage_coe, inter_comm]
  exact ⟨let ⟨d, hdD, hdC⟩ := hDc.nonempty; ⟨⟨d, hdC⟩, hdD⟩,
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (hD'_img ▸ hD_comp.inter_right isClosed_connectedComponent),
    by rw [← enatCard_connectedComponents_image_val D', hD'_img]
       exact (enatCard_connectedComponents_eq_one_iff_isConnected.mpr hDc).le⟩

private def degHit (useInt : Bool) {W : Type*} [TopologicalSpace W] (D : Set W) : Set W :=
  if useInt then interior D else D
private lemma degHit_sub (useInt : Bool) {W : Type*} [TopologicalSpace W] (D : Set W) :
    degHit useInt D ⊆ D := by cases useInt <;> simp [degHit, interior_subset]
private lemma mem_degHit_preimage {S D : Set Y} (hS : IsOpen S) (hDS : D ⊆ S) (useInt : Bool)
    {x : S} (hx : (x : Y) ∈ degHit useInt D) :
    x ∈ degHit useInt ((Subtype.val : S → Y) ⁻¹' D) := by
  cases useInt; exacts [hx, (mem_interior_preimage_val_iff hS hDS).mpr hx]
private lemma mem_degHit_image {S : Set Y} (hS : IsOpen S) {D : Set S} (useInt : Bool)
    {x : S} (hx : x ∈ degHit useInt D) :
    (x : Y) ∈ degHit useInt ((Subtype.val : S → Y) '' D) := by
  cases useInt; exacts [⟨x, hx, rfl⟩, (mem_interior_iff_val_mem_interior_image hS).mp hx]
private def degQuery (isPt : Bool) (W : Type*) [TopologicalSpace W] : Type _ :=
  match isPt with | true => W | false => {U : Set W // IsOpen U ∧ U.Nonempty}
private def degRel (isPt useInt : Bool) {W : Type*} [TopologicalSpace W]
    (q : degQuery isPt W) (B D : Set W) : Prop :=
  match isPt with
  | true => q ∈ degHit useInt D ∧ (B ∩ D).Nonempty
  | false => (B ∩ degHit useInt D).Nonempty ∧ (degHit useInt D ∩ q.1).Nonempty
private lemma isDeg_finSet_iff_aux {W : Type*} [TopologicalSpace W] {m : ℕ} (isPt useInt : Bool) :
    (match isPt, useInt with
      | true, true => IsDegQ1 W m | true, false => IsDegQ2 W m
      | false, true => IsDegQo W m | false, false => IsDegQ4 W m) ↔
    ∃ B : Set W, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ m ∧ ∀ q, ∃ D : Set W,
      IsContinuum D ∧ degRel isPt useInt q B D := by
  cases isPt <;> cases useInt <;> simp [degQuery, degRel, degHit, and_imp]
private lemma isDeg_shore_nsc_iff_aux {W : Type*} [TopologicalSpace W] {m : ℕ}
    [Nonempty W] (isShore : Bool) :
    (if isShore then IsDegQ5 W m else IsDegQ6 W m) ↔
      ∀ {k : ℕ} (U : Fin k → Set W), (isShore = true ∨ k = m + 1) →
        (∀ i, IsOpen (U i) ∧ (U i).Nonempty) →
        ∃ D : Set W, D.Nonempty ∧ IsCompact D ∧ ENat.card (ConnectedComponents D) ≤ m ∧
          ∀ i, (D ∩ U i).Nonempty := by
  cases isShore
  · simp only [Bool.false_eq_true, false_or, isDegQ6_iff, ‹Nonempty W›, true_and]
    exact ⟨fun h _ U hk hU ↦ by subst hk; exact h U hU, fun h U hU ↦ h U rfl hU⟩
  · simp only [ite_true, true_or, isDegQ5_iff_fin, ‹Nonempty W›, true_and]
    exact ⟨fun h _ U _ hU ↦ h U hU, fun h _ U hU ↦ h U trivial hU⟩

private lemma isDeg_iff_forall_connectedComponent (H : NonCutFamily) {n : ℕ} (hn : 1 ≤ n)
    (hcard : ENat.card (ConnectedComponents Y) = n) :
    H.IsDeg Y n ↔ ∀ y : Y, H.IsDeg (connectedComponent y) 1 := by
  classical
  have : Finite (ConnectedComponents Y) := ENat.card_lt_top.mp (hcard ▸ WithTop.coe_lt_top n)
  have : DiscreteTopology (ConnectedComponents Y) := Finite.instDiscreteTopology
  let _ : Fintype (ConnectedComponents Y) := Fintype.ofFinite _
  have : Nonempty Y := ConnectedComponents.nonempty_iff_nonempty.mp <|
    (ENat.one_le_card_iff_nonempty _).mp (hcard ▸ Nat.one_le_cast.mpr hn)
  have hFcard : Fintype.card (ConnectedComponents Y) = n := by
    simpa [ENat.card_eq_coe_fintype_card] using hcard
  have hC_open := isOpen_connectedComponent_of_finite (Y := Y)
  have hC_ne : ∀ y : Y, Nonempty (connectedComponent y) := fun y ↦ ⟨⟨y, mem_connectedComponent⟩⟩
  choose rep hrep_eq using ConnectedComponents.surjective_coe (α := Y)
  have mk_trans : ∀ {a : Y} {c : ConnectedComponents Y}, ConnectedComponents.mk a = c →
      a ∈ connectedComponent (rep c) := fun h ↦
    ConnectedComponents.coe_eq_coe'.mp (h.trans (hrep_eq _).symm)
  have hfinSet : ∀ (isPt useInt : Bool),
      (match isPt, useInt with
        | true, true => IsDegQ1 Y n | true, false => IsDegQ2 Y n
        | false, true => IsDegQo Y n | false, false => IsDegQ4 Y n) ↔
      ∀ y : Y, match isPt, useInt with
        | true, true => IsDegQ1 (connectedComponent y) 1
        | true, false => IsDegQ2 (connectedComponent y) 1
        | false, true => IsDegQo (connectedComponent y) 1
        | false, false => IsDegQ4 (connectedComponent y) 1 := fun isPt useInt ↦ by
    simp only [isDeg_finSet_iff_aux]; refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨B, -, hB_fin, hB_card, hB⟩ := h
      obtain ⟨b, hbC, hb_eq⟩ := inter_connectedComponent_singleton hcard hB_fin hB_card (fun w ↦ by
        cases isPt
        · obtain ⟨D, hD, ⟨b, hbB, hbD⟩, ⟨u, huD, huC⟩⟩ :=
            hB ⟨connectedComponent w, hC_open w, w, mem_connectedComponent⟩
          exact ⟨b, hbB, (connectedComponent_eq huC) ▸ hD.isPreconnected.subset_connectedComponent
            (degHit_sub useInt D huD) (degHit_sub useInt D hbD)⟩
        · obtain ⟨D, hD, hwD, b, hbB, hbD⟩ := hB w
          exact ⟨b, hbB, hD.isPreconnected.subset_connectedComponent (degHit_sub useInt D hwD) hbD⟩
        ) y
      refine ⟨{⟨b, hbC⟩}, singleton_nonempty _, finite_singleton _, (ncard_singleton _).le,
        fun q ↦ ?_⟩
      cases isPt
      · obtain ⟨D, hD, ⟨b', hb'B, hb'D⟩, ⟨_, huD, u, huU, rfl⟩⟩ := hB ⟨Subtype.val '' q.1,
          (hC_open y).isOpenMap_subtype_val _ q.2.1, q.2.2.image _⟩
        have hDC : D ⊆ connectedComponent y := (connectedComponent_eq u.2) ▸
          hD.isPreconnected.subset_connectedComponent (degHit_sub useInt D huD)
        exact ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDC).mpr hD, ⟨⟨b, hbC⟩, rfl,
          mem_degHit_preimage (hC_open y) hDC useInt
            (hb_eq hb'B (hDC (degHit_sub useInt D hb'D)) ▸ hb'D)⟩,
          ⟨u, mem_degHit_preimage (hC_open y) hDC useInt huD, huU⟩⟩
      · obtain ⟨D, hD, hzD, b', hb'B, hb'D⟩ := hB q.1
        have hDC : D ⊆ connectedComponent y := (connectedComponent_eq q.2) ▸
          hD.isPreconnected.subset_connectedComponent (degHit_sub useInt D hzD)
        exact ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDC).mpr hD,
          mem_degHit_preimage (hC_open y) hDC useInt hzD,
          ⟨⟨b, hbC⟩, rfl, hb_eq hb'B (hDC hb'D) ▸ hb'D⟩⟩
    · choose b hb using fun c ↦
        let ⟨_, p1, p2, p3, hB⟩ := h (rep c); let ⟨b, hBb⟩ := singleton_of_ncard_le_one p1 p2 p3
        show ∃ b : connectedComponent (rep c), ∀ q, ∃ D, IsContinuum D ∧
          degRel isPt useInt q {b} D from ⟨b, fun q ↦ by rw [← hBb]; exact hB q⟩
      refine ⟨range (fun c ↦ (b c).1), ⟨(b (ConnectedComponents.mk ‹Nonempty Y›.some)).1, _, rfl⟩,
        finite_range _, (ncard_range_le_card _).trans hFcard.le, fun q ↦ ?_⟩
      cases isPt
      · obtain ⟨u, huU⟩ := q.2.2
        obtain ⟨D, hD, ⟨_, hxb, hbD⟩, ⟨v, hvD, hvU⟩⟩ := hb (ConnectedComponents.mk u)
          ⟨Subtype.val ⁻¹' q.1, q.2.1.preimage continuous_subtype_val, ⟨⟨u, mk_trans rfl⟩, huU⟩⟩
        exact ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD,
          ⟨_, ⟨_, rfl⟩, mem_degHit_image (hC_open _) useInt (mem_singleton_iff.mp hxb ▸ hbD)⟩,
          ⟨v.1, mem_degHit_image (hC_open _) useInt hvD, hvU⟩⟩
      · obtain ⟨D, hD, hzD, _, hxb, hbD⟩ := hb (ConnectedComponents.mk q) ⟨q, mk_trans rfl⟩
        exact ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD,
          mem_degHit_image (hC_open _) useInt hzD,
          ⟨_, ⟨_, rfl⟩, _, mem_singleton_iff.mp hxb ▸ hbD, rfl⟩⟩
  have hshore_nsc : ∀ (isShore : Bool),
      (if isShore then IsDegQ5 Y n else IsDegQ6 Y n) ↔
      ∀ y : Y, if isShore then IsDegQ5 (connectedComponent y) 1
        else IsDegQ6 (connectedComponent y) 1 := fun isShore ↦ by
    refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
    · let _ := hC_ne y; rw [isDeg_shore_nsc_iff_aux] at h ⊢; intro k U hk hU
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨{⟨y, mem_connectedComponent⟩}, singleton_nonempty _, isCompact_singleton,
          by rw [Nat.cast_one, enatCard_connectedComponents_le_one_iff_isPreconnected]
             exact isPreconnected_singleton, fun i ↦ Fin.elim0 i⟩
      · let c₀ := ConnectedComponents.mk y
        have : Unique {c : ConnectedComponents Y // c = c₀} :=
          ⟨⟨⟨c₀, rfl⟩⟩, fun ⟨_, hc⟩ ↦ Subtype.ext hc⟩
        have hcompl_card : Fintype.card {c : ConnectedComponents Y // c ≠ c₀} = n - 1 := by
          rw [Fintype.card_subtype_compl (fun c ↦ c = c₀), hFcard, Fintype.card_unique]
        let e : Fin (k + (n - 1)) ≃ Fin k ⊕ {c : ConnectedComponents Y // c ≠ c₀} :=
          (Fintype.equivFinOfCardEq (by simp [hcompl_card])).symm
        let V : Fin (k + (n - 1)) → Set Y := fun i ↦ (e i).elim
          (fun j ↦ (Subtype.val : connectedComponent y → Y) '' U j)
          (fun c ↦ ConnectedComponents.mk ⁻¹' {c.1})
        obtain ⟨D, -, hD_comp, hD_card, hD_hit⟩ := h V (hk.imp id fun hk2 ↦ by omega) fun i ↦ by
          dsimp only [V]; cases e i with
          | inl j => exact ⟨(hC_open y).isOpenMap_subtype_val _ (hU j).1, (hU j).2.image _⟩
          | inr c => exact ⟨(isOpen_discrete _).preimage ConnectedComponents.continuous_coe,
              ⟨rep c.1, hrep_eq c.1⟩⟩
        obtain ⟨hD'_ne, hD'_comp, hD'_card⟩ := compact_preimage_component hcard hD_comp hD_card
          (fun c ↦ by
            by_cases hcc₀ : c = c₀
            · obtain ⟨d, hdD, u, -, hdu⟩ :=
                by simpa [V] using hD_hit (e.symm (Sum.inl ⟨0, Nat.pos_of_ne_zero hk0⟩))
              exact ⟨d, hdD, hdu ▸ hcc₀.symm ▸ ConnectedComponents.coe_eq_coe'.mpr u.2⟩
            · obtain ⟨d, hdD, hdc⟩ := by simpa [V] using hD_hit (e.symm (Sum.inr ⟨c, hcc₀⟩))
              exact ⟨d, hdD, hdc⟩) y
        refine ⟨_, hD'_ne, hD'_comp, hD'_card, fun j ↦ ?_⟩
        obtain ⟨_, hdD, u, huU, rfl⟩ := by simpa [V] using hD_hit (e.symm (Sum.inl j))
        exact ⟨u, hdD, huU⟩
    · rw [isDeg_shore_nsc_iff_aux]; intro k U hk hU
      cases isShore
      · obtain rfl : k = n + 1 := hk.resolve_left Bool.false_ne_true
        let u : Fin (n + 1) → Y := fun i ↦ (hU i).2.some
        obtain ⟨i, j, hij, hmk⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun m : Fin (n + 1) ↦ ConnectedComponents.mk (u m)) (by simp [hFcard])
        let c₀ := ConnectedComponents.mk (u i); let _ := hC_ne (rep c₀)
        obtain ⟨D₀, hD₀_ne, hD₀_comp, hD₀_card, hD₀_hit⟩ :=
          (isDeg_shore_nsc_iff_aux false).mp (h (rep c₀))
            ![Subtype.val ⁻¹' U i, Subtype.val ⁻¹' U j] (Or.inr rfl)
            (Fin.forall_fin_two.mpr ⟨⟨(hU i).1.preimage continuous_subtype_val,
              ⟨⟨u i, mk_trans rfl⟩, (hU i).2.some_mem⟩⟩, ⟨(hU j).1.preimage continuous_subtype_val,
              ⟨⟨u j, mk_trans hmk.symm⟩, (hU j).2.some_mem⟩⟩⟩)
        let S : Finset (Fin (n + 1)) := (Finset.univ.erase i).erase j
        have hT_card : (insert none (S.image some)).card ≤ n := by
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective S (fun _ _ h ↦ Option.some.inj h),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
        refine ⟨⋃ p ∈ insert none (S.image some),
            Option.elim' (Subtype.val '' D₀) (fun m ↦ {u m}) p,
          (hD₀_ne.image _).mono (subset_biUnion_of_mem (Finset.mem_insert_self _ _)),
          (insert none (S.image some)).finite_toSet.isCompact_biUnion (fun p _ ↦ by
            cases p; exacts [hD₀_comp.image continuous_subtype_val, isCompact_singleton]),
          enatCard_connectedComponents_biUnion_finset_le _ hT_card (fun p _ ↦ by
            cases p
            · exact IsConnected.image ⟨hD₀_ne,
                enatCard_connectedComponents_le_one_iff_isPreconnected.mp
                  (by simpa using hD₀_card)⟩ _ continuous_subtype_val.continuousOn
            · exact isConnected_singleton), fun m ↦ ?_⟩
        by_cases hmi : m = i
        · subst hmi; obtain ⟨d, hdD, hdU⟩ := hD₀_hit 0
          exact ⟨d.1, mem_iUnion₂.mpr ⟨none, Finset.mem_insert_self _ _, ⟨d, hdD, rfl⟩⟩, hdU⟩
        · by_cases hmj : m = j
          · subst hmj; obtain ⟨d, hdD, hdU⟩ := hD₀_hit 1
            exact ⟨d.1, mem_iUnion₂.mpr ⟨none, Finset.mem_insert_self _ _, ⟨d, hdD, rfl⟩⟩, hdU⟩
          · exact ⟨u m, mem_iUnion₂.mpr ⟨some m, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩⟩)), rfl⟩,
              (hU m).2.some_mem⟩
      · choose D hD_ne hD_comp hD_card hD_hit using fun c ↦
          (isDegQ5_iff.mp (by simpa only [ite_true] using h (rep c))).2
            ((fun V ↦ (Subtype.val : connectedComponent (rep c) → Y) ⁻¹' V) ''
              {V ∈ range U | (V ∩ connectedComponent (rep c)).Nonempty})
            (((finite_range U).sep _).image _)
            (by rintro _ ⟨_, ⟨⟨i, rfl⟩, u, huU, huC⟩, rfl⟩
                exact ⟨(hU i).1.preimage continuous_subtype_val, ⟨⟨u, huC⟩, huU⟩⟩)
        refine ⟨⋃ c, Subtype.val '' D c,
          let ⟨d, hd⟩ := hD_ne (ConnectedComponents.mk ‹Nonempty Y›.some)
          ⟨d.1, mem_iUnion.mpr ⟨_, ⟨d, hd, rfl⟩⟩⟩,
          isCompact_iUnion fun c ↦ (hD_comp c).image continuous_subtype_val, ?_, fun i ↦ ?_⟩
        · rw [show (⋃ c, Subtype.val '' D c) =
            ⋃ c ∈ (Finset.univ : Finset (ConnectedComponents Y)), Subtype.val '' D c by simp]
          exact enatCard_connectedComponents_biUnion_finset_le _ (by simp [hFcard]) fun c _ ↦
            IsConnected.image ⟨hD_ne c, enatCard_connectedComponents_le_one_iff_isPreconnected.mp
              (by simpa using hD_card c)⟩ _ continuous_subtype_val.continuousOn
        · obtain ⟨u, huU⟩ := (hU i).2
          obtain ⟨v, hvD, hvU⟩ := hD_hit (ConnectedComponents.mk u) _
            ⟨U i, ⟨⟨i, rfl⟩, u, huU, mk_trans rfl⟩, rfl⟩
          exact ⟨v.1, mem_iUnion.mpr ⟨_, ⟨v, hvD, rfl⟩⟩, hvU⟩
  cases H
  · simpa [NonCutFamily.isDeg_cc] using hfinSet true true
  · simpa [NonCutFamily.isDeg_nwc] using hfinSet true false
  · simp only [NonCutFamily.isDeg_nb]; refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨-, hQ3⟩ := isDegQ3_iff.mp h; refine isDegQ3_iff.mpr ⟨hC_ne y, fun z ↦ ?_⟩
      obtain ⟨B, -, hB_fin, hB_card, hzB, hB⟩ := hQ3 z.1
      obtain ⟨b, -, hb_eq⟩ := inter_connectedComponent_singleton hcard hB_fin hB_card (fun w ↦
        let ⟨D, hD, ⟨b, hbB, hbD⟩, ⟨u, huD, huC⟩⟩ :=
          hB (connectedComponent w) (hC_open w) ⟨w, mem_connectedComponent⟩
        ⟨b, hbB, (connectedComponent_eq huC) ▸
          hD.isPreconnected.subset_connectedComponent huD hbD⟩) y
      refine ⟨{z}, singleton_nonempty z, finite_singleton z, (ncard_singleton z).le, rfl,
        fun U hUo hUne ↦ ?_⟩
      obtain ⟨D, hD, ⟨b', hb'B, hb'D⟩, ⟨_, huD, u, huU, rfl⟩⟩ :=
        hB (Subtype.val '' U) ((hC_open y).isOpenMap_subtype_val _ hUo) (hUne.image _)
      have hDC : D ⊆ connectedComponent y :=
        (connectedComponent_eq u.2) ▸ hD.isPreconnected.subset_connectedComponent huD
      have hb'z : b' = z.1 := (hb_eq hb'B (hDC hb'D)).trans (hb_eq hzB z.2).symm
      exact ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDC).mpr hD,
        ⟨z, rfl, mem_preimage.mpr (hb'z ▸ hb'D)⟩, ⟨u, huD, huU⟩⟩
    · refine isDegQ3_iff.mpr ⟨‹_›, fun x ↦ ?_⟩
      let f : ConnectedComponents Y → Y := fun c ↦
        if c = ConnectedComponents.mk x then x else rep c
      have hf_mem : ∀ c, ConnectedComponents.mk (f c) = c := fun c ↦ by
        by_cases hcx : c = ConnectedComponents.mk x <;> simp [f, hcx, hrep_eq c]
      refine ⟨range f, ⟨x, ⟨ConnectedComponents.mk x, by simp [f]⟩⟩, finite_range f,
        (ncard_range_le_card _).trans hFcard.le, ⟨ConnectedComponents.mk x, by simp [f]⟩,
        fun U hUo ⟨u, huU⟩ ↦ ?_⟩
      let c := ConnectedComponents.mk u
      obtain ⟨B₀, hB₀_ne, hB₀_fin, hB₀_card, hfcB₀, hB₀⟩ :=
        (isDegQ3_iff.mp (h (rep c))).2 ⟨f c, mk_trans (hf_mem c)⟩
      obtain ⟨b₀, rfl⟩ := singleton_of_ncard_le_one hB₀_ne hB₀_fin hB₀_card
      obtain rfl : b₀ = ⟨f c, mk_trans (hf_mem c)⟩ := (mem_singleton_iff.mp hfcB₀).symm
      obtain ⟨D, hD, ⟨_, hD_b, hD_fc⟩, ⟨v, hvD, hvU⟩⟩ := hB₀ (Subtype.val ⁻¹' U)
        (hUo.preimage continuous_subtype_val) ⟨⟨u, mk_trans rfl⟩, huU⟩
      exact ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD,
        ⟨f c, ⟨c, rfl⟩, ⟨_, (mem_singleton_iff.mp hD_b) ▸ hD_fc, rfl⟩⟩, ⟨v.1, ⟨v, hvD, rfl⟩, hvU⟩⟩
  · simpa [NonCutFamily.isDeg_nbo] using hfinSet false true
  · simpa [NonCutFamily.isDeg_nbStar] using hfinSet false false
  · simpa [NonCutFamily.isDeg_shore] using hshore_nsc true
  · simpa [NonCutFamily.isDeg_nsc] using hshore_nsc false
  · simp only [NonCutFamily.isDeg_nc]
    refine ⟨fun _ y ↦ isDegQ7_iff.mpr ⟨hC_ne y, ?_⟩, fun _ ↦ isDegQ7_iff.mpr ⟨‹_›, hcard.le⟩⟩
    have : ConnectedSpace (connectedComponent y) :=
      Subtype.connectedSpace isConnected_connectedComponent
    rw [Nat.cast_one, ENat.card_le_one_iff_subsingleton]; infer_instance

/-- Theorem `\label{equivcomp}`: if $X \setminus A$ has exactly $n$ connected components, then
$A \in H_n(X)$ iff $A \in H_1(A \cup K)$ for every connected component $K$ of $X \setminus A$. -/
theorem equivcomp (H : NonCutFamily) {A : NonemptyCompacts X} {n : ℕ}
    (hcard : ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) = n) :
    A ∈ nonCutHyperspace X H n ↔ ∀ x ∈ (A : Set X)ᶜ,
      let K := connectedComponentIn (A : Set X)ᶜ x
      restrictNonemptyCompacts A K ∈ nonCutHyperspace ↥((A : Set X) ∪ K) H 1 := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (ConnectedComponents ↥(A : Set X)ᶜ) := (ENat.card_eq_zero_iff_empty _).mp hcard
    have : IsEmpty ↥(A : Set X)ᶜ := isEmpty_iff.mpr fun x ↦ isEmptyElim (ConnectedComponents.mk x)
    simp [mem_nonCutHyperspace_iff, compl_empty_iff.mp (eq_empty_of_isEmpty (A : Set X)ᶜ)]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hne : Nonempty ↥(A : Set X)ᶜ := ConnectedComponents.nonempty_iff_nonempty.mp <|
      (ENat.one_le_card_iff_nonempty _).mp (hcard ▸ Nat.one_le_cast.mpr hn1)
    have hAu : (A : Set X) ≠ univ := fun h ↦ by obtain ⟨x, hx⟩ := hne; simp [h] at hx
    rw [mem_nonCutHyperspace_iff, or_iff_right hAu, isDeg_iff_forall_connectedComponent H hn1 hcard]
    exact ⟨fun h x hx ↦ (restrictNonemptyCompacts_mem_nonCutHyperspace_one_iff H
        (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hx⟩).mpr <|
          (H.isDeg_congr (connectedComponentHomeomorphConnectedComponentIn hx)).mp (h ⟨x, hx⟩),
      fun h y ↦ (H.isDeg_congr (connectedComponentHomeomorphConnectedComponentIn y.2)).mpr <|
        (restrictNonemptyCompacts_mem_nonCutHyperspace_one_iff H
          (connectedComponentIn_subset _ _) ⟨y.1, mem_connectedComponentIn y.2⟩).mp (h y.1 y.2)⟩

private lemma reduce_via_equivcomp {H : NonCutFamily} {A : NonemptyCompacts X} {n : ℕ}
    (hcard : ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ n)
    (hcomp : ∀ x ∈ (A : Set X)ᶜ, let K := connectedComponentIn (A : Set X)ᶜ x
      restrictNonemptyCompacts A K ∈ nonCutHyperspace ↥((A : Set X) ∪ K) H 1) :
    A ∈ nonCutHyperspace X H n :=
  nonCutHyperspace_mono H (ENat.toNat_le_of_le_natCast hcard) <| (equivcomp H
    (ENat.natCast_toNat (hcard.trans_lt (WithTop.coe_lt_top n)).ne_top).symm).mpr hcomp

/-- Theorem `\label{nmenorquem}`: equality $CC_n(X) = H_n(X)$ for $n > 1$ propagates downward to
$CC_m(X) = H_m(X)$ for every $m < n$. -/
theorem nmenorquem {H : NonCutFamily} {n : ℕ} (_hn : 1 < n)
    (hEq : ccHyperspace X n = nonCutHyperspace X H n) {m : ℕ} (hm : m < n) :
    ccHyperspace X m = nonCutHyperspace X H m := by
  refine Subset.antisymm (ccHyperspace_subset_nonCutHyperspace H m) fun A hAm ↦ ?_
  have hAn : A ∈ ccHyperspace X n := hEq ▸ (nonCutHyperspace_mono H (Nat.le_of_lt hm)) hAm
  rw [← nonCutHyperspace_cc]
  exact reduce_via_equivcomp (mem_ncHyperspace_iff.mp (nonCutHyperspace_subset_ncHyperspace H m
    hAm)) fun x hx ↦ by intro K; rw [nonCutHyperspace_cc]; exact foreachcomp hAn hx

/-- Theorem `\label{laultimaref}`: if $\bigcup_{n \ge 1} CC_n(X) = \bigcup_{n \ge 1} H_n(X)$,
then $CC_1(X) = H_1(X)$. -/
theorem laultimaref {H : NonCutFamily}
    (hEq : (⋃ (n : ℕ) (_ : 1 ≤ n), ccHyperspace X n) =
      ⋃ (n : ℕ) (_ : 1 ≤ n), nonCutHyperspace X H n) :
    ccHyperspace X 1 = nonCutHyperspace X H 1 := by
  refine Subset.antisymm (ccHyperspace_subset_nonCutHyperspace H 1) fun A hA1 ↦ ?_
  obtain ⟨m, -, hAm⟩ := mem_iUnion₂.mp (hEq.symm ▸ mem_iUnion₂.mpr ⟨1, le_rfl, hA1⟩)
  have hNC := mem_ncHyperspace_iff.mp (nonCutHyperspace_subset_ncHyperspace H 1 hA1)
  rw [← nonCutHyperspace_cc]
  exact reduce_via_equivcomp hNC fun x hx ↦ by
    intro K; rw [nonCutHyperspace_cc]; exact foreachcomp hAm hx

/-- Theorem `\label{h1=cn1}`: in a compact space, $H_1(X) = NC_1(X)$ implies $H_n(X) = NC_n(X)$
for every $n \in \mathbb{N}$. -/
theorem h1_eq_nc1 [CompactSpace X] {H : NonCutFamily}
    (h1 : nonCutHyperspace X H 1 = ncHyperspace X 1) :
    ∀ n : ℕ, nonCutHyperspace X H n = ncHyperspace X n := fun n ↦ by
  refine Subset.antisymm (nonCutHyperspace_subset_ncHyperspace H n) fun A hA ↦ ?_
  have hcard := mem_ncHyperspace_iff.mp hA
  have : Finite (ConnectedComponents ↥(A : Set X)ᶜ) :=
    ENat.card_lt_top.mp (hcard.trans_lt (WithTop.coe_lt_top n))
  refine reduce_via_equivcomp hcard fun x hx ↦ ?_
  intro K
  obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp
    (isClopen_preimage_connectedComponentIn_of_finite (s := (A : Set X)ᶜ) x).isOpen
  have hKc : Kᶜ = (A : Set X) ∪ Uᶜ := by
    ext z; by_cases hzA : z ∈ (A : Set X)
    · exact ⟨fun _ ↦ Or.inl hzA, fun _ hK ↦ (connectedComponentIn_subset _ _ hK) hzA⟩
    · simp [show z ∈ K ↔ z ∈ U by simpa using (Set.ext_iff.mp hU_eq ⟨z, hzA⟩).symm, hzA]
  let B : NonemptyCompacts X := ⟨⟨Kᶜ, hKc ▸ (A.isCompact.union hUo.isClosed_compl.isCompact)⟩,
    A.nonempty.mono fun a ha hK ↦ (connectedComponentIn_subset _ _ hK) ha⟩
  have hBc : (B : Set X)ᶜ = K := compl_compl K
  have hB_nc1 : B ∈ ncHyperspace X 1 := mem_ncHyperspace_iff.mpr <| by
    rw [Nat.cast_one, enatCard_connectedComponents_le_one_iff_isPreconnected, hBc]
    exact (isConnected_connectedComponentIn_iff.mpr hx).isPreconnected
  have hBu : (B : Set X) ≠ univ := fun h ↦
    (by rw [← hBc, h, compl_univ] : K = ∅).subset (mem_connectedComponentIn hx)
  exact (restrictNonemptyCompacts_mem_nonCutHyperspace_one_iff H
    (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hx⟩).mpr <|
    (H.isDeg_congr (Homeomorph.setCongr hBc)).mp
      (((mem_nonCutHyperspace_iff H).mp (h1 ▸ hB_nc1)).resolve_left hBu)

/-- Fourfold equivalence for $CC_n(X) = NC_n(X)$ in any compact space. -/
theorem ccnncn_tfae_four [CompactSpace X] : List.TFAE
    [ ccHyperspace X 1 = ncHyperspace X 1, ∃ n : ℕ, 1 ≤ n ∧ ccHyperspace X n = ncHyperspace X n
    , ∀ n : ℕ, 1 ≤ n → ccHyperspace X n = ncHyperspace X n
    , (⋃ (n : ℕ) (_ : 1 ≤ n), ccHyperspace X n) = ⋃ (n : ℕ) (_ : 1 ≤ n), ncHyperspace X n ] := by
  tfae_have 1 → 3 := fun h n _ ↦ nonCutHyperspace_cc (X := X) ▸
    h1_eq_nc1 (X := X) (H := .cc) ((nonCutHyperspace_cc (X := X)).symm ▸ h) n
  tfae_have 3 → 2 := fun h ↦ ⟨1, le_rfl, h 1 le_rfl⟩
  tfae_have 2 → 1 := fun ⟨n, hn, hEq⟩ ↦ (eq_or_lt_of_le hn).elim (fun h1 ↦ h1 ▸ hEq) fun hgt ↦
    nonCutHyperspace_nc (X := X) ▸ nmenorquem (X := X) (H := .nc) hgt
      ((nonCutHyperspace_nc (X := X)).symm ▸ hEq) hgt
  tfae_have 3 → 4 := fun h ↦ iUnion₂_congr fun n hn ↦ h n hn
  tfae_have 4 → 1 := fun h ↦ nonCutHyperspace_nc (X := X) ▸ laultimaref (X := X) (H := .nc)
    (by simpa only [nonCutHyperspace_nc (X := X)] using h)
  tfae_finish

/-- Fivefold equivalence `\label{ccnncn}` for $CC_n(X) = NC_n(X)$ in a compact Hausdorff space. -/
theorem ccnncn_tfae [CompactSpace X] [T2Space X] : List.TFAE
    [ ccHyperspace X 1 = ncHyperspace X 1, ∃ n : ℕ, 1 ≤ n ∧ ccHyperspace X n = ncHyperspace X n
    , ∀ n : ℕ, 1 ≤ n → ccHyperspace X n = ncHyperspace X n
    , (⋃ (n : ℕ) (_ : 1 ≤ n), ccHyperspace X n) = ⋃ (n : ℕ) (_ : 1 ≤ n), ncHyperspace X n
    , ccClosedHyperspace X = ⋃ (n : ℕ) (_ : 1 ≤ n), ncHyperspace X n ] := by
  have h4 := ccnncn_tfae_four (X := X)
  tfae_have 1 ↔ 4 := h4 _ (by simp) _ (by simp)
  tfae_have 2 ↔ 4 := h4 _ (by simp) _ (by simp)
  tfae_have 3 ↔ 4 := h4 _ (by simp) _ (by simp)
  tfae_have 4 ↔ 5 := by rw [colocalclosed]
  tfae_finish
end MainResults
end Papers.arxiv_2403_15595
