module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nebojša Elez and Ognjen Papaz,
"On a generalization of compact and connected spaces", arXiv:2404.04203 (v1),
https://arxiv.org/abs/2404.04203v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Compactness.Metacompact
public import Mathlib.Topology.Compactification.StoneCech
public import Papers.arxiv_2404_04203.GCC

import PaperLib.Topology.Compactness.Pseudocompact
import Mathlib.Order.Filter.Ultrafilter.Cardinality

/-!
# Counterexamples for Generalized Compact and Connected (GCC) Spaces

This module formalizes the two counterexamples separating generalized compact and connected (GCC)
spaces from clopen-compact (CLP-compact) spaces and demonstrating the failure of finite-product
stability for GCC spaces from Nebojša Elez and Ognjen Papaz, *On a generalization of compact and
connected spaces* (`arXiv:2404.04203v1`, `main.tex`,
lines 227--234), under standard Lean axioms:

1. **First uncountable ordinal** (`FirstUncountableOrdinal`): the space of countable ordinals
   `[0, ω₁)` is countably compact and therefore a GCC space, whereas its cover by clopen initial
   segments `Set.Iic a` (`a < ω₁`) admits no finite subcover, so `[0, ω₁)` is not CLP-compact.
2. **Novák's subspaces of `StoneCech ℕ`**: via transfinite recursion over all countably infinite
   subsets of `StoneCech ℕ` and the Čech--Pospíšil closure-cardinality theorem on `βℕ`, there exist
   two countably compact (hence GCC) subspaces `novakLeft` and `novakRight` of `StoneCech ℕ`
   containing `Set.range stoneCechUnit` with `novakLeft ∩ novakRight = Set.range stoneCechUnit`,
   such that the diagonal image of `ℕ` in `↥novakLeft × ↥novakRight` is an infinite, open, closed,
   and discrete subset homeomorphic to `ℕ`, witnessing `¬ IsGCCSpace (↥novakLeft × ↥novakRight)`.

## Main declarations

- **First uncountable ordinal (`[0, ω₁)`)**:
  - `Papers.arxiv_2404_04203.isGCCSpace_firstUncountableOrdinal`,
    `Papers.arxiv_2404_04203.isClopen_Iic_firstUncountableOrdinal`,
    `Papers.arxiv_2404_04203.iUnion_Iic_firstUncountableOrdinal`,
    `Papers.arxiv_2404_04203.not_exists_finset_cover_Iic_firstUncountableOrdinal`,
    `Papers.arxiv_2404_04203.not_isCLPCompactSpace_firstUncountableOrdinal`,
    `Papers.arxiv_2404_04203.firstUncountableOrdinal_isGCCSpace_not_isCLPCompactSpace`.
- **Novák's subspaces of `StoneCech ℕ`**:
  - `Papers.arxiv_2404_04203.novakLeft`, `Papers.arxiv_2404_04203.novakRight`,
    `Papers.arxiv_2404_04203.range_stoneCechUnit_subset_novakLeft`,
    `Papers.arxiv_2404_04203.range_stoneCechUnit_subset_novakRight`,
    `Papers.arxiv_2404_04203.stoneCechUnit_mem_novakLeft`,
    `Papers.arxiv_2404_04203.stoneCechUnit_mem_novakRight`,
    `Papers.arxiv_2404_04203.novakLeft_inter_novakRight`,
    `Papers.arxiv_2404_04203.instCountablyCompactSpaceNovakLeft`,
    `Papers.arxiv_2404_04203.instCountablyCompactSpaceNovakRight`,
    `Papers.arxiv_2404_04203.isGCCSpace_novakLeft`,
    `Papers.arxiv_2404_04203.isGCCSpace_novakRight`.
  - `Papers.arxiv_2404_04203.novakDiag`, `Papers.arxiv_2404_04203.novakDiag_def`,
    `Papers.arxiv_2404_04203.fst_val_novakDiag`, `Papers.arxiv_2404_04203.snd_val_novakDiag`,
    `Papers.arxiv_2404_04203.novakDiag_injective`,
    `Papers.arxiv_2404_04203.isOpen_range_novakDiag`,
    `Papers.arxiv_2404_04203.isClosed_range_novakDiag`,
    `Papers.arxiv_2404_04203.isClopen_range_novakDiag`,
    `Papers.arxiv_2404_04203.discreteTopology_range_novakDiag`,
    `Papers.arxiv_2404_04203.isDiscrete_range_novakDiag`,
    `Papers.arxiv_2404_04203.infinite_range_novakDiag`,
    `Papers.arxiv_2404_04203.novakDiagHomeomorph`,
    `Papers.arxiv_2404_04203.coe_novakDiagHomeomorph_apply`,
    `Papers.arxiv_2404_04203.novakDiagHomeomorph_symm_apply_novakDiag`,
    `Papers.arxiv_2404_04203.not_isGCCSpace_novakLeft_prod_novakRight`,
    `Papers.arxiv_2404_04203.exists_novak_subspaces_stoneCech_nat`,
    `Papers.arxiv_2404_04203.exists_isGCCSpace_not_isGCCSpace_prod`.

## Source correspondence

- Example 1 (`main.tex` lines 227--228):
  `Papers.arxiv_2404_04203.isGCCSpace_firstUncountableOrdinal`,
  `Papers.arxiv_2404_04203.isClopen_Iic_firstUncountableOrdinal`,
  `Papers.arxiv_2404_04203.iUnion_Iic_firstUncountableOrdinal`,
  `Papers.arxiv_2404_04203.not_exists_finset_cover_Iic_firstUncountableOrdinal`,
  `Papers.arxiv_2404_04203.not_isCLPCompactSpace_firstUncountableOrdinal`,
  `Papers.arxiv_2404_04203.firstUncountableOrdinal_isGCCSpace_not_isCLPCompactSpace`.
- Example 2 (`main.tex` lines 230--234; Novák, Engelking 3.10.19):
  `Papers.arxiv_2404_04203.novakLeft`, `Papers.arxiv_2404_04203.novakRight`,
  `Papers.arxiv_2404_04203.instCountablyCompactSpaceNovakLeft`,
  `Papers.arxiv_2404_04203.instCountablyCompactSpaceNovakRight`,
  `Papers.arxiv_2404_04203.isGCCSpace_novakLeft`,
  `Papers.arxiv_2404_04203.isGCCSpace_novakRight`,
  `Papers.arxiv_2404_04203.novakDiag`, `Papers.arxiv_2404_04203.isOpen_range_novakDiag`,
  `Papers.arxiv_2404_04203.isClosed_range_novakDiag`,
  `Papers.arxiv_2404_04203.discreteTopology_range_novakDiag`,
  `Papers.arxiv_2404_04203.isDiscrete_range_novakDiag`,
  `Papers.arxiv_2404_04203.infinite_range_novakDiag`,
  `Papers.arxiv_2404_04203.novakDiagHomeomorph`,
  `Papers.arxiv_2404_04203.not_isGCCSpace_novakLeft_prod_novakRight`,
  `Papers.arxiv_2404_04203.exists_novak_subspaces_stoneCech_nat`,
  `Papers.arxiv_2404_04203.exists_isGCCSpace_not_isGCCSpace_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04203

open Filter Function Set TopologicalSpace Topology
open scoped Cardinal

/-! ### 1. First uncountable ordinal: GCC but not CLP-compact -/

section FirstUncountableOrdinal

/-- The space `FirstUncountableOrdinal` of countable ordinals `[0, ω₁)` is a GCC space. -/
theorem isGCCSpace_firstUncountableOrdinal : IsGCCSpace FirstUncountableOrdinal := by
  have := countablyCompactSpace_firstUncountableOrdinal
  infer_instance

/-- Every closed initial interval `Set.Iic a` (`[0, a]`) in `FirstUncountableOrdinal` is clopen. -/
theorem isClopen_Iic_firstUncountableOrdinal (a : FirstUncountableOrdinal) :
    IsClopen (Set.Iic a) := by
  have hsucc : Order.succ a.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt a.2
  let b : FirstUncountableOrdinal := ⟨Order.succ a.1, hsucc⟩
  have heq : Set.Iic a = Set.Iio b := by
    ext x
    change x.1 ≤ a.1 ↔ x.1 < Order.succ a.1
    exact Order.lt_succ_iff.symm
  exact ⟨isClosed_Iic, heq ▸ isOpen_Iio⟩

/-- The closed initial intervals `Set.Iic a` (`a : FirstUncountableOrdinal`) cover the whole space
`FirstUncountableOrdinal`. -/
theorem iUnion_Iic_firstUncountableOrdinal :
    (⋃ a : FirstUncountableOrdinal, Set.Iic a) = Set.univ :=
  eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨x, mem_Iic.mpr le_rfl⟩

/-- No finite subfamily of `{Set.Iic a | a : FirstUncountableOrdinal}` covers
`FirstUncountableOrdinal`. -/
theorem not_exists_finset_cover_Iic_firstUncountableOrdinal :
    ¬ ∃ t : Finset FirstUncountableOrdinal, (⋃ a ∈ t, Set.Iic a) = Set.univ := by
  rintro ⟨t, ht⟩
  have hbot_lt : (⊥ : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Ordinal.bot_eq_zero, Cardinal.ord_aleph]
    exact Ordinal.omega_pos 1
  have hsup_lt : t.sup Subtype.val < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Finset.sup_lt_iff hbot_lt]
    exact fun a _ ↦ a.2
  have hsucc_lt : Order.succ (t.sup Subtype.val) < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hsup_lt
  let x : FirstUncountableOrdinal := ⟨Order.succ (t.sup Subtype.val), hsucc_lt⟩
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht ▸ mem_univ x)
  have hle : Order.succ (t.sup Subtype.val) ≤ t.sup Subtype.val :=
    (show x.1 ≤ a.1 from hxa).trans (Finset.le_sup (f := Subtype.val) hat)
  exact (Order.lt_succ _).not_ge hle

/-- The space `FirstUncountableOrdinal` of countable ordinals `[0, ω₁)` is not CLP-compact. -/
theorem not_isCLPCompactSpace_firstUncountableOrdinal :
    ¬ IsCLPCompactSpace FirstUncountableOrdinal := by
  intro h
  exact not_exists_finset_cover_Iic_firstUncountableOrdinal
    (h.elim_finite_subcover isClopen_Iic_firstUncountableOrdinal
      iUnion_Iic_firstUncountableOrdinal)

/-- The space `FirstUncountableOrdinal` is a GCC space that is not CLP-compact, witnessing that the
class of GCC spaces strictly contains the class of CLP-compact spaces. -/
theorem firstUncountableOrdinal_isGCCSpace_not_isCLPCompactSpace :
    IsGCCSpace FirstUncountableOrdinal ∧ ¬ IsCLPCompactSpace FirstUncountableOrdinal :=
  ⟨isGCCSpace_firstUncountableOrdinal, not_isCLPCompactSpace_firstUncountableOrdinal⟩

end FirstUncountableOrdinal

/-! ### 2. Novák's subspaces in `StoneCech ℕ`: GCC spaces whose product is not GCC -/

section NovakStoneCech

private noncomputable def ultrafilterHomeomorphStoneCechNat :
    Ultrafilter ℕ ≃ₜ StoneCech ℕ where
  toFun := Ultrafilter.extend (stoneCechUnit : ℕ → StoneCech ℕ)
  invFun := stoneCechExtend (continuous_of_discreteTopology : Continuous (pure : ℕ → Ultrafilter ℕ))
  left_inv := by
    have hcomp :
        stoneCechExtend (continuous_of_discreteTopology : Continuous (pure : ℕ → Ultrafilter ℕ)) ∘
          Ultrafilter.extend (stoneCechUnit : ℕ → StoneCech ℕ) = id := by
      apply Continuous.ext_on denseRange_pure
        ((continuous_stoneCechExtend _).comp (continuous_ultrafilter_extend _)) continuous_id
      rintro _ ⟨n, rfl⟩
      simp
    exact fun u ↦ congrFun hcomp u
  right_inv := by
    have hcomp :
        Ultrafilter.extend (stoneCechUnit : ℕ → StoneCech ℕ) ∘
          stoneCechExtend
            (continuous_of_discreteTopology : Continuous (pure : ℕ → Ultrafilter ℕ)) = id := by
      apply stoneCech_hom_ext
        ((continuous_ultrafilter_extend _).comp (continuous_stoneCechExtend _)) continuous_id
      ext n
      simp
    exact fun x ↦ congrFun hcomp x
  continuous_toFun := continuous_ultrafilter_extend _
  continuous_invFun := continuous_stoneCechExtend _

private lemma ultrafilterHomeomorphStoneCechNat_pure (n : ℕ) :
    ultrafilterHomeomorphStoneCechNat (pure n) = stoneCechUnit n :=
  ultrafilter_extend_pure stoneCechUnit n

private lemma ultrafilterHomeomorphStoneCechNat_symm_unit (n : ℕ) :
    ultrafilterHomeomorphStoneCechNat.symm (stoneCechUnit n) = pure n :=
  stoneCechExtend_stoneCechUnit
    (continuous_of_discreteTopology : Continuous (pure : ℕ → Ultrafilter ℕ)) n

private lemma stoneCechUnit_nat_injective : Injective (stoneCechUnit : ℕ → StoneCech ℕ) := by
  intro m n hmn
  have hpure : (pure m : Ultrafilter ℕ) = pure n := by
    rw [← ultrafilterHomeomorphStoneCechNat_symm_unit m,
      ← ultrafilterHomeomorphStoneCechNat_symm_unit n, hmn]
  exact Ultrafilter.pure_injective hpure

private lemma isOpen_singleton_stoneCechUnit_nat (n : ℕ) :
    IsOpen ({stoneCechUnit n} : Set (StoneCech ℕ)) := by
  have hpure_open : IsOpen ({pure n} : Set (Ultrafilter ℕ)) := by
    have heq : ({pure n} : Set (Ultrafilter ℕ)) = {u : Ultrafilter ℕ | {n} ∈ u} := by
      ext u
      simp only [mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr h)⟩
    rw [heq]
    exact ultrafilter_isOpen_basic {n}
  have himg : ultrafilterHomeomorphStoneCechNat '' ({pure n} : Set (Ultrafilter ℕ)) =
      {stoneCechUnit n} := by
    rw [image_singleton, ultrafilterHomeomorphStoneCechNat_pure]
  rw [← himg]
  exact ultrafilterHomeomorphStoneCechNat.isOpenMap _ hpure_open

private lemma mk_stoneCech_nat :
    #(StoneCech ℕ) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
  calc #(StoneCech ℕ)
      = #(Ultrafilter ℕ) :=
        Cardinal.mk_congr ultrafilterHomeomorphStoneCechNat.symm.toEquiv
    _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
        rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat]

private lemma mk_closure_stoneCech_nat_of_infinite {S : Set (StoneCech ℕ)} (hS : S.Infinite) :
    #(closure S) = #(StoneCech ℕ) := by
  let e := ultrafilterHomeomorphStoneCechNat.symm
  have himg_inf : (e '' S).Infinite := hS.image e.injective.injOn
  calc #(closure S)
      = #(e '' closure S) := (Cardinal.mk_image_eq e.injective).symm
    _ = #(closure (e '' S)) := by rw [e.image_closure]
    _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) :=
        mk_closure_ultrafilter_nat_of_infinite himg_inf
    _ = #(StoneCech ℕ) := mk_stoneCech_nat.symm

private lemma mk_countable_infinite_stoneCech_nat :
    #{S : Set (StoneCech ℕ) | S.Countable ∧ S.Infinite} ≤ #(StoneCech ℕ) := by
  let ℐ : Set (Set (StoneCech ℕ)) := {S | S.Countable ∧ S.Infinite}
  have hrange : ∀ S : ℐ, ∃ g : ℕ → StoneCech ℕ, S.1 = range g := fun S ↦
    S.2.1.exists_eq_range S.2.2.nonempty
  choose g hg using hrange
  have hg_inj : Injective g := fun S₁ S₂ h ↦ Subtype.ext (by rw [hg S₁, hg S₂, h])
  calc #ℐ ≤ #(ℕ → StoneCech ℕ) := Cardinal.mk_le_of_injective hg_inj
    _ = #(StoneCech ℕ) ^ (ℵ₀ : Cardinal.{0}) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
    _ = ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}))) ^
        (ℵ₀ : Cardinal.{0}) := by rw [mk_stoneCech_nat]
    _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) * ℵ₀) :=
      Cardinal.power_mul.symm
    _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0})) := by
      rw [Cardinal.mul_eq_left (Cardinal.cantor ℵ₀).le (Cardinal.cantor ℵ₀).le
        Cardinal.aleph0_ne_zero]
    _ = #(StoneCech ℕ) := mk_stoneCech_nat.symm

private lemma exists_two_mem_closure_stoneCech_sdiff_used {α : Set.Iio (#(StoneCech ℕ)).ord}
    {S : Set (StoneCech ℕ)} (hS_cnt : S.Countable) (hS_inf : S.Infinite)
    (prev : ∀ β : Set.Iio (#(StoneCech ℕ)).ord, β < α → StoneCech ℕ × StoneCech ℕ) :
    let used : Set (StoneCech ℕ) := range (stoneCechUnit : ℕ → StoneCech ℕ) ∪ S ∪
      range (fun β : Set.Iio α.1 ↦
        (prev ⟨β.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.2).trans (Set.mem_Iio.mp α.2))⟩ β.2).1) ∪
      range (fun β : Set.Iio α.1 ↦
        (prev ⟨β.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.2).trans (Set.mem_Iio.mp α.2))⟩ β.2).2)
    ∃ p : StoneCech ℕ × StoneCech ℕ,
      p.1 ∈ closure S ∧ p.2 ∈ closure S ∧ p.1 ∉ used ∧ p.2 ∉ used ∧ p.1 ≠ p.2 := by
  classical
  let κ : Cardinal.{0} := #(StoneCech ℕ)
  have hκ_gt_aleph0 : (ℵ₀ : Cardinal.{0}) < κ := by
    change ℵ₀ < #(StoneCech ℕ)
    rw [mk_stoneCech_nat]
    exact (Cardinal.cantor ℵ₀).trans (Cardinal.cantor _)
  have hκ_inf : (ℵ₀ : Cardinal.{0}) ≤ κ := hκ_gt_aleph0.le
  intro used
  have hα_lt : α.1.card < κ := Cardinal.lt_ord.mp α.2
  have h1 : #(range (stoneCechUnit : ℕ → StoneCech ℕ)) < κ :=
    (Cardinal.mk_range_le.trans_eq Cardinal.mk_nat).trans_lt hκ_gt_aleph0
  have h2 : #S < κ := (Cardinal.mk_le_aleph0_iff.mpr hS_cnt).trans_lt hκ_gt_aleph0
  have h3_lift :
      Cardinal.lift.{1, 0} #(range (fun β : Set.Iio α.1 ↦
        (prev ⟨β.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.2).trans (Set.mem_Iio.mp α.2))⟩ β.2).1)) ≤
        Cardinal.lift.{1, 0} α.1.card := by
    simpa only [Cardinal.lift_id', Ordinal.cardinalMk_Iio] using
      Cardinal.mk_range_le_lift (f := fun β : Set.Iio α.1 ↦
        (prev ⟨β.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.2).trans (Set.mem_Iio.mp α.2))⟩ β.2).1)
  have h4_lift :
      Cardinal.lift.{1, 0} #(range (fun β : Set.Iio α.1 ↦
        (prev ⟨β.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.2).trans (Set.mem_Iio.mp α.2))⟩ β.2).2)) ≤
        Cardinal.lift.{1, 0} α.1.card := by
    simpa only [Cardinal.lift_id', Ordinal.cardinalMk_Iio] using
      Cardinal.mk_range_le_lift (f := fun β : Set.Iio α.1 ↦
        (prev ⟨β.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp β.2).trans (Set.mem_Iio.mp α.2))⟩ β.2).2)
  have h3 := (Cardinal.lift_le.mp h3_lift).trans_lt hα_lt
  have h4 := (Cardinal.lift_le.mp h4_lift).trans_lt hα_lt
  have hused_lt : #used < κ :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ_inf
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ_inf
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ_inf h1 h2)) h3)) h4)
  have hcl_card : #(closure S) = κ := mk_closure_stoneCech_nat_of_infinite hS_inf
  have hne₁ : (closure S \ used).Nonempty := by
    by_contra h
    have hsub : closure S ⊆ used := fun x hx ↦ by_contra fun hxu ↦ h ⟨x, hx, hxu⟩
    exact hused_lt.not_ge (hcl_card ▸ Cardinal.mk_le_mk_of_subset hsub)
  obtain ⟨a, ha_cl, ha_used⟩ := hne₁
  let used' : Set (StoneCech ℕ) := insert a used
  have hused'_lt : #used' < κ :=
    Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ_inf hused_lt
      (Cardinal.one_lt_aleph0.trans hκ_gt_aleph0))
  have hne₂ : (closure S \ used').Nonempty := by
    by_contra h
    have hsub : closure S ⊆ used' := fun x hx ↦ by_contra fun hxu ↦ h ⟨x, hx, hxu⟩
    exact hused'_lt.not_ge (hcl_card ▸ Cardinal.mk_le_mk_of_subset hsub)
  obtain ⟨b, hb_cl, hb_not⟩ := hne₂
  exact ⟨(a, b), ha_cl, hb_cl, ha_used, fun h ↦ hb_not (Or.inr h), fun h ↦ hb_not (Or.inl h.symm)⟩

private lemma exists_novak_pair_stoneCech_nat :
    ∃ X Y : Set (StoneCech ℕ),
      Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ X ∧
      Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ Y ∧
      X ∩ Y = Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ∧
      CountablyCompactSpace ↥X ∧ CountablyCompactSpace ↥Y := by
  classical
  let M := StoneCech ℕ
  let κ : Cardinal.{0} := #M
  let ℐ : Set (Set M) := {S | S.Countable ∧ S.Infinite}
  have hℐ_ne : Nonempty ℐ :=
    ⟨⟨range (stoneCechUnit : ℕ → M), countable_range _,
      Set.infinite_range_of_injective stoneCechUnit_nat_injective⟩⟩
  have hle : Cardinal.lift.{1, 0} #ℐ ≤ Cardinal.lift.{0, 1} #(Set.Iio κ.ord) := by
    rw [Cardinal.lift_id', Ordinal.cardinalMk_Iio, Cardinal.card_ord]
    exact Cardinal.lift_le.mpr mk_countable_infinite_stoneCech_nat
  obtain ⟨emb⟩ := Cardinal.lift_mk_le'.mp hle
  let e : Set.Iio κ.ord → ℐ := Function.invFun emb
  have he_surj : Surjective e := Function.invFun_surjective emb.injective
  let step : ∀ α : Set.Iio κ.ord, (∀ β : Set.Iio κ.ord, β < α → M × M) → M × M := fun α prev ↦
    Classical.choose (exists_two_mem_closure_stoneCech_sdiff_used (α := α) (e α).2.1 (e α).2.2 prev)
  let F : Set.Iio κ.ord → M × M := WellFoundedLT.fix step
  have hF_spec : ∀ α : Set.Iio κ.ord,
      (F α).1 ∈ closure (e α).1 ∧ (F α).2 ∈ closure (e α).1 ∧
      (F α).1 ∉ range (stoneCechUnit : ℕ → M) ∧ (F α).2 ∉ range (stoneCechUnit : ℕ → M) ∧
      (F α).1 ∉ (e α).1 ∧ (F α).2 ∉ (e α).1 ∧
      (F α).1 ≠ (F α).2 ∧
      ∀ β : Set.Iio κ.ord, β < α →
        (F α).1 ≠ (F β).1 ∧ (F α).1 ≠ (F β).2 ∧ (F α).2 ≠ (F β).1 ∧ (F α).2 ≠ (F β).2 := by
    intro α
    have hF_eq : F α = step α (fun β _ ↦ F β) := WellFoundedLT.fix_eq step α
    dsimp only [step] at hF_eq
    have hspec := Classical.choose_spec
      (exists_two_mem_closure_stoneCech_sdiff_used (α := α) (e α).2.1 (e α).2.2 (fun β _ ↦ F β))
    rw [← hF_eq] at hspec
    obtain ⟨h1, h2, h3, h4, h5⟩ := hspec
    refine ⟨h1, h2, fun h ↦ h3 (Or.inl (Or.inl (Or.inl h))),
      fun h ↦ h4 (Or.inl (Or.inl (Or.inl h))),
      fun h ↦ h3 (Or.inl (Or.inl (Or.inr h))),
      fun h ↦ h4 (Or.inl (Or.inl (Or.inr h))), h5, fun β hβα ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · intro h; exact h3 (Or.inl (Or.inr ⟨⟨β.1, hβα⟩, h.symm⟩))
    · intro h; exact h3 (Or.inr ⟨⟨β.1, hβα⟩, h.symm⟩)
    · intro h; exact h4 (Or.inl (Or.inr ⟨⟨β.1, hβα⟩, h.symm⟩))
    · intro h; exact h4 (Or.inr ⟨⟨β.1, hβα⟩, h.symm⟩)
  let A : Set M := range fun α ↦ (F α).1
  let B : Set M := range fun α ↦ (F α).2
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨α, rfl⟩ ⟨β, hβα⟩
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact (hF_spec β).2.2.2.2.2.2.2 α hlt |>.2.2.1 hβα
    · exact (hF_spec α).2.2.2.2.2.2.1 hβα.symm
    · exact (hF_spec α).2.2.2.2.2.2.2 β hgt |>.2.1 hβα.symm
  let Xset : Set M := range (stoneCechUnit : ℕ → M) ∪ A
  let Yset : Set M := range (stoneCechUnit : ℕ → M) ∪ B
  have hcc_sub : ∀ Zset : Set M,
      (∀ α : Set.Iio κ.ord, ∃ z ∈ Zset, z ∈ closure (e α).1 ∧ z ∉ (e α).1) →
      CountablyCompactSpace ↥Zset := fun Zset hacc ↦ by
    rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_infinite_subset_has_accPt]
    intro T _ hTinf
    let embT := hTinf.natEmbedding
    let T₀ : Set ↥Zset := range (Subtype.val ∘ embT)
    let S : Set M := Subtype.val '' T₀
    have hS_cnt : S.Countable := (countable_range _).image _
    have hS_inf : S.Infinite :=
      (Set.infinite_range_of_injective (Subtype.val_injective.comp embT.injective)).image
        Subtype.val_injective.injOn
    obtain ⟨α, hα⟩ := he_surj ⟨S, hS_cnt, hS_inf⟩
    obtain ⟨z, hzZ, hzcl, hznS⟩ := hacc α
    rw [hα] at hzcl hznS
    refine ⟨⟨z, hzZ⟩, mem_univ _, ?_⟩
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hVo
    obtain ⟨m, hmW, ⟨t, htT₀, rfl⟩⟩ := mem_closure_iff.mp hzcl W hWo hzV
    refine ⟨t, ⟨hVU hmW, ?_⟩, ?_⟩
    · obtain ⟨n, rfl⟩ := htT₀
      exact (embT n).2
    · intro hteq
      exact hznS ⟨t, htT₀, congrArg Subtype.val hteq⟩
  refine ⟨Xset, Yset, subset_union_left, subset_union_left, ?_,
    hcc_sub Xset fun α ↦ ⟨(F α).1, Or.inr ⟨α, rfl⟩, (hF_spec α).1, (hF_spec α).2.2.2.2.1⟩,
    hcc_sub Yset fun α ↦ ⟨(F α).2, Or.inr ⟨α, rfl⟩, (hF_spec α).2.1, (hF_spec α).2.2.2.2.2.1⟩⟩
  refine Subset.antisymm ?_ (subset_inter subset_union_left subset_union_left)
  rintro x ⟨hxX | hxA, hxY | hxB⟩
  · exact hxX
  · exact hxX
  · exact hxY
  · exact False.elim (disjoint_left.mp hAB hxA hxB)

/-- First countably compact subspace `X ⊆ StoneCech ℕ` in Novák's product counterexample,
containing `Set.range stoneCechUnit` and intersecting `novakRight` strictly along
`Set.range stoneCechUnit`. -/
noncomputable def novakLeft : Set (StoneCech ℕ) :=
  Classical.choose exists_novak_pair_stoneCech_nat

/-- Second countably compact subspace `Y ⊆ StoneCech ℕ` in Novák's product counterexample,
containing `Set.range stoneCechUnit` and intersecting `novakLeft` strictly along
`Set.range stoneCechUnit`. -/
noncomputable def novakRight : Set (StoneCech ℕ) :=
  Classical.choose (Classical.choose_spec exists_novak_pair_stoneCech_nat)

private lemma novakPair_spec :
    Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ novakLeft ∧
    Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ novakRight ∧
    novakLeft ∩ novakRight = Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ∧
    CountablyCompactSpace ↥novakLeft ∧ CountablyCompactSpace ↥novakRight :=
  Classical.choose_spec (Classical.choose_spec exists_novak_pair_stoneCech_nat)

/-- The canonical image of `ℕ` in `StoneCech ℕ` is contained in `novakLeft`. -/
theorem range_stoneCechUnit_subset_novakLeft :
    Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ novakLeft :=
  novakPair_spec.1

/-- The canonical image of `ℕ` in `StoneCech ℕ` is contained in `novakRight`. -/
theorem range_stoneCechUnit_subset_novakRight :
    Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ novakRight :=
  novakPair_spec.2.1

/-- Every principal point `stoneCechUnit n` (`n : ℕ`) belongs to `novakLeft`. -/
@[simp]
theorem stoneCechUnit_mem_novakLeft (n : ℕ) : stoneCechUnit n ∈ novakLeft :=
  range_stoneCechUnit_subset_novakLeft ⟨n, rfl⟩

/-- Every principal point `stoneCechUnit n` (`n : ℕ`) belongs to `novakRight`. -/
@[simp]
theorem stoneCechUnit_mem_novakRight (n : ℕ) : stoneCechUnit n ∈ novakRight :=
  range_stoneCechUnit_subset_novakRight ⟨n, rfl⟩

/-- The subspaces `novakLeft` and `novakRight` of `StoneCech ℕ` intersect precisely along
`Set.range stoneCechUnit`. -/
theorem novakLeft_inter_novakRight :
    novakLeft ∩ novakRight = Set.range (stoneCechUnit : ℕ → StoneCech ℕ) :=
  novakPair_spec.2.2.1

/-- Novák's subspace `↥novakLeft` of `StoneCech ℕ` is countably compact. -/
instance instCountablyCompactSpaceNovakLeft : CountablyCompactSpace ↥novakLeft :=
  novakPair_spec.2.2.2.1

/-- Novák's subspace `↥novakRight` of `StoneCech ℕ` is countably compact. -/
instance instCountablyCompactSpaceNovakRight : CountablyCompactSpace ↥novakRight :=
  novakPair_spec.2.2.2.2

/-- Novák's subspace `↥novakLeft` of `StoneCech ℕ` is a GCC space. -/
theorem isGCCSpace_novakLeft : IsGCCSpace ↥novakLeft :=
  inferInstance

/-- Novák's subspace `↥novakRight` of `StoneCech ℕ` is a GCC space. -/
theorem isGCCSpace_novakRight : IsGCCSpace ↥novakRight :=
  inferInstance

/-- Diagonal embedding of `ℕ` into `↥novakLeft × ↥novakRight` sending `n` to
`(stoneCechUnit n, stoneCechUnit n)`. -/
noncomputable def novakDiag (n : ℕ) : ↥novakLeft × ↥novakRight :=
  (⟨stoneCechUnit n, stoneCechUnit_mem_novakLeft n⟩,
    ⟨stoneCechUnit n, stoneCechUnit_mem_novakRight n⟩)

/-- Explicit definitional formula for `Papers.arxiv_2404_04203.novakDiag`. -/
theorem novakDiag_def (n : ℕ) :
    novakDiag n =
      (⟨stoneCechUnit n, stoneCechUnit_mem_novakLeft n⟩,
        ⟨stoneCechUnit n, stoneCechUnit_mem_novakRight n⟩) := by
  rfl

/-- First coordinate of `novakDiag n` coerced to `StoneCech ℕ`. -/
@[simp, grind =]
theorem fst_val_novakDiag (n : ℕ) : ((novakDiag n).1 : StoneCech ℕ) = stoneCechUnit n := by
  rfl

/-- Second coordinate of `novakDiag n` coerced to `StoneCech ℕ`. -/
@[simp, grind =]
theorem snd_val_novakDiag (n : ℕ) : ((novakDiag n).2 : StoneCech ℕ) = stoneCechUnit n := by
  rfl

/-- The diagonal map `novakDiag : ℕ → ↥novakLeft × ↥novakRight` is injective. -/
theorem novakDiag_injective : Injective novakDiag := fun _ _ h ↦
  stoneCechUnit_nat_injective (congrArg (fun p : ↥novakLeft × ↥novakRight ↦ p.1.1) h)

private lemma isOpen_singleton_diag_of_stoneCech_nat {X Y : Set (StoneCech ℕ)}
    (hX_nat : Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ X)
    (hY_nat : Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ Y) (n : ℕ) :
    IsOpen ({(⟨stoneCechUnit n, hX_nat ⟨n, rfl⟩⟩,
      ⟨stoneCechUnit n, hY_nat ⟨n, rfl⟩⟩)} : Set (↥X × ↥Y)) := by
  have heq :
      ({(⟨stoneCechUnit n, hX_nat ⟨n, rfl⟩⟩,
        ⟨stoneCechUnit n, hY_nat ⟨n, rfl⟩⟩)} : Set (↥X × ↥Y)) =
        (Subtype.val ⁻¹' {stoneCechUnit n}) ×ˢ (Subtype.val ⁻¹' {stoneCechUnit n}) := by
    ext ⟨⟨x, _⟩, ⟨y, _⟩⟩
    simp [Prod.ext_iff, Subtype.ext_iff]
  rw [heq]
  exact ((isOpen_singleton_stoneCechUnit_nat n).preimage continuous_subtype_val).prod
    ((isOpen_singleton_stoneCechUnit_nat n).preimage continuous_subtype_val)

/-- Every singleton `{novakDiag n}` is open in `↥novakLeft × ↥novakRight`, so the diagonal image
`Set.range novakDiag` is open in `↥novakLeft × ↥novakRight`. -/
theorem isOpen_range_novakDiag : IsOpen (Set.range novakDiag) := by
  have heq : Set.range novakDiag = ⋃ n : ℕ, {novakDiag n} := by
    ext p
    simp [eq_comm]
  rw [heq]
  exact isOpen_iUnion fun n ↦ isOpen_singleton_diag_of_stoneCech_nat
    range_stoneCechUnit_subset_novakLeft range_stoneCechUnit_subset_novakRight n

/-- The diagonal image `Set.range novakDiag` coincides with `{p | p.1.1 = p.2.1}` and is therefore
closed in `↥novakLeft × ↥novakRight`. -/
theorem isClosed_range_novakDiag : IsClosed (Set.range novakDiag) := by
  have heq : Set.range novakDiag = {p : ↥novakLeft × ↥novakRight | p.1.1 = p.2.1} := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro ⟨n, hn⟩
      exact (congrArg (fun q : ↥novakLeft × ↥novakRight ↦ q.1.1) hn.symm).trans
        (congrArg (fun q : ↥novakLeft × ↥novakRight ↦ q.2.1) hn)
    · dsimp only [mem_ofPred_eq] at hxy
      have hx_inter : x ∈ novakLeft ∩ novakRight := ⟨hx, hxy ▸ hy⟩
      rw [novakLeft_inter_novakRight] at hx_inter
      obtain ⟨n, rfl⟩ := hx_inter
      exact ⟨n, Prod.ext (Subtype.ext rfl) (Subtype.ext hxy)⟩
  rw [heq]
  exact isClosed_eq (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)

/-- The diagonal image `Set.range novakDiag` is clopen in `↥novakLeft × ↥novakRight`. -/
theorem isClopen_range_novakDiag : IsClopen (Set.range novakDiag) :=
  ⟨isClosed_range_novakDiag, isOpen_range_novakDiag⟩

/-- The subspace `↥(Set.range novakDiag)` of `↥novakLeft × ↥novakRight` carries the discrete
topology. -/
theorem discreteTopology_range_novakDiag : DiscreteTopology ↥(Set.range novakDiag) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, n, rfl⟩
  have heq : ({⟨novakDiag n, ⟨n, rfl⟩⟩} : Set ↥(Set.range novakDiag)) =
      Subtype.val ⁻¹' {novakDiag n} := by
    ext ⟨p, _⟩
    simp [Subtype.ext_iff]
  rw [heq]
  exact (isOpen_singleton_diag_of_stoneCech_nat range_stoneCechUnit_subset_novakLeft
    range_stoneCechUnit_subset_novakRight n).preimage continuous_subtype_val

/-- The diagonal image `Set.range novakDiag` is a discrete subset of `↥novakLeft × ↥novakRight`. -/
theorem isDiscrete_range_novakDiag : IsDiscrete (Set.range novakDiag) :=
  isDiscrete_iff_discreteTopology.mpr discreteTopology_range_novakDiag

/-- The diagonal image `Set.range novakDiag` in `↥novakLeft × ↥novakRight` is infinite. -/
theorem infinite_range_novakDiag : (Set.range novakDiag).Infinite :=
  Set.infinite_range_of_injective novakDiag_injective

/-- The diagonal embedding induces a homeomorphism `ℕ ≃ₜ ↥(Set.range novakDiag)`. -/
noncomputable def novakDiagHomeomorph : ℕ ≃ₜ ↥(Set.range novakDiag) where
  toEquiv := Equiv.ofInjective novakDiag novakDiag_injective
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := by
    have : DiscreteTopology ↥(Set.range novakDiag) := discreteTopology_range_novakDiag
    exact continuous_of_discreteTopology

/-- Coercing `novakDiagHomeomorph n` to `↥novakLeft × ↥novakRight` yields `novakDiag n`. -/
@[simp, grind =]
theorem coe_novakDiagHomeomorph_apply (n : ℕ) :
    (novakDiagHomeomorph n : ↥novakLeft × ↥novakRight) = novakDiag n := by
  rfl

/-- Inverse of `novakDiagHomeomorph` evaluated at `⟨novakDiag n, ⟨n, rfl⟩⟩`. -/
@[simp, grind =]
theorem novakDiagHomeomorph_symm_apply_novakDiag (n : ℕ) :
    novakDiagHomeomorph.symm ⟨novakDiag n, ⟨n, rfl⟩⟩ = n :=
  novakDiagHomeomorph.symm_apply_apply n

/-- The product `↥novakLeft × ↥novakRight` of Novák's two countably compact GCC subspaces of
`StoneCech ℕ` is not a GCC space. -/
theorem not_isGCCSpace_novakLeft_prod_novakRight :
    ¬ IsGCCSpace (↥novakLeft × ↥novakRight) := by
  intro hprod
  have hclopen_gcc : IsGCCSpace ↥(Set.range novakDiag) :=
    isGCCSpace_of_isClopen isClopen_range_novakDiag
  exact not_isGCCSpace_nat ((homeomorph_isGCCSpace_iff novakDiagHomeomorph).mpr hclopen_gcc)

/-- Novák's counterexample in `StoneCech ℕ`: there exist two subsets `X, Y ⊆ StoneCech ℕ`
containing `Set.range stoneCechUnit` such that `↥X` and `↥Y` are countably compact (hence GCC
spaces), the diagonal image `D = Set.range diag` in `↥X × ↥Y` is open, closed, discrete, and
infinite, and `↥X × ↥Y` is not a GCC space. -/
theorem exists_novak_subspaces_stoneCech_nat :
    ∃ (X Y : Set (StoneCech ℕ))
      (hX_nat : Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ X)
      (hY_nat : Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ Y),
      CountablyCompactSpace ↥X ∧ CountablyCompactSpace ↥Y ∧
      IsGCCSpace ↥X ∧ IsGCCSpace ↥Y ∧
      (let diag : ℕ → ↥X × ↥Y := fun n ↦
        (⟨stoneCechUnit n, hX_nat ⟨n, rfl⟩⟩, ⟨stoneCechUnit n, hY_nat ⟨n, rfl⟩⟩)
       let D : Set (↥X × ↥Y) := Set.range diag
       IsOpen D ∧ IsClosed D ∧ DiscreteTopology ↥D ∧ IsDiscrete D ∧ D.Infinite) ∧
      ¬ IsGCCSpace (↥X × ↥Y) :=
  ⟨novakLeft, novakRight, range_stoneCechUnit_subset_novakLeft,
    range_stoneCechUnit_subset_novakRight, inferInstance, inferInstance,
    isGCCSpace_novakLeft, isGCCSpace_novakRight,
    ⟨isOpen_range_novakDiag, isClosed_range_novakDiag, discreteTopology_range_novakDiag,
      isDiscrete_range_novakDiag, infinite_range_novakDiag⟩,
    not_isGCCSpace_novakLeft_prod_novakRight⟩

/-- There exist two countably compact (and hence GCC) subspaces `X` and `Y` of `StoneCech ℕ` whose
product `↥X × ↥Y` is not a GCC space, showing that the class of GCC spaces is not closed under
binary topological products. -/
theorem exists_isGCCSpace_not_isGCCSpace_prod :
    ∃ (X Y : Set (StoneCech ℕ)),
      CountablyCompactSpace ↥X ∧ CountablyCompactSpace ↥Y ∧
      IsGCCSpace ↥X ∧ IsGCCSpace ↥Y ∧ ¬ IsGCCSpace (↥X × ↥Y) :=
  ⟨novakLeft, novakRight, inferInstance, inferInstance, isGCCSpace_novakLeft,
    isGCCSpace_novakRight, not_isGCCSpace_novakLeft_prod_novakRight⟩

end NovakStoneCech

end Papers.arxiv_2404_04203

end
