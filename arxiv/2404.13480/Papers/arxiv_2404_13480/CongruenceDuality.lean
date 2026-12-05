module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Congruences
public import Papers.arxiv_2404_13480.SubalgebraDuality

/-!
# Dual Isomorphism Between Conditional Congruences and Relationally Closed Sets

This module formalizes the topological duality between congruences of conditional algebras and
relationally closed ($T$-closed) subsets of expanded Stone spaces from *Conditional algebras*
(Sergio Celani, Rafał Gruszczyński, and Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **Stone characterization of conditional congruences**: proves that for any closed subset `Y` of
   `StoneSpectrum A`, the Stone Boolean congruence `booleanConOfClosed Y` ($\theta(Y)$) is a
   congruence on the conditional algebra `A` if and only if `Y` is a $T$-closed subset of
   `StoneSpectrum A` (`ConditionalAlgebra.isConditionalCon_booleanConOfClosed_iff`).
2. **Dual lattice isomorphisms**: constructs the mutually inverse maps
   `ConditionalSpace.TClosed.conditionalCon` and `ConditionalCon.toTClosed`, and derives the dual
   order isomorphisms `ConditionalAlgebra.congruenceOrderIsoTClosed`,
   `ConditionalAlgebra.tClosedOrderIsoCongruence`, and
   `ConditionalSpace.congruenceClopensOrderIsoTClosed`.
3. **Concrete witnesses**: exhibits a strict intermediate congruence `⊥ < θ < ⊤` with nontrivial
   quotient on `TrivialCondAlgebra (Bool × Bool)` (`TrivialCondAlgebra.boolProd_congruence_witness`)
   and a nonempty proper closed subset of `StoneSpectrum ConstCondAlgebra` that is not $T$-closed
   (`ConstCondAlgebra.exists_isClosed_not_isTClosed`).

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalAlgebra.isConditionalCon_booleanConOfClosed_iff`
- `ConditionalSpace.TClosed.conditionalCon`, `ConditionalCon.toTClosed`
- `ConditionalAlgebra.congruenceOrderIsoTClosed`,
  `ConditionalAlgebra.tClosedOrderIsoCongruence`,
  `ConditionalSpace.congruenceClopensOrderIsoTClosed`
- `TrivialCondAlgebra.isTClosed_iff_isClosed`, `TrivialCondAlgebra.singletonFstTClosed`,
  `TrivialCondAlgebra.boolProd_congruence_witness`
- `ConstCondAlgebra.sndPoint`, `ConstCondAlgebra.not_isConditionalCon_singleton_sndPoint`,
  `ConstCondAlgebra.not_isTClosed_singleton_sndPoint`,
  `ConstCondAlgebra.exists_isClosed_not_isTClosed`

## Source correspondence

From `main.tex` (`arXiv:2404.13480`, 2025-02-27), Section 8
(lines 1338–1410):

- Lemma 8.2 (lines 1339–1356) is formalized in `Papers.arxiv_2404_13480.BooleanCongruences`
  (`exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed`).
- Theorem 8.3 (`\label{cong and M-closed}`, lines 1358–1403):
  `ConditionalAlgebra.isConditionalCon_booleanConOfClosed_iff`.
- Theorem 8.4 (lines 1406–1409): `ConditionalSpace.TClosed.conditionalCon`,
  `ConditionalCon.toTClosed`, `ConditionalAlgebra.congruenceOrderIsoTClosed`,
  `ConditionalAlgebra.tClosedOrderIsoCongruence`,
  `ConditionalSpace.congruenceClopensOrderIsoTClosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### Characterization of conditional congruences via relationally closed sets -/

namespace ConditionalAlgebra

section Characterization

variable {A : Type*} [ConditionalAlgebra A]

private def complUltrafilterIdeal (v : StoneSpectrum A) : Order.Ideal A where
  carrier := {c : A | c ∉ v}
  lower' := fun {_ _} hxy hx hy ↦ hx (v.mem_of_le hxy hy)
  nonempty' := ⟨⊥, v.bot_notMem⟩
  directed' := fun x hx y hy ↦
    ⟨x ⊔ y, fun hxy ↦ (v.sup_mem_iff.mp hxy).elim hx hy, le_sup_left, le_sup_right⟩

private lemma mem_complUltrafilterIdeal {v : StoneSpectrum A} {c : A} :
    c ∈ complUltrafilterIdeal v ↔ c ∉ v := Iff.rfl

private lemma condi_mem_of_isTClosed
    {Y : TopologicalSpace.Closeds (StoneSpectrum A)}
    (hY : ConditionalSpace.IsTClosed (Y : Set (StoneSpectrum A)))
    {a b c d : A} (hab : booleanConOfClosed Y a b) (hcd : booleanConOfClosed Y c d)
    {u : StoneSpectrum A} (huY : u ∈ (Y : Set (StoneSpectrum A))) (hac : a ▷ c ∈ u) :
    b ▷ d ∈ u := by
  by_contra hbd
  obtain ⟨G, v, hbG, hrelG, hdv⟩ := (condi_notMem_ultrafilter_iff u b d).mp hbd
  have hGmem : closedOfPFilter G ∈ ConditionalSpace.closedMidSet u v :=
    ConditionalSpace.mem_closedMidSet_iff.mpr ((stoneSpace_rel_iff u _ v).mpr hrelG)
  obtain ⟨Z, hZG, hZmin⟩ := ConditionalSpace.exists_minimal_closedMidSet_subset hGmem
  let H : Order.PFilter A := pfilterOfSet Z
  have hZH : closedOfPFilter H = Z := closedOfPFilter_pfilterOfSet_of_isClosed hZmin.prop.1
  have hGH : G ≤ H := closedOfPFilter_subset_closedOfPFilter_iff.mp (hZH.trans_subset hZG)
  have hbH : b ∈ H := hGH hbG
  obtain ⟨y, hyY, hay⟩ := exists_mem_pfilterOfSet_inf_eq_of_booleanConOfClosed hab
  obtain ⟨hZY, hvY⟩ := hY.2 huY hZmin
  have hyH : y ∈ H := by
    change Z ⊆ StoneSpectrum.basicSet y
    exact hZY.trans hyY
  have haH : a ∈ H := H.mem_of_le inf_le_left (hay ▸ H.inf_mem hbH hyH)
  have hrelH : conseqFilter u.toPFilter H ≤ v.toPFilter := by
    rw [← stoneSpace_rel_closedOfPFilter_iff, hZH]
    exact ConditionalSpace.mem_closedMidSet_iff.mp hZmin.prop
  have hcv : c ∈ v := hrelH ⟨a, haH, hac⟩
  have hvcd : v ∈ (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet d := by
    rw [← (booleanConOfClosed_apply Y c d).mp hcd]
    exact ⟨hvY, hcv⟩
  exact hdv hvcd.2

/-- For any closed subset `Y` of `StoneSpectrum A`, the Stone Boolean congruence
`booleanConOfClosed Y` ($\theta(Y)$) is a congruence on the conditional algebra `A` if and only
if `Y` is a $T$-closed subset of the expanded Stone space `StoneSpectrum A`. -/
theorem isConditionalCon_booleanConOfClosed_iff
    (Y : TopologicalSpace.Closeds (StoneSpectrum A)) :
    (booleanConOfClosed Y).IsConditionalCon ↔
      ConditionalSpace.IsTClosed (Y : Set (StoneSpectrum A)) := by
  refine ⟨fun hcon ↦ ⟨Y.isClosed, fun u v Z huY hZmin ↦ ?_⟩, fun hY a b c d hab hcd ↦ ?_⟩
  · let H : Order.PFilter A := pfilterOfSet Z
    have hZH : closedOfPFilter H = Z := closedOfPFilter_pfilterOfSet_of_isClosed hZmin.prop.1
    have hrelH : conseqFilter u.toPFilter H ≤ v.toPFilter := by
      rw [← stoneSpace_rel_closedOfPFilter_iff, hZH]
      exact ConditionalSpace.mem_closedMidSet_iff.mp hZmin.prop
    have haTop_of_mem : ∀ {a : A}, a ∈ pfilterOfSet (Y : Set (StoneSpectrum A)) →
        booleanConOfClosed Y a ⊤ := fun {a} haY ↦ by
      rw [booleanConOfClosed_apply, StoneSpectrum.basicSet_top, Set.inter_univ,
        Set.inter_eq_left]
      exact haY
    have hsub : Z ⊆ (Y : Set (StoneSpectrum A)) := by
      rw [← hZH, ← closedOfPFilter_pfilterOfSet_of_isClosed Y.isClosed,
        closedOfPFilter_subset_closedOfPFilter_iff]
      intro a haY
      by_contra haH
      let Ha : Order.PFilter A := H ⊔ Order.PFilter.principal a
      have hnotMem : closedOfPFilter Ha ∉ ConditionalSpace.closedMidSet u v := fun hmem ↦ by
        have hle : Z ⊆ closedOfPFilter Ha := hZmin.le_of_le hmem
          (hZH ▸ closedOfPFilter_subset_closedOfPFilter_iff.mpr le_sup_left)
        have hHaH : Ha ≤ H :=
          closedOfPFilter_subset_closedOfPFilter_iff.mp (hZH.symm ▸ hle)
        exact haH (hHaH ((le_sup_right : Order.PFilter.principal a ≤ Ha)
          (Order.PFilter.mem_principal.mpr le_rfl)))
      have hnrel : ¬ conseqFilter u.toPFilter Ha ≤ v.toPFilter := by
        rw [← stoneSpace_rel_closedOfPFilter_iff, ← ConditionalSpace.mem_closedMidSet_iff]
        exact hnotMem
      have hex : ∃ b ∈ conseqFilter u.toPFilter Ha, b ∉ v := by
        by_contra hno; push Not at hno; exact hnrel fun b hb ↦ hno b hb
      obtain ⟨b, ⟨w, hwHa, hwb⟩, hbv⟩ := hex
      obtain ⟨x, hxH, hxaw⟩ := pfilter_mem_sup_principal_bool.mp hwHa
      have hxab_u : (x ⊓ a) ▷ b ∈ u := u.mem_of_le (condi_anti_left hxaw) hwb
      have hxa_x : booleanConOfClosed Y (x ⊓ a) x := by
        simpa using (booleanConOfClosed Y).inf ((booleanConOfClosed Y).refl x) (haTop_of_mem haY)
      have hcondEq : booleanConOfClosed Y ((x ⊓ a) ▷ b) (x ▷ b) :=
        hcon hxa_x ((booleanConOfClosed Y).refl b)
      have hxb_u : x ▷ b ∈ u := by
        have huMem : u ∈ (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet (x ▷ b) := by
          rw [← (booleanConOfClosed_apply Y ((x ⊓ a) ▷ b) (x ▷ b)).mp hcondEq]
          exact ⟨huY, hxab_u⟩
        exact huMem.2
      exact hbv (hrelH ⟨x, hxH, hxb_u⟩)
    have hvY : v ∈ (Y : Set (StoneSpectrum A)) := by
      rw [← closedOfPFilter_pfilterOfSet_of_isClosed Y.isClosed, mem_closedOfPFilter]
      intro a haY
      by_contra hav
      let J : Order.Ideal A := complUltrafilterIdeal v ⊔ Order.Ideal.principal aᶜ
      have hndisj : ¬ Disjoint (conseqFilter u.toPFilter H : Set A) (J : Set A) := by
        intro hdisj
        obtain ⟨P, hP, _, hPJ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
        let z : StoneSpectrum A := ⟨P, hP⟩
        have hzv : z.toPFilter ≤ v.toPFilter := fun c hcz ↦ by
          by_contra hcv
          exact Set.disjoint_left.mp hPJ hcz
            ((le_sup_left : complUltrafilterIdeal v ≤ J) (mem_complUltrafilterIdeal.mpr hcv))
        have hzeq : z = v :=
          StoneSpectrum.ext (Order.PFilter.eq_of_le_of_isPrime z.isPrime v.isPrime.isProper hzv)
        have haz : a ∈ z := by
          rw [← compl_compl a, z.compl_mem_iff]
          exact fun hac ↦ Set.disjoint_left.mp hPJ hac
            ((le_sup_right : Order.Ideal.principal aᶜ ≤ J) Order.Ideal.mem_principal_self)
        exact hav (hzeq ▸ haz)
      obtain ⟨b, ⟨x, hxH, hxb⟩, hbJ⟩ := Set.not_disjoint_iff.mp hndisj
      obtain ⟨c, hcv, d, hd, hbcd⟩ := Order.Ideal.mem_sup.mp hbJ
      have hb_le : b ≤ c ⊔ aᶜ :=
        hbcd.trans (sup_le_sup_left (Order.Ideal.mem_principal.mp hd) c)
      have hxca_u : x ▷ (c ⊔ aᶜ) ∈ u := u.mem_of_le (condi_mono_right hb_le) hxb
      have hac_bot : booleanConOfClosed Y aᶜ ⊥ := by
        simpa using (booleanConOfClosed Y).compl (haTop_of_mem haY)
      have hca_c : booleanConOfClosed Y (c ⊔ aᶜ) c := by
        simpa using (booleanConOfClosed Y).sup ((booleanConOfClosed Y).refl c) hac_bot
      have hcondEq : booleanConOfClosed Y (x ▷ (c ⊔ aᶜ)) (x ▷ c) :=
        hcon ((booleanConOfClosed Y).refl x) hca_c
      have hxc_u : x ▷ c ∈ u := by
        have huMem : u ∈ (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet (x ▷ c) := by
          rw [← (booleanConOfClosed_apply Y (x ▷ (c ⊔ aᶜ)) (x ▷ c)).mp hcondEq]
          exact ⟨huY, hxca_u⟩
        exact huMem.2
      exact (mem_complUltrafilterIdeal.mp hcv) (hrelH ⟨x, hxH, hxc_u⟩)
    exact ⟨hsub, hvY⟩
  · rw [booleanConOfClosed_apply]
    ext u
    simp only [Set.mem_inter_iff, StoneSpectrum.mem_basicSet]
    exact ⟨fun ⟨huY, hac⟩ ↦ ⟨huY, condi_mem_of_isTClosed hY hab hcd huY hac⟩,
      fun ⟨huY, hbd⟩ ↦ ⟨huY, condi_mem_of_isTClosed hY
        ((booleanConOfClosed Y).symm hab) ((booleanConOfClosed Y).symm hcd) huY hbd⟩⟩

end Characterization

end ConditionalAlgebra

/-! ### Dual order isomorphism between conditional congruences and relationally closed sets -/

namespace ConditionalSpace.TClosed

section ToConditionalCon

variable {A : Type*} [ConditionalAlgebra A]

/-- The conditional congruence $\theta(Y)$ on `A` induced by `Y : TClosed (StoneSpectrum A)`. -/
def conditionalCon (Y : TClosed (StoneSpectrum A)) : ConditionalCon A :=
  ConditionalCon.ofIsConditionalCon (booleanConOfClosed Y.toCloseds)
    ((ConditionalAlgebra.isConditionalCon_booleanConOfClosed_iff Y.toCloseds).mpr Y.isTClosed)

lemma conditionalCon_def (Y : TClosed (StoneSpectrum A)) :
    Y.conditionalCon.toBooleanCon = booleanConOfClosed Y.toCloseds := rfl

@[simp, grind =]
lemma toBooleanCon_conditionalCon (Y : TClosed (StoneSpectrum A)) :
    Y.conditionalCon.toBooleanCon = booleanConOfClosed Y.toCloseds := rfl

@[simp, grind =]
lemma conditionalCon_apply (Y : TClosed (StoneSpectrum A)) (a b : A) :
    Y.conditionalCon a b ↔
      (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet a =
        (Y : Set (StoneSpectrum A)) ∩ StoneSpectrum.basicSet b := by
  rw [← ConditionalCon.coe_toBooleanCon, toBooleanCon_conditionalCon,
    booleanConOfClosed_apply, coe_toCloseds]

@[simp, grind =]
theorem conditionalCon_bot : (⊥ : TClosed (StoneSpectrum A)).conditionalCon = ⊤ := by
  apply ConditionalCon.toBooleanCon_injective
  ext a b
  simp [BooleanCon.rel_eq_coe]

@[simp, grind =]
theorem conditionalCon_top : (⊤ : TClosed (StoneSpectrum A)).conditionalCon = ⊥ := by
  apply ConditionalCon.toBooleanCon_injective
  ext a b
  simp only [toBooleanCon_conditionalCon, toCloseds_top, BooleanCon.rel_eq_coe,
    booleanConOfClosed_apply, TopologicalSpace.Closeds.coe_top, Set.univ_inter]
  exact StoneSpectrum.basicSet_injective.eq_iff

end ToConditionalCon

end ConditionalSpace.TClosed

namespace ConditionalCon

section ToTClosed

variable {A : Type*} [ConditionalAlgebra A]

/-- The $T$-closed subset of `StoneSpectrum A` associated with `θ : ConditionalCon A`. -/
def toTClosed (θ : ConditionalCon A) : ConditionalSpace.TClosed (StoneSpectrum A) where
  toCloseds := (closedsOrderIsoBooleanCon A).symm (OrderDual.toDual θ.toBooleanCon)
  isTClosed' := by
    let Y := (closedsOrderIsoBooleanCon A).symm (OrderDual.toDual θ.toBooleanCon)
    have hθ : booleanConOfClosed Y = θ.toBooleanCon :=
      congrArg OrderDual.ofDual
        ((closedsOrderIsoBooleanCon A).apply_symm_apply (OrderDual.toDual θ.toBooleanCon))
    exact (ConditionalAlgebra.isConditionalCon_booleanConOfClosed_iff Y).mp
      (hθ.symm ▸ θ.isConditionalCon)

lemma toTClosed_def (θ : ConditionalCon A) :
    θ.toTClosed.toCloseds =
      (closedsOrderIsoBooleanCon A).symm (OrderDual.toDual θ.toBooleanCon) := rfl

@[simp, grind =]
lemma toCloseds_toTClosed (θ : ConditionalCon A) :
    θ.toTClosed.toCloseds =
      (closedsOrderIsoBooleanCon A).symm (OrderDual.toDual θ.toBooleanCon) := rfl

@[simp, grind =]
lemma coe_toTClosed (θ : ConditionalCon A) :
    (θ.toTClosed : Set (StoneSpectrum A)) =
      closedOfPFilter (complPFilter θ.toBooleanCon.ideal) := by
  rw [← ConditionalSpace.TClosed.coe_toCloseds, toCloseds_toTClosed]
  rfl

@[simp, grind =]
theorem conditionalCon_toTClosed (θ : ConditionalCon A) :
    θ.toTClosed.conditionalCon = θ := by
  apply toBooleanCon_injective
  change booleanConOfClosed
    ((closedsOrderIsoBooleanCon A).symm (OrderDual.toDual θ.toBooleanCon)) = θ.toBooleanCon
  exact congrArg OrderDual.ofDual
    ((closedsOrderIsoBooleanCon A).apply_symm_apply (OrderDual.toDual θ.toBooleanCon))

@[simp, grind =]
theorem toTClosed_conditionalCon (Y : ConditionalSpace.TClosed (StoneSpectrum A)) :
    Y.conditionalCon.toTClosed = Y := by
  apply ConditionalSpace.TClosed.toCloseds_injective
  rw [toCloseds_toTClosed, ConditionalSpace.TClosed.toBooleanCon_conditionalCon,
    ← closedsOrderIsoBooleanCon_apply, OrderIso.symm_apply_apply]

@[simp, grind =]
theorem toTClosed_bot : (⊥ : ConditionalCon A).toTClosed = ⊤ := by
  rw [← ConditionalSpace.TClosed.conditionalCon_top, toTClosed_conditionalCon]

@[simp, grind =]
theorem toTClosed_top : (⊤ : ConditionalCon A).toTClosed = ⊥ := by
  rw [← ConditionalSpace.TClosed.conditionalCon_bot, toTClosed_conditionalCon]

end ToTClosed

end ConditionalCon

namespace ConditionalAlgebra

/-- Dual order isomorphism between the lattice `ConditionalCon A` of congruences of a conditional
algebra `A` and the lattice `ConditionalSpace.TClosed (StoneSpectrum A)` of $T$-closed subsets of
its expanded Stone space. -/
def congruenceOrderIsoTClosed (A : Type*) [ConditionalAlgebra A] :
    ConditionalCon A ≃o (ConditionalSpace.TClosed (StoneSpectrum A))ᵒᵈ where
  toFun θ := OrderDual.toDual θ.toTClosed
  invFun Y := (OrderDual.ofDual Y).conditionalCon
  left_inv θ := ConditionalCon.conditionalCon_toTClosed θ
  right_inv Y := congrArg OrderDual.toDual
    (ConditionalCon.toTClosed_conditionalCon (OrderDual.ofDual Y))
  map_rel_iff' {θ₁ θ₂} := by
    change θ₂.toTClosed ≤ θ₁.toTClosed ↔ θ₁ ≤ θ₂
    rw [← ConditionalSpace.TClosed.toCloseds_le_iff,
      ConditionalCon.toCloseds_toTClosed, ConditionalCon.toCloseds_toTClosed,
      (closedsOrderIsoBooleanCon A).symm.le_iff_le, OrderDual.toDual_le_toDual,
      ConditionalCon.toBooleanCon_le_iff]

lemma congruenceOrderIsoTClosed_def (A : Type*) [ConditionalAlgebra A] :
    (congruenceOrderIsoTClosed A :
        ConditionalCon A → (ConditionalSpace.TClosed (StoneSpectrum A))ᵒᵈ) =
      fun θ ↦ OrderDual.toDual θ.toTClosed := rfl

@[simp, grind =]
lemma congruenceOrderIsoTClosed_apply {A : Type*} [ConditionalAlgebra A]
    (θ : ConditionalCon A) :
    congruenceOrderIsoTClosed A θ = OrderDual.toDual θ.toTClosed := rfl

@[simp, grind =]
lemma congruenceOrderIsoTClosed_symm_apply {A : Type*} [ConditionalAlgebra A]
    (Y : (ConditionalSpace.TClosed (StoneSpectrum A))ᵒᵈ) :
    (congruenceOrderIsoTClosed A).symm Y = (OrderDual.ofDual Y).conditionalCon := rfl

/-- Dual order isomorphism from `ConditionalSpace.TClosed (StoneSpectrum A)` to
`(ConditionalCon A)ᵒᵈ` via $Y \mapsto \theta(Y)$. -/
def tClosedOrderIsoCongruence (A : Type*) [ConditionalAlgebra A] :
    ConditionalSpace.TClosed (StoneSpectrum A) ≃o (ConditionalCon A)ᵒᵈ where
  toFun Y := OrderDual.toDual Y.conditionalCon
  invFun θ := (OrderDual.ofDual θ).toTClosed
  left_inv Y := ConditionalCon.toTClosed_conditionalCon Y
  right_inv θ := congrArg OrderDual.toDual
    (ConditionalCon.conditionalCon_toTClosed (OrderDual.ofDual θ))
  map_rel_iff' {Y₁ Y₂} := by
    change Y₂.conditionalCon ≤ Y₁.conditionalCon ↔ Y₁ ≤ Y₂
    rw [← ConditionalCon.toBooleanCon_le_iff,
      ConditionalSpace.TClosed.toBooleanCon_conditionalCon,
      ConditionalSpace.TClosed.toBooleanCon_conditionalCon,
      ← ConditionalSpace.TClosed.toCloseds_le_iff]
    exact (closedsOrderIsoBooleanCon A).map_rel_iff

lemma tClosedOrderIsoCongruence_def (A : Type*) [ConditionalAlgebra A] :
    (tClosedOrderIsoCongruence A :
        ConditionalSpace.TClosed (StoneSpectrum A) → (ConditionalCon A)ᵒᵈ) =
      fun Y ↦ OrderDual.toDual Y.conditionalCon := rfl

@[simp, grind =]
lemma tClosedOrderIsoCongruence_apply {A : Type*} [ConditionalAlgebra A]
    (Y : ConditionalSpace.TClosed (StoneSpectrum A)) :
    tClosedOrderIsoCongruence A Y = OrderDual.toDual Y.conditionalCon := rfl

@[simp, grind =]
lemma tClosedOrderIsoCongruence_symm_apply {A : Type*} [ConditionalAlgebra A]
    (θ : (ConditionalCon A)ᵒᵈ) :
    (tClosedOrderIsoCongruence A).symm θ = (OrderDual.ofDual θ).toTClosed := rfl

end ConditionalAlgebra

namespace ConditionalSpace

/-- Spatial dual order isomorphism between congruences of `TopologicalSpace.Clopens X` and
$T$-closed subsets of an arbitrary conditional space `X`. -/
noncomputable def congruenceClopensOrderIsoTClosed (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X] :
    ConditionalCon (TopologicalSpace.Clopens X) ≃o (TClosed X)ᵒᵈ :=
  (ConditionalAlgebra.congruenceOrderIsoTClosed (TopologicalSpace.Clopens X)).trans
    (OrderIso.dual (ConditionalSpaceEquiv.tClosedOrderIso (evalEquiv X)).symm)

lemma congruenceClopensOrderIsoTClosed_def (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X] :
    (congruenceClopensOrderIsoTClosed X :
        ConditionalCon (TopologicalSpace.Clopens X) → (TClosed X)ᵒᵈ) =
      fun θ ↦ OrderDual.toDual
        ((ConditionalSpaceEquiv.tClosedOrderIso (evalEquiv X)).symm θ.toTClosed) := rfl

@[simp, grind =]
lemma congruenceClopensOrderIsoTClosed_apply {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
    (θ : ConditionalCon (TopologicalSpace.Clopens X)) :
    congruenceClopensOrderIsoTClosed X θ =
      OrderDual.toDual
        ((ConditionalSpaceEquiv.tClosedOrderIso (evalEquiv X)).symm θ.toTClosed) := rfl

@[simp, grind =]
lemma congruenceClopensOrderIsoTClosed_symm_apply {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
    (Y : (TClosed X)ᵒᵈ) :
    (congruenceClopensOrderIsoTClosed X).symm Y =
      (ConditionalSpaceEquiv.tClosedOrderIso (evalEquiv X)
        (OrderDual.ofDual Y)).conditionalCon := rfl

end ConditionalSpace

/-! ### Concrete positive and separating witnesses -/

section Witnesses

namespace TrivialCondAlgebra

/-- On `TrivialCondAlgebra A`, a subset of `StoneSpectrum (TrivialCondAlgebra A)` is `IsTClosed`
if and only if it is topologically closed. -/
theorem isTClosed_iff_isClosed {A : Type*} [BooleanAlgebra A]
    (Y : Set (StoneSpectrum (TrivialCondAlgebra A))) :
    ConditionalSpace.IsTClosed Y ↔ IsClosed Y := by
  refine ⟨ConditionalSpace.IsTClosed.isClosed, fun hY ↦ ?_⟩
  let Yc : TopologicalSpace.Closeds (StoneSpectrum (TrivialCondAlgebra A)) := ⟨Y, hY⟩
  exact (ConditionalAlgebra.isConditionalCon_booleanConOfClosed_iff Yc).mp
    fun _ _ _ _ _ hb ↦ by simpa [condi_eq] using hb

/-- Strict intermediate singleton $T$-closed set `{trivialBoolProdFst}` on
`StoneSpectrum (TrivialCondAlgebra (Bool × Bool))`. -/
noncomputable def singletonFstTClosed :
    ConditionalSpace.TClosed (StoneSpectrum (TrivialCondAlgebra (Bool × Bool))) where
  toCloseds := {trivialBoolProdFst}
  isTClosed' := (isTClosed_iff_isClosed _).mpr isClosed_singleton

/-- Concrete witness on `TrivialCondAlgebra (Bool × Bool)`: `singletonFstTClosed` satisfies
`⊥ < T < ⊤`, inducing a strict intermediate congruence `⊥ < θ < ⊤` whose quotient conditional
algebra `θ.Quotient` is nontrivial and identifies `of (true, true)` with `of (true, false)`. -/
theorem boolProd_congruence_witness :
    let T := singletonFstTClosed
    let θ := T.conditionalCon
    (⊥ : ConditionalSpace.TClosed (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) < T ∧
      T < ⊤ ∧
      (⊥ : ConditionalCon (TrivialCondAlgebra (Bool × Bool))) < θ ∧
      θ < ⊤ ∧
      Nontrivial θ.Quotient ∧
      ConditionalCon.mk θ (of (true, true)) = ConditionalCon.mk θ (of (true, false)) ∧
      (of (true, true) : TrivialCondAlgebra (Bool × Bool)) ≠ of (true, false) := by
  intro T θ
  have hbotT : (⊥ : ConditionalSpace.TClosed _) < T := by
    refine lt_of_le_of_ne bot_le fun h ↦
      ConditionalSpace.TClosed.notMem_bot trivialBoolProdFst ?_
    rw [h, ← ConditionalSpace.TClosed.mem_toCloseds]
    rfl
  have htopT : T < ⊤ := by
    refine lt_of_le_of_ne le_top fun h ↦ boolProd_ultrafilterFrame_witness.1 ?_
    have hmem : trivialBoolProdSnd ∈ T := by
      rw [h]; exact ConditionalSpace.TClosed.mem_top _
    rw [← ConditionalSpace.TClosed.mem_toCloseds] at hmem
    exact hmem.symm
  have hbotθ : (⊥ : ConditionalCon _) < θ := by
    have h := (ConditionalAlgebra.tClosedOrderIsoCongruence
      (TrivialCondAlgebra (Bool × Bool))).lt_iff_lt.mpr htopT
    rw [ConditionalAlgebra.tClosedOrderIsoCongruence_apply,
      ConditionalAlgebra.tClosedOrderIsoCongruence_apply,
      OrderDual.toDual_lt_toDual, ConditionalSpace.TClosed.conditionalCon_top] at h
    exact h
  have htopθ : θ < ⊤ := by
    have h := (ConditionalAlgebra.tClosedOrderIsoCongruence
      (TrivialCondAlgebra (Bool × Bool))).lt_iff_lt.mpr hbotT
    rw [ConditionalAlgebra.tClosedOrderIsoCongruence_apply,
      ConditionalAlgebra.tClosedOrderIsoCongruence_apply,
      OrderDual.toDual_lt_toDual, ConditionalSpace.TClosed.conditionalCon_bot] at h
    exact h
  have hnt : Nontrivial θ.Quotient :=
    (ConditionalCon.nontrivial_quotient_iff_ne_top θ).mpr htopθ.ne
  have hmk : ConditionalCon.mk θ (of (true, true)) = ConditionalCon.mk θ (of (true, false)) := by
    rw [ConditionalCon.mk_eq_mk_iff, ConditionalSpace.TClosed.conditionalCon_apply,
      ← ConditionalSpace.TClosed.coe_toCloseds]
    change ({trivialBoolProdFst} : Set _) ∩ StoneSpectrum.basicSet (of (true, true)) =
      ({trivialBoolProdFst} : Set _) ∩ StoneSpectrum.basicSet (of (true, false))
    ext u
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, StoneSpectrum.mem_basicSet]
    have htf : of (true, false) ∈ trivialBoolProdFst := by
      change of (true, false) ∈ ((BooleanAlgebra.primePFilterEquivBoolHom _).symm _).1
      rw [BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply]; rfl
    have htt : of (true, true) ∈ trivialBoolProdFst := trivialBoolProdFst.top_mem
    exact ⟨fun ⟨hu, _⟩ ↦ ⟨hu, hu ▸ htf⟩, fun ⟨hu, _⟩ ↦ ⟨hu, hu ▸ htt⟩⟩
  have hne : (of (true, true) : TrivialCondAlgebra (Bool × Bool)) ≠ of (true, false) :=
    fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).2) h).symm
  exact ⟨hbotT, htopT, hbotθ, htopθ, hnt, hmk, hne⟩

end TrivialCondAlgebra

namespace ConstCondAlgebra

/-- Second-coordinate ultrafilter in `StoneSpectrum ConstCondAlgebra`, containing `x` iff
`(of.symm x).2 = true`. -/
noncomputable def sndPoint : StoneSpectrum ConstCondAlgebra :=
  let φ : BoundedLatticeHom ConstCondAlgebra Bool :=
    { toFun := fun x ↦ (of.symm x).2
      map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_top' := rfl, map_bot' := rfl }
  let F := (BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm φ
  ⟨F.1, F.2⟩

private lemma mem_sndPoint_iff {x : ConstCondAlgebra} :
    x ∈ sndPoint ↔ (of.symm x).2 = true := by
  change x ∈ ((BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm _).1 ↔ _
  rw [BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply]; rfl

/-- On `ConstCondAlgebra`, the Boolean congruence `booleanConOfClosed {sndPoint}` is not
compatible with `▷`: it identifies `of (false, true)` with `⊤`, whereas `⊥ ▷ of (false, true) =
of (true, false) ∉ sndPoint` and `⊥ ▷ ⊤ = ⊤ ∈ sndPoint`. -/
theorem not_isConditionalCon_singleton_sndPoint :
    ¬ (booleanConOfClosed
        ({sndPoint} :
          TopologicalSpace.Closeds (StoneSpectrum ConstCondAlgebra))).IsConditionalCon := by
  let Y : TopologicalSpace.Closeds (StoneSpectrum ConstCondAlgebra) := {sndPoint}
  intro hcon
  have hrel : booleanConOfClosed Y (of (false, true)) ⊤ := by
    rw [booleanConOfClosed_apply]
    change ({sndPoint} : Set _) ∩ StoneSpectrum.basicSet (of (false, true)) =
      ({sndPoint} : Set _) ∩ StoneSpectrum.basicSet ⊤
    ext u
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, StoneSpectrum.mem_basicSet]
    have hft : of (false, true) ∈ sndPoint := mem_sndPoint_iff.mpr rfl
    exact ⟨fun ⟨hu, _⟩ ↦ ⟨hu, hu ▸ sndPoint.top_mem⟩, fun ⟨hu, _⟩ ↦ ⟨hu, hu ▸ hft⟩⟩
  have hcond : booleanConOfClosed Y ((⊥ : ConstCondAlgebra) ▷ of (false, true)) (⊥ ▷ ⊤) :=
    hcon ((booleanConOfClosed Y).refl ⊥) hrel
  have htf_eq : ((⊥ : ConstCondAlgebra) ▷ of (false, true)) = of (true, false) := rfl
  have htop_eq : ((⊥ : ConstCondAlgebra) ▷ ⊤) = ⊤ := rfl
  rw [htf_eq, htop_eq, booleanConOfClosed_apply] at hcond
  have hmem : sndPoint ∈ (Y : Set _) ∩ StoneSpectrum.basicSet (of (true, false)) := by
    rw [hcond]
    exact ⟨rfl, sndPoint.top_mem⟩
  exact Bool.false_ne_true (mem_sndPoint_iff.mp hmem.2)

/-- On `StoneSpectrum ConstCondAlgebra`, the closed singleton `{sndPoint}` is not `IsTClosed`. -/
theorem not_isTClosed_singleton_sndPoint :
    ¬ ConditionalSpace.IsTClosed ({sndPoint} : Set (StoneSpectrum ConstCondAlgebra)) := by
  let Y : TopologicalSpace.Closeds (StoneSpectrum ConstCondAlgebra) := {sndPoint}
  exact fun h ↦ not_isConditionalCon_singleton_sndPoint
    ((ConditionalAlgebra.isConditionalCon_booleanConOfClosed_iff Y).mpr h)

/-- Separating witness on `ConstCondAlgebra`: there exists a nonempty proper closed subset `Y` of
`StoneSpectrum ConstCondAlgebra` that is not `IsTClosed` and whose Stone Boolean congruence is not
a conditional congruence. -/
theorem exists_isClosed_not_isTClosed :
    ∃ Y : TopologicalSpace.Closeds (StoneSpectrum ConstCondAlgebra),
      (Y : Set (StoneSpectrum ConstCondAlgebra)).Nonempty ∧
        (Y : Set (StoneSpectrum ConstCondAlgebra)) ≠ Set.univ ∧
        ¬ ConditionalSpace.IsTClosed (Y : Set (StoneSpectrum ConstCondAlgebra)) ∧
        ¬ (booleanConOfClosed Y).IsConditionalCon := by
  refine ⟨{sndPoint}, ⟨sndPoint, rfl⟩, fun huniv ↦ ?_,
    not_isTClosed_singleton_sndPoint, not_isConditionalCon_singleton_sndPoint⟩
  let φ₁ : BoundedLatticeHom ConstCondAlgebra Bool :=
    { toFun := fun x ↦ (of.symm x).1
      map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_top' := rfl, map_bot' := rfl }
  let u : StoneSpectrum ConstCondAlgebra :=
    ⟨((BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm φ₁).1,
      ((BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm φ₁).2⟩
  have hu : u = sndPoint := by
    have huniv' : ({sndPoint} : Set (StoneSpectrum ConstCondAlgebra)) = Set.univ := huniv
    have hmem : u ∈ ({sndPoint} : Set (StoneSpectrum ConstCondAlgebra)) := by
      rw [huniv']; trivial
    exact hmem
  have htf : of (true, false) ∈ u :=
    (BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply φ₁ (of (true, false))).mpr rfl
  rw [hu, mem_sndPoint_iff] at htf
  exact Bool.false_ne_true htf

end ConstCondAlgebra

end Witnesses

end Papers.arxiv_2404_13480
