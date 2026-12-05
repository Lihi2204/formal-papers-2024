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

public import Papers.arxiv_2404_13480.MultiModalAntitone
public import Papers.arxiv_2404_13480.CanonicalExtension

/-!
# Canonical Extensions of Multi-Modal Antitone Algebras and Comparison with Conditional Algebras

This module formalizes canonical extensions of multi-modal antitone algebras and their relationship
with canonical extensions of conditional algebras:

1. **Canonical extensions of MMAs**: `ComplexMMA` ($\mathsf{Em}(\mathfrak{M})$), the canonical
   complex `MultiModalAntitoneAlgebra` instance with indexing subalgebra $\varphi[B]$, the Stone
   embedding `ComplexMMA.stoneEmbedding` (`ComplexMMA.stoneEmbedding_box`), and the order
   isomorphism `ComplexMMA.indexSubalgOrderIso`.
2. **Comparison of canonical extensions**: `sup_condi_le_iff_conseq_principal_subset`,
   `mmaPreimageFilter_eq_conseqFilter_principal`, consequent-filter union decompositions
   (`conseqFilter_eq_biUnion_mmaPreimageFilter`, `conseqFilter_le_iff_forall_mmaRel`),
   coincidence of `[Q_a]` with $\Box_{\varphi(a)}$ (`boxRel_mmaRel_eq_fullTCondi`,
   `boxRel_mmaRel_eq_condiPi`), and canonical-extension formulas for `condiPi`
   (`condiPi_eq_iInter_biUnion_condiPi_basicSet`, `condiPi_eq_iInter_biUnion_boxRel`).
3. **Concrete non-full witness**: `BoolProdProperMMA` on `Bool × Bool` with strict proper indexing
   subalgebra `⊥ < ⊤` (`BoolProdProperMMA.boolProdProperMMA_witness`).

## Main declarations

- `Papers.arxiv_2404_13480.ComplexMMA`, `ComplexMMA.instMultiModalAntitoneAlgebra`,
  `ComplexMMA.stoneEmbedding`, `ComplexMMA.stoneEmbedding_box`, `ComplexMMA.indexSubalgOrderIso`
- `ConditionalAlgebra.sup_condi_le_iff_conseq_principal_subset`,
  `ConditionalAlgebra.mmaPreimageFilter_eq_conseqFilter_principal`,
  `ConditionalAlgebra.conseqFilter_eq_biUnion_mmaPreimageFilter`,
  `ConditionalAlgebra.conseqFilter_le_iff_forall_mmaRel`,
  `ConditionalAlgebra.boxRel_mmaRel_eq_fullTCondi`,
  `ConditionalAlgebra.boxRel_mmaRel_eq_condiPi`,
  `ConditionalAlgebra.condiPi_eq_iInter_biUnion_condiPi_basicSet`,
  `ConditionalAlgebra.condiPi_eq_iInter_biUnion_boxRel`
- `BoolProdProperMMA`, `BoolProdProperMMA.boolProdProperMMA_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 3 (lines 751–891):

- Theorem 3.3 (`\label{th:MMA-closed-for-CE}`, lines 751–753, 813–820): `ComplexMMA`,
  `ComplexMMA.instMultiModalAntitoneAlgebra`, `ComplexMMA.stoneEmbedding`,
  `ComplexMMA.stoneEmbedding_box`, `ComplexMMA.indexSubalgOrderIso`.
- Lemma 3.7 (`\label{lem:Box-and-D}`, lines 835–845):
  `ConditionalAlgebra.sup_condi_le_iff_conseq_principal_subset`,
  `ConditionalAlgebra.mmaPreimageFilter_eq_conseqFilter_principal`.
- Lemma 3.8 (`\label{lem:props-for-Box}` & `\eqref{eq:for-th-CA-MMA}`, lines 847–866):
  `ConditionalAlgebra.conseqFilter_eq_biUnion_setOf_condi`,
  `ConditionalAlgebra.conseqFilter_eq_biUnion_mmaPreimageFilter`,
  `ConditionalAlgebra.conseqFilter_le_iff_forall_mmaRel`,
  `ConditionalAlgebra.ultrafilterRel_closedOfPFilter_iff_forall_mmaRel`.
- Theorem 3.9 (lines 868–890): `ConditionalAlgebra.boxRel_mmaRel_eq_fullTCondi`,
  `ConditionalAlgebra.boxRel_mmaRel_eq_condiPi`,
  `ConditionalAlgebra.boxRel_mmaRel_open_eq_biUnion_basicSet`,
  `ConditionalAlgebra.condiPi_eq_iInter_biUnion_condiPi_basicSet`,
  `ConditionalAlgebra.condiPi_eq_iInter_biUnion_boxRel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Canonical extension `ComplexMMA` and Stone embedding -/

/-- The canonical complex multi-modal antitone algebra $\mathsf{Em}(\mathfrak{M})$ of a
`MultiModalAntitoneAlgebra A`, defined on `Set (StoneSpectrum A)` with indexing subalgebra
$\varphi[B]$ and modal operators $[Q_b]$. -/
def ComplexMMA (A : Type*) [MultiModalAntitoneAlgebra A] : Type _ := Set (StoneSpectrum A)

namespace ComplexMMA

variable {A : Type*} [MultiModalAntitoneAlgebra A]

/-- Canonical equivalence identifying `Set (StoneSpectrum A)` with `ComplexMMA A`. -/
def ofSet : Set (StoneSpectrum A) ≃ ComplexMMA A := Equiv.refl (Set (StoneSpectrum A))

/-- Power-set `BooleanAlgebra` structure on `ComplexMMA A`. -/
instance instBooleanAlgebra : BooleanAlgebra (ComplexMMA A) :=
  inferInstanceAs (BooleanAlgebra (Set (StoneSpectrum A)))

/-- Point membership on `ComplexMMA A` inherited from `Set (StoneSpectrum A)`. -/
instance instMembership : Membership (StoneSpectrum A) (ComplexMMA A) :=
  inferInstanceAs (Membership (StoneSpectrum A) (Set (StoneSpectrum A)))

/-- `ComplexMMA A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (ComplexMMA A) :=
  let ⟨u⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  ⟨⊥, ⊤, fun h ↦ Set.notMem_empty u (by
    have hu : u ∈ (⊥ : ComplexMMA A) := by rw [h]; trivial
    exact hu)⟩

/-- Extensionality for `ComplexMMA A` via ultrafilter membership. -/
@[ext] theorem ext {X Y : ComplexMMA A} (h : ∀ u, u ∈ X ↔ u ∈ Y) : X = Y := Set.ext h

/-- Point membership in `ofSet X`. -/
@[simp, grind =] lemma mem_ofSet_iff {X : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ (ofSet X : ComplexMMA A) ↔ u ∈ X := Iff.rfl

/-- Point membership in `ofSet.symm X`. -/
@[simp, grind =] lemma mem_ofSet_symm_iff {X : ComplexMMA A} {u : StoneSpectrum A} :
    u ∈ (ofSet.symm X : Set (StoneSpectrum A)) ↔ u ∈ X := Iff.rfl

/-- `ofSet` sends `Set.univ` to `⊤`. -/
@[simp, grind =] lemma ofSet_top : (ofSet Set.univ : ComplexMMA A) = ⊤ := rfl

/-- `ofSet` sends `∅` to `⊥`. -/
@[simp, grind =] lemma ofSet_bot : (ofSet ∅ : ComplexMMA A) = ⊥ := rfl

/-- `ofSet` commutes with complementation. -/
@[simp, grind =] lemma ofSet_compl (X : Set (StoneSpectrum A)) :
    (ofSet Xᶜ : ComplexMMA A) = (ofSet X)ᶜ := rfl

/-- `ofSet` sends set union to join. -/
@[simp, grind =] lemma ofSet_union (X Y : Set (StoneSpectrum A)) :
    (ofSet (X ∪ Y) : ComplexMMA A) = ofSet X ⊔ ofSet Y := rfl

/-- `ofSet` sends set intersection to meet. -/
@[simp, grind =] lemma ofSet_inter (X Y : Set (StoneSpectrum A)) :
    (ofSet (X ∩ Y) : ComplexMMA A) = ofSet X ⊓ ofSet Y := rfl

/-- `ofSet` preserves and reflects inclusion as the Boolean order on `ComplexMMA A`. -/
@[simp, grind =] lemma ofSet_le_ofSet {X Y : Set (StoneSpectrum A)} :
    (ofSet X : ComplexMMA A) ≤ ofSet Y ↔ X ⊆ Y := Iff.rfl

variable (A) in
/-- Canonical Stone bounded-lattice embedding `A → ComplexMMA A` sending `a` to
`ofSet (StoneSpectrum.basicSet a)`. -/
def stoneEmbedding : BoundedLatticeHom A (ComplexMMA A) where
  toFun a := ofSet (StoneSpectrum.basicSet a)
  map_sup' a b := by rw [StoneSpectrum.basicSet_sup, ofSet_union]
  map_inf' a b := by rw [StoneSpectrum.basicSet_inf, ofSet_inter]
  map_top' := by rw [StoneSpectrum.basicSet_top, ofSet_top]
  map_bot' := by rw [StoneSpectrum.basicSet_bot, ofSet_bot]

/-- Evaluating `stoneEmbedding A` at `a` yields `ofSet (StoneSpectrum.basicSet a)`. -/
@[simp, grind =]
lemma stoneEmbedding_apply (a : A) :
    stoneEmbedding A a = ofSet (StoneSpectrum.basicSet a) := rfl

/-- Membership characterization for `ComplexMMA.stoneEmbedding A a`. -/
lemma mem_stoneEmbedding_iff {a : A} {u : StoneSpectrum A} :
    u ∈ stoneEmbedding A a ↔ a ∈ u := Iff.rfl

/-- The Stone bounded-lattice homomorphism `ComplexMMA.stoneEmbedding A` is injective. -/
theorem stoneEmbedding_injective : Function.Injective (stoneEmbedding A) :=
  fun _ _ h ↦ StoneSpectrum.basicSet_injective (ofSet.injective h)

/-- `ComplexMMA.stoneEmbedding A` preserves and reflects the partial order. -/
theorem stoneEmbedding_le_iff {a b : A} : stoneEmbedding A a ≤ stoneEmbedding A b ↔ a ≤ b :=
  StoneSpectrum.basicSet_subset_iff

/-- Canonical preimage in `indexSubalg A` of an element of the Stone image subalgebra
`(indexSubalg A).map (stoneEmbedding A)`. -/
noncomputable def preimageIndex
    (U : (MultiModalAntitoneAlgebra.indexSubalg (A := A)).map (stoneEmbedding A)) :
    MultiModalAntitoneAlgebra.indexSubalg (A := A) :=
  ⟨(BooleanSubalgebra.mem_map.mp U.2).choose,
    (BooleanSubalgebra.mem_map.mp U.2).choose_spec.1⟩

/-- Applying `stoneEmbedding A` to `preimageIndex U` recovers `U`. -/
lemma stoneEmbedding_preimageIndex
    (U : (MultiModalAntitoneAlgebra.indexSubalg (A := A)).map (stoneEmbedding A)) :
    stoneEmbedding A (preimageIndex U : A) = U.1 :=
  (BooleanSubalgebra.mem_map.mp U.2).choose_spec.2

/-- `preimageIndex` preserves and reflects the partial order. -/
lemma preimageIndex_le_iff
    {U₁ U₂ : (MultiModalAntitoneAlgebra.indexSubalg (A := A)).map (stoneEmbedding A)} :
    preimageIndex U₁ ≤ preimageIndex U₂ ↔ U₁ ≤ U₂ := by
  change (preimageIndex U₁ : A) ≤ preimageIndex U₂ ↔ (U₁ : ComplexMMA A) ≤ U₂
  rw [← stoneEmbedding_le_iff, stoneEmbedding_preimageIndex, stoneEmbedding_preimageIndex]

/-- `preimageIndex` is left-inverse to `stoneEmbedding A` on `indexSubalg A`. -/
lemma preimageIndex_stoneEmbedding (b : MultiModalAntitoneAlgebra.indexSubalg (A := A))
    (hb : stoneEmbedding A b ∈
      (MultiModalAntitoneAlgebra.indexSubalg (A := A)).map (stoneEmbedding A)) :
    preimageIndex ⟨stoneEmbedding A b, hb⟩ = b :=
  Subtype.ext (stoneEmbedding_injective (stoneEmbedding_preimageIndex _))

/-- Canonical complex `MultiModalAntitoneAlgebra` structure on `ComplexMMA A` with indexing
subalgebra `indexSubalg.map (stoneEmbedding A)` and necessity operators `[Q_b]`. -/
noncomputable instance instMultiModalAntitoneAlgebra :
    MultiModalAntitoneAlgebra (ComplexMMA A) where
  indexSubalg := (MultiModalAntitoneAlgebra.indexSubalg (A := A)).map (stoneEmbedding A)
  box U X := ofSet (KripkeFrame.boxRel (MultiModalAntitoneAlgebra.mmaRel (preimageIndex U))
    (ofSet.symm X))
  box_top _ := by
    rw [← ofSet_top]
    exact congrArg ofSet (KripkeFrame.boxRel_univ _)
  box_inf _ X Y := by
    rw [← ofSet_inter]
    exact congrArg ofSet (KripkeFrame.boxRel_inter _ (ofSet.symm X) (ofSet.symm Y))
  sup_box_le U₁ U₂ X := by
    have h₁ : preimageIndex U₁ ≤ preimageIndex (U₁ ⊔ U₂) :=
      preimageIndex_le_iff.mpr (@le_sup_left _ _ U₁ U₂)
    have h₂ : preimageIndex U₂ ≤ preimageIndex (U₁ ⊔ U₂) :=
      preimageIndex_le_iff.mpr (@le_sup_right _ _ U₁ U₂)
    rw [← ofSet_inter, ofSet_le_ofSet]
    exact Set.subset_inter
      (MultiModalAntitoneAlgebra.boxRel_mmaRel_anti h₁ (ofSet.symm X))
      (MultiModalAntitoneAlgebra.boxRel_mmaRel_anti h₂ (ofSet.symm X))

/-- The indexing subalgebra of `ComplexMMA A` is the Stone image of `indexSubalg A`. -/
lemma indexSubalg_eq :
    MultiModalAntitoneAlgebra.indexSubalg (A := ComplexMMA A) =
      (MultiModalAntitoneAlgebra.indexSubalg (A := A)).map (stoneEmbedding A) := rfl

/-- Evaluating `box` in `ComplexMMA A` at `ofSet (StoneSpectrum.basicSet b)` recovers
`ofSet (KripkeFrame.boxRel (mmaRel b) X)`. -/
@[simp, grind =]
lemma box_basicSet (b : MultiModalAntitoneAlgebra.indexSubalg (A := A))
    (hb : (ofSet (StoneSpectrum.basicSet (b : A)) : ComplexMMA A) ∈
      MultiModalAntitoneAlgebra.indexSubalg (A := ComplexMMA A))
    (X : Set (StoneSpectrum A)) :
    MultiModalAntitoneAlgebra.box ⟨ofSet (StoneSpectrum.basicSet (b : A)), hb⟩ (ofSet X) =
      ofSet (KripkeFrame.boxRel (MultiModalAntitoneAlgebra.mmaRel b) X) :=
  congrArg (fun c ↦ ofSet (KripkeFrame.boxRel (MultiModalAntitoneAlgebra.mmaRel c) X))
    (preimageIndex_stoneEmbedding b hb)

/-- `ComplexMMA.stoneEmbedding A` maps `indexSubalg A` into `indexSubalg (ComplexMMA A)`. -/
lemma stoneEmbedding_mem_indexSubalg {b : A}
    (hb : b ∈ MultiModalAntitoneAlgebra.indexSubalg (A := A)) :
    stoneEmbedding A b ∈ MultiModalAntitoneAlgebra.indexSubalg (A := ComplexMMA A) :=
  BooleanSubalgebra.mem_map_of_mem (stoneEmbedding A) hb

/-- An element `stoneEmbedding A b` lies in `indexSubalg (ComplexMMA A)` iff `b` lies in
`indexSubalg A`. -/
lemma stoneEmbedding_mem_indexSubalg_iff {b : A} :
    stoneEmbedding A b ∈ MultiModalAntitoneAlgebra.indexSubalg (A := ComplexMMA A) ↔
      b ∈ MultiModalAntitoneAlgebra.indexSubalg (A := A) :=
  BooleanSubalgebra.apply_mem_map_iff (f := stoneEmbedding A) stoneEmbedding_injective

/-- Basic-set characterization of membership in `indexSubalg (ComplexMMA A)`. -/
@[simp, grind =]
lemma basicSet_mem_indexSubalg_iff {b : A} :
    (ofSet (StoneSpectrum.basicSet b) : ComplexMMA A) ∈
        MultiModalAntitoneAlgebra.indexSubalg (A := ComplexMMA A) ↔
      b ∈ MultiModalAntitoneAlgebra.indexSubalg (A := A) :=
  stoneEmbedding_mem_indexSubalg_iff

/-- The Stone embedding `ComplexMMA.stoneEmbedding A` preserves the necessity operators `box`. -/
theorem stoneEmbedding_box (b : MultiModalAntitoneAlgebra.indexSubalg (A := A)) (a : A) :
    stoneEmbedding A (MultiModalAntitoneAlgebra.box b a) =
      MultiModalAntitoneAlgebra.box
        ⟨stoneEmbedding A b, stoneEmbedding_mem_indexSubalg b.2⟩
        (stoneEmbedding A a) := by
  rw [stoneEmbedding_apply (MultiModalAntitoneAlgebra.box b a),
    MultiModalAntitoneAlgebra.basicSet_box]
  exact (box_basicSet b (stoneEmbedding_mem_indexSubalg b.2) (StoneSpectrum.basicSet a)).symm

variable (A) in
/-- Order isomorphism between `indexSubalg A` and `indexSubalg (ComplexMMA A)` induced by
`stoneEmbedding A`. -/
noncomputable def indexSubalgOrderIso :
    MultiModalAntitoneAlgebra.indexSubalg (A := A) ≃o
      MultiModalAntitoneAlgebra.indexSubalg (A := ComplexMMA A) where
  toEquiv := Equiv.ofBijective
    (fun b ↦ ⟨stoneEmbedding A b, stoneEmbedding_mem_indexSubalg b.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (stoneEmbedding_injective (congrArg Subtype.val h)),
      fun U ↦ by
        obtain ⟨b, hb, hUb⟩ := (BooleanSubalgebra.mem_map).mp U.2
        exact ⟨⟨b, hb⟩, Subtype.ext hUb⟩⟩
  map_rel_iff' := stoneEmbedding_le_iff

/-- Coercing `indexSubalgOrderIso A b` to `ComplexMMA A` gives `stoneEmbedding A b`. -/
@[simp, grind =]
lemma coe_indexSubalgOrderIso_apply (b : MultiModalAntitoneAlgebra.indexSubalg (A := A)) :
    (indexSubalgOrderIso A b : ComplexMMA A) = stoneEmbedding A b := rfl

end ComplexMMA

/-! ### Connecting conditional-algebra and multi-modal canonical extensions -/

namespace ConditionalAlgebra

section ComparisonWithMMA

open scoped ConditionalAlgebra

/-- Over any Boolean algebra `A` with a binary operation `condi`, `(C3)` holds if and only if
for every `a : A`, filter `F`, and `b : A`, having `condi c b ∈ F` for some
`c ∈ Order.PFilter.principal a` implies `condi a b ∈ F`. -/
theorem sup_condi_le_iff_conseq_principal_subset {A : Type*} [BooleanAlgebra A]
    (condi : A → A → A) :
    (∀ a b c : A, condi (a ⊔ b) c ≤ condi a c ⊓ condi b c) ↔
      ∀ (a : A) (F : Order.PFilter A) (b : A),
        (∃ c ∈ Order.PFilter.principal a, condi c b ∈ F) → condi a b ∈ F := by
  refine ⟨fun h a F b ⟨c, hc, hcb⟩ ↦ ?_, fun h a b c ↦ ?_⟩
  · have hanti := (sup_condi_le_iff_antitone condi).mp h
    exact F.mem_of_le (hanti b (Order.PFilter.mem_principal.mp hc)) hcb
  · have ha : condi a c ∈ Order.PFilter.principal (condi (a ⊔ b) c) :=
      h a (Order.PFilter.principal (condi (a ⊔ b) c)) c
        ⟨a ⊔ b, Order.PFilter.mem_principal.mpr le_sup_left,
          Order.PFilter.mem_principal.mpr le_rfl⟩
    have hb : condi b c ∈ Order.PFilter.principal (condi (a ⊔ b) c) :=
      h b (Order.PFilter.principal (condi (a ⊔ b) c)) c
        ⟨a ⊔ b, Order.PFilter.mem_principal.mpr le_sup_right,
          Order.PFilter.mem_principal.mpr le_rfl⟩
    exact le_inf (Order.PFilter.mem_principal.mp ha) (Order.PFilter.mem_principal.mp hb)

variable {A : Type*} [ConditionalAlgebra A]

/-- Under `ConditionalAlgebra.toFullMMA A`,
`mmaPreimageFilter ⟨a, BooleanSubalgebra.mem_top⟩ F` coincides with
`conseqFilter F (Order.PFilter.principal a)`. -/
theorem mmaPreimageFilter_eq_conseqFilter_principal (a : A) (F : Order.PFilter A) :
    @MultiModalAntitoneAlgebra.mmaPreimageFilter A
        (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
        ⟨a, BooleanSubalgebra.mem_top⟩ F =
      conseqFilter F (Order.PFilter.principal a) := by
  ext b
  rw [SetLike.mem_coe, SetLike.mem_coe, @MultiModalAntitoneAlgebra.mem_mmaPreimageFilter_iff A
    (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra,
    ConditionalAlgebra.toFullMMA_box, mem_conseqFilter_iff]
  exact ⟨fun hab ↦ ⟨a, Order.PFilter.mem_principal.mpr le_rfl, hab⟩,
    fun ⟨c, hc, hcb⟩ ↦ F.mem_of_le (condi_anti_left (Order.PFilter.mem_principal.mp hc)) hcb⟩

/-- Set-level consequent filter formula: `conseqFilter F H` equals `⋃ a ∈ H, {b | a ▷ b ∈ F}`. -/
theorem conseqFilter_eq_biUnion_setOf_condi (F H : Order.PFilter A) :
    (conseqFilter F H : Set A) = ⋃ a ∈ H, {b : A | a ▷ b ∈ F} := by
  ext b
  simp only [SetLike.mem_coe, mem_conseqFilter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop]

/-- Under `ConditionalAlgebra.toFullMMA A`, `conseqFilter F H` equals the union of
`mmaPreimageFilter ⟨a, BooleanSubalgebra.mem_top⟩ F` over `a ∈ H`. -/
theorem conseqFilter_eq_biUnion_mmaPreimageFilter (F H : Order.PFilter A) :
    (conseqFilter F H : Set A) =
      ⋃ a ∈ H, (@MultiModalAntitoneAlgebra.mmaPreimageFilter A
        (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
        ⟨a, BooleanSubalgebra.mem_top⟩ F : Set A) := by
  rw [conseqFilter_eq_biUnion_principal F H]
  refine Set.iUnion₂_congr fun a _ ↦ ?_
  rw [mmaPreimageFilter_eq_conseqFilter_principal a F]

/-- Under `ConditionalAlgebra.toFullMMA A`, `conseqFilter u.toPFilter F ≤ v.toPFilter` holds iff
`mmaRel ⟨a, BooleanSubalgebra.mem_top⟩ u v` holds for every `a ∈ F`. -/
theorem conseqFilter_le_iff_forall_mmaRel (u v : StoneSpectrum A) (F : Order.PFilter A) :
    conseqFilter u.toPFilter F ≤ v.toPFilter ↔
      ∀ a ∈ F, @MultiModalAntitoneAlgebra.mmaRel A
        (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
        ⟨a, BooleanSubalgebra.mem_top⟩ u v := by
  change (conseqFilter u.toPFilter F : Set A) ⊆ v ↔ _
  rw [conseqFilter_eq_biUnion_mmaPreimageFilter u.toPFilter F, Set.iUnion₂_subset_iff]
  refine forall₂_congr fun a _ ↦ ?_
  rw [@MultiModalAntitoneAlgebra.mmaRel_def A
    (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra]
  rfl

/-- Under `ConditionalAlgebra.toFullMMA A`, `ultrafilterRel A u (closedOfPFilter F) v` holds iff
`mmaRel ⟨a, BooleanSubalgebra.mem_top⟩ u v` holds for every `a ∈ F`. -/
theorem ultrafilterRel_closedOfPFilter_iff_forall_mmaRel
    (u v : StoneSpectrum A) (F : Order.PFilter A) :
    ultrafilterRel A u (closedOfPFilter F) v ↔
      ∀ a ∈ F, @MultiModalAntitoneAlgebra.mmaRel A
        (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
        ⟨a, BooleanSubalgebra.mem_top⟩ u v := by
  rw [ultrafilterRel_closedOfPFilter_iff]
  exact conseqFilter_le_iff_forall_mmaRel u v F

/-- Under `ConditionalAlgebra.toFullMMA A`,
`KripkeFrame.boxRel (mmaRel ⟨a, BooleanSubalgebra.mem_top⟩) V` coincides with
`TFrame.fullTCondi (ultrafilterRel A) (StoneSpectrum.basicSet a) V`. -/
theorem boxRel_mmaRel_eq_fullTCondi (a : A) (V : Set (StoneSpectrum A)) :
    KripkeFrame.boxRel (@MultiModalAntitoneAlgebra.mmaRel A
        (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
        ⟨a, BooleanSubalgebra.mem_top⟩) V =
      TFrame.fullTCondi (ultrafilterRel A) (StoneSpectrum.basicSet a) V := by
  ext u
  rw [KripkeFrame.mem_boxRel_iff, TFrame.mem_fullTCondi_iff]
  refine ⟨fun hu Z hZa v hrel ↦ ?_, fun hu v huv ↦ ?_⟩
  · obtain ⟨F, rfl, hle⟩ := hrel
    exact hu v ((conseqFilter_le_iff_forall_mmaRel u v F).mp hle a
      (closedOfPFilter_subset_basicSet_iff.mp hZa))
  · have hle : conseqFilter u.toPFilter (Order.PFilter.principal a) ≤ v.toPFilter := by
      rw [← mmaPreimageFilter_eq_conseqFilter_principal a u.toPFilter,
        ← @MultiModalAntitoneAlgebra.mmaRel_def A
          (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra]
      exact huv
    exact hu (StoneSpectrum.basicSet a) Set.Subset.rfl v (ultrafilterRel_basicSet_iff.mpr hle)

/-- Under `ConditionalAlgebra.toFullMMA A`,
`KripkeFrame.boxRel (mmaRel ⟨a, BooleanSubalgebra.mem_top⟩) V` coincides with
`condiPi (StoneSpectrum.basicSet a) V`. -/
theorem boxRel_mmaRel_eq_condiPi (a : A) (V : Set (StoneSpectrum A)) :
    KripkeFrame.boxRel (@MultiModalAntitoneAlgebra.mmaRel A
        (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
        ⟨a, BooleanSubalgebra.mem_top⟩) V =
      condiPi (StoneSpectrum.basicSet a) V := by
  rw [boxRel_mmaRel_eq_fullTCondi a V, fullTCondi_ultrafilterRel_eq_condiPi]

/-- On an open set `O`, `[Q_a](O) = ⋃ b ∈ idealOfOpen O, StoneSpectrum.basicSet (a ▷ b)`. -/
theorem boxRel_mmaRel_open_eq_biUnion_basicSet (a : A) {O : Set (StoneSpectrum A)}
    (hO : IsOpen O) :
    KripkeFrame.boxRel (@MultiModalAntitoneAlgebra.mmaRel A
        (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
        ⟨a, BooleanSubalgebra.mem_top⟩) O =
      ⋃ b ∈ idealOfOpen O, StoneSpectrum.basicSet (a ▷ b) := by
  rw [boxRel_mmaRel_eq_fullTCondi a O,
    fullTCondi_ultrafilterRel_closed_open_eq (StoneSpectrum.isClosed_basicSet a) hO]
  ext u
  simp only [Set.mem_iUnion, mem_pfilterOfSet, mem_idealOfOpen, StoneSpectrum.basicSet_subset_iff,
    StoneSpectrum.mem_basicSet, exists_prop]
  exact ⟨fun ⟨x, hax, b, hbO, hxb⟩ ↦ ⟨b, hbO, u.mem_of_le (condi_anti_left hax) hxb⟩,
    fun ⟨b, hbO, hab⟩ ↦ ⟨a, le_rfl, b, hbO, hab⟩⟩

/-- Canonical extension formula for `condiPi U V` in terms of
`condiPi (StoneSpectrum.basicSet a) (StoneSpectrum.basicSet b)`. -/
theorem condiPi_eq_iInter_biUnion_condiPi_basicSet (U V : Set (StoneSpectrum A)) :
    condiPi U V =
      ⋂ (Y : {Y : Set (StoneSpectrum A) // IsClosed Y ∧ Y ⊆ U}),
        ⋂ (O : {O : Set (StoneSpectrum A) // IsOpen O ∧ V ⊆ O}),
          ⋃ a ∈ pfilterOfSet Y.1, ⋃ b ∈ idealOfOpen O.1,
            condiPi (StoneSpectrum.basicSet a) (StoneSpectrum.basicSet b) := by
  rw [condiPi_def]
  refine Set.iInter_congr fun _ ↦ Set.iInter_congr fun _ ↦ ?_
  refine Set.iUnion₂_congr fun a _ ↦ Set.iUnion₂_congr fun b _ ↦ ?_
  rw [condiPi_basicSet]

/-- Canonical extension formula for `condiPi U V` in terms of
`KripkeFrame.boxRel (mmaRel ⟨a, BooleanSubalgebra.mem_top⟩) O`. -/
theorem condiPi_eq_iInter_biUnion_boxRel (U V : Set (StoneSpectrum A)) :
    condiPi U V =
      ⋂ (Y : {Y : Set (StoneSpectrum A) // IsClosed Y ∧ Y ⊆ U}),
        ⋂ (O : {O : Set (StoneSpectrum A) // IsOpen O ∧ V ⊆ O}),
          ⋃ a ∈ pfilterOfSet Y.1,
            KripkeFrame.boxRel (@MultiModalAntitoneAlgebra.mmaRel A
              (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra
              ⟨a, BooleanSubalgebra.mem_top⟩) O.1 := by
  rw [condiPi_def]
  refine Set.iInter_congr fun Y ↦ Set.iInter_congr fun O ↦ ?_
  refine Set.iUnion₂_congr fun a _ ↦ ?_
  exact (boxRel_mmaRel_open_eq_biUnion_basicSet a O.2.1).symm

end ComparisonWithMMA

end ConditionalAlgebra

/-! ### Concrete non-full witness on `Bool × Bool` -/

/-- Four-element multi-modal antitone algebra on `Bool × Bool` with strict proper indexing
subalgebra `⊥ = {⊥, ⊤}`, where `box ⟨⊥, _⟩ x = ⊤` and `box ⟨⊤, _⟩ x = x`. -/
def BoolProdProperMMA : Type := Bool × Bool

namespace BoolProdProperMMA

/-- Canonical equivalence identifying `Bool × Bool` with `BoolProdProperMMA`. -/
def of : Bool × Bool ≃ BoolProdProperMMA := Equiv.refl (Bool × Bool)

/-- Power-product `BooleanAlgebra` structure on `BoolProdProperMMA`. -/
instance instBooleanAlgebra : BooleanAlgebra BoolProdProperMMA :=
  inferInstanceAs (BooleanAlgebra (Bool × Bool))

/-- `BoolProdProperMMA` is nontrivial. -/
instance instNontrivial : Nontrivial BoolProdProperMMA :=
  inferInstanceAs (Nontrivial (Bool × Bool))

/-- Multi-modal antitone algebra instance on `BoolProdProperMMA` with `indexSubalg = ⊥`. -/
instance instMultiModalAntitoneAlgebra : MultiModalAntitoneAlgebra BoolProdProperMMA where
  indexSubalg := ⊥
  box b x := if (of.symm b.1).1 then x else ⊤
  box_top b := by cases (of.symm b.1).1 <;> rfl
  box_inf b x y := by cases (of.symm b.1).1 <;> simp
  sup_box_le b₁ b₂ x := by
    change (if ((b₁.1 ⊔ b₂.1 : Bool × Bool)).1 then x else ⊤) ≤
      (if (b₁.1 : Bool × Bool).1 then x else ⊤) ⊓ (if (b₂.1 : Bool × Bool).1 then x else ⊤)
    rcases b₁ with ⟨⟨b₁₁, _⟩, _⟩
    rcases b₂ with ⟨⟨b₂₁, _⟩, _⟩
    cases b₁₁ <;> cases b₂₁ <;> simp

/-- Evaluating `box` at the bottom index `⊥` returns `⊤`. -/
lemma box_bot_index (x : BoolProdProperMMA) :
    MultiModalAntitoneAlgebra.box
      (⊥ : MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA)) x = ⊤ := rfl

/-- Evaluating `box` at the top index `⊤` returns `x`. -/
lemma box_top_index (x : BoolProdProperMMA) :
    MultiModalAntitoneAlgebra.box
      (⊤ : MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA)) x = x := rfl

private def fstPoint : StoneSpectrum BoolProdProperMMA :=
  ⟨Order.PFilter.principal (of (true, false)),
    Order.PFilter.isUltrafilter_iff_isPrime.mp
      { isProper := Order.PFilter.isProper_of_notMem (x := ⊥) (by
          rw [Order.PFilter.mem_principal]
          exact fun h ↦ Bool.false_ne_true
            (congrArg (fun p ↦ (of.symm p).1) (eq_bot_iff.mpr h)).symm)
        mem_or_compl := fun ⟨b₁, _⟩ ↦ by
          cases b₁
          · exact Or.inr (Order.PFilter.mem_principal.mpr ⟨le_rfl, bot_le⟩)
          · exact Or.inl (Order.PFilter.mem_principal.mpr ⟨le_rfl, bot_le⟩) }⟩

private def sndPoint : StoneSpectrum BoolProdProperMMA :=
  ⟨Order.PFilter.principal (of (false, true)),
    Order.PFilter.isUltrafilter_iff_isPrime.mp
      { isProper := Order.PFilter.isProper_of_notMem (x := ⊥) (by
          rw [Order.PFilter.mem_principal]
          exact fun h ↦ Bool.false_ne_true
            (congrArg (fun p ↦ (of.symm p).2) (eq_bot_iff.mpr h)).symm)
        mem_or_compl := fun ⟨_, b₂⟩ ↦ by
          cases b₂
          · exact Or.inr (Order.PFilter.mem_principal.mpr ⟨bot_le, le_top⟩)
          · exact Or.inl (Order.PFilter.mem_principal.mpr ⟨bot_le, le_rfl⟩) }⟩

private lemma fstPoint_ne_sndPoint : fstPoint ≠ sndPoint := by
  intro h
  have hmem : of (true, false) ∈ sndPoint := by
    rw [← h]; exact Order.PFilter.mem_principal.mpr le_rfl
  exact Bool.false_ne_true (eq_top_iff.mpr hmem.2)

/-- Concrete non-degenerate witness on `Bool × Bool`: `BoolProdProperMMA` is nontrivial and
strictly non-full (`indexSubalg = ⊥ < ⊤`), separates `box ⊤ ≠ box ⊥` and `[Q_⊤] ≠ [Q_⊥]`,
and embeds faithfully into `ComplexMMA BoolProdProperMMA` (which is also strictly non-full). -/
theorem boolProdProperMMA_witness :
    (⊥ : BoolProdProperMMA) ≠ ⊤ ∧
      MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA) < ⊤ ∧
      ¬ MultiModalAntitoneAlgebra.IsFull BoolProdProperMMA ∧
      MultiModalAntitoneAlgebra.box
          (⊤ : MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA)) ≠
        MultiModalAntitoneAlgebra.box ⊥ ∧
      KripkeFrame.boxRel (MultiModalAntitoneAlgebra.mmaRel
          (⊤ : MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA))) ≠
        KripkeFrame.boxRel (MultiModalAntitoneAlgebra.mmaRel ⊥) ∧
      Function.Injective (ComplexMMA.stoneEmbedding BoolProdProperMMA) ∧
      ¬ MultiModalAntitoneAlgebra.IsFull (ComplexMMA BoolProdProperMMA) := by
  have hne : (⊥ : BoolProdProperMMA) ≠ ⊤ :=
    fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).1) h)
  have hnotMem : of (true, false) ∉
      MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA) := by
    change of (true, false) ∉ (⊥ : BooleanSubalgebra BoolProdProperMMA)
    rw [BooleanSubalgebra.mem_bot]
    rintro (h | h)
    · exact Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).1) h).symm
    · exact Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).2) h)
  have hstrict : MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA) < ⊤ :=
    lt_of_le_of_ne le_top fun h ↦ hnotMem (h ▸ BooleanSubalgebra.mem_top)
  have hnotFull : ¬ MultiModalAntitoneAlgebra.IsFull BoolProdProperMMA :=
    fun h ↦ hstrict.ne (MultiModalAntitoneAlgebra.isFull_iff.mp h)
  have hboxNe :
      MultiModalAntitoneAlgebra.box
          (⊤ : MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA)) ≠
        MultiModalAntitoneAlgebra.box ⊥ := by
    intro h
    have hval := congrFun h (of (true, false))
    rw [box_top_index, box_bot_index] at hval
    exact Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).2) hval)
  have hQNe := MultiModalAntitoneAlgebra.boxRel_mmaRel_ne hboxNe
  have hcomplexNotFull : ¬ MultiModalAntitoneAlgebra.IsFull (ComplexMMA BoolProdProperMMA) := by
    intro h
    have hmem : (ComplexMMA.ofSet ({fstPoint} : Set (StoneSpectrum BoolProdProperMMA)) :
        ComplexMMA BoolProdProperMMA) ∈
        MultiModalAntitoneAlgebra.indexSubalg (A := ComplexMMA BoolProdProperMMA) :=
      (MultiModalAntitoneAlgebra.isFull_iff_forall_mem.mp h) _
    rw [ComplexMMA.indexSubalg_eq] at hmem
    have hbot : MultiModalAntitoneAlgebra.indexSubalg (A := BoolProdProperMMA) = ⊥ := rfl
    rw [hbot, BooleanSubalgebra.map_bot, BooleanSubalgebra.mem_bot] at hmem
    rcases hmem with h0 | h1
    · have hmem0 :
          fstPoint ∈ ComplexMMA.ofSet ({fstPoint} : Set (StoneSpectrum BoolProdProperMMA)) :=
        Set.mem_singleton fstPoint
      rw [h0, ← ComplexMMA.ofSet_bot, ComplexMMA.mem_ofSet_iff] at hmem0
      exact Set.notMem_empty fstPoint hmem0
    · have hmem2 : sndPoint ∈ ({fstPoint} : Set (StoneSpectrum BoolProdProperMMA)) := by
        change sndPoint ∈ ComplexMMA.ofSet ({fstPoint} : Set (StoneSpectrum BoolProdProperMMA))
        rw [h1]
        trivial
      exact fstPoint_ne_sndPoint hmem2.symm
  exact ⟨hne, hstrict, hnotFull, hboxNe, hQNe,
    ComplexMMA.stoneEmbedding_injective, hcomplexNotFull⟩

end BoolProdProperMMA

end Papers.arxiv_2404_13480
