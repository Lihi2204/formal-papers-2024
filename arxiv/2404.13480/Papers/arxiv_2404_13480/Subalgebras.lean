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

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.StoneExtensions
public import Papers.arxiv_2404_13480.BooleanEquivalences
public import Papers.arxiv_2404_13480.UltrafilterFrame
public import Papers.arxiv_2404_13480.TopologicalDuality

/-!
# C-Equivalences and Characterization of Conditional Subalgebras

This module formalizes the first half of Section 7 of *Conditional algebras* (Sergio Celani, Rafał
Gruszczyński, and Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **C-equivalences**: defines `ConditionalSpace.IsCEquivalence`, the bundled structure
   `ConditionalSpace.CEquivalence`, and proves the bottom equivalence `⊥` is a C-equivalence.
2. **Transport**: defines homeomorphism pushforward `BooleanEquivalence.map`,
   `BooleanEquivalence.mapOrderIso`, and conditional space isomorphism transport
   `ConditionalSpaceEquiv.mapCEquivalence` and `ConditionalSpaceEquiv.cEquivalenceOrderIso`.
3. **Characterization of conditional subalgebras**: proves Theorem 7.5
   `ConditionalAlgebra.isCEquivalence_stoneRel_iff` and
   `ConditionalAlgebra.isCEquivalence_iff_condi_mem_subalgebra`, characterizing when the
   Koppelberg Boolean equivalence `stoneRel B` of a Boolean subalgebra `B` is a C-equivalence.

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalSpace.IsCEquivalence`,
  `ConditionalSpace.CEquivalence`, `ConditionalSpace.isCEquivalence_bot`
- `BooleanEquivalence.map`, `BooleanEquivalence.mapOrderIso`,
  `ConditionalSpaceEquiv.isCEquivalence_map_iff`, `ConditionalSpaceEquiv.mapCEquivalence`,
  `ConditionalSpaceEquiv.cEquivalenceOrderIso`
- `ConditionalAlgebra.isCEquivalence_stoneRel_iff`,
  `ConditionalAlgebra.isCEquivalence_iff_condi_mem_subalgebra`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 7 (lines 1181–1299):

- Definition 7.1, Koppelberg correspondence, Definition 7.2, and Lemma 7.3 (`\label{lemma_B}`,
  lines 1186–1251) are formalized in `Papers.arxiv_2404_13480.BooleanEquivalences`.
- Definition 7.4 (lines 1253–1258): `ConditionalSpace.IsCEquivalence`,
  `ConditionalSpace.CEquivalence`.
- Theorem 7.5 (`\label{th:chara_subalgebra}`, lines 1260–1299):
  `ConditionalAlgebra.isCEquivalence_stoneRel_iff`,
  `ConditionalAlgebra.isCEquivalence_iff_condi_mem_subalgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### C-equivalences on conditional spaces -/

namespace ConditionalSpace

section CEquivalenceDef

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- A Boolean equivalence `E` on a conditional space `X` is a **C-equivalence** if whenever
`E x y` and `ConditionalSpace.rel x Y x'` for a closed set `Y`, there exist `y' : X` and a
closed set `C : Set X` such that `E x' y'`, `ConditionalSpace.rel y C y'`, and `RelLe E C Y`. -/
def IsCEquivalence (E : BooleanEquivalence X) : Prop :=
  ∀ (x x' y : X) (Y : Set X), IsClosed Y → E x y → ConditionalSpace.rel x Y x' →
    ∃ y' : X, ∃ C : Set X, IsClosed C ∧ E x' y' ∧ ConditionalSpace.rel y C y' ∧ RelLe E C Y

/-- Definitional unfolding of `ConditionalSpace.IsCEquivalence`. -/
lemma isCEquivalence_def (E : BooleanEquivalence X) :
    IsCEquivalence E =
      ∀ (x x' y : X) (Y : Set X), IsClosed Y → E x y → ConditionalSpace.rel x Y x' →
        ∃ y' : X, ∃ C : Set X, IsClosed C ∧ E x' y' ∧ ConditionalSpace.rel y C y' ∧
          RelLe E C Y := rfl

@[simp, grind =]
lemma isCEquivalence_iff {E : BooleanEquivalence X} :
    IsCEquivalence E ↔
      ∀ (x x' y : X) (Y : Set X), IsClosed Y → E x y → ConditionalSpace.rel x Y x' →
        ∃ y' : X, ∃ C : Set X, IsClosed C ∧ E x' y' ∧ ConditionalSpace.rel y C y' ∧
          RelLe E C Y := Iff.rfl

/-- The equality equivalence `⊥ : BooleanEquivalence X` is a C-equivalence on every conditional
space `X`. -/
theorem isCEquivalence_bot : IsCEquivalence (⊥ : BooleanEquivalence X) := by
  intro x x' y Y hY hxy hrel
  rw [BooleanEquivalence.bot_apply_of_totallySeparated] at hxy
  subst hxy
  refine ⟨x', Y, hY, (⊥ : BooleanEquivalence X).refl x', hrel, fun z hz ↦ ?_⟩
  exact ⟨z, hz, (⊥ : BooleanEquivalence X).refl z⟩

end CEquivalenceDef

/-- A bundled **C-equivalence** on a conditional space `X`: a `BooleanEquivalence X` satisfying
`ConditionalSpace.IsCEquivalence`. -/
@[ext]
structure CEquivalence (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [ConditionalSpace X] extends BooleanEquivalence X where
  /-- The C-equivalence condition on `toBooleanEquivalence`. -/
  isCEquivalence' : IsCEquivalence toBooleanEquivalence

namespace CEquivalence

section BasicAPI

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- Forgetting `isCEquivalence'` from `CEquivalence X` to `BooleanEquivalence X` is injective. -/
theorem toBooleanEquivalence_injective :
    Function.Injective (toBooleanEquivalence : CEquivalence X → BooleanEquivalence X)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` coercion of a `CEquivalence X` to its underlying binary relation. -/
instance instFunLike : FunLike (CEquivalence X) X (X → Prop) where
  coe E := E.toBooleanEquivalence
  coe_injective := DFunLike.coe_injective.comp toBooleanEquivalence_injective

@[simp] lemma coe_toBooleanEquivalence (E : CEquivalence X) :
    (E.toBooleanEquivalence : X → X → Prop) = E := rfl

@[simp] lemma coe_mk (E : BooleanEquivalence X) (hE : IsCEquivalence E) :
    (CEquivalence.mk E hE : X → X → Prop) = E := rfl

/-- Every bundled `CEquivalence X` satisfies `ConditionalSpace.IsCEquivalence`. -/
theorem isCEquivalence (E : CEquivalence X) : IsCEquivalence E.toBooleanEquivalence :=
  E.isCEquivalence'

/-- Reflexivity of a `CEquivalence`. -/
@[refl] theorem refl (E : CEquivalence X) (x : X) : E x x := E.toBooleanEquivalence.refl x

/-- Symmetry of a `CEquivalence`. -/
@[symm] theorem symm (E : CEquivalence X) {x y : X} : E x y → E y x :=
  E.toBooleanEquivalence.symm

/-- Transitivity of a `CEquivalence`. -/
@[trans] theorem trans (E : CEquivalence X) {x y z : X} : E x y → E y z → E x z :=
  E.toBooleanEquivalence.trans

/-- Partial order on `CEquivalence X` inherited from `BooleanEquivalence X`. -/
instance instPartialOrder : PartialOrder (CEquivalence X) :=
  PartialOrder.lift toBooleanEquivalence toBooleanEquivalence_injective

@[simp, grind =] lemma le_def {E₁ E₂ : CEquivalence X} :
    E₁ ≤ E₂ ↔ ∀ ⦃x y : X⦄, E₁ x y → E₂ x y := Iff.rfl

/-- Inclusion of `CEquivalence X` agrees with inclusion of underlying Boolean equivalences. -/
theorem toBooleanEquivalence_le_iff {E₁ E₂ : CEquivalence X} :
    E₁.toBooleanEquivalence ≤ E₂.toBooleanEquivalence ↔ E₁ ≤ E₂ := Iff.rfl

/-- Finest C-equivalence `⊥`, equal to the equality equivalence on `X`. -/
instance instBot : Bot (CEquivalence X) where
  bot := ⟨⊥, isCEquivalence_bot⟩

/-- Default `Inhabited` instance on `CEquivalence X` via `⊥`. -/
instance instInhabited : Inhabited (CEquivalence X) := ⟨⊥⟩

@[simp, grind =] lemma toBooleanEquivalence_bot :
    (⊥ : CEquivalence X).toBooleanEquivalence = ⊥ := rfl

@[simp, grind =] theorem bot_apply (x y : X) : (⊥ : CEquivalence X) x y ↔ x = y :=
  BooleanEquivalence.bot_apply_of_totallySeparated x y

end BasicAPI

end CEquivalence

end ConditionalSpace

/-! ### Transport along homeomorphisms and conditional space isomorphisms -/

namespace BooleanEquivalence

section Map

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transport a `BooleanEquivalence X` along a homeomorphism `e : X ≃ₜ Y`. -/
def map (e : X ≃ₜ Y) (E : BooleanEquivalence X) : BooleanEquivalence Y where
  toSetoid :=
    { r := fun y₁ y₂ ↦ E (e.symm y₁) (e.symm y₂)
      iseqv :=
        { refl := fun y ↦ E.refl (e.symm y)
          symm := fun h ↦ E.symm h
          trans := fun h₁ h₂ ↦ E.trans h₁ h₂ } }
  separated := fun {y₁ y₂} h ↦ by
    obtain ⟨U, hUcl, hy₁, hy₂⟩ := E.separated h
    refine ⟨TopologicalSpace.Clopens.comap ⟨e.symm, e.symm.continuous⟩ U, ?_, hy₁, hy₂⟩
    exact fun a ha b hab ↦ hUcl (e.symm a) ha (e.symm b) hab

/-- Definitional unfolding of `BooleanEquivalence.map`. -/
lemma map_def (e : X ≃ₜ Y) (E : BooleanEquivalence X) :
    (map e E : Y → Y → Prop) = fun y₁ y₂ ↦ E (e.symm y₁) (e.symm y₂) := rfl

@[simp, grind =]
lemma map_apply (e : X ≃ₜ Y) (E : BooleanEquivalence X) (y₁ y₂ : Y) :
    map e E y₁ y₂ ↔ E (e.symm y₁) (e.symm y₂) := Iff.rfl

/-- Evaluation of `BooleanEquivalence.map e E` on images `e x₁`, `e x₂`. -/
lemma map_apply_apply (e : X ≃ₜ Y) (E : BooleanEquivalence X) (x₁ x₂ : X) :
    map e E (e x₁) (e x₂) ↔ E x₁ x₂ := by
  rw [map_apply, e.symm_apply_apply, e.symm_apply_apply]

@[simp, grind =]
lemma map_symm_map (e : X ≃ₜ Y) (E : BooleanEquivalence X) : map e.symm (map e E) = E := by
  ext x₁ x₂
  simp [BooleanEquivalence.rel_eq_coe]

@[simp, grind =]
lemma map_map_symm (e : X ≃ₜ Y) (E : BooleanEquivalence Y) : map e (map e.symm E) = E := by
  ext y₁ y₂
  simp [BooleanEquivalence.rel_eq_coe]

/-- Order isomorphism `BooleanEquivalence X ≃o BooleanEquivalence Y` induced by a homeomorphism
`e : X ≃ₜ Y`. -/
def mapOrderIso (e : X ≃ₜ Y) : BooleanEquivalence X ≃o BooleanEquivalence Y where
  toFun := map e
  invFun := map e.symm
  left_inv := map_symm_map e
  right_inv := map_map_symm e
  map_rel_iff' {E₁ E₂} := by
    refine ⟨fun h x₁ x₂ hx ↦ ?_, fun h y₁ y₂ hy ↦ h hy⟩
    have h' := h ((map_apply_apply e E₁ x₁ x₂).mpr hx)
    exact (map_apply_apply e E₂ x₁ x₂).mp h'

@[simp, grind =]
lemma mapOrderIso_apply (e : X ≃ₜ Y) (E : BooleanEquivalence X) :
    mapOrderIso e E = map e E := rfl

@[simp, grind =]
lemma mapOrderIso_symm_apply (e : X ≃ₜ Y) (E : BooleanEquivalence Y) :
    (mapOrderIso e).symm E = map e.symm E := rfl

end Map

end BooleanEquivalence

namespace ConditionalSpaceEquiv

section MapCEquivalence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ConditionalSpace X]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ConditionalSpace Y]

/-- A conditional space isomorphism `e : ConditionalSpaceEquiv X Y` preserves
`ConditionalSpace.IsCEquivalence`. -/
theorem isCEquivalence_map (e : ConditionalSpaceEquiv X Y) {E : BooleanEquivalence X}
    (hE : ConditionalSpace.IsCEquivalence E) :
    ConditionalSpace.IsCEquivalence (BooleanEquivalence.map e.toHomeomorph E) := by
  intro y₁ y₁' y₂ Z hZ hy₁₂ hrel
  have hW : IsClosed (e.symm '' Z) := e.toHomeomorph.symm.isClosed_image.mpr hZ
  have himgW : e '' (e.symm '' Z) = Z := e.toHomeomorph.toEquiv.image_symm_image Z
  have hrel' : ConditionalSpace.rel (e.symm y₁) (e.symm '' Z) (e.symm y₁') := by
    have hmap := e.map_rel_iff (e.symm y₁) (e.symm '' Z) (e.symm y₁')
    rw [e.apply_symm_apply, e.apply_symm_apply, himgW] at hmap
    exact hmap.mp hrel
  obtain ⟨z', C₀, hC₀, hx'z', hyz', hrelLe⟩ :=
    hE (e.symm y₁) (e.symm y₁') (e.symm y₂) (e.symm '' Z) hW hy₁₂ hrel'
  refine ⟨e z', e '' C₀, e.toHomeomorph.isClosed_image.mpr hC₀, ?_, ?_, ?_⟩
  · change E (e.symm y₁') (e.symm (e z'))
    rwa [e.symm_apply_apply]
  · have hmap := e.map_rel_iff (e.symm y₂) C₀ z'
    rw [e.apply_symm_apply] at hmap
    exact hmap.mpr hyz'
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨w, hw, hwc⟩ := hrelLe c hc
    refine ⟨e w, himgW ▸ Set.mem_image_of_mem e hw, ?_⟩
    exact (BooleanEquivalence.map_apply_apply e.toHomeomorph E w c).mpr hwc

/-- A conditional space isomorphism `e : ConditionalSpaceEquiv X Y` preserves and reflects
`ConditionalSpace.IsCEquivalence`. -/
theorem isCEquivalence_map_iff (e : ConditionalSpaceEquiv X Y) (E : BooleanEquivalence X) :
    ConditionalSpace.IsCEquivalence (BooleanEquivalence.map e.toHomeomorph E) ↔
      ConditionalSpace.IsCEquivalence E := by
  refine ⟨fun h ↦ ?_, isCEquivalence_map e⟩
  have h' := isCEquivalence_map e.symm h
  have hhomeo : e.symm.toHomeomorph = e.toHomeomorph.symm := rfl
  rwa [hhomeo, BooleanEquivalence.map_symm_map] at h'

/-- Transport a `ConditionalSpace.CEquivalence X` along a `ConditionalSpaceEquiv X Y`. -/
def mapCEquivalence (e : ConditionalSpaceEquiv X Y) (E : ConditionalSpace.CEquivalence X) :
    ConditionalSpace.CEquivalence Y where
  toBooleanEquivalence := BooleanEquivalence.map e.toHomeomorph E.toBooleanEquivalence
  isCEquivalence' := (isCEquivalence_map_iff e E.toBooleanEquivalence).mpr E.isCEquivalence

@[simp, grind =]
lemma toBooleanEquivalence_mapCEquivalence (e : ConditionalSpaceEquiv X Y)
    (E : ConditionalSpace.CEquivalence X) :
    (mapCEquivalence e E).toBooleanEquivalence =
      BooleanEquivalence.map e.toHomeomorph E.toBooleanEquivalence := rfl

@[simp, grind =]
lemma mapCEquivalence_apply (e : ConditionalSpaceEquiv X Y)
    (E : ConditionalSpace.CEquivalence X) (y₁ y₂ : Y) :
    mapCEquivalence e E y₁ y₂ ↔ E (e.toHomeomorph.symm y₁) (e.toHomeomorph.symm y₂) := Iff.rfl

/-- Order isomorphism `CEquivalence X ≃o CEquivalence Y` induced by a conditional space
isomorphism `e : ConditionalSpaceEquiv X Y`. -/
def cEquivalenceOrderIso (e : ConditionalSpaceEquiv X Y) :
    ConditionalSpace.CEquivalence X ≃o ConditionalSpace.CEquivalence Y where
  toFun := mapCEquivalence e
  invFun := mapCEquivalence e.symm
  left_inv E := ConditionalSpace.CEquivalence.toBooleanEquivalence_injective <|
    BooleanEquivalence.map_symm_map e.toHomeomorph E.toBooleanEquivalence
  right_inv E := ConditionalSpace.CEquivalence.toBooleanEquivalence_injective <|
    BooleanEquivalence.map_map_symm e.toHomeomorph E.toBooleanEquivalence
  map_rel_iff' {E₁ E₂} :=
    (BooleanEquivalence.mapOrderIso e.toHomeomorph).map_rel_iff
      (a := E₁.toBooleanEquivalence) (b := E₂.toBooleanEquivalence)

@[simp, grind =]
lemma cEquivalenceOrderIso_apply (e : ConditionalSpaceEquiv X Y)
    (E : ConditionalSpace.CEquivalence X) :
    cEquivalenceOrderIso e E = mapCEquivalence e E := rfl

@[simp, grind =]
lemma cEquivalenceOrderIso_symm_apply (e : ConditionalSpaceEquiv X Y)
    (E : ConditionalSpace.CEquivalence Y) :
    (cEquivalenceOrderIso e).symm E = mapCEquivalence e.symm E := rfl

end MapCEquivalence

end ConditionalSpaceEquiv

/-! ### Characterization of conditional subalgebras (Theorem 7.5) -/

namespace ConditionalAlgebra

section Characterization

private def complSubIdeal {A : Type*} [BooleanAlgebra A] (B : BooleanSubalgebra A)
    (u : StoneSpectrum A) : Order.Ideal A where
  carrier := {x : A | ∃ c ∈ B, c ∉ u ∧ x ≤ c}
  lower' := fun {_ _} hxy ⟨c, hcB, hcu, hyc⟩ ↦ ⟨c, hcB, hcu, hxy.trans hyc⟩
  nonempty' := ⟨⊥, ⊥, B.bot_mem, u.bot_notMem, le_rfl⟩
  directed' := fun _ ⟨c₁, hc₁B, hc₁u, hx₁⟩ _ ⟨c₂, hc₂B, hc₂u, hx₂⟩ ↦
    ⟨c₁ ⊔ c₂, ⟨c₁ ⊔ c₂, B.sup_mem hc₁B hc₂B,
      fun hmem ↦ (u.sup_mem_iff.mp hmem).elim hc₁u hc₂u, le_rfl⟩,
      hx₁.trans le_sup_left, hx₂.trans le_sup_right⟩

private lemma mem_complSubIdeal {A : Type*} [BooleanAlgebra A] {B : BooleanSubalgebra A}
    {u : StoneSpectrum A} {x : A} :
    x ∈ complSubIdeal B u ↔ ∃ c ∈ B, c ∉ u ∧ x ≤ c := Iff.rfl

private lemma stoneRel_of_disjoint_complSubIdeal {A : Type*} [BooleanAlgebra A]
    {B : BooleanSubalgebra A} {u w : StoneSpectrum A}
    (hdisj : Disjoint (w : Set A) (complSubIdeal B u : Set A)) :
    stoneRel B u w := by
  rw [stoneRel_apply]
  intro c hcB
  refine ⟨fun hcu ↦ ?_, fun hcw ↦ ?_⟩
  · by_contra hcw
    have hccw : cᶜ ∈ w := w.compl_mem_iff.mpr hcw
    have hccJ : cᶜ ∈ complSubIdeal B u :=
      mem_complSubIdeal.mpr ⟨cᶜ, B.compl_mem hcB, fun h ↦ (u.compl_mem_iff.mp h) hcu, le_rfl⟩
    exact Set.disjoint_left.mp hdisj hccw hccJ
  · by_contra hcu
    exact Set.disjoint_left.mp hdisj hcw (mem_complSubIdeal.mpr ⟨c, hcB, hcu, le_rfl⟩)

/-- Characterization of conditional subalgebras: for a Boolean subalgebra `B` of
a conditional algebra `A`, the Koppelberg Boolean equivalence `stoneRel B` is a C-equivalence on
`StoneSpectrum A` if and only if `B` is closed under the conditional operator `▷`. -/
theorem isCEquivalence_stoneRel_iff {A : Type*} [ConditionalAlgebra A]
    (B : BooleanSubalgebra A) :
    ConditionalSpace.IsCEquivalence (stoneRel B) ↔ ∀ a ∈ B, ∀ b ∈ B, a ▷ b ∈ B := by
  refine ⟨fun hCE a haB b hbB ↦ ?_, fun hB u v w Y hY huw hrel ↦ ?_⟩
  · by_contra habB
    let F : Order.PFilter A := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {y : A | ∃ d ∈ B, a ▷ b ≤ d ∧ d ≤ y})
        ⟨⊤, ⊤, B.top_mem, le_top, le_rfl⟩
        (fun y₁ ⟨d₁, hd₁B, had₁, hd₁y₁⟩ y₂ ⟨d₂, hd₂B, had₂, hd₂y₂⟩ ↦
          ⟨y₁ ⊓ y₂, ⟨d₁ ⊓ d₂, B.inf_mem hd₁B hd₂B, le_inf had₁ had₂, inf_le_inf hd₁y₁ hd₂y₂⟩,
            inf_le_left, inf_le_right⟩)
        (fun hxy ⟨d, hdB, had, hdx⟩ ↦ ⟨d, hdB, had, hdx.trans hxy⟩)
    have hdisjFI : Disjoint (F : Set A) (Order.Ideal.principal (a ▷ b) : Set A) := by
      rw [Set.disjoint_left]
      rintro c ⟨d, hdB, had, hdc⟩ hcI
      have hcd : c ≤ a ▷ b := Order.Ideal.mem_principal.mp hcI
      exact habB ((le_antisymm (hdc.trans hcd) had) ▸ hdB)
    obtain ⟨Pu, hPu, hFPu, hPuI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisjFI
    let u : StoneSpectrum A := ⟨Pu, hPu⟩
    have habu : a ▷ b ∉ u := Set.disjoint_right.mp hPuI Order.Ideal.mem_principal_self
    obtain ⟨G, v, haG, hrel, hbv⟩ := (condi_notMem_ultrafilter_iff u a b).mp habu
    have hdisjPJ :
        Disjoint (Order.PFilter.principal (a ▷ b) : Set A) (complSubIdeal B u : Set A) := by
      rw [Set.disjoint_left]
      rintro x hxP ⟨c, hcB, hcu, hxc⟩
      have hac : a ▷ b ≤ c := (Order.PFilter.mem_principal.mp hxP).trans hxc
      exact hcu (hFPu ⟨c, hcB, hac, le_rfl⟩)
    obtain ⟨Pw, hPw, hPwP, hPwJ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisjPJ
    let w : StoneSpectrum A := ⟨Pw, hPw⟩
    have habw : a ▷ b ∈ w := hPwP (Order.PFilter.mem_principal.mpr le_rfl)
    have huw : stoneRel B u w := stoneRel_of_disjoint_complSubIdeal hPwJ
    obtain ⟨z, C, hC, hvz, hwz, hrelLe⟩ := hCE u v w (closedOfPFilter G)
      (isClosed_closedOfPFilter G) huw hrel
    obtain ⟨H, rfl⟩ := exists_pfilter_closedOfPFilter_eq hC
    have hsub : (G : Set A) ∩ B ⊆ H :=
      (closedOfPFilter_relLe_stoneRel_iff B H G).mp hrelLe
    have haH : a ∈ H := hsub ⟨haG, haB⟩
    have hcon : conseqFilter w.toPFilter H ≤ z.toPFilter :=
      (stoneSpace_rel_closedOfPFilter_iff w z H).mp hwz
    have hbz : b ∈ z := hcon ⟨a, haH, habw⟩
    exact hbv (((stoneRel_apply B v z).mp hvz b hbB).mpr hbz)
  · obtain ⟨F, rfl⟩ := exists_pfilter_closedOfPFilter_eq hY
    rw [stoneSpace_rel_closedOfPFilter_iff] at hrel
    let G : Order.PFilter A := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {x : A | ∃ a ∈ F, a ∈ B ∧ a ≤ x})
        ⟨⊤, ⊤, F.top_mem, B.top_mem, le_rfl⟩
        (fun x₁ ⟨a₁, ha₁F, ha₁B, ha₁x₁⟩ x₂ ⟨a₂, ha₂F, ha₂B, ha₂x₂⟩ ↦
          ⟨x₁ ⊓ x₂, ⟨a₁ ⊓ a₂, F.inf_mem ha₁F ha₂F, B.inf_mem ha₁B ha₂B,
            inf_le_inf ha₁x₁ ha₂x₂⟩, inf_le_left, inf_le_right⟩)
        (fun hxy ⟨a, haF, haB, hax⟩ ↦ ⟨a, haF, haB, hax.trans hxy⟩)
    have hdisj : Disjoint (conseqFilter w.toPFilter G : Set A) (complSubIdeal B v : Set A) := by
      rw [Set.disjoint_left]
      rintro c ⟨g, ⟨a, haF, haB, hag⟩, hgcw⟩ ⟨d, hdB, hdv, hcd⟩
      have hadw : a ▷ d ∈ w := w.mem_of_le (condi_le_condi hag hcd) hgcw
      have hadu : a ▷ d ∈ u :=
        ((stoneRel_apply B u w).mp huw (a ▷ d) (hB a haB d hdB)).mpr hadw
      exact hdv (hrel ⟨a, haF, hadu⟩)
    obtain ⟨Pz, hPz, hconz, hPzJ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    let z : StoneSpectrum A := ⟨Pz, hPz⟩
    refine ⟨z, closedOfPFilter G, isClosed_closedOfPFilter G,
      stoneRel_of_disjoint_complSubIdeal hPzJ,
      (stoneSpace_rel_closedOfPFilter_iff w z G).mpr hconz, ?_⟩
    rw [closedOfPFilter_relLe_stoneRel_iff]
    intro a ⟨haF, haB⟩
    exact ⟨a, haF, haB, le_rfl⟩

/-- A `BooleanEquivalence E` on `StoneSpectrum A` is a C-equivalence if and only if its dual
Boolean subalgebra `E.subalgebra` is closed under `▷`. -/
theorem isCEquivalence_iff_condi_mem_subalgebra {A : Type*} [ConditionalAlgebra A]
    (E : BooleanEquivalence (StoneSpectrum A)) :
    ConditionalSpace.IsCEquivalence E ↔
      ∀ a ∈ E.subalgebra, ∀ b ∈ E.subalgebra, a ▷ b ∈ E.subalgebra := by
  conv_lhs => rw [← BooleanEquivalence.stoneRel_subalgebra E]
  exact isCEquivalence_stoneRel_iff E.subalgebra

end Characterization

end ConditionalAlgebra

end Papers.arxiv_2404_13480
