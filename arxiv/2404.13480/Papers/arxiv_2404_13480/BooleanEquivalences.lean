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

public import Papers.arxiv_2404_13480.StoneExtensions

/-!
# Boolean Equivalences, Koppelberg's Correspondence, and Closed-Set Lifting

This module formalizes the Boolean-equivalence infrastructure needed for the duality of
conditional subalgebras in *Conditional algebras* (Sergio Celani, Rafał Gruszczyński, and Paula
Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **Boolean equivalences**: relation-closed sets (`IsRelClosed`, `relImage`) and the complete
   lattice `BooleanEquivalence X` of clopen-separated equivalence relations on a topological space.
2. **Koppelberg's correspondence**: the dual order isomorphism
   `subalgebraOrderIsoBooleanEquivalence` between `BooleanSubalgebra A` and
   `BooleanEquivalence (StoneSpectrum A)`, realized via `stoneRel` ($E_B$) and
   `BooleanEquivalence.subalgebra` ($B_E$).
3. **Closed-set lifting**: `RelLe` ($\preceq_E$) and its filter characterization
   `closedOfPFilter_relLe_stoneRel_iff` ($\varphi(\mathscr{F}) \preceq_{E_B} \varphi(\mathscr{H})
   \iff \mathscr{H} \cap B \subseteq \mathscr{F}$).
4. **Concrete witness**: `koppelberg_witness_boolProd` on `Bool × Bool`.

## Main declarations

- `Papers.arxiv_2404_13480.IsRelClosed`, `relImage`, `BooleanEquivalence`,
  `BooleanEquivalence.instCompleteLattice`
- `stoneRel`, `BooleanEquivalence.subalgebra`, `subalgebraOrderIsoBooleanEquivalence`
- `RelLe`, `closedOfPFilter_relLe_stoneRel_iff`
- `koppelberg_witness_boolProd`

## Source correspondence

From `main.tex` (`arXiv:2404.13480`, 2025-02-27), Section 7
(lines 1186–1251):

- Definition 7.1 (lines 1186–1193): `IsRelClosed`, `relImage`, `BooleanEquivalence`.
- Koppelberg correspondence (lines 1200–1213): `stoneRel`, `BooleanEquivalence.subalgebra`,
  `subalgebraOrderIsoBooleanEquivalence`.
- Definition 7.2 (lines 1219–1223): `RelLe`.
- Lemma 7.3 (`\label{lemma_B}`, lines 1228–1251): `closedOfPFilter_relLe_stoneRel_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Relation-closed sets and Boolean equivalences -/

section RelClosed

variable {X : Type*}

/-- A subset `U : Set X` is closed under `E : X → X → Prop` if `x ∈ U` and `E x y` imply
`y ∈ U`. -/
def IsRelClosed (E : X → X → Prop) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ y, E x y → y ∈ U

/-- Definitional unfolding of `IsRelClosed`. -/
lemma isRelClosed_def (E : X → X → Prop) (U : Set X) :
    IsRelClosed E U = ∀ x ∈ U, ∀ y, E x y → y ∈ U := rfl

@[simp, grind =] lemma isRelClosed_iff {E : X → X → Prop} {U : Set X} :
    IsRelClosed E U ↔ ∀ x ∈ U, ∀ y, E x y → y ∈ U := Iff.rfl

/-- Direct relational image $E(U) = \{y \in X \mid \exists x \in U,\, E(x, y)\}$. -/
def relImage (E : X → X → Prop) (U : Set X) : Set X :=
  {y | ∃ x ∈ U, E x y}

/-- Definitional unfolding of `relImage`. -/
lemma relImage_def (E : X → X → Prop) (U : Set X) :
    relImage E U = {y | ∃ x ∈ U, E x y} := rfl

@[simp, grind =] lemma mem_relImage {E : X → X → Prop} {U : Set X} {y : X} :
    y ∈ relImage E U ↔ ∃ x ∈ U, E x y := Iff.rfl

/-- `IsRelClosed E U` holds iff `relImage E U ⊆ U`. -/
theorem isRelClosed_iff_relImage_subset {E : X → X → Prop} {U : Set X} :
    IsRelClosed E U ↔ relImage E U ⊆ U :=
  ⟨fun h _ ⟨x, hx, hxy⟩ ↦ h x hx _ hxy, fun h x hx _ hxy ↦ h ⟨x, hx, hxy⟩⟩

/-- When `E` is reflexive, `IsRelClosed E U` holds iff `relImage E U = U`. -/
theorem isRelClosed_iff_relImage_eq {E : X → X → Prop} (hE : ∀ x, E x x) {U : Set X} :
    IsRelClosed E U ↔ relImage E U = U := by
  rw [isRelClosed_iff_relImage_subset]
  exact ⟨fun h ↦ Set.Subset.antisymm h fun x hx ↦ ⟨x, hx, hE x⟩, fun h ↦ h.subset⟩

/-- The empty set is closed under every relation `E`. -/
theorem isRelClosed_empty (E : X → X → Prop) : IsRelClosed E ∅ :=
  fun _ hx ↦ False.elim hx

/-- `Set.univ` is closed under every relation `E`. -/
theorem isRelClosed_univ (E : X → X → Prop) : IsRelClosed E Set.univ :=
  fun _ _ _ _ ↦ trivial

/-- The union of two `E`-closed sets is `E`-closed. -/
theorem IsRelClosed.union {E : X → X → Prop} {U V : Set X}
    (hU : IsRelClosed E U) (hV : IsRelClosed E V) : IsRelClosed E (U ∪ V) :=
  fun x hx y hxy ↦ hx.elim (fun hxU ↦ Or.inl (hU x hxU y hxy)) (fun hxV ↦ Or.inr (hV x hxV y hxy))

/-- The intersection of two `E`-closed sets is `E`-closed. -/
theorem IsRelClosed.inter {E : X → X → Prop} {U V : Set X}
    (hU : IsRelClosed E U) (hV : IsRelClosed E V) : IsRelClosed E (U ∩ V) :=
  fun x hx y hxy ↦ ⟨hU x hx.1 y hxy, hV x hx.2 y hxy⟩

/-- For a symmetric relation `E`, the complement of an `E`-closed set is `E`-closed. -/
theorem IsRelClosed.compl {E : X → X → Prop} (hE : ∀ ⦃x y⦄, E x y → E y x) {U : Set X}
    (hU : IsRelClosed E U) : IsRelClosed E Uᶜ :=
  fun x hx y hxy hy ↦ hx (hU y hy x (hE hxy))

end RelClosed

/-- A **Boolean equivalence** on a topological space `X` is an equivalence relation `toSetoid`
separating unrelated points by an `E`-closed clopen subset `U : TopologicalSpace.Clopens X`. -/
@[ext]
structure BooleanEquivalence (X : Type*) [TopologicalSpace X] where
  /-- The underlying equivalence relation on `X`. -/
  toSetoid : Setoid X
  /-- Separation of unrelated points by an equivalence-closed clopen set. -/
  separated : ∀ {x y : X}, ¬ toSetoid x y →
    ∃ U : TopologicalSpace.Clopens X, IsRelClosed toSetoid U ∧ x ∈ U ∧ y ∉ U

namespace BooleanEquivalence

section LatticeStructure

variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` coercion of a `BooleanEquivalence X` to its binary relation. -/
instance instFunLike : FunLike (BooleanEquivalence X) X (X → Prop) where
  coe E := E.toSetoid
  coe_injective E₁ E₂ h := by
    cases E₁; cases E₂; congr
    exact Setoid.ext fun x y ↦ iff_of_eq (congrFun (congrFun h x) y)

@[simp] lemma rel_eq_coe (E : BooleanEquivalence X) :
    (E.toSetoid : X → X → Prop) = E := rfl

/-- Injectivity of `BooleanEquivalence.toSetoid`. -/
theorem toSetoid_injective : Function.Injective (toSetoid (X := X)) :=
  fun _ _ h ↦ BooleanEquivalence.ext h

/-- Reflexivity of `BooleanEquivalence`. -/
@[refl] theorem refl (E : BooleanEquivalence X) (x : X) : E x x := E.toSetoid.refl' x
/-- Symmetry of `BooleanEquivalence`. -/
@[symm] theorem symm (E : BooleanEquivalence X) {x y : X} : E x y → E y x := E.toSetoid.symm'
/-- Transitivity of `BooleanEquivalence`. -/
@[trans] theorem trans (E : BooleanEquivalence X) {x y z : X} : E x y → E y z → E x z :=
  E.toSetoid.trans'

/-- Partial order on `BooleanEquivalence X` by relational inclusion. -/
instance instPartialOrder : PartialOrder (BooleanEquivalence X) where
  le E₁ E₂ := ∀ ⦃x y : X⦄, E₁ x y → E₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := toSetoid_injective (Setoid.ext fun _ _ ↦ ⟨@h₁₂ _ _, @h₂₁ _ _⟩)

@[simp, grind =] lemma le_def {E₁ E₂ : BooleanEquivalence X} :
    E₁ ≤ E₂ ↔ ∀ ⦃x y : X⦄, E₁ x y → E₂ x y := Iff.rfl

/-- Inclusion of `BooleanEquivalence X` agrees with inclusion of underlying setoids. -/
theorem toSetoid_le_iff {E₁ E₂ : BooleanEquivalence X} :
    E₁.toSetoid ≤ E₂.toSetoid ↔ E₁ ≤ E₂ := Iff.rfl

/-- Universal Boolean equivalence `⊤` relating all pairs of points. -/
instance instTop : Top (BooleanEquivalence X) where
  top := { toSetoid := ⊤, separated := fun h ↦ False.elim (h trivial) }

/-- Finest Boolean equivalence `⊥`, identifying clopen-indistinguishable points. -/
instance instBot : Bot (BooleanEquivalence X) where
  bot :=
    { toSetoid :=
        { r := fun x y ↦ ∀ U : TopologicalSpace.Clopens X, x ∈ U ↔ y ∈ U
          iseqv := ⟨fun _ _ ↦ Iff.rfl, fun h U ↦ (h U).symm,
            fun h₁ h₂ U ↦ (h₁ U).trans (h₂ U)⟩ }
      separated := fun {x y} h ↦ by
        classical
        change ¬ (∀ U : TopologicalSpace.Clopens X, x ∈ U ↔ y ∈ U) at h
        push Not at h
        obtain ⟨U, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := h
        · exact ⟨U, fun z hz w hzw ↦ (hzw U).mp hz, hx, hy⟩
        · exact ⟨Uᶜ, fun z hz w hzw hw ↦ hz ((hzw U).mpr hw), hx, fun h' ↦ h' hy⟩ }

/-- Binary meet (intersection) of Boolean equivalences. -/
instance instMin : Min (BooleanEquivalence X) where
  min E₁ E₂ :=
    { toSetoid := E₁.toSetoid ⊓ E₂.toSetoid
      separated := fun {x y} h ↦ by
        classical
        change ¬ (E₁ x y ∧ E₂ x y) at h
        rw [not_and_or] at h
        rcases h with h₁ | h₂
        · obtain ⟨U, hUcl, hxU, hyU⟩ := E₁.separated h₁
          exact ⟨U, fun a ha b hab ↦ hUcl a ha b hab.1, hxU, hyU⟩
        · obtain ⟨U, hUcl, hxU, hyU⟩ := E₂.separated h₂
          exact ⟨U, fun a ha b hab ↦ hUcl a ha b hab.2, hxU, hyU⟩ }

/-- Arbitrary infimum (intersection) of Boolean equivalences. -/
instance instInfSet : InfSet (BooleanEquivalence X) where
  sInf S :=
    { toSetoid :=
        { r := fun x y ↦ ∀ E ∈ S, E x y
          iseqv := ⟨fun x E _ ↦ E.refl x, fun h E hE ↦ E.symm (h E hE),
            fun h₁ h₂ E hE ↦ E.trans (h₁ E hE) (h₂ E hE)⟩ }
      separated := fun {x y} h ↦ by
        classical
        change ¬ (∀ E ∈ S, E x y) at h
        push Not at h
        obtain ⟨E, hES, hxy⟩ := h
        obtain ⟨U, hUcl, hxU, hyU⟩ := E.separated hxy
        exact ⟨U, fun a ha b hab ↦ hUcl a ha b (hab E hES), hxU, hyU⟩ }

/-- Complete lattice structure on `BooleanEquivalence X`. -/
instance instCompleteLattice : CompleteLattice (BooleanEquivalence X) where
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le E _ _ hxy := by
    by_contra hnot
    obtain ⟨U, _, hxU, hyU⟩ := E.separated hnot
    exact hyU ((hxy U).mp hxU)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  __ := completeLatticeOfInf (BooleanEquivalence X) fun _ ↦
    ⟨fun _ hE _ _ h ↦ h _ hE, fun _ hE _ _ h _ hFS ↦ hE hFS h⟩

@[simp, grind =] theorem top_apply (x y : X) : (⊤ : BooleanEquivalence X) x y ↔ True := Iff.rfl
@[simp, grind =] theorem inf_apply (E₁ E₂ : BooleanEquivalence X) (x y : X) :
    (E₁ ⊓ E₂) x y ↔ E₁ x y ∧ E₂ x y := Iff.rfl
@[simp, grind =] theorem sInf_apply (S : Set (BooleanEquivalence X)) (x y : X) :
    sInf S x y ↔ ∀ E ∈ S, E x y := Iff.rfl
theorem bot_apply (x y : X) :
    (⊥ : BooleanEquivalence X) x y ↔ ∀ U : TopologicalSpace.Clopens X, x ∈ U ↔ y ∈ U := Iff.rfl

/-- On a totally separated space, `⊥ : BooleanEquivalence X` is the equality relation. -/
@[simp, grind =] theorem bot_apply_of_totallySeparated [TotallySeparatedSpace X] (x y : X) :
    (⊥ : BooleanEquivalence X) x y ↔ x = y := by
  rw [bot_apply]
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ Iff.rfl⟩
  by_contra hne
  obtain ⟨S, hS, hxS, hyS⟩ := exists_isClopen_of_totally_separated hne
  exact hyS ((h ⟨S, hS⟩).mp hxS)

end LatticeStructure

end BooleanEquivalence

/-! ### Koppelberg's correspondence between subalgebras and Boolean equivalences -/

section KoppelbergCorrespondence

variable {A : Type*} [BooleanAlgebra A]

/-- Boolean equivalence $E_B = \{\langle u, v \rangle \mid u \cap B = v \cap B\}$ on
`StoneSpectrum A`. -/
def stoneRel (B : BooleanSubalgebra A) : BooleanEquivalence (StoneSpectrum A) where
  toSetoid :=
    { r := fun u v ↦ ∀ b ∈ B, b ∈ u ↔ b ∈ v
      iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h b hb ↦ (h b hb).symm,
        fun h₁ h₂ b hb ↦ (h₁ b hb).trans (h₂ b hb)⟩ }
  separated := fun {u v} h ↦ by
    classical
    change ¬ (∀ b ∈ B, b ∈ u ↔ b ∈ v) at h
    push Not at h
    obtain ⟨b, hbB, ⟨hbu, hbv⟩ | ⟨hbu, hbv⟩⟩ := h
    · refine ⟨StoneSpectrum.basicClopen b, fun x hx y hxy ↦ ?_, hbu, hbv⟩
      exact StoneSpectrum.mem_basicClopen.mpr ((hxy b hbB).mp (StoneSpectrum.mem_basicClopen.mp hx))
    · refine ⟨StoneSpectrum.basicClopen bᶜ, fun x hx y hxy ↦ ?_,
        u.compl_mem_iff.mpr hbu, fun hv ↦ (v.compl_mem_iff.mp hv) hbv⟩
      exact StoneSpectrum.mem_basicClopen.mpr
        ((hxy bᶜ (B.compl_mem hbB)).mp (StoneSpectrum.mem_basicClopen.mp hx))

/-- Definitional unfolding of `stoneRel`. -/
lemma stoneRel_def (B : BooleanSubalgebra A) :
    (stoneRel B : StoneSpectrum A → StoneSpectrum A → Prop) =
      fun u v ↦ ∀ b ∈ B, b ∈ u ↔ b ∈ v := rfl

@[simp, grind =] lemma stoneRel_apply (B : BooleanSubalgebra A) (u v : StoneSpectrum A) :
    stoneRel B u v ↔ ∀ b ∈ B, b ∈ u ↔ b ∈ v := Iff.rfl

@[simp, grind =] theorem stoneRel_top : stoneRel (⊤ : BooleanSubalgebra A) = ⊥ := by
  ext u v
  rw [BooleanEquivalence.rel_eq_coe, BooleanEquivalence.rel_eq_coe, stoneRel_apply,
    BooleanEquivalence.bot_apply_of_totallySeparated]
  exact ⟨fun h ↦ SetLike.ext fun a ↦ h a BooleanSubalgebra.mem_top, fun h _ _ ↦ h ▸ Iff.rfl⟩

@[simp, grind =] theorem stoneRel_bot : stoneRel (⊥ : BooleanSubalgebra A) = ⊤ := by
  ext u v
  rw [BooleanEquivalence.rel_eq_coe, BooleanEquivalence.rel_eq_coe, stoneRel_apply,
    BooleanEquivalence.top_apply]
  refine iff_true_intro fun b hb ↦ ?_
  rcases BooleanSubalgebra.mem_bot.mp hb with rfl | rfl <;> simp

namespace BooleanEquivalence

/-- Boolean subalgebra $B_E = \{a \in A \mid \mathrm{IsRelClosed}\ E\ \widehat{a}\}$ of `A`. -/
def subalgebra (E : BooleanEquivalence (StoneSpectrum A)) : BooleanSubalgebra A where
  carrier := {a : A | IsRelClosed E (StoneSpectrum.basicSet a)}
  supClosed' a ha b hb := by
    change IsRelClosed E (StoneSpectrum.basicSet (a ⊔ b))
    rw [StoneSpectrum.basicSet_sup]; exact IsRelClosed.union ha hb
  infClosed' a ha b hb := by
    change IsRelClosed E (StoneSpectrum.basicSet (a ⊓ b))
    rw [StoneSpectrum.basicSet_inf]; exact IsRelClosed.inter ha hb
  bot_mem' := by
    change IsRelClosed E (StoneSpectrum.basicSet (⊥ : A))
    rw [StoneSpectrum.basicSet_bot]; exact isRelClosed_empty E
  compl_mem' {a} ha := by
    change IsRelClosed E (StoneSpectrum.basicSet aᶜ)
    rw [StoneSpectrum.basicSet_compl]; exact IsRelClosed.compl (fun _ _ h ↦ E.symm h) ha

/-- Definitional unfolding of `BooleanEquivalence.subalgebra`. -/
lemma subalgebra_def (E : BooleanEquivalence (StoneSpectrum A)) :
    (E.subalgebra : Set A) = {a : A | IsRelClosed E (StoneSpectrum.basicSet a)} := rfl

@[simp, grind =] lemma mem_subalgebra (E : BooleanEquivalence (StoneSpectrum A)) (a : A) :
    a ∈ E.subalgebra ↔ IsRelClosed E (StoneSpectrum.basicSet a) := Iff.rfl

@[simp, grind =] theorem stoneRel_subalgebra (E : BooleanEquivalence (StoneSpectrum A)) :
    stoneRel E.subalgebra = E := by
  ext u v
  rw [BooleanEquivalence.rel_eq_coe, BooleanEquivalence.rel_eq_coe, stoneRel_apply]
  refine ⟨fun h ↦ ?_, fun huv b hb ↦ ?_⟩
  · by_contra hnot
    obtain ⟨U, hUcl, huU, hvU⟩ := E.separated hnot
    obtain ⟨b, hbU⟩ := StoneSpectrum.basicClopen_surjective U
    have hbsub : b ∈ E.subalgebra := by
      rw [mem_subalgebra, ← StoneSpectrum.coe_basicClopen, hbU]; exact hUcl
    have hbu : b ∈ u := StoneSpectrum.mem_basicClopen.mp (hbU.symm ▸ huU)
    exact hvU (hbU ▸ StoneSpectrum.mem_basicClopen.mpr ((h b hbsub).mp hbu))
  · rw [mem_subalgebra] at hb
    exact ⟨fun hbu ↦ hb u hbu v huv, fun hbv ↦ hb v hbv u (E.symm huv)⟩

end BooleanEquivalence

private lemma finsetInf_mem_subalgebra {B : BooleanSubalgebra A} {ι : Type*} (t : Finset ι)
    (f : ι → A) (hf : ∀ i ∈ t, f i ∈ B) : t.inf f ∈ B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact B.inf_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finsetSup_mem_subalgebra {B : BooleanSubalgebra A} {ι : Type*} (t : Finset ι)
    (f : ι → A) (hf : ∀ i ∈ t, f i ∈ B) : t.sup f ∈ B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact B.sup_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finsetInf_mem_pfilter_iff {F : Order.PFilter A} {ι : Type*} (t : Finset ι)
    (f : ι → A) : t.inf f ∈ F ↔ ∀ i ∈ t, f i ∈ F := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert, Order.PFilter.inf_mem_iff, ih]
    simp [Finset.mem_insert]

@[simp, grind =] theorem subalgebra_stoneRel (B : BooleanSubalgebra A) :
    (stoneRel B).subalgebra = B := by
  classical
  refine le_antisymm (fun a ha ↦ ?_) (fun b hb u hbu v huv ↦ (huv b hb).mp hbu)
  rw [BooleanEquivalence.mem_subalgebra] at ha
  have hpoint : ∀ u ∈ StoneSpectrum.basicSet a,
      ∃ c ∈ B, u ∈ StoneSpectrum.basicSet c ∧
        StoneSpectrum.basicSet c ⊆ StoneSpectrum.basicSet a := by
    intro u hu
    have hsep : ∀ v ∈ StoneSpectrum.basicSet aᶜ,
        ∃ b ∈ B, u ∈ StoneSpectrum.basicSet b ∧ v ∈ StoneSpectrum.basicSet bᶜ := by
      intro v hv
      have hnot : ¬ stoneRel B u v := fun huv ↦
        (StoneSpectrum.basicSet_compl a ▸ hv) (ha u hu v huv)
      rw [stoneRel_apply] at hnot
      push Not at hnot
      obtain ⟨b, hbB, ⟨hbu, hbv⟩ | ⟨hbu, hbv⟩⟩ := hnot
      · exact ⟨b, hbB, hbu, StoneSpectrum.compl_mem_iff.mpr hbv⟩
      · exact ⟨bᶜ, B.compl_mem hbB, u.compl_mem_iff.mpr hbu,
          StoneSpectrum.mem_basicSet.mpr (by rw [compl_compl]; exact hbv)⟩
    choose b hbB hbu hbv using
      fun v : {v : StoneSpectrum A // v ∈ StoneSpectrum.basicSet aᶜ} ↦ hsep v.1 v.2
    obtain ⟨t, ht⟩ := (StoneSpectrum.isClosed_basicSet aᶜ).isCompact.elim_finite_subcover
      (fun v : {v : StoneSpectrum A // v ∈ StoneSpectrum.basicSet aᶜ} ↦
        StoneSpectrum.basicSet (b v)ᶜ)
      (fun v ↦ StoneSpectrum.isOpen_basicSet (b v)ᶜ)
      (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hbv ⟨v, hv⟩⟩)
    refine ⟨t.inf b, finsetInf_mem_subalgebra t b fun v _ ↦ hbB v, ?_, fun w hw ↦ ?_⟩
    · rw [StoneSpectrum.mem_basicSet, ← StoneSpectrum.mem_toPFilter, finsetInf_mem_pfilter_iff]
      exact fun v _ ↦ hbu v
    · by_contra hwa
      obtain ⟨v, _, hwbv⟩ := Set.mem_iUnion₂.mp (ht (by simpa using hwa))
      rw [StoneSpectrum.mem_basicSet, ← StoneSpectrum.mem_toPFilter,
        finsetInf_mem_pfilter_iff] at hw
      rw [StoneSpectrum.basicSet_compl] at hwbv
      exact hwbv (hw v ‹_›)
  choose c hcB huc hca using fun u : {u : StoneSpectrum A // u ∈ StoneSpectrum.basicSet a} ↦
    hpoint u.1 u.2
  obtain ⟨s, hs⟩ := (StoneSpectrum.isClosed_basicSet a).isCompact.elim_finite_subcover
    (fun u : {u : StoneSpectrum A // u ∈ StoneSpectrum.basicSet a} ↦ StoneSpectrum.basicSet (c u))
    (fun u ↦ StoneSpectrum.isOpen_basicSet (c u))
    (fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, huc ⟨u, hu⟩⟩)
  have heq : StoneSpectrum.basicSet (s.sup c) = StoneSpectrum.basicSet a := by
    rw [StoneSpectrum.basicSet_finsetSup]
    exact Set.Subset.antisymm (Set.iUnion₂_subset fun u _ ↦ hca u) hs
  rw [← StoneSpectrum.basicSet_injective heq]
  exact finsetSup_mem_subalgebra s c fun u _ ↦ hcB u

variable (A) in
/-- **Koppelberg's correspondence**: dual order isomorphism
`BooleanSubalgebra A ≃o (BooleanEquivalence (StoneSpectrum A))ᵒᵈ`. -/
def subalgebraOrderIsoBooleanEquivalence :
    BooleanSubalgebra A ≃o (BooleanEquivalence (StoneSpectrum A))ᵒᵈ where
  toFun B := OrderDual.toDual (stoneRel B)
  invFun E := (OrderDual.ofDual E).subalgebra
  left_inv B := subalgebra_stoneRel B
  right_inv E := congrArg OrderDual.toDual (BooleanEquivalence.stoneRel_subalgebra _)
  map_rel_iff' {B₁ B₂} := by
    change stoneRel B₂ ≤ stoneRel B₁ ↔ B₁ ≤ B₂
    refine ⟨fun hle b hb ↦ ?_, fun hle u v huv b hb ↦ huv b (hle hb)⟩
    have hcl : IsRelClosed (stoneRel B₂) (StoneSpectrum.basicSet b) :=
      fun u hu v huv ↦ ((hle huv) b hb).mp hu
    exact (subalgebra_stoneRel B₂) ▸
      ((BooleanEquivalence.mem_subalgebra (stoneRel B₂) b).mpr hcl)

lemma subalgebraOrderIsoBooleanEquivalence_def :
    (subalgebraOrderIsoBooleanEquivalence A :
        BooleanSubalgebra A → (BooleanEquivalence (StoneSpectrum A))ᵒᵈ) =
      fun B ↦ OrderDual.toDual (stoneRel B) := rfl

@[simp, grind =] lemma subalgebraOrderIsoBooleanEquivalence_apply (B : BooleanSubalgebra A) :
    subalgebraOrderIsoBooleanEquivalence A B = OrderDual.toDual (stoneRel B) := rfl

@[simp, grind =] lemma subalgebraOrderIsoBooleanEquivalence_symm_apply
    (E : (BooleanEquivalence (StoneSpectrum A))ᵒᵈ) :
    (subalgebraOrderIsoBooleanEquivalence A).symm E = (OrderDual.ofDual E).subalgebra := rfl

end KoppelbergCorrespondence

/-! ### Closed-set lifting relation and Lemma 7.3 -/

section RelLeAndLemmaB

/-- The lifted relation $Y \preceq_E C$: every `y ∈ Y` is `E`-related to some `x ∈ C`. -/
def RelLe {X : Type*} (E : X → X → Prop) (Y C : Set X) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ C, E x y

/-- Definitional unfolding of `RelLe`. -/
lemma relLe_def {X : Type*} (E : X → X → Prop) (Y C : Set X) :
    RelLe E Y C = ∀ y ∈ Y, ∃ x ∈ C, E x y := rfl

@[simp, grind =] lemma relLe_iff {X : Type*} {E : X → X → Prop} {Y C : Set X} :
    RelLe E Y C ↔ ∀ y ∈ Y, ∃ x ∈ C, E x y := Iff.rfl

/-- Filter-intersection characterization of $\preceq_{E_B}$ on closed sets:
`RelLe (stoneRel B) (closedOfPFilter F) (closedOfPFilter H) ↔ (H : Set A) ∩ B ⊆ F`. -/
theorem closedOfPFilter_relLe_stoneRel_iff {A : Type*} [BooleanAlgebra A]
    (B : BooleanSubalgebra A) (F H : Order.PFilter A) :
    RelLe (stoneRel B) (closedOfPFilter F) (closedOfPFilter H) ↔ (H : Set A) ∩ B ⊆ F := by
  refine ⟨fun hrel a ⟨haH, haB⟩ ↦ ?_, fun hsub u hu ↦ ?_⟩
  · by_contra haF
    have hdisj : Disjoint (F : Set A) (Order.Ideal.principal a : Set A) := by
      rw [Set.disjoint_left]
      exact fun x hxF hxI ↦ haF (F.mem_of_le (Order.Ideal.mem_principal.mp hxI) hxF)
    obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    obtain ⟨v, hvH, hvu⟩ := hrel ⟨P, hP⟩ hFP
    exact Set.disjoint_right.mp hPI Order.Ideal.mem_principal_self
      (((stoneRel_apply B v ⟨P, hP⟩).mp hvu a haB).mp (hvH haH))
  · let I : Order.Ideal A :=
      { carrier := {x : A | ∃ b ∈ B, b ∉ u ∧ x ≤ b}
        lower' := fun {_ _} hxy ⟨b, hbB, hbu, hyb⟩ ↦ ⟨b, hbB, hbu, hxy.trans hyb⟩
        nonempty' := ⟨⊥, ⊥, B.bot_mem, u.bot_notMem, le_rfl⟩
        directed' := fun _ ⟨b₁, hb₁B, hb₁u, hx₁⟩ _ ⟨b₂, hb₂B, hb₂u, hx₂⟩ ↦
          ⟨b₁ ⊔ b₂, ⟨b₁ ⊔ b₂, B.sup_mem hb₁B hb₂B,
            fun hmem ↦ (u.sup_mem_iff.mp hmem).elim hb₁u hb₂u, le_rfl⟩,
            hx₁.trans le_sup_left, hx₂.trans le_sup_right⟩ }
    have hdisj : Disjoint (H : Set A) (I : Set A) := by
      rw [Set.disjoint_left]
      rintro a haH ⟨b, hbB, hbu, hab⟩
      exact hbu (hu (hsub ⟨H.mem_of_le hab haH, hbB⟩))
    obtain ⟨v₀, hv₀, hHv₀, hv₀I⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨v₀, hv₀⟩, hHv₀, (stoneRel_apply B ⟨v₀, hv₀⟩ u).mpr fun b hbB ↦ ?_⟩
    refine ⟨fun hbv ↦ ?_, fun hbu ↦ ?_⟩
    · by_contra hbu
      exact Set.disjoint_left.mp hv₀I hbv ⟨b, hbB, hbu, le_rfl⟩
    · by_contra hbv
      have hbcI : bᶜ ∈ I := ⟨bᶜ, B.compl_mem hbB, fun hcu ↦ (u.compl_mem_iff.mp hcu) hbu, le_rfl⟩
      exact Set.disjoint_right.mp hv₀I hbcI ((⟨v₀, hv₀⟩ : StoneSpectrum A).compl_mem_iff.mpr hbv)

end RelLeAndLemmaB

/-! ### Concrete nontrivial witness on `Bool × Bool` -/

section Witnesses

/-- Concrete witness of Koppelberg's correspondence on `Bool × Bool`. -/
theorem koppelberg_witness_boolProd :
    stoneRel (⊥ : BooleanSubalgebra (Bool × Bool)) = ⊤ ∧
      stoneRel (⊤ : BooleanSubalgebra (Bool × Bool)) = ⊥ ∧
      (⊥ : BooleanEquivalence (StoneSpectrum (Bool × Bool))) < ⊤ ∧
      (stoneRel (⊤ : BooleanSubalgebra (Bool × Bool))).subalgebra = ⊤ ∧
      (stoneRel (⊥ : BooleanSubalgebra (Bool × Bool))).subalgebra = ⊥ := by
  refine ⟨stoneRel_bot, stoneRel_top, ?_, subalgebra_stoneRel ⊤, subalgebra_stoneRel ⊥⟩
  refine lt_of_le_of_ne (bot_le : (⊥ : BooleanEquivalence (StoneSpectrum (Bool × Bool))) ≤ ⊤)
    fun h ↦ ?_
  have hrel : (⊥ : BooleanEquivalence (StoneSpectrum (Bool × Bool))) boolProdFst boolProdSnd := by
    rw [h]; trivial
  exact boolProdFst_ne_boolProdSnd
    ((BooleanEquivalence.bot_apply_of_totallySeparated boolProdFst boolProdSnd).mp hrel)

end Witnesses

end Papers.arxiv_2404_13480
