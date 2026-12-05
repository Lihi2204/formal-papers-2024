module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Implications
   in pseudocomplemented and Stone lattices", arXiv:2401.05541,
   https://arxiv.org/abs/2401.05541. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05541.Defs

/-!
# Deductive Systems of the First Kind and Congruence One-Classes (`arXiv:2401.05541`)

This module formalizes the first half of Section 5 of Ivan Chajda and Helmut Länger, *Implications
in pseudocomplemented and Stone lattices* (`arXiv:2401.05541`):

- Deductive systems of the first kind (`IsFirstDeductiveSet`) with respect to $x \rightarrow y :=
  x^* \vee y$ (`pimp₁`) and their complete lattice `FirstDeductiveSub L` under inclusion.
- Exact classifications of deductive systems of the first kind on the three five- and six-element
  lattices `Fig1a`, `Fig1b`, and `Fig1c` (`fig1a_firstDeductiveSets`, `fig1b_firstDeductiveSets`,
  `fig1c_firstDeductiveSets`).
- Inclusion of order filters of distributive pseudocomplemented lattices into deductive systems of
  the first kind (`pfilter_isFirstDeductiveSet`, `FirstDeductiveSub.ofPFilter`), together with the
  non-filter counterexample `{b, d, 1}` on `Fig1b` (`fig1b_firstDeductiveSet_not_pfilter`).
- Proof that the $1$-class $[1]\Theta$ of any congruence $\Theta$ on a pseudocomplemented lattice
  is both a deductive system of the first kind and a sublattice (`con_oneClass_isFirstDeductiveSet`,
  `con_oneClass_sublattice`, `PseudocomplementedLatticeCon.oneClassSublattice`,
  `PseudocomplementedLatticeCon.oneClassFirstDeductiveSub`).

## Main declarations

- `Papers.arxiv_2401_05541.IsFirstDeductiveSet`,
  `Papers.arxiv_2401_05541.FirstDeductiveSub`: deductive systems of the first kind and their
  complete lattice (`⊥` has carrier `{⊤}`, `⊤` has carrier `Set.univ`).
- `Papers.arxiv_2401_05541.fig1a_firstDeductiveSets`,
  `Papers.arxiv_2401_05541.fig1b_firstDeductiveSets`,
  `Papers.arxiv_2401_05541.fig1c_firstDeductiveSets`: exact first-kind classifications on
  `Fig1a`, `Fig1b`, and `Fig1c`.
- `Papers.arxiv_2401_05541.pfilter_isFirstDeductiveSet`,
  `Papers.arxiv_2401_05541.FirstDeductiveSub.ofPFilter`,
  `Papers.arxiv_2401_05541.fig1b_firstDeductiveSet_not_pfilter`: order filters are first-kind
  deductive systems, with `{b, d, 1}` on `Fig1b` refuting the converse.
- `Papers.arxiv_2401_05541.con_oneClass_isFirstDeductiveSet`,
  `Papers.arxiv_2401_05541.con_oneClass_sublattice`,
  `Papers.arxiv_2401_05541.PseudocomplementedLatticeCon.oneClassSublattice`,
  `Papers.arxiv_2401_05541.PseudocomplementedLatticeCon.oneClassFirstDeductiveSub`: `[⊤]c` is a
  first-kind deductive sublattice.

## Source correspondence

Formalizes Definition 5.1 through the congruence $1$-class lemma in Section 5 of
`main.tex` (`arXiv:2401.05541`):

- Definition 5.1: `IsFirstDeductiveSet`, `FirstDeductiveSub`.
- Example 5.2: `fig1a_firstDeductiveSets`, `fig1b_firstDeductiveSets`, `fig1c_firstDeductiveSets`.
- Lemma 5.3: `pfilter_isFirstDeductiveSet`, `FirstDeductiveSub.ofPFilter`,
  `fig1b_firstDeductiveSet_not_pfilter`.
- Section 5 unnumbered Lemma: `con_oneClass_isFirstDeductiveSet`, `con_oneClass_sublattice`,
  `PseudocomplementedLatticeCon.oneClassSublattice`,
  `PseudocomplementedLatticeCon.oneClassFirstDeductiveSub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05541

open PaperLib

/-! ### Definition 5.1: Deductive Systems of the First Kind and Their Complete Lattice -/

section FirstKind

/-- A subset `A` of a bounded pseudocomplemented lattice `(L, ⊔, ⊓, ᶜ, ⊥, ⊤)` is a *deductive
system of the first kind* if `⊤ ∈ A` and `x ∈ A` together with `pimp₁ x y ∈ A` implies `y ∈ A`. -/
@[ext]
structure IsFirstDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (A : Set L) : Prop where
  /-- The top element `⊤` belongs to `A`. -/
  top_mem : (⊤ : L) ∈ A
  /-- Closure under modus ponens for `pimp₁`: `x ∈ A` and `pimp₁ x y ∈ A` imply `y ∈ A`. -/
  imp_mem : ∀ ⦃x y : L⦄, x ∈ A → pimp₁ x y ∈ A → y ∈ A

/-- Characterization of `IsFirstDeductiveSet A` as membership of `⊤` and closure under `pimp₁`. -/
theorem isFirstDeductiveSet_iff {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    {A : Set L} :
    IsFirstDeductiveSet A ↔
      (⊤ : L) ∈ A ∧ ∀ ⦃x y : L⦄, x ∈ A → pimp₁ x y ∈ A → y ∈ A :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The singleton `{⊤}` is a deductive system of the first kind in any bounded pseudocomplemented
lattice. -/
theorem singleton_top_isFirstDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] : IsFirstDeductiveSet ({(⊤ : L)} : Set L) where
  top_mem := Set.mem_singleton (⊤ : L)
  imp_mem x y hx hxy := by
    rw [Set.mem_singleton_iff] at hx hxy ⊢
    subst hx
    rw [pimp₁_eq, ComplPseudocomplementedLattice.compl_top_eq_bot, bot_sup_eq] at hxy
    exact hxy

/-- The full carrier `Set.univ` is a deductive system of the first kind. -/
theorem univ_isFirstDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] :
    IsFirstDeductiveSet (Set.univ : Set L) where
  top_mem := Set.mem_univ (⊤ : L)
  imp_mem _ _ _ _ := Set.mem_univ _

/-- The intersection of any family of deductive systems of the first kind is again a deductive
system of the first kind. -/
theorem iInter_isFirstDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    {ι : Sort*} (f : ι → Set L) (hf : ∀ i, IsFirstDeductiveSet (f i)) :
    IsFirstDeductiveSet (⋂ i, f i) where
  top_mem := Set.mem_iInter.mpr fun i ↦ (hf i).top_mem
  imp_mem _ _ hx hxy :=
    Set.mem_iInter.mpr fun i ↦ (hf i).imp_mem (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hxy i)

/-- Bundled deductive system of the first kind on a bounded pseudocomplemented lattice `L`. -/
@[ext]
structure FirstDeductiveSub (L : Type*) [ComplPseudocomplementedLattice L] [OrderTop L] where
  /-- The underlying carrier subset of `L`. -/
  carrier : Set L
  /-- Proof that `carrier` is a deductive system of the first kind. -/
  isFirstDeductiveSet' : IsFirstDeductiveSet carrier

namespace FirstDeductiveSub

variable {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]

/-- `SetLike` instance for `FirstDeductiveSub L`. -/
instance instSetLike : SetLike (FirstDeductiveSub L) L where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Inclusion partial order on `FirstDeductiveSub L`. -/
instance instPartialOrder : PartialOrder (FirstDeductiveSub L) :=
  .ofSetLike (FirstDeductiveSub L)

/-- Construct a `FirstDeductiveSub L` from a set satisfying `IsFirstDeductiveSet`. -/
def ofSet (A : Set L) (hA : IsFirstDeductiveSet A) : FirstDeductiveSub L :=
  ⟨A, hA⟩

/-- Underlying set of `ofSet A hA`. -/
@[simp, grind =]
theorem coe_ofSet (A : Set L) (hA : IsFirstDeductiveSet A) :
    (ofSet A hA : Set L) = A := rfl

/-- Membership characterization for `ofSet A hA`. -/
@[simp, grind =]
theorem mem_ofSet (A : Set L) (hA : IsFirstDeductiveSet A) (x : L) :
    x ∈ ofSet A hA ↔ x ∈ A := Iff.rfl

/-- Membership in the coerced carrier set coincides with membership in `A`. -/
theorem mem_coe (A : FirstDeductiveSub L) (x : L) : x ∈ (A : Set L) ↔ x ∈ A := Iff.rfl

/-- The underlying carrier of `A : FirstDeductiveSub L` satisfies `IsFirstDeductiveSet`. -/
theorem isFirstDeductiveSet (A : FirstDeductiveSub L) : IsFirstDeductiveSet (A : Set L) :=
  A.isFirstDeductiveSet'

/-- Every `A : FirstDeductiveSub L` contains `⊤`. -/
theorem top_mem (A : FirstDeductiveSub L) : (⊤ : L) ∈ A :=
  A.isFirstDeductiveSet'.top_mem

/-- Modus ponens closure for `A : FirstDeductiveSub L`. -/
theorem imp_mem (A : FirstDeductiveSub L) {x y : L} (hx : x ∈ A) (hxy : pimp₁ x y ∈ A) :
    y ∈ A :=
  A.isFirstDeductiveSet'.imp_mem hx hxy

/-- Least deductive system of the first kind `{⊤}`. -/
instance instBot : Bot (FirstDeductiveSub L) :=
  ⟨⟨{(⊤ : L)}, singleton_top_isFirstDeductiveSet⟩⟩

/-- Greatest deductive system of the first kind `Set.univ`. -/
instance instTop : Top (FirstDeductiveSub L) :=
  ⟨⟨Set.univ, univ_isFirstDeductiveSet⟩⟩

/-- Inhabited instance on `FirstDeductiveSub L` via `⊥`. -/
instance instInhabited : Inhabited (FirstDeductiveSub L) :=
  ⟨⊥⟩

/-- Bounded order structure on `FirstDeductiveSub L` with `⊥ = {⊤}` and `⊤ = Set.univ`. -/
instance instBoundedOrder : BoundedOrder (FirstDeductiveSub L) where
  bot_le A x hx := by
    rw [Set.mem_singleton_iff.mp hx]
    exact A.top_mem
  le_top _ _ _ := Set.mem_univ _

/-- Binary meet (intersection) of deductive systems of the first kind. -/
instance instMin : Min (FirstDeductiveSub L) where
  min A B :=
    ⟨(A : Set L) ∩ (B : Set L),
      ⟨⟨A.top_mem, B.top_mem⟩, fun _ _ hx hxy ↦ ⟨A.imp_mem hx.1 hxy.1, B.imp_mem hx.2 hxy.2⟩⟩⟩

/-- Arbitrary infimum (intersection) of deductive systems of the first kind. -/
instance instInfSet : InfSet (FirstDeductiveSub L) where
  sInf S :=
    ⟨⋂ A ∈ S, (A : Set L),
      { top_mem := Set.mem_iInter₂.mpr fun A _ ↦ A.top_mem
        imp_mem := fun _ _ hx hxy ↦
          Set.mem_iInter₂.mpr fun A hA ↦
            A.imp_mem (Set.mem_iInter₂.mp hx A hA) (Set.mem_iInter₂.mp hxy A hA) }⟩

/-- Carrier of the bottom element `⊥ : FirstDeductiveSub L`. -/
@[simp, grind =]
theorem bot_carrier : (⊥ : FirstDeductiveSub L).carrier = {(⊤ : L)} := rfl

/-- Carrier of the top element `⊤ : FirstDeductiveSub L`. -/
@[simp, grind =]
theorem top_carrier : (⊤ : FirstDeductiveSub L).carrier = Set.univ := rfl

/-- Carrier of the binary meet `A ⊓ B` in `FirstDeductiveSub L`. -/
@[simp, grind =]
theorem inf_carrier (A B : FirstDeductiveSub L) :
    (A ⊓ B).carrier = A.carrier ∩ B.carrier := rfl

/-- Carrier of the arbitrary infimum `sInf S` in `FirstDeductiveSub L`. -/
@[simp, grind =]
theorem sInf_carrier (S : Set (FirstDeductiveSub L)) :
    (sInf S).carrier = ⋂ A ∈ S, (A : Set L) := rfl

/-- Coerced carrier of `⊥ : FirstDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_bot : ((⊥ : FirstDeductiveSub L) : Set L) = {(⊤ : L)} := rfl

/-- Coerced carrier of `⊤ : FirstDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_top : ((⊤ : FirstDeductiveSub L) : Set L) = Set.univ := rfl

/-- Coerced carrier of `A ⊓ B` in `FirstDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_inf (A B : FirstDeductiveSub L) :
    ((A ⊓ B : FirstDeductiveSub L) : Set L) = (A : Set L) ∩ (B : Set L) := rfl

/-- Coerced carrier of `sInf S` in `FirstDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_sInf (S : Set (FirstDeductiveSub L)) :
    ((sInf S : FirstDeductiveSub L) : Set L) = ⋂ A ∈ S, (A : Set L) := rfl

/-- Complete lattice structure on `FirstDeductiveSub L`. -/
noncomputable instance instCompleteLattice : CompleteLattice (FirstDeductiveSub L) where
  inf := Min.min
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ := Set.mem_univ _
  bot := ⊥
  bot_le A x hx := by
    rw [Set.mem_singleton_iff.mp hx]
    exact A.top_mem
  __ := completeLatticeOfInf (FirstDeductiveSub L) fun _ ↦
    ⟨fun A hA _ hx ↦ Set.mem_iInter₂.mp hx A hA,
     fun _ hB _ hx ↦ Set.mem_iInter₂.mpr fun _ hA ↦ hB hA hx⟩

end FirstDeductiveSub

end FirstKind

/-! ### Example 5.2: Deductive Systems of the First Kind on Figure 1(a), (b), and (c) -/

section Example52

private lemma set_pair_eq_bool {α : Type*} [BEq α] [LawfulBEq α] (a b : α) :
    ({a, b} : Set α) = {x : α | (x == a || x == b) = true} := by
  ext x
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Bool.or_eq_true,
    beq_iff_eq, beq_iff_eq]

private lemma set_triple_eq_bool {α : Type*} [BEq α] [LawfulBEq α] (a b c : α) :
    ({a, b, c} : Set α) = {x : α | (x == a || x == b || x == c) = true} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Bool.or_eq_true,
    beq_iff_eq, or_assoc]

private lemma set_quad_eq_bool {α : Type*} [BEq α] [LawfulBEq α] (a b c d : α) :
    ({a, b, c, d} : Set α) = {x : α | (x == a || x == b || x == c || x == d) = true} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Bool.or_eq_true,
    beq_iff_eq, or_assoc]

private lemma firstDeductive_of_bool {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (p : L → Bool) (h1 : p ⊤ = true)
    (himp : ∀ x y : L, (!p x || !p (pimp₁ x y) || p y) = true) :
    IsFirstDeductiveSet {x : L | p x = true} where
  top_mem := h1
  imp_mem x y hx hxy := by
    have h := himp x y
    change p x = true at hx
    change p (pimp₁ x y) = true at hxy
    rw [hx, hxy] at h
    exact h

private lemma fig1a_set_cases (A : Set Fig1a) :
    (Fig1a.zero ∈ A → Fig1a.a ∈ A → Fig1a.b ∈ A → Fig1a.c ∈ A → Fig1a.one ∈ A →
      A = {Fig1a.zero, Fig1a.a, Fig1a.b, Fig1a.c, Fig1a.one}) ∧
    (Fig1a.zero ∉ A → Fig1a.a ∈ A → Fig1a.b ∉ A → Fig1a.c ∈ A → Fig1a.one ∈ A →
      A = {Fig1a.a, Fig1a.c, Fig1a.one}) ∧
    (Fig1a.zero ∉ A → Fig1a.a ∉ A → Fig1a.b ∈ A → Fig1a.c ∉ A → Fig1a.one ∈ A →
      A = {Fig1a.b, Fig1a.one}) ∧
    (Fig1a.zero ∉ A → Fig1a.a ∉ A → Fig1a.b ∉ A → Fig1a.c ∉ A → Fig1a.one ∈ A →
      A = {Fig1a.one}) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro h0 ha hb hc h1
      ext x
      cases x <;> simp [h0, ha, hb, hc, h1]

private lemma fig1a_first_b_one : IsFirstDeductiveSet ({Fig1a.b, Fig1a.one} : Set Fig1a) := by
  rw [set_pair_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1a_first_a_c_one :
    IsFirstDeductiveSet ({Fig1a.a, Fig1a.c, Fig1a.one} : Set Fig1a) := by
  rw [set_triple_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

/-- Example 5.2 (a): exact classification of deductive systems of the first kind on `Fig1a`. -/
theorem fig1a_firstDeductiveSets :
    ∀ A : Set Fig1a, IsFirstDeductiveSet A ↔
      A = {Fig1a.one} ∨ A = {Fig1a.b, Fig1a.one} ∨ A = {Fig1a.a, Fig1a.c, Fig1a.one} ∨
        A = {Fig1a.zero, Fig1a.a, Fig1a.b, Fig1a.c, Fig1a.one} := by
  intro A
  constructor
  · intro hA
    have h1 : Fig1a.one ∈ A := hA.top_mem
    have hcases := fig1a_set_cases A
    by_cases h0 : Fig1a.zero ∈ A
    · have hp0 : ∀ y : Fig1a, pimp₁ Fig1a.zero y = Fig1a.one := fun y ↦ by cases y <;> rfl
      have hall : ∀ y : Fig1a, y ∈ A := fun y ↦ hA.imp_mem h0 (hp0 y ▸ h1)
      exact Or.inr (Or.inr (Or.inr
        (hcases.1 h0 (hall .a) (hall .b) (hall .c) h1)))
    · have hpac : pimp₁ Fig1a.a Fig1a.c = Fig1a.one := rfl
      have hpab : pimp₁ Fig1a.a Fig1a.zero = Fig1a.b := rfl
      have hpca : pimp₁ Fig1a.c Fig1a.a = Fig1a.one := rfl
      by_cases ha : Fig1a.a ∈ A
      · have hc : Fig1a.c ∈ A := hA.imp_mem ha (hpac ▸ h1)
        have hb : Fig1a.b ∉ A := fun hb ↦ h0 (hA.imp_mem ha (hpab ▸ hb))
        exact Or.inr (Or.inr (Or.inl (hcases.2.1 h0 ha hb hc h1)))
      · have hc : Fig1a.c ∉ A := fun hc ↦ ha (hA.imp_mem hc (hpca ▸ h1))
        by_cases hb : Fig1a.b ∈ A
        · exact Or.inr (Or.inl (hcases.2.2.1 h0 ha hb hc h1))
        · exact Or.inl (hcases.2.2.2 h0 ha hb hc h1)
  · rintro (rfl | rfl | rfl | rfl)
    · simpa [Fig1a.top_eq] using (singleton_top_isFirstDeductiveSet (L := Fig1a))
    · exact fig1a_first_b_one
    · exact fig1a_first_a_c_one
    · have huniv : ({Fig1a.zero, Fig1a.a, Fig1a.b, Fig1a.c, Fig1a.one} : Set Fig1a) = Set.univ := by
        ext x; cases x <;> simp
      rw [huniv]
      exact univ_isFirstDeductiveSet

private lemma fig1b_first_c_one : IsFirstDeductiveSet ({Fig1b.c, Fig1b.one} : Set Fig1b) := by
  rw [set_pair_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1b_first_d_one : IsFirstDeductiveSet ({Fig1b.d, Fig1b.one} : Set Fig1b) := by
  rw [set_pair_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1b_first_a_c_one :
    IsFirstDeductiveSet ({Fig1b.a, Fig1b.c, Fig1b.one} : Set Fig1b) := by
  rw [set_triple_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1b_first_b_d_one :
    IsFirstDeductiveSet ({Fig1b.b, Fig1b.d, Fig1b.one} : Set Fig1b) := by
  rw [set_triple_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1b_first_b_c_d_one :
    IsFirstDeductiveSet ({Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} : Set Fig1b) := by
  rw [set_quad_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

/-- Example 5.2 (b): exact classification of deductive systems of the first kind on `Fig1b`. -/
theorem fig1b_firstDeductiveSets :
    ∀ A : Set Fig1b, IsFirstDeductiveSet A ↔
      A = {Fig1b.one} ∨ A = {Fig1b.c, Fig1b.one} ∨ A = {Fig1b.d, Fig1b.one} ∨
        A = {Fig1b.a, Fig1b.c, Fig1b.one} ∨ A = {Fig1b.b, Fig1b.d, Fig1b.one} ∨
        A = {Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} ∨
        A = {Fig1b.zero, Fig1b.a, Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} := by
  intro A
  constructor
  · intro hA
    have h1 : Fig1b.one ∈ A := hA.top_mem
    by_cases h0 : Fig1b.zero ∈ A
    · have hp0 : ∀ y : Fig1b, pimp₁ Fig1b.zero y = Fig1b.one := fun y ↦ by cases y <;> rfl
      have hall : ∀ y : Fig1b, y ∈ A := fun y ↦ hA.imp_mem h0 (hp0 y ▸ h1)
      have heq : A = {Fig1b.zero, Fig1b.a, Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} := by
        ext x; cases x <;> simp [h0, hall .a, hall .b, hall .c, hall .d, h1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr heq)))))
    · have hpac : pimp₁ Fig1b.a Fig1b.c = Fig1b.one := rfl
      have hpad : pimp₁ Fig1b.a Fig1b.zero = Fig1b.d := rfl
      have hpba : pimp₁ Fig1b.b Fig1b.zero = Fig1b.a := rfl
      have hpbd : pimp₁ Fig1b.b Fig1b.d = Fig1b.one := rfl
      have hpdc : pimp₁ Fig1b.d Fig1b.b = Fig1b.c := rfl
      by_cases ha : Fig1b.a ∈ A
      · have hc : Fig1b.c ∈ A := hA.imp_mem ha (hpac ▸ h1)
        have hd : Fig1b.d ∉ A := fun hd ↦ h0 (hA.imp_mem ha (hpad ▸ hd))
        have hb : Fig1b.b ∉ A := fun hb ↦ h0 (hA.imp_mem hb (hpba ▸ ha))
        have heq : A = {Fig1b.a, Fig1b.c, Fig1b.one} := by
          ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
        exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
      · by_cases hb : Fig1b.b ∈ A
        · have hd : Fig1b.d ∈ A := hA.imp_mem hb (hpbd ▸ h1)
          by_cases hc : Fig1b.c ∈ A
          · have heq : A = {Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} := by
              ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq)))))
          · have heq : A = {Fig1b.b, Fig1b.d, Fig1b.one} := by
              ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))
        · by_cases hd : Fig1b.d ∈ A
          · have hc : Fig1b.c ∉ A := fun hc ↦ hb (hA.imp_mem hd (hpdc ▸ hc))
            have heq : A = {Fig1b.d, Fig1b.one} := by
              ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
            exact Or.inr (Or.inr (Or.inl heq))
          · by_cases hc : Fig1b.c ∈ A
            · have heq : A = {Fig1b.c, Fig1b.one} := by
                ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
              exact Or.inr (Or.inl heq)
            · have heq : A = {Fig1b.one} := by
                ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
              exact Or.inl heq
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa [Fig1b.top_eq] using (singleton_top_isFirstDeductiveSet (L := Fig1b))
    · exact fig1b_first_c_one
    · exact fig1b_first_d_one
    · exact fig1b_first_a_c_one
    · exact fig1b_first_b_d_one
    · exact fig1b_first_b_c_d_one
    · have huniv :
          ({Fig1b.zero, Fig1b.a, Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} : Set Fig1b) = Set.univ := by
        ext x; cases x <;> simp
      rw [huniv]
      exact univ_isFirstDeductiveSet

private lemma fig1c_first_a_one : IsFirstDeductiveSet ({Fig1c.a, Fig1c.one} : Set Fig1c) := by
  rw [set_pair_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1c_first_b_one : IsFirstDeductiveSet ({Fig1c.b, Fig1c.one} : Set Fig1c) := by
  rw [set_pair_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1c_first_c_one : IsFirstDeductiveSet ({Fig1c.c, Fig1c.one} : Set Fig1c) := by
  rw [set_pair_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1c_first_a_c_one :
    IsFirstDeductiveSet ({Fig1c.a, Fig1c.c, Fig1c.one} : Set Fig1c) := by
  rw [set_triple_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1c_first_b_c_one :
    IsFirstDeductiveSet ({Fig1c.b, Fig1c.c, Fig1c.one} : Set Fig1c) := by
  rw [set_triple_eq_bool]
  exact firstDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

/-- Example 5.2 (c): exact classification of deductive systems of the first kind on `Fig1c`. -/
theorem fig1c_firstDeductiveSets :
    ∀ A : Set Fig1c, IsFirstDeductiveSet A ↔
      A = {Fig1c.one} ∨ A = {Fig1c.a, Fig1c.one} ∨ A = {Fig1c.b, Fig1c.one} ∨
        A = {Fig1c.c, Fig1c.one} ∨ A = {Fig1c.a, Fig1c.c, Fig1c.one} ∨
        A = {Fig1c.b, Fig1c.c, Fig1c.one} ∨
        A = {Fig1c.zero, Fig1c.a, Fig1c.b, Fig1c.c, Fig1c.one} := by
  intro A
  constructor
  · intro hA
    have h1 : Fig1c.one ∈ A := hA.top_mem
    by_cases h0 : Fig1c.zero ∈ A
    · have hp0 : ∀ y : Fig1c, pimp₁ Fig1c.zero y = Fig1c.one := fun y ↦ by cases y <;> rfl
      have hall : ∀ y : Fig1c, y ∈ A := fun y ↦ hA.imp_mem h0 (hp0 y ▸ h1)
      have heq : A = {Fig1c.zero, Fig1c.a, Fig1c.b, Fig1c.c, Fig1c.one} := by
        ext x; cases x <;> simp [h0, hall .a, hall .b, hall .c, h1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr heq)))))
    · have hpab : pimp₁ Fig1c.a Fig1c.zero = Fig1c.b := rfl
      by_cases ha : Fig1c.a ∈ A
      · have hb : Fig1c.b ∉ A := fun hb ↦ h0 (hA.imp_mem ha (hpab ▸ hb))
        by_cases hc : Fig1c.c ∈ A
        · have heq : A = {Fig1c.a, Fig1c.c, Fig1c.one} := by
            ext x; cases x <;> simp [h0, ha, hb, hc, h1]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))
        · have heq : A = {Fig1c.a, Fig1c.one} := by
            ext x; cases x <;> simp [h0, ha, hb, hc, h1]
          exact Or.inr (Or.inl heq)
      · by_cases hb : Fig1c.b ∈ A
        · by_cases hc : Fig1c.c ∈ A
          · have heq : A = {Fig1c.b, Fig1c.c, Fig1c.one} := by
              ext x; cases x <;> simp [h0, ha, hb, hc, h1]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq)))))
          · have heq : A = {Fig1c.b, Fig1c.one} := by
              ext x; cases x <;> simp [h0, ha, hb, hc, h1]
            exact Or.inr (Or.inr (Or.inl heq))
        · by_cases hc : Fig1c.c ∈ A
          · have heq : A = {Fig1c.c, Fig1c.one} := by
              ext x; cases x <;> simp [h0, ha, hb, hc, h1]
            exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
          · have heq : A = {Fig1c.one} := by
              ext x; cases x <;> simp [h0, ha, hb, hc, h1]
            exact Or.inl heq
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa [Fig1c.top_eq] using (singleton_top_isFirstDeductiveSet (L := Fig1c))
    · exact fig1c_first_a_one
    · exact fig1c_first_b_one
    · exact fig1c_first_c_one
    · exact fig1c_first_a_c_one
    · exact fig1c_first_b_c_one
    · have huniv : ({Fig1c.zero, Fig1c.a, Fig1c.b, Fig1c.c, Fig1c.one} : Set Fig1c) = Set.univ := by
        ext x; cases x <;> simp
      rw [huniv]
      exact univ_isFirstDeductiveSet

end Example52

/-! ### Lemma 5.3 and Congruence One-Classes -/

section FiltersAndCongruences

/-- Lemma 5.3: every order filter `F` of a distributive pseudocomplemented lattice `L` is a
deductive system of the first kind of `L`. -/
theorem pfilter_isFirstDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsDistribLattice L] (F : Order.PFilter L) : IsFirstDeductiveSet (F : Set L) where
  top_mem := by
    obtain ⟨x, hx⟩ := F.nonempty
    exact F.mem_of_le le_top hx
  imp_mem x y hx hxy := by
    let d : DistribLattice L := IsDistribLattice.toDistribLattice
    obtain ⟨z, hz, hzx, hzxy⟩ := F.directed x hx (pimp₁ x y) hxy
    have hle : z ≤ y := by
      calc
        z ≤ x ⊓ pimp₁ x y := le_inf hzx hzxy
        _ = x ⊓ (xᶜ ⊔ y) := by rw [pimp₁_eq]
        _ = (x ⊓ xᶜ) ⊔ (x ⊓ y) := @inf_sup_left L d x xᶜ y
        _ = ⊥ ⊔ (x ⊓ y) := by rw [ComplPseudocomplementedLattice.inf_compl_eq_bot]
        _ = x ⊓ y := bot_sup_eq _
        _ ≤ y := inf_le_right
    exact F.mem_of_le hle hz

/-- Embed an order filter `F : Order.PFilter L` of a distributive pseudocomplemented lattice `L`
into `FirstDeductiveSub L`. -/
def FirstDeductiveSub.ofPFilter {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsDistribLattice L] (F : Order.PFilter L) : FirstDeductiveSub L :=
  ⟨F, pfilter_isFirstDeductiveSet F⟩

/-- Coerced carrier of `FirstDeductiveSub.ofPFilter F`. -/
@[simp, grind =]
theorem FirstDeductiveSub.coe_ofPFilter {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsDistribLattice L] (F : Order.PFilter L) :
    (FirstDeductiveSub.ofPFilter F : Set L) = (F : Set L) := rfl

/-- Membership characterization for `FirstDeductiveSub.ofPFilter F`. -/
@[simp, grind =]
theorem FirstDeductiveSub.mem_ofPFilter {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsDistribLattice L] (F : Order.PFilter L) (x : L) :
    x ∈ FirstDeductiveSub.ofPFilter F ↔ x ∈ F := Iff.rfl

/-- Converse counterexample to Lemma 5.3: in `Fig1b`, `{b, d, 1}` is a deductive system of the
first kind but not an order filter (`b ≤ c` yet `c ∉ {b, d, 1}`). -/
theorem fig1b_firstDeductiveSet_not_pfilter :
    IsFirstDeductiveSet ({Fig1b.b, Fig1b.d, Fig1b.one} : Set Fig1b) ∧
      ¬ ∃ F : Order.PFilter Fig1b, (F : Set Fig1b) = {Fig1b.b, Fig1b.d, Fig1b.one} := by
  refine ⟨fig1b_first_b_d_one, ?_⟩
  rintro ⟨F, hF⟩
  have hb : Fig1b.b ∈ F := by
    rw [← SetLike.mem_coe, hF]
    simp
  have hbc : Fig1b.b ≤ Fig1b.c := by decide
  have hc : Fig1b.c ∈ F := F.mem_of_le hbc hb
  rw [← SetLike.mem_coe, hF] at hc
  revert hc
  decide

/-- Section 5 unnumbered Lemma (first part): the `⊤`-class `c.oneClass` of any congruence `c` on a
bounded pseudocomplemented lattice `L` is a deductive system of the first kind. -/
theorem con_oneClass_isFirstDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (c : PseudocomplementedLatticeCon L) : IsFirstDeductiveSet c.oneClass where
  top_mem := by
    rw [PseudocomplementedLatticeCon.mem_oneClass]
    exact c.refl ⊤
  imp_mem x y hx hxy := by
    rw [PseudocomplementedLatticeCon.mem_oneClass] at hx hxy ⊢
    have hc1 : c (pimp₁ x y) y := by
      rw [pimp₁_eq]
      have hcompl : c xᶜ (⊤ : L)ᶜ := c.compl (c.symm hx)
      have hsup : c (xᶜ ⊔ y) ((⊤ : L)ᶜ ⊔ y) := c.sup_rel hcompl (c.refl y)
      rwa [ComplPseudocomplementedLattice.compl_top_eq_bot, bot_sup_eq] at hsup
    exact c.trans hxy hc1

/-- Section 5 unnumbered Lemma: the `⊤`-class `c.oneClass` of any congruence `c` on a bounded
pseudocomplemented lattice `L` is a deductive system of the first kind and a sublattice of `L`. -/
theorem con_oneClass_sublattice {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (c : PseudocomplementedLatticeCon L) :
    IsFirstDeductiveSet c.oneClass ∧
      (∀ ⦃x y : L⦄, x ∈ c.oneClass → y ∈ c.oneClass → x ⊔ y ∈ c.oneClass) ∧
      (∀ ⦃x y : L⦄, x ∈ c.oneClass → y ∈ c.oneClass → x ⊓ y ∈ c.oneClass) := by
  refine ⟨con_oneClass_isFirstDeductiveSet c, ?_, ?_⟩
  · intro x y hx hy
    rw [PseudocomplementedLatticeCon.mem_oneClass] at hx hy ⊢
    have hsup := c.sup_rel hx hy
    rwa [sup_idem] at hsup
  · intro x y hx hy
    rw [PseudocomplementedLatticeCon.mem_oneClass] at hx hy ⊢
    have hinf := c.inf_rel hx hy
    rwa [inf_idem] at hinf

/-- The `⊤`-class `c.oneClass` of a congruence `c : PseudocomplementedLatticeCon L` bundled as a
`Sublattice L`. -/
def PseudocomplementedLatticeCon.oneClassSublattice {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] (c : PseudocomplementedLatticeCon L) : Sublattice L where
  carrier := c.oneClass
  supClosed' _ hx _ hy := (con_oneClass_sublattice c).2.1 hx hy
  infClosed' _ hx _ hy := (con_oneClass_sublattice c).2.2 hx hy

/-- Underlying set of `PseudocomplementedLatticeCon.oneClassSublattice c`. -/
@[simp, grind =]
theorem PseudocomplementedLatticeCon.coe_oneClassSublattice {L : Type*}
    [ComplPseudocomplementedLattice L] [OrderTop L] (c : PseudocomplementedLatticeCon L) :
    (PseudocomplementedLatticeCon.oneClassSublattice c : Set L) = c.oneClass := rfl

/-- Membership characterization for `PseudocomplementedLatticeCon.oneClassSublattice c`. -/
@[simp, grind =]
theorem PseudocomplementedLatticeCon.mem_oneClassSublattice {L : Type*}
    [ComplPseudocomplementedLattice L] [OrderTop L] (c : PseudocomplementedLatticeCon L) (x : L) :
    x ∈ PseudocomplementedLatticeCon.oneClassSublattice c ↔ x ∈ c.oneClass := Iff.rfl

/-- The `⊤`-class `c.oneClass` of a congruence `c : PseudocomplementedLatticeCon L` bundled as a
`FirstDeductiveSub L`. -/
def PseudocomplementedLatticeCon.oneClassFirstDeductiveSub {L : Type*}
    [ComplPseudocomplementedLattice L] [OrderTop L] (c : PseudocomplementedLatticeCon L) :
    FirstDeductiveSub L :=
  ⟨c.oneClass, con_oneClass_isFirstDeductiveSet c⟩

/-- Underlying set of `PseudocomplementedLatticeCon.oneClassFirstDeductiveSub c`. -/
@[simp, grind =]
theorem PseudocomplementedLatticeCon.coe_oneClassFirstDeductiveSub {L : Type*}
    [ComplPseudocomplementedLattice L] [OrderTop L] (c : PseudocomplementedLatticeCon L) :
    (PseudocomplementedLatticeCon.oneClassFirstDeductiveSub c : Set L) = c.oneClass := rfl

/-- Membership characterization for `PseudocomplementedLatticeCon.oneClassFirstDeductiveSub c`. -/
@[simp, grind =]
theorem PseudocomplementedLatticeCon.mem_oneClassFirstDeductiveSub {L : Type*}
    [ComplPseudocomplementedLattice L] [OrderTop L] (c : PseudocomplementedLatticeCon L) (x : L) :
    x ∈ PseudocomplementedLatticeCon.oneClassFirstDeductiveSub c ↔ x ∈ c.oneClass := Iff.rfl

end FiltersAndCongruences

end Papers.arxiv_2401_05541
