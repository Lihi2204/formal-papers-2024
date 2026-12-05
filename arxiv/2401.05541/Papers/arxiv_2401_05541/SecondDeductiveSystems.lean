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

public import Papers.arxiv_2401_05541.FirstDeductiveSystems

/-!
# Deductive Systems of the Second Kind and Congruence Construction (`arXiv:2401.05541`)

This module formalizes the second half of Section 5 of Ivan Chajda and Helmut Länger, *Implications
in pseudocomplemented and Stone lattices* (`arXiv:2401.05541`), together with joint intended-domain
inhabitation witnesses:

- Deductive systems of the second kind (`IsSecondDeductiveSet`) with respect to $x \Rightarrow y :=
  x^* \vee y^{**}$ (`pimp₂`), their complete lattice `SecondDeductiveSub L` (with true bottom
  element `ComplPseudocomplementedLattice.denseElements L`), and their repaired classifications on
  `Fig1a`, `Fig1b`, and `Fig1c` (`fig1a_secondDeductiveSets`, `fig1b_secondDeductiveSets`,
  `fig1c_secondDeductiveSets`), along with explicit counterexamples refuting `{1}` on `Fig1b` and
  `Fig1c`.
- Upward closure and inclusion into first-kind deductive systems under the Stone identity (`lem5_i`,
  `lem5_ii`, `secondDeductiveSet_upward_and_first`), plus the non-Stone preservation witness on
  `Fig1c` (`fig1c_secondDeductive_implies_firstDeductive`).
- The binary relation `thetaRel A` and induced congruence `thetaCon A hA hInf` on Stone lattices
  (`thetaRel_properties`, `thetaRel_trans`, `thetaRel_congruence`), plus the joint intended-domain
  inhabitation theorem `stone_deductive_congruence_inhabitation`.

## Main declarations

- `Papers.arxiv_2401_05541.IsSecondDeductiveSet`,
  `Papers.arxiv_2401_05541.SecondDeductiveSub`: deductive systems of the second kind and their
  complete lattice (with bottom carrier `ComplPseudocomplementedLattice.denseElements L`).
- `Papers.arxiv_2401_05541.denseElements_isSecondDeductiveSet`,
  `Papers.arxiv_2401_05541.denseElements_subset_of_isSecondDeductiveSet`,
  `Papers.arxiv_2401_05541.singleton_top_not_secondDeductiveSet_of_exists_dense_ne_top`:
  dense-set containment and general refutation of `{⊤}` as bottom element.
- `Papers.arxiv_2401_05541.fig1a_secondDeductiveSets`,
  `Papers.arxiv_2401_05541.fig1b_secondDeductiveSets`,
  `Papers.arxiv_2401_05541.fig1c_secondDeductiveSets`: repaired second-kind classifications on
  `Fig1a`, `Fig1b`, and `Fig1c`, accompanied by `fig1b_singleton_one_not_secondDeductiveSet` and
  `fig1c_singleton_one_not_secondDeductiveSet`.
- `Papers.arxiv_2401_05541.lem5_i`, `Papers.arxiv_2401_05541.lem5_ii`,
  `Papers.arxiv_2401_05541.secondDeductiveSet_upward_and_first`,
  `Papers.arxiv_2401_05541.fig1c_secondDeductive_implies_firstDeductive`: upward closure and
  first-kind inclusion under the Stone identity, and the non-Stone example `Fig1c`.
- `Papers.arxiv_2401_05541.thetaRel`, `Papers.arxiv_2401_05541.thetaRel_properties`,
  `Papers.arxiv_2401_05541.thetaCon`, `Papers.arxiv_2401_05541.thetaRel_congruence`:
  compatibility properties of `thetaRel A` and congruence construction when `A` is `⊓`-closed.
- `Papers.arxiv_2401_05541.stone_deductive_congruence_inhabitation`: joint intended-domain
  witness on the non-Boolean Stone lattice `Fig1b`.

## Source correspondence

Formalizes Definition 5.5 through the end of Section 5 of
`main.tex` (`arXiv:2401.05541`):

- Definition 5.5: `IsSecondDeductiveSet`, `SecondDeductiveSub` (with repaired
  bottom element `ComplPseudocomplementedLattice.denseElements L`).
- Example 5.6: `fig1a_secondDeductiveSets`, `fig1b_secondDeductiveSets` (repaired),
  `fig1c_secondDeductiveSets` (repaired), `fig1b_singleton_one_not_secondDeductiveSet`,
  `fig1c_singleton_one_not_secondDeductiveSet`.
- Lemma 5.7: `lem5_i`, `lem5_ii`, `secondDeductiveSet_upward_and_first`,
  `fig1c_secondDeductive_implies_firstDeductive`.
- Section 5 unnumbered Theorem: `thetaRel`, `thetaRel_properties`, `thetaRel_trans`, `thetaCon`,
  `thetaRel_congruence`.

## Formalization Notes

- In Section 5 of `main.tex` (`arXiv:2401.05541`), the remark
  immediately following Definition 5.5 states that the complete lattice of
  deductive systems of the second kind has bottom element $\{1\}$, and Example 5.6 includes $\{1\}$
  among the deductive systems of the second kind for both Figure 1(b) and Figure 1(c).
- Whenever a pseudocomplemented lattice $\mathbf{L}$ contains a dense element $d \ne 1$ (so
  $d^* = 0$ and $d^{**} = 1$), we have $1 \in \{1\}$ and $1 \Rightarrow d = 1^* \vee d^{**} =
  0 \vee 1 = 1 \in \{1\}$ while $d \notin \{1\}$. Hence $\{1\}$ is not closed under modus ponens
  for $\Rightarrow$, and every deductive system of the second kind contains the dense set
  $D(\mathbf{L}) = \{x \in L \mid x^* = 0\} = \{x \in L \mid x^{**} = 1\}$, which is itself a
  deductive system of the second kind and forms the true bottom element of `SecondDeductiveSub L`.
- On Figure 1(b) and Figure 1(c), $D(\mathbf{L}) = \{c, 1\} \ne \{1\}$, so $\{1\}$ is omitted from
  the repaired four-element classifications `fig1b_secondDeductiveSets` and
  `fig1c_secondDeductiveSets` and refuted in `fig1b_singleton_one_not_secondDeductiveSet` and
  `fig1c_singleton_one_not_secondDeductiveSet` (as well as generally in
  `singleton_top_not_secondDeductiveSet_of_exists_dense_ne_top`).
-/

@[expose] public section

namespace Papers.arxiv_2401_05541

open PaperLib

/-! ### Definition 5.5: Deductive Systems of the Second Kind and Their Complete Lattice -/

section SecondKind

/-- A subset `A` of a bounded pseudocomplemented lattice `(L, ⊔, ⊓, ᶜ, ⊥, ⊤)` is a *deductive
system of the second kind* if `⊤ ∈ A` and `x ∈ A` together with `pimp₂ x y ∈ A` implies `y ∈ A`. -/
@[ext]
structure IsSecondDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (A : Set L) : Prop where
  /-- The top element `⊤` belongs to `A`. -/
  top_mem : (⊤ : L) ∈ A
  /-- Closure under modus ponens for `pimp₂`: `x ∈ A` and `pimp₂ x y ∈ A` imply `y ∈ A`. -/
  imp_mem : ∀ ⦃x y : L⦄, x ∈ A → pimp₂ x y ∈ A → y ∈ A

/-- Characterization of `IsSecondDeductiveSet A` as membership of `⊤` and closure under `pimp₂`. -/
theorem isSecondDeductiveSet_iff {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    {A : Set L} :
    IsSecondDeductiveSet A ↔
      (⊤ : L) ∈ A ∧ ∀ ⦃x y : L⦄, x ∈ A → pimp₂ x y ∈ A → y ∈ A :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- In any bounded pseudocomplemented lattice `L`, the set
`ComplPseudocomplementedLattice.denseElements L` of all dense elements (`xᶜ = ⊥`, equivalently
`xᶜᶜ = ⊤`) is a deductive system of the second kind. -/
theorem denseElements_isSecondDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] : IsSecondDeductiveSet (ComplPseudocomplementedLattice.denseElements L) where
  top_mem := ComplPseudocomplementedLattice.isDense_top
  imp_mem x y hx hxy := by
    rw [ComplPseudocomplementedLattice.mem_denseElements,
      ComplPseudocomplementedLattice.isDense_iff] at hx hxy ⊢
    rw [pimp₂_eq, hx, bot_sup_eq, ComplPseudocomplementedLattice.compl_compl_compl] at hxy
    exact hxy

/-- Every deductive system `A` of the second kind of `L` contains the dense subset
`ComplPseudocomplementedLattice.denseElements L` (since `⊤ ∈ A` and `pimp₂ ⊤ x = xᶜᶜ = ⊤ ∈ A` for
every dense element `x`). -/
theorem denseElements_subset_of_isSecondDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] {A : Set L} (hA : IsSecondDeductiveSet A) :
    ComplPseudocomplementedLattice.denseElements L ⊆ A := by
  intro x hx
  rw [ComplPseudocomplementedLattice.mem_denseElements,
    ComplPseudocomplementedLattice.isDense_iff_compl_compl_eq_top] at hx
  have htop : pimp₂ (⊤ : L) x ∈ A := by
    rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot, bot_sup_eq, hx]
    exact hA.top_mem
  exact hA.imp_mem hA.top_mem htop

/-- General refutation of `{⊤}` as a deductive system of the second kind whenever `L` contains a
dense element `x ≠ ⊤` (as in `Fig1b` and `Fig1c`). -/
theorem singleton_top_not_secondDeductiveSet_of_exists_dense_ne_top {L : Type*}
    [ComplPseudocomplementedLattice L] [OrderTop L]
    (h : ∃ x : L, ComplPseudocomplementedLattice.IsDense x ∧ x ≠ ⊤) :
    ¬ IsSecondDeductiveSet ({(⊤ : L)} : Set L) := by
  rcases h with ⟨x, hxd, hxne⟩
  intro hS
  have hxmem : x ∈ ({(⊤ : L)} : Set L) := denseElements_subset_of_isSecondDeductiveSet hS hxd
  exact hxne (Set.mem_singleton_iff.mp hxmem)

/-- The full carrier `Set.univ` is a deductive system of the second kind. -/
theorem univ_isSecondDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] :
    IsSecondDeductiveSet (Set.univ : Set L) where
  top_mem := Set.mem_univ (⊤ : L)
  imp_mem _ _ _ _ := Set.mem_univ _

/-- The intersection of any family of deductive systems of the second kind is again a deductive
system of the second kind. -/
theorem iInter_isSecondDeductiveSet {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    {ι : Sort*} (f : ι → Set L) (hf : ∀ i, IsSecondDeductiveSet (f i)) :
    IsSecondDeductiveSet (⋂ i, f i) where
  top_mem := Set.mem_iInter.mpr fun i ↦ (hf i).top_mem
  imp_mem _ _ hx hxy :=
    Set.mem_iInter.mpr fun i ↦ (hf i).imp_mem (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hxy i)

/-- Bundled deductive system of the second kind on a bounded pseudocomplemented lattice `L`. -/
@[ext]
structure SecondDeductiveSub (L : Type*) [ComplPseudocomplementedLattice L] [OrderTop L] where
  /-- The underlying carrier subset of `L`. -/
  carrier : Set L
  /-- Proof that `carrier` is a deductive system of the second kind. -/
  isSecondDeductiveSet' : IsSecondDeductiveSet carrier

namespace SecondDeductiveSub

variable {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]

/-- `SetLike` instance for `SecondDeductiveSub L`. -/
instance instSetLike : SetLike (SecondDeductiveSub L) L where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Inclusion partial order on `SecondDeductiveSub L`. -/
instance instPartialOrder : PartialOrder (SecondDeductiveSub L) :=
  .ofSetLike (SecondDeductiveSub L)

/-- Construct a `SecondDeductiveSub L` from a set satisfying `IsSecondDeductiveSet`. -/
def ofSet (A : Set L) (hA : IsSecondDeductiveSet A) : SecondDeductiveSub L :=
  ⟨A, hA⟩

/-- Underlying set of `ofSet A hA`. -/
@[simp, grind =]
theorem coe_ofSet (A : Set L) (hA : IsSecondDeductiveSet A) :
    (ofSet A hA : Set L) = A := rfl

/-- Membership characterization for `ofSet A hA`. -/
@[simp, grind =]
theorem mem_ofSet (A : Set L) (hA : IsSecondDeductiveSet A) (x : L) :
    x ∈ ofSet A hA ↔ x ∈ A := Iff.rfl

/-- Membership in the coerced carrier set coincides with membership in `A`. -/
theorem mem_coe (A : SecondDeductiveSub L) (x : L) : x ∈ (A : Set L) ↔ x ∈ A := Iff.rfl

/-- The underlying carrier of `A : SecondDeductiveSub L` satisfies `IsSecondDeductiveSet`. -/
theorem isSecondDeductiveSet (A : SecondDeductiveSub L) : IsSecondDeductiveSet (A : Set L) :=
  A.isSecondDeductiveSet'

/-- Every `A : SecondDeductiveSub L` contains `⊤`. -/
theorem top_mem (A : SecondDeductiveSub L) : (⊤ : L) ∈ A :=
  A.isSecondDeductiveSet'.top_mem

/-- Modus ponens closure for `A : SecondDeductiveSub L`. -/
theorem imp_mem (A : SecondDeductiveSub L) {x y : L} (hx : x ∈ A) (hxy : pimp₂ x y ∈ A) :
    y ∈ A :=
  A.isSecondDeductiveSet'.imp_mem hx hxy

/-- Least deductive system of the second kind, given by the dense subset
`ComplPseudocomplementedLattice.denseElements L`. -/
instance instBot : Bot (SecondDeductiveSub L) :=
  ⟨⟨ComplPseudocomplementedLattice.denseElements L, denseElements_isSecondDeductiveSet⟩⟩

/-- Greatest deductive system of the second kind `Set.univ`. -/
instance instTop : Top (SecondDeductiveSub L) :=
  ⟨⟨Set.univ, univ_isSecondDeductiveSet⟩⟩

/-- Inhabited instance on `SecondDeductiveSub L` via `⊥`. -/
instance instInhabited : Inhabited (SecondDeductiveSub L) :=
  ⟨⊥⟩

/-- Bounded order structure on `SecondDeductiveSub L` with bottom carrier
`ComplPseudocomplementedLattice.denseElements L` and top carrier `Set.univ`. -/
instance instBoundedOrder : BoundedOrder (SecondDeductiveSub L) where
  bot_le A := denseElements_subset_of_isSecondDeductiveSet A.isSecondDeductiveSet'
  le_top _ _ _ := Set.mem_univ _

/-- Binary meet (intersection) of deductive systems of the second kind. -/
instance instMin : Min (SecondDeductiveSub L) where
  min A B :=
    ⟨(A : Set L) ∩ (B : Set L),
      ⟨⟨A.top_mem, B.top_mem⟩, fun _ _ hx hxy ↦ ⟨A.imp_mem hx.1 hxy.1, B.imp_mem hx.2 hxy.2⟩⟩⟩

/-- Arbitrary infimum (intersection) of deductive systems of the second kind. -/
instance instInfSet : InfSet (SecondDeductiveSub L) where
  sInf S :=
    ⟨⋂ A ∈ S, (A : Set L),
      { top_mem := Set.mem_iInter₂.mpr fun A _ ↦ A.top_mem
        imp_mem := fun _ _ hx hxy ↦
          Set.mem_iInter₂.mpr fun A hA ↦
            A.imp_mem (Set.mem_iInter₂.mp hx A hA) (Set.mem_iInter₂.mp hxy A hA) }⟩

/-- Carrier of the bottom element `⊥ : SecondDeductiveSub L`. -/
@[simp, grind =]
theorem bot_carrier :
    (⊥ : SecondDeductiveSub L).carrier = ComplPseudocomplementedLattice.denseElements L := rfl

/-- Carrier of the top element `⊤ : SecondDeductiveSub L`. -/
@[simp, grind =]
theorem top_carrier : (⊤ : SecondDeductiveSub L).carrier = Set.univ := rfl

/-- Carrier of the binary meet `A ⊓ B` in `SecondDeductiveSub L`. -/
@[simp, grind =]
theorem inf_carrier (A B : SecondDeductiveSub L) :
    (A ⊓ B).carrier = A.carrier ∩ B.carrier := rfl

/-- Carrier of the arbitrary infimum `sInf S` in `SecondDeductiveSub L`. -/
@[simp, grind =]
theorem sInf_carrier (S : Set (SecondDeductiveSub L)) :
    (sInf S).carrier = ⋂ A ∈ S, (A : Set L) := rfl

/-- Coerced carrier of `⊥ : SecondDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_bot :
    ((⊥ : SecondDeductiveSub L) : Set L) = ComplPseudocomplementedLattice.denseElements L := rfl

/-- Coerced carrier of `⊤ : SecondDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_top : ((⊤ : SecondDeductiveSub L) : Set L) = Set.univ := rfl

/-- Coerced carrier of `A ⊓ B` in `SecondDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_inf (A B : SecondDeductiveSub L) :
    ((A ⊓ B : SecondDeductiveSub L) : Set L) = (A : Set L) ∩ (B : Set L) := rfl

/-- Coerced carrier of `sInf S` in `SecondDeductiveSub L`. -/
@[simp, norm_cast, grind =]
theorem coe_sInf (S : Set (SecondDeductiveSub L)) :
    ((sInf S : SecondDeductiveSub L) : Set L) = ⋂ A ∈ S, (A : Set L) := rfl

/-- Characterization of when the bottom element of `SecondDeductiveSub L` equals `{⊤}`. -/
theorem bot_carrier_eq_singleton_top_iff :
    (⊥ : SecondDeductiveSub L).carrier = {(⊤ : L)} ↔
      ComplPseudocomplementedLattice.denseElements L = {(⊤ : L)} :=
  Iff.rfl

/-- Complete lattice structure on `SecondDeductiveSub L`. -/
noncomputable instance instCompleteLattice : CompleteLattice (SecondDeductiveSub L) where
  inf := Min.min
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ := Set.mem_univ _
  bot := ⊥
  bot_le A := denseElements_subset_of_isSecondDeductiveSet A.isSecondDeductiveSet'
  __ := completeLatticeOfInf (SecondDeductiveSub L) fun _ ↦
    ⟨fun A hA _ hx ↦ Set.mem_iInter₂.mp hx A hA,
     fun _ hB _ hx ↦ Set.mem_iInter₂.mpr fun _ hA ↦ hB hA hx⟩

end SecondDeductiveSub

end SecondKind

/-! ### Example 5.6: Deductive Systems of the Second Kind on Figure 1(a), (b), and (c) -/

section Example56

private lemma set_singleton_eq_bool {α : Type*} [BEq α] [LawfulBEq α] (a : α) :
    ({a} : Set α) = {x : α | (x == a) = true} := by
  ext x
  rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, beq_iff_eq]

private lemma set_pair_eq_bool' {α : Type*} [BEq α] [LawfulBEq α] (a b : α) :
    ({a, b} : Set α) = {x : α | (x == a || x == b) = true} := by
  ext x
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Bool.or_eq_true,
    beq_iff_eq, beq_iff_eq]

private lemma set_triple_eq_bool' {α : Type*} [BEq α] [LawfulBEq α] (a b c : α) :
    ({a, b, c} : Set α) = {x : α | (x == a || x == b || x == c) = true} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Bool.or_eq_true,
    beq_iff_eq, or_assoc]

private lemma set_quad_eq_bool' {α : Type*} [BEq α] [LawfulBEq α] (a b c d : α) :
    ({a, b, c, d} : Set α) = {x : α | (x == a || x == b || x == c || x == d) = true} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Bool.or_eq_true,
    beq_iff_eq, or_assoc]

private lemma secondDeductive_of_bool {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (p : L → Bool) (h1 : p ⊤ = true)
    (himp : ∀ x y : L, (!p x || !p (pimp₂ x y) || p y) = true) :
    IsSecondDeductiveSet {x : L | p x = true} where
  top_mem := h1
  imp_mem x y hx hxy := by
    have h := himp x y
    change p x = true at hx
    change p (pimp₂ x y) = true at hxy
    rw [hx, hxy] at h
    exact h

private lemma fig1a_set_cases' (A : Set Fig1a) :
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

private lemma fig1a_second_one : IsSecondDeductiveSet ({Fig1a.one} : Set Fig1a) := by
  rw [set_singleton_eq_bool]
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1a_second_b_one : IsSecondDeductiveSet ({Fig1a.b, Fig1a.one} : Set Fig1a) := by
  rw [set_pair_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1a_second_a_c_one :
    IsSecondDeductiveSet ({Fig1a.a, Fig1a.c, Fig1a.one} : Set Fig1a) := by
  rw [set_triple_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

/-- Example 5.6 (a): exact classification of deductive systems of the second kind on `Fig1a`. -/
theorem fig1a_secondDeductiveSets :
    ∀ A : Set Fig1a, IsSecondDeductiveSet A ↔
      A = {Fig1a.one} ∨ A = {Fig1a.b, Fig1a.one} ∨ A = {Fig1a.a, Fig1a.c, Fig1a.one} ∨
        A = {Fig1a.zero, Fig1a.a, Fig1a.b, Fig1a.c, Fig1a.one} := by
  intro A
  constructor
  · intro hA
    have h1 : Fig1a.one ∈ A := hA.top_mem
    have hcases := fig1a_set_cases' A
    by_cases h0 : Fig1a.zero ∈ A
    · have hp0 : ∀ y : Fig1a, pimp₂ Fig1a.zero y = Fig1a.one := fun y ↦ by cases y <;> rfl
      have hall : ∀ y : Fig1a, y ∈ A := fun y ↦ hA.imp_mem h0 (hp0 y ▸ h1)
      exact Or.inr (Or.inr (Or.inr
        (hcases.1 h0 (hall .a) (hall .b) (hall .c) h1)))
    · have hp1 : pimp₂ Fig1a.a Fig1a.c = Fig1a.one := rfl
      have hp2 : pimp₂ Fig1a.one Fig1a.a = Fig1a.c := rfl
      have hp3 : pimp₂ Fig1a.a Fig1a.zero = Fig1a.b := rfl
      have hac : Fig1a.a ∈ A ↔ Fig1a.c ∈ A :=
        ⟨fun ha ↦ hA.imp_mem ha (hp1 ▸ h1), fun hc ↦ hA.imp_mem h1 (hp2 ▸ hc)⟩
      by_cases ha : Fig1a.a ∈ A
      · have hc : Fig1a.c ∈ A := hac.mp ha
        have hb : Fig1a.b ∉ A := fun hb ↦ h0 (hA.imp_mem ha (hp3 ▸ hb))
        exact Or.inr (Or.inr (Or.inl (hcases.2.1 h0 ha hb hc h1)))
      · have hc : Fig1a.c ∉ A := mt hac.mpr ha
        by_cases hb : Fig1a.b ∈ A
        · exact Or.inr (Or.inl (hcases.2.2.1 h0 ha hb hc h1))
        · exact Or.inl (hcases.2.2.2 h0 ha hb hc h1)
  · rintro (rfl | rfl | rfl | rfl)
    · exact fig1a_second_one
    · exact fig1a_second_b_one
    · exact fig1a_second_a_c_one
    · have huniv : ({Fig1a.zero, Fig1a.a, Fig1a.b, Fig1a.c, Fig1a.one} : Set Fig1a) = Set.univ := by
        ext x; cases x <;> simp
      rw [huniv]
      exact univ_isSecondDeductiveSet

private lemma fig1b_second_c_one : IsSecondDeductiveSet ({Fig1b.c, Fig1b.one} : Set Fig1b) := by
  rw [set_pair_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1b_second_a_c_one :
    IsSecondDeductiveSet ({Fig1b.a, Fig1b.c, Fig1b.one} : Set Fig1b) := by
  rw [set_triple_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1b_second_b_c_d_one :
    IsSecondDeductiveSet ({Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} : Set Fig1b) := by
  rw [set_quad_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

/-- Refutation of `{1}` as a deductive system of the second kind on `Fig1b`: since
`pimp₂ Fig1b.one Fig1b.c = Fig1b.one`, `{Fig1b.one}` is not closed under modus ponens for
`pimp₂` (its dense closure is `{Fig1b.c, Fig1b.one}`). -/
theorem fig1b_singleton_one_not_secondDeductiveSet :
    ¬ IsSecondDeductiveSet ({Fig1b.one} : Set Fig1b) :=
  singleton_top_not_secondDeductiveSet_of_exists_dense_ne_top
    ⟨Fig1b.c, by rw [ComplPseudocomplementedLattice.isDense_iff]; decide, by decide⟩

/-- Example 5.6 (b) (repaired): exact classification of deductive systems of the second kind on
`Fig1b` (omitting `{Fig1b.one}`, which fails `pimp₂ Fig1b.one Fig1b.c = Fig1b.one`). -/
theorem fig1b_secondDeductiveSets :
    ∀ A : Set Fig1b, IsSecondDeductiveSet A ↔
      A = {Fig1b.c, Fig1b.one} ∨ A = {Fig1b.a, Fig1b.c, Fig1b.one} ∨
        A = {Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} ∨
        A = {Fig1b.zero, Fig1b.a, Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} := by
  intro A
  constructor
  · intro hA
    have h1 : Fig1b.one ∈ A := hA.top_mem
    have hpc : pimp₂ Fig1b.one Fig1b.c = Fig1b.one := rfl
    have hc : Fig1b.c ∈ A := hA.imp_mem h1 (hpc ▸ h1)
    by_cases h0 : Fig1b.zero ∈ A
    · have hp0 : ∀ y : Fig1b, pimp₂ Fig1b.zero y = Fig1b.one := fun y ↦ by cases y <;> rfl
      have hall : ∀ y : Fig1b, y ∈ A := fun y ↦ hA.imp_mem h0 (hp0 y ▸ h1)
      have heq : A = {Fig1b.zero, Fig1b.a, Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} := by
        ext x; cases x <;> simp [h0, hall .a, hall .b, hc, hall .d, h1]
      exact Or.inr (Or.inr (Or.inr heq))
    · have hp1 : pimp₂ Fig1b.b Fig1b.d = Fig1b.one := rfl
      have hp2 : pimp₂ Fig1b.one Fig1b.b = Fig1b.d := rfl
      have hp3 : pimp₂ Fig1b.a Fig1b.zero = Fig1b.d := rfl
      have hbd : Fig1b.b ∈ A ↔ Fig1b.d ∈ A :=
        ⟨fun hb ↦ hA.imp_mem hb (hp1 ▸ h1), fun hd ↦ hA.imp_mem h1 (hp2 ▸ hd)⟩
      by_cases ha : Fig1b.a ∈ A
      · have hd : Fig1b.d ∉ A := fun hd ↦ h0 (hA.imp_mem ha (hp3 ▸ hd))
        have hb : Fig1b.b ∉ A := mt hbd.mp hd
        have heq : A = {Fig1b.a, Fig1b.c, Fig1b.one} := by
          ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
        exact Or.inr (Or.inl heq)
      · by_cases hb : Fig1b.b ∈ A
        · have hd : Fig1b.d ∈ A := hbd.mp hb
          have heq : A = {Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} := by
            ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
          exact Or.inr (Or.inr (Or.inl heq))
        · have hd : Fig1b.d ∉ A := mt hbd.mpr hb
          have heq : A = {Fig1b.c, Fig1b.one} := by
            ext x; cases x <;> simp [h0, ha, hb, hc, hd, h1]
          exact Or.inl heq
  · rintro (rfl | rfl | rfl | rfl)
    · exact fig1b_second_c_one
    · exact fig1b_second_a_c_one
    · exact fig1b_second_b_c_d_one
    · have huniv :
          ({Fig1b.zero, Fig1b.a, Fig1b.b, Fig1b.c, Fig1b.d, Fig1b.one} : Set Fig1b) = Set.univ := by
        ext x; cases x <;> simp
      rw [huniv]
      exact univ_isSecondDeductiveSet

private lemma fig1c_second_c_one : IsSecondDeductiveSet ({Fig1c.c, Fig1c.one} : Set Fig1c) := by
  rw [set_pair_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1c_second_a_c_one :
    IsSecondDeductiveSet ({Fig1c.a, Fig1c.c, Fig1c.one} : Set Fig1c) := by
  rw [set_triple_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

private lemma fig1c_second_b_c_one :
    IsSecondDeductiveSet ({Fig1c.b, Fig1c.c, Fig1c.one} : Set Fig1c) := by
  rw [set_triple_eq_bool']
  exact secondDeductive_of_bool _ rfl fun x y ↦ by cases x <;> cases y <;> rfl

/-- Refutation of `{1}` as a deductive system of the second kind on `Fig1c`: since
`pimp₂ Fig1c.one Fig1c.c = Fig1c.one`, `{Fig1c.one}` is not closed under modus ponens for
`pimp₂` (its dense closure is `{Fig1c.c, Fig1c.one}`). -/
theorem fig1c_singleton_one_not_secondDeductiveSet :
    ¬ IsSecondDeductiveSet ({Fig1c.one} : Set Fig1c) :=
  singleton_top_not_secondDeductiveSet_of_exists_dense_ne_top
    ⟨Fig1c.c, by rw [ComplPseudocomplementedLattice.isDense_iff]; decide, by decide⟩

/-- Example 5.6 (c) (repaired): exact classification of deductive systems of the second kind on
`Fig1c` (omitting `{Fig1c.one}`, which fails `pimp₂ Fig1c.one Fig1c.c = Fig1c.one`). -/
theorem fig1c_secondDeductiveSets :
    ∀ A : Set Fig1c, IsSecondDeductiveSet A ↔
      A = {Fig1c.c, Fig1c.one} ∨ A = {Fig1c.a, Fig1c.c, Fig1c.one} ∨
        A = {Fig1c.b, Fig1c.c, Fig1c.one} ∨
        A = {Fig1c.zero, Fig1c.a, Fig1c.b, Fig1c.c, Fig1c.one} := by
  intro A
  constructor
  · intro hA
    have h1 : Fig1c.one ∈ A := hA.top_mem
    have hpc : pimp₂ Fig1c.one Fig1c.c = Fig1c.one := rfl
    have hc : Fig1c.c ∈ A := hA.imp_mem h1 (hpc ▸ h1)
    by_cases h0 : Fig1c.zero ∈ A
    · have hp0 : ∀ y : Fig1c, pimp₂ Fig1c.zero y = Fig1c.one := fun y ↦ by cases y <;> rfl
      have hall : ∀ y : Fig1c, y ∈ A := fun y ↦ hA.imp_mem h0 (hp0 y ▸ h1)
      have heq : A = {Fig1c.zero, Fig1c.a, Fig1c.b, Fig1c.c, Fig1c.one} := by
        ext x; cases x <;> simp [h0, hall .a, hall .b, hc, h1]
      exact Or.inr (Or.inr (Or.inr heq))
    · have hpab : pimp₂ Fig1c.a Fig1c.zero = Fig1c.b := rfl
      by_cases ha : Fig1c.a ∈ A
      · have hb : Fig1c.b ∉ A := fun hb ↦ h0 (hA.imp_mem ha (hpab ▸ hb))
        have heq : A = {Fig1c.a, Fig1c.c, Fig1c.one} := by
          ext x; cases x <;> simp [h0, ha, hb, hc, h1]
        exact Or.inr (Or.inl heq)
      · by_cases hb : Fig1c.b ∈ A
        · have heq : A = {Fig1c.b, Fig1c.c, Fig1c.one} := by
            ext x; cases x <;> simp [h0, ha, hb, hc, h1]
          exact Or.inr (Or.inr (Or.inl heq))
        · have heq : A = {Fig1c.c, Fig1c.one} := by
            ext x; cases x <;> simp [h0, ha, hb, hc, h1]
          exact Or.inl heq
  · rintro (rfl | rfl | rfl | rfl)
    · exact fig1c_second_c_one
    · exact fig1c_second_a_c_one
    · exact fig1c_second_b_c_one
    · have huniv : ({Fig1c.zero, Fig1c.a, Fig1c.b, Fig1c.c, Fig1c.one} : Set Fig1c) = Set.univ := by
        ext x; cases x <;> simp
      rw [huniv]
      exact univ_isSecondDeductiveSet

end Example56

/-! ### Lemma 5.7: Upward Closure and Inclusion Into First-Kind Deductive Systems -/

section Lemma57

/-- Lemma 5.7(i): in any bounded pseudocomplemented lattice `L` satisfying the Stone identity
`∀ x, xᶜ ⊔ xᶜᶜ = ⊤` (without assuming distributivity), every deductive system `A` of the second
kind is upward closed (`a ∈ A → a ≤ b → b ∈ A`). -/
theorem lem5_i {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) {A : Set L} (hA : IsSecondDeductiveSet A) :
    ∀ ⦃a b : L⦄, a ∈ A → a ≤ b → b ∈ A := by
  intro a b ha hab
  have htop : pimp₂ a b = ⊤ := by
    rw [pimp₂_eq]
    refine top_le_iff.mp ?_
    calc
      (⊤ : L) = bᶜ ⊔ bᶜᶜ := (hStone b).symm
      _ ≤ aᶜ ⊔ bᶜᶜ := sup_le_sup_right (ComplPseudocomplementedLattice.compl_anti hab) bᶜᶜ
  exact hA.imp_mem ha (htop ▸ hA.top_mem)

/-- Lemma 5.7(ii): in any bounded pseudocomplemented lattice `L` satisfying the Stone identity
`∀ x, xᶜ ⊔ xᶜᶜ = ⊤` (without assuming distributivity), every deductive system `A` of the second
kind is also a deductive system of the first kind. -/
theorem lem5_ii {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) {A : Set L} (hA : IsSecondDeductiveSet A) :
    IsFirstDeductiveSet A where
  top_mem := hA.top_mem
  imp_mem a b ha hab := by
    have hle : pimp₁ a b ≤ pimp₂ a b := by
      rw [pimp₁_eq, pimp₂_eq]
      exact sup_le_sup_left (ComplPseudocomplementedLattice.le_compl_compl b) aᶜ
    exact hA.imp_mem ha (lem5_i hStone hA hab hle)

/-- Bundled Lemma 5.7: under the Stone identity `∀ x, xᶜ ⊔ xᶜᶜ = ⊤`, any
deductive system of the second kind is upward closed and is a deductive system of the first
kind. -/
theorem secondDeductiveSet_upward_and_first {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) {A : Set L}
    (hA : IsSecondDeductiveSet A) :
    (∀ ⦃a b : L⦄, a ∈ A → a ≤ b → b ∈ A) ∧ IsFirstDeductiveSet A :=
  ⟨lem5_i hStone hA, lem5_ii hStone hA⟩

/-- Embed a `SecondDeductiveSub L` into `FirstDeductiveSub L` when `L` satisfies the Stone
identity `∀ x, xᶜ ⊔ xᶜᶜ = ⊤`. -/
def SecondDeductiveSub.toFirstDeductiveSub {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) (A : SecondDeductiveSub L) :
    FirstDeductiveSub L :=
  ⟨A, lem5_ii hStone A.isSecondDeductiveSet'⟩

/-- Coerced carrier of `SecondDeductiveSub.toFirstDeductiveSub hStone A`. -/
@[simp, grind =]
theorem SecondDeductiveSub.coe_toFirstDeductiveSub {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) (A : SecondDeductiveSub L) :
    (A.toFirstDeductiveSub hStone : Set L) = (A : Set L) := rfl

/-- Membership characterization for `SecondDeductiveSub.toFirstDeductiveSub hStone A`. -/
@[simp, grind =]
theorem SecondDeductiveSub.mem_toFirstDeductiveSub {L : Type*} [ComplPseudocomplementedLattice L]
    [OrderTop L] (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) (A : SecondDeductiveSub L) (x : L) :
    x ∈ A.toFirstDeductiveSub hStone ↔ x ∈ A := Iff.rfl

/-- Remark following Lemma 5.7: `Fig1c` is not a Stone lattice, yet every deductive system of the
second kind on `Fig1c` is also a deductive system of the first kind. -/
theorem fig1c_secondDeductive_implies_firstDeductive :
    ¬ IsStoneLattice Fig1c ∧
      ∀ A : Set Fig1c, IsSecondDeductiveSet A → IsFirstDeductiveSet A := by
  refine ⟨Fig1c.not_isStoneLattice, fun A hA ↦ ?_⟩
  rw [fig1c_secondDeductiveSets] at hA
  rw [fig1c_firstDeductiveSets]
  rcases hA with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

end Lemma57

/-! ### Section 5 Unnumbered Theorem: The Relation `Θ(A)` and Congruence Construction -/

section ThetaCongruence

/-- Binary relation `Θ(A)` associated with a subset `A` of a pseudocomplemented lattice `L`:
`thetaRel A x y` holds iff `pimp₂ x y ∈ A` and `pimp₂ y x ∈ A`. -/
def thetaRel {L : Type*} [ComplPseudocomplementedLattice L] (A : Set L) (x y : L) : Prop :=
  pimp₂ x y ∈ A ∧ pimp₂ y x ∈ A

lemma thetaRel_def {L : Type*} [ComplPseudocomplementedLattice L] (A : Set L) (x y : L) :
    thetaRel A x y = (pimp₂ x y ∈ A ∧ pimp₂ y x ∈ A) := rfl

/-- Characterization of `thetaRel A x y` as `pimp₂ x y ∈ A ∧ pimp₂ y x ∈ A`. -/
@[simp, grind =]
theorem thetaRel_iff {L : Type*} [ComplPseudocomplementedLattice L] (A : Set L) (x y : L) :
    thetaRel A x y ↔ pimp₂ x y ∈ A ∧ pimp₂ y x ∈ A := Iff.rfl

private lemma pimp₂_sup_right_eq {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (a b c : L) :
    pimp₂ (a ⊔ c) (b ⊔ c) = pimp₂ a b ⊔ cᶜᶜ := by
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  rw [pimp₂_eq, pimp₂_eq, ComplPseudocomplementedLattice.compl_sup_eq,
    IsStoneLattice.compl_compl_sup_eq, @sup_inf_right L d aᶜ cᶜ (bᶜᶜ ⊔ cᶜᶜ)]
  have htop : cᶜ ⊔ (bᶜᶜ ⊔ cᶜᶜ) = ⊤ := by
    calc
      cᶜ ⊔ (bᶜᶜ ⊔ cᶜᶜ) = bᶜᶜ ⊔ (cᶜ ⊔ cᶜᶜ) := sup_left_comm cᶜ bᶜᶜ cᶜᶜ
      _ = bᶜᶜ ⊔ ⊤ := by rw [IsStoneLattice.compl_sup_compl_compl_eq_top]
      _ = ⊤ := sup_top_eq _
  rw [htop, inf_top_eq, sup_assoc]

private lemma pimp₂_inf_right_eq {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (a b c : L) :
    pimp₂ (a ⊓ c) (b ⊓ c) = pimp₂ a b ⊔ cᶜ := by
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  rw [pimp₂_eq, pimp₂_eq, IsStoneLattice.compl_inf_eq,
    ComplPseudocomplementedLattice.compl_inf_compl_compl, @sup_inf_left L d (aᶜ ⊔ cᶜ) bᶜᶜ cᶜᶜ]
  have htop : (aᶜ ⊔ cᶜ) ⊔ cᶜᶜ = ⊤ := by
    rw [sup_assoc, IsStoneLattice.compl_sup_compl_compl_eq_top, sup_top_eq]
  rw [htop, inf_top_eq, sup_right_comm]

private lemma pimp₂_compl_compl_eq {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) :
    pimp₂ aᶜ bᶜ = pimp₂ b a := by
  rw [pimp₂_eq, pimp₂_eq, ComplPseudocomplementedLattice.compl_compl_compl, sup_comm]

/-- Section 5 unnumbered Theorem, part (i): in a Stone lattice `L`, for any deductive system `A` of
the second kind, `thetaRel A` is reflexive, symmetric, compatible with `⊔`, `⊓`, and `ᶜ`, and has
`⊤`-class `{x : L | xᶜᶜ ∈ A}`. -/
theorem thetaRel_properties {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] {A : Set L} (hA : IsSecondDeductiveSet A) :
    (∀ x : L, thetaRel A x x) ∧
      (∀ ⦃x y : L⦄, thetaRel A x y → thetaRel A y x) ∧
      (∀ ⦃a b : L⦄ (c : L), thetaRel A a b → thetaRel A (a ⊔ c) (b ⊔ c)) ∧
      (∀ ⦃a b : L⦄ (c : L), thetaRel A a b → thetaRel A (a ⊓ c) (b ⊓ c)) ∧
      (∀ ⦃a b : L⦄, thetaRel A a b → thetaRel A aᶜ bᶜ) ∧
      {x : L | thetaRel A ⊤ x} = {x : L | xᶜᶜ ∈ A} := by
  have hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤ := IsStoneLattice.compl_sup_compl_compl_eq_top
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx : pimp₂ x x ∈ A := by
      rw [pimp₂_eq, hStone x]
      exact hA.top_mem
    exact ⟨hx, hx⟩
  · intro x y ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  · intro a b c ⟨hab, hba⟩
    refine ⟨?_, ?_⟩
    · rw [pimp₂_sup_right_eq]
      exact lem5_i hStone hA hab le_sup_left
    · rw [pimp₂_sup_right_eq]
      exact lem5_i hStone hA hba le_sup_left
  · intro a b c ⟨hab, hba⟩
    refine ⟨?_, ?_⟩
    · rw [pimp₂_inf_right_eq]
      exact lem5_i hStone hA hab le_sup_left
    · rw [pimp₂_inf_right_eq]
      exact lem5_i hStone hA hba le_sup_left
  · intro a b ⟨hab, hba⟩
    rw [thetaRel_iff, pimp₂_compl_compl_eq, pimp₂_compl_compl_eq]
    exact ⟨hba, hab⟩
  · ext x
    simp only [Set.mem_ofPred_eq, thetaRel_iff]
    have h1 : pimp₂ (⊤ : L) x = xᶜᶜ := by
      rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot, bot_sup_eq]
    have h2 : pimp₂ x (⊤ : L) = ⊤ := by
      rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot,
        ComplPseudocomplementedLattice.compl_bot_eq_top, sup_top_eq]
    rw [h1, h2]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, hA.top_mem⟩⟩

private lemma pimp₂_trans_key {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (a b c : L) :
    pimp₂ (pimp₂ a b ⊓ pimp₂ b c) (pimp₂ a c) = ⊤ := by
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  refine top_le_iff.mp ?_
  rw [pimp₂_eq, pimp₂_eq, pimp₂_eq, pimp₂_eq, IsStoneLattice.compl_inf_eq,
    ComplPseudocomplementedLattice.compl_sup_eq, ComplPseudocomplementedLattice.compl_sup_eq,
    ComplPseudocomplementedLattice.compl_compl_compl,
    ComplPseudocomplementedLattice.compl_compl_compl]
  set u : L := aᶜ ⊔ cᶜᶜ
  have hu1 : (aᶜᶜ ⊓ bᶜ) ⊔ u = bᶜ ⊔ u := by
    rw [@sup_inf_right L d aᶜᶜ bᶜ u]
    have ha : aᶜᶜ ⊔ u = ⊤ := by
      calc
        aᶜᶜ ⊔ (aᶜ ⊔ cᶜᶜ) = (aᶜᶜ ⊔ aᶜ) ⊔ cᶜᶜ := (sup_assoc _ _ _).symm
        _ = ⊤ ⊔ cᶜᶜ := by rw [sup_comm aᶜᶜ aᶜ, IsStoneLattice.compl_sup_compl_compl_eq_top]
        _ = ⊤ := top_sup_eq _
    rw [ha, top_inf_eq]
  have hu2 : (bᶜᶜ ⊓ cᶜ) ⊔ u = bᶜᶜ ⊔ u := by
    rw [@sup_inf_right L d bᶜᶜ cᶜ u]
    have hc : cᶜ ⊔ u = ⊤ := by
      calc
        cᶜ ⊔ (aᶜ ⊔ cᶜᶜ) = aᶜ ⊔ (cᶜ ⊔ cᶜᶜ) := sup_left_comm cᶜ aᶜ cᶜᶜ
        _ = aᶜ ⊔ ⊤ := by rw [IsStoneLattice.compl_sup_compl_compl_eq_top]
        _ = ⊤ := sup_top_eq _
    rw [hc, inf_top_eq]
  have htop : ((aᶜᶜ ⊓ bᶜ) ⊔ (bᶜᶜ ⊓ cᶜ)) ⊔ u = ⊤ := by
    calc
      ((aᶜᶜ ⊓ bᶜ) ⊔ (bᶜᶜ ⊓ cᶜ)) ⊔ u
          = ((aᶜᶜ ⊓ bᶜ) ⊔ (bᶜᶜ ⊓ cᶜ)) ⊔ (u ⊔ u) := by rw [sup_idem]
      _ = ((aᶜᶜ ⊓ bᶜ) ⊔ u) ⊔ ((bᶜᶜ ⊓ cᶜ) ⊔ u) := sup_sup_sup_comm _ _ _ _
      _ = (bᶜ ⊔ u) ⊔ (bᶜᶜ ⊔ u) := by rw [hu1, hu2]
      _ = (bᶜ ⊔ bᶜᶜ) ⊔ (u ⊔ u) := sup_sup_sup_comm _ _ _ _
      _ = ⊤ ⊔ u := by rw [IsStoneLattice.compl_sup_compl_compl_eq_top, sup_idem]
      _ = ⊤ := top_sup_eq _
  exact htop.symm.le.trans (sup_le_sup_left (ComplPseudocomplementedLattice.le_compl_compl u) _)

/-- Transitivity of `thetaRel A` in a Stone lattice `L` whenever `A` is a `⊓`-closed deductive
system of the second kind. -/
theorem thetaRel_trans {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] {A : Set L} (hA : IsSecondDeductiveSet A)
    (hInf : ∀ ⦃x y : L⦄, x ∈ A → y ∈ A → x ⊓ y ∈ A)
    {x y z : L} (hxy : thetaRel A x y) (hyz : thetaRel A y z) :
    thetaRel A x z := by
  refine ⟨?_, ?_⟩
  · have hmeet : pimp₂ x y ⊓ pimp₂ y z ∈ A := hInf hxy.1 hyz.1
    exact hA.imp_mem hmeet ((pimp₂_trans_key x y z).symm ▸ hA.top_mem)
  · have hmeet : pimp₂ z y ⊓ pimp₂ y x ∈ A := hInf hyz.2 hxy.2
    exact hA.imp_mem hmeet ((pimp₂_trans_key z y x).symm ▸ hA.top_mem)

/-- The congruence `Θ(A) : PseudocomplementedLatticeCon L` induced by a `⊓`-closed deductive
system `A` of the second kind on a Stone lattice `L`. -/
def thetaCon {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsStoneLattice L]
    (A : Set L) (hA : IsSecondDeductiveSet A)
    (hInf : ∀ ⦃x y : L⦄, x ∈ A → y ∈ A → x ⊓ y ∈ A) :
    PseudocomplementedLatticeCon L where
  r := thetaRel A
  iseqv :=
    { refl := (thetaRel_properties hA).1
      symm := fun h ↦ (thetaRel_properties hA).2.1 h
      trans := fun h1 h2 ↦ thetaRel_trans hA hInf h1 h2 }
  inf {w x y z} hwx hyz := by
    have h1 : thetaRel A (w ⊓ y) (x ⊓ y) := (thetaRel_properties hA).2.2.2.1 y hwx
    have h2 : thetaRel A (x ⊓ y) (x ⊓ z) := by
      rw [inf_comm x y, inf_comm x z]
      exact (thetaRel_properties hA).2.2.2.1 x hyz
    exact thetaRel_trans hA hInf h1 h2
  sup {w x y z} hwx hyz := by
    have h1 : thetaRel A (w ⊔ y) (x ⊔ y) := (thetaRel_properties hA).2.2.1 y hwx
    have h2 : thetaRel A (x ⊔ y) (x ⊔ z) := by
      rw [sup_comm x y, sup_comm x z]
      exact (thetaRel_properties hA).2.2.1 x hyz
    exact thetaRel_trans hA hInf h1 h2
  compl' h := (thetaRel_properties hA).2.2.2.2.1 h

/-- Evaluation of `thetaCon A hA hInf` on pairs of elements. -/
@[simp, grind =]
theorem thetaCon_apply {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (A : Set L) (hA : IsSecondDeductiveSet A)
    (hInf : ∀ ⦃x y : L⦄, x ∈ A → y ∈ A → x ⊓ y ∈ A) (x y : L) :
    thetaCon A hA hInf x y ↔ thetaRel A x y := Iff.rfl

/-- Characterization of the `⊤`-class `(thetaCon A hA hInf).oneClass`. -/
@[simp, grind =]
theorem thetaCon_oneClass {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (A : Set L) (hA : IsSecondDeductiveSet A)
    (hInf : ∀ ⦃x y : L⦄, x ∈ A → y ∈ A → x ⊓ y ∈ A) :
    (thetaCon A hA hInf).oneClass = {x : L | xᶜᶜ ∈ A} :=
  (thetaRel_properties hA).2.2.2.2.2

/-- Section 5 unnumbered Theorem, part (ii): if `A` is a `⊓`-closed deductive system of the second
kind in a Stone lattice `L`, then `thetaRel A` is transitive and defines a congruence
`thetaCon A hA hInf : PseudocomplementedLatticeCon L` with `⊤`-class `{x : L | xᶜᶜ ∈ A}`. -/
theorem thetaRel_congruence {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (A : Set L) (hA : IsSecondDeductiveSet A)
    (hInf : ∀ ⦃x y : L⦄, x ∈ A → y ∈ A → x ⊓ y ∈ A) :
    (∀ ⦃x y z : L⦄, thetaRel A x y → thetaRel A y z → thetaRel A x z) ∧
      (∀ x y : L, thetaCon A hA hInf x y ↔ thetaRel A x y) ∧
      (thetaCon A hA hInf).oneClass = {x : L | xᶜᶜ ∈ A} :=
  ⟨fun _ _ _ h1 h2 ↦ thetaRel_trans hA hInf h1 h2,
   thetaCon_apply A hA hInf,
   thetaCon_oneClass A hA hInf⟩

end ThetaCongruence

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Joint intended-domain inhabitation witness on the non-Boolean Stone lattice `Fig1b`:
constructs a non-filter first deductive sublattice `A₁ : FirstDeductiveSub Fig1b` with carrier
`{Fig1b.b, Fig1b.d, Fig1b.one}`, a proper non-singleton `⊓`-closed second deductive sublattice
`A₂ : SecondDeductiveSub Fig1b` with carrier `{Fig1b.a, Fig1b.c, Fig1b.one}`, and the nontrivial
proper congruence `c := thetaCon A₂ ... : PseudocomplementedLatticeCon Fig1b` satisfying
`⊥ < c ∧ c < ⊤` and `c.oneClass = {Fig1b.a, Fig1b.c, Fig1b.one}`. -/
theorem stone_deductive_congruence_inhabitation :
    Nontrivial Fig1b ∧ (∃ x : Fig1b, xᶜᶜ ≠ x) ∧
      ∃ (A₁ : FirstDeductiveSub Fig1b) (A₂ : SecondDeductiveSub Fig1b)
        (hInf₂ : ∀ ⦃x y : Fig1b⦄, x ∈ A₂ → y ∈ A₂ → x ⊓ y ∈ A₂),
        (A₁ : Set Fig1b) = {Fig1b.b, Fig1b.d, Fig1b.one} ∧
        (¬ ∃ F : Order.PFilter Fig1b, (F : Set Fig1b) = (A₁ : Set Fig1b)) ∧
        (A₂ : Set Fig1b) = {Fig1b.a, Fig1b.c, Fig1b.one} ∧
        (⊥ < A₂ ∧ A₂ < ⊤) ∧
        let c := thetaCon (A₂ : Set Fig1b) A₂.isSecondDeductiveSet' hInf₂
        ⊥ < c ∧ c < ⊤ ∧ c.oneClass = {Fig1b.a, Fig1b.c, Fig1b.one} := by
  let A₁ : FirstDeductiveSub Fig1b :=
    FirstDeductiveSub.ofSet {Fig1b.b, Fig1b.d, Fig1b.one} fig1b_firstDeductiveSet_not_pfilter.1
  let A₂ : SecondDeductiveSub Fig1b :=
    SecondDeductiveSub.ofSet {Fig1b.a, Fig1b.c, Fig1b.one} fig1b_second_a_c_one
  have hInf₂ : ∀ ⦃x y : Fig1b⦄, x ∈ A₂ → y ∈ A₂ → x ⊓ y ∈ A₂ := by
    intro x y hx hy
    cases x <;> cases y <;>
      simp only [A₂, SecondDeductiveSub.mem_ofSet, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fig1b.inf_eq] at hx hy ⊢ <;>
      revert hx hy <;> decide
  refine ⟨inferInstance, Fig1b.exists_not_regular, A₁, A₂, hInf₂, rfl,
    fig1b_firstDeductiveSet_not_pfilter.2, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have ha : Fig1b.a ∈ (⊥ : SecondDeductiveSub Fig1b) := hbot ▸ (by simp [A₂])
    rw [← SecondDeductiveSub.mem_coe, SecondDeductiveSub.coe_bot, Fig1b.denseSet_eq] at ha
    revert ha
    decide
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hzero : Fig1b.zero ∈ A₂ := htop.symm ▸ Set.mem_univ Fig1b.zero
    simp only [A₂, SecondDeductiveSub.mem_ofSet] at hzero
    revert hzero
    decide
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have hrel : thetaCon (A₂ : Set Fig1b) A₂.isSecondDeductiveSet' hInf₂ Fig1b.c Fig1b.one := by
      rw [thetaCon_apply, thetaRel_iff]
      simp only [A₂, SecondDeductiveSub.coe_ofSet, pimp₂_fig1b, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      decide
    rw [← hbot, PseudocomplementedLatticeCon.bot_apply] at hrel
    revert hrel
    decide
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hrel : thetaCon (A₂ : Set Fig1b) A₂.isSecondDeductiveSet' hInf₂ Fig1b.zero Fig1b.one := by
      rw [htop, PseudocomplementedLatticeCon.top_apply]
      trivial
    rw [thetaCon_apply, thetaRel_iff] at hrel
    have hzero : pimp₂ Fig1b.one Fig1b.zero ∈ A₂ := hrel.2
    simp only [A₂, SecondDeductiveSub.mem_ofSet, pimp₂_fig1b, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hzero
    revert hzero
    decide
  · rw [thetaCon_oneClass]
    ext x
    cases x <;>
      simp only [A₂, SecondDeductiveSub.coe_ofSet, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fig1b.compl_eq] <;>
      decide

end JointWitness

end Papers.arxiv_2401_05541
