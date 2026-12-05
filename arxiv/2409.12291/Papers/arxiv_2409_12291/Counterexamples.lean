module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The operator
   of relative complementation", arXiv:2409.12291, https://arxiv.org/abs/2409.12291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12291.ModularRelCompl
public import PaperLib.Order.Lattice.ForbiddenSublattice

/-!
# Non-Modular Counterexamples and Sublattice Criteria for Induced Complements

This module formalizes Example 4.5 (Fig. 5) and Remark 4.6 (Figs. 6 and 7) of Section 4 of
Chajda and Länger (`arXiv:2409.12291`), analyzing the 11-element non-modular complemented
lattice $\mathbf L_2$ where $\overline{h}_{e1} \subsetneq h^{e1}$ and
$1 \in \overline{i}_{e1} \setminus i^{e1}$, establishing sufficient sublattice conditions
(Figs. 6 and 7) for distinct complements to induce the same relative complement, and verifying
the behavior of `Ex1Lattice` (Fig. 1).

## Main declarations

- `Papers.arxiv_2409_12291.Ex5Lattice`: the 11-element non-modular complemented lattice
  $\mathbf L_2$ (Fig. 5), embedding $\mathbf L_1 = \mathbf 2 \times \mathbf M_3$ and
  $\mathbf N_5$, with complete analyses of $h \in [e, 1]$ and $i \in [e, 1]$.
- `Papers.arxiv_2409_12291.Fig6Lattice`, `Papers.arxiv_2409_12291.Fig7Lattice`: the
  dual 9-element sublattice configurations of Figs. 6 and 7.
- `Papers.arxiv_2409_12291.remark46_fig6_sufficient`,
  `Papers.arxiv_2409_12291.remark46_fig7_sufficient`: sufficient sublattice conditions in
  Remark 4.6 for distinct complements $d \ne e$ of $c$ to induce the same relative complement
  in $[a, b]$.
- `Papers.arxiv_2409_12291.ex1Lattice_distinct_compl_same_induced_b1`,
  `Papers.arxiv_2409_12291.ex1Lattice_distinct_compl_same_induced_0g`,
  `Papers.arxiv_2409_12291.ex1Lattice_no_fig6Sublattice`,
  `Papers.arxiv_2409_12291.ex1Lattice_no_fig7Sublattice`: verification on `Ex1Lattice`
  from the end of Remark 4.6.

## Source correspondence

From `main.tex` (`arXiv:2409.12291`, Section 4, lines 532–687):

- Example 4.5 (Fig. 5, lines 534–603): `Ex5Lattice`, `ex4Lattice_embeds_ex5Lattice`,
  `ex5Lattice_complemented`, `ex5Lattice_not_isRelativelyComplemented`,
  `ex5Lattice_Icc_e_one_isRelativelyComplemented`, `ex5Lattice_not_isModularLattice`,
  `ex5Lattice_Icc_e_one_isModularLattice`, `ex5Lattice_complElem_h`,
  `ex5Lattice_upperInduced_h`, `ex5Lattice_lowerInduced_h`, `ex5Lattice_relComplElem_h`,
  `ex5Lattice_i_join_irreducible`, `ex5Lattice_i_meet_irreducible`, `ex5Lattice_complElem_i`,
  `ex5Lattice_upperInduced_i`, `ex5Lattice_lowerInduced_i`, `ex5Lattice_relComplElem_i`,
  `ex5Lattice_one_not_mem_relComplElem_i`.
- Remark 4.6 (Figs. 6–7, lines 605–687): `Fig6Lattice`, `Fig7Lattice`,
  `remark46_fig6_sufficient`, `remark46_fig7_sufficient`,
  `ex1Lattice_distinct_compl_same_induced_b1`, `ex1Lattice_distinct_compl_same_induced_0g`,
  `ex1Lattice_no_fig6Sublattice`, `ex1Lattice_no_fig7Sublattice`.

## Formalization Notes

1. In Example 4.5 (line 535 of `arXiv:2409.12291`), $\mathbf L_2$ (Fig. 5) is called
   "relatively complemented". While $\mathbf L_2$ is complemented (`ex5Lattice_complemented`)
   and its modular upper interval $[e, 1]$ is relatively complemented
   (`ex5Lattice_Icc_e_one_isRelativelyComplemented`), $\mathbf L_2$ itself is not relatively
   complemented because $[0, i] = \{0, e, i\}$ is a three-element chain in which $e$ has no
   relative complement (`ex5Lattice_not_isRelativelyComplemented`).
2. In Remark 4.6 (line 606 of `arXiv:2409.12291`), the hypothesis is printed as $a < b < c$,
   whereas Figs. 6–7, lines 645 and 684 ("relative complement of $c$ in $[a, b]$"), and line 686
   ($x < z < y$) all use $a < c < b$. Both `remark46_fig6_sufficient` and
   `remark46_fig7_sufficient` formalize the intended order $a < c < b$.
3. In Remark 4.6 (line 686 of `arXiv:2409.12291`), the text states that for $x < z < y$ in the
   lattice of Example 2.2 (`Ex1Lattice`), any two distinct complements of $z$ induce two
   distinct elements of $\overline{z}_{xy}$ and $\widehat{z}_{xy}$. In fact, for
   $x = b < z = g < y = 1$, $g^+ = \{a, c\}$ with $a \ne c$, yet both $a$ and $c$ induce $d$
   (`ex1Lattice_distinct_compl_same_induced_b1`), and for $x = 0 < z = b < y = g$, both
   $f, h \in b^+$ induce $e$ (`ex1Lattice_distinct_compl_same_induced_0g`); however, `Ex1Lattice`
   indeed contains no sublattice isomorphic to Fig. 6 or Fig. 7 (`ex1Lattice_no_fig6Sublattice`,
   `ex1Lattice_no_fig7Sublattice`).
-/

public section

namespace Papers.arxiv_2409_12291

/-! ### 1. Non-Modular Complemented Lattice $\mathbf L_2$ (Example 4.5) -/

section Ex5Section

/-- The eleven-element non-modular lattice $\mathbf L_2$ from Fig. 5 of Example 4.5. -/
inductive Ex5Lattice : Type
  | zero | a | b | c | d | e | f | g | h | i | one
  deriving DecidableEq

namespace Ex5Lattice

instance : Fintype Ex5Lattice where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .one}
  complete x := by cases x <;> decide

/-- Boolean order predicate on `Ex5Lattice`. -/
def leBool : Ex5Lattice → Ex5Lattice → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .d | .a, .f => true
  | .b, .b | .b, .d | .b, .g => true
  | .c, .c | .c, .d | .c, .h => true
  | .d, .d => true
  | .e, .e | .e, .f | .e, .g | .e, .h | .e, .i => true
  | .f, .f | .g, .g | .h, .h | .i, .i => true
  | _, _ => false

/-- Join operation on `Ex5Lattice`. -/
def sup : Ex5Lattice → Ex5Lattice → Ex5Lattice
  | .zero, y => y
  | x, .zero => x
  | .one, _ => .one
  | _, .one => .one
  | .a, .a => .a
  | .a, .b | .b, .a | .a, .c | .c, .a | .a, .d | .d, .a => .d
  | .a, .e | .e, .a | .a, .f | .f, .a => .f
  | .b, .b => .b
  | .b, .c | .c, .b | .b, .d | .d, .b => .d
  | .b, .e | .e, .b | .b, .g | .g, .b => .g
  | .c, .c => .c
  | .c, .d | .d, .c => .d
  | .c, .e | .e, .c | .c, .h | .h, .c => .h
  | .d, .d => .d
  | .e, .e => .e
  | .e, .f | .f, .e | .f, .f => .f
  | .e, .g | .g, .e | .g, .g => .g
  | .e, .h | .h, .e | .h, .h => .h
  | .e, .i | .i, .e | .i, .i => .i
  | _, _ => .one

/-- Meet operation on `Ex5Lattice`. -/
def inf : Ex5Lattice → Ex5Lattice → Ex5Lattice
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .a | .a, .d | .d, .a | .a, .f | .f, .a | .d, .f | .f, .d => .a
  | .b, .b | .b, .d | .d, .b | .b, .g | .g, .b | .d, .g | .g, .d => .b
  | .c, .c | .c, .d | .d, .c | .c, .h | .h, .c | .d, .h | .h, .d => .c
  | .d, .d => .d
  | .e, .e | .e, .f | .f, .e | .e, .g | .g, .e | .e, .h | .h, .e | .e, .i | .i, .e => .e
  | .f, .g | .g, .f | .f, .h | .h, .f | .f, .i | .i, .f => .e
  | .g, .h | .h, .g | .g, .i | .i, .g | .h, .i | .i, .h => .e
  | .f, .f => .f
  | .g, .g => .g
  | .h, .h => .h
  | .i, .i => .i
  | _, _ => .zero

instance : PartialOrder Ex5Lattice where
  le x y := leBool x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (· ≤ · : Ex5Lattice → Ex5Lattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

instance : DecidableRel (· < · : Ex5Lattice → Ex5Lattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

instance : BoundedOrder Ex5Lattice where
  bot := .zero
  bot_le := by decide
  top := .one
  le_top := by decide

lemma sup_le_iff_aux :
    ∀ x y z : Ex5Lattice, leBool (sup x y) z = true ↔ leBool x z = true ∧ leBool y z = true := by
  decide

lemma le_inf_iff_aux :
    ∀ x y z : Ex5Lattice, leBool z (inf x y) = true ↔ leBool z x = true ∧ leBool z y = true := by
  decide

instance : Lattice Ex5Lattice where
  sup := sup
  le_sup_left x y := ((sup_le_iff_aux x y (sup x y)).mp (le_refl (sup x y))).1
  le_sup_right x y := ((sup_le_iff_aux x y (sup x y)).mp (le_refl (sup x y))).2
  sup_le x y z h₁ h₂ := (sup_le_iff_aux x y z).mpr ⟨h₁, h₂⟩
  inf := inf
  inf_le_left x y := ((le_inf_iff_aux x y (inf x y)).mp (le_refl (inf x y))).1
  inf_le_right x y := ((le_inf_iff_aux x y (inf x y)).mp (le_refl (inf x y))).2
  le_inf x y z h₁ h₂ := (le_inf_iff_aux y z x).mpr ⟨h₁, h₂⟩

end Ex5Lattice

private def ex4ToEx5 : Ex4Lattice → Ex5Lattice
  | (false, .bot) => .zero
  | (false, .atom 0) => .a
  | (false, .atom 1) => .b
  | (false, .atom _) => .c
  | (false, .top) => .d
  | (true, .bot) => .e
  | (true, .atom 0) => .f
  | (true, .atom 1) => .g
  | (true, .atom _) => .h
  | (true, .top) => .one

private def ex5ToEx4 : Ex5Lattice → Ex4Lattice
  | .zero => (false, .bot)
  | .a => (false, .atom 0)
  | .b => (false, .atom 1)
  | .c => (false, .atom 2)
  | .d => (false, .top)
  | .e => (true, .bot)
  | .f => (true, .atom 0)
  | .g => (true, .atom 1)
  | .h => (true, .atom 2)
  | .i => (true, .top)
  | .one => (true, .top)

private lemma ex4ToEx5_sup (x y : Ex4Lattice) : ex4ToEx5 (x ⊔ y) = ex4ToEx5 x ⊔ ex4ToEx5 y := by
  rcases x with ⟨_ | _, _ | i | _⟩ <;> rcases y with ⟨_ | _, _ | j | _⟩
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals try dsimp only
  all_goals first
    | decide
    | rw [Prod.mk_sup_mk, ModularM.atom_sup_atom_of_ne (by decide)]; decide
    | rw [Prod.mk_sup_mk, sup_idem (a := ModularM.atom _)]; decide

private lemma ex4ToEx5_inf (x y : Ex4Lattice) : ex4ToEx5 (x ⊓ y) = ex4ToEx5 x ⊓ ex4ToEx5 y := by
  rcases x with ⟨_ | _, _ | i | _⟩ <;> rcases y with ⟨_ | _, _ | j | _⟩
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals try dsimp only
  all_goals first
    | decide
    | rw [Prod.mk_inf_mk, ModularM.atom_inf_atom_of_ne (by decide)]; decide
    | rw [Prod.mk_inf_mk, inf_idem (a := ModularM.atom _)]; decide

/-- Embedding of $\mathbf L_1 = \mathbf 2 \times \mathbf M_3$ into $\mathbf L_2$ as a sublattice. -/
theorem ex4Lattice_embeds_ex5Lattice :
    ∃ K : Sublattice Ex5Lattice, Nonempty (K ≃o Ex4Lattice) := by
  refine exists_sublattice_orderIso_iff_exists_injective_latticeHom.mpr ?_
  have hleft : Function.LeftInverse ex5ToEx4 ex4ToEx5 := by
    rintro ⟨_ | _, _ | i | _⟩
    all_goals try fin_cases i
    all_goals rfl
  exact ⟨{ toFun := ex4ToEx5, map_sup' := ex4ToEx5_sup, map_inf' := ex4ToEx5_inf },
    hleft.injective⟩

/-- $\mathbf L_2$ (`Ex5Lattice`) is complemented. -/
theorem ex5Lattice_complemented : ComplementedLattice Ex5Lattice := by
  have hc : ∀ x : Ex5Lattice, ∃ y : Ex5Lattice, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤ := by
    intro x
    cases x
    exacts [⟨.one, by decide⟩, ⟨.g, by decide⟩, ⟨.f, by decide⟩, ⟨.f, by decide⟩,
      ⟨.e, by decide⟩, ⟨.d, by decide⟩, ⟨.b, by decide⟩, ⟨.a, by decide⟩,
      ⟨.a, by decide⟩, ⟨.a, by decide⟩, ⟨.zero, by decide⟩]
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hc x
  exact ⟨y, isCompl_iff.mpr ⟨disjoint_iff.mpr hy.1, codisjoint_iff.mpr hy.2⟩⟩

/-- $\mathbf L_2$ (`Ex5Lattice`) is not relatively complemented, since $[0, i] = \{0, e, i\}$ is a
three-element chain in which $e$ has no relative complement. -/
theorem ex5Lattice_not_isRelativelyComplemented : ¬ IsRelativelyComplemented Ex5Lattice := by
  intro hrc
  obtain ⟨w, hw, hsup, hinf⟩ := hrc .zero .i (by decide) .e ⟨by decide, by decide⟩
  have hall : ∀ u : Ex5Lattice,
      ¬ (Ex5Lattice.zero ≤ u ∧ u ≤ Ex5Lattice.i ∧ Ex5Lattice.e ⊔ u = Ex5Lattice.i ∧
        Ex5Lattice.e ⊓ u = Ex5Lattice.zero) := by decide
  exact hall w ⟨hw.1, hw.2, hsup, hinf⟩

/-- The upper interval $[e, 1]$ of $\mathbf L_2$ is relatively complemented. -/
theorem ex5Lattice_Icc_e_one_isRelativelyComplemented :
    IsRelativelyComplemented (Set.Icc Ex5Lattice.e Ex5Lattice.one) := by
  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy ⟨z, hz⟩ ⟨hxz, hzy⟩
  have hex : ∃ w : Ex5Lattice, Ex5Lattice.e ≤ w ∧ w ≤ Ex5Lattice.one ∧
      x ≤ w ∧ w ≤ y ∧ z ⊔ w = y ∧ z ⊓ w = x := by
    revert x y z
    decide
  obtain ⟨w, hew, hw1, hxw, hwy, hsup, hinf⟩ := hex
  exact ⟨⟨w, hew, hw1⟩, ⟨hxw, hwy⟩, Subtype.ext hsup, Subtype.ext hinf⟩

/-- $\mathbf L_2$ (`Ex5Lattice`) is not modular because $\{0, d, e, i, 1\}$ forms $\mathbf N_5$. -/
theorem ex5Lattice_not_isModularLattice : ¬ IsModularLattice Ex5Lattice :=
  not_isModularLattice_iff.mpr ⟨.i, .d, .e, by decide, by decide⟩

/-- The upper interval $[e, 1]$ of $\mathbf L_2$ is a modular lattice. -/
theorem ex5Lattice_Icc_e_one_isModularLattice :
    IsModularLattice (Set.Icc Ex5Lattice.e Ex5Lattice.one) := by
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
  revert x y z
  decide

/-- In Example 4.5, $h^+ = \{a, b\}$. -/
theorem ex5Lattice_complElem_h :
    complElem Ex5Lattice.h = {Ex5Lattice.a, Ex5Lattice.b} := by
  ext x
  rw [mem_complElem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- In Example 4.5, $\overline{h}_{e1} = \{f, g\}$. -/
theorem ex5Lattice_upperInduced_h :
    upperInduced Ex5Lattice.e Ex5Lattice.one Ex5Lattice.h = {Ex5Lattice.f, Ex5Lattice.g} := by
  ext x
  rw [mem_upperInduced_iff, ex5Lattice_complElem_h]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp]
  cases x <;> decide

/-- In Example 4.5, $\widehat{h}_{e1} = \{f, g\}$. -/
theorem ex5Lattice_lowerInduced_h :
    lowerInduced Ex5Lattice.e Ex5Lattice.one Ex5Lattice.h = {Ex5Lattice.f, Ex5Lattice.g} := by
  ext x
  rw [mem_lowerInduced_iff, ex5Lattice_complElem_h]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp]
  cases x <;> decide

/-- In Example 4.5, $h^{e1} = \{f, g, i\}$. -/
theorem ex5Lattice_relComplElem_h :
    relComplElem Ex5Lattice.e Ex5Lattice.one Ex5Lattice.h =
      {Ex5Lattice.f, Ex5Lattice.g, Ex5Lattice.i} := by
  ext x
  rw [mem_relComplElem_iff]
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- In Example 4.5, $i$ is join-irreducible in $\mathbf L_2$. -/
theorem ex5Lattice_i_join_irreducible :
    ∀ x y : Ex5Lattice, x ⊔ y = Ex5Lattice.i → x = Ex5Lattice.i ∨ y = Ex5Lattice.i := by
  decide

/-- In Example 4.5, $i$ is meet-irreducible in $\mathbf L_2$. -/
theorem ex5Lattice_i_meet_irreducible :
    ∀ x y : Ex5Lattice, x ⊓ y = Ex5Lattice.i → x = Ex5Lattice.i ∨ y = Ex5Lattice.i := by
  decide

/-- In Example 4.5, $i^+ = \{a, b, c, d\}$. -/
theorem ex5Lattice_complElem_i :
    complElem Ex5Lattice.i = {Ex5Lattice.a, Ex5Lattice.b, Ex5Lattice.c, Ex5Lattice.d} := by
  ext x
  rw [mem_complElem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- In Example 4.5, $\overline{i}_{e1} = \{f, g, h, 1\}$. -/
theorem ex5Lattice_upperInduced_i :
    upperInduced Ex5Lattice.e Ex5Lattice.one Ex5Lattice.i =
      {Ex5Lattice.f, Ex5Lattice.g, Ex5Lattice.h, Ex5Lattice.one} := by
  ext x
  rw [mem_upperInduced_iff, ex5Lattice_complElem_i]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp]
  cases x <;> decide

/-- In Example 4.5, $\widehat{i}_{e1} = \{f, g, h, 1\}$. -/
theorem ex5Lattice_lowerInduced_i :
    lowerInduced Ex5Lattice.e Ex5Lattice.one Ex5Lattice.i =
      {Ex5Lattice.f, Ex5Lattice.g, Ex5Lattice.h, Ex5Lattice.one} := by
  ext x
  rw [mem_lowerInduced_iff, ex5Lattice_complElem_i]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp]
  cases x <;> decide

/-- In Example 4.5, $i^{e1} = \{f, g, h\}$. -/
theorem ex5Lattice_relComplElem_i :
    relComplElem Ex5Lattice.e Ex5Lattice.one Ex5Lattice.i =
      {Ex5Lattice.f, Ex5Lattice.g, Ex5Lattice.h} := by
  ext x
  rw [mem_relComplElem_iff]
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- In Example 4.5, $1 \notin i^{e1}$. -/
theorem ex5Lattice_one_not_mem_relComplElem_i :
    Ex5Lattice.one ∉ relComplElem Ex5Lattice.e Ex5Lattice.one Ex5Lattice.i := by
  rw [ex5Lattice_relComplElem_i]
  decide

end Ex5Section

/-! ### 2. Sufficient Sublattice Conditions for Coinciding Induced Complements (Remark 4.6) -/

section Remark46

/-- The nine-element lattice depicted in Fig. 6 of Remark 4.6. -/
inductive Fig6Lattice : Type
  | zero | d | e | a | v | u | c | b | one
  deriving DecidableEq

namespace Fig6Lattice

instance : Fintype Fig6Lattice where
  elems := {.zero, .d, .e, .a, .v, .u, .c, .b, .one}
  complete x := by cases x <;> decide

/-- Boolean order predicate on `Fig6Lattice`. -/
def leBool : Fig6Lattice → Fig6Lattice → Bool
  | .zero, _ => true
  | _, .one => true
  | .d, .d | .d, .u => true
  | .e, .e | .e, .u => true
  | .a, .a | .a, .v | .a, .u | .a, .c | .a, .b => true
  | .v, .v | .v, .u | .v, .b => true
  | .u, .u => true
  | .c, .c | .c, .b => true
  | .b, .b => true
  | _, _ => false

/-- Join operation on `Fig6Lattice`. -/
def sup : Fig6Lattice → Fig6Lattice → Fig6Lattice
  | .zero, y => y
  | x, .zero => x
  | .one, _ => .one
  | _, .one => .one
  | .d, .d => .d
  | .d, .e | .e, .d | .d, .a | .a, .d | .d, .v | .v, .d | .d, .u | .u, .d => .u
  | .e, .e => .e
  | .e, .a | .a, .e | .e, .v | .v, .e | .e, .u | .u, .e => .u
  | .a, .a => .a
  | .a, .v | .v, .a | .v, .v => .v
  | .a, .u | .u, .a | .v, .u | .u, .v | .u, .u => .u
  | .a, .c | .c, .a => .c
  | .a, .b | .b, .a | .v, .c | .c, .v | .v, .b | .b, .v | .c, .b | .b, .c | .b, .b => .b
  | .c, .c => .c
  | _, _ => .one

/-- Meet operation on `Fig6Lattice`. -/
def inf : Fig6Lattice → Fig6Lattice → Fig6Lattice
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .d, .d | .d, .u | .u, .d => .d
  | .e, .e | .e, .u | .u, .e => .e
  | .a, .a | .a, .v | .v, .a | .a, .u | .u, .a | .a, .c | .c, .a | .a, .b | .b, .a => .a
  | .v, .c | .c, .v | .u, .c | .c, .u => .a
  | .v, .v | .v, .u | .u, .v | .v, .b | .b, .v | .u, .b | .b, .u => .v
  | .u, .u => .u
  | .c, .c | .c, .b | .b, .c => .c
  | .b, .b => .b
  | _, _ => .zero

instance : PartialOrder Fig6Lattice where
  le x y := leBool x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (· ≤ · : Fig6Lattice → Fig6Lattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

instance : DecidableRel (· < · : Fig6Lattice → Fig6Lattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

instance : BoundedOrder Fig6Lattice where
  bot := .zero
  bot_le := by decide
  top := .one
  le_top := by decide

lemma sup_le_iff_aux :
    ∀ x y z : Fig6Lattice, leBool (sup x y) z = true ↔ leBool x z = true ∧ leBool y z = true := by
  decide

lemma le_inf_iff_aux :
    ∀ x y z : Fig6Lattice, leBool z (inf x y) = true ↔ leBool z x = true ∧ leBool z y = true := by
  decide

instance : Lattice Fig6Lattice where
  sup := sup
  le_sup_left x y := ((sup_le_iff_aux x y (sup x y)).mp (le_refl (sup x y))).1
  le_sup_right x y := ((sup_le_iff_aux x y (sup x y)).mp (le_refl (sup x y))).2
  sup_le x y z h₁ h₂ := (sup_le_iff_aux x y z).mpr ⟨h₁, h₂⟩
  inf := inf
  inf_le_left x y := ((le_inf_iff_aux x y (inf x y)).mp (le_refl (inf x y))).1
  inf_le_right x y := ((le_inf_iff_aux x y (inf x y)).mp (le_refl (inf x y))).2
  le_inf x y z h₁ h₂ := (le_inf_iff_aux y z x).mpr ⟨h₁, h₂⟩

end Fig6Lattice

/-- The nine-element lattice depicted in Fig. 7 of Remark 4.6, which is the order dual of
`Fig6Lattice`. -/
abbrev Fig7Lattice := Fig6Latticeᵒᵈ

/-- Bottom element $0$ of `Fig7Lattice`. -/
def fig7_zero : Fig7Lattice := OrderDual.toDual Fig6Lattice.one

/-- Element $a$ of `Fig7Lattice`. -/
def fig7_a : Fig7Lattice := OrderDual.toDual Fig6Lattice.b

/-- Element $c$ of `Fig7Lattice`. -/
def fig7_c : Fig7Lattice := OrderDual.toDual Fig6Lattice.c

/-- Element $b$ of `Fig7Lattice`. -/
def fig7_b : Fig7Lattice := OrderDual.toDual Fig6Lattice.a

/-- Element $d$ of `Fig7Lattice`. -/
def fig7_d : Fig7Lattice := OrderDual.toDual Fig6Lattice.d

/-- Element $e$ of `Fig7Lattice`. -/
def fig7_e : Fig7Lattice := OrderDual.toDual Fig6Lattice.e

/-- Top element $1$ of `Fig7Lattice`. -/
def fig7_one : Fig7Lattice := OrderDual.toDual Fig6Lattice.zero

/-- **Remark 4.6 (Fig. 6 sufficient condition)**: If a bounded lattice $L$ contains a sublattice
$K$ order-isomorphic to `Fig6Lattice` mapping $0, 1, a, c, b, d, e$ to $\bot, \top, a, c, b, d, e$,
then $a < c < b$, $d \ne e$, $d, e \in c^+$, and $(d \vee a) \wedge b = (e \vee a) \wedge b \in
c^{ab}$. -/
theorem remark46_fig6_sufficient {L : Type*} [Lattice L] [BoundedOrder L]
    (K : Sublattice L) (iso : K ≃o Fig6Lattice)
    {a b c d e : L}
    (h0 : ∃ h : (⊥ : L) ∈ K, iso ⟨⊥, h⟩ = .zero)
    (h1 : ∃ h : (⊤ : L) ∈ K, iso ⟨⊤, h⟩ = .one)
    (ha : ∃ h : a ∈ K, iso ⟨a, h⟩ = .a)
    (hc : ∃ h : c ∈ K, iso ⟨c, h⟩ = .c)
    (hb : ∃ h : b ∈ K, iso ⟨b, h⟩ = .b)
    (hd : ∃ h : d ∈ K, iso ⟨d, h⟩ = .d)
    (he : ∃ h : e ∈ K, iso ⟨e, h⟩ = .e) :
    a < c ∧ c < b ∧ d ≠ e ∧ d ∈ complElem c ∧ e ∈ complElem c ∧
      (d ⊔ a) ⊓ b = (e ⊔ a) ⊓ b ∧ (d ⊔ a) ⊓ b ∈ relComplElem a b c := by
  have h_emb : ∀ {x : L} {y : Fig6Lattice},
      (∃ h : x ∈ K, iso ⟨x, h⟩ = y) → (iso.symm y : L) = x :=
    fun ⟨_, hy⟩ ↦ congr_arg Subtype.val (iso.symm_apply_eq.mpr hy.symm)
  have ⟨h_bot, h_top, h_a, h_c, h_b, h_d, h_e⟩ :=
    (⟨h_emb h0, h_emb h1, h_emb ha, h_emb hc, h_emb hb, h_emb hd, h_emb he⟩ :
      (iso.symm .zero : L) = ⊥ ∧ (iso.symm .one : L) = ⊤ ∧ (iso.symm .a : L) = a ∧
      (iso.symm .c : L) = c ∧ (iso.symm .b : L) = b ∧ (iso.symm .d : L) = d ∧
      (iso.symm .e : L) = e)
  have hmap_sup : ∀ x y : Fig6Lattice, ((iso.symm (x ⊔ y) : K) : L) =
      (iso.symm x : L) ⊔ (iso.symm y : L) := fun x y ↦ by
    rw [map_sup]; rfl
  have hmap_inf : ∀ x y : Fig6Lattice, ((iso.symm (x ⊓ y) : K) : L) =
      (iso.symm x : L) ⊓ (iso.symm y : L) := fun x y ↦ by
    rw [map_inf]; rfl
  have hmap_lt : ∀ {x y : Fig6Lattice}, x < y → (iso.symm x : L) < (iso.symm y : L) := by
    intro x y hxy
    exact Subtype.coe_lt_coe.mpr (iso.symm.lt_iff_lt.mpr hxy)
  have hmap_le : ∀ {x y : Fig6Lattice}, x ≤ y → (iso.symm x : L) ≤ (iso.symm y : L) := by
    intro x y hxy
    exact Subtype.coe_le_coe.mpr (iso.symm.le_iff_le.mpr hxy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h_a, ← h_c]; exact hmap_lt (by decide)
  · rw [← h_c, ← h_b]; exact hmap_lt (by decide)
  · intro hde
    have hde' : (iso.symm .d : K) = iso.symm .e := Subtype.ext (h_d.trans (hde.trans h_e.symm))
    exact absurd (iso.symm.injective hde') (by decide)
  · rw [mem_complElem_iff, ← h_c, ← h_d, ← h_top, ← h_bot, ← hmap_sup, ← hmap_inf]
    exact ⟨congr_arg (fun z ↦ (iso.symm z : L)) (by decide),
      congr_arg (fun z ↦ (iso.symm z : L)) (by decide)⟩
  · rw [mem_complElem_iff, ← h_c, ← h_e, ← h_top, ← h_bot, ← hmap_sup, ← hmap_inf]
    exact ⟨congr_arg (fun z ↦ (iso.symm z : L)) (by decide),
      congr_arg (fun z ↦ (iso.symm z : L)) (by decide)⟩
  · rw [← h_d, ← h_e, ← h_a, ← h_b, ← hmap_sup, ← hmap_inf, ← hmap_sup, ← hmap_inf]
    exact congr_arg (fun z ↦ (iso.symm z : L)) (by decide)
  · rw [mem_relComplElem_iff, Set.mem_Icc, ← h_d, ← h_a, ← h_b, ← h_c, ← hmap_sup, ← hmap_inf]
    have hval : (Fig6Lattice.d ⊔ Fig6Lattice.a) ⊓ Fig6Lattice.b = Fig6Lattice.v := by decide
    rw [hval]
    refine ⟨⟨hmap_le (by decide), hmap_le (by decide)⟩, ?_, ?_⟩
    · rw [← hmap_sup]
      exact congr_arg (fun z ↦ (iso.symm z : L)) (by decide)
    · rw [← hmap_inf]
      exact congr_arg (fun z ↦ (iso.symm z : L)) (by decide)

/-- **Remark 4.6 (Fig. 7 sufficient condition)**: If a bounded lattice $L$ contains a sublattice
$K$ order-isomorphic to `Fig7Lattice` mapping $0, 1, a, c, b, d, e$ to $\bot, \top, a, c, b, d, e$,
then $a < c < b$, $d \ne e$, $d, e \in c^+$, and $(d \wedge b) \vee a = (e \wedge b) \vee a \in
c^{ab}$. -/
theorem remark46_fig7_sufficient {L : Type*} [Lattice L] [BoundedOrder L]
    (K : Sublattice L) (iso : K ≃o Fig7Lattice)
    {a b c d e : L}
    (h0 : ∃ h : (⊥ : L) ∈ K, iso ⟨⊥, h⟩ = fig7_zero)
    (h1 : ∃ h : (⊤ : L) ∈ K, iso ⟨⊤, h⟩ = fig7_one)
    (ha : ∃ h : a ∈ K, iso ⟨a, h⟩ = fig7_a)
    (hc : ∃ h : c ∈ K, iso ⟨c, h⟩ = fig7_c)
    (hb : ∃ h : b ∈ K, iso ⟨b, h⟩ = fig7_b)
    (hd : ∃ h : d ∈ K, iso ⟨d, h⟩ = fig7_d)
    (he : ∃ h : e ∈ K, iso ⟨e, h⟩ = fig7_e) :
    a < c ∧ c < b ∧ d ≠ e ∧ d ∈ complElem c ∧ e ∈ complElem c ∧
      (d ⊓ b) ⊔ a = (e ⊓ b) ⊔ a ∧ (d ⊓ b) ⊔ a ∈ relComplElem a b c := by
  have h_emb : ∀ {x : L} {y : Fig7Lattice},
      (∃ h : x ∈ K, iso ⟨x, h⟩ = y) → (iso.symm y : L) = x :=
    fun ⟨_, hy⟩ ↦ congr_arg Subtype.val (iso.symm_apply_eq.mpr hy.symm)
  have ⟨h_bot, h_top, h_a, h_c, h_b, h_d, h_e⟩ :=
    (⟨h_emb h0, h_emb h1, h_emb ha, h_emb hc, h_emb hb, h_emb hd, h_emb he⟩ :
      (iso.symm fig7_zero : L) = ⊥ ∧ (iso.symm fig7_one : L) = ⊤ ∧ (iso.symm fig7_a : L) = a ∧
      (iso.symm fig7_c : L) = c ∧ (iso.symm fig7_b : L) = b ∧ (iso.symm fig7_d : L) = d ∧
      (iso.symm fig7_e : L) = e)
  have hmap_sup : ∀ x y : Fig7Lattice, ((iso.symm (x ⊔ y) : K) : L) =
      (iso.symm x : L) ⊔ (iso.symm y : L) := fun x y ↦ by
    rw [map_sup]; rfl
  have hmap_inf : ∀ x y : Fig7Lattice, ((iso.symm (x ⊓ y) : K) : L) =
      (iso.symm x : L) ⊓ (iso.symm y : L) := fun x y ↦ by
    rw [map_inf]; rfl
  have hmap_lt : ∀ {x y : Fig7Lattice}, x < y → (iso.symm x : L) < (iso.symm y : L) := by
    intro x y hxy
    exact Subtype.coe_lt_coe.mpr (iso.symm.lt_iff_lt.mpr hxy)
  have hmap_le : ∀ {x y : Fig7Lattice}, x ≤ y → (iso.symm x : L) ≤ (iso.symm y : L) := by
    intro x y hxy
    exact Subtype.coe_le_coe.mpr (iso.symm.le_iff_le.mpr hxy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h_a, ← h_c]; exact hmap_lt (by decide)
  · rw [← h_c, ← h_b]; exact hmap_lt (by decide)
  · intro hde
    have hde' : (iso.symm fig7_d : K) = iso.symm fig7_e :=
      Subtype.ext (h_d.trans (hde.trans h_e.symm))
    exact absurd (iso.symm.injective hde') (by decide)
  · rw [mem_complElem_iff, ← h_c, ← h_d, ← h_top, ← h_bot, ← hmap_sup, ← hmap_inf]
    exact ⟨congr_arg (fun z ↦ (iso.symm z : L)) (by decide),
      congr_arg (fun z ↦ (iso.symm z : L)) (by decide)⟩
  · rw [mem_complElem_iff, ← h_c, ← h_e, ← h_top, ← h_bot, ← hmap_sup, ← hmap_inf]
    exact ⟨congr_arg (fun z ↦ (iso.symm z : L)) (by decide),
      congr_arg (fun z ↦ (iso.symm z : L)) (by decide)⟩
  · rw [← h_d, ← h_e, ← h_a, ← h_b, ← hmap_inf, ← hmap_sup, ← hmap_inf, ← hmap_sup]
    exact congr_arg (fun z ↦ (iso.symm z : L)) (by decide)
  · rw [mem_relComplElem_iff, Set.mem_Icc, ← h_d, ← h_a, ← h_b, ← h_c, ← hmap_inf, ← hmap_sup]
    have hval : (fig7_d ⊓ fig7_b) ⊔ fig7_a = OrderDual.toDual Fig6Lattice.v := by decide
    rw [hval]
    refine ⟨⟨hmap_le (by decide), hmap_le (by decide)⟩, ?_, ?_⟩
    · rw [← hmap_sup]
      exact congr_arg (fun z ↦ (iso.symm z : L)) (by decide)
    · rw [← hmap_inf]
      exact congr_arg (fun z ↦ (iso.symm z : L)) (by decide)

private lemma ex1Lattice_no_diamond :
    ∀ x y z : Ex1Lattice,
      ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        x ⊓ y = y ⊓ z ∧ y ⊓ z = x ⊓ z ∧
        x ⊔ y = y ⊔ z ∧ y ⊔ z = x ⊔ z) := by
  decide

/-- In `Ex1Lattice` (Fig. 1), for $b < g < 1$, the two distinct complements $a \ne c$ of $g$
induce the same element $d$ in both $\overline{g}_{b1}$ and $\widehat{g}_{b1}$. -/
theorem ex1Lattice_distinct_compl_same_induced_b1 :
    ex1_b < ex1_g ∧ ex1_g < ex1_1 ∧ ex1_a ≠ ex1_c ∧
      ex1_a ∈ complElem ex1_g ∧ ex1_c ∈ complElem ex1_g ∧
      (ex1_a ⊔ ex1_b) ⊓ ex1_1 = (ex1_c ⊔ ex1_b) ⊓ ex1_1 ∧
      (ex1_a ⊓ ex1_1) ⊔ ex1_b = (ex1_c ⊓ ex1_1) ⊔ ex1_b := by
  have hbg : ex1_b < ex1_g := ex1_order_relations.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg1 : ex1_g < ex1_1 := ex1_order_relations.2.2.2.2.2.2.1
  refine ⟨hbg, hg1, by decide, ?_, ?_, by decide, by decide⟩
  · rw [ex1_complElem_g]; simp
  · rw [ex1_complElem_g]; simp

/-- In `Ex1Lattice` (Fig. 1), for $0 < b < g$, the two distinct complements $f \ne h$ of $b$
induce the same element $e$ in both $\overline{b}_{0g}$ and $\widehat{b}_{0g}$. -/
theorem ex1Lattice_distinct_compl_same_induced_0g :
    ex1_0 < ex1_b ∧ ex1_b < ex1_g ∧ ex1_f ≠ ex1_h ∧
      ex1_f ∈ complElem ex1_b ∧ ex1_h ∈ complElem ex1_b ∧
      (ex1_f ⊔ ex1_0) ⊓ ex1_g = (ex1_h ⊔ ex1_0) ⊓ ex1_g ∧
      (ex1_f ⊓ ex1_g) ⊔ ex1_0 = (ex1_h ⊓ ex1_g) ⊔ ex1_0 := by
  have h0b : ex1_0 < ex1_b := ex1_order_relations.1
  have hbg : ex1_b < ex1_g := ex1_order_relations.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨h0b, hbg, by decide, ?_, ?_, by decide, by decide⟩
  · rw [ex1_complElem_b]; simp
  · rw [ex1_complElem_b]; simp

/-- `Ex1Lattice` contains no sublattice order-isomorphic to `Fig6Lattice`. -/
theorem ex1Lattice_no_fig6Sublattice :
    ¬ ∃ K : Sublattice Ex1Lattice, Nonempty (K ≃o Fig6Lattice) := by
  rintro ⟨K, ⟨iso⟩⟩
  refine ex1Lattice_no_diamond (iso.symm .d : Ex1Lattice) (iso.symm .e : Ex1Lattice)
    (iso.symm .a : Ex1Lattice) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (iso.symm.injective (Subtype.ext h)) (by decide)
  · intro h
    exact absurd (iso.symm.injective (Subtype.ext h)) (by decide)
  · intro h
    exact absurd (iso.symm.injective (Subtype.ext h)) (by decide)
  · exact congr_arg Subtype.val ((map_inf iso.symm Fig6Lattice.d Fig6Lattice.e).symm.trans
      ((congr_arg iso.symm (by decide : Fig6Lattice.d ⊓ .e = .e ⊓ .a)).trans
        (map_inf iso.symm Fig6Lattice.e Fig6Lattice.a)))
  · exact congr_arg Subtype.val ((map_inf iso.symm Fig6Lattice.e Fig6Lattice.a).symm.trans
      ((congr_arg iso.symm (by decide : Fig6Lattice.e ⊓ .a = .d ⊓ .a)).trans
        (map_inf iso.symm Fig6Lattice.d Fig6Lattice.a)))
  · exact congr_arg Subtype.val ((map_sup iso.symm Fig6Lattice.d Fig6Lattice.e).symm.trans
      ((congr_arg iso.symm (by decide : Fig6Lattice.d ⊔ .e = .e ⊔ .a)).trans
        (map_sup iso.symm Fig6Lattice.e Fig6Lattice.a)))
  · exact congr_arg Subtype.val ((map_sup iso.symm Fig6Lattice.e Fig6Lattice.a).symm.trans
      ((congr_arg iso.symm (by decide : Fig6Lattice.e ⊔ .a = .d ⊔ .a)).trans
        (map_sup iso.symm Fig6Lattice.d Fig6Lattice.a)))

/-- `Ex1Lattice` contains no sublattice order-isomorphic to `Fig7Lattice`. -/
theorem ex1Lattice_no_fig7Sublattice :
    ¬ ∃ K : Sublattice Ex1Lattice, Nonempty (K ≃o Fig7Lattice) := by
  rintro ⟨K, ⟨iso⟩⟩
  refine ex1Lattice_no_diamond (iso.symm fig7_d : Ex1Lattice) (iso.symm fig7_e : Ex1Lattice)
    (iso.symm fig7_b : Ex1Lattice) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (iso.symm.injective (Subtype.ext h)) (by decide)
  · intro h
    exact absurd (iso.symm.injective (Subtype.ext h)) (by decide)
  · intro h
    exact absurd (iso.symm.injective (Subtype.ext h)) (by decide)
  · exact congr_arg Subtype.val ((map_inf iso.symm fig7_d fig7_e).symm.trans
      ((congr_arg iso.symm (by decide : fig7_d ⊓ fig7_e = fig7_e ⊓ fig7_b)).trans
        (map_inf iso.symm fig7_e fig7_b)))
  · exact congr_arg Subtype.val ((map_inf iso.symm fig7_e fig7_b).symm.trans
      ((congr_arg iso.symm (by decide : fig7_e ⊓ fig7_b = fig7_d ⊓ fig7_b)).trans
        (map_inf iso.symm fig7_d fig7_b)))
  · exact congr_arg Subtype.val ((map_sup iso.symm fig7_d fig7_e).symm.trans
      ((congr_arg iso.symm (by decide : fig7_d ⊔ fig7_e = fig7_e ⊔ fig7_b)).trans
        (map_sup iso.symm fig7_e fig7_b)))
  · exact congr_arg Subtype.val ((map_sup iso.symm fig7_e fig7_b).symm.trans
      ((congr_arg iso.symm (by decide : fig7_e ⊔ fig7_b = fig7_d ⊔ fig7_b)).trans
        (map_sup iso.symm fig7_d fig7_b)))

end Remark46

end Papers.arxiv_2409_12291
