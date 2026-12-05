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
# First Connective Implication in Pseudocomplemented and Stone Lattices (`arXiv:2401.05541`)

This module formalizes Section 3 of Ivan Chajda and Helmut Länger, *Implications in
pseudocomplemented and Stone lattices* (`arXiv:2401.05541`) under standard Lean axioms:

- **Basic identities for `pimp₁` ($x \rightarrow y := x^* \vee y$)**: double pseudocomplementation
  on the left (`pimp₁_compl_compl_left`), right self-absorption (`pimp₁_self_right`), weakening
  (`le_pimp₁_right`), and boundary evaluations (`pimp₁_bot`, `pimp₁_bot_left`, `pimp₁_top_left`,
  `pimp₁_top_right`).
- **Operation tables**: complete Cayley tables on `Fig1a`, `Fig1b`, `Fig1c` and on the
  five-element subconfiguration $\{0, a, a^*, a^{**}, 1\}$ (`pimp₁_remark_table`).
- **General, distributive, and Stone-lattice properties**: exchange law and dense-set closure
  (`pimp₁_properties`), distributive Modus Ponens (`pimp₁_distrib_properties`) with non-distributive
  pentagon counterexample (`lem1_ii_non_distrib_counterexample`), Stone-lattice quasi-commutativity
  and restricted adjointness (`pimp₁_stone_adjoint`), and the equational characterization of Stone
  lattices via four implication identities (`stoneLattice_iff_imp_identities`).

## Main declarations

- `Papers.arxiv_2401_05541.pimp₁_compl_compl_left`, `pimp₁_self_right`, `le_pimp₁_right`,
  `pimp₁_bot`: opening identities for `pimp₁`.
- `Papers.arxiv_2401_05541.Fig1a.pimp₁_table`, `Fig1b.pimp₁_table`, `Fig1c.pimp₁_table`,
  `Papers.arxiv_2401_05541.pimp₁_remark_table`: operation tables of `pimp₁`.
- `Papers.arxiv_2401_05541.pimp₁_properties` (`lem4_i`–`lem4_v`): general properties of `pimp₁`.
- `Papers.arxiv_2401_05541.pimp₁_distrib_properties` (`lem1_i`–`lem1_iii`),
  `lem1_ii_non_distrib_counterexample`, `lem1_ii_non_distrib_counterexample_exists`: distributive
  properties of `pimp₁` and pentagon counterexample without distributivity.
- `Papers.arxiv_2401_05541.pimp₁_stone_adjoint` (`prop1_i`–`prop1_ii`): Stone-lattice
  quasi-commutativity on regular elements and restricted adjointness for `pimp₁`.
- `Papers.arxiv_2401_05541.stoneLattice_iff_imp_identities`: equational characterization of
  Stone lattices via four implication identities.

## Source correspondence

Formalizes Section 3 of `main.tex` (`arXiv:2401.05541`):

- Section 3 opening identities: `pimp₁_compl_compl_left`, `pimp₁_self_right`, `le_pimp₁_right`,
  `pimp₁_bot`.
- Section 3 Example: `Fig1a.pimp₁_table`, `Fig1b.pimp₁_table`, `Fig1c.pimp₁_table`.
- Section 3 Remark: `pimp₁_remark_table`.
- `\label{lem4}`: `pimp₁_properties` (and `lem4_i`–`lem4_v`).
- `\label{lem1}`: `pimp₁_distrib_properties` (and `lem1_i`–`lem1_iii`).
- Section 3 non-distributive remark: `lem1_ii_non_distrib_counterexample`,
  `lem1_ii_non_distrib_counterexample_exists`.
- `\label{prop1}`: `pimp₁_stone_adjoint` (and `prop1_i`–`prop1_ii`).
- Section 3 unnumbered Theorem: `stoneLattice_iff_imp_identities`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05541

open PaperLib

/-! ### Section 3: First Connective Implication `pimp₁` -/

section Pimp1Basic

/-- Double pseudocomplementation on the left leaves `pimp₁` unchanged:
`pimp₁ xᶜᶜ y = pimp₁ x y`. -/
@[simp, grind =]
theorem pimp₁_compl_compl_left {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₁ xᶜᶜ y = pimp₁ x y := by
  rw [pimp₁_eq, pimp₁_eq, ComplPseudocomplementedLattice.compl_compl_compl]

/-- Right self-absorption of `pimp₁`: `pimp₁ x (pimp₁ x y) = pimp₁ x y`. -/
@[simp, grind =]
theorem pimp₁_self_right {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₁ x (pimp₁ x y) = pimp₁ x y := by
  rw [pimp₁_eq, pimp₁_eq, ← sup_assoc, sup_idem]

/-- Weakening inequality for `pimp₁`: `y ≤ pimp₁ x y`. -/
theorem le_pimp₁_right {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    y ≤ pimp₁ x y := by
  rw [pimp₁_eq]
  exact le_sup_right

/-- Evaluating `pimp₁ x ⊥` recovers the pseudocomplement `xᶜ`. -/
@[simp, grind =]
theorem pimp₁_bot {L : Type*} [ComplPseudocomplementedLattice L] (x : L) :
    pimp₁ x ⊥ = xᶜ := by
  rw [pimp₁_eq, sup_bot_eq]

/-- Evaluating `pimp₁ ⊥ x` in an upper-bounded pseudocomplemented lattice gives `⊤`. -/
@[simp, grind =]
theorem pimp₁_bot_left {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (x : L) :
    pimp₁ ⊥ x = ⊤ := by
  rw [pimp₁_eq, ComplPseudocomplementedLattice.compl_bot_eq_top, top_sup_eq]

/-- Evaluating `pimp₁ ⊤ x` in an upper-bounded pseudocomplemented lattice gives `x`. -/
@[simp, grind =]
theorem pimp₁_top_left {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (x : L) :
    pimp₁ ⊤ x = x := by
  rw [pimp₁_eq, ComplPseudocomplementedLattice.compl_top_eq_bot, bot_sup_eq]

/-- Evaluating `pimp₁ x ⊤` in an upper-bounded pseudocomplemented lattice gives `⊤`. -/
@[simp, grind =]
theorem pimp₁_top_right {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (x : L) :
    pimp₁ x ⊤ = ⊤ := by
  rw [pimp₁_eq, sup_top_eq]

end Pimp1Basic

/-! #### Operation Tables for `pimp₁` on Figure 1 and on `{⊥, a, aᶜ, aᶜᶜ, ⊤}` -/

section Pimp1Tables

/-- Complete `5 × 5` Cayley table of `pimp₁` on the non-distributive pentagon lattice `Fig1a`. -/
theorem Fig1a.pimp₁_table :
    (pimp₁ Fig1a.zero .zero = .one ∧ pimp₁ Fig1a.zero .a = .one ∧
      pimp₁ Fig1a.zero .b = .one ∧ pimp₁ Fig1a.zero .c = .one ∧
      pimp₁ Fig1a.zero .one = .one) ∧
    (pimp₁ Fig1a.a .zero = .b ∧ pimp₁ Fig1a.a .a = .one ∧
      pimp₁ Fig1a.a .b = .b ∧ pimp₁ Fig1a.a .c = .one ∧
      pimp₁ Fig1a.a .one = .one) ∧
    (pimp₁ Fig1a.b .zero = .c ∧ pimp₁ Fig1a.b .a = .c ∧
      pimp₁ Fig1a.b .b = .one ∧ pimp₁ Fig1a.b .c = .c ∧
      pimp₁ Fig1a.b .one = .one) ∧
    (pimp₁ Fig1a.c .zero = .b ∧ pimp₁ Fig1a.c .a = .one ∧
      pimp₁ Fig1a.c .b = .b ∧ pimp₁ Fig1a.c .c = .one ∧
      pimp₁ Fig1a.c .one = .one) ∧
    (pimp₁ Fig1a.one .zero = .zero ∧ pimp₁ Fig1a.one .a = .a ∧
      pimp₁ Fig1a.one .b = .b ∧ pimp₁ Fig1a.one .c = .c ∧
      pimp₁ Fig1a.one .one = .one) := by
  decide

/-- Complete `6 × 6` Cayley table of `pimp₁` on the six-element Stone lattice `Fig1b`. -/
theorem Fig1b.pimp₁_table :
    (pimp₁ Fig1b.zero .zero = .one ∧ pimp₁ Fig1b.zero .a = .one ∧
      pimp₁ Fig1b.zero .b = .one ∧ pimp₁ Fig1b.zero .c = .one ∧
      pimp₁ Fig1b.zero .d = .one ∧ pimp₁ Fig1b.zero .one = .one) ∧
    (pimp₁ Fig1b.a .zero = .d ∧ pimp₁ Fig1b.a .a = .one ∧
      pimp₁ Fig1b.a .b = .d ∧ pimp₁ Fig1b.a .c = .one ∧
      pimp₁ Fig1b.a .d = .d ∧ pimp₁ Fig1b.a .one = .one) ∧
    (pimp₁ Fig1b.b .zero = .a ∧ pimp₁ Fig1b.b .a = .a ∧
      pimp₁ Fig1b.b .b = .c ∧ pimp₁ Fig1b.b .c = .c ∧
      pimp₁ Fig1b.b .d = .one ∧ pimp₁ Fig1b.b .one = .one) ∧
    (pimp₁ Fig1b.c .zero = .zero ∧ pimp₁ Fig1b.c .a = .a ∧
      pimp₁ Fig1b.c .b = .b ∧ pimp₁ Fig1b.c .c = .c ∧
      pimp₁ Fig1b.c .d = .d ∧ pimp₁ Fig1b.c .one = .one) ∧
    (pimp₁ Fig1b.d .zero = .a ∧ pimp₁ Fig1b.d .a = .a ∧
      pimp₁ Fig1b.d .b = .c ∧ pimp₁ Fig1b.d .c = .c ∧
      pimp₁ Fig1b.d .d = .one ∧ pimp₁ Fig1b.d .one = .one) ∧
    (pimp₁ Fig1b.one .zero = .zero ∧ pimp₁ Fig1b.one .a = .a ∧
      pimp₁ Fig1b.one .b = .b ∧ pimp₁ Fig1b.one .c = .c ∧
      pimp₁ Fig1b.one .d = .d ∧ pimp₁ Fig1b.one .one = .one) := by
  decide

/-- Complete `5 × 5` Cayley table of `pimp₁` on the distributive non-Stone lattice `Fig1c`. -/
theorem Fig1c.pimp₁_table :
    (pimp₁ Fig1c.zero .zero = .one ∧ pimp₁ Fig1c.zero .a = .one ∧
      pimp₁ Fig1c.zero .b = .one ∧ pimp₁ Fig1c.zero .c = .one ∧
      pimp₁ Fig1c.zero .one = .one) ∧
    (pimp₁ Fig1c.a .zero = .b ∧ pimp₁ Fig1c.a .a = .c ∧
      pimp₁ Fig1c.a .b = .b ∧ pimp₁ Fig1c.a .c = .c ∧
      pimp₁ Fig1c.a .one = .one) ∧
    (pimp₁ Fig1c.b .zero = .a ∧ pimp₁ Fig1c.b .a = .a ∧
      pimp₁ Fig1c.b .b = .c ∧ pimp₁ Fig1c.b .c = .c ∧
      pimp₁ Fig1c.b .one = .one) ∧
    (pimp₁ Fig1c.c .zero = .zero ∧ pimp₁ Fig1c.c .a = .a ∧
      pimp₁ Fig1c.c .b = .b ∧ pimp₁ Fig1c.c .c = .c ∧
      pimp₁ Fig1c.c .one = .one) ∧
    (pimp₁ Fig1c.one .zero = .zero ∧ pimp₁ Fig1c.one .a = .a ∧
      pimp₁ Fig1c.one .b = .b ∧ pimp₁ Fig1c.one .c = .c ∧
      pimp₁ Fig1c.one .one = .one) := by
  decide

/-- Symbolic `5 × 5` operation table of `pimp₁` on `{⊥, a, aᶜ, aᶜᶜ, ⊤}` in any bounded
pseudocomplemented lattice `(L, ⊔, ⊓, ᶜ, ⊥, ⊤)`. -/
theorem pimp₁_remark_table {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (a : L) :
    (pimp₁ (⊥ : L) ⊥ = ⊤ ∧ pimp₁ ⊥ a = ⊤ ∧ pimp₁ ⊥ aᶜ = ⊤ ∧
      pimp₁ ⊥ aᶜᶜ = ⊤ ∧ pimp₁ (⊥ : L) ⊤ = ⊤) ∧
    (pimp₁ a ⊥ = aᶜ ∧ pimp₁ a a = a ⊔ aᶜ ∧ pimp₁ a aᶜ = aᶜ ∧
      pimp₁ a aᶜᶜ = aᶜ ⊔ aᶜᶜ ∧ pimp₁ a ⊤ = ⊤) ∧
    (pimp₁ aᶜ ⊥ = aᶜᶜ ∧ pimp₁ aᶜ a = aᶜᶜ ∧ pimp₁ aᶜ aᶜ = aᶜ ⊔ aᶜᶜ ∧
      pimp₁ aᶜ aᶜᶜ = aᶜᶜ ∧ pimp₁ aᶜ ⊤ = ⊤) ∧
    (pimp₁ aᶜᶜ ⊥ = aᶜ ∧ pimp₁ aᶜᶜ a = a ⊔ aᶜ ∧ pimp₁ aᶜᶜ aᶜ = aᶜ ∧
      pimp₁ aᶜᶜ aᶜᶜ = aᶜ ⊔ aᶜᶜ ∧ pimp₁ aᶜᶜ ⊤ = ⊤) ∧
    (pimp₁ (⊤ : L) ⊥ = ⊥ ∧ pimp₁ ⊤ a = a ∧ pimp₁ ⊤ aᶜ = aᶜ ∧
      pimp₁ ⊤ aᶜᶜ = aᶜᶜ ∧ pimp₁ (⊤ : L) ⊤ = ⊤) := by
  have haa : pimp₁ a a = a ⊔ aᶜ := by rw [pimp₁_eq, sup_comm]
  have haac : pimp₁ a aᶜ = aᶜ := by rw [pimp₁_eq, sup_idem]
  have haacc : pimp₁ a aᶜᶜ = aᶜ ⊔ aᶜᶜ := by rw [pimp₁_eq]
  have haca : pimp₁ aᶜ a = aᶜᶜ := by
    rw [pimp₁_eq, sup_of_le_left (ComplPseudocomplementedLattice.le_compl_compl a)]
  have hacac : pimp₁ aᶜ aᶜ = aᶜ ⊔ aᶜᶜ := by rw [pimp₁_eq, sup_comm]
  have hacacc : pimp₁ aᶜ aᶜᶜ = aᶜᶜ := by rw [pimp₁_eq, sup_idem]
  refine ⟨⟨pimp₁_bot_left ⊥, pimp₁_bot_left a, pimp₁_bot_left aᶜ,
      pimp₁_bot_left aᶜᶜ, pimp₁_bot_left ⊤⟩,
    ⟨pimp₁_bot a, haa, haac, haacc, pimp₁_top_right a⟩,
    ⟨pimp₁_bot aᶜ, haca, hacac, hacacc, pimp₁_top_right aᶜ⟩,
    ⟨?_, ?_, ?_, ?_, pimp₁_top_right aᶜᶜ⟩,
    ⟨pimp₁_top_left ⊥, pimp₁_top_left a, pimp₁_top_left aᶜ,
      pimp₁_top_left aᶜᶜ, pimp₁_top_left ⊤⟩⟩
  · rw [pimp₁_compl_compl_left, pimp₁_bot]
  · rw [pimp₁_compl_compl_left, haa]
  · rw [pimp₁_compl_compl_left, haac]
  · rw [pimp₁_compl_compl_left, haacc]

end Pimp1Tables

/-! #### General, Distributive, and Stone Properties of `pimp₁` -/

section Pimp1Properties

/-- If `a ≤ b`, then `pimp₁ a b` belongs to the dense subset `D(L)`. -/
theorem lem4_i {L : Type*} [ComplPseudocomplementedLattice L]
    {a b : L} (h : a ≤ b) :
    pimp₁ a b ∈ ComplPseudocomplementedLattice.denseElements L := by
  rw [ComplPseudocomplementedLattice.mem_denseElements, ComplPseudocomplementedLattice.isDense_iff,
    pimp₁_eq, ComplPseudocomplementedLattice.compl_sup_eq]
  exact le_bot_iff.mp
    ((inf_le_inf_right bᶜ (ComplPseudocomplementedLattice.compl_compl_mono h)).trans_eq
      (ComplPseudocomplementedLattice.compl_inf_eq_bot bᶜ))

/-- Join associativity/commutativity law for `pimp₁`:
`pimp₁ a b ⊔ c = pimp₁ a (b ⊔ c) = pimp₁ a c ⊔ b`. -/
theorem lem4_ii {L : Type*} [ComplPseudocomplementedLattice L] (a b c : L) :
    pimp₁ a b ⊔ c = pimp₁ a (b ⊔ c) ∧ pimp₁ a (b ⊔ c) = pimp₁ a c ⊔ b := by
  rw [pimp₁_eq, pimp₁_eq, pimp₁_eq, sup_assoc, sup_comm b c, ← sup_assoc]
  exact ⟨rfl, rfl⟩

/-- Exchange law for `pimp₁`:
`pimp₁ a (pimp₁ b c) = pimp₁ a c ⊔ pimp₁ b c = pimp₁ b (pimp₁ a c)`. -/
theorem lem4_iii {L : Type*} [ComplPseudocomplementedLattice L] (a b c : L) :
    pimp₁ a (pimp₁ b c) = pimp₁ a c ⊔ pimp₁ b c ∧
      pimp₁ a c ⊔ pimp₁ b c = pimp₁ b (pimp₁ a c) := by
  rw [pimp₁_eq, pimp₁_eq, pimp₁_eq, pimp₁_eq]
  have h1 : aᶜ ⊔ (bᶜ ⊔ c) = (aᶜ ⊔ c) ⊔ (bᶜ ⊔ c) := by
    calc aᶜ ⊔ (bᶜ ⊔ c) = aᶜ ⊔ (bᶜ ⊔ (c ⊔ c)) := by rw [sup_idem]
      _ = (aᶜ ⊔ c) ⊔ (bᶜ ⊔ c) := by
        rw [sup_left_comm bᶜ c c, ← sup_assoc aᶜ c (bᶜ ⊔ c), sup_assoc]
  have h2 : (aᶜ ⊔ c) ⊔ (bᶜ ⊔ c) = bᶜ ⊔ (aᶜ ⊔ c) := by
    calc (aᶜ ⊔ c) ⊔ (bᶜ ⊔ c) = (aᶜ ⊔ c) ⊔ (c ⊔ bᶜ) := by rw [sup_comm bᶜ c]
      _ = ((aᶜ ⊔ c) ⊔ c) ⊔ bᶜ := (sup_assoc (aᶜ ⊔ c) c bᶜ).symm
      _ = (aᶜ ⊔ (c ⊔ c)) ⊔ bᶜ := by rw [sup_assoc aᶜ c c]
      _ = (aᶜ ⊔ c) ⊔ bᶜ := by rw [sup_idem]
      _ = bᶜ ⊔ (aᶜ ⊔ c) := sup_comm (aᶜ ⊔ c) bᶜ
  exact ⟨h1, h2⟩

/-- For all `a, b : L`, `pimp₁ a (pimp₁ b a)` belongs to the dense subset `D(L)`. -/
theorem lem4_iv {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) :
    pimp₁ a (pimp₁ b a) ∈ ComplPseudocomplementedLattice.denseElements L :=
  lem4_i (le_pimp₁_right b a)

/-- Right monotonicity and left antitonicity of `pimp₁`:
`a ≤ b` implies `pimp₁ c a ≤ pimp₁ c b` and `pimp₁ b c ≤ pimp₁ a c`. -/
theorem lem4_v {L : Type*} [ComplPseudocomplementedLattice L]
    {a b : L} (h : a ≤ b) (c : L) :
    pimp₁ c a ≤ pimp₁ c b ∧ pimp₁ b c ≤ pimp₁ a c := by
  rw [pimp₁_eq, pimp₁_eq, pimp₁_eq, pimp₁_eq]
  exact ⟨sup_le_sup_left h cᶜ, sup_le_sup_right (ComplPseudocomplementedLattice.compl_anti h) c⟩

/-- Bundled elementary properties of `pimp₁` in any pseudocomplemented lattice. -/
theorem pimp₁_properties {L : Type*} [ComplPseudocomplementedLattice L] (a b c : L) :
    (a ≤ b → pimp₁ a b ∈ ComplPseudocomplementedLattice.denseElements L) ∧
    (pimp₁ a b ⊔ c = pimp₁ a (b ⊔ c) ∧ pimp₁ a (b ⊔ c) = pimp₁ a c ⊔ b) ∧
    (pimp₁ a (pimp₁ b c) = pimp₁ a c ⊔ pimp₁ b c ∧
      pimp₁ a c ⊔ pimp₁ b c = pimp₁ b (pimp₁ a c)) ∧
    (pimp₁ a (pimp₁ b a) ∈ ComplPseudocomplementedLattice.denseElements L) ∧
    (a ≤ b → pimp₁ c a ≤ pimp₁ c b ∧ pimp₁ b c ≤ pimp₁ a c) :=
  ⟨fun h ↦ lem4_i h, lem4_ii a b c, lem4_iii a b c, lem4_iv a b, fun h ↦ lem4_v h c⟩

/-- Modus Ponens inequality for `pimp₁` in a distributive pseudocomplemented lattice:
`a ⊓ pimp₁ a b ≤ b`. -/
theorem lem1_i {L : Type*} [ComplPseudocomplementedLattice L] [IsDistribLattice L]
    (a b : L) :
    a ⊓ pimp₁ a b ≤ b := by
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  rw [pimp₁_eq, @inf_sup_left L d, ComplPseudocomplementedLattice.inf_compl_eq_bot, bot_sup_eq]
  exact inf_le_right

/-- Half-adjointness of `pimp₁` in a distributive pseudocomplemented lattice:
`a ≤ pimp₁ b c` implies `a ⊓ b ≤ c`. -/
theorem lem1_ii {L : Type*} [ComplPseudocomplementedLattice L] [IsDistribLattice L]
    {a b c : L} (h : a ≤ pimp₁ b c) :
    a ⊓ b ≤ c := by
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  calc a ⊓ b ≤ pimp₁ b c ⊓ b := inf_le_inf_right b h
    _ = (bᶜ ⊔ c) ⊓ b := by rw [pimp₁_eq]
    _ = (bᶜ ⊓ b) ⊔ (c ⊓ b) := @inf_sup_right L d bᶜ c b
    _ = c ⊓ b := by rw [ComplPseudocomplementedLattice.compl_inf_eq_bot, bot_sup_eq]
    _ ≤ c := inf_le_left

/-- Order reflection from `⊤` for `pimp₁` in a distributive pseudocomplemented lattice:
`pimp₁ a b = ⊤` implies `a ≤ b`. -/
theorem lem1_iii {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsDistribLattice L]
    {a b : L} (h : pimp₁ a b = ⊤) :
    a ≤ b := by
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  rw [pimp₁_eq] at h
  calc a ≤ a ⊔ b := le_sup_left
    _ = (a ⊔ b) ⊓ ⊤ := (inf_top_eq (a ⊔ b)).symm
    _ = (a ⊔ b) ⊓ (aᶜ ⊔ b) := by rw [h]
    _ = (a ⊓ aᶜ) ⊔ b := (@sup_inf_right L d a aᶜ b).symm
    _ = b := by rw [ComplPseudocomplementedLattice.inf_compl_eq_bot, bot_sup_eq]

/-- Bundled distributive properties of `pimp₁`: Modus Ponens, meet-implication detachment, and
order reflection from `⊤`. -/
theorem pimp₁_distrib_properties {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsDistribLattice L] (a b c : L) :
    (a ⊓ pimp₁ a b ≤ b) ∧ (a ≤ pimp₁ b c → a ⊓ b ≤ c) ∧ (pimp₁ a b = ⊤ → a ≤ b) :=
  ⟨lem1_i a b, fun h ↦ lem1_ii h, fun h ↦ lem1_iii h⟩

/-- Concrete counterexample on `Fig1a` showing that `a ≤ pimp₁ b c → a ⊓ b ≤ c` fails without
distributivity: `Fig1a.c ≤ pimp₁ Fig1a.c Fig1a.a`, yet `¬ (Fig1a.c ⊓ Fig1a.c ≤ Fig1a.a)`. -/
theorem lem1_ii_non_distrib_counterexample :
    Fig1a.c ≤ pimp₁ Fig1a.c Fig1a.a ∧ ¬ (Fig1a.c ⊓ Fig1a.c ≤ Fig1a.a) := by
  decide

/-- Existential witness showing that meet-implication detachment `a ≤ pimp₁ b c → a ⊓ b ≤ c`
fails in general non-distributive bounded pseudocomplemented lattices. -/
theorem lem1_ii_non_distrib_counterexample_exists :
    ∃ (L : Type) (_ : ComplPseudocomplementedLattice L) (_ : OrderTop L),
      ¬ IsDistribLattice L ∧ ∃ a b c : L, a ≤ pimp₁ b c ∧ ¬ (a ⊓ b ≤ c) :=
  ⟨Fig1a, inferInstance, inferInstance, Fig1a.not_isDistribLattice,
    Fig1a.c, Fig1a.c, Fig1a.a, lem1_ii_non_distrib_counterexample⟩

/-- Quasi-commutativity of `pimp₁` on pseudocomplements in a Stone lattice:
`pimp₁ (pimp₁ aᶜ bᶜ) bᶜ = aᶜ ⊔ bᶜ = pimp₁ (pimp₁ bᶜ aᶜ) aᶜ`. -/
theorem prop1_i {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsStoneLattice L]
    (a b : L) :
    pimp₁ (pimp₁ aᶜ bᶜ) bᶜ = aᶜ ⊔ bᶜ ∧ aᶜ ⊔ bᶜ = pimp₁ (pimp₁ bᶜ aᶜ) aᶜ := by
  have h (x y : L) : pimp₁ (pimp₁ xᶜ yᶜ) yᶜ = xᶜ ⊔ yᶜ := by
    let d : DistribLattice L := IsDistribLattice.toDistribLattice
    rw [pimp₁_eq, pimp₁_eq, ComplPseudocomplementedLattice.compl_sup_eq,
      ComplPseudocomplementedLattice.compl_compl_compl,
      @sup_inf_right L d xᶜ yᶜᶜ yᶜ, sup_comm yᶜᶜ yᶜ,
      IsStoneLattice.compl_sup_compl_compl_eq_top, inf_top_eq]
  exact ⟨h a b, (sup_comm aᶜ bᶜ).trans (h b a).symm⟩

/-- Restricted adjointness between `⊓` and `pimp₁` on pseudocomplements in a Stone lattice:
`a ⊓ bᶜ ≤ c ↔ a ≤ pimp₁ bᶜ c`. -/
theorem prop1_ii {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsStoneLattice L]
    (a b c : L) :
    a ⊓ bᶜ ≤ c ↔ a ≤ pimp₁ bᶜ c := by
  refine ⟨fun h ↦ ?_, fun h ↦ lem1_ii h⟩
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  calc a ≤ bᶜᶜ ⊔ a := le_sup_right
    _ = (bᶜᶜ ⊔ a) ⊓ ⊤ := (inf_top_eq (bᶜᶜ ⊔ a)).symm
    _ = (bᶜᶜ ⊔ a) ⊓ (bᶜᶜ ⊔ bᶜ) := by
      rw [sup_comm bᶜᶜ bᶜ, IsStoneLattice.compl_sup_compl_compl_eq_top]
    _ = bᶜᶜ ⊔ (a ⊓ bᶜ) := (@sup_inf_left L d bᶜᶜ a bᶜ).symm
    _ ≤ bᶜᶜ ⊔ c := sup_le_sup_left h bᶜᶜ
    _ = pimp₁ bᶜ c := (pimp₁_eq bᶜ c).symm

/-- Bundled Stone-lattice properties of `pimp₁`: quasi-commutativity on pseudocomplements and
restricted adjointness with meet. -/
theorem pimp₁_stone_adjoint {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (a b c : L) :
    (pimp₁ (pimp₁ aᶜ bᶜ) bᶜ = aᶜ ⊔ bᶜ ∧ aᶜ ⊔ bᶜ = pimp₁ (pimp₁ bᶜ aᶜ) aᶜ) ∧
      (a ⊓ bᶜ ≤ c ↔ a ≤ pimp₁ bᶜ c) :=
  ⟨prop1_i a b, prop1_ii a b c⟩

private lemma stoneLattice_imp_identities_of_eq {L : Type*} [P : ComplPseudocomplementedLattice L]
    [IsStoneLattice L] {l : Lattice L} (b : @BoundedOrder L l.toLE)
    (imp : L → L → L) (hl : P.toLattice = l) (hb : P.toOrderBot ≍ b.toOrderBot)
    (hCompl : ∀ x : L, @Compl.compl L P.toCompl x = imp x (@Bot.bot L P.toOrderBot.toBot)) :
    (∀ x : L, @Min.min L l.toMin x (imp (@Bot.bot L b.toBot) (@Bot.bot L b.toBot)) = x) ∧
    (∀ x : L, @Min.min L l.toMin x (imp x (@Bot.bot L b.toBot)) = @Bot.bot L b.toBot) ∧
    (∀ x y : L, @Min.min L l.toMin x (imp (@Min.min L l.toMin x y) (@Bot.bot L b.toBot)) =
      @Min.min L l.toMin x (imp y (@Bot.bot L b.toBot))) ∧
    (∀ x : L, @Max.max L l.toMax (imp x (@Bot.bot L b.toBot))
      (imp (imp x (@Bot.bot L b.toBot)) (@Bot.bot L b.toBot)) = @Top.top L b.toTop) := by
  subst hl
  have hBotEq : P.toOrderBot = b.toOrderBot := eq_of_heq hb
  have hBotInst : P.toOrderBot.toBot = b.toOrderBot.toBot :=
    congrArg (@OrderBot.toBot L P.toLattice.toLE) hBotEq
  let dP : DistribLattice L :=
    { P.toLattice with le_sup_inf := @IsStoneLattice.le_sup_inf L P ‹_› }
  have hTop : (⊥ : L)ᶜ = @Top.top L b.toTop :=
    @top_unique L P.toLattice.toPartialOrder b.toOrderTop _
      (@ComplPseudocomplementedLattice.le_compl_bot L P (@Top.top L b.toTop))
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [← hBotInst, ← hCompl ⊥]
    exact inf_of_le_left (ComplPseudocomplementedLattice.le_compl_bot x)
  · rw [← hBotInst, ← hCompl x]
    exact ComplPseudocomplementedLattice.inf_compl_eq_bot x
  · rw [← hBotInst, ← hCompl (x ⊓ y), ← hCompl y, IsStoneLattice.compl_inf_eq,
      @inf_sup_left L dP x xᶜ yᶜ, ComplPseudocomplementedLattice.inf_compl_eq_bot, bot_sup_eq]
  · rw [← hBotInst, ← hCompl x, ← hCompl xᶜ, IsStoneLattice.compl_sup_compl_compl, hTop]

/-- Equational characterization of Stone lattices via a binary implication operation `imp`:
a bounded distributive lattice `(L, ⊔, ⊓, ⊥, ⊤)` admits a Stone lattice structure with
pseudocomplement `xᶜ = imp x ⊥` if and only if `imp` satisfies the four identities
`x ⊓ imp ⊥ ⊥ = x`, `x ⊓ imp x ⊥ = ⊥`, `x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥`, and
`imp x ⊥ ⊔ imp (imp x ⊥) ⊥ = ⊤`. -/
theorem stoneLattice_iff_imp_identities {L : Type*} [d : DistribLattice L] [b : BoundedOrder L]
    (imp : L → L → L) :
    (∃ P : ComplPseudocomplementedLattice L,
      P.toLattice = d.toLattice ∧
      P.toOrderBot ≍ b.toOrderBot ∧
      (∀ x : L, @Compl.compl L P.toCompl x = imp x ⊥) ∧
      @IsStoneLattice L P) ↔
    (∀ x : L, x ⊓ imp ⊥ ⊥ = x) ∧
    (∀ x : L, x ⊓ imp x ⊥ = ⊥) ∧
    (∀ x y : L, x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥) ∧
    (∀ x : L, imp x ⊥ ⊔ imp (imp x ⊥) ⊥ = ⊤) := by
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨ComplPseudocomplementedLattice.ofImp imp h1 h2 h3, rfl, HEq.rfl, fun _ ↦ rfl,
      IsStoneLattice.ofImp imp h1 h2 h3 h4⟩⟩
  rintro ⟨P, hLat, hBot, hCompl, hStone⟩
  exact @stoneLattice_imp_identities_of_eq L P hStone d.toLattice b imp hLat hBot hCompl

end Pimp1Properties

end Papers.arxiv_2401_05541
