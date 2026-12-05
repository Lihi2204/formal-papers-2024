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

public import Papers.arxiv_2401_05541.FirstImplication
public import PaperLib.Order.BooleanAlgebra.ImplicationAlgebra

/-!
# Second Connective Implication and Skeleton Algebra (`arXiv:2401.05541`)

This module formalizes Sections 4 and 6 of Ivan Chajda and Helmut Länger, *Implications in
pseudocomplemented and Stone lattices* (`arXiv:2401.05541`) under standard Lean axioms:

- **Second implication (`pimp₂`, $x \Rightarrow y := x^* \vee y^{**}$)**: fundamental identities
  including contraposition (`pimp₂_contraposition`), complete operation tables on `Fig1a`, `Fig1b`,
  `Fig1c` and on $\{0, a, a^*, a^{**}, 1\}$, general pseudocomplemented lattice properties
  (`pimp₂_properties`), non-distributive Stone-identity properties
  (`pimp₂_stone_identity_properties`), distributive properties (`pimp₂_distrib_properties`), and
  the Stone-lattice properties (`pimp₂_stone_properties`).
- **Comparison with Abbott's implication algebras**: boundary identities at $\top$
  (`pimp₂_top_right`, `pimp₂_top_left`, `pimp₂_concluding_remark`) and the homomorphism from
  $(L, \Rightarrow)$ to Abbott's implication algebra on the Glivenko–Frink Boolean skeleton
  (`skeletonImplicationAlgebra`, `toSkeleton_pimp₂`).

## Main declarations

- `Papers.arxiv_2401_05541.pimp₂_eq_pimp₁_compl_compl`, `pimp₂_compl_right`,
  `pimp₂_compl_compl_invariance`, `pimp₁_le_pimp₂`, `pimp₂_contraposition`, `pimp₂_bot`: opening
  identities and contraposition law for `pimp₂`.
- `Papers.arxiv_2401_05541.Fig1a.pimp₂_table`, `Fig1b.pimp₂_table`, `Fig1c.pimp₂_table`,
  `Papers.arxiv_2401_05541.pimp₂_remark_table`: operation tables of `pimp₂`.
- `Papers.arxiv_2401_05541.pimp₂_properties` (`lem9_i`–`lem9_iv`): general properties of `pimp₂`.
- `Papers.arxiv_2401_05541.pimp₂_stone_identity_properties` (`lem2_i`, `lem2_ii`,
  `lem2_i_prime`): properties of `pimp₂` under the Stone identity without distributivity.
- `Papers.arxiv_2401_05541.pimp₂_distrib_properties` (`lem8_i`–`lem8_iii`): distributive
  properties of `pimp₂`.
- `Papers.arxiv_2401_05541.pimp₂_stone_properties` (`th1_i`–`th1_vi`): Stone-lattice properties
  of `pimp₂` including quasi-commutativity, restricted adjointness, and exchange.
- `Papers.arxiv_2401_05541.pimp₂_top_right`, `pimp₂_top_left`, `pimp₂_concluding_remark`,
  `skeletonImplicationAlgebra`, `toSkeleton_pimp₂`: top boundary laws and bridge to Abbott's
  implication algebras on the Glivenko–Frink skeleton.

## Source correspondence

Formalizes Sections 4 and 6 of `main.tex` (`arXiv:2401.05541`):

- Section 4 opening identities: `pimp₂_eq_pimp₁_compl_compl`, `pimp₂_compl_right`,
  `pimp₂_compl_compl_invariance`, `pimp₁_le_pimp₂`, `pimp₂_contraposition`, `pimp₂_bot`.
- Section 4 Example: `Fig1a.pimp₂_table`, `Fig1b.pimp₂_table`, `Fig1c.pimp₂_table`.
- Section 4 Remark: `pimp₂_remark_table`.
- `\label{lem9}`: `pimp₂_properties` (and `lem9_i`–`lem9_iv`).
- `\label{lem2}`: `pimp₂_stone_identity_properties` (and `lem2_i`, `lem2_ii`, `lem2_i_prime`).
- `\label{lem8}`: `pimp₂_distrib_properties` (and `lem8_i`–`lem8_iii`).
- `\label{th1}`: `pimp₂_stone_properties` (and `th1_i`–`th1_vi`).
- Section 6 Concluding remark: `pimp₂_top_right`, `pimp₂_top_left`, `pimp₂_concluding_remark`,
  `skeletonImplicationAlgebra`, `toSkeleton_pimp₂`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05541

open PaperLib

/-! ### Section 4: Second Connective Implication `pimp₂` -/

section Pimp2Basic

/-- Relationship between the two implications: `pimp₂ x y = pimp₁ x yᶜᶜ`. -/
theorem pimp₂_eq_pimp₁_compl_compl {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₂ x y = pimp₁ x yᶜᶜ := rfl

/-- On pseudocomplemented right arguments, `pimp₂` coincides with `pimp₁`:
`pimp₂ x yᶜ = pimp₁ x yᶜ`. -/
@[simp, grind =]
theorem pimp₂_compl_right {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₂ x yᶜ = pimp₁ x yᶜ := by
  rw [pimp₂_eq, pimp₁_eq, ComplPseudocomplementedLattice.compl_compl_compl]

/-- Double-pseudocomplement invariance of `pimp₂` in both arguments:
`pimp₂ x y = pimp₂ xᶜᶜ y = pimp₂ x yᶜᶜ = pimp₂ xᶜᶜ yᶜᶜ`. -/
theorem pimp₂_compl_compl_invariance {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₂ x y = pimp₂ xᶜᶜ y ∧ pimp₂ x y = pimp₂ x yᶜᶜ ∧ pimp₂ x y = pimp₂ xᶜᶜ yᶜᶜ := by
  rw [pimp₂_eq, pimp₂_eq, pimp₂_eq, pimp₂_eq,
    ComplPseudocomplementedLattice.compl_compl_compl x,
    ComplPseudocomplementedLattice.compl_compl_compl yᶜ]
  exact ⟨rfl, rfl, rfl⟩

/-- Pointwise comparison between the two implications: `pimp₁ x y ≤ pimp₂ x y`. -/
theorem pimp₁_le_pimp₂ {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₁ x y ≤ pimp₂ x y := by
  rw [pimp₁_eq, pimp₂_eq]
  exact sup_le_sup_left (ComplPseudocomplementedLattice.le_compl_compl y) xᶜ

/-- Contraposition law for `pimp₂`:
`pimp₂ x y = pimp₂ yᶜ xᶜ = pimp₁ yᶜ xᶜ`. -/
theorem pimp₂_contraposition {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₂ x y = pimp₂ yᶜ xᶜ ∧ pimp₂ yᶜ xᶜ = pimp₁ yᶜ xᶜ := by
  rw [pimp₂_eq, pimp₂_eq, pimp₁_eq, ComplPseudocomplementedLattice.compl_compl_compl, sup_comm]
  exact ⟨rfl, rfl⟩

/-- Evaluating `pimp₂ x ⊥` recovers the pseudocomplement `xᶜ`. -/
@[simp, grind =]
theorem pimp₂_bot {L : Type*} [ComplPseudocomplementedLattice L] (x : L) :
    pimp₂ x ⊥ = xᶜ := by
  rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_compl_bot, sup_bot_eq]

/-- Evaluating `pimp₂ ⊥ x` in an upper-bounded pseudocomplemented lattice gives `⊤`. -/
@[simp, grind =]
theorem pimp₂_bot_left {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (x : L) :
    pimp₂ ⊥ x = ⊤ := by
  rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_bot_eq_top, top_sup_eq]

end Pimp2Basic

/-! #### Operation Tables for `pimp₂` on Figure 1 and on `{⊥, a, aᶜ, aᶜᶜ, ⊤}` -/

section Pimp2Tables

/-- Complete `5 × 5` Cayley table of `pimp₂` on the non-distributive pentagon lattice `Fig1a`. -/
theorem Fig1a.pimp₂_table :
    (pimp₂ Fig1a.zero .zero = .one ∧ pimp₂ Fig1a.zero .a = .one ∧
      pimp₂ Fig1a.zero .b = .one ∧ pimp₂ Fig1a.zero .c = .one ∧
      pimp₂ Fig1a.zero .one = .one) ∧
    (pimp₂ Fig1a.a .zero = .b ∧ pimp₂ Fig1a.a .a = .one ∧
      pimp₂ Fig1a.a .b = .b ∧ pimp₂ Fig1a.a .c = .one ∧
      pimp₂ Fig1a.a .one = .one) ∧
    (pimp₂ Fig1a.b .zero = .c ∧ pimp₂ Fig1a.b .a = .c ∧
      pimp₂ Fig1a.b .b = .one ∧ pimp₂ Fig1a.b .c = .c ∧
      pimp₂ Fig1a.b .one = .one) ∧
    (pimp₂ Fig1a.c .zero = .b ∧ pimp₂ Fig1a.c .a = .one ∧
      pimp₂ Fig1a.c .b = .b ∧ pimp₂ Fig1a.c .c = .one ∧
      pimp₂ Fig1a.c .one = .one) ∧
    (pimp₂ Fig1a.one .zero = .zero ∧ pimp₂ Fig1a.one .a = .c ∧
      pimp₂ Fig1a.one .b = .b ∧ pimp₂ Fig1a.one .c = .c ∧
      pimp₂ Fig1a.one .one = .one) := by
  decide

/-- Complete `6 × 6` Cayley table of `pimp₂` on the six-element Stone lattice `Fig1b`. -/
theorem Fig1b.pimp₂_table :
    (pimp₂ Fig1b.zero .zero = .one ∧ pimp₂ Fig1b.zero .a = .one ∧
      pimp₂ Fig1b.zero .b = .one ∧ pimp₂ Fig1b.zero .c = .one ∧
      pimp₂ Fig1b.zero .d = .one ∧ pimp₂ Fig1b.zero .one = .one) ∧
    (pimp₂ Fig1b.a .zero = .d ∧ pimp₂ Fig1b.a .a = .one ∧
      pimp₂ Fig1b.a .b = .d ∧ pimp₂ Fig1b.a .c = .one ∧
      pimp₂ Fig1b.a .d = .d ∧ pimp₂ Fig1b.a .one = .one) ∧
    (pimp₂ Fig1b.b .zero = .a ∧ pimp₂ Fig1b.b .a = .a ∧
      pimp₂ Fig1b.b .b = .one ∧ pimp₂ Fig1b.b .c = .one ∧
      pimp₂ Fig1b.b .d = .one ∧ pimp₂ Fig1b.b .one = .one) ∧
    (pimp₂ Fig1b.c .zero = .zero ∧ pimp₂ Fig1b.c .a = .a ∧
      pimp₂ Fig1b.c .b = .d ∧ pimp₂ Fig1b.c .c = .one ∧
      pimp₂ Fig1b.c .d = .d ∧ pimp₂ Fig1b.c .one = .one) ∧
    (pimp₂ Fig1b.d .zero = .a ∧ pimp₂ Fig1b.d .a = .a ∧
      pimp₂ Fig1b.d .b = .one ∧ pimp₂ Fig1b.d .c = .one ∧
      pimp₂ Fig1b.d .d = .one ∧ pimp₂ Fig1b.d .one = .one) ∧
    (pimp₂ Fig1b.one .zero = .zero ∧ pimp₂ Fig1b.one .a = .a ∧
      pimp₂ Fig1b.one .b = .d ∧ pimp₂ Fig1b.one .c = .one ∧
      pimp₂ Fig1b.one .d = .d ∧ pimp₂ Fig1b.one .one = .one) := by
  decide

/-- Complete `5 × 5` Cayley table of `pimp₂` on the distributive non-Stone lattice `Fig1c`. -/
theorem Fig1c.pimp₂_table :
    (pimp₂ Fig1c.zero .zero = .one ∧ pimp₂ Fig1c.zero .a = .one ∧
      pimp₂ Fig1c.zero .b = .one ∧ pimp₂ Fig1c.zero .c = .one ∧
      pimp₂ Fig1c.zero .one = .one) ∧
    (pimp₂ Fig1c.a .zero = .b ∧ pimp₂ Fig1c.a .a = .c ∧
      pimp₂ Fig1c.a .b = .b ∧ pimp₂ Fig1c.a .c = .one ∧
      pimp₂ Fig1c.a .one = .one) ∧
    (pimp₂ Fig1c.b .zero = .a ∧ pimp₂ Fig1c.b .a = .a ∧
      pimp₂ Fig1c.b .b = .c ∧ pimp₂ Fig1c.b .c = .one ∧
      pimp₂ Fig1c.b .one = .one) ∧
    (pimp₂ Fig1c.c .zero = .zero ∧ pimp₂ Fig1c.c .a = .a ∧
      pimp₂ Fig1c.c .b = .b ∧ pimp₂ Fig1c.c .c = .one ∧
      pimp₂ Fig1c.c .one = .one) ∧
    (pimp₂ Fig1c.one .zero = .zero ∧ pimp₂ Fig1c.one .a = .a ∧
      pimp₂ Fig1c.one .b = .b ∧ pimp₂ Fig1c.one .c = .one ∧
      pimp₂ Fig1c.one .one = .one) := by
  decide

/-- Symbolic `5 × 5` operation table of `pimp₂` on `{⊥, a, aᶜ, aᶜᶜ, ⊤}` in any bounded
pseudocomplemented lattice `(L, ⊔, ⊓, ᶜ, ⊥, ⊤)`. -/
theorem pimp₂_remark_table {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (a : L) :
    (pimp₂ (⊥ : L) ⊥ = ⊤ ∧ pimp₂ ⊥ a = ⊤ ∧ pimp₂ ⊥ aᶜ = ⊤ ∧
      pimp₂ ⊥ aᶜᶜ = ⊤ ∧ pimp₂ (⊥ : L) ⊤ = ⊤) ∧
    (pimp₂ a ⊥ = aᶜ ∧ pimp₂ a a = aᶜ ⊔ aᶜᶜ ∧ pimp₂ a aᶜ = aᶜ ∧
      pimp₂ a aᶜᶜ = aᶜ ⊔ aᶜᶜ ∧ pimp₂ a ⊤ = ⊤) ∧
    (pimp₂ aᶜ ⊥ = aᶜᶜ ∧ pimp₂ aᶜ a = aᶜᶜ ∧ pimp₂ aᶜ aᶜ = aᶜ ⊔ aᶜᶜ ∧
      pimp₂ aᶜ aᶜᶜ = aᶜᶜ ∧ pimp₂ aᶜ ⊤ = ⊤) ∧
    (pimp₂ aᶜᶜ ⊥ = aᶜ ∧ pimp₂ aᶜᶜ a = aᶜ ⊔ aᶜᶜ ∧ pimp₂ aᶜᶜ aᶜ = aᶜ ∧
      pimp₂ aᶜᶜ aᶜᶜ = aᶜ ⊔ aᶜᶜ ∧ pimp₂ aᶜᶜ ⊤ = ⊤) ∧
    (pimp₂ (⊤ : L) ⊥ = ⊥ ∧ pimp₂ ⊤ a = aᶜᶜ ∧ pimp₂ ⊤ aᶜ = aᶜ ∧
      pimp₂ ⊤ aᶜᶜ = aᶜᶜ ∧ pimp₂ (⊤ : L) ⊤ = ⊤) := by
  obtain ⟨_, h1a, h1ac, _, h1top⟩ := pimp₁_remark_table a
  have haa : pimp₂ a a = aᶜ ⊔ aᶜᶜ := by rw [pimp₂_eq]
  have haac : pimp₂ a aᶜ = aᶜ := by rw [pimp₂_compl_right, h1a.2.2.1]
  have haacc : pimp₂ a aᶜᶜ = aᶜ ⊔ aᶜᶜ := by rw [pimp₂_compl_right, h1a.2.2.2.1]
  have hatop : pimp₂ a ⊤ = ⊤ := by
    rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot,
      ComplPseudocomplementedLattice.compl_bot_eq_top, sup_top_eq]
  have haca : pimp₂ aᶜ a = aᶜᶜ := by rw [pimp₂_eq_pimp₁_compl_compl, h1ac.2.2.2.1]
  have hacac : pimp₂ aᶜ aᶜ = aᶜ ⊔ aᶜᶜ := by rw [pimp₂_compl_right, h1ac.2.2.1]
  have hacacc : pimp₂ aᶜ aᶜᶜ = aᶜᶜ := by rw [pimp₂_compl_right, h1ac.2.2.2.1]
  have hactop : pimp₂ aᶜ ⊤ = ⊤ := by
    rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot,
      ComplPseudocomplementedLattice.compl_bot_eq_top, sup_top_eq]
  have hacctop : pimp₂ aᶜᶜ ⊤ = ⊤ := by
    rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot,
      ComplPseudocomplementedLattice.compl_bot_eq_top, sup_top_eq]
  have htoptop : pimp₂ (⊤ : L) ⊤ = ⊤ := by
    rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot,
      ComplPseudocomplementedLattice.compl_bot_eq_top, sup_top_eq]
  have htopbot : pimp₂ (⊤ : L) ⊥ = ⊥ := by
    rw [pimp₂_bot, ComplPseudocomplementedLattice.compl_top_eq_bot]
  refine ⟨⟨pimp₂_bot_left ⊥, pimp₂_bot_left a, pimp₂_bot_left aᶜ,
      pimp₂_bot_left aᶜᶜ, pimp₂_bot_left ⊤⟩,
    ⟨pimp₂_bot a, haa, haac, haacc, hatop⟩,
    ⟨pimp₂_bot aᶜ, haca, hacac, hacacc, hactop⟩,
    ⟨?_, ?_, ?_, ?_, hacctop⟩,
    ⟨htopbot, ?_, ?_, ?_, htoptop⟩⟩
  · rw [← (pimp₂_compl_compl_invariance a ⊥).1, pimp₂_bot]
  · rw [← (pimp₂_compl_compl_invariance a a).1, haa]
  · rw [← (pimp₂_compl_compl_invariance a aᶜ).1, haac]
  · rw [← (pimp₂_compl_compl_invariance a aᶜᶜ).1, haacc]
  · rw [pimp₂_eq_pimp₁_compl_compl, h1top.2.2.2.1]
  · rw [pimp₂_compl_right, h1top.2.2.1]
  · rw [pimp₂_compl_right, h1top.2.2.2.1]

end Pimp2Tables

/-! #### General, Stone-Identity, Distributive, and Stone-Lattice Properties of `pimp₂` -/

section Pimp2Properties

/-- Weakening inequality for `pimp₂` on the right:
`pimp₂ a b ≤ pimp₂ a (pimp₂ a b)`. -/
theorem lem9_i {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) :
    pimp₂ a b ≤ pimp₂ a (pimp₂ a b) := by
  calc pimp₂ a b = pimp₁ a (pimp₂ a b) := (pimp₁_self_right a bᶜᶜ).symm
    _ ≤ pimp₂ a (pimp₂ a b) := pimp₁_le_pimp₂ a (pimp₂ a b)

/-- Right monotonicity and left antitonicity of `pimp₂`:
`a ≤ b` implies `pimp₂ c a ≤ pimp₂ c b` and `pimp₂ b c ≤ pimp₂ a c`. -/
theorem lem9_ii {L : Type*} [ComplPseudocomplementedLattice L]
    {a b : L} (h : a ≤ b) (c : L) :
    pimp₂ c a ≤ pimp₂ c b ∧ pimp₂ b c ≤ pimp₂ a c := by
  rw [pimp₂_eq_pimp₁_compl_compl, pimp₂_eq_pimp₁_compl_compl,
    pimp₂_eq_pimp₁_compl_compl, pimp₂_eq_pimp₁_compl_compl]
  exact ⟨(lem4_v (ComplPseudocomplementedLattice.compl_compl_mono h) c).1, (lem4_v h cᶜᶜ).2⟩

/-- If `a ≤ b`, then `pimp₂ a b` belongs to the dense subset `D(L)`. -/
theorem lem9_iii {L : Type*} [ComplPseudocomplementedLattice L]
    {a b : L} (h : a ≤ b) :
    pimp₂ a b ∈ ComplPseudocomplementedLattice.denseElements L := by
  rw [pimp₂_eq_pimp₁_compl_compl]
  exact lem4_i (h.trans (ComplPseudocomplementedLattice.le_compl_compl b))

/-- Weak contraction identity for `pimp₂` in any pseudocomplemented lattice:
`pimp₂ (pimp₂ a b) a = aᶜᶜ`. -/
@[simp, grind =]
theorem lem9_iv {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) :
    pimp₂ (pimp₂ a b) a = aᶜᶜ := by
  rw [pimp₂_eq, pimp₂_eq, ComplPseudocomplementedLattice.compl_sup_eq, sup_comm, sup_inf_self]

/-- Bundled elementary properties of `pimp₂` in any pseudocomplemented lattice. -/
theorem pimp₂_properties {L : Type*} [ComplPseudocomplementedLattice L] (a b c : L) :
    (pimp₂ a b ≤ pimp₂ a (pimp₂ a b)) ∧
    (a ≤ b → pimp₂ c a ≤ pimp₂ c b ∧ pimp₂ b c ≤ pimp₂ a c) ∧
    (a ≤ b → pimp₂ a b ∈ ComplPseudocomplementedLattice.denseElements L) ∧
    (pimp₂ (pimp₂ a b) a = aᶜᶜ) :=
  ⟨lem9_i a b, fun h ↦ lem9_ii h c, fun h ↦ lem9_iii h, lem9_iv a b⟩

/-- In any bounded pseudocomplemented lattice satisfying the Stone identity `xᶜ ⊔ xᶜᶜ = ⊤`
(without assuming distributivity), `a ≤ bᶜᶜ` implies `pimp₂ a b = ⊤`. -/
theorem lem2_i {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) {a b : L} (h : a ≤ bᶜᶜ) :
    pimp₂ a b = ⊤ := by
  have hac : bᶜ ≤ aᶜ := by
    simpa only [ComplPseudocomplementedLattice.compl_compl_compl] using
      ComplPseudocomplementedLattice.compl_anti h
  exact top_unique <| calc
    ⊤ = bᶜ ⊔ bᶜᶜ := (hStone b).symm
    _ ≤ aᶜ ⊔ bᶜᶜ := sup_le_sup_right hac bᶜᶜ
    _ = pimp₂ a b := (pimp₂_eq a b).symm

/-- In any bounded pseudocomplemented lattice satisfying the Stone identity `xᶜ ⊔ xᶜᶜ = ⊤`
(without assuming distributivity), `pimp₂ a (pimp₂ b a) = ⊤`. -/
theorem lem2_ii {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) (a b : L) :
    pimp₂ a (pimp₂ b a) = ⊤ := by
  exact top_unique <| calc
    ⊤ = aᶜ ⊔ aᶜᶜ := (hStone a).symm
    _ ≤ aᶜ ⊔ (bᶜ ⊔ aᶜᶜ) := sup_le_sup_left le_sup_right aᶜ
    _ ≤ aᶜ ⊔ (bᶜ ⊔ aᶜᶜ)ᶜᶜ :=
      sup_le_sup_left (ComplPseudocomplementedLattice.le_compl_compl (bᶜ ⊔ aᶜᶜ)) aᶜ
    _ = pimp₂ a (pimp₂ b a) := by rw [pimp₂_eq, pimp₂_eq]

/-- In any bounded pseudocomplemented lattice satisfying the Stone identity `xᶜ ⊔ xᶜᶜ = ⊤`
(without assuming distributivity), `a ≤ b` implies `pimp₂ a b = ⊤`. -/
theorem lem2_i_prime {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) {a b : L} (h : a ≤ b) :
    pimp₂ a b = ⊤ :=
  lem2_i hStone (h.trans (ComplPseudocomplementedLattice.le_compl_compl b))

/-- Bundled properties of `pimp₂` in any bounded pseudocomplemented lattice satisfying the Stone
identity (without assuming distributivity). -/
theorem pimp₂_stone_identity_properties {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    (hStone : ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) (a b : L) :
    (a ≤ bᶜᶜ → pimp₂ a b = ⊤) ∧ pimp₂ a (pimp₂ b a) = ⊤ ∧ (a ≤ b → pimp₂ a b = ⊤) :=
  ⟨fun h ↦ lem2_i hStone h, lem2_ii hStone a b, fun h ↦ lem2_i_prime hStone h⟩

/-- Weak Modus Ponens inequality for `pimp₂` in a distributive pseudocomplemented lattice:
`a ⊓ pimp₂ a b ≤ bᶜᶜ`. -/
theorem lem8_i {L : Type*} [ComplPseudocomplementedLattice L] [IsDistribLattice L]
    (a b : L) :
    a ⊓ pimp₂ a b ≤ bᶜᶜ := by
  rw [pimp₂_eq_pimp₁_compl_compl]
  exact lem1_i a bᶜᶜ

/-- Half-adjointness of `pimp₂` into double pseudocomplements in a distributive
pseudocomplemented lattice: `a ≤ pimp₂ b c` implies `a ⊓ b ≤ cᶜᶜ`. -/
theorem lem8_ii {L : Type*} [ComplPseudocomplementedLattice L] [IsDistribLattice L]
    {a b c : L} (h : a ≤ pimp₂ b c) :
    a ⊓ b ≤ cᶜᶜ := by
  rw [pimp₂_eq_pimp₁_compl_compl] at h
  exact lem1_ii h

/-- Coincidence criterion for `pimp₁` and `pimp₂` in a distributive pseudocomplemented lattice:
`pimp₁ a b = pimp₂ a b` implies `aᶜᶜ ⊓ b = aᶜᶜ ⊓ bᶜᶜ`. -/
theorem lem8_iii {L : Type*} [ComplPseudocomplementedLattice L] [IsDistribLattice L]
    {a b : L} (h : pimp₁ a b = pimp₂ a b) :
    aᶜᶜ ⊓ b = aᶜᶜ ⊓ bᶜᶜ := by
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  rw [pimp₁_eq, pimp₂_eq] at h
  calc aᶜᶜ ⊓ b = ⊥ ⊔ (aᶜᶜ ⊓ b) := (bot_sup_eq _).symm
    _ = (aᶜᶜ ⊓ aᶜ) ⊔ (aᶜᶜ ⊓ b) := by rw [ComplPseudocomplementedLattice.compl_inf_eq_bot]
    _ = aᶜᶜ ⊓ (aᶜ ⊔ b) := (@inf_sup_left L d aᶜᶜ aᶜ b).symm
    _ = aᶜᶜ ⊓ (aᶜ ⊔ bᶜᶜ) := by rw [h]
    _ = (aᶜᶜ ⊓ aᶜ) ⊔ (aᶜᶜ ⊓ bᶜᶜ) := @inf_sup_left L d aᶜᶜ aᶜ bᶜᶜ
    _ = aᶜᶜ ⊓ bᶜᶜ := by rw [ComplPseudocomplementedLattice.compl_inf_eq_bot, bot_sup_eq]

/-- Bundled distributive properties of `pimp₂`. -/
theorem pimp₂_distrib_properties {L : Type*} [ComplPseudocomplementedLattice L]
    [IsDistribLattice L] (a b c : L) :
    (a ⊓ pimp₂ a b ≤ bᶜᶜ) ∧
    (a ≤ pimp₂ b c → a ⊓ b ≤ cᶜᶜ) ∧
    (pimp₁ a b = pimp₂ a b → aᶜᶜ ⊓ b = aᶜᶜ ⊓ bᶜᶜ) :=
  ⟨lem8_i a b, fun h ↦ lem8_ii h, fun h ↦ lem8_iii h⟩

/-- Quasi-commutativity of `pimp₂` in a Stone lattice:
`pimp₂ (pimp₂ a b) b = aᶜᶜ ⊔ bᶜᶜ = pimp₂ (pimp₂ b a) a`. -/
theorem th1_i {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsStoneLattice L]
    (a b : L) :
    pimp₂ (pimp₂ a b) b = aᶜᶜ ⊔ bᶜᶜ ∧ aᶜᶜ ⊔ bᶜᶜ = pimp₂ (pimp₂ b a) a := by
  have h (x y : L) : pimp₂ (pimp₂ x y) y = xᶜᶜ ⊔ yᶜᶜ := by
    let d : DistribLattice L := IsDistribLattice.toDistribLattice
    rw [pimp₂_eq, pimp₂_eq, ComplPseudocomplementedLattice.compl_sup_eq,
      ComplPseudocomplementedLattice.compl_compl_compl,
      @sup_inf_right L d xᶜᶜ yᶜ yᶜᶜ,
      IsStoneLattice.compl_sup_compl_compl_eq_top, inf_top_eq]
  exact ⟨h a b, (sup_comm aᶜᶜ bᶜᶜ).trans (h b a).symm⟩

/-- Restricted adjointness between `⊓` and `pimp₂` in a Stone lattice:
`a ⊓ bᶜ ≤ cᶜᶜ ↔ a ≤ pimp₂ bᶜ c`. -/
theorem th1_ii {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsStoneLattice L]
    (a b c : L) :
    a ⊓ bᶜ ≤ cᶜᶜ ↔ a ≤ pimp₂ bᶜ c := by
  rw [pimp₂_eq_pimp₁_compl_compl]
  exact prop1_ii a b cᶜᶜ

/-- Exact coincidence characterization for `pimp₁` and `pimp₂` in a Stone lattice:
`pimp₁ a b = pimp₂ a b ↔ aᶜᶜ ⊓ b = aᶜᶜ ⊓ bᶜᶜ`. -/
theorem th1_iii {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsStoneLattice L]
    (a b : L) :
    pimp₁ a b = pimp₂ a b ↔ aᶜᶜ ⊓ b = aᶜᶜ ⊓ bᶜᶜ := by
  refine ⟨fun h ↦ lem8_iii h, fun h ↦ ?_⟩
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  rw [pimp₁_eq, pimp₂_eq]
  calc aᶜ ⊔ b = ⊤ ⊓ (aᶜ ⊔ b) := (top_inf_eq _).symm
    _ = (aᶜ ⊔ aᶜᶜ) ⊓ (aᶜ ⊔ b) := by rw [IsStoneLattice.compl_sup_compl_compl_eq_top]
    _ = aᶜ ⊔ (aᶜᶜ ⊓ b) := (@sup_inf_left L d aᶜ aᶜᶜ b).symm
    _ = aᶜ ⊔ (aᶜᶜ ⊓ bᶜᶜ) := by rw [h]
    _ = (aᶜ ⊔ aᶜᶜ) ⊓ (aᶜ ⊔ bᶜᶜ) := @sup_inf_left L d aᶜ aᶜᶜ bᶜᶜ
    _ = aᶜ ⊔ bᶜᶜ := by rw [IsStoneLattice.compl_sup_compl_compl_eq_top, top_inf_eq]

/-- Exchange law for `pimp₂` in a Stone lattice:
`pimp₂ a (pimp₂ b c) = pimp₂ a c ⊔ pimp₂ b c = pimp₂ b (pimp₂ a c)`. -/
theorem th1_iv {L : Type*} [ComplPseudocomplementedLattice L] [IsStoneLattice L]
    (a b c : L) :
    pimp₂ a (pimp₂ b c) = pimp₂ a c ⊔ pimp₂ b c ∧
      pimp₂ a c ⊔ pimp₂ b c = pimp₂ b (pimp₂ a c) := by
  have h1 : pimp₂ a (pimp₂ b c) = pimp₁ a (pimp₁ b cᶜᶜ) := by
    rw [pimp₂_eq, pimp₂_eq, IsStoneLattice.compl_compl_sup_eq,
      ComplPseudocomplementedLattice.compl_compl_compl,
      ComplPseudocomplementedLattice.compl_compl_compl, pimp₁_eq, pimp₁_eq]
  have h2 : pimp₂ b (pimp₂ a c) = pimp₁ b (pimp₁ a cᶜᶜ) := by
    rw [pimp₂_eq, pimp₂_eq, IsStoneLattice.compl_compl_sup_eq,
      ComplPseudocomplementedLattice.compl_compl_compl,
      ComplPseudocomplementedLattice.compl_compl_compl, pimp₁_eq, pimp₁_eq]
  rw [h1, h2, pimp₂_eq_pimp₁_compl_compl a c, pimp₂_eq_pimp₁_compl_compl b c]
  exact lem4_iii a b cᶜᶜ

/-- Join distribution law for `pimp₂` over pseudocomplements in a Stone lattice:
`pimp₂ a bᶜ ⊔ cᶜ = pimp₂ a (bᶜ ⊔ cᶜ) = pimp₂ a cᶜ ⊔ bᶜ`. -/
theorem th1_v {L : Type*} [ComplPseudocomplementedLattice L] [IsStoneLattice L]
    (a b c : L) :
    pimp₂ a bᶜ ⊔ cᶜ = pimp₂ a (bᶜ ⊔ cᶜ) ∧ pimp₂ a (bᶜ ⊔ cᶜ) = pimp₂ a cᶜ ⊔ bᶜ := by
  rw [pimp₂_compl_right, pimp₂_compl_right]
  have h : pimp₂ a (bᶜ ⊔ cᶜ) = pimp₁ a (bᶜ ⊔ cᶜ) := by
    rw [pimp₂_eq, IsStoneLattice.compl_compl_sup_eq,
      ComplPseudocomplementedLattice.compl_compl_compl,
      ComplPseudocomplementedLattice.compl_compl_compl, pimp₁_eq]
  rw [h]
  exact lem4_ii a bᶜ cᶜ

/-- Exact top characterization for `pimp₂` in a Stone lattice:
`pimp₂ a b = ⊤ ↔ a ≤ bᶜᶜ`. -/
theorem th1_vi {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] [IsStoneLattice L]
    (a b : L) :
    pimp₂ a b = ⊤ ↔ a ≤ bᶜᶜ := by
  refine ⟨fun h ↦ ?_, fun h ↦ lem2_i IsStoneLattice.compl_sup_compl_compl_eq_top h⟩
  rw [pimp₂_eq_pimp₁_compl_compl] at h
  exact lem1_iii h

/-- Bundled Stone-lattice properties of `pimp₂`. -/
theorem pimp₂_stone_properties {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (a b c : L) :
    (pimp₂ (pimp₂ a b) b = aᶜᶜ ⊔ bᶜᶜ ∧ aᶜᶜ ⊔ bᶜᶜ = pimp₂ (pimp₂ b a) a) ∧
    (a ⊓ bᶜ ≤ cᶜᶜ ↔ a ≤ pimp₂ bᶜ c) ∧
    (pimp₁ a b = pimp₂ a b ↔ aᶜᶜ ⊓ b = aᶜᶜ ⊓ bᶜᶜ) ∧
    (pimp₂ a (pimp₂ b c) = pimp₂ a c ⊔ pimp₂ b c ∧
      pimp₂ a c ⊔ pimp₂ b c = pimp₂ b (pimp₂ a c)) ∧
    (pimp₂ a bᶜ ⊔ cᶜ = pimp₂ a (bᶜ ⊔ cᶜ) ∧
      pimp₂ a (bᶜ ⊔ cᶜ) = pimp₂ a cᶜ ⊔ bᶜ) ∧
    (pimp₂ a b = ⊤ ↔ a ≤ bᶜᶜ) :=
  ⟨th1_i a b, th1_ii a b c, th1_iii a b, th1_iv a b c, th1_v a b c, th1_vi a b⟩

end Pimp2Properties

/-! ### Section 6: Top Boundary Laws and Abbott's Implication Algebra on the Skeleton -/

section ConcludingRemark

/-- Right top absorption of `pimp₂` in a bounded pseudocomplemented lattice: `pimp₂ x ⊤ = ⊤`. -/
@[simp, grind =]
theorem pimp₂_top_right {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (x : L) :
    pimp₂ x ⊤ = ⊤ := by
  rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot,
    ComplPseudocomplementedLattice.compl_bot_eq_top, sup_top_eq]

/-- Left top evaluation of `pimp₂` in a bounded pseudocomplemented lattice: `pimp₂ ⊤ x = xᶜᶜ`. -/
@[simp, grind =]
theorem pimp₂_top_left {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (x : L) :
    pimp₂ ⊤ x = xᶜᶜ := by
  rw [pimp₂_eq, ComplPseudocomplementedLattice.compl_top_eq_bot, bot_sup_eq]

/-- Summary of the Stone-lattice identities for `pimp₂` compared against classical Boolean
implication algebras and many-valued Łukasiewicz implication: quasi-commutativity, exchange,
weak contraction `pimp₂ (pimp₂ x y) x = xᶜᶜ`, top identities `pimp₂ x ⊤ = ⊤` and
`pimp₂ ⊤ x = xᶜᶜ`, and double-pseudocomplement extensivity `x ≤ xᶜᶜ`. -/
theorem pimp₂_concluding_remark {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (x y z : L) :
    (pimp₂ (pimp₂ x y) y = xᶜᶜ ⊔ yᶜᶜ ∧ xᶜᶜ ⊔ yᶜᶜ = pimp₂ (pimp₂ y x) x) ∧
    (pimp₂ x (pimp₂ y z) = pimp₂ x z ⊔ pimp₂ y z ∧
      pimp₂ x z ⊔ pimp₂ y z = pimp₂ y (pimp₂ x z)) ∧
    pimp₂ (pimp₂ x y) x = xᶜᶜ ∧
    pimp₂ x ⊤ = ⊤ ∧
    pimp₂ ⊤ x = xᶜᶜ ∧
    x ≤ xᶜᶜ :=
  ⟨th1_i x y, th1_iv x y z, lem9_iv x y, pimp₂_top_right x, pimp₂_top_left x,
    ComplPseudocomplementedLattice.le_compl_compl x⟩

/-- Abbott's implication algebra structure on the Glivenko–Frink Boolean skeleton `Skeleton L`
induced by its canonical Boolean algebra structure. -/
@[instance_reducible]
def skeletonImplicationAlgebra (L : Type*) [ComplPseudocomplementedLattice L] :
    ImplicationAlgebra (ComplPseudocomplementedLattice.Skeleton L) :=
  BooleanAlgebra.toImplicationAlgebra

/-- The Glivenko–Frink skeleton retraction `toSkeleton` maps `pimp₂ x y` in a pseudocomplemented
lattice `L` to Abbott's implication on `Skeleton L`. -/
theorem toSkeleton_pimp₂ {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    ComplPseudocomplementedLattice.toSkeleton (pimp₂ x y) =
      @ImplicationAlgebra.imp _ BooleanAlgebra.toImplicationAlgebra
        (ComplPseudocomplementedLattice.toSkeleton x)
        (ComplPseudocomplementedLattice.toSkeleton y) := by
  rw [pimp₂_eq, ComplPseudocomplementedLattice.toSkeleton_sup,
    ComplPseudocomplementedLattice.toSkeleton_compl,
    ComplPseudocomplementedLattice.toSkeleton_compl_compl,
    BooleanAlgebra.toImplicationAlgebra_imp]

/-- Compatibility of `toSkeleton` with `pimp₂` expressed using `skeletonImplicationAlgebra L`. -/
theorem toSkeleton_pimp₂_apply {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    ComplPseudocomplementedLattice.toSkeleton (pimp₂ x y) =
      @ImplicationAlgebra.imp _ (skeletonImplicationAlgebra L)
        (ComplPseudocomplementedLattice.toSkeleton x)
        (ComplPseudocomplementedLattice.toSkeleton y) :=
  toSkeleton_pimp₂ x y

end ConcludingRemark

end Papers.arxiv_2401_05541
