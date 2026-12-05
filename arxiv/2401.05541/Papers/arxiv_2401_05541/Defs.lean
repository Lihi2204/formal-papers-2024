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

public import PaperLib.Order.Pseudocomplemented.Basic
public import PaperLib.Order.Pseudocomplemented.Stone

/-!
# Preliminaries, Finite Lattice Examples, and Implication Operations (`arXiv:2401.05541`)

This module formalizes Section 2 and the two connective implication term operations from
Sections 3 and 4 of Ivan Chajda and Helmut Länger, *Implications in pseudocomplemented and Stone
lattices* (`arXiv:2401.05541`):

- Fundamental properties of pseudocomplementation, complemented pairs in bounded distributive
  lattices, and De Morgan / double-pseudocomplement laws in Stone lattices (`pseudocomplement_eq`,
  `complemented_pairs_distrib`, `stone_lattice_calculus`), together with a compiling counterexample
  (`lemma7_ii_literal_counterexample`) refuting the literal typographical substitution $c \vee b$
  for $c \vee d$ in Lemma 2.3(ii) of the preprint.
- Full constructive formalization of the three finite pseudocomplemented lattices `Fig1a`, `Fig1b`,
  and `Fig1c` from Figure 1 (a), (b), and (c) of the paper, including their pseudocomplements,
  double pseudocomplements, dense subsets, distributivity, and Stone-identity / Stone-lattice
  status, together with the density of $a \vee a^*$ (`sup_compl_mem_denseSet`) and the separation
  witness showing that the Stone identity does not imply distributivity
  (`stone_identity_not_implies_distrib`).
- The two implication term operations $x \rightarrow y := x^* \vee y$ (`pimp₁`) and
  $x \Rightarrow y := x^* \vee y^{**}$ (`pimp₂`) and their algebraic API.

## Main declarations

- `Papers.arxiv_2401_05541.pseudocomplement_eq`: Lemma 2.1(i)–(v).
- `Papers.arxiv_2401_05541.complemented_pairs_distrib`: Lemma 2.3(i)–(ii) (repaired with
  $c \vee d$).
- `Papers.arxiv_2401_05541.lemma7_ii_literal_counterexample`: counterexample on `Bool` refuting
  the literal $c \vee b$ formulation of Lemma 2.3(ii).
- `Papers.arxiv_2401_05541.stone_lattice_calculus`: Lemma 2.2(i)–(ii).
- `Papers.arxiv_2401_05541.Fig1a`, `Papers.arxiv_2401_05541.Fig1b`,
  `Papers.arxiv_2401_05541.Fig1c`: the three finite lattices of Example 2.4 (Figure 1(a),(b),(c))
  with full `Lattice`, `BoundedOrder`, `ComplPseudocomplementedLattice`, evaluation tables
  (`Fig1a.compl_compl_values`, `Fig1b.compl_compl_values`, `Fig1c.compl_compl_values`), and
  dense subsets (`Fig1a.denseSet_eq`, `Fig1b.denseSet_eq`, `Fig1c.denseSet_eq`).
- `Papers.arxiv_2401_05541.sup_compl_mem_denseSet`: $a \vee a^* \in D(\mathbf{L})$ for any
  distributive pseudocomplemented lattice.
- `Papers.arxiv_2401_05541.stone_identity_not_implies_distrib`: non-distributive pentagon
  witness (`Fig1a`) satisfying the Stone identity identically.
- `Papers.arxiv_2401_05541.pimp₁`, `Papers.arxiv_2401_05541.pimp₂`: the two implication
  operations $x \rightarrow y := x^* \vee y$ and $x \Rightarrow y := x^* \vee y^{**}$.

## Source correspondence

Formalizes Section 2 (`\label{lem3}`, unnumbered
Lemma and Remark) and the implication definitions in Sections 3 and 4 of
`main.tex` (`arXiv:2401.05541`):

- `\label{lem3}`: `pseudocomplement_eq` (and `lem3_i`–`lem3_v`).
- `\label{lem7}`: `complemented_pairs_distrib` (and `lem7_i`, `lem7_ii`,
  `lemma7_ii_literal_counterexample`).
- `\label{lem6}`: `stone_lattice_calculus` (and `lem6_i`, `lem6_ii`).
- `\label{ex1}`: `Fig1a`, `Fig1b`, `Fig1c` and their structure, dense-set, distributivity, and
  Stone-lattice theorems.
- Section 2 unnumbered Lemma: `sup_compl_mem_denseSet`.
- Section 2 unnumbered Remark: `stone_identity_not_implies_distrib`.
- Section 3 definition: `pimp₁`, `pimp₁_eq`.
- Section 4 definition: `pimp₂`, `pimp₂_eq`.

## Formalization Notes

- Lemma 2.3(ii) (`\label{lem7}` in `main.tex`) states that if $a, c$
  and $b, d$ are complemented pairs in a bounded distributive lattice, then $a \wedge b$ and
  $c \vee b$ are complemented to each other—a typographical substitution of $b$ for $d$ in
  $c \vee d$ (refuted in `Bool` by $a = b = \top$, $c = d = \bot$ in
  `lemma7_ii_literal_counterexample`). `complemented_pairs_distrib` formalizes the repaired
  $c \vee d$ statement.
-/

@[expose] public section

namespace Papers.arxiv_2401_05541

open PaperLib

/-! ### Section 2: Fundamental Properties of Pseudocomplemented and Stone Lattices -/

section PseudocomplementLaws

/-- Part (i) of the preliminary pseudocomplement properties:
`⊥ᶜ = ⊤`, `⊤ᶜ = ⊥`, `a ≤ aᶜᶜ`, and `aᶜᶜᶜ = aᶜ`. -/
theorem lem3_i {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (a : L) :
    (⊥ : L)ᶜ = ⊤ ∧ (⊤ : L)ᶜ = ⊥ ∧ a ≤ aᶜᶜ ∧ aᶜᶜᶜ = aᶜ :=
  ⟨ComplPseudocomplementedLattice.compl_bot_eq_top,
   ComplPseudocomplementedLattice.compl_top_eq_bot,
   ComplPseudocomplementedLattice.le_compl_compl a,
   ComplPseudocomplementedLattice.compl_compl_compl a⟩

/-- Part (ii) of the preliminary pseudocomplement properties: `a ≤ b` implies `bᶜ ≤ aᶜ`. -/
theorem lem3_ii {L : Type*} [ComplPseudocomplementedLattice L] {a b : L} (h : a ≤ b) : bᶜ ≤ aᶜ :=
  ComplPseudocomplementedLattice.compl_anti h

/-- Part (iii) of the preliminary pseudocomplement properties: `(a ⊔ b)ᶜ = aᶜ ⊓ bᶜ`. -/
theorem lem3_iii {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ :=
  ComplPseudocomplementedLattice.compl_sup_eq a b

/-- Part (iv) of the preliminary pseudocomplement properties: `(a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ`. -/
theorem lem3_iv {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) :
    (a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ :=
  ComplPseudocomplementedLattice.compl_inf_compl_compl a b

/-- Part (v) of the preliminary pseudocomplement properties: `a ⊓ (aᶜ ⊓ b)ᶜ = a`. -/
theorem lem3_v {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) : a ⊓ (aᶜ ⊓ b)ᶜ = a :=
  ComplPseudocomplementedLattice.inf_compl_inf_eq_self a b

/-- Bundled preliminary properties of pseudocomplementation in any bounded pseudocomplemented
lattice `(L, ⊔, ⊓, ᶜ, ⊥, ⊤)`. -/
theorem pseudocomplement_eq {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L] (a b : L) :
    (⊥ : L)ᶜ = ⊤ ∧ (⊤ : L)ᶜ = ⊥ ∧ a ≤ aᶜᶜ ∧ aᶜᶜᶜ = aᶜ ∧
    (a ≤ b → bᶜ ≤ aᶜ) ∧ (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ ∧
    (a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ ∧ a ⊓ (aᶜ ⊓ b)ᶜ = a :=
  ⟨ComplPseudocomplementedLattice.compl_bot_eq_top,
   ComplPseudocomplementedLattice.compl_top_eq_bot,
   ComplPseudocomplementedLattice.le_compl_compl a,
   ComplPseudocomplementedLattice.compl_compl_compl a,
   fun h ↦ ComplPseudocomplementedLattice.compl_anti h,
   ComplPseudocomplementedLattice.compl_sup_eq a b,
   ComplPseudocomplementedLattice.compl_inf_compl_compl a b,
   ComplPseudocomplementedLattice.inf_compl_inf_eq_self a b⟩

end PseudocomplementLaws

section ComplementedPairs

/-- Part (i) of the complemented-pairs lemma in a bounded distributive lattice: if `a` and `b` are
complements of each other (`IsCompl a b`), then `a` and `b` are mutual pseudocomplements. -/
theorem lem7_i {L : Type*} [DistribLattice L] [BoundedOrder L] {a b : L} (h : IsCompl a b) :
    (∀ x : L, a ⊓ x = ⊥ ↔ x ≤ b) ∧ (∀ x : L, b ⊓ x = ⊥ ↔ x ≤ a) := by
  have aux : ∀ {u v : L}, IsCompl u v → ∀ x : L, u ⊓ x = ⊥ ↔ x ≤ v := fun {u v} huv x ↦
    ⟨fun hx ↦ by
      calc x = x ⊓ (u ⊔ v) := by rw [huv.sup_eq_top, inf_top_eq]
        _ = (x ⊓ u) ⊔ (x ⊓ v) := inf_sup_left x u v
        _ = x ⊓ v := by rw [inf_comm x u, hx, bot_sup_eq]
        _ ≤ v := inf_le_right,
     fun hx ↦ le_bot_iff.mp ((inf_le_inf_left u hx).trans huv.inf_eq_bot.le)⟩
  exact ⟨aux h, aux h.symm⟩

/-- Part (ii) of the complemented-pairs lemma (repaired): if `a, c` and `b, d` are complemented
pairs in a bounded distributive lattice, then `a ⊔ b` and `c ⊓ d` are complemented to each other,
and `a ⊓ b` and `c ⊔ d` are complemented to each other. -/
theorem lem7_ii {L : Type*} [DistribLattice L] [BoundedOrder L] {a b c d : L}
    (hac : IsCompl a c) (hbd : IsCompl b d) :
    IsCompl (a ⊔ b) (c ⊓ d) ∧ IsCompl (a ⊓ b) (c ⊔ d) := by
  refine ⟨hac.sup_inf hbd, ?_⟩
  simpa only [sup_comm c d] using (hac.symm.sup_inf hbd.symm).symm

/-- Bundled complemented-pairs lemma in a bounded distributive lattice (with part (ii) repaired to
`c ⊔ d`). -/
theorem complemented_pairs_distrib {L : Type*} [DistribLattice L] [BoundedOrder L]
    (a b c d : L) :
    (IsCompl a b → (∀ x : L, a ⊓ x = ⊥ ↔ x ≤ b) ∧ (∀ x : L, b ⊓ x = ⊥ ↔ x ≤ a)) ∧
    (IsCompl a c → IsCompl b d → IsCompl (a ⊔ b) (c ⊓ d) ∧ IsCompl (a ⊓ b) (c ⊔ d)) :=
  ⟨lem7_i, lem7_ii⟩

/-- Counterexample on the two-element Boolean algebra `Bool` (`a = b = true`, `c = d = false`)
refuting the literal phrasing of Lemma 2.3(ii) (`c ⊔ b` in place of `c ⊔ d`). -/
theorem lemma7_ii_literal_counterexample :
    ∃ (L : Type) (_ : DistribLattice L) (_ : BoundedOrder L) (a b c d : L),
      IsCompl a c ∧ IsCompl b d ∧ ¬ IsCompl (a ⊓ b) (c ⊔ b) := by
  refine ⟨Bool, inferInstance, inferInstance, true, true, false, false, ?_, ?_, ?_⟩
  · exact isCompl_iff.mpr ⟨disjoint_iff.mpr (by decide), codisjoint_iff.mpr (by decide)⟩
  · exact isCompl_iff.mpr ⟨disjoint_iff.mpr (by decide), codisjoint_iff.mpr (by decide)⟩
  · intro h
    have hbot : (true : Bool) ⊓ true ⊓ (false ⊔ true) = false := h.inf_eq_bot
    revert hbot
    decide

end ComplementedPairs

section StoneCalculus

/-- Part (i) of the Stone lattice identity lemma: `(a ⊔ b)ᶜᶜ = aᶜᶜ ⊔ bᶜᶜ`. -/
theorem lem6_i {L : Type*} [ComplPseudocomplementedLattice L] [IsStoneLattice L] (a b : L) :
    (a ⊔ b)ᶜᶜ = aᶜᶜ ⊔ bᶜᶜ :=
  IsStoneLattice.compl_compl_sup_eq a b

/-- Part (ii) of the Stone lattice identity lemma: `(a ⊓ b)ᶜ = aᶜ ⊔ bᶜ`. -/
theorem lem6_ii {L : Type*} [ComplPseudocomplementedLattice L] [IsStoneLattice L] (a b : L) :
    (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ :=
  IsStoneLattice.compl_inf_eq a b

/-- Bundled Stone lattice identities `(a ⊔ b)ᶜᶜ = aᶜᶜ ⊔ bᶜᶜ` and `(a ⊓ b)ᶜ = aᶜ ⊔ bᶜ`. -/
theorem stone_lattice_calculus {L : Type*} [ComplPseudocomplementedLattice L] [IsStoneLattice L]
    (a b : L) :
    (a ⊔ b)ᶜᶜ = aᶜᶜ ⊔ bᶜᶜ ∧ (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ :=
  ⟨IsStoneLattice.compl_compl_sup_eq a b, IsStoneLattice.compl_inf_eq a b⟩

end StoneCalculus

/-! ### Example 2.4: The Three Finite Lattices from Figure 1 (a), (b), and (c) -/

/-- The five-element non-distributive pseudocomplemented lattice depicted in Figure 1(a)
(`0 < b < 1` and `0 < a < c < 1` with `b` incomparable to `a` and `c`). -/
inductive Fig1a : Type
  /-- Least element `0`. -/
  | zero
  /-- Lower atom `a` on the side chain `0 < a < c < 1`. -/
  | a
  /-- Incomparable complement element `b` (`0 < b < 1`). -/
  | b
  /-- Upper element `c` on the side chain `0 < a < c < 1`. -/
  | c
  /-- Greatest element `1`. -/
  | one
  deriving DecidableEq

namespace Fig1a

/-- Nontriviality of `Fig1a`, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig1a := ⟨⟨zero, one, by decide⟩⟩

/-- Binary join on `Fig1a`. -/
def supFun : Fig1a → Fig1a → Fig1a
  | zero, x | x, zero => x
  | one, _ | _, one => one
  | a, a => a
  | a, c | c, a | c, c => c
  | b, b => b
  | a, b | b, a | b, c | c, b => one

/-- Binary meet on `Fig1a`. -/
def infFun : Fig1a → Fig1a → Fig1a
  | one, x | x, one => x
  | zero, _ | _, zero => zero
  | a, a | a, c | c, a => a
  | c, c => c
  | b, b => b
  | a, b | b, a | b, c | c, b => zero

/-- Lattice structure on `Fig1a`. -/
instance instLattice : Lattice Fig1a where
  sup := supFun
  inf := infFun
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `Fig1a`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1a → Fig1a → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bounded order structure on `Fig1a` (`⊥ = zero`, `⊤ = one`). -/
instance instBoundedOrder : BoundedOrder Fig1a where
  bot := zero
  bot_le x := by cases x <;> rfl
  top := one
  le_top x := by cases x <;> rfl

/-- Explicit pseudocomplement operation on `Fig1a`:
`0 ↦ 1`, `a ↦ b`, `b ↦ c`, `c ↦ b`, `1 ↦ 0`. -/
def complFun : Fig1a → Fig1a
  | zero => one
  | a => b
  | b => c
  | c => b
  | one => zero

/-- `Compl` instance on `Fig1a`. -/
instance instCompl : Compl Fig1a := ⟨complFun⟩

/-- Pseudocomplemented lattice structure on `Fig1a`. -/
instance instPseudocomplementedLattice : ComplPseudocomplementedLattice Fig1a where
  inf_eq_bot_iff_le_compl x y := by cases x <;> cases y <;> decide

@[simp, grind =] theorem bot_eq : (⊥ : Fig1a) = zero := rfl
@[simp, grind =] theorem top_eq : (⊤ : Fig1a) = one := rfl
@[simp, grind =] theorem sup_eq (x y : Fig1a) : x ⊔ y = supFun x y := rfl
@[simp, grind =] theorem inf_eq (x y : Fig1a) : x ⊓ y = infFun x y := rfl
@[simp, grind =] theorem compl_eq (x : Fig1a) : xᶜ = complFun x := rfl

/-- Double pseudocomplementation table on `Fig1a`:
`0 ↦ 0`, `a ↦ c`, `b ↦ b`, `c ↦ c`, `1 ↦ 1`. -/
theorem compl_compl_values :
    (zeroᶜᶜ = zero) ∧ (aᶜᶜ = c) ∧ (bᶜᶜ = b) ∧ (cᶜᶜ = c) ∧ (oneᶜᶜ = one) := by
  decide

/-- The dense subset of `Fig1a` is `D(Fig1a) = {1}`. -/
theorem denseSet_eq : ComplPseudocomplementedLattice.denseElements Fig1a = {one} := by
  ext x
  rw [ComplPseudocomplementedLattice.mem_denseElements, ComplPseudocomplementedLattice.isDense_iff,
    Set.mem_singleton_iff]
  cases x <;> decide

/-- `Fig1a` is not distributive (`¬ IsDistribLattice Fig1a`). -/
theorem not_isDistribLattice : ¬ IsDistribLattice Fig1a := fun h ↦ by
  have hdist : (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ (b ⊓ c) :=
    @IsDistribLattice.le_sup_inf Fig1a _ h a b c
  revert hdist
  decide

/-- `Fig1a` satisfies the Stone identity `xᶜ ⊔ xᶜᶜ = 1` identically. -/
theorem forall_compl_sup_compl_compl : ∀ x : Fig1a, xᶜ ⊔ xᶜᶜ = ⊤ := by
  intro x
  cases x <;> decide

/-- Because `Fig1a` fails distributivity, `Fig1a` is not a Stone lattice. -/
theorem not_isStoneLattice : ¬ IsStoneLattice Fig1a :=
  fun h ↦ not_isDistribLattice (@IsStoneLattice.toIsDistribLattice Fig1a _ h)

/-- Explicit order isomorphism `Fig1a ≃o PentagonN5` identifying `Fig1a` with the five-element
pentagon lattice `PentagonN5` (swapping the labels `b` and `c`). -/
def orderIsoPentagonN5 : Fig1a ≃o PentagonN5 where
  toFun
    | zero => .bot
    | a => .a
    | b => .c
    | c => .b
    | one => .top
  invFun
    | .bot => zero
    | .a => a
    | .b => c
    | .c => b
    | .top => one
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' {x y} := by cases x <;> cases y <;> decide

end Fig1a

/-- The six-element Stone lattice depicted in Figure 1(b) (`0 < a < c < 1`, `0 < b < c < 1`,
`b < d < 1`, isomorphic to `Bool × Fin 3`). -/
inductive Fig1b : Type
  /-- Least element `0`. -/
  | zero
  /-- Atom `a` below `c`. -/
  | a
  /-- Atom `b` below both `c` and `d`. -/
  | b
  /-- Coatom `c = a ⊔ b`. -/
  | c
  /-- Coatom `d = aᶜ = bᶜᶜ`. -/
  | d
  /-- Greatest element `1`. -/
  | one
  deriving DecidableEq

namespace Fig1b

/-- Nontriviality of `Fig1b`, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig1b := ⟨⟨zero, one, by decide⟩⟩

/-- Binary join on `Fig1b`. -/
def supFun : Fig1b → Fig1b → Fig1b
  | zero, x | x, zero => x
  | one, _ | _, one => one
  | a, a => a
  | b, b => b
  | c, c => c
  | d, d => d
  | a, b | b, a | a, c | c, a | b, c | c, b => c
  | b, d | d, b => d
  | a, d | d, a | c, d | d, c => one

/-- Binary meet on `Fig1b`. -/
def infFun : Fig1b → Fig1b → Fig1b
  | one, x | x, one => x
  | zero, _ | _, zero => zero
  | a, a => a
  | b, b => b
  | c, c => c
  | d, d => d
  | a, c | c, a => a
  | b, c | c, b | b, d | d, b | c, d | d, c => b
  | a, b | b, a | a, d | d, a => zero

/-- Lattice structure on `Fig1b`. -/
instance instLattice : Lattice Fig1b where
  sup := supFun
  inf := infFun
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `Fig1b`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1b → Fig1b → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bounded order structure on `Fig1b` (`⊥ = zero`, `⊤ = one`). -/
instance instBoundedOrder : BoundedOrder Fig1b where
  bot := zero
  bot_le x := by cases x <;> rfl
  top := one
  le_top x := by cases x <;> rfl

/-- Explicit pseudocomplement operation on `Fig1b`:
`0 ↦ 1`, `a ↦ d`, `b ↦ a`, `c ↦ 0`, `d ↦ a`, `1 ↦ 0`. -/
def complFun : Fig1b → Fig1b
  | zero => one
  | a => d
  | b => a
  | c => zero
  | d => a
  | one => zero

/-- `Compl` instance on `Fig1b`. -/
instance instCompl : Compl Fig1b := ⟨complFun⟩

/-- Pseudocomplemented lattice structure on `Fig1b`. -/
instance instPseudocomplementedLattice : ComplPseudocomplementedLattice Fig1b where
  inf_eq_bot_iff_le_compl x y := by cases x <;> cases y <;> decide

/-- `Fig1b` is distributive (`IsDistribLattice Fig1b`) and satisfies the Stone identity, making it
a genuine non-Boolean Stone lattice (`IsStoneLattice Fig1b`). -/
instance instIsStoneLattice : IsStoneLattice Fig1b where
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  compl_sup_compl_compl x := by cases x <;> decide

@[simp, grind =] theorem bot_eq : (⊥ : Fig1b) = zero := rfl
@[simp, grind =] theorem top_eq : (⊤ : Fig1b) = one := rfl
@[simp, grind =] theorem sup_eq (x y : Fig1b) : x ⊔ y = supFun x y := rfl
@[simp, grind =] theorem inf_eq (x y : Fig1b) : x ⊓ y = infFun x y := rfl
@[simp, grind =] theorem compl_eq (x : Fig1b) : xᶜ = complFun x := rfl

/-- Double pseudocomplementation table on `Fig1b`:
`0 ↦ 0`, `a ↦ a`, `b ↦ d`, `c ↦ 1`, `d ↦ d`, `1 ↦ 1`. -/
theorem compl_compl_values :
    (zeroᶜᶜ = zero) ∧ (aᶜᶜ = a) ∧ (bᶜᶜ = d) ∧ (cᶜᶜ = one) ∧ (dᶜᶜ = d) ∧ (oneᶜᶜ = one) := by
  decide

/-- The dense subset of `Fig1b` is `D(Fig1b) = {c, 1}`. -/
theorem denseSet_eq : ComplPseudocomplementedLattice.denseElements Fig1b = {c, one} := by
  ext x
  rw [ComplPseudocomplementedLattice.mem_denseElements, ComplPseudocomplementedLattice.isDense_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- `Fig1b` is not a Boolean algebra (`bᶜᶜ = d ≠ b` and `cᶜᶜ = 1 ≠ c`). -/
theorem exists_not_regular : ∃ x : Fig1b, xᶜᶜ ≠ x := ⟨b, by decide⟩

end Fig1b

/-- The five-element distributive non-Stone pseudocomplemented lattice depicted in Figure 1(c)
(`0 < a < c < 1`, `0 < b < c < 1`, `a ∥ b`, isomorphic to `(Bool × Bool) ⊕ 1`). -/
inductive Fig1c : Type
  /-- Least element `0`. -/
  | zero
  /-- Atom `a` below `c`. -/
  | a
  /-- Atom `b` below `c`. -/
  | b
  /-- Join-irreducible-free coatom `c = a ⊔ b`. -/
  | c
  /-- Greatest element `1`. -/
  | one
  deriving DecidableEq

namespace Fig1c

/-- Nontriviality of `Fig1c`, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig1c := ⟨⟨zero, one, by decide⟩⟩

/-- Binary join on `Fig1c`. -/
def supFun : Fig1c → Fig1c → Fig1c
  | zero, x | x, zero => x
  | one, _ | _, one => one
  | a, a => a
  | b, b => b
  | a, b | b, a | a, c | c, a | b, c | c, b | c, c => c

/-- Binary meet on `Fig1c`. -/
def infFun : Fig1c → Fig1c → Fig1c
  | one, x | x, one => x
  | zero, _ | _, zero => zero
  | a, a | a, c | c, a => a
  | b, b | b, c | c, b => b
  | c, c => c
  | a, b | b, a => zero

/-- Lattice structure on `Fig1c`. -/
instance instLattice : Lattice Fig1c where
  sup := supFun
  inf := infFun
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `Fig1c`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1c → Fig1c → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bounded order structure on `Fig1c` (`⊥ = zero`, `⊤ = one`). -/
instance instBoundedOrder : BoundedOrder Fig1c where
  bot := zero
  bot_le x := by cases x <;> rfl
  top := one
  le_top x := by cases x <;> rfl

/-- Explicit pseudocomplement operation on `Fig1c`:
`0 ↦ 1`, `a ↦ b`, `b ↦ a`, `c ↦ 0`, `1 ↦ 0`. -/
def complFun : Fig1c → Fig1c
  | zero => one
  | a => b
  | b => a
  | c => zero
  | one => zero

/-- `Compl` instance on `Fig1c`. -/
instance instCompl : Compl Fig1c := ⟨complFun⟩

/-- Pseudocomplemented lattice structure on `Fig1c`. -/
instance instPseudocomplementedLattice : ComplPseudocomplementedLattice Fig1c where
  inf_eq_bot_iff_le_compl x y := by cases x <;> cases y <;> decide

/-- `Fig1c` is distributive (`IsDistribLattice Fig1c`). -/
instance instIsDistribLattice : IsDistribLattice Fig1c where
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

@[simp, grind =] theorem bot_eq : (⊥ : Fig1c) = zero := rfl
@[simp, grind =] theorem top_eq : (⊤ : Fig1c) = one := rfl
@[simp, grind =] theorem sup_eq (x y : Fig1c) : x ⊔ y = supFun x y := rfl
@[simp, grind =] theorem inf_eq (x y : Fig1c) : x ⊓ y = infFun x y := rfl
@[simp, grind =] theorem compl_eq (x : Fig1c) : xᶜ = complFun x := rfl

/-- Double pseudocomplementation table on `Fig1c`:
`0 ↦ 0`, `a ↦ a`, `b ↦ b`, `c ↦ 1`, `1 ↦ 1`. -/
theorem compl_compl_values :
    (zeroᶜᶜ = zero) ∧ (aᶜᶜ = a) ∧ (bᶜᶜ = b) ∧ (cᶜᶜ = one) ∧ (oneᶜᶜ = one) := by
  decide

/-- The dense subset of `Fig1c` is `D(Fig1c) = {c, 1}`. -/
theorem denseSet_eq : ComplPseudocomplementedLattice.denseElements Fig1c = {c, one} := by
  ext x
  rw [ComplPseudocomplementedLattice.mem_denseElements, ComplPseudocomplementedLattice.isDense_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- In `Fig1c`, `aᶜ ⊔ aᶜᶜ = b ⊔ a = c ≠ 1`, so `Fig1c` is not a Stone lattice. -/
theorem not_isStoneLattice : ¬ IsStoneLattice Fig1c := fun h ↦ by
  have htop : aᶜ ⊔ aᶜᶜ = (⊤ : Fig1c) :=
    @IsStoneLattice.compl_sup_compl_compl_eq_top Fig1c _ _ h a
  revert htop
  decide

/-- Explicit order isomorphism `Fig1c ≃o WithTop (Bool × Bool)`. -/
def orderIsoWithTopBoolProdBool : Fig1c ≃o WithTop (Bool × Bool) where
  toFun
    | zero => ↑(false, false)
    | a => ↑(true, false)
    | b => ↑(false, true)
    | c => ↑(true, true)
    | one => ⊤
  invFun
    | Option.none => one
    | Option.some (false, false) => zero
    | Option.some (true, false) => a
    | Option.some (false, true) => b
    | Option.some (true, true) => c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | ⟨u, v⟩
    · rfl
    · cases u <;> cases v <;> rfl
  map_rel_iff' {x y} := by cases x <;> cases y <;> decide

end Fig1c

/-- In any pseudocomplemented lattice `(L, ⊔, ⊓, ᶜ, ⊥)`, `a ⊔ aᶜ` belongs to the dense subset
`D(L)` for every `a : L`. -/
theorem sup_compl_mem_denseSet {L : Type*} [ComplPseudocomplementedLattice L] (a : L) :
    a ⊔ aᶜ ∈ ComplPseudocomplementedLattice.denseElements L := by
  rw [ComplPseudocomplementedLattice.mem_denseElements, ComplPseudocomplementedLattice.isDense_iff,
    ComplPseudocomplementedLattice.compl_sup_eq]
  exact ComplPseudocomplementedLattice.inf_compl_eq_bot aᶜ

/-- The Stone identity `xᶜ ⊔ xᶜᶜ = ⊤` does not imply distributivity: the nontrivial pentagon
lattice `Fig1a` satisfies `∀ x : Fig1a, xᶜ ⊔ xᶜᶜ = ⊤` while failing `IsDistribLattice Fig1a`. -/
theorem stone_identity_not_implies_distrib :
    ∃ (L : Type) (_ : ComplPseudocomplementedLattice L) (_ : OrderTop L),
      Nontrivial L ∧ (∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤) ∧ ¬ IsDistribLattice L :=
  ⟨Fig1a, inferInstance, inferInstance, inferInstance,
   Fig1a.forall_compl_sup_compl_compl, Fig1a.not_isDistribLattice⟩

/-! ### Sections 3 & 4: The Two Connective Implications `pimp₁` and `pimp₂` -/

/-- First connective implication on a pseudocomplemented lattice: `pimp₁ x y := xᶜ ⊔ y`. -/
def pimp₁ {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) : L :=
  xᶜ ⊔ y

lemma pimp₁_def {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₁ x y = xᶜ ⊔ y := rfl

@[grind =]
theorem pimp₁_eq {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₁ x y = xᶜ ⊔ y := rfl

/-- Second connective implication on a pseudocomplemented lattice: `pimp₂ x y := xᶜ ⊔ yᶜᶜ`. -/
def pimp₂ {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) : L :=
  xᶜ ⊔ yᶜᶜ

lemma pimp₂_def {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₂ x y = xᶜ ⊔ yᶜᶜ := rfl

@[grind =]
theorem pimp₂_eq {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    pimp₂ x y = xᶜ ⊔ yᶜᶜ := rfl

@[simp, grind =]
theorem pimp₁_fig1a (x y : Fig1a) : pimp₁ x y = Fig1a.supFun (Fig1a.complFun x) y := rfl

@[simp, grind =]
theorem pimp₁_fig1b (x y : Fig1b) : pimp₁ x y = Fig1b.supFun (Fig1b.complFun x) y := rfl

@[simp, grind =]
theorem pimp₁_fig1c (x y : Fig1c) : pimp₁ x y = Fig1c.supFun (Fig1c.complFun x) y := rfl

@[simp, grind =]
theorem pimp₂_fig1a (x y : Fig1a) :
    pimp₂ x y = Fig1a.supFun (Fig1a.complFun x) (Fig1a.complFun (Fig1a.complFun y)) := rfl

@[simp, grind =]
theorem pimp₂_fig1b (x y : Fig1b) :
    pimp₂ x y = Fig1b.supFun (Fig1b.complFun x) (Fig1b.complFun (Fig1b.complFun y)) := rfl

@[simp, grind =]
theorem pimp₂_fig1c (x y : Fig1c) :
    pimp₂ x y = Fig1c.supFun (Fig1c.complFun x) (Fig1c.complFun (Fig1c.complFun y)) := rfl

end Papers.arxiv_2401_05541
