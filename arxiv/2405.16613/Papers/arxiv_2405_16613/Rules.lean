module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 2, Preliminary test", arXiv:2405.16613, https://arxiv.org/abs/2405.16613.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16613.Defs

import Mathlib.Data.Nat.Basic

/-!
# Section 5 Arithmetic Rules over `nat` and Appendix A1 Peano Axioms

Formalizes all human-constructed arithmetic and order IEPs (`Nat 1a`–`Nat 9c`, `Ord 1`–`Ord 8`)
from Section 5, the non-closure of bounded machine arithmetic, the source discrepancy and repair
for `Nat 6b`, and the Appendix A1 Peano axiomatization (including derivation of Peano Axiom 7 from
the remaining axioms) in G. Pantelis, *RA: A machine based rational agent, Part 2, Preliminary
test* (`arXiv:2405.16613`).

## Main definitions

- `nat1a`–`nat9c`, `ord1`–`ord8`: the Section 5 IEPs on integer-labeled variables (`1, 2, …`).
- `nat6bPrinted`, `nat6bRepaired`: the literal printed `Nat 6b` (`eqn [b a] []`) and its repaired
  version (`eqn [b 0] []`, matching Appendix A2 Axiom 24).
- `PeanoAxiomsWithout7`: first-order Peano axioms 1–6 and 8–17 from Appendix A1.

## Main results

- Semantic validity of all valid Section 5 rules for every machine bound `mnat ≥ 1`.
- `nat6bPrinted_not_valid` and `nat6bRepaired_valid`: disproof of the literal printed `Nat 6b`
  for every `mnat ≥ 1` and validity of the repaired rule.
- `ord4_valid_iff`, `bounded_add_not_closed`, `bounded_mult_not_closed`: machine-bound threshold
  and absence of closure for bounded addition and multiplication (Section 5).
- `peano_axiom7_derived`: Appendix A1 derivation of `x * 0 = 0` from Peano axioms 1–6 and 8–17,
  with non-degenerate witness `natPeanoModel` on `ℕ`.
-/

public section

namespace Papers.arxiv_2405_16613

/-! ### Section 5: Equality, Arithmetic, and Order Rules over `nat` -/

/-- `Nat 1a` (Section 5): reflexivity of equality, `typen [a] [] ⊢ eqn [a a] []`. -/
@[expose] def nat1a : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.eqn (.var 1) (.var 1))⟩

/-- `Nat 1b` (Section 5): symmetry of equality, `eqn [a b] [] ⊢ eqn [b a] []`. -/
@[expose] def nat1b : IEP ℕ :=
  ⟨[.eqn (.var 1) (.var 2)], .atom (.eqn (.var 2) (.var 1))⟩

/-- `Nat 1c` (Section 5): transitivity of equality,
`eqn [a b] [], eqn [b c] [] ⊢ eqn [a c] []`. -/
@[expose] def nat1c : IEP ℕ :=
  ⟨[.eqn (.var 1) (.var 2), .eqn (.var 2) (.var 3)], .atom (.eqn (.var 1) (.var 3))⟩

/-- `Nat 2a` (Section 5): existence of commuted sum, `add [a b] [c] ⊢ add [b a] [d]`. -/
@[expose] def nat2a : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3], .atom (.add (.var 2) (.var 1) 4)⟩

/-- `Nat 2b` (Section 5): commutativity of addition,
`add [a b] [c], add [b a] [d] ⊢ eqn [d c] []`. -/
@[expose] def nat2b : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 2) (.var 1) 4], .atom (.eqn (.var 4) (.var 3))⟩

/-- `Nat 3a` (Section 5): first associativity existence rule for addition,
`add [a b] [d], add [d c] [x], add [b c] [e] ⊢ add [a e] [y]`. -/
@[expose] def nat3a : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 4, .add (.var 4) (.var 3) 6, .add (.var 2) (.var 3) 5],
    .atom (.add (.var 1) (.var 5) 7)⟩

/-- `Nat 3b` (Section 5): second associativity existence rule for addition,
`add [b c] [e], add [a e] [y], add [a b] [d] ⊢ add [d c] [x]`. -/
@[expose] def nat3b : IEP ℕ :=
  ⟨[.add (.var 2) (.var 3) 5, .add (.var 1) (.var 5) 7, .add (.var 1) (.var 2) 4],
    .atom (.add (.var 4) (.var 3) 6)⟩

/-- `Nat 3c` (Section 5): associativity equality rule for addition,
`add [a b] [d], add [d c] [x], add [b c] [e], add [a e] [y] ⊢ eqn [y x] []`. -/
@[expose] def nat3c : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 4, .add (.var 4) (.var 3) 6, .add (.var 2) (.var 3) 5,
    .add (.var 1) (.var 5) 7], .atom (.eqn (.var 7) (.var 6))⟩

/-- `Nat 4a` (Section 5): existence of addition with zero, `typen [a] [] ⊢ add [0 a] [b]`. -/
@[expose] def nat4a : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.add (.cst .zero) (.var 1) 2)⟩

/-- `Nat 4b` (Section 5): zero additive identity, `add [0 a] [b] ⊢ eqn [b a] []`. -/
@[expose] def nat4b : IEP ℕ :=
  ⟨[.add (.cst .zero) (.var 1) 2], .atom (.eqn (.var 2) (.var 1))⟩

/-- `Nat 5a` (Section 5): existence of commuted product, `mult [a b] [c] ⊢ mult [b a] [d]`. -/
@[expose] def nat5a : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3], .atom (.mult (.var 2) (.var 1) 4)⟩

/-- `Nat 5b` (Section 5): commutativity of multiplication,
`mult [a b] [c], mult [b a] [d] ⊢ eqn [d c] []`. -/
@[expose] def nat5b : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 2) (.var 1) 4], .atom (.eqn (.var 4) (.var 3))⟩

/-- `Nat 6a` (Section 5): existence of multiplication with zero,
`typen [a] [] ⊢ mult [0 a] [b]`. -/
@[expose] def nat6a : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.mult (.cst .zero) (.var 1) 2)⟩

/-- Literal printed `Nat 6b` (Section 5, `paper.md:216–218`): `mult [0 a] [b] ⊢ eqn [b a] []`.
This contains a typographical discrepancy (`a` in place of `0`) and fails for every `mnat ≥ 1`
(see `nat6bPrinted_not_valid`). -/
@[expose] def nat6bPrinted : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.eqn (.var 2) (.var 1))⟩

/-- Repaired `Nat 6b` (matching Peano axiom 7 and Appendix A2 Axiom 24):
`mult [0 a] [b] ⊢ eqn [b 0] []`. -/
@[expose] def nat6bRepaired : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.eqn (.var 2) (.cst .zero))⟩

/-- `Nat 7a` (Section 5): existence of multiplication with one,
`typen [a] [] ⊢ mult [1 a] [b]`. -/
@[expose] def nat7a : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.mult (.cst .one) (.var 1) 2)⟩

/-- `Nat 7b` (Section 5): multiplicative identity, `mult [1 a] [b] ⊢ eqn [b a] []`. -/
@[expose] def nat7b : IEP ℕ :=
  ⟨[.mult (.cst .one) (.var 1) 2], .atom (.eqn (.var 2) (.var 1))⟩

/-- `Nat 8a` (Section 5): first associativity existence rule for multiplication,
`mult [a b] [d], mult [d c] [x], mult [b c] [e] ⊢ mult [a e] [y]`. -/
@[expose] def nat8a : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 4, .mult (.var 4) (.var 3) 6, .mult (.var 2) (.var 3) 5],
    .atom (.mult (.var 1) (.var 5) 7)⟩

/-- `Nat 8b` (Section 5): second associativity existence rule for multiplication,
`mult [b c] [e], mult [a e] [y], mult [a b] [d] ⊢ mult [d c] [x]`. -/
@[expose] def nat8b : IEP ℕ :=
  ⟨[.mult (.var 2) (.var 3) 5, .mult (.var 1) (.var 5) 7, .mult (.var 1) (.var 2) 4],
    .atom (.mult (.var 4) (.var 3) 6)⟩

/-- `Nat 8c` (Section 5): associativity equality rule for multiplication,
`mult [a b] [d], mult [d c] [x], mult [b c] [e], mult [a e] [y] ⊢ eqn [y x] []`. -/
@[expose] def nat8c : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 4, .mult (.var 4) (.var 3) 6, .mult (.var 2) (.var 3) 5,
    .mult (.var 1) (.var 5) 7], .atom (.eqn (.var 7) (.var 6))⟩

/-- `Nat 9a` (Section 5): first distributivity existence rule,
`add [b c] [d], mult [a d] [x], mult [a b] [u], mult [a c] [v] ⊢ add [u v] [y]`. -/
@[expose] def nat9a : IEP ℕ :=
  ⟨[.add (.var 2) (.var 3) 4, .mult (.var 1) (.var 4) 5, .mult (.var 1) (.var 2) 6,
    .mult (.var 1) (.var 3) 7], .atom (.add (.var 6) (.var 7) 8)⟩

/-- `Nat 9b` (Section 5): second distributivity existence rule,
`mult [a b] [u], mult [a c] [v], add [u v] [y], add [b c] [d] ⊢ mult [a d] [x]`. -/
@[expose] def nat9b : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 6, .mult (.var 1) (.var 3) 7, .add (.var 6) (.var 7) 8,
    .add (.var 2) (.var 3) 4], .atom (.mult (.var 1) (.var 4) 5)⟩

/-- `Nat 9c` (Section 5): distributivity equality rule,
`add [b c] [d], mult [a d] [x], mult [a b] [u], mult [a c] [v], add [u v] [y] ⊢ eqn [y x] []`. -/
@[expose] def nat9c : IEP ℕ :=
  ⟨[.add (.var 2) (.var 3) 4, .mult (.var 1) (.var 4) 5, .mult (.var 1) (.var 2) 6,
    .mult (.var 1) (.var 3) 7, .add (.var 6) (.var 7) 8], .atom (.eqn (.var 8) (.var 5))⟩

/-- `Ord 1` (Section 5): order preservation under addition,
`lt [a b] [], add [a c] [x], add [b c] [y] ⊢ lt [x y] []`. -/
@[expose] def ord1 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .add (.var 1) (.var 3) 4, .add (.var 2) (.var 3) 5],
    .atom (.lt (.var 4) (.var 5))⟩

/-- `Ord 2` (Section 5): order preservation under positive multiplication,
`lt [a b] [], lt [0 c] [], mult [a c] [x], mult [b c] [y] ⊢ lt [x y] []`. -/
@[expose] def ord2 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.cst .zero) (.var 3), .mult (.var 1) (.var 3) 4,
    .mult (.var 2) (.var 3) 5], .atom (.lt (.var 4) (.var 5))⟩

/-- `Ord 3` (Section 5): transitivity of `<`, `lt [a b] [], lt [b c] [] ⊢ lt [a c] []`. -/
@[expose] def ord3 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.var 2) (.var 3)], .atom (.lt (.var 1) (.var 3))⟩

/-- `Ord 4` (Section 5): distinctness of `0` and `1`, `⊢ lt [0 1] []`. -/
@[expose] def ord4 : IEP ℕ :=
  ⟨[], .atom (.lt (.cst .zero) (.cst .one))⟩

/-- `Ord 5` (Section 5): no machine number between `0` and `1`,
`lt [0 a] [] ⊢ le [1 a] []`. -/
@[expose] def ord5 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1)], .atom (.le (.cst .one) (.var 1))⟩

/-- `Ord 6` (Section 5): irreflexivity of `<`, `lt [a a] [] ⊢ false`. -/
@[expose] def ord6 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 1)], .falsum⟩

/-- `Ord 7a` (Section 5): `0` is minimum, `typen [a] [] ⊢ le [0 a] []`. -/
@[expose] def ord7a : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.le (.cst .zero) (.var 1))⟩

/-- `Ord 7b` (Section 5): `mnat` is maximum, `typen [a] [] ⊢ le [a mnat] []`. -/
@[expose] def ord7b : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.le (.var 1) (.cst .mnat))⟩

/-- `Ord 8` (Section 5): trichotomy, `typen [a] [], typen [b] [] ⊢ trich [a b] []`. -/
@[expose] def ord8 : IEP ℕ :=
  ⟨[.typen (.var 1), .typen (.var 2)], .atom (.trich (.var 1) (.var 2))⟩

/-! ### Semantic Validity of Section 5 Rules and Disproof of Printed `Nat 6b` -/

private lemma prem0 {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a : Atom V} {rest : List (Atom V)}
    (hp : Program.Holds mnat ρ (a :: rest)) : a.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp a List.mem_cons_self

private lemma prem1 {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b : Atom V} {rest : List (Atom V)}
    (hp : Program.Holds mnat ρ (a :: b :: rest)) : b.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp b (List.mem_cons_of_mem _ List.mem_cons_self)

private lemma prem2 {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b c : Atom V} {rest : List (Atom V)}
    (hp : Program.Holds mnat ρ (a :: b :: c :: rest)) : c.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp c
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private lemma prem3 {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b c d : Atom V} {rest : List (Atom V)}
    (hp : Program.Holds mnat ρ (a :: b :: c :: d :: rest)) : d.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp d
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private lemma prem4 {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b c d e : Atom V}
    {rest : List (Atom V)} (hp : Program.Holds mnat ρ (a :: b :: c :: d :: e :: rest)) :
    e.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp e
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- `Nat 1a` is semantically valid on every machine. -/
theorem nat1a_valid (mnat : ℕ) : nat1a.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (prem0 hp)
    rw [Atom.holds_eqn_iff]; exact ⟨h1, h1, rfl⟩)

/-- `Nat 1b` is semantically valid on every machine. -/
theorem nat1b_valid (mnat : ℕ) : nat1b.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_eqn_iff mnat ρ _ _).mp (prem0 hp)
    rw [Atom.holds_eqn_iff]; exact ⟨h1.2.1, h1.1, h1.2.2.symm⟩)

/-- `Nat 1c` is semantically valid on every machine. -/
theorem nat1c_valid (mnat : ℕ) : nat1c.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_eqn_iff mnat ρ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_eqn_iff mnat ρ _ _).mp (prem1 hp)
    rw [Atom.holds_eqn_iff]; exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩)

/-- `Nat 2a` is semantically valid on every machine. -/
theorem nat2a_valid (mnat : ℕ) : nat2a.Valid mnat :=
  IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    simp only [Term.eval_var] at h1 ⊢
    exact ⟨h1.2.1, h1.1, by omega⟩)

/-- `Nat 2b` is semantically valid on every machine. -/
theorem nat2b_valid (mnat : ℕ) : nat2b.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem1 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var] at h1 h2 ⊢
    exact ⟨h2.2.2.1, h1.2.2.1, by omega⟩)

/-- `Nat 3a` is semantically valid on every machine. -/
theorem nat3a_valid (mnat : ℕ) : nat3a.Valid mnat :=
  IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem2 hp)
    simp only [Term.eval_var] at h1 h2 h3 ⊢
    exact ⟨h1.1, h3.2.2.1, by omega⟩)

/-- `Nat 3b` is semantically valid on every machine. -/
theorem nat3b_valid (mnat : ℕ) : nat3b.Valid mnat :=
  IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem2 hp)
    simp only [Term.eval_var] at h1 h2 h3 ⊢
    exact ⟨h3.2.2.1, h1.2.1, by omega⟩)

/-- `Nat 3c` is semantically valid on every machine. -/
theorem nat3c_valid (mnat : ℕ) : nat3c.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem2 hp)
    have h4 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem3 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var] at h1 h2 h3 h4 ⊢
    exact ⟨h4.2.2.1, h2.2.2.1, by omega⟩)

/-- `Nat 4a` is semantically valid on every machine. -/
theorem nat4a_valid (mnat : ℕ) : nat4a.Valid mnat :=
  IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (prem0 hp)
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 ⊢
    exact ⟨Nat.zero_le mnat, h1, by omega⟩)

/-- `Nat 4b` is semantically valid on every machine. -/
theorem nat4b_valid (mnat : ℕ) : nat4b.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 ⊢
    exact ⟨h1.2.2.1, h1.2.1, by omega⟩)

/-- `Nat 5a` is semantically valid on every machine. -/
theorem nat5a_valid (mnat : ℕ) : nat5a.Valid mnat :=
  IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    simp only [Term.eval_var] at h1 ⊢
    refine ⟨h1.2.1, h1.1, ?_⟩
    rw [Nat.mul_comm, h1.2.2.2]; exact h1.2.2.1)

/-- `Nat 5b` is semantically valid on every machine. -/
theorem nat5b_valid (mnat : ℕ) : nat5b.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem1 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var] at h1 h2 ⊢
    exact ⟨h2.2.2.1, h1.2.2.1, by rw [← h2.2.2.2, ← h1.2.2.2, Nat.mul_comm]⟩)

/-- `Nat 6a` is semantically valid on every machine. -/
theorem nat6a_valid (mnat : ℕ) : nat6a.Valid mnat :=
  IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (prem0 hp)
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 ⊢
    exact ⟨Nat.zero_le mnat, h1, by simp⟩)

/-- **Disproof of literal printed `Nat 6b`** (`paper.md:216–218`): `mult [0 a] [b] ⊢ eqn [b a] []`
fails on every nontrivial machine `mnat ≥ 1`, witnessed by `a = 1`, `b = 0`. -/
theorem nat6bPrinted_not_valid (mnat : ℕ) (hm : 1 ≤ mnat) : ¬ nat6bPrinted.Valid mnat := by
  intro hval
  rw [nat6bPrinted, IEP.valid_atom_iff] at hval
  let ρ : ℕ → ℕ := fun v ↦ if v = 1 then 1 else 0
  have hp : Program.Holds mnat ρ [.mult (.cst .zero) (.var 1) 2] := by
    rw [Program.holds_iff]
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    rw [Atom.holds_mult_iff]
    simp [ρ, hm]
  rcases hval ρ hp with ⟨ρ', hag, hhold⟩
  have h1 : ρ' 1 = 1 := hag 1 (by decide)
  have h2 : ρ' 2 = 0 := hag 2 (by decide)
  have heq := (Atom.holds_eqn_iff mnat ρ' (.var 2) (.var 1)).mp
    ((Program.holds_iff mnat ρ' _).mp hhold (.eqn (.var 2) (.var 1)) (by simp))
  simp only [Term.eval_var, h1, h2] at heq
  exact Nat.zero_ne_one heq.2.2

/-- Non-degenerate standing-hypothesis witness (`mnat = 5`, `a = 2`, `b = 0`) showing the
premise of `Nat 6b` is jointly inhabited under the standing machine bound `1 ≤ mnat`. -/
theorem nat6bPrinted_premise_nonvacuous :
    ∃ (mnat : ℕ) (ρ : ℕ → ℕ), 1 ≤ mnat ∧ Program.Holds mnat ρ nat6bPrinted.premise ∧ 1 < ρ 1 := by
  refine ⟨5, fun n ↦ if n = 1 then 2 else 0, by decide, ?_, by decide⟩
  rw [Program.holds_iff]
  intro a ha
  simp only [nat6bPrinted, List.mem_singleton] at ha
  subst ha
  simp [Atom.holds_mult_iff]

/-- Literal printed `Nat 6b` (`paper.md:216–218`) is not valid across all machines `mnat ≥ 1`. -/
theorem nat6bPrinted_not_validForAllMachines : ¬ nat6bPrinted.ValidForAllMachines :=
  fun h ↦ nat6bPrinted_not_valid 2 (by decide) ((IEP.validForAllMachines_iff _).mp h 2 (by decide))

/-- **Validity of repaired `Nat 6b`**: `mult [0 a] [b] ⊢ eqn [b 0] []` (matching Appendix A2
Axiom 24) holds on every machine. -/
theorem nat6bRepaired_valid (mnat : ℕ) : nat6bRepaired.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero, Nat.zero_mul] at h1 ⊢
    exact ⟨h1.2.2.1, Nat.zero_le mnat, h1.2.2.2.symm⟩)

/-- `Nat 7a` is semantically valid on every machine with `1 ≤ mnat`. -/
theorem nat7a_valid (mnat : ℕ) (hm : 1 ≤ mnat) : nat7a.Valid mnat :=
  IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (prem0 hp)
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_one, Nat.one_mul] at h1 ⊢
    exact ⟨hm, h1, h1⟩)

/-- `Nat 7b` is semantically valid on every machine. -/
theorem nat7b_valid (mnat : ℕ) : nat7b.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_one, Nat.one_mul] at h1 ⊢
    exact ⟨h1.2.2.1, h1.2.1, h1.2.2.2.symm⟩)

/-- `Nat 8a` is semantically valid on every machine. -/
theorem nat8a_valid (mnat : ℕ) : nat8a.Valid mnat :=
  IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem2 hp)
    simp only [Term.eval_var] at h1 h2 h3 ⊢
    refine ⟨h1.1, h3.2.2.1, ?_⟩
    rw [← h3.2.2.2, ← Nat.mul_assoc, h1.2.2.2, h2.2.2.2]
    exact h2.2.2.1)

/-- `Nat 8b` is semantically valid on every machine. -/
theorem nat8b_valid (mnat : ℕ) : nat8b.Valid mnat :=
  IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem2 hp)
    simp only [Term.eval_var] at h1 h2 h3 ⊢
    refine ⟨h3.2.2.1, h1.2.1, ?_⟩
    rw [← h3.2.2.2, Nat.mul_assoc, h1.2.2.2, h2.2.2.2]
    exact h2.2.2.1)

/-- `Nat 8c` is semantically valid on every machine. -/
theorem nat8c_valid (mnat : ℕ) : nat8c.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem2 hp)
    have h4 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem3 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var] at h1 h2 h3 h4 ⊢
    refine ⟨h4.2.2.1, h2.2.2.1, ?_⟩
    rw [← h4.2.2.2, ← h3.2.2.2, ← Nat.mul_assoc, h1.2.2.2, h2.2.2.2])

/-- `Nat 9a` is semantically valid on every machine. -/
theorem nat9a_valid (mnat : ℕ) : nat9a.Valid mnat :=
  IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem2 hp)
    have h4 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem3 hp)
    simp only [Term.eval_var] at h1 h2 h3 h4 ⊢
    refine ⟨h3.2.2.1, h4.2.2.1, ?_⟩
    rw [← h3.2.2.2, ← h4.2.2.2, ← Nat.mul_add, h1.2.2.2, h2.2.2.2]
    exact h2.2.2.1)

/-- `Nat 9b` is semantically valid on every machine. -/
theorem nat9b_valid (mnat : ℕ) : nat9b.Valid mnat :=
  IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem2 hp)
    have h4 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem3 hp)
    simp only [Term.eval_var] at h1 h2 h3 h4 ⊢
    refine ⟨h1.1, h4.2.2.1, ?_⟩
    rw [← h4.2.2.2, Nat.mul_add, h1.2.2.2, h2.2.2.2, h3.2.2.2]
    exact h3.2.2.1)

/-- `Nat 9c` is semantically valid on every machine. -/
theorem nat9c_valid (mnat : ℕ) : nat9c.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem2 hp)
    have h4 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem3 hp)
    have h5 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem4 hp)
    rw [Atom.holds_eqn_iff]
    simp only [Term.eval_var] at h1 h2 h3 h4 h5 ⊢
    refine ⟨h5.2.2.1, h2.2.2.1, ?_⟩
    rw [← h5.2.2.2, ← h3.2.2.2, ← h4.2.2.2, ← Nat.mul_add, h1.2.2.2, h2.2.2.2])

/-- `Ord 1` is semantically valid on every machine. -/
theorem ord1_valid (mnat : ℕ) : ord1.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (prem2 hp)
    rw [Atom.holds_lt_iff]
    simp only [Term.eval_var] at h1 h2 h3 ⊢
    exact ⟨h2.2.2.1, h3.2.2.1, by omega⟩)

/-- `Ord 2` is semantically valid on every machine. -/
theorem ord2_valid (mnat : ℕ) : ord2.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_lt_iff mnat ρ _ _).mp (prem1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem2 hp)
    have h4 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (prem3 hp)
    rw [Atom.holds_lt_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 h2 h3 h4 ⊢
    refine ⟨h3.2.2.1, h4.2.2.1, ?_⟩
    rw [← h3.2.2.2, ← h4.2.2.2]
    exact Nat.mul_lt_mul_of_pos_right h1.2.2 h2.2.2)

/-- `Ord 3` is semantically valid on every machine. -/
theorem ord3_valid (mnat : ℕ) : ord3.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (prem0 hp)
    have h2 := (Atom.holds_lt_iff mnat ρ _ _).mp (prem1 hp)
    rw [Atom.holds_lt_iff]
    exact ⟨h1.1, h2.2.1, Nat.lt_trans h1.2.2 h2.2.2⟩)

/-- `Ord 4` (`⊢ lt [0 1] []`) holds if and only if the machine bound satisfies `1 ≤ mnat`. -/
theorem ord4_valid_iff (mnat : ℕ) : ord4.Valid mnat ↔ 1 ≤ mnat := by
  rw [ord4, IEP.valid_atom_iff]
  constructor
  · intro h
    rcases h (fun _ ↦ 0) (Program.holds_nil mnat _) with ⟨ρ', _, hh⟩
    have hlt := (Atom.holds_lt_iff mnat ρ' _ _).mp
      ((Program.holds_iff mnat ρ' _).mp hh (.lt (.cst .zero) (.cst .one)) (by simp))
    simpa using hlt.2.1
  · intro hm
    exact (IEP.valid_atom_iff mnat _ _).mp (IEP.valid_of_holds (fun ρ _ ↦ by
      rw [Atom.holds_lt_iff]
      simp [hm]))

/-- `Ord 5` is semantically valid on every machine. -/
theorem ord5_valid (mnat : ℕ) : ord5.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (prem0 hp)
    rw [Atom.holds_le_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero, ArithConst.eval_one] at h1 ⊢
    exact ⟨by omega, h1.2.1, by omega⟩)

/-- `Ord 6` is semantically valid on every machine. -/
theorem ord6_valid (mnat : ℕ) : ord6.Valid mnat := by
  rw [ord6, IEP.valid_falsum_iff]
  intro ρ hp
  have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (prem0 hp)
  exact Nat.lt_irrefl _ h1.2.2

/-- `Ord 7a` is semantically valid on every machine. -/
theorem ord7a_valid (mnat : ℕ) : ord7a.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (prem0 hp)
    rw [Atom.holds_le_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 ⊢
    exact ⟨Nat.zero_le mnat, h1, Nat.zero_le _⟩)

/-- `Ord 7b` is semantically valid on every machine. -/
theorem ord7b_valid (mnat : ℕ) : ord7b.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (prem0 hp)
    rw [Atom.holds_le_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_mnat] at h1 ⊢
    exact ⟨h1, le_refl mnat, h1⟩)

/-- `Ord 8` is semantically valid on every machine. -/
theorem ord8_valid (mnat : ℕ) : ord8.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (prem0 hp)
    have h2 := (Atom.holds_typen_iff mnat ρ _).mp (prem1 hp)
    rw [Atom.holds_trich_iff]; exact ⟨h1, h2⟩)

/-- Absence of closure for addition on a finite machine `M[mach]` (Section 5, `paper.md:169`):
the closure IEP `typen [a] [], typen [b] [] ⊢ add [a b] [c]` fails for every `mnat ≥ 1`
(witnessed by `a = mnat`, `b = 1`). -/
theorem bounded_add_not_closed (mnat : ℕ) (hm : 1 ≤ mnat) :
    ¬ (IEP.mk [.typen (.var 1), .typen (.var 2)]
        (.atom (.add (.var 1) (.var 2) 3))).Valid mnat := by
  intro hval
  rw [IEP.valid_atom_iff] at hval
  let ρ : ℕ → ℕ := fun v ↦ if v = 1 then mnat else 1
  have hp : Program.Holds mnat ρ [.typen (.var 1), .typen (.var 2)] := by
    rw [Program.holds_iff]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rw [Atom.holds_typen_iff] <;> simp [ρ, hm]
  rcases hval ρ hp with ⟨ρ', hag, hhold⟩
  have h1 : ρ' 1 = mnat := hag 1 (by decide)
  have h2 : ρ' 2 = 1 := hag 2 (by decide)
  have hadd := (Atom.holds_add_iff mnat ρ' (.var 1) (.var 2) 3).mp
    ((Program.holds_iff mnat ρ' _).mp hhold _ (by simp))
  simp only [Term.eval_var, h1, h2] at hadd
  omega

/-- Absence of closure for multiplication on a finite machine `M[mach]` (Section 5,
`paper.md:169`): `typen [a] [], typen [b] [] ⊢ mult [a b] [c]` fails for every `mnat ≥ 2`
(witnessed by `a = mnat`, `b = 2`). -/
theorem bounded_mult_not_closed (mnat : ℕ) (hm : 2 ≤ mnat) :
    ¬ (IEP.mk [.typen (.var 1), .typen (.var 2)]
        (.atom (.mult (.var 1) (.var 2) 3))).Valid mnat := by
  intro hval
  rw [IEP.valid_atom_iff] at hval
  let ρ : ℕ → ℕ := fun v ↦ if v = 1 then mnat else 2
  have hp : Program.Holds mnat ρ [.typen (.var 1), .typen (.var 2)] := by
    rw [Program.holds_iff]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rw [Atom.holds_typen_iff] <;> simp [ρ, hm]
  rcases hval ρ hp with ⟨ρ', hag, hhold⟩
  have h1 : ρ' 1 = mnat := hag 1 (by decide)
  have h2 : ρ' 2 = 2 := hag 2 (by decide)
  have hmul := (Atom.holds_mult_iff mnat ρ' (.var 1) (.var 2) 3).mp
    ((Program.holds_iff mnat ρ' _).mp hhold _ (by simp))
  simp only [Term.eval_var, h1, h2] at hmul
  omega

/-! ### Appendix A1: First-Order Peano Axioms and Derivability of Axiom 7 -/

/-- A model of the Appendix A1 first-order Peano axiomatization (`paper.md:552–575`), carrying
Axioms 1–6 and 8–17 while omitting Axiom 7 (`∀ x, x * 0 = 0`). -/
@[ext]
structure PeanoAxiomsWithout7 (α : Type*) where
  /-- Constant `0`. -/
  zero : α
  /-- Constant `1`. -/
  one : α
  /-- Addition operation `+`. -/
  add : α → α → α
  /-- Multiplication operation `*`. -/
  mul : α → α → α
  /-- Strict order `<`. -/
  lt : α → α → Prop
  /-- Axiom 1: addition is associative. -/
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  /-- Axiom 2: addition is commutative. -/
  add_comm : ∀ x y, add x y = add y x
  /-- Axiom 3: multiplication is associative. -/
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  /-- Axiom 4: multiplication is commutative. -/
  mul_comm : ∀ x y, mul x y = mul y x
  /-- Axiom 5: multiplication distributes over addition. -/
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  /-- Axiom 6: zero is a right identity for addition. -/
  add_zero : ∀ x, add x zero = x
  /-- Axiom 8: one is a right identity for multiplication. -/
  mul_one : ∀ x, mul x one = x
  /-- Axiom 9: `<` is transitive. -/
  lt_trans : ∀ x y z, lt x y → lt y z → lt x z
  /-- Axiom 10: `<` is irreflexive. -/
  lt_irrefl : ∀ x, ¬ lt x x
  /-- Axiom 11: `<` satisfies trichotomy. -/
  lt_trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x
  /-- Axiom 12: `<` is preserved under right addition. -/
  add_lt_add_right : ∀ x y z, lt x y → lt (add x z) (add y z)
  /-- Axiom 13: `<` is preserved under positive right multiplication. -/
  mul_lt_mul_right : ∀ x y z, lt zero z → lt x y → lt (mul x z) (mul y z)
  /-- Axiom 14: larger elements equal smaller plus another element. -/
  exists_add_of_lt : ∀ x y, lt x y → ∃ z, add x z = y
  /-- Axiom 15: `0 < 1`. -/
  zero_lt_one : lt zero one
  /-- Axiom 16: no element lies strictly between `0` and `1`. -/
  one_le_of_zero_lt : ∀ x, lt zero x → lt one x ∨ one = x
  /-- Axiom 17: `0` is the minimum element. -/
  zero_le : ∀ x, lt zero x ∨ zero = x

/-- **Appendix A1 (`paper.md:575`)**: Peano Axiom 7 (`∀ x, x * 0 = 0`) is derivable from the
remaining axioms (specifically Axioms 2, 5, 6, 10, 12, and 17). -/
theorem peano_axiom7_derived {α : Type*} (M : PeanoAxiomsWithout7 α) (x : α) :
    M.mul x M.zero = M.zero := by
  set u := M.mul x M.zero
  have hu_idem : M.add u u = u := by
    calc
      M.add u u = M.mul x (M.add M.zero M.zero) := (M.mul_add x M.zero M.zero).symm
      _ = u := by rw [M.add_zero]
  rcases M.zero_le u with hlt | heq
  · have hlt2 : M.lt (M.add M.zero u) (M.add u u) := M.add_lt_add_right M.zero u u hlt
    rw [M.add_comm M.zero u, M.add_zero u, hu_idem] at hlt2
    exact False.elim (M.lt_irrefl u hlt2)
  · exact heq.symm

/-- Left-multiplication corollary of Appendix A1 Axiom 7 (`0 * x = 0`). -/
theorem peano_zero_mul_derived {α : Type*} (M : PeanoAxiomsWithout7 α) (x : α) :
    M.mul M.zero x = M.zero := by
  rw [M.mul_comm, peano_axiom7_derived]

/-- Unconditional intended-domain witness: `ℕ` satisfies `PeanoAxiomsWithout7`. -/
def natPeanoModel : PeanoAxiomsWithout7 ℕ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  lt := (· < ·)
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  mul_add := Nat.mul_add
  add_zero := Nat.add_zero
  mul_one := Nat.mul_one
  lt_trans := fun _ _ _ ↦ Nat.lt_trans
  lt_irrefl := Nat.lt_irrefl
  lt_trichotomy := fun x y ↦ by omega
  add_lt_add_right := fun _ _ _ h ↦ Nat.add_lt_add_right h _
  mul_lt_mul_right := fun _ _ _ hz hxy ↦ Nat.mul_lt_mul_of_pos_right hxy hz
  exists_add_of_lt := fun x y h ↦ ⟨y - x, by omega⟩
  zero_lt_one := Nat.zero_lt_one
  one_le_of_zero_lt := fun x h ↦ by omega
  zero_le := fun x ↦ by omega

end Papers.arxiv_2405_16613
