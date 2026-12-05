module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Tseitin
public import Papers.arxiv_2402_00542.ProofSystems
public import Papers.arxiv_2402_00542.XorClauses
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Parity Constraints, Reordered Parity (`rPar`), and Random Parity Addition (`rAddPar`)

This module formalizes Section *Parity Problems* (lines 491–551) of `arXiv:2402.00542`:

* **Standard linear parity encoding** (`parityChain`, `parity`, `parityChainOdd`, Definition at
  lines 498–504) together with its exact XOR semantics (`eval_parityChain_eq_true_iff`,
  `exists_eval_parityChain_iff`).
* **Reordered parity (`rPar`)** (Section *Problem 1*, lines 509–522): `RParVar`, `rPar`, its
  unsatisfiability (`rPar_not_satisfiable`), and **Fact 1** (`rPar_tseitin_equiv`,
  `rParEnds_connected`, `rParEnds_degree_eq_three`) identifying `rPar n σ` (`n ≥ 3`) as an
  unsatisfiable 3-regular connected Tseitin formula.
* **Random parity addition (`rAddPar`)** (Section *Problem 2*, lines 532–550 and favorable order at
  lines 887–892): `RAddParVar`, `rAddPar`, `rAddParId`, `favorableOrder`, its unsatisfiability
  (`rAddPar_not_satisfiable`), and **Fact 2** (`rAddPar_tseitin_equiv`, `rAddParEnds_connected`,
  `rAddParEnds_degree_eq_three`) identifying `rAddPar` (when `|A|, |B|, |A ∆ B| ≥ 3`) as an
  unsatisfiable 3-regular connected Tseitin formula.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL Finset

/-! ### Standard Linear CNF Encoding of Parity Constraints -/

section ParityEncoding

variable {V : Type*}

/-- Canonical 2-literal XOR CNF: `(¬p ∨ q) ∧ (p ∨ ¬q)`, holding iff `p ⊕ q = 0`. -/
@[expose] def xor2 (p q : Literal V) : CNF V :=
  [[p.negate, q], [p, q.negate]]

theorem xor2_eq (p q : Literal V) : xor2 p q = [[p.negate, q], [p, q.negate]] := rfl

/-- Semantics of `xor2`. -/
theorem eval_xor2_eq_true_iff (σ : V → Bool) (p q : Literal V) :
    (xor2 p q).eval σ = true ↔ (p.eval σ ^^ q.eval σ) = false := by
  simp only [xor2, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Literal.eval_negate]
  cases Literal.eval σ p <;> cases Literal.eval σ q <;> decide

/-- **Standard linear Tseitin parity chain** (`\parity(X, T, \id)`, Definition at lines 498–504):
for `n ≥ 4`, this is literally
`\xor(x_0, x_1, t_0) ∧ \bigwedge_{j=0}^{n-5} \xor(t_j, x_{j+2}, t_{j+1}) ∧
\xor(t_{n-4}, x_{n-2}, x_{n-1})`. For `n ≤ 3` no Tseitin variables are needed and the canonical
`n`-literal XOR constraint is emitted directly. -/
@[expose] def parityChain : (n : ℕ) → (Fin n → Literal V) → (Fin (n - 3) → V) → CNF V
  | 0, _, _ => []
  | 1, X, _ => [[(X 0).negate]]
  | 2, X, _ => xor2 (X 0) (X 1)
  | 3, X, _ => xor3 (X 0) (X 1) (X 2)
  | m + 4, X, T =>
    xor3 (X 0) (X 1) (T ⟨0, by omega⟩, true) ++
      ((List.finRange m).flatMap fun j =>
        xor3 (T ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
          (T ⟨j.val + 1, by omega⟩, true)) ++
      xor3 (T ⟨m, by omega⟩, true) (X ⟨m + 2, by omega⟩) (X ⟨m + 3, by omega⟩)

theorem parityChain_zero (X : Fin 0 → Literal V) (T : Fin 0 → V) : parityChain 0 X T = [] := rfl
theorem parityChain_one (X : Fin 1 → Literal V) (T : Fin 0 → V) :
    parityChain 1 X T = [[(X 0).negate]] := rfl
theorem parityChain_two (X : Fin 2 → Literal V) (T : Fin 0 → V) :
    parityChain 2 X T = xor2 (X 0) (X 1) := rfl
theorem parityChain_three (X : Fin 3 → Literal V) (T : Fin 0 → V) :
    parityChain 3 X T = xor3 (X 0) (X 1) (X 2) := rfl
theorem parityChain_add_four (m : ℕ) (X : Fin (m + 4) → Literal V) (T : Fin (m + 1) → V) :
    parityChain (m + 4) X T =
      xor3 (X 0) (X 1) (T ⟨0, by omega⟩, true) ++
        ((List.finRange m).flatMap fun j =>
          xor3 (T ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
            (T ⟨j.val + 1, by omega⟩, true)) ++
        xor3 (T ⟨m, by omega⟩, true) (X ⟨m + 2, by omega⟩) (X ⟨m + 3, by omega⟩) := rfl

/-- **Permuted standard linear parity encoding** (`\parity(X, T, \sigma)`, Definition at
lines 498–504): applies `parityChain` to the literals ordered by `σ`. -/
@[expose] def parity (n : ℕ) (X : Fin n → Literal V) (T : Fin (n - 3) → V)
    (σ : Equiv.Perm (Fin n)) : CNF V :=
  parityChain n (X ∘ σ) T

theorem parity_eq (n : ℕ) (X : Fin n → Literal V) (T : Fin (n - 3) → V)
    (σ : Equiv.Perm (Fin n)) : parity n X T σ = parityChain n (X ∘ σ) T := rfl

/-- Flip the last literal of a nonempty ordered tuple of literals. -/
@[expose] def flipLastLit : (n : ℕ) → (Fin n → Literal V) → (Fin n → Literal V)
  | 0, X => X
  | k + 1, X => fun i => if i = Fin.last k then (X i).negate else X i

theorem flipLastLit_succ (k : ℕ) (X : Fin (k + 1) → Literal V) (i : Fin (k + 1)) :
    flipLastLit (k + 1) X i = if i = Fin.last k then (X i).negate else X i := rfl

/-- `flipLastLit` preserves the variable of every literal. -/
theorem flipLastLit_fst {n : ℕ} (X : Fin n → Literal V) (k : Fin n) :
    (flipLastLit n X k).1 = (X k).1 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ r =>
    dsimp only [flipLastLit]
    split_ifs <;> simp [Std.Sat.Literal.negate]

/-- `flipLastLit` flips the polarity of the last literal and preserves all others. -/
theorem flipLastLit_snd {n : ℕ} (X : Fin n → Literal V) (k : Fin n) :
    (flipLastLit n X k).2 = if k.val = n - 1 then !(X k).2 else (X k).2 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ r =>
    dsimp only [flipLastLit]
    by_cases hk : k = Fin.last r
    · subst hk; simp [Std.Sat.Literal.negate]
    · have hne : k.val ≠ r := fun h => hk (Fin.ext h)
      simp [hk, hne]

/-- Odd-parity linear encoding (`parityChainOdd`): flips the last literal when `n ≥ 1`, and emits
the single empty clause `[[]]` when `n = 0` (matching Section *Sorting and Upper Bounds*, line
1055). -/
@[expose] def parityChainOdd : (n : ℕ) → (Fin n → Literal V) → (Fin (n - 3) → V) → CNF V
  | 0, _, _ => [[]]
  | k + 1, X, T => parityChain (k + 1) (flipLastLit (k + 1) X) T

/-- For `1 ≤ n`, `parityChainOdd` is `parityChain` applied to `flipLastLit`. -/
theorem parityChainOdd_eq_flipLastLit {n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → Literal V) (T : Fin (n - 3) → V) :
    parityChainOdd n X T = parityChain n (flipLastLit n X) T := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- Total Boolean XOR of an ordered `n`-tuple of literals under `σ`. -/
def litTupleXor (σ : V → Bool) : (n : ℕ) → (Fin n → Literal V) → Bool
  | 0, _ => false
  | n + 1, X => litTupleXor σ n (fun i => X i.castSucc) ^^ (X (Fin.last n)).eval σ

/-- Prefix XOR agrees with `Finset.sum` over `Bool` (`BooleanRing`). -/
theorem litTupleXor_eq_sum (σ : V → Bool) (n : ℕ) (X : Fin n → Literal V) :
    litTupleXor σ n X = ∑ i : Fin n, (X i).eval σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [litTupleXor, Fin.sum_univ_castSucc, ih]
    rfl

/-- Permuting the literals leaves `litTupleXor` unchanged. -/
theorem litTupleXor_comp_perm (σ : V → Bool) (n : ℕ) (X : Fin n → Literal V)
    (π : Equiv.Perm (Fin n)) :
    litTupleXor σ n (X ∘ π) = litTupleXor σ n X := by
  rw [litTupleXor_eq_sum, litTupleXor_eq_sum]
  exact Equiv.sum_comp π (fun i => (X i).eval σ)

/-- Flipping the last literal of a nonempty tuple negates `litTupleXor`. -/
theorem litTupleXor_flipLastLit (σ : V → Bool) (k : ℕ) (X : Fin (k + 1) → Literal V) :
    litTupleXor σ (k + 1) (flipLastLit (k + 1) X) = !litTupleXor σ (k + 1) X := by
  simp only [litTupleXor, flipLastLit, ↓reduceIte, Literal.eval_negate]
  have hpref : (fun i : Fin k => if i.castSucc = Fin.last k then (X i.castSucc).negate
      else X i.castSucc) = (fun i : Fin k => X i.castSucc) := by
    funext i
    simp [Fin.castSucc_ne_last]
  rw [hpref]
  cases litTupleXor σ k (fun i => X i.castSucc) <;> cases (X (Fin.last k)).eval σ <;> decide

/-- Soundness of `parityChain`: every satisfying assignment forces the total XOR of `X` to be
`false` (`0`). -/
theorem litTupleXor_eq_false_of_eval_parityChain {n : ℕ} {X : Fin n → Literal V}
    {T : Fin (n - 3) → V} {σ : V → Bool}
    (h : (parityChain n X T).eval σ = true) : litTupleXor σ n X = false := by
  match n with
  | 0 => rfl
  | 1 =>
    simp only [parityChain, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Literal.eval_negate, Bool.not_eq_true'] at h
    simpa [litTupleXor] using h
  | 2 =>
    rw [parityChain, eval_xor2_eq_true_iff] at h
    simpa [litTupleXor] using h
  | 3 =>
    rw [parityChain, eval_xor3_eq_true_iff] at h
    simpa [litTupleXor] using h
  | m + 4 =>
    simp only [parityChain, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      List.mem_finRange, true_implies, eval_xor3_eq_true_iff, Literal.eval_mk,
      beq_true] at h
    obtain ⟨⟨hfirst, hmid⟩, hlast⟩ := h
    -- By induction on `k ≤ m`, `σ (T ⟨k, _⟩)` equals the XOR of the first `k + 2` literals.
    have hpref : ∀ (k : ℕ) (hk : k ≤ m),
        σ (T ⟨k, by omega⟩) =
          litTupleXor σ (k + 2) (fun i => X ⟨i.val, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [litTupleXor, Bool.false_xor]
        have h0 : (⟨(Fin.last 0).castSucc.val, by omega⟩ : Fin (m + 4)) = ⟨0, by omega⟩ := rfl
        have h1 : (⟨(Fin.last 1).val, by omega⟩ : Fin (m + 4)) = ⟨1, by omega⟩ := rfl
        rw [h0, h1]
        have hf : ((X ⟨0, by omega⟩).eval σ ^^ (X ⟨1, by omega⟩).eval σ ^^
            σ (T ⟨0, by omega⟩)) = false := by
          simpa using hfirst
        revert hf
        generalize (X ⟨0, by omega⟩).eval σ = a
        generalize (X ⟨1, by omega⟩).eval σ = b
        generalize σ (T ⟨0, by omega⟩) = c
        cases a <;> cases b <;> cases c <;> decide
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hmid ⟨k, by omega⟩
        have hstep' : (σ (T ⟨k, by omega⟩) ^^ (X ⟨k + 2, by omega⟩).eval σ ^^
            σ (T ⟨k + 1, by omega⟩)) = false := hstep
        rw [litTupleXor]
        have heq : (fun i : Fin (k + 2) => X ⟨i.castSucc.val, by omega⟩) =
            (fun i : Fin (k + 2) => X ⟨i.val, by omega⟩) := rfl
        rw [heq, ← hprev]
        have hlast_lit : X ⟨(Fin.last (k + 2)).val, by omega⟩ = X ⟨k + 2, by omega⟩ := rfl
        rw [hlast_lit]
        revert hstep'
        generalize σ (T ⟨k, by omega⟩) = a
        generalize (X ⟨k + 2, by omega⟩).eval σ = b
        generalize σ (T ⟨k + 1, by omega⟩) = c
        cases a <;> cases b <;> cases c <;> decide
    have hm := hpref m le_rfl
    have htotal : litTupleXor σ (m + 4) X =
        (litTupleXor σ (m + 2) (fun i => X ⟨i.val, by omega⟩) ^^
          (X ⟨m + 2, by omega⟩).eval σ ^^ (X ⟨m + 3, by omega⟩).eval σ) := by
      simp only [litTupleXor]
      rfl
    rw [htotal, ← hm]
    exact hlast

/-- Soundness of `parityChainOdd`: every satisfying assignment forces the total XOR of `X` to be
`true` (`1`). -/
theorem litTupleXor_eq_true_of_eval_parityChainOdd {n : ℕ} {X : Fin n → Literal V}
    {T : Fin (n - 3) → V} {σ : V → Bool}
    (h : (parityChainOdd n X T).eval σ = true) : litTupleXor σ n X = true := by
  cases n with
  | zero => simp [parityChainOdd] at h
  | succ k =>
    have h0 := litTupleXor_eq_false_of_eval_parityChain h
    rw [litTupleXor_flipLastLit, Bool.not_eq_false'] at h0
    exact h0

/-- The gate index in `Fin (n - 2)` containing position `k : Fin n` of a parity chain of length
`n ≥ 3`: positions `0, 1` lie in gate `0`, position `k` (`2 ≤ k ≤ n - 2`) lies in gate `k - 1`,
and position `n - 1` lies in gate `n - 3`. -/
def gateOfPos (n : ℕ) (hn : 3 ≤ n) (k : Fin n) : Fin (n - 2) :=
  ⟨min (k.val - 1) (n - 3), by omega⟩

/-- The `g`-th gate (`g : Fin (n - 2)`) of `parityChain n X T` (`n ≥ 3`) expressed as a triple
of literals `(l₁, l₂, l₃)` whose `xor3 l₁ l₂ l₃` block forms that gate. -/
def gateTriple (n : ℕ) (hn : 3 ≤ n) (X : Fin n → Literal V) (T : Fin (n - 3) → V)
    (g : Fin (n - 2)) : Literal V × Literal V × Literal V :=
  match n, hn, X, T, g with
  | 3, _, X, _, _ => (X 0, X 1, X 2)
  | m + 4, _, X, T, g =>
    if h0 : g.val = 0 then
      (X 0, X 1, (T ⟨0, by omega⟩, true))
    else if hlast : g.val = m + 1 then
      ((T ⟨m, by omega⟩, true), X ⟨m + 2, by omega⟩, X ⟨m + 3, by omega⟩)
    else
      ((T ⟨g.val - 1, by omega⟩, true), X ⟨g.val + 1, by omega⟩, (T ⟨g.val, by omega⟩, true))

/-- Membership characterization of `parityChain` (`n ≥ 3`) via `gateTriple`. -/
theorem mem_parityChain_iff_exists_gateTriple {n : ℕ} (hn : 3 ≤ n)
    (X : Fin n → Literal V) (T : Fin (n - 3) → V) (c : Clause V) :
    c ∈ parityChain n X T ↔
      ∃ g : Fin (n - 2),
        let t := gateTriple n hn X T g
        c ∈ xor3 t.1 t.2.1 t.2.2 := by
  match n with
  | 0 | 1 | 2 => omega
  | 3 =>
    constructor
    · intro hc; exact ⟨0, hc⟩
    · rintro ⟨g, hg⟩; exact hg
  | m + 4 =>
    simp only [parityChain, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ((hc | ⟨j, hc⟩) | hc)
      · exact ⟨⟨0, by omega⟩, by simpa [gateTriple] using hc⟩
      · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        have h1 : ¬ j.val + 1 = 0 := by omega
        have h2 : ¬ j.val + 1 = m + 1 := by omega
        dsimp only [gateTriple]
        simp only [h1, h2, ↓reduceDIte]
        have hsub : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 4 - 3)) = ⟨j.val, by omega⟩ := by
          ext; simp
        have hadd : (⟨j.val + 1 + 1, by omega⟩ : Fin (m + 4)) = ⟨j.val + 2, by omega⟩ := by
          ext; simp
        simpa [hsub, hadd] using hc
      · refine ⟨⟨m + 1, by omega⟩, ?_⟩
        have h1 : ¬ m + 1 = 0 := by omega
        dsimp only [gateTriple]
        simp only [h1, ↓reduceDIte]
        exact hc
    · rintro ⟨g, hg⟩
      dsimp only [gateTriple] at hg
      split_ifs at hg with h0 hlast
      · exact Or.inl (Or.inl hg)
      · exact Or.inr hg
      · refine Or.inl (Or.inr ⟨⟨g.val - 1, by omega⟩, ?_⟩)
        have hsub1 : (⟨g.val - 1 + 2, by omega⟩ : Fin (m + 4)) = ⟨g.val + 1, by omega⟩ := by
          ext; dsimp; omega
        have hsub2 : (⟨g.val - 1 + 1, by omega⟩ : Fin (m + 4 - 3)) = ⟨g.val, by omega⟩ := by
          ext; dsimp; omega
        simpa [hsub1, hsub2] using hg

/-- XOR of negated polarities in a `gateTriple` when all input literals are positive (`true`). -/
private theorem gateTriple_xor_pos {m : ℕ} (hm : 3 ≤ m)
    {X : Fin m → Literal V} (hX : ∀ k, (X k).2 = true) (T : Fin (m - 3) → V)
    (g : Fin (m - 2)) :
    let t := gateTriple m hm X T g
    (!t.1.2 ^^ !t.2.1.2 ^^ !t.2.2.2) = false := by
  match m with
  | 0 | 1 | 2 => omega
  | 3 => simp [gateTriple, hX]
  | r + 4 =>
    dsimp only [gateTriple]
    split_ifs <;> simp [hX]

/-- XOR of negated polarities in a `gateTriple` when only the last input literal is negated. -/
private theorem gateTriple_xor_flipLast {m : ℕ} (hm : 3 ≤ m)
    {X : Fin m → Literal V} (hX : ∀ k, (X k).2 = true) (T : Fin (m - 3) → V)
    (g : Fin (m - 2)) :
    let t := gateTriple m hm (flipLastLit m X) T g
    (!t.1.2 ^^ !t.2.1.2 ^^ !t.2.2.2) = decide (g.val = m - 3) := by
  have hs : ∀ k : Fin m, (flipLastLit m X k).2 = !decide (k.val = m - 1) := fun k => by
    rw [flipLastLit_snd, hX k]
    by_cases h : k.val = m - 1 <;> simp [h]
  match m with
  | 0 | 1 | 2 => omega
  | 3 =>
    have hg : g = 0 := Fin.ext (by omega)
    subst hg
    simp [gateTriple, hs]
  | r + 4 =>
    dsimp only [gateTriple]
    split_ifs with h0 hlast
    · simp [hs, h0]
    · simp [hs, hlast]
    · have hglt : g.val < r + 2 := g.isLt
      have hgne2 : g.val ≠ r + 2 := by omega
      have hgne : g.val ≠ r + 1 := hlast
      simp [hs, hgne, hgne2]

end ParityEncoding

/-! ### Problem 1: Reordered Parity (`rPar`) -/

section ReorderedParity

/-- Disjoint variable type for `\rPar(n, \sigma)` (Section *Problem 1*, lines 514–518):
`input i` (`x_i`), `leftTseitin j` (`s_j`), and `rightTseitin j` (`t_j`). -/
inductive RParVar (n : ℕ) where
  /-- Input variable `x_i` (`i : Fin n`). -/
  | input (i : Fin n)
  /-- Left Tseitin variable `s_j` (`j : Fin (n - 3)`). -/
  | leftTseitin (j : Fin (n - 3))
  /-- Right Tseitin variable `t_j` (`j : Fin (n - 3)`). -/
  | rightTseitin (j : Fin (n - 3))
  deriving DecidableEq

/-- `Fintype` instance on `RParVar n` via equivalence with `Fin n ⊕ Fin (n - 3) ⊕ Fin (n - 3)`. -/
def rParVarEquiv (n : ℕ) : RParVar n ≃ Fin n ⊕ Fin (n - 3) ⊕ Fin (n - 3) where
  toFun
    | .input i => Sum.inl i
    | .leftTseitin j => Sum.inr (Sum.inl j)
    | .rightTseitin j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .input i
    | Sum.inr (Sum.inl j) => .leftTseitin j
    | Sum.inr (Sum.inr j) => .rightTseitin j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

/-- `Fintype` instance for `RParVar n`. -/
instance instFintypeRParVar (n : ℕ) : Fintype (RParVar n) :=
  Fintype.ofEquiv _ (rParVarEquiv n).symm

/-- Input literals `X = {x_1, ..., x_n}` of `\rPar(n, \sigma)`. -/
@[expose] def rParX (n : ℕ) : Fin n → Literal (RParVar n) :=
  fun i => (RParVar.input i, true)

theorem rParX_apply (n : ℕ) (i : Fin n) : rParX n i = (RParVar.input i, true) := rfl

/-- Flipped input literals `X' = {x_1, ..., x_{n-1}, \bar{x}_n}` of `\rPar(n, \sigma)`. -/
@[expose] def rParX' (n : ℕ) : Fin n → Literal (RParVar n) :=
  flipLastLit n (rParX n)

theorem rParX'_apply (n : ℕ) (i : Fin n) : rParX' n i = flipLastLit n (rParX n) i := rfl

/-- **Reordered parity formula `\rPar(n, \sigma)`** (Section *Problem 1*, lines 514–518):
`\parity(X, S, \id) ∧ \parity(X', T, \sigma)` for `n ≥ 1`, and `[[]]` for `n = 0`. -/
@[expose] def rPar (n : ℕ) (σ : Equiv.Perm (Fin n)) : CNF (RParVar n) :=
  match n, σ with
  | 0, _ => [[]]
  | k + 1, σ =>
    parity (k + 1) (rParX (k + 1)) RParVar.leftTseitin 1 ++
      parity (k + 1) (rParX' (k + 1)) RParVar.rightTseitin σ

theorem rPar_succ (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    rPar (k + 1) σ = parity (k + 1) (rParX (k + 1)) RParVar.leftTseitin 1 ++
      parity (k + 1) (rParX' (k + 1)) RParVar.rightTseitin σ := rfl

/-- **Fact 1 (Part 1, line 521)**: `\rPar(n, \sigma)` is unsatisfiable for every `n` and `σ`. -/
theorem rPar_not_satisfiable (n : ℕ) (σ : Equiv.Perm (Fin n)) : ¬ (rPar n σ).Satisfiable := by
  cases n with
  | zero =>
    rintro ⟨σ', hσ'⟩
    simp [rPar] at hσ'
  | succ k =>
    rintro ⟨τ, hτ⟩
    simp only [rPar, CNF.eval_append, Bool.and_eq_true, parity] at hτ
    have h1 := litTupleXor_eq_false_of_eval_parityChain hτ.1
    have h2 := litTupleXor_eq_false_of_eval_parityChain hτ.2
    rw [litTupleXor_comp_perm] at h1 h2
    rw [rParX', litTupleXor_flipLastLit] at h2
    rw [h1] at h2
    exact Bool.noConfusion h2

/-- Vertex type of the Tseitin multigraph of `\rPar(n, \sigma)` for `n ≥ 3`: `n - 2` left gates
(`Sum.inl`) and `n - 2` right gates (`Sum.inr`). -/
abbrev RParVertex (n : ℕ) : Type := Fin (n - 2) ⊕ Fin (n - 2)

/-- Endpoint map of the Tseitin multigraph of `\rPar(n, \sigma)` (`n ≥ 3`): each edge
`e : RParVar n` links the exact two gates in which variable `e` appears. -/
def rParEnds (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    RParVar n → Sym2 (RParVertex n)
  | .input i => s(Sum.inl (gateOfPos n hn i), Sum.inr (gateOfPos n hn (σ.symm i)))
  | .leftTseitin j => s(Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩)
  | .rightTseitin j => s(Sum.inr ⟨j.val, by omega⟩, Sum.inr ⟨j.val + 1, by omega⟩)

/-- Value formula for `gateOfPos`. -/
theorem gateOfPos_val (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (gateOfPos n hn i).val = min (i.val - 1) (n - 3) := by rfl

/-- Endpoints of input and Tseitin edges in `rParEnds`. -/
theorem rParEnds_eq (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∀ i, rParEnds n hn σ (.input i) =
      s(Sum.inl (gateOfPos n hn i), Sum.inr (gateOfPos n hn (σ.symm i)))) ∧
    (∀ j, rParEnds n hn σ (.leftTseitin j) =
      s(Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩)) ∧
    (∀ j, rParEnds n hn σ (.rightTseitin j) =
      s(Sum.inr ⟨j.val, by omega⟩, Sum.inr ⟨j.val + 1, by omega⟩)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Charge function of the Tseitin multigraph of `\rPar(n, \sigma)` (`n ≥ 3`): `true` (`1`) at
the unique right gate containing the flipped literal `\bar{x}_n`, and `false` (`0`) elsewhere. -/
def rParCharge (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) : RParVertex n → Bool :=
  fun v => decide (v = Sum.inr (gateOfPos n hn (σ.symm ⟨n - 1, by omega⟩)))

/-- The Tseitin multigraph of `\rPar(n, \sigma)` has no self-loops. -/
theorem rParEnds_loopless (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (e : RParVar n) :
    ¬ (rParEnds n hn σ e).IsDiag := by
  cases e with
  | input i => simp [rParEnds]
  | leftTseitin j =>
    simp only [rParEnds, Sym2.mk_isDiag_iff, Sum.inl.injEq, Fin.ext_iff]
    omega
  | rightTseitin j =>
    simp only [rParEnds, Sym2.mk_isDiag_iff, Sum.inr.injEq, Fin.ext_iff]
    omega

/-- The Tseitin multigraph of `\rPar(n, \sigma)` (`n ≥ 3`) is connected. -/
theorem rParEnds_connected (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (Multigraph.toSimpleGraph (rParEnds n hn σ)).Connected := by
  let G := Multigraph.toSimpleGraph (rParEnds n hn σ)
  have hleft : ∀ a b : Fin (n - 2), G.Reachable (Sum.inl a) (Sum.inl b) := by
    suffices ∀ k : ℕ, ∀ (hk : k < n - 2),
        G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨k, hk⟩) by
      intro a b
      exact (this a.val a.isLt).symm.trans (this b.val b.isLt)
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [Fin.ext_iff], .leftTseitin ⟨k, by omega⟩, ?_⟩
      rfl
  have hright : ∀ a b : Fin (n - 2), G.Reachable (Sum.inr a) (Sum.inr b) := by
    suffices ∀ k : ℕ, ∀ (hk : k < n - 2),
        G.Reachable (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨k, hk⟩) by
      intro a b
      exact (this a.val a.isLt).symm.trans (this b.val b.isLt)
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [Fin.ext_iff], .rightTseitin ⟨k, by omega⟩, ?_⟩
      rfl
  have hbridge : G.Reachable (Sum.inl (gateOfPos n hn ⟨0, by omega⟩))
      (Sum.inr (gateOfPos n hn (σ.symm ⟨0, by omega⟩))) :=
    SimpleGraph.Adj.reachable
      (Multigraph.toSimpleGraph_adj.2 ⟨by simp, .input ⟨0, by omega⟩, rfl⟩)
  refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨Sum.inl ⟨0, by omega⟩⟩⟩
  rintro (a | a) (b | b)
  · exact hleft a b
  · exact (hleft a _).trans (hbridge.trans (hright _ b))
  · exact (hright a _).trans (hbridge.symm.trans (hleft _ b))
  · exact hright a b

/-- Unified gate-incidence matcher for any parity chain of length `m ≥ 3`. -/
private theorem gateTriple_incidence {E : Type*} [DecidableEq E] (m : ℕ) (hm : 3 ≤ m)
    (inp : Fin m → E) (ts : Fin (m - 3) → E)
    (hinp : Function.Injective inp) (hts : Function.Injective ts)
    (hdisj : ∀ k j, inp k ≠ ts j)
    (X : Fin m → Literal E) (hXv : ∀ k, (X k).1 = inp k)
    (g : Fin (m - 2)) (S : Finset E)
    (hS : ∀ e, e ∈ S ↔
      (∃ k : Fin m, gateOfPos m hm k = g ∧ e = inp k) ∨
      (∃ j : Fin (m - 3), (j.val = g.val ∨ j.val + 1 = g.val) ∧ e = ts j)) :
    let t := gateTriple m hm X ts g
    t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1 ∧
    S = {t.1.1, t.2.1.1, t.2.2.1} := by
  match m with
  | 0 | 1 | 2 => omega
  | 3 =>
    have hg : g = 0 := Fin.ext (by omega)
    subst hg
    refine ⟨by simp [gateTriple, hXv, hinp.eq_iff],
      by simp [gateTriple, hXv, hinp.eq_iff],
      by simp [gateTriple, hXv, hinp.eq_iff], ?_⟩
    ext e
    rw [hS e]
    simp only [gateTriple, hXv, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨k, -, rfl⟩ | ⟨j, -, -⟩)
      · fin_cases k <;> simp
      · exact Fin.elim0 j
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨0, Fin.ext (by simp [gateOfPos]), rfl⟩
      · exact Or.inl ⟨1, Fin.ext (by simp [gateOfPos]), rfl⟩
      · exact Or.inl ⟨2, Fin.ext (by simp [gateOfPos]), rfl⟩
  | r + 4 =>
    simp only [gateTriple]
    split_ifs with h0 hlast
    · refine ⟨by simp [hXv, hinp.eq_iff], by simp [hXv, hdisj],
        by simp [hXv, hdisj], ?_⟩
      ext e
      rw [hS e]
      simp only [hXv, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩)
        · have hkval : min (k.val - 1) (r + 1) = 0 := by
            have := congrArg Fin.val hk; simpa [gateOfPos, h0] using this
          have : k.val = 0 ∨ k.val = 1 := by omega
          rcases this with hk0 | hk1
          · exact Or.inl (congrArg inp (Fin.ext hk0))
          · exact Or.inr (Or.inl (congrArg inp (Fin.ext hk1)))
        · have hj0 : j.val = 0 := by omega
          exact Or.inr (Or.inr (congrArg ts (Fin.ext hj0)))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨0, Fin.ext (by simp [gateOfPos, h0]), rfl⟩
        · exact Or.inl ⟨1, Fin.ext (by simp [gateOfPos, h0]), rfl⟩
        · exact Or.inr ⟨⟨0, by omega⟩, Or.inl h0.symm, rfl⟩
    · refine ⟨by simp [hXv, (hdisj _ _).symm], by simp [hXv, (hdisj _ _).symm],
        by simp [hXv, hinp.eq_iff, Fin.ext_iff], ?_⟩
      ext e
      rw [hS e]
      simp only [hXv, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩)
        · have hkval : min (k.val - 1) (r + 1) = r + 1 := by
            have := congrArg Fin.val hk; simpa [gateOfPos, hlast] using this
          have hklt : k.val < r + 4 := k.isLt
          have : k.val = r + 2 ∨ k.val = r + 3 := by omega
          rcases this with hk2 | hk3
          · exact Or.inr (Or.inl (congrArg inp (Fin.ext hk2)))
          · exact Or.inr (Or.inr (congrArg inp (Fin.ext hk3)))
        · have hjlt : j.val < r + 1 := j.isLt
          have hjr : j.val = r := by omega
          exact Or.inl (congrArg ts (Fin.ext hjr))
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨⟨r, by omega⟩, Or.inr (by dsimp; omega), rfl⟩
        · exact Or.inl ⟨⟨r + 2, by omega⟩, Fin.ext (by simp [gateOfPos, hlast]), rfl⟩
        · exact Or.inl ⟨⟨r + 3, by omega⟩, Fin.ext (by simp [gateOfPos, hlast]), rfl⟩
    · refine ⟨by simp [hXv, (hdisj _ _).symm],
        by simp [hts.eq_iff, Fin.ext_iff]; omega, by simp [hXv, hdisj], ?_⟩
      ext e
      rw [hS e]
      simp only [hXv, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩)
        · have hkval : min (k.val - 1) (r + 1) = g.val := by
            have := congrArg Fin.val hk; simpa [gateOfPos] using this
          have hglt : g.val < r + 2 := g.isLt
          have hkeq : k.val = g.val + 1 := by omega
          exact Or.inr (Or.inl (congrArg inp (Fin.ext hkeq)))
        · rcases hj with hj | hj
          · exact Or.inr (Or.inr (congrArg ts (Fin.ext hj)))
          · exact Or.inl (congrArg ts (Fin.ext (by dsimp; omega)))
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨⟨g.val - 1, by omega⟩, Or.inr (by dsimp; omega), rfl⟩
        · exact Or.inl ⟨⟨g.val + 1, by omega⟩,
            Fin.ext (by simp only [gateOfPos]; have := g.isLt; omega), rfl⟩
        · exact Or.inr ⟨⟨g.val, by omega⟩, Or.inl rfl, rfl⟩

/-- Helper identifying the 3 incident edges at a left gate `g` of `rParEnds`. -/
private theorem rParEnds_incidence_left {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (g : Fin (n - 2)) :
    let t := gateTriple n hn (rParX n) RParVar.leftTseitin g
    t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1 ∧
    Multigraph.incidence (rParEnds n hn σ) (Sum.inl g) = {t.1.1, t.2.1.1, t.2.2.1} := by
  refine gateTriple_incidence n hn RParVar.input RParVar.leftTseitin
    (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) (fun _ _ => by simp)
    (rParX n) (fun _ => rfl) g _ fun e => ?_
  rw [Multigraph.mem_incidence, and_iff_left (rParEnds_loopless n hn σ e)]
  cases e with
  | input i =>
    simp only [rParEnds, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false,
      RParVar.input.injEq, and_false, exists_false]
    exact ⟨fun h => ⟨i, h.symm, rfl⟩, fun ⟨k, hk, heq⟩ => by subst heq; exact hk.symm⟩
  | leftTseitin j =>
    simp only [rParEnds, Sym2.mem_iff, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, and_false,
      exists_false, false_or, RParVar.leftTseitin.injEq]
    exact ⟨fun h => ⟨j, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), rfl⟩,
      fun ⟨j', hj, hjj⟩ => by
        have hjeq : j = j' := Fin.ext hjj
        subst hjeq
        exact hj.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  | rightTseitin j => simp [rParEnds]

/-- Helper identifying the 3 incident edges at a right gate `g` of `rParEnds`. -/
private theorem rParEnds_incidence_right {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (g : Fin (n - 2)) :
    let t := gateTriple n hn (rParX' n ∘ σ) RParVar.rightTseitin g
    t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1 ∧
    Multigraph.incidence (rParEnds n hn σ) (Sum.inr g) = {t.1.1, t.2.1.1, t.2.2.1} := by
  refine gateTriple_incidence n hn (fun k => RParVar.input (σ k)) RParVar.rightTseitin
    (fun k₁ k₂ h => σ.injective (by simpa using h)) (fun _ _ h => by simpa using h)
    (fun _ _ => by simp) (rParX' n ∘ σ) (fun k => by
      cases n with
      | zero => exact Fin.elim0 k
      | succ m =>
        dsimp only [Function.comp, rParX', flipLastLit, rParX]
        split_ifs <;> simp [Std.Sat.Literal.negate]) g _ fun e => ?_
  rw [Multigraph.mem_incidence, and_iff_left (rParEnds_loopless n hn σ e)]
  cases e with
  | input i =>
    simp only [rParEnds, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or,
      RParVar.input.injEq, and_false, exists_false, or_false]
    constructor
    · intro h; exact ⟨σ.symm i, h.symm, by simp⟩
    · rintro ⟨k, rfl, rfl⟩; simp
  | leftTseitin j => simp [rParEnds]
  | rightTseitin j =>
    simp only [rParEnds, Sym2.mem_iff, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, and_false,
      exists_false, false_or, RParVar.rightTseitin.injEq]
    exact ⟨fun h => ⟨j, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), rfl⟩,
      fun ⟨j', hj, hjj⟩ => by
        have hjeq : j = j' := Fin.ext hjj
        subst hjeq
        exact hj.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

/-- Every vertex in the Tseitin multigraph of `\rPar(n, \sigma)` (`n ≥ 3`) has degree `3`. -/
theorem rParEnds_degree_eq_three (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (v : RParVertex n) : #(Multigraph.incidence (rParEnds n hn σ) v) = 3 := by
  cases v with
  | inl g =>
    obtain ⟨h12, h13, h23, heq⟩ := rParEnds_incidence_left hn σ g
    rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  | inr g =>
    obtain ⟨h12, h13, h23, heq⟩ := rParEnds_incidence_right hn σ g
    rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- **Fact 1 (Part 2, line 521)**: for `n ≥ 3`, `\rPar(n, \sigma)` is clause-for-clause
set-equivalent to the Tseitin formula `CNF.tseitinFormula (rParEnds n hn σ) (rParCharge n hn σ)`. -/
theorem rPar_tseitin_equiv (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∀ c ∈ rPar n σ,
      ∃ d ∈ CNF.tseitinFormula (rParEnds n hn σ) (rParCharge n hn σ), ClauseEquiv c d) ∧
    (∀ d ∈ CNF.tseitinFormula (rParEnds n hn σ) (rParCharge n hn σ),
      ∃ c ∈ rPar n σ, ClauseEquiv d c) := by
  have hleft_signs : ∀ g : Fin (n - 2),
      let t := gateTriple n hn (rParX n) RParVar.leftTseitin g
      (!t.1.2 ^^ !t.2.1.2 ^^ !t.2.2.2) = rParCharge n hn σ (Sum.inl g) := by
    intro g
    have hch : rParCharge n hn σ (Sum.inl g) = false := by simp [rParCharge]
    rw [hch]
    match n with
    | 0 | 1 | 2 => omega
    | 3 => simp [gateTriple, rParX]
    | m + 4 =>
      simp only [gateTriple]
      split_ifs <;> simp [rParX]
  have hright_signs : ∀ g : Fin (n - 2),
      let t := gateTriple n hn (rParX' n ∘ σ) RParVar.rightTseitin g
      (!t.1.2 ^^ !t.2.1.2 ^^ !t.2.2.2) = rParCharge n hn σ (Sum.inr g) := by
    have hsign : ∀ k : Fin n,
        (rParX' n (σ k)).2 = !decide (k = σ.symm ⟨n - 1, by omega⟩) := by
      intro k
      have hiff : (σ k).val = n - 1 ↔ k = σ.symm ⟨n - 1, by omega⟩ := by
        constructor
        · intro h; exact σ.eq_symm_apply.2 (Fin.ext h)
        · intro h; rw [h, σ.apply_symm_apply]
      rw [rParX', flipLastLit_snd]
      simp only [rParX, hiff]
      split_ifs with h <;> simp [h]
    intro g
    match n, hn, σ, g, hsign with
    | 0, hn, _, _, _ | 1, hn, _, _, _ | 2, hn, _, _, _ => omega
    | 3, hn, σ, g, hsign =>
      have hg : g = 0 := Fin.ext (by omega)
      subst hg
      have hch : rParCharge 3 hn σ (Sum.inr 0) = true := by
        simp [rParCharge, gateOfPos]
      rw [hch]
      simp only [gateTriple, Function.comp, hsign, Bool.not_not]
      have h3 : ∀ q : Fin 3, (decide (0 = q) ^^ decide (1 = q) ^^ decide (2 = q)) = true := by
        intro q; fin_cases q <;> decide
      exact h3 (σ.symm ⟨2, by omega⟩)
    | m + 4, hn, σ, g, hsign =>
      simp only [gateTriple, Function.comp]
      split_ifs with h0 hlast
      · simp only [hsign, Bool.not_not, Bool.not_true, Bool.xor_false, rParCharge, Sum.inr.injEq,
          Fin.ext_iff, gateOfPos]
        rw [h0]
        have hzero : ∀ q : ℕ,
            (decide (0 = q) ^^ decide (1 = q)) = decide (0 = min (q - 1) (m + 1)) := by
          intro q
          by_cases hq0 : q = 0
          · simp [hq0]
          · by_cases hq1 : q = 1
            · simp [hq1]
            · have hne0 : (0 : ℕ) ≠ q := Ne.symm hq0
              have hne1 : (1 : ℕ) ≠ q := Ne.symm hq1
              have hpos : (0 : ℕ) ≠ min (q - 1) (m + 1) := by omega
              simp [hne0, hne1, hpos]
        exact hzero _
      · simp only [hsign, Bool.not_not, Bool.not_true, Bool.false_xor, rParCharge, Sum.inr.injEq,
          Fin.ext_iff, gateOfPos]
        rw [hlast]
        have htop : ∀ q : ℕ, q < m + 4 →
            (decide (m + 2 = q) ^^ decide (m + 3 = q)) =
              decide (m + 1 = min (q - 1) (m + 4 - 3)) := by
          intro q hqlt
          by_cases hq2 : q = m + 2
          · simp [hq2]
          · by_cases hq3 : q = m + 3
            · simp [hq3]
            · have hne2 : m + 2 ≠ q := Ne.symm hq2
              have hne3 : m + 3 ≠ q := Ne.symm hq3
              simp [hne2, hne3]
              omega
        exact htop _ (σ.symm _).isLt
      · simp only [hsign, Bool.not_not, Bool.not_true, Bool.false_xor, Bool.xor_false, rParCharge,
          Sum.inr.injEq, Fin.ext_iff, gateOfPos]
        have hg : g.val < m + 2 := g.isLt
        exact decide_eq_decide.2 (by omega)
  have hrPar_eq : rPar n σ =
      parityChain n (rParX n) RParVar.leftTseitin ++
      parityChain n (rParX' n ∘ σ) RParVar.rightTseitin := by
    cases n with
    | zero => omega
    | succ k => rfl
  constructor
  · intro c hc
    rw [hrPar_eq, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨g, hg⟩ := (mem_parityChain_iff_exists_gateTriple hn _ _ c).1 hc
      obtain ⟨h12, h13, h23, hinc⟩ := rParEnds_incidence_left hn σ g
      have heqv := (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).1 c hg
      obtain ⟨d, hd, hcd⟩ := heqv
      rw [← hinc, hleft_signs g] at hd
      exact ⟨d, CNF.mem_tseitinFormula.2 ⟨Sum.inl g, hd⟩, hcd⟩
    · obtain ⟨g, hg⟩ := (mem_parityChain_iff_exists_gateTriple hn _ _ c).1 hc
      obtain ⟨h12, h13, h23, hinc⟩ := rParEnds_incidence_right hn σ g
      have heqv := (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).1 c hg
      obtain ⟨d, hd, hcd⟩ := heqv
      rw [← hinc, hright_signs g] at hd
      exact ⟨d, CNF.mem_tseitinFormula.2 ⟨Sum.inr g, hd⟩, hcd⟩
  · intro d hd
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hd
    cases v with
    | inl g =>
      obtain ⟨h12, h13, h23, hinc⟩ := rParEnds_incidence_left hn σ g
      rw [hinc, ← hleft_signs g] at hv
      obtain ⟨c, hc, hdc⟩ := (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).2 d hv
      refine ⟨c, ?_, hdc⟩
      rw [hrPar_eq]
      exact List.mem_append_left _ ((mem_parityChain_iff_exists_gateTriple hn _ _ c).2 ⟨g, hc⟩)
    | inr g =>
      obtain ⟨h12, h13, h23, hinc⟩ := rParEnds_incidence_right hn σ g
      rw [hinc, ← hright_signs g] at hv
      obtain ⟨c, hc, hdc⟩ := (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).2 d hv
      refine ⟨c, ?_, hdc⟩
      rw [hrPar_eq]
      exact List.mem_append_right _ ((mem_parityChain_iff_exists_gateTriple hn _ _ c).2 ⟨g, hc⟩)

/-- Resolution refutation size of `\rPar(n, \sigma)` (`n ≥ 3`) equals that of its Tseitin
formula. -/
theorem rPar_refutableInSize_iff_tseitin (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (s : ℕ) :
    (rPar n σ).RefutableInSize s ↔
      (CNF.tseitinFormula (rParEnds n hn σ) (rParCharge n hn σ)).RefutableInSize s :=
  refutableInSize_congr (rPar_tseitin_equiv n hn σ).1 (rPar_tseitin_equiv n hn σ).2

end ReorderedParity

/-! ### Problem 2: Random Parity Addition (`rAddPar`) -/

section RandomParityAddition

/-- Disjoint variable type for `\rAddPar(a, b, \sigma_c)` (Section *Problem 2*, lines 539–546):
input variables `Fin n` plus three disjoint Tseitin variable pools for `A`, `B`, and `A ∆ B`. -/
inductive RAddParVar (n : ℕ) (A B : Finset (Fin n)) where
  /-- Input variable `x_i` (`i : Fin n`). -/
  | input (i : Fin n)
  /-- Tseitin variable for `a` (`S`). -/
  | tseitinA (j : Fin (#A - 3))
  /-- Tseitin variable for `b` (`T`). -/
  | tseitinB (j : Fin (#B - 3))
  /-- Tseitin variable for `c` (`U`). -/
  | tseitinC (j : Fin (#(symmDiff A B) - 3))
  deriving DecidableEq

/-- Edge type of the Tseitin multigraph of `\rAddPar(a, b, \sigma_c)`: only the input variables
appearing in `A ∪ B` (each appearing in exactly two of `A`, `B`, `A ∆ B`) plus the Tseitin
variables of all three chains. -/
inductive RAddParEdge (n : ℕ) (A B : Finset (Fin n)) where
  /-- Active input variable `x_i` with `i ∈ A ∪ B`. -/
  | input (i : ↥(A ∪ B))
  /-- Tseitin variable for `a`. -/
  | tseitinA (j : Fin (#A - 3))
  /-- Tseitin variable for `b`. -/
  | tseitinB (j : Fin (#B - 3))
  /-- Tseitin variable for `c`. -/
  | tseitinC (j : Fin (#(symmDiff A B) - 3))
  deriving DecidableEq

/-- Equivalence placing `RAddParEdge n A B` into a finite sum type. -/
def rAddParEdgeEquiv (n : ℕ) (A B : Finset (Fin n)) :
    RAddParEdge n A B ≃ ↥(A ∪ B) ⊕ Fin (#A - 3) ⊕ Fin (#B - 3) ⊕ Fin (#(symmDiff A B) - 3) where
  toFun
    | .input i => Sum.inl i
    | .tseitinA j => Sum.inr (Sum.inl j)
    | .tseitinB j => Sum.inr (Sum.inr (Sum.inl j))
    | .tseitinC j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl i => .input i
    | Sum.inr (Sum.inl j) => .tseitinA j
    | Sum.inr (Sum.inr (Sum.inl j)) => .tseitinB j
    | Sum.inr (Sum.inr (Sum.inr j)) => .tseitinC j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | (_ | _)) <;> rfl

/-- `Fintype` instance for `RAddParEdge n A B`. -/
instance instFintypeRAddParEdge (n : ℕ) (A B : Finset (Fin n)) :
    Fintype (RAddParEdge n A B) :=
  Fintype.ofEquiv _ (rAddParEdgeEquiv n A B).symm

/-- Canonical injective embedding from active edges `RAddParEdge n A B` into `RAddParVar n A B`. -/
def embedRAddParEdge {n : ℕ} {A B : Finset (Fin n)} : RAddParEdge n A B → RAddParVar n A B
  | .input i => .input i.1
  | .tseitinA j => .tseitinA j
  | .tseitinB j => .tseitinB j
  | .tseitinC j => .tseitinC j

/-- `embedRAddParEdge` is injective. -/
theorem embedRAddParEdge_injective {n : ℕ} {A B : Finset (Fin n)} :
    Function.Injective (embedRAddParEdge (n := n) (A := A) (B := B)) := by
  rintro (⟨a, ha⟩ | a | a | a) (⟨b, hb⟩ | b | b | b) h <;>
    simp only [embedRAddParEdge, RAddParVar.input.injEq, RAddParVar.tseitinA.injEq,
      RAddParVar.tseitinB.injEq, RAddParVar.tseitinC.injEq, reduceCtorEq] at h <;>
    (subst h; rfl)

/-- **Random parity addition formula `\rAddPar(a, b, \sigma_c)`** (Section *Problem 2*,
lines 539–546): conjunction of even-parity linear encodings of `A` (in order `σ_a`) and `B`
(in order `σ_b`) with an odd-parity linear encoding of `A ∆ B` (in order `σ_c`). -/
@[expose] def rAddPar {n : ℕ} (A B : Finset (Fin n))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    CNF (RAddParVar n A B) :=
  parityChain #A (fun k => (RAddParVar.input (σ_a k).1, true)) RAddParVar.tseitinA ++
  parityChain #B (fun k => (RAddParVar.input (σ_b k).1, true)) RAddParVar.tseitinB ++
  parityChainOdd #(symmDiff A B)
    (fun k => (RAddParVar.input (σ_c k).1, true)) RAddParVar.tseitinC

theorem rAddPar_eq {n : ℕ} (A B : Finset (Fin n))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    rAddPar A B σ_a σ_b σ_c =
      parityChain #A (fun k => (RAddParVar.input (σ_a k).1, true)) RAddParVar.tseitinA ++
      parityChain #B (fun k => (RAddParVar.input (σ_b k).1, true)) RAddParVar.tseitinB ++
      parityChainOdd #(symmDiff A B)
        (fun k => (RAddParVar.input (σ_c k).1, true)) RAddParVar.tseitinC := rfl

/-- The canonical increasing ordering `Fin #S ≃ S` (`\id` on `S ⊆ Fin n`). -/
def idOrder {n : ℕ} (S : Finset (Fin n)) : Fin #S ≃ S :=
  (S.orderIsoOfFin rfl).toEquiv

/-- **`\rAddPar(a, b) = \rAddPar(a, b, \id)`** (Section *Problem 2*, line 544). -/
@[expose] def rAddParId {n : ℕ} (A B : Finset (Fin n)) (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) :
    CNF (RAddParVar n A B) :=
  rAddPar A B σ_a σ_b (idOrder (symmDiff A B))

/-- **Favorable ordering `\sigma_c`** (Section *Lower Bounds for Random Parity Addition*,
lines 887–892): lists all elements of `A \ B` in the relative order of `σ_a`, followed by all
elements of `B \ A` in the relative order of `σ_b`. -/
noncomputable def favorableOrder {n : ℕ} (A B : Finset (Fin n))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) : Fin #(symmDiff A B) ≃ ↥(symmDiff A B) := by
  let S₁ : Finset (Fin #A) := Finset.univ.filter fun k => (σ_a k).1 ∈ A \ B
  let S₂ : Finset (Fin #B) := Finset.univ.filter fun k => (σ_b k).1 ∈ B \ A
  have e1 : S₁ ≃ ↥(A \ B) :=
    { toFun := fun k => ⟨(σ_a k.1).1, (Finset.mem_filter.1 k.2).2⟩
      invFun := fun x => ⟨σ_a.symm ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩, by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact x.2⟩
      left_inv := fun k => by ext; simp
      right_inv := fun x => by ext; simp }
  have e2 : S₂ ≃ ↥(B \ A) :=
    { toFun := fun k => ⟨(σ_b k.1).1, (Finset.mem_filter.1 k.2).2⟩
      invFun := fun x => ⟨σ_b.symm ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩, by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact x.2⟩
      left_inv := fun k => by ext; simp
      right_inv := fun x => by ext; simp }
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_sdiff.1 hx2).1
  have hcard : #(A \ B) + #(B \ A) = #(symmDiff A B) := by
    change #(A \ B) + #(B \ A) = #((A \ B) ∪ (B \ A))
    exact (Finset.card_union_of_disjoint hdisj).symm
  have h1 : #S₁ = #(A \ B) := by
    rw [← Fintype.card_coe S₁, ← Fintype.card_coe (A \ B)]
    exact Fintype.card_congr e1
  have h2 : #S₂ = #(B \ A) := by
    rw [← Fintype.card_coe S₂, ← Fintype.card_coe (B \ A)]
    exact Fintype.card_congr e2
  let eSum : ↥(A \ B) ⊕ ↥(B \ A) ≃ ↥(symmDiff A B) :=
    { toFun := Sum.elim
        (fun x => ⟨x.1, Finset.mem_union_left _ x.2⟩)
        (fun x => ⟨x.1, Finset.mem_union_right _ x.2⟩)
      invFun := fun x =>
        if h : x.1 ∈ A \ B then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, (Finset.mem_union.1 x.2).resolve_left h⟩
      left_inv := fun x => by
        cases x with
        | inl x => simp [x.2]
        | inr x =>
          have hnot : x.1 ∉ A \ B := Finset.disjoint_right.1 hdisj x.2
          simp [hnot]
      right_inv := fun x => by
        by_cases h : x.1 ∈ A \ B <;> simp [h] }
  exact (finCongr hcard.symm).trans
    ((finSumFinEquiv).symm.trans
      ((Equiv.sumCongr ((S₁.orderIsoOfFin h1).toEquiv.trans e1)
        ((S₂.orderIsoOfFin h2).toEquiv.trans e2)).trans eSum))

/-- **Fact 2 (Part 1, line 549)**: `\rAddPar(a, b, \sigma_c)` is unsatisfiable for every `A, B`
and every choice of orderings `σ_a, σ_b, σ_c`. -/
theorem rAddPar_not_satisfiable {n : ℕ} (A B : Finset (Fin n))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    ¬ (rAddPar A B σ_a σ_b σ_c).Satisfiable := by
  rintro ⟨τ, hτ⟩
  simp only [rAddPar, CNF.eval_append, Bool.and_eq_true] at hτ
  have hA := litTupleXor_eq_false_of_eval_parityChain hτ.1.1
  have hB := litTupleXor_eq_false_of_eval_parityChain hτ.1.2
  have hC := litTupleXor_eq_true_of_eval_parityChainOdd hτ.2
  rw [litTupleXor_eq_sum] at hA hB hC
  let f : Fin n → Bool := fun i => τ (.input i)
  have hsum : ∀ (S : Finset (Fin n)) (π : Fin #S ≃ S),
      (∑ k : Fin #S, Literal.eval τ (RAddParVar.input (π k).1, true)) = parityOn S f := by
    intro S π
    rw [parityOn_eq_sum]
    have h1 : (∑ k : Fin #S, Literal.eval τ (RAddParVar.input (π k).1, true)) =
        ∑ x : S, f x.1 := by
      simpa [f, Literal.eval] using Equiv.sum_comp π (fun x : S => f x.1)
    rw [h1, Finset.sum_coe_sort]
  rw [hsum A σ_a] at hA
  rw [hsum B σ_b] at hB
  rw [hsum (symmDiff A B) σ_c] at hC
  rw [parityOn_symmDiff, hA, hB] at hC
  exact Bool.false_ne_true hC

/-- Vertex type of the Tseitin multigraph of `\rAddPar(a, b, \sigma_c)` when
`3 ≤ #A, 3 ≤ #B, 3 ≤ #(symmDiff A B)`. -/
abbrev RAddParVertex {n : ℕ} (A B : Finset (Fin n)) : Type :=
  Fin (#A - 2) ⊕ Fin (#B - 2) ⊕ Fin (#(symmDiff A B) - 2)

/-- Endpoint map of the Tseitin multigraph of `\rAddPar(a, b, \sigma_c)` when all three chains
have at least 3 variables. -/
def rAddParEnds {n : ℕ} (A B : Finset (Fin n))
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    RAddParEdge n A B → Sym2 (RAddParVertex A B)
  | .input i =>
    if ha : i.1 ∈ A then
      if hb : i.1 ∈ B then
        s(Sum.inl (gateOfPos #A hA (σ_a.symm ⟨i.1, ha⟩)),
          Sum.inr (Sum.inl (gateOfPos #B hB (σ_b.symm ⟨i.1, hb⟩))))
      else
        have hc : i.1 ∈ symmDiff A B := Finset.mem_symmDiff.2 (Or.inl ⟨ha, hb⟩)
        s(Sum.inl (gateOfPos #A hA (σ_a.symm ⟨i.1, ha⟩)),
          Sum.inr (Sum.inr (gateOfPos #(symmDiff A B) hC (σ_c.symm ⟨i.1, hc⟩))))
    else
      have hb : i.1 ∈ B := (Finset.mem_union.1 i.2).resolve_left ha
      have hc : i.1 ∈ symmDiff A B := Finset.mem_symmDiff.2 (Or.inr ⟨hb, ha⟩)
      s(Sum.inr (Sum.inl (gateOfPos #B hB (σ_b.symm ⟨i.1, hb⟩))),
        Sum.inr (Sum.inr (gateOfPos #(symmDiff A B) hC (σ_c.symm ⟨i.1, hc⟩))))
  | .tseitinA j => s(Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩)
  | .tseitinB j => s(Sum.inr (Sum.inl ⟨j.val, by omega⟩), Sum.inr (Sum.inl ⟨j.val + 1, by omega⟩))
  | .tseitinC j => s(Sum.inr (Sum.inr ⟨j.val, by omega⟩), Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩))

/-- Endpoints of an `A ∩ B` input edge in `rAddParEnds`. -/
theorem rAddParEnds_input_inter {n : ℕ} {A B : Finset (Fin n)} {hA hB hC} {σ_a σ_b σ_c}
    {i : ↥(A ∪ B)} (ha : i.1 ∈ A) (hb : i.1 ∈ B) :
    rAddParEnds A B hA hB hC σ_a σ_b σ_c (.input i) =
      s(Sum.inl (gateOfPos #A hA (σ_a.symm ⟨i.1, ha⟩)),
        Sum.inr (Sum.inl (gateOfPos #B hB (σ_b.symm ⟨i.1, hb⟩)))) := by
  simp [rAddParEnds, ha, hb]

/-- Endpoints of an `A \ B` input edge in `rAddParEnds`. -/
theorem rAddParEnds_input_left {n : ℕ} {A B : Finset (Fin n)} {hA hB hC} {σ_a σ_b σ_c}
    {i : ↥(A ∪ B)} (ha : i.1 ∈ A) (hb : i.1 ∉ B) :
    rAddParEnds A B hA hB hC σ_a σ_b σ_c (.input i) =
      s(Sum.inl (gateOfPos #A hA (σ_a.symm ⟨i.1, ha⟩)),
        Sum.inr (Sum.inr (gateOfPos #(symmDiff A B) hC
          (σ_c.symm ⟨i.1, Finset.mem_symmDiff.2 (Or.inl ⟨ha, hb⟩)⟩)))) := by
  simp [rAddParEnds, ha, hb]

/-- Endpoints of a `B \ A` input edge in `rAddParEnds`. -/
theorem rAddParEnds_input_right {n : ℕ} {A B : Finset (Fin n)} {hA hB hC} {σ_a σ_b σ_c}
    {i : ↥(A ∪ B)} (ha : i.1 ∉ A) (hb : i.1 ∈ B) :
    rAddParEnds A B hA hB hC σ_a σ_b σ_c (.input i) =
      s(Sum.inr (Sum.inl (gateOfPos #B hB (σ_b.symm ⟨i.1, hb⟩))),
        Sum.inr (Sum.inr (gateOfPos #(symmDiff A B) hC
          (σ_c.symm ⟨i.1, Finset.mem_symmDiff.2 (Or.inr ⟨hb, ha⟩)⟩)))) := by
  simp [rAddParEnds, ha]

/-- Endpoints of Tseitin edges in `rAddParEnds`. -/
theorem rAddParEnds_tseitin {n : ℕ} {A B : Finset (Fin n)} {hA hB hC} {σ_a σ_b σ_c} :
    (∀ j, rAddParEnds A B hA hB hC σ_a σ_b σ_c (.tseitinA j) =
      s(Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩)) ∧
    (∀ j, rAddParEnds A B hA hB hC σ_a σ_b σ_c (.tseitinB j) =
      s(Sum.inr (Sum.inl ⟨j.val, by omega⟩), Sum.inr (Sum.inl ⟨j.val + 1, by omega⟩))) ∧
    (∀ j, rAddParEnds A B hA hB hC σ_a σ_b σ_c (.tseitinC j) =
      s(Sum.inr (Sum.inr ⟨j.val, by omega⟩), Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩))) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Charge function of the Tseitin multigraph of `\rAddPar`: `true` at the unique last gate of
chain `C` (containing the flipped literal), and `false` elsewhere. -/
def rAddParCharge {n : ℕ} (A B : Finset (Fin n)) (hC : 3 ≤ #(symmDiff A B)) :
    RAddParVertex A B → Bool :=
  fun v => decide (v = Sum.inr (Sum.inr ⟨#(symmDiff A B) - 3, by omega⟩))

/-- The Tseitin multigraph of `\rAddPar` has no self-loops. -/
theorem rAddParEnds_loopless {n : ℕ} (A B : Finset (Fin n))
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B))
    (e : RAddParEdge n A B) : ¬ (rAddParEnds A B hA hB hC σ_a σ_b σ_c e).IsDiag := by
  cases e with
  | input i =>
    dsimp only [rAddParEnds]
    split_ifs <;> simp
  | tseitinA j =>
    simp only [rAddParEnds, Sym2.mk_isDiag_iff, Sum.inl.injEq, Fin.ext_iff]; omega
  | tseitinB j =>
    simp only [rAddParEnds, Sym2.mk_isDiag_iff, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
  | tseitinC j =>
    simp only [rAddParEnds, Sym2.mk_isDiag_iff, Sum.inr.injEq, Fin.ext_iff]; omega

/-- The Tseitin multigraph of `\rAddPar` is connected whenever `3 ≤ #A`, `3 ≤ #B`, and
`3 ≤ #(symmDiff A B)`. -/
theorem rAddParEnds_connected {n : ℕ} (A B : Finset (Fin n))
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    (Multigraph.toSimpleGraph (rAddParEnds A B hA hB hC σ_a σ_b σ_c)).Connected := by
  let G := Multigraph.toSimpleGraph (rAddParEnds A B hA hB hC σ_a σ_b σ_c)
  have hpathA : ∀ a b : Fin (#A - 2), G.Reachable (Sum.inl a) (Sum.inl b) := by
    suffices ∀ k (hk : k < #A - 2), G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨k, hk⟩) by
      intro a b; exact (this a.val a.isLt).symm.trans (this b.val b.isLt)
    intro k; induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (Multigraph.toSimpleGraph_adj.2 ⟨by simp [Fin.ext_iff], .tseitinA ⟨k, by omega⟩, rfl⟩))
  have hpathB : ∀ a b : Fin (#B - 2), G.Reachable (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) := by
    suffices ∀ k (hk : k < #B - 2),
        G.Reachable (Sum.inr (Sum.inl ⟨0, by omega⟩)) (Sum.inr (Sum.inl ⟨k, hk⟩)) by
      intro a b; exact (this a.val a.isLt).symm.trans (this b.val b.isLt)
    intro k; induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (Multigraph.toSimpleGraph_adj.2 ⟨by simp [Fin.ext_iff], .tseitinB ⟨k, by omega⟩, rfl⟩))
  have hpathC : ∀ a b : Fin (#(symmDiff A B) - 2),
      G.Reachable (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) := by
    suffices ∀ k (hk : k < #(symmDiff A B) - 2),
        G.Reachable (Sum.inr (Sum.inr ⟨0, by omega⟩)) (Sum.inr (Sum.inr ⟨k, hk⟩)) by
      intro a b; exact (this a.val a.isLt).symm.trans (this b.val b.isLt)
    intro k; induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (Multigraph.toSimpleGraph_adj.2 ⟨by simp [Fin.ext_iff], .tseitinC ⟨k, by omega⟩, rfl⟩))
  -- Build cross-layer reachability between layers A, B, C using nonemptiness of A, B, C.
  have hAB_of_inter : ∀ i, i ∈ A → i ∈ B →
      G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inr (Sum.inl ⟨0, by omega⟩)) := fun i ha hb => by
    have hadj : G.Adj (Sum.inl (gateOfPos #A hA (σ_a.symm ⟨i, ha⟩)))
        (Sum.inr (Sum.inl (gateOfPos #B hB (σ_b.symm ⟨i, hb⟩)))) :=
      Multigraph.toSimpleGraph_adj.2 ⟨by simp, .input ⟨i, Finset.mem_union_left _ ha⟩, by
        simp [rAddParEnds, ha, hb]⟩
    exact (hpathA _ _).trans (hadj.reachable.trans (hpathB _ _))
  have hAC_of_sdiff : ∀ i, i ∈ A → i ∉ B →
      G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inr (Sum.inr ⟨0, by omega⟩)) := fun i ha hnb => by
    have hc : i ∈ symmDiff A B := Finset.mem_symmDiff.2 (Or.inl ⟨ha, hnb⟩)
    have hadj : G.Adj (Sum.inl (gateOfPos #A hA (σ_a.symm ⟨i, ha⟩)))
        (Sum.inr (Sum.inr (gateOfPos #(symmDiff A B) hC (σ_c.symm ⟨i, hc⟩)))) :=
      Multigraph.toSimpleGraph_adj.2 ⟨by simp, .input ⟨i, Finset.mem_union_left _ ha⟩, by
        simp [rAddParEnds, ha, hnb]⟩
    exact (hpathA _ _).trans (hadj.reachable.trans (hpathC _ _))
  have hBC_of_sdiff : ∀ i, i ∉ A → i ∈ B →
      G.Reachable (Sum.inr (Sum.inl ⟨0, by omega⟩)) (Sum.inr (Sum.inr ⟨0, by omega⟩)) :=
    fun i hna hb => by
    have hc : i ∈ symmDiff A B := Finset.mem_symmDiff.2 (Or.inr ⟨hb, hna⟩)
    have hadj : G.Adj (Sum.inr (Sum.inl (gateOfPos #B hB (σ_b.symm ⟨i, hb⟩))))
        (Sum.inr (Sum.inr (gateOfPos #(symmDiff A B) hC (σ_c.symm ⟨i, hc⟩)))) :=
      Multigraph.toSimpleGraph_adj.2 ⟨by simp, .input ⟨i, Finset.mem_union_right _ hb⟩, by
        simp [rAddParEnds, hna]⟩
    exact (hpathB _ _).trans (hadj.reachable.trans (hpathC _ _))
  have hreach_all : G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inr (Sum.inl ⟨0, by omega⟩)) ∧
      G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inr (Sum.inr ⟨0, by omega⟩)) := by
    obtain ⟨iA, hiA⟩ := Finset.card_pos.1 (by omega : 0 < #A)
    obtain ⟨iB, hiB⟩ := Finset.card_pos.1 (by omega : 0 < #B)
    obtain ⟨iC, hiC⟩ := Finset.card_pos.1 (by omega : 0 < #(symmDiff A B))
    rcases Finset.mem_symmDiff.1 hiC with ⟨hCA, hCB⟩ | ⟨hCB, hCA⟩
    · have hAC := hAC_of_sdiff iC hCA hCB
      by_cases hiBA : iB ∈ A
      · exact ⟨hAB_of_inter iB hiBA hiB, hAC⟩
      · exact ⟨hAC.trans (hBC_of_sdiff iB hiBA hiB).symm, hAC⟩
    · have hBC := hBC_of_sdiff iC hCA hCB
      by_cases hiAB : iA ∈ B
      · have hAB := hAB_of_inter iA hiA hiAB
        exact ⟨hAB, hAB.trans hBC⟩
      · have hAC := hAC_of_sdiff iA hiA hiAB
        exact ⟨hAC.trans hBC.symm, hAC⟩
  refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨Sum.inl ⟨0, by omega⟩⟩⟩
  have hto0 : ∀ v : RAddParVertex A B, G.Reachable (Sum.inl ⟨0, by omega⟩) v := by
    rintro (a | (b | c))
    · exact hpathA _ a
    · exact hreach_all.1.trans (hpathB _ b)
    · exact hreach_all.2.trans (hpathC _ c)
  intro u v
  exact (hto0 u).symm.trans (hto0 v)

/-- Generic incidence characterization for any one of the three chains of `rAddParEnds`. -/
private theorem rAddParEnds_incidence_chain {n : ℕ} {A B : Finset (Fin n)}
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    (∀ g : Fin (#A - 2),
      let t := gateTriple #A hA
        (fun k => (RAddParEdge.input ⟨(σ_a k).1, Finset.mem_union_left _ (σ_a k).2⟩, true))
        RAddParEdge.tseitinA g
      t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1 ∧
      Multigraph.incidence (rAddParEnds A B hA hB hC σ_a σ_b σ_c) (Sum.inl g) =
        {t.1.1, t.2.1.1, t.2.2.1}) ∧
    (∀ g : Fin (#B - 2),
      let t := gateTriple #B hB
        (fun k => (RAddParEdge.input ⟨(σ_b k).1, Finset.mem_union_right _ (σ_b k).2⟩, true))
        RAddParEdge.tseitinB g
      t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1 ∧
      Multigraph.incidence (rAddParEnds A B hA hB hC σ_a σ_b σ_c) (Sum.inr (Sum.inl g)) =
        {t.1.1, t.2.1.1, t.2.2.1}) ∧
    (∀ g : Fin (#(symmDiff A B) - 2),
      let Xc : Fin #(symmDiff A B) → Literal (RAddParEdge n A B) :=
        flipLastLit #(symmDiff A B) fun k =>
          (RAddParEdge.input ⟨(σ_c k).1, by
            rcases Finset.mem_symmDiff.1 (σ_c k).2 with ⟨ha, _⟩ | ⟨hb, _⟩
            · exact Finset.mem_union_left _ ha
            · exact Finset.mem_union_right _ hb⟩, true)
      let t := gateTriple #(symmDiff A B) hC Xc RAddParEdge.tseitinC g
      t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1 ∧
      Multigraph.incidence (rAddParEnds A B hA hB hC σ_a σ_b σ_c) (Sum.inr (Sum.inr g)) =
        {t.1.1, t.2.1.1, t.2.2.1}) := by
  -- Prove each of the 3 layers cleanly using `gateTriple_incidence`.
  have h_in_layerA : ∀ (e : RAddParEdge n A B) (g : Fin (#A - 2)),
      e ∈ Multigraph.incidence (rAddParEnds A B hA hB hC σ_a σ_b σ_c) (Sum.inl g) ↔
        (∃ k : Fin #A, gateOfPos #A hA k = g ∧
          e = RAddParEdge.input ⟨(σ_a k).1, Finset.mem_union_left _ (σ_a k).2⟩) ∨
        (∃ j : Fin (#A - 3), (j.val = g.val ∨ j.val + 1 = g.val) ∧
          e = RAddParEdge.tseitinA j) := by
    intro e g
    rw [Multigraph.mem_incidence, and_iff_left (rAddParEnds_loopless A B hA hB hC σ_a σ_b σ_c e)]
    cases e with
    | input i =>
      dsimp only [rAddParEnds]
      split_ifs with ha hb
      · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false, RAddParEdge.input.injEq,
          Subtype.ext_iff, and_false, exists_false]
        exact ⟨fun hg => ⟨σ_a.symm ⟨i.1, ha⟩, hg.symm, by simp⟩,
          fun ⟨k, hkg, hk⟩ => by rw [← hkg, show (⟨i.1, ha⟩ : A) = σ_a k from Subtype.ext hk,
            σ_a.symm_apply_apply]⟩
      · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false, RAddParEdge.input.injEq,
          Subtype.ext_iff, and_false, exists_false]
        exact ⟨fun hg => ⟨σ_a.symm ⟨i.1, ha⟩, hg.symm, by simp⟩,
          fun ⟨k, hkg, hk⟩ => by rw [← hkg, show (⟨i.1, ha⟩ : A) = σ_a k from Subtype.ext hk,
            σ_a.symm_apply_apply]⟩
      · simp only [Sym2.mem_iff, reduceCtorEq, or_self, false_iff, not_or, not_exists, not_and]
        exact ⟨fun k _ hk => ha ((by simpa [RAddParEdge.input.injEq, Subtype.ext_iff] using hk :
          i.1 = (σ_a k).1) ▸ (σ_a k).2), fun _ _ h => by simp at h⟩
    | tseitinA j =>
      simp only [rAddParEnds, Sym2.mem_iff, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, and_false,
        exists_false, false_or, RAddParEdge.tseitinA.injEq]
      exact ⟨fun h => ⟨j, h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm), rfl⟩,
        fun ⟨j', hj, hjj⟩ => (Fin.ext hjj) ▸ hj.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
    | tseitinB j => simp [rAddParEnds]
    | tseitinC j => simp [rAddParEnds]
  have h_in_layerB : ∀ (e : RAddParEdge n A B) (g : Fin (#B - 2)),
      e ∈ Multigraph.incidence (rAddParEnds A B hA hB hC σ_a σ_b σ_c) (Sum.inr (Sum.inl g)) ↔
        (∃ k : Fin #B, gateOfPos #B hB k = g ∧
          e = RAddParEdge.input ⟨(σ_b k).1, Finset.mem_union_right _ (σ_b k).2⟩) ∨
        (∃ j : Fin (#B - 3), (j.val = g.val ∨ j.val + 1 = g.val) ∧
          e = RAddParEdge.tseitinB j) := by
    intro e g
    rw [Multigraph.mem_incidence, and_iff_left (rAddParEnds_loopless A B hA hB hC σ_a σ_b σ_c e)]
    cases e with
    | input i =>
      dsimp only [rAddParEnds]
      split_ifs with ha hb
      · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, false_or,
          RAddParEdge.input.injEq, Subtype.ext_iff, and_false, exists_false, or_false]
        exact ⟨fun hg => ⟨σ_b.symm ⟨i.1, hb⟩, hg.symm, by simp⟩,
          fun ⟨k, hkg, hk⟩ => by rw [← hkg, show (⟨i.1, hb⟩ : B) = σ_b k from Subtype.ext hk,
            σ_b.symm_apply_apply]⟩
      · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, or_self, false_iff, not_or,
          not_exists, not_and]
        exact ⟨fun k _ hk => hb ((by simpa [RAddParEdge.input.injEq, Subtype.ext_iff] using hk :
          i.1 = (σ_b k).1) ▸ (σ_b k).2), fun _ _ h => by simp at h⟩
      · have hb' : i.1 ∈ B := (Finset.mem_union.1 i.2).resolve_left ha
        simp only [Sym2.mem_iff, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false,
          RAddParEdge.input.injEq, Subtype.ext_iff, and_false, exists_false]
        exact ⟨fun hg => ⟨σ_b.symm ⟨i.1, hb'⟩, hg.symm, by simp⟩,
          fun ⟨k, hkg, hk⟩ => by rw [← hkg, show (⟨i.1, hb'⟩ : B) = σ_b k from Subtype.ext hk,
            σ_b.symm_apply_apply]⟩
    | tseitinA j => simp [rAddParEnds]
    | tseitinB j =>
      simp only [rAddParEnds, Sym2.mem_iff, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff,
        reduceCtorEq, and_false, exists_false, false_or, RAddParEdge.tseitinB.injEq]
      exact ⟨fun h => ⟨j, h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm), rfl⟩,
        fun ⟨j', hj, hjj⟩ => (Fin.ext hjj) ▸ hj.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
    | tseitinC j => simp [rAddParEnds]
  have h_in_layerC : ∀ (e : RAddParEdge n A B) (g : Fin (#(symmDiff A B) - 2)),
      e ∈ Multigraph.incidence (rAddParEnds A B hA hB hC σ_a σ_b σ_c) (Sum.inr (Sum.inr g)) ↔
        (∃ k : Fin #(symmDiff A B), gateOfPos #(symmDiff A B) hC k = g ∧
          e = RAddParEdge.input ⟨(σ_c k).1, by
            rcases Finset.mem_symmDiff.1 (σ_c k).2 with ⟨ha, _⟩ | ⟨hb, _⟩
            · exact Finset.mem_union_left _ ha
            · exact Finset.mem_union_right _ hb⟩) ∨
        (∃ j : Fin (#(symmDiff A B) - 3), (j.val = g.val ∨ j.val + 1 = g.val) ∧
          e = RAddParEdge.tseitinC j) := by
    intro e g
    rw [Multigraph.mem_incidence, and_iff_left (rAddParEnds_loopless A B hA hB hC σ_a σ_b σ_c e)]
    cases e with
    | input i =>
      dsimp only [rAddParEnds]
      split_ifs with ha hb
      · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, or_self, false_iff, not_or,
          not_exists, not_and]
        refine ⟨fun k _ hk => ?_, fun _ _ h => by simp at h⟩
        have hmem := (by simpa [RAddParEdge.input.injEq, Subtype.ext_iff] using hk :
          i.1 = (σ_c k).1) ▸ (σ_c k).2
        rw [Finset.mem_symmDiff] at hmem; tauto
      · have hc : i.1 ∈ symmDiff A B := Finset.mem_symmDiff.2 (Or.inl ⟨ha, hb⟩)
        simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or,
          RAddParEdge.input.injEq, Subtype.ext_iff, and_false, exists_false, or_false]
        exact ⟨fun hg => ⟨σ_c.symm ⟨i.1, hc⟩, hg.symm, by simp⟩,
          fun ⟨k, hkg, hk⟩ => by rw [← hkg, show (⟨i.1, hc⟩ : ↥(symmDiff A B)) = σ_c k from
            Subtype.ext hk, σ_c.symm_apply_apply]⟩
      · have hc : i.1 ∈ symmDiff A B :=
          Finset.mem_symmDiff.2 (Or.inr ⟨(Finset.mem_union.1 i.2).resolve_left ha, ha⟩)
        simp only [Sym2.mem_iff, Sum.inr.injEq, reduceCtorEq, false_or,
          RAddParEdge.input.injEq, Subtype.ext_iff, and_false, exists_false, or_false]
        exact ⟨fun hg => ⟨σ_c.symm ⟨i.1, hc⟩, hg.symm, by simp⟩,
          fun ⟨k, hkg, hk⟩ => by rw [← hkg, show (⟨i.1, hc⟩ : ↥(symmDiff A B)) = σ_c k from
            Subtype.ext hk, σ_c.symm_apply_apply]⟩
    | tseitinA j => simp [rAddParEnds]
    | tseitinB j => simp [rAddParEnds]
    | tseitinC j =>
      simp only [rAddParEnds, Sym2.mem_iff, Sum.inr.injEq, Fin.ext_iff,
        reduceCtorEq, and_false, exists_false, false_or, RAddParEdge.tseitinC.injEq]
      exact ⟨fun h => ⟨j, h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm), rfl⟩,
        fun ⟨j', hj, hjj⟩ => (Fin.ext hjj) ▸ hj.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
  refine ⟨fun g => gateTriple_incidence #A hA
      (fun k => RAddParEdge.input ⟨(σ_a k).1, Finset.mem_union_left _ (σ_a k).2⟩)
      RAddParEdge.tseitinA
      (fun k₁ k₂ h => σ_a.injective (Subtype.ext (by simpa [RAddParEdge.input.injEq] using h)))
      (fun _ _ h => by simpa using h) (fun _ _ => by simp)
      _ (fun _ => rfl) g _ (fun e => h_in_layerA e g),
    fun g => gateTriple_incidence #B hB
      (fun k => RAddParEdge.input ⟨(σ_b k).1, Finset.mem_union_right _ (σ_b k).2⟩)
      RAddParEdge.tseitinB
      (fun k₁ k₂ h => σ_b.injective (Subtype.ext (by simpa [RAddParEdge.input.injEq] using h)))
      (fun _ _ h => by simpa using h) (fun _ _ => by simp)
      _ (fun _ => rfl) g _ (fun e => h_in_layerB e g),
    fun g => gateTriple_incidence #(symmDiff A B) hC
      (fun k => RAddParEdge.input ⟨(σ_c k).1, by
        rcases Finset.mem_symmDiff.1 (σ_c k).2 with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ hb⟩)
      RAddParEdge.tseitinC
      (fun k₁ k₂ h => σ_c.injective (Subtype.ext (by simpa [RAddParEdge.input.injEq] using h)))
      (fun _ _ h => by simpa using h) (fun _ _ => by simp)
      _ (fun k => flipLastLit_fst _ k) g _ (fun e => h_in_layerC e g)⟩

/-- Every vertex in the Tseitin multigraph of `\rAddPar` (`|A|, |B|, |A ∆ B| ≥ 3`) has degree
exactly `3`. -/
theorem rAddParEnds_degree_eq_three {n : ℕ} (A B : Finset (Fin n))
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B))
    (v : RAddParVertex A B) :
    #(Multigraph.incidence (rAddParEnds A B hA hB hC σ_a σ_b σ_c) v) = 3 := by
  obtain ⟨hLA, hLB, hLC⟩ := rAddParEnds_incidence_chain hA hB hC σ_a σ_b σ_c
  rcases v with g | (g | g)
  · obtain ⟨h12, h13, h23, heq⟩ := hLA g
    rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · obtain ⟨h12, h13, h23, heq⟩ := hLB g
    rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · obtain ⟨h12, h13, h23, heq⟩ := hLC g
    rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- **Fact 2 (Part 2, line 549)**: when `3 ≤ #A`, `3 ≤ #B`, and `3 ≤ #(symmDiff A B)`,
`\rAddPar(a, b, \sigma_c)` is clause-for-clause set-equivalent to the relabeled Tseitin formula
`(CNF.tseitinFormula (rAddParEnds ...) (rAddParCharge ...)).relabel embedRAddParEdge`. -/
theorem rAddPar_tseitin_equiv {n : ℕ} (A B : Finset (Fin n))
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    let φT := (CNF.tseitinFormula (rAddParEnds A B hA hB hC σ_a σ_b σ_c)
      (rAddParCharge A B hC)).relabel embedRAddParEdge
    (∀ c ∈ rAddPar A B σ_a σ_b σ_c, ∃ d ∈ φT, ClauseEquiv c d) ∧
    (∀ d ∈ φT, ∃ c ∈ rAddPar A B σ_a σ_b σ_c, ClauseEquiv d c) := by
  let ends := rAddParEnds A B hA hB hC σ_a σ_b σ_c
  let χ := rAddParCharge A B hC
  let Xa : Fin #A → Literal (RAddParEdge n A B) :=
    fun k => (RAddParEdge.input ⟨(σ_a k).1, Finset.mem_union_left _ (σ_a k).2⟩, true)
  let Xb : Fin #B → Literal (RAddParEdge n A B) :=
    fun k => (RAddParEdge.input ⟨(σ_b k).1, Finset.mem_union_right _ (σ_b k).2⟩, true)
  let Xc : Fin #(symmDiff A B) → Literal (RAddParEdge n A B) :=
    flipLastLit #(symmDiff A B) fun k =>
      (RAddParEdge.input ⟨(σ_c k).1, by
        rcases Finset.mem_symmDiff.1 (σ_c k).2 with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ hb⟩, true)
  let φE : CNF (RAddParEdge n A B) :=
    parityChain #A Xa RAddParEdge.tseitinA ++
    parityChain #B Xb RAddParEdge.tseitinB ++
    parityChain #(symmDiff A B) Xc RAddParEdge.tseitinC
  have hrel_parity : ∀ (m : ℕ) (hm : 3 ≤ m) (X : Fin m → Literal (RAddParEdge n A B))
      (T : Fin (m - 3) → RAddParEdge n A B),
      (parityChain m X T).relabel embedRAddParEdge =
        parityChain m (fun k => (embedRAddParEdge (X k).1, (X k).2)) (embedRAddParEdge ∘ T) := by
    intro m hm X T
    match m with
    | 0 | 1 | 2 => omega
    | 3 => exact relabel_xor3 embedRAddParEdge _ _ _
    | r + 4 =>
      simp only [parityChain, CNF.relabel, List.map_append, List.map_flatMap]
      congr 1
      · congr 1
        · exact relabel_xor3 embedRAddParEdge _ _ _
        · refine List.flatMap_congr fun j _ => ?_
          exact relabel_xor3 embedRAddParEdge _ _ _
      · exact relabel_xor3 embedRAddParEdge _ _ _
  have hrelabel_eq : φE.relabel embedRAddParEdge = rAddPar A B σ_a σ_b σ_c := by
    have hc_eq : parityChainOdd #(symmDiff A B)
        (fun k => (RAddParVar.input (σ_c k).1, true)) RAddParVar.tseitinC =
        parityChain #(symmDiff A B)
          (fun k => (embedRAddParEdge (Xc k).1, (Xc k).2))
          (embedRAddParEdge ∘ RAddParEdge.tseitinC) := by
      rw [parityChainOdd_eq_flipLastLit (by omega)]
      congr 1
      funext k
      apply Prod.ext
      · rw [flipLastLit_fst, flipLastLit_fst]; rfl
      · rw [flipLastLit_snd, flipLastLit_snd]
    simp only [φE, CNF.relabel, List.map_append, rAddPar]
    rw [show (parityChain #A Xa RAddParEdge.tseitinA).map (Clause.relabel embedRAddParEdge) =
          parityChain #A (fun k => (RAddParVar.input (σ_a k).1, true)) RAddParVar.tseitinA from
          hrel_parity #A hA Xa RAddParEdge.tseitinA,
        show (parityChain #B Xb RAddParEdge.tseitinB).map (Clause.relabel embedRAddParEdge) =
          parityChain #B (fun k => (RAddParVar.input (σ_b k).1, true)) RAddParVar.tseitinB from
          hrel_parity #B hB Xb RAddParEdge.tseitinB,
        show (parityChain #(symmDiff A B) Xc RAddParEdge.tseitinC).map
            (Clause.relabel embedRAddParEdge) = _ from
          hrel_parity #(symmDiff A B) hC Xc RAddParEdge.tseitinC, ← hc_eq]
  -- Now prove `φE` is clause-for-clause set-equivalent to `CNF.tseitinFormula ends χ`!
  obtain ⟨hLA, hLB, hLC⟩ := rAddParEnds_incidence_chain hA hB hC σ_a σ_b σ_c
  have hsignA : ∀ g : Fin (#A - 2),
      let t := gateTriple #A hA Xa RAddParEdge.tseitinA g
      (!t.1.2 ^^ !t.2.1.2 ^^ !t.2.2.2) = χ (Sum.inl g) := fun g =>
    (gateTriple_xor_pos hA (fun _ => rfl) RAddParEdge.tseitinA g).trans (by simp [χ, rAddParCharge])
  have hsignB : ∀ g : Fin (#B - 2),
      let t := gateTriple #B hB Xb RAddParEdge.tseitinB g
      (!t.1.2 ^^ !t.2.1.2 ^^ !t.2.2.2) = χ (Sum.inr (Sum.inl g)) := fun g =>
    (gateTriple_xor_pos hB (fun _ => rfl) RAddParEdge.tseitinB g).trans (by simp [χ, rAddParCharge])
  have hsignC : ∀ g : Fin (#(symmDiff A B) - 2),
      let t := gateTriple #(symmDiff A B) hC Xc RAddParEdge.tseitinC g
      (!t.1.2 ^^ !t.2.1.2 ^^ !t.2.2.2) = χ (Sum.inr (Sum.inr g)) := fun g =>
    (gateTriple_xor_flipLast hC (X := fun k =>
      (RAddParEdge.input ⟨(σ_c k).1, (Finset.mem_symmDiff.1 (σ_c k).2).elim
        (fun h => Finset.mem_union_left _ h.1) (fun h => Finset.mem_union_right _ h.1)⟩, true))
      (fun _ => rfl) RAddParEdge.tseitinC g).trans (by simp [χ, rAddParCharge, Fin.ext_iff])
  have hE_equiv :
      (∀ c ∈ φE, ∃ d ∈ CNF.tseitinFormula ends χ, ClauseEquiv c d) ∧
      (∀ d ∈ CNF.tseitinFormula ends χ, ∃ c ∈ φE, ClauseEquiv d c) := by
    refine ⟨fun c hc => ?_, fun d hd => ?_⟩
    · simp only [φE, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨g, hg⟩ := (mem_parityChain_iff_exists_gateTriple hA _ _ c).1 hc
        obtain ⟨h12, h13, h23, hinc⟩ := hLA g
        obtain ⟨d, hd, hcd⟩ := (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).1 c hg
        exact ⟨d, CNF.mem_tseitinFormula.2 ⟨Sum.inl g, hinc ▸ hsignA g ▸ hd⟩, hcd⟩
      · obtain ⟨g, hg⟩ := (mem_parityChain_iff_exists_gateTriple hB _ _ c).1 hc
        obtain ⟨h12, h13, h23, hinc⟩ := hLB g
        obtain ⟨d, hd, hcd⟩ := (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).1 c hg
        exact ⟨d, CNF.mem_tseitinFormula.2 ⟨Sum.inr (Sum.inl g), hinc ▸ hsignB g ▸ hd⟩, hcd⟩
      · obtain ⟨g, hg⟩ := (mem_parityChain_iff_exists_gateTriple hC _ _ c).1 hc
        obtain ⟨h12, h13, h23, hinc⟩ := hLC g
        obtain ⟨d, hd, hcd⟩ := (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).1 c hg
        exact ⟨d, CNF.mem_tseitinFormula.2 ⟨Sum.inr (Sum.inr g), hinc ▸ hsignC g ▸ hd⟩, hcd⟩
    · obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hd
      rcases v with g | (g | g)
      · obtain ⟨h12, h13, h23, hinc⟩ := hLA g
        obtain ⟨c, hc, hdc⟩ :=
          (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).2 d (hinc ▸ hsignA g ▸ hv)
        exact ⟨c, List.mem_append_left _ (List.mem_append_left _
          ((mem_parityChain_iff_exists_gateTriple hA _ _ c).2 ⟨g, hc⟩)), hdc⟩
      · obtain ⟨h12, h13, h23, hinc⟩ := hLB g
        obtain ⟨c, hc, hdc⟩ :=
          (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).2 d (hinc ▸ hsignB g ▸ hv)
        exact ⟨c, List.mem_append_left _ (List.mem_append_right _
          ((mem_parityChain_iff_exists_gateTriple hB _ _ c).2 ⟨g, hc⟩)), hdc⟩
      · obtain ⟨h12, h13, h23, hinc⟩ := hLC g
        obtain ⟨c, hc, hdc⟩ :=
          (xor3_clauseEquiv_parityOnEq h12 h13 h23 _ _ _).2 d (hinc ▸ hsignC g ▸ hv)
        exact ⟨c, List.mem_append_right _
          ((mem_parityChain_iff_exists_gateTriple hC _ _ c).2 ⟨g, hc⟩), hdc⟩
  have hrel_equiv : ∀ {c d : Clause (RAddParEdge n A B)}, ClauseEquiv c d →
      ClauseEquiv (c.relabel embedRAddParEdge) (d.relabel embedRAddParEdge) := fun hcd =>
    clauseEquiv_iff.2 fun l => by
      simpa only [Clause.relabel, List.mem_map] using
        exists_congr fun l' => and_congr_left fun _ => hcd.mem_iff l'
  rw [← hrelabel_eq]
  refine ⟨fun c hc => ?_, fun d hd => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc; obtain ⟨d₀, hd₀, hcd⟩ := hE_equiv.1 c₀ hc₀
    exact ⟨d₀.relabel embedRAddParEdge, List.mem_map.2 ⟨d₀, hd₀, rfl⟩, hrel_equiv hcd⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd; obtain ⟨c₀, hc₀, hdc⟩ := hE_equiv.2 d₀ hd₀
    exact ⟨c₀.relabel embedRAddParEdge, List.mem_map.2 ⟨c₀, hc₀, rfl⟩, hrel_equiv hdc⟩

/-- Resolution refutation size of `\rAddPar(a, b, \sigma_c)` (`|A|, |B|, |A ∆ B| ≥ 3`) is at
least that of its Tseitin formula. -/
theorem rAddPar_refutableInSize_imp_tseitin {n : ℕ} (A B : Finset (Fin n))
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B))
    {s : ℕ} (hs : (rAddPar A B σ_a σ_b σ_c).RefutableInSize s) :
    (CNF.tseitinFormula (rAddParEnds A B hA hB hC σ_a σ_b σ_c)
      (rAddParCharge A B hC)).RefutableInSize s := by
  have hrel := refutableInSize_of_forall_clauseEquiv
    (rAddPar_tseitin_equiv A B hA hB hC σ_a σ_b σ_c).1 hs
  exact CNF.RefutableInSize.of_relabel embedRAddParEdge_injective hrel

end RandomParityAddition

end Papers.arxiv_2402_00542
