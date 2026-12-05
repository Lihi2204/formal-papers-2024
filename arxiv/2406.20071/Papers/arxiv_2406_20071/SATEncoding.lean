module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yameen Ajani, Curtis Bright, "SAT and
   Lattice Reduction for Integer Factorization", arXiv:2406.20071,
   https://arxiv.org/abs/2406.20071, DOI: https://doi.org/10.1145/3666000.3669712. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply
public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Computability.RAM.Cost
public import CslibFrontier.Crypto.Computational.Factoring.PollardRho
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2406_20071.CoppersmithLattice
public import Papers.arxiv_2406_20071.LowExponentRSA
import CslibFrontier.Foundations.Data.BitString.BitVec
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# SAT Factoring Encoding and Programmatic Coppersmith Clauses (`arXiv:2406.20071`, §§2.3 & 4)

Formalizes the Boolean satisfiability encoding of integer factorization (§4.1), the soundness of
Coppersmith-derived blocking clauses in programmatic SAT
(§4.2), and the soundness of fixing the certified upper bits of `d` in
the low public exponent RSA encoding (§4.3, `main.tex:718-726`) from Yameen Ajani and Curtis
Bright, *SAT and Lattice Reduction for Integer Factorization* (`arXiv:2406.20071`).

## Main definitions

* `Papers.arxiv_2406_20071.halfAdderCNF` and `Papers.arxiv_2406_20071.fullAdderCNF`:
  Tseytin CNF encodings of binary half and full adders (§4.1, `main.tex:522-529`).
* `Papers.arxiv_2406_20071.factoringCNF`: Tseytin CNF encoding of `p * q = N` for `k`-bit odd
  factors with arbitrary leaked bits, built directly from `Cslib.Circuits.Boolean.Modular.multiply`
  and `Cslib.Circuits.Boolean.tseitinCNF` (§4.1, `main.tex:508-544`).
* `Papers.arxiv_2406_20071.lowBitBlockingClause`: conflict clause ruling out an inconsistent
  low-bit assignment of `p` when Coppersmith's method fails (§4.2, `main.tex:612-622`).
* `Papers.arxiv_2406_20071.fixedHighBitsCNF`: unit clauses fixing the upper `l` bits of an
  `n`-bit decryption-exponent variable block to `d̃` (§4.3, `main.tex:722-724`).

## Main results

* `Papers.arxiv_2406_20071.eval_halfAdderCNF_iff` and
  `Papers.arxiv_2406_20071.halfAdder_arith`: semantic and arithmetic correctness of the half
  adder Tseytin clauses (`main.tex:526-529`).
* `Papers.arxiv_2406_20071.eval_fullAdderCNF_iff` and
  `Papers.arxiv_2406_20071.fullAdder_arith`: semantic and arithmetic correctness of the full
  adder Tseytin clauses (`main.tex:522`).
* `Papers.arxiv_2406_20071.satisfiable_factoringCNF_iff`: exact equisatisfiability between
  `factoringCNF k N knownP knownQ` and the existence of `k`-bit odd factors `p * q = N`
  consistent with `knownP` and `knownQ` (`main.tex:508-544`).
* `Papers.arxiv_2406_20071.coppersmith_blockingClause_sound` and
  `Papers.arxiv_2406_20071.factoringCNF_cons_blockingClause_satisfiable`: programmatic SAT +
  Coppersmith blocking-clause soundness (`main.tex:597-622`).
* `Papers.arxiv_2406_20071.lowExp_highBits_clauses_sound`: soundness of fixing the certified
  upper bits of `d` to `d̃` via Lemma 1(b) (`main.tex:722-724`).
-/

public section

namespace Papers.arxiv_2406_20071

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Modular
open Cslib.Crypto Cslib.Logic.PL Cslib.RAM

/-! ### Section 4.1: Half Adder and Full Adder Tseytin Encodings -/

/-- Tseytin CNF encoding of a binary half adder (`s ↔ x ⊕ y`, `c ↔ x ∧ y`)
(§4.1, `main.tex:526-529`). -/
@[expose] def halfAdderCNF {V : Type*} (x y s c : V) : CNF V :=
  [ [(s, false), (x, true), (y, true)],
    [(s, false), (x, false), (y, false)],
    [(s, true), (x, false), (y, true)],
    [(s, true), (x, true), (y, false)],
    [(c, false), (x, true)],
    [(c, false), (y, true)],
    [(c, true), (x, false), (y, false)] ]

/-- Exact Boolean characterization of `halfAdderCNF`: an assignment satisfies `halfAdderCNF` iff
`s = x ⊕ y` and `c = x ∧ y` (§4.1, `main.tex:528-529`). -/
theorem eval_halfAdderCNF_iff {V : Type*} (x y s c : V) (σ : V → Bool) :
    (halfAdderCNF x y s c).eval σ = true ↔
      σ s = xor (σ x) (σ y) ∧ σ c = (σ x && σ y) := by
  simp only [halfAdderCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ x <;> cases σ y <;> cases σ s <;> cases σ c <;> decide

/-- Arithmetic correctness of the Tseytin half adder: `x + y = s + 2 * c`
(§4.1, `main.tex:526-529`). -/
theorem halfAdder_arith {V : Type*} {x y s c : V} {σ : V → Bool}
    (h : (halfAdderCNF x y s c).eval σ = true) :
    (σ x).toNat + (σ y).toNat = (σ s).toNat + 2 * (σ c).toNat := by
  obtain ⟨hs, hc⟩ := (eval_halfAdderCNF_iff x y s c σ).1 h
  rw [hs, hc]
  cases σ x <;> cases σ y <;> decide

/-- Tseytin CNF encoding of a binary full adder (`s ↔ x ⊕ y ⊕ cin`,
`cout ↔ (x ∧ y) ∨ (x ∧ cin) ∨ (y ∧ cin)`) (§4.1, `main.tex:522`). -/
@[expose] def fullAdderCNF {V : Type*} (x y cin s cout : V) : CNF V :=
  [ [(s, false), (x, true), (y, true), (cin, true)],
    [(s, true), (x, false), (y, true), (cin, true)],
    [(s, true), (x, true), (y, false), (cin, true)],
    [(s, false), (x, false), (y, false), (cin, true)],
    [(s, true), (x, true), (y, true), (cin, false)],
    [(s, false), (x, false), (y, true), (cin, false)],
    [(s, false), (x, true), (y, false), (cin, false)],
    [(s, true), (x, false), (y, false), (cin, false)],
    [(cout, true), (x, false), (y, false)],
    [(cout, true), (x, false), (cin, false)],
    [(cout, true), (y, false), (cin, false)],
    [(cout, false), (x, true), (y, true)],
    [(cout, false), (x, true), (cin, true)],
    [(cout, false), (y, true), (cin, true)] ]

/-- Exact Boolean characterization of `fullAdderCNF` (§4.1, `main.tex:522`). -/
theorem eval_fullAdderCNF_iff {V : Type*} (x y cin s cout : V) (σ : V → Bool) :
    (fullAdderCNF x y cin s cout).eval σ = true ↔
      σ s = xor (xor (σ x) (σ y)) (σ cin) ∧
      σ cout = ((σ x && σ y) || (σ x && σ cin) || (σ y && σ cin)) := by
  simp only [fullAdderCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ x <;> cases σ y <;> cases σ cin <;> cases σ s <;> cases σ cout <;> decide

/-- Arithmetic correctness of the Tseytin full adder: `x + y + cin = s + 2 * cout`
(§4.1, `main.tex:522`). -/
theorem fullAdder_arith {V : Type*} {x y cin s cout : V} {σ : V → Bool}
    (h : (fullAdderCNF x y cin s cout).eval σ = true) :
    (σ x).toNat + (σ y).toNat + (σ cin).toNat = (σ s).toNat + 2 * (σ cout).toNat := by
  obtain ⟨hs, hc⟩ := (eval_fullAdderCNF_iff x y cin s cout σ).1 h
  rw [hs, hc]
  cases σ x <;> cases σ y <;> cases σ cin <;> decide

/-! ### Section 4.1: Multiplier-Circuit SAT Encoding of Factoring -/

private theorem testBit_val_equivFin {w : ℕ} (x : BitString w) (i : ℕ) :
    (BitString.equivFin w x : ℕ).testBit i = if h : i < w then x ⟨i, h⟩ else false := by
  by_cases h : i < w
  · rw [← toNat_equivBitVec_eq_equivFin, BitVec.testBit_toNat]
    simp [h]
  · simp only [h, ↓reduceDIte]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (BitString.equivFin w x).isLt
        (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt h)))

private theorem equivFin_of_testBit {w m : ℕ} (hm : m < 2 ^ w) :
    (BitString.equivFin w (fun i : Fin w => m.testBit i.val) : ℕ) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_val_equivFin]
  by_cases hi : i < w
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hi)))).symm

/-- **SAT Factoring CNF** (§4.1, `main.tex:508-544`):
encodes `p * q = N` for equal-bitlength `k`-bit odd factors `p, q` with known leaked bits
`knownP` and `knownQ`. Built from the `2k`-bit Boolean multiplier circuit
`Cslib.Circuits.Boolean.Modular.multiply (2 * k)` via `tseitinCNF`, with:
* inputs `0, …, k - 1` encoding the `k` bits of `p` (and `k, …, 2k - 1` fixed to `false`);
* inputs `2k, …, 3k - 1` encoding the `k` bits of `q` (and `3k, …, 4k - 1` fixed to `false`);
* unit clauses fixing `p₀ = q₀ = 1` (oddness) and `p_{k-1} = q_{k-1} = 1` (bitlength `k`);
* unit clauses fixing the `2k` output wires of `multiply (2 * k)` to the bits of `N`;
* unit clauses fixing every leaked bit in `knownP` and `knownQ`. -/
@[expose] def factoringCNF (k N : ℕ) (knownP knownQ : List (ℕ × Bool)) : CNF ℕ :=
  let c := Modular.multiply (2 * k)
  let padP : CNF ℕ := (List.finRange k).map fun i => unitClause (k + i.val, false)
  let padQ : CNF ℕ := (List.finRange k).map fun i => unitClause (3 * k + i.val, false)
  let outN : CNF ℕ := (List.finRange (2 * k)).map fun j =>
    unitClause ((c.outputs j).toNat, N.testBit j.val)
  let opt : CNF ℕ :=
    [ unitClause (0, true), unitClause (2 * k, true),
      unitClause (k - 1, true), unitClause (2 * k + (k - 1), true) ]
  let leakP : CNF ℕ := knownP.map fun ib => unitClause (ib.1, ib.2)
  let leakQ : CNF ℕ := knownQ.map fun ib => unitClause (2 * k + ib.1, ib.2)
  tseitinCNF (2 * k + 2 * k) c.code.1 ++ padP ++ padQ ++ outN ++ opt ++ leakP ++ leakQ

/-- Characterization of satisfying assignments of `factoringCNF k N knownP knownQ`
(§4.1, `main.tex:508-544`). -/
theorem eval_factoringCNF_iff {k N : ℕ} {knownP knownQ : List (ℕ × Bool)}
    (hk : 2 ≤ k) (hN : N < 2 ^ (2 * k))
    (hkp : ∀ ib ∈ knownP, ib.1 < k) (hkq : ∀ ib ∈ knownQ, ib.1 < k)
    (σ : ℕ → Bool) :
    (factoringCNF k N knownP knownQ).eval σ = true →
      let p : ℕ := BitString.equivFin k (fun i : Fin k => σ i.val)
      let q : ℕ := BitString.equivFin k (fun i : Fin k => σ (2 * k + i.val))
      bitLength p = k ∧ bitLength q = k ∧ Odd p ∧ Odd q ∧ p * q = N ∧
        (∀ ib ∈ knownP, p.testBit ib.1 = ib.2) ∧
        (∀ ib ∈ knownQ, q.testBit ib.1 = ib.2) := by
  intro hsat
  set c := Modular.multiply (2 * k)
  have hcode := (Circuit.isSome_ofCode_iff (n := 2 * k + 2 * k) (m := 2 * k) (code := c.code)).1
    (by simp [Circuit.ofCode_code])
  simp only [factoringCNF, CNF.eval_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨⟨⟨⟨⟨htseitin, hpadP⟩, hpadQ⟩, houtN⟩, hopt⟩, hleakP⟩, hleakQ⟩
  have hwire := (eval_tseitinCNF_eq_true_iff_evalCode hcode.1 σ).1 htseitin
  have hpadP' : ∀ i : Fin k, σ (k + i.val) = false := by
    rw [CNF.eval_map_eq_true_iff] at hpadP
    intro i
    simpa [eval_unitClause, Literal.eval_eq_true_iff] using hpadP i (List.mem_finRange i)
  have hpadQ' : ∀ i : Fin k, σ (3 * k + i.val) = false := by
    rw [CNF.eval_map_eq_true_iff] at hpadQ
    intro i
    simpa [eval_unitClause, Literal.eval_eq_true_iff] using hpadQ i (List.mem_finRange i)
  have houtN' : ∀ j : Fin (2 * k), σ (c.outputs j).toNat = N.testBit j.val := by
    rw [CNF.eval_map_eq_true_iff] at houtN
    intro j
    simpa [eval_unitClause, Literal.eval_eq_true_iff] using houtN j (List.mem_finRange j)
  have hopt' : σ 0 = true ∧ σ (2 * k) = true ∧ σ (k - 1) = true ∧ σ (2 * k + (k - 1)) = true := by
    simpa [CNF.eval_cons, CNF.eval_nil, eval_unitClause, Literal.eval_eq_true_iff] using hopt
  have hleakP' : ∀ ib ∈ knownP, σ ib.1 = ib.2 := by
    rw [CNF.eval_map_eq_true_iff] at hleakP
    intro ib hib
    simpa [eval_unitClause, Literal.eval_eq_true_iff] using hleakP ib hib
  have hleakQ' : ∀ ib ∈ knownQ, σ (2 * k + ib.1) = ib.2 := by
    rw [CNF.eval_map_eq_true_iff] at hleakQ
    intro ib hib
    simpa [eval_unitClause, Literal.eval_eq_true_iff] using hleakQ ib hib
  let a : BitString (2 * k) := fun i => σ i.val
  let b : BitString (2 * k) := fun i => σ (2 * k + i.val)
  let pBit : BitString k := fun i => σ i.val
  let qBit : BitString k := fun i => σ (2 * k + i.val)
  set p : ℕ := (BitString.equivFin k pBit : ℕ)
  set q : ℕ := (BitString.equivFin k qBit : ℕ)
  have ha_eq : (BitString.equivFin (2 * k) a : ℕ) = p := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_val_equivFin, testBit_val_equivFin]
    by_cases hik : i < k
    · have hi2 : i < 2 * k := by omega
      simp [hik, hi2, a, pBit]
    · by_cases hi2 : i < 2 * k
      · simp only [hik, hi2, ↓reduceDIte, a]
        have hidx : k + (i - k) = i := by omega
        simpa [hidx] using hpadP' ⟨i - k, by omega⟩
      · simp [hik, hi2]
  have hb_eq : (BitString.equivFin (2 * k) b : ℕ) = q := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_val_equivFin, testBit_val_equivFin]
    by_cases hik : i < k
    · have hi2 : i < 2 * k := by omega
      simp [hik, hi2, b, qBit]
    · by_cases hi2 : i < 2 * k
      · simp only [hik, hi2, ↓reduceDIte, b]
        have hidx : 3 * k + (i - k) = 2 * k + i := by omega
        simpa [hidx] using hpadQ' ⟨i - k, by omega⟩
      · simp [hik, hi2]
  have happ : (fun i : Fin (2 * k + 2 * k) => σ i.val) = Fin.append a b := by
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp [a]
    · rw [Fin.append_right]
      rfl
  have hout_eval : ∀ j : Fin (2 * k),
      c.eval interpretation (Fin.append a b) j = N.testBit j.val := by
    intro j
    rw [Circuit.eval_eq_evalOutput, evalOutput, ← happ]
    have hlt : (c.outputs j).toNat < 2 * k + 2 * k + c.code.1.length := by
      simpa using hcode.2.2 _ (by simp [Circuit.code])
    rw [← hwire (c.outputs j).toNat hlt, houtN' j]
  have hval_out :
      (BitString.equivFin (2 * k) (c.eval interpretation (Fin.append a b)) : ℕ) = N := by
    have hfn : c.eval interpretation (Fin.append a b) = fun j : Fin (2 * k) => N.testBit j.val :=
      funext hout_eval
    rw [hfn]
    exact equivFin_of_testBit hN
  have hp_lt : p < 2 ^ k := (BitString.equivFin k pBit).isLt
  have hq_lt : q < 2 ^ k := (BitString.equivFin k qBit).isLt
  have hpq_lt : p * q < 2 ^ (2 * k) := by
    calc
      p * q < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hp_lt hq_lt
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  have hpq_eq_N : p * q = N := by
    have hmul := Modular.val_eval_multiply a b
    rw [ha_eq, hb_eq, Nat.mod_eq_of_lt hpq_lt] at hmul
    rw [← hmul]
    exact hval_out
  have hp_odd : Odd p := by
    have ht0 : p.testBit 0 = true := by
      rw [testBit_val_equivFin]
      have h0k : 0 < k := by omega
      simp [h0k, pBit, hopt'.1]
    rw [Nat.testBit_zero] at ht0
    exact Nat.odd_iff.2 (by simpa using ht0)
  have hq_odd : Odd q := by
    have ht0 : q.testBit 0 = true := by
      rw [testBit_val_equivFin]
      have h0k : 0 < k := by omega
      simp [h0k, qBit, hopt'.2.1]
    rw [Nat.testBit_zero] at ht0
    exact Nat.odd_iff.2 (by simpa using ht0)
  have hp_ge : 2 ^ (k - 1) ≤ p := by
    have htop : p.testBit (k - 1) = true := by
      rw [testBit_val_equivFin]
      have hlt : k - 1 < k := by omega
      simp [hlt, pBit, hopt'.2.2.1]
    by_contra hlt
    push Not at hlt
    have hf := Nat.testBit_lt_two_pow hlt
    rw [hf] at htop
    cases htop
  have hq_ge : 2 ^ (k - 1) ≤ q := by
    have htop : q.testBit (k - 1) = true := by
      rw [testBit_val_equivFin]
      have hlt : k - 1 < k := by omega
      simp [hlt, qBit, hopt'.2.2.2]
    by_contra hlt
    push Not at hlt
    have hf := Nat.testBit_lt_two_pow hlt
    rw [hf] at htop
    cases htop
  have hp_ne0 : p ≠ 0 := fun h0 => Nat.not_odd_zero (h0 ▸ hp_odd)
  have hq_ne0 : q ≠ 0 := fun h0 => Nat.not_odd_zero (h0 ▸ hq_odd)
  refine ⟨(bitLength_eq_iff hp_ne0 (by omega)).2 ⟨hp_ge, hp_lt⟩,
    (bitLength_eq_iff hq_ne0 (by omega)).2 ⟨hq_ge, hq_lt⟩, hp_odd, hq_odd, hpq_eq_N, ?_, ?_⟩
  · intro ib hib
    rw [testBit_val_equivFin]
    have hi : ib.1 < k := hkp ib hib
    simp [hi, pBit, hleakP' ib hib]
  · intro ib hib
    rw [testBit_val_equivFin]
    have hi : ib.1 < k := hkq ib hib
    simp [hi, qBit, hleakQ' ib hib]

/-- Constructing the canonical satisfying assignment of `factoringCNF` from any valid factorization
`p * q = N` of `k`-bit odd integers consistent with `knownP` and `knownQ`. -/
theorem exists_assignment_factoringCNF {k N p q : ℕ} {knownP knownQ : List (ℕ × Bool)}
    (hk : 2 ≤ k) (hpk : bitLength p = k) (hqk : bitLength q = k)
    (hp_odd : Odd p) (hq_odd : Odd q) (hpq : p * q = N)
    (hkp : ∀ ib ∈ knownP, ib.1 < k ∧ p.testBit ib.1 = ib.2)
    (hkq : ∀ ib ∈ knownQ, ib.1 < k ∧ q.testBit ib.1 = ib.2) :
    ∃ σ : ℕ → Bool,
      (factoringCNF k N knownP knownQ).eval σ = true ∧
      (∀ i : Fin k, σ i.val = p.testBit i.val) ∧
      (∀ i : Fin k, σ (2 * k + i.val) = q.testBit i.val) := by
  set c := Modular.multiply (2 * k)
  have hcode := (Circuit.isSome_ofCode_iff (n := 2 * k + 2 * k) (m := 2 * k) (code := c.code)).1
    (by simp [Circuit.ofCode_code])
  have hp_ne0 : p ≠ 0 := fun h0 => Nat.not_odd_zero (h0 ▸ hp_odd)
  have hq_ne0 : q ≠ 0 := fun h0 => Nat.not_odd_zero (h0 ▸ hq_odd)
  obtain ⟨_, hp_lt⟩ := (bitLength_eq_iff hp_ne0 (by omega)).1 hpk
  obtain ⟨_, hq_lt⟩ := (bitLength_eq_iff hq_ne0 (by omega)).1 hqk
  have hp_lt2 : p < 2 ^ (2 * k) :=
    lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hq_lt2 : q < 2 ^ (2 * k) :=
    lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hN_lt : N < 2 ^ (2 * k) := by
    rw [← hpq]
    calc
      p * q < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hp_lt hq_lt
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  let a : BitString (2 * k) := fun i => p.testBit i.val
  let b : BitString (2 * k) := fun i => q.testBit i.val
  let x : BitString (2 * k + 2 * k) := Fin.append a b
  let σ : ℕ → Bool := fun w => (evalCode interpretation false (List.ofFn x) c.code.1).getD w false
  have hσ_in : ∀ i : Fin (2 * k + 2 * k), σ i.val = x i := by
    intro i
    obtain ⟨r, hr⟩ := prefix_evalCode interpretation false (List.ofFn x) c.code.1
    dsimp only [σ]
    rw [← hr, List.getD_append _ _ _ _ (by simp [i.isLt]),
      List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  have hσ_p : ∀ i : ℕ, i < 2 * k → σ i = p.testBit i := by
    intro i hi
    have hi4 : i < 2 * k + 2 * k := by omega
    have h1 := hσ_in ⟨i, hi4⟩
    have h2 : x ⟨i, hi4⟩ = a ⟨i, hi⟩ := by
      have : (⟨i, hi4⟩ : Fin (2 * k + 2 * k)) = Fin.castAdd (2 * k) ⟨i, hi⟩ := rfl
      rw [this]
      exact Fin.append_left a b ⟨i, hi⟩
    exact h1.trans h2
  have hσ_q : ∀ i : ℕ, i < 2 * k → σ (2 * k + i) = q.testBit i := by
    intro i hi
    have hi4 : 2 * k + i < 2 * k + 2 * k := by omega
    have h1 := hσ_in ⟨2 * k + i, hi4⟩
    have h2 : x ⟨2 * k + i, hi4⟩ = b ⟨i, hi⟩ := by
      have : (⟨2 * k + i, hi4⟩ : Fin (2 * k + 2 * k)) = Fin.natAdd (2 * k) ⟨i, hi⟩ := rfl
      rw [this]
      exact Fin.append_right a b ⟨i, hi⟩
    exact h1.trans h2
  have htseitin : (tseitinCNF (2 * k + 2 * k) c.code.1).eval σ = true := by
    rw [eval_tseitinCNF_eq_true_iff_evalCode hcode.1 σ]
    have hofFn : (List.ofFn fun i : Fin (2 * k + 2 * k) => σ i.val) = List.ofFn x := by
      congr 1; funext i; exact hσ_in i
    rw [hofFn]
    intro w _
    rfl
  have hout_eq : ∀ j : Fin (2 * k), σ (c.outputs j).toNat = N.testBit j.val := by
    intro j
    have hev : c.eval interpretation x j = σ (c.outputs j).toNat := by
      rw [Circuit.eval_eq_evalOutput, evalOutput]
    rw [← hev]
    have hval : (BitString.equivFin (2 * k) (c.eval interpretation x) : ℕ) = N := by
      rw [show x = Fin.append a b from rfl, Modular.val_eval_multiply a b,
        equivFin_of_testBit hp_lt2, equivFin_of_testBit hq_lt2, hpq, Nat.mod_eq_of_lt hN_lt]
    have htb := congrArg (fun m => m.testBit j.val) hval
    rw [testBit_val_equivFin] at htb
    simpa [j.isLt] using htb
  refine ⟨σ, ?_, fun i => hσ_p i.val (by omega), fun i => hσ_q i.val (by omega)⟩
  simp only [factoringCNF, CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨htseitin, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [CNF.eval_map_eq_true_iff]
    intro i _
    simp only [eval_unitClause, Literal.eval_eq_true_iff]
    rw [hσ_p (k + i.val) (by omega)]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  · rw [CNF.eval_map_eq_true_iff]
    intro i _
    simp only [eval_unitClause, Literal.eval_eq_true_iff]
    rw [show 3 * k + i.val = 2 * k + (k + i.val) by omega, hσ_q (k + i.val) (by omega)]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  · rw [CNF.eval_map_eq_true_iff]
    intro j _
    simp only [eval_unitClause, Literal.eval_eq_true_iff]
    exact hout_eq j
  · simp only [CNF.eval_cons, CNF.eval_nil, eval_unitClause, Literal.eval_eq_true_iff,
      Bool.and_eq_true, and_true]
    have h0p : σ 0 = true := by
      rw [hσ_p 0 (by omega), Nat.testBit_zero]
      simp [Nat.odd_iff.1 hp_odd]
    have h0q : σ (2 * k) = true := by
      rw [show 2 * k = 2 * k + 0 by omega, hσ_q 0 (by omega), Nat.testBit_zero]
      simp [Nat.odd_iff.1 hq_odd]
    have htp : σ (k - 1) = true := by
      rw [hσ_p (k - 1) (by omega), ← hpk]
      exact testBit_bitLength_sub_one hp_ne0
    have htq : σ (2 * k + (k - 1)) = true := by
      rw [hσ_q (k - 1) (by omega), ← hqk]
      exact testBit_bitLength_sub_one hq_ne0
    exact ⟨h0p, h0q, htp, htq⟩
  · rw [CNF.eval_map_eq_true_iff]
    intro ib hib
    simp only [eval_unitClause, Literal.eval_eq_true_iff]
    obtain ⟨hlt, hbit⟩ := hkp ib hib
    rw [hσ_p ib.1 (by omega), hbit]
  · rw [CNF.eval_map_eq_true_iff]
    intro ib hib
    simp only [eval_unitClause, Literal.eval_eq_true_iff]
    obtain ⟨hlt, hbit⟩ := hkq ib hib
    rw [hσ_q ib.1 (by omega), hbit]

/-- **Equisatisfiability of the SAT Factoring Encoding** (§4.1, `main.tex:508-544`):
for `2 ≤ k`, `N < 2 ^ (2 * k)`, and leaked-bit indices `< k`, `factoringCNF k N knownP knownQ`
is satisfiable iff `N` admits a factorization `p * q = N` into two odd `k`-bit integers consistent
with all leaked bits in `knownP` and `knownQ`. -/
theorem satisfiable_factoringCNF_iff {k N : ℕ} {knownP knownQ : List (ℕ × Bool)}
    (hk : 2 ≤ k) (hN : N < 2 ^ (2 * k))
    (hkp : ∀ ib ∈ knownP, ib.1 < k) (hkq : ∀ ib ∈ knownQ, ib.1 < k) :
    (factoringCNF k N knownP knownQ).Satisfiable ↔
      ∃ p q : ℕ,
        bitLength p = k ∧ bitLength q = k ∧ Odd p ∧ Odd q ∧ p * q = N ∧
        (∀ ib ∈ knownP, p.testBit ib.1 = ib.2) ∧
        (∀ ib ∈ knownQ, q.testBit ib.1 = ib.2) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, _, eval_factoringCNF_iff hk hN hkp hkq σ hσ⟩
  · rintro ⟨p, q, hpk, hqk, hp_odd, hq_odd, hpq, hlp, hlq⟩
    obtain ⟨σ, hσ, _, _⟩ := exists_assignment_factoringCNF hk hpk hqk hp_odd hq_odd hpq
      (fun ib hib => ⟨hkp ib hib, hlp ib hib⟩) (fun ib hib => ⟨hkq ib hib, hlq ib hib⟩)
    exact ⟨σ, hσ⟩

/-! ### Section 4.2: Programmatic SAT + Coppersmith Blocking Clause Soundness -/

/-- The blocking (conflict) clause forbidding the low-bit assignment `a : BitString m` on the
variables `pVar : Fin m → V` (§4.2, `main.tex:612-622`):
`⋁_{i < m} (¬p_i if a_i = true else p_i)`. -/
@[expose] def lowBitBlockingClause {V : Type*} {m : ℕ} (pVar : Fin m → V)
    (a : BitString m) : Clause V :=
  List.ofFn fun i : Fin m => (pVar i, !(a i))

/-- A truth assignment satisfies `lowBitBlockingClause pVar a` iff it disagrees with `a` on at
least one bit `i : Fin m` (§4.2, `main.tex:615-616`). -/
theorem eval_lowBitBlockingClause_iff {V : Type*} {m : ℕ} (pVar : Fin m → V)
    (a : BitString m) (σ : V → Bool) :
    (lowBitBlockingClause pVar a).eval σ = true ↔ ∃ i : Fin m, σ (pVar i) ≠ a i := by
  rw [Clause.eval_eq_true_iff]
  simp only [lowBitBlockingClause, List.mem_ofFn, exists_exists_eq_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    cases h : a i <;> simp_all
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    cases ha : a i <;> cases hσ : σ (pVar i) <;> simp_all

/-- Concrete blocking-clause example from §4.2 (`main.tex:618-620`): for an 8-bit prime with
low-5-bit assignment `???10011` (`p₀ = 1, p₁ = 1, p₂ = 0, p₃ = 0, p₄ = 1`), the conflict clause
is `¬p₀ ∨ ¬p₁ ∨ p₂ ∨ p₃ ∨ ¬p₄` (same disjunction as `¬p₄ ∨ p₃ ∨ p₂ ∨ ¬p₁ ∨ ¬p₀`). -/
theorem example_blockingClause_10011 :
    let a : BitString 5 := ![true, true, false, false, true]
    lowBitBlockingClause (fun i : Fin 5 => i.val) a =
      [(0, false), (1, false), (2, true), (3, true), (4, false)] := by
  decide

/-- **Programmatic SAT + Coppersmith Blocking Clause Soundness** (§4.2, `main.tex:597-622`):
let `N = p * q` be an odd semiprime with distinct primes `p, q` of equal bitlength, `X > 0` with
`X ≤ N^{1/5} / 4`, and `p / 2 ^ m ≤ X`. For a candidate low-bit assignment `a : BitString m`
(with integer value `pLow`), if Coppersmith's dimension-5 LLL procedure produces no small integer
root `0 ≤ x₀ ≤ X` of `f_red` yielding a nontrivial factor `gcd(f(x₀), N)` of `N`, then:
1. `p % 2 ^ m ≠ pLow` (so `a` cannot be the true low `m` bits of `p`); and
2. every assignment `σ` representing the true low `m` bits of `p` on `pVar` satisfies
   `lowBitBlockingClause pVar a`. -/
theorem coppersmith_blockingClause_sound {V : Type*} {p q m X : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hodd : Odd (p * q))
    (hbit : bitLength p = bitLength q)
    (hXpos : 0 < X) (hXle : (X : ℝ) ≤ ((p * q : ℕ) : ℝ) ^ (1 / 5 : ℝ) / 4)
    (hpHat_le : p / 2 ^ m ≤ X)
    (a : BitString m)
    (hfail : ∀ x₀ : ℤ, 0 ≤ x₀ → x₀ ≤ (X : ℤ) →
      (coppersmithDim5ReducedPoly ((p * q : ℕ) : ℤ)
        (coppersmithLSBConst (p * q) m (BitString.equivFin m a : ℕ)) (X : ℤ)).eval x₀ = 0 →
      ¬ IsNontrivialFactor (p * q)
        (Int.gcd ((coppersmithLSBPoly (p * q) m (BitString.equivFin m a : ℕ)).eval x₀)
          ((p * q : ℕ) : ℤ))) :
    p % 2 ^ m ≠ (BitString.equivFin m a : ℕ) ∧
      ∀ (pVar : Fin m → V) (σ : V → Bool),
        (∀ i : Fin m, σ (pVar i) = p.testBit i.val) →
        (lowBitBlockingClause pVar a).eval σ = true := by
  set pLow : ℕ := (BitString.equivFin m a : ℕ)
  have hne : p % 2 ^ m ≠ pLow := by
    intro heq
    obtain ⟨_, hroot, _, hnontriv⟩ :=
      coppersmithDim5_recovers_pHat hp hq hpq hodd hbit hXpos hXle hpHat_le
    rw [heq] at hroot hnontriv
    exact hfail ((p / 2 ^ m : ℕ) : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast hpHat_le)
      hroot hnontriv
  refine ⟨hne, fun pVar σ hσ => ?_⟩
  rw [eval_lowBitBlockingClause_iff]
  by_contra hall
  push Not at hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, testBit_val_equivFin]
  by_cases hi : i < m
  · simp only [hi, decide_true, Bool.true_and, ↓reduceDIte]
    have hi' := hall ⟨i, hi⟩
    rw [hσ ⟨i, hi⟩] at hi'
    exact hi'
  · simp [hi]

/-- **Learned-Clause Preservation for the Factoring SAT Instance** (§4.2, `main.tex:612-622`):
adding a Coppersmith-certified blocking clause `lowBitBlockingClause (fun i => i.val) a` to
`factoringCNF k (p * q) knownP knownQ` preserves satisfiability whenever `(p, q)` is a valid
solution matching the leaked bits. -/
theorem factoringCNF_cons_blockingClause_satisfiable {k p q m X : ℕ}
    {knownP knownQ : List (ℕ × Bool)}
    (hk : 2 ≤ k) (hm : m ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hodd : Odd (p * q))
    (hpk : bitLength p = k) (hqk : bitLength q = k)
    (hkp : ∀ ib ∈ knownP, ib.1 < k ∧ p.testBit ib.1 = ib.2)
    (hkq : ∀ ib ∈ knownQ, ib.1 < k ∧ q.testBit ib.1 = ib.2)
    (hXpos : 0 < X) (hXle : (X : ℝ) ≤ ((p * q : ℕ) : ℝ) ^ (1 / 5 : ℝ) / 4)
    (hpHat_le : p / 2 ^ m ≤ X)
    (a : BitString m)
    (hfail : ∀ x₀ : ℤ, 0 ≤ x₀ → x₀ ≤ (X : ℤ) →
      (coppersmithDim5ReducedPoly ((p * q : ℕ) : ℤ)
        (coppersmithLSBConst (p * q) m (BitString.equivFin m a : ℕ)) (X : ℤ)).eval x₀ = 0 →
      ¬ IsNontrivialFactor (p * q)
        (Int.gcd ((coppersmithLSBPoly (p * q) m (BitString.equivFin m a : ℕ)).eval x₀)
          ((p * q : ℕ) : ℤ))) :
    CNF.Satisfiable (lowBitBlockingClause (fun i : Fin m => i.val) a ::
      factoringCNF k (p * q) knownP knownQ) := by
  have hp_odd : Odd p := (Nat.odd_mul.1 hodd).1
  have hq_odd : Odd q := (Nat.odd_mul.1 hodd).2
  obtain ⟨σ, hσ_cnf, hσ_p, _⟩ :=
    exists_assignment_factoringCNF hk hpk hqk hp_odd hq_odd rfl hkp hkq
  obtain ⟨_, hblock⟩ := coppersmith_blockingClause_sound (V := ℕ) hp hq hpq hodd
    (hpk.trans hqk.symm) hXpos hXle hpHat_le a hfail
  have hσ_block : (lowBitBlockingClause (fun i : Fin m => i.val) a).eval σ = true :=
    hblock (fun i : Fin m => i.val) σ fun i => hσ_p ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  refine ⟨σ, ?_⟩
  rw [CNF.eval_cons, hσ_block, hσ_cnf]
  rfl

/-! ### Section 4.3: Soundness of Fixing Certified High Bits of `d` in SAT -/

/-- Unit clauses fixing the upper `l` bits (indices `n - l ≤ i < n`) of a variable block `dVar`
to the corresponding bits of `val` (§4.3, `main.tex:722-724`). -/
@[expose] def fixedHighBitsCNF {V : Type*} (dVar : ℕ → V) (n l val : ℕ) : CNF V :=
  ((List.range n).filter (fun i => decide (n - l ≤ i))).map fun i =>
    unitClause (dVar i, val.testBit i)

/-- **Soundness of fixing the upper `l` bits of `d` to `d̃`** (§4.3, `main.tex:722-724`):
for any equal-bitlength odd `e = 3` RSA key whose `d̃` and `d̃ - ⌊√(2N)⌋` match on their upper
`l` bits (Lemma 1(b)), every truth assignment representing the true decryption exponent `d` on
`dVar` satisfies `fixedHighBitsCNF dVar (bitLength N) l (dTilde N)`. -/
theorem lowExp_highBits_clauses_sound {V : Type*} (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hodd : Odd desc.modulus)
    (hbit : bitLength desc.p = bitLength desc.q) {l : ℕ}
    (hmatch : msbMatch (bitLength desc.modulus) l (dTilde desc.modulus)
      (dTilde desc.modulus - ⌊Real.sqrt (2 * desc.modulus)⌋₊))
    (dVar : ℕ → V) (σ : V → Bool)
    (hσ : ∀ i < bitLength desc.modulus, σ (dVar i) = desc.d.testBit i) :
    (fixedHighBitsCNF dVar (bitLength desc.modulus) l (dTilde desc.modulus)).eval σ = true := by
  have hd_match := lem_msb_d_part_b desc he hd hodd hbit hmatch
  have hd_bits := (msbMatch_iff_testBit _ _ _ _).1 hd_match
  rw [fixedHighBitsCNF, CNF.eval_map_eq_true_iff]
  intro i hi
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  simp only [eval_unitClause, Literal.eval_eq_true_iff]
  rw [hσ i hi.1, hd_bits i hi.2 hi.1]

/-! ### Joint Non-Vacuity Witness for Programmatic SAT + Coppersmith Soundness -/

/-- Joint non-vacuity witness for `coppersmith_blockingClause_sound` and
`factoringCNF_cons_blockingClause_satisfiable`: on the 20-bit odd semiprime `N = 827 * 953`
(`k = 10`, `m = 8`, `X = 3`), the all-zero low-bit candidate `a = 0` fails Coppersmith root
validation and yields a sound blocking clause preserving satisfiability of `factoringCNF`. -/
theorem nonvacuity_coppersmith_blockingClause :
    ∃ (k p q m X : ℕ) (a : BitString m),
      2 ≤ k ∧ m ≤ k ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd (p * q) ∧
      bitLength p = k ∧ bitLength q = k ∧
      0 < X ∧ (X : ℝ) ≤ ((p * q : ℕ) : ℝ) ^ (1 / 5 : ℝ) / 4 ∧
      p / 2 ^ m ≤ X ∧
      (∀ x₀ : ℤ, 0 ≤ x₀ → x₀ ≤ (X : ℤ) →
        (coppersmithDim5ReducedPoly ((p * q : ℕ) : ℤ)
          (coppersmithLSBConst (p * q) m (BitString.equivFin m a : ℕ)) (X : ℤ)).eval x₀ = 0 →
        ¬ IsNontrivialFactor (p * q)
          (Int.gcd ((coppersmithLSBPoly (p * q) m (BitString.equivFin m a : ℕ)).eval x₀)
            ((p * q : ℕ) : ℤ))) := by
  have hp10 : bitLength 827 = 10 :=
    (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hq10 : bitLength 953 = 10 :=
    (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  refine ⟨10, 827, 953, 8, 3, fun _ => false, by omega, by omega,
    by norm_num, by norm_num, by norm_num, ⟨394065, by norm_num⟩,
    hp10, hq10, by norm_num, le_rpow_one_fifth_div_four_iff.2 (by norm_num), by norm_num, ?_⟩
  intro x₀ hx0 hx3 _ hnontriv
  have hval0 : (BitString.equivFin 8 (fun _ => false) : ℕ) = 0 := val_equivFin_false 8
  rw [hval0, coppersmithLSBPoly_eval, coppersmithLSBConst_zero, add_zero] at hnontriv
  rcases hnontriv with ⟨_, hgt1, hltN⟩
  have hnot : ¬ (1 < Int.gcd x₀ ((827 * 953 : ℕ) : ℤ) ∧
      Int.gcd x₀ ((827 * 953 : ℕ) : ℤ) < 827 * 953) := by
    interval_cases x₀ <;> decide
  exact hnot ⟨hgt1, hltN⟩

end Papers.arxiv_2406_20071
