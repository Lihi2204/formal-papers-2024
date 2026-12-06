module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Tatiana Belova, Gregory
   Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov,
   Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev, "Cirbo: A New Tool for
   Boolean Circuit Analysis and Synthesis", arXiv:2412.14933, https://arxiv.org/abs/2412.14933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Weight

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Core Definitions for Cirbo (arXiv:2412.14933)

This module formalizes Section 2 ("General Setting") of *Cirbo: A New Tool for Boolean Circuit
Analysis and Synthesis* (`arXiv:2412.14933`, `main.tex:252-431`) on top of canonical `Cslib` and
`CslibFrontier` carriers (`Cslib.BitString`, `Cslib.Circuits.Circuit`, `Cslib.strictMajority`,
`Cslib.BitString.weight`, `Cslib.BitString.equivFin`).

## Main definitions

* `natOfBits`, `binOfNat`: little-endian integer encoding `int(b)` and `w`-bit binary
  representation `bin(q)` (`main.tex:254-258`).
* `PartialBooleanFunction`, `AgreesWithPartial`: partially defined Boolean functions
  `{0, 1}^n → {0, 1, *}^m` (`main.tex:263-265`).
* `majFun`, `sumFun`, `sortFun`, `multFun`, `sqrFun`, `sqrtFun`, `divFun`, `modFun`: the
  symmetric and arithmetic Boolean functions defined in `main.tex:267-290`.
* `IsSymmetricMulti`: multi-output symmetry predicate (`main.tex:736-739`).
* `FullBinOp`, `XAIGOp`, `NonXorBinOp`, `AIGOp` and their signatures/interpretations: the four
  Boolean circuit bases studied in `main.tex:292-431` (`B₁ ∪ B₂`, XAIG, `B₂ \ {⊕, ≡}`, AIG).
* `binaryCost`, `binarySize`, `eBinaryComplexityOn`, `eBinaryComplexity`, `binaryComplexityOn`,
  `binaryComplexity`: circuit size and minimum complexity counting internal binary gates with
  unary and constant gates free (`main.tex:302-303`).
* `AIGEdge`, `AIGNode`, `AIGProgram`, `AIGGraph`: signed-edge AND-inverter graph representation
  (`main.tex:364-370`).
-/

public section

namespace Papers.arxiv_2412_14933

open Cslib Cslib.BitString Cslib.Circuits

/-! ### Little-Endian Binary Encoding and Decoding (`main.tex:254-258`) -/

/-- The unsigned natural number `int(b) = ∑ i, 2^i b_i` represented by a little-endian `w`-bit
string (`main.tex:257`), reusing `Cslib.BitString.equivFin`. -/
@[expose] def natOfBits {w : ℕ} (b : BitString w) : ℕ :=
  (BitString.equivFin w b : ℕ)

/-- The `w`-bit little-endian binary representation `bin(q)` of a natural number `q`, padded with
leading zeros (`main.tex:255-256`). -/
@[expose] def binOfNat (w q : ℕ) : BitString w :=
  fun i => q.testBit i.val

/-- `natOfBits b` equals the weighted sum `∑ i, (b i).toNat * 2^i`. -/
theorem natOfBits_eq_sum {w : ℕ} (b : BitString w) :
    natOfBits b = ∑ i : Fin w, (b i).toNat * 2 ^ (i : ℕ) :=
  BitString.val_equivFin_eq_sum b

/-- `natOfBits b` is strictly less than `2^w`. -/
theorem natOfBits_lt {w : ℕ} (b : BitString w) : natOfBits b < 2 ^ w :=
  (BitString.equivFin w b).isLt

/-- The zero bitstring decodes to `0`. -/
@[simp] theorem natOfBits_false (w : ℕ) : natOfBits (fun _ : Fin w => false) = 0 :=
  BitString.val_equivFin_false w

/-- Consing a least significant bit `b` onto `z` yields `b.toNat + 2 * natOfBits z`. -/
theorem natOfBits_cons {w : ℕ} (b : Bool) (z : BitString w) :
    natOfBits (Fin.cons b z) = b.toNat + 2 * natOfBits z :=
  BitString.val_equivFin_cons b z

/-- Splitting off the most significant bit of a `(w + 1)`-bit string. -/
theorem natOfBits_succ {w : ℕ} (x : BitString (w + 1)) :
    natOfBits x = natOfBits (Fin.init x) + (x (Fin.last w)).toNat * 2 ^ w :=
  BitString.val_equivFin_succ x

/-- Bit `i` of `binOfNat w q` is `q.testBit i`. -/
@[simp] theorem binOfNat_apply (w q : ℕ) (i : Fin w) :
    binOfNat w q i = q.testBit i.val :=
  rfl

/-- `binOfNat w q` matches `(equivFin w).symm ⟨q, hq⟩` when `q < 2^w`. -/
theorem binOfNat_eq_equivFin_symm {w q : ℕ} (hq : q < 2 ^ w) :
    binOfNat w q = (BitString.equivFin w).symm ⟨q, hq⟩ := by
  funext i
  exact (BitString.equivFin_symm_apply ⟨q, hq⟩ i).symm

/-- Decoding `binOfNat w q` recovers `q` whenever `q < 2^w`. -/
@[simp] theorem natOfBits_binOfNat {w q : ℕ} (hq : q < 2 ^ w) :
    natOfBits (binOfNat w q) = q := by
  rw [natOfBits, binOfNat_eq_equivFin_symm hq, Equiv.apply_symm_apply]

/-- Encoding `natOfBits b` into `w` bits recovers `b`. -/
@[simp] theorem binOfNat_natOfBits {w : ℕ} (b : BitString w) :
    binOfNat w (natOfBits b) = b := by
  funext i
  exact BitString.testBit_equivFin b i

/-- `natOfBits` is injective on `w`-bit strings. -/
theorem natOfBits_injective {w : ℕ} : Function.Injective (natOfBits (w := w)) := by
  intro a b h
  have := congrArg (binOfNat w) h
  simpa using this

/-- Binary representation of `b.toNat + 2 * q` puts `b` at bit `0` and `binOfNat w q` above. -/
theorem binOfNat_cons {w : ℕ} (b : Bool) (q : ℕ) :
    binOfNat (w + 1) (b.toNat + 2 * q) = Fin.cons b (binOfNat w q) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [binOfNat, Nat.testBit_zero]
    cases b <;> simp
  · simp only [binOfNat, Fin.val_succ, Fin.cons_succ]
    rw [Nat.testBit_succ]
    have hdiv : (b.toNat + 2 * q) / 2 = q := by cases b <;> simp; omega
    rw [hdiv]

/-- Decoding `binOfNat w q` in general returns `q % 2^w`. -/
theorem natOfBits_binOfNat_eq_mod (w q : ℕ) : natOfBits (binOfNat w q) = q % 2 ^ w := by
  have hlt : q % 2 ^ w < 2 ^ w := Nat.mod_lt q (Nat.two_pow_pos w)
  have hbits : binOfNat w q = binOfNat w (q % 2 ^ w) := by
    funext i
    simp [binOfNat, Nat.testBit_mod_two_pow, i.isLt]
  rw [hbits, natOfBits_binOfNat hlt]

/-! ### Boolean Functions and Partially Defined Functions (`main.tex:259-290`) -/

/-- A partially defined Boolean function `f : {0, 1}^n → {0, 1, *}^m`, where `none` represents the
don't-care symbol `*` (`main.tex:263-265`). -/
abbrev PartialBooleanFunction (n m : ℕ) : Type :=
  BitString n → Fin m → Option Bool

/-- A total Boolean function `g : {0, 1}^n → {0, 1}^m` agrees with a partially defined function
`f` if `g x j = b` whenever `f x j = some b` (`main.tex:263-265`). -/
def AgreesWithPartial {n m : ℕ} (g : BitString n → BitString m)
    (f : PartialBooleanFunction n m) : Prop :=
  ∀ x j b, f x j = some b → g x j = b

/-- Characterization of `AgreesWithPartial`. -/
theorem agreesWithPartial_iff {n m : ℕ} {g : BitString n → BitString m}
    {f : PartialBooleanFunction n m} :
    AgreesWithPartial g f ↔ ∀ x j b, f x j = some b → g x j = b :=
  Iff.rfl

/-- A circuit computes a partially defined function `f` if its evaluation agrees with `f` at every
defined entry. -/
def CircuitComputesPartial {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ Bool) (f : PartialBooleanFunction n m) : Prop :=
  AgreesWithPartial (c.eval I) f

/-- Characterization of `CircuitComputesPartial`. -/
theorem circuitComputesPartial_iff {σ : Signature} {n m : ℕ} {c : Circuit σ n m}
    {I : Interpretation σ Bool} {f : PartialBooleanFunction n m} :
    CircuitComputesPartial c I f ↔ ∀ x j b, f x j = some b → c.eval I x j = b :=
  Iff.rfl

/-- Multi-output symmetry: `f : {0, 1}^n → {0, 1}^m` is symmetric if its value depends only on
the bit-sum `weight x` (`main.tex:736-739`). -/
def IsSymmetricMulti {n m : ℕ} (f : BitString n → BitString m) : Prop :=
  ∀ x y : BitString n, weight x = weight y → f x = f y

/-- Characterization of `IsSymmetricMulti`. -/
theorem isSymmetricMulti_iff {n m : ℕ} {f : BitString n → BitString m} :
    IsSymmetricMulti f ↔ ∀ x y : BitString n, weight x = weight y → f x = f y :=
  Iff.rfl

/-- The strict majority function `MAJ_n(x) = [sum(x) > n / 2]` (`main.tex:271-272`), directly
reusing `Cslib.strictMajority`. -/
abbrev majFun (n : ℕ) : BooleanFunction n :=
  Cslib.strictMajority n

/-- `majFun n x = true` iff `2 * weight x > n` (equivalently `weight x > n / 2` over `ℚ`). -/
theorem majFun_eq_true_iff {n : ℕ} {x : BitString n} :
    majFun n x = true ↔ n < 2 * weight x := by
  rw [majFun, Cslib.strictMajority_eq_true_iff]
  omega

/-- Output width `⌈log₂(n + 1)⌉` of `SUM_n` (`main.tex:273`). -/
abbrev sumWidth (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 1)

/-- `weight x < 2 ^ sumWidth n` for every `n`-bit string `x`. -/
theorem weight_lt_two_pow_sumWidth {n : ℕ} (x : BitString n) :
    weight x < 2 ^ sumWidth n :=
  (BitString.weight_le_length x).trans_lt
    ((Nat.lt_succ_self n).trans_le (Nat.le_pow_clog one_lt_two (n + 1)))

/-- `SUM_n(x) = bin(sum(x)) ∈ B_{n, ⌈log₂(n + 1)⌉}` (`main.tex:273-274`). -/
@[expose] def sumFun (n : ℕ) (x : BitString n) : BitString (sumWidth n) :=
  binOfNat (sumWidth n) (weight x)

/-- Decoding `sumFun n x` gives `weight x`. -/
@[simp] theorem natOfBits_sumFun {n : ℕ} (x : BitString n) :
    natOfBits (sumFun n x) = weight x :=
  natOfBits_binOfNat (weight_lt_two_pow_sumWidth x)

/-- Binary-representation characterization of `sumFun n x`. -/
theorem sumFun_eq_binOfNat (n : ℕ) (x : BitString n) :
    sumFun n x = binOfNat (sumWidth n) (weight x) :=
  rfl

/-- Bit `i` of `sumFun n x` is the `i`-th binary digit of `weight x`. -/
theorem sumFun_testBit {n : ℕ} (x : BitString n) (i : Fin (sumWidth n)) :
    sumFun n x i = (weight x).testBit i.val :=
  rfl

/-- `SORT_n(x) = (x'₁, ..., x'_n)` sorting the `n` input bits in non-decreasing order
(`main.tex:275-277`). -/
@[expose] def sortFun (n : ℕ) (x : BitString n) : BitString n :=
  fun i => decide (n - weight x ≤ i.val)

/-- Entrywise characterization of `sortFun n x`. -/
theorem sortFun_eq_decide {n : ℕ} (x : BitString n) (i : Fin n) :
    sortFun n x i = decide (n - weight x ≤ i.val) :=
  rfl

/-- `sortFun n x` is non-decreasing (`x'₁ ≤ ... ≤ x'_n`). -/
theorem monotone_sortFun_apply {n : ℕ} (x : BitString n) : Monotone (sortFun n x) := by
  intro i j hij
  simp only [sortFun]
  by_cases hi : n - weight x ≤ i.val
  · have hj : n - weight x ≤ j.val := hi.trans hij
    simp [hi, hj]
  · simp [hi]

/-- `sortFun n x` has the same Hamming weight as `x`. -/
@[simp] theorem weight_sortFun {n : ℕ} (x : BitString n) : weight (sortFun n x) = weight x := by
  have hle : weight x ≤ n := BitString.weight_le_length x
  rw [weight]
  have hcard : ({i : Fin n | sortFun n x i = true} : Finset (Fin n)).card =
      ((Finset.range n).filter fun k => n - weight x ≤ k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sortFun, decide_eq_true_eq] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sortFun, decide_eq_true_eq]
      exact hk.2
  rw [hcard]
  have hset : (Finset.range n).filter (fun k => n - weight x ≤ k) =
      Finset.Ico (n - weight x) n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset, Nat.card_Ico]
  omega

/-- `sortFun n x` is the unique non-decreasing `n`-bit string with the same weight as `x`
(`main.tex:275-277`). -/
theorem eq_sortFun_of_monotone_of_weight_eq {n : ℕ} {x y : BitString n}
    (hmono : Monotone y) (hw : weight y = weight x) : y = sortFun n x := by
  classical
  have hle : weight x ≤ n := BitString.weight_le_length x
  have hfalse : ∀ i : Fin n, i.val < n - weight x → y i = false := by
    intro i hi
    by_contra hne
    have htrue : y i = true := by cases h : y i <;> simp_all
    have hge : ∀ j : Fin n, i.val ≤ j.val → y j = true := by
      intro j hj
      have := hmono (show i ≤ j from hj)
      rw [htrue] at this
      cases h : y j
      · rw [h] at this
        exact absurd this (by decide)
      · rfl
    have hsub : Finset.filter (fun j : Fin n => i.val ≤ j.val) Finset.univ ⊆
        Finset.filter (fun j : Fin n => y j = true) Finset.univ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hge j hj
    have hcard_ge := Finset.card_le_card hsub
    have hcard_lhs : (Finset.filter (fun j : Fin n => i.val ≤ j.val) Finset.univ).card =
        n - i.val := by
      have heq : (Finset.filter (fun j : Fin n => i.val ≤ j.val) Finset.univ).card =
          (Finset.Ico i.val n).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [heq, Nat.card_Ico]
    have hwy : (Finset.filter (fun j : Fin n => y j = true) Finset.univ).card = weight x := hw
    omega
  have htrue : ∀ i : Fin n, n - weight x ≤ i.val → y i = true := by
    intro i hi
    by_contra hne
    have hfi : y i = false := by cases h : y i <;> simp_all
    have hsub : Finset.filter (fun j : Fin n => y j = true) Finset.univ ⊆
        (Finset.filter (fun j : Fin n => n - weight x ≤ j.val) Finset.univ).erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hji
        subst hji
        simp [hfi] at hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlt
        have := hfalse j (by omega)
        simp [this] at hj
    have hcard_le := Finset.card_le_card hsub
    have hmem : i ∈ Finset.filter (fun j : Fin n => n - weight x ≤ j.val) Finset.univ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hcard_rhs : (Finset.filter (fun j : Fin n => n - weight x ≤ j.val) Finset.univ).card =
        weight x := by
      simpa [weight, sortFun] using weight_sortFun x
    rw [Finset.card_erase_of_mem hmem, hcard_rhs] at hcard_le
    have hwy : (Finset.filter (fun j : Fin n => y j = true) Finset.univ).card = weight x := hw
    have hpos : 0 < weight x := by omega
    omega
  funext i
  simp only [sortFun]
  by_cases hi : n - weight x ≤ i.val
  · simp [hi, htrue i hi]
  · simp [hi, hfalse i (by omega)]

/-- `MULT_n(x, y) = bin(int(x) * int(y)) ∈ B_{2n, 2n}` (`main.tex:278-279`). -/
@[expose] def multFun (n : ℕ) (xy : BitString (n + n)) : BitString (n + n) :=
  binOfNat (n + n) (natOfBits (fstBits xy) * natOfBits (sndBits xy))

/-- Product of two `n`-bit numbers fits in `2n` bits. -/
theorem mul_natOfBits_lt {n : ℕ} (x y : BitString n) :
    natOfBits x * natOfBits y < 2 ^ (n + n) := by
  have hx := natOfBits_lt x
  have hy := natOfBits_lt y
  rw [pow_add]
  exact Nat.mul_lt_mul'' hx hy

/-- Decoding `multFun n (Fin.append x y)` yields `natOfBits x * natOfBits y`. -/
@[simp] theorem natOfBits_multFun {n : ℕ} (x y : BitString n) :
    natOfBits (multFun n (Fin.append x y)) = natOfBits x * natOfBits y := by
  rw [multFun, fstBits_append, sndBits_append, natOfBits_binOfNat (mul_natOfBits_lt x y)]

/-- `multFun n` on concatenated inputs `Fin.append x y`. -/
theorem multFun_append {n : ℕ} (x y : BitString n) :
    multFun n (Fin.append x y) = binOfNat (n + n) (natOfBits x * natOfBits y) := by
  rw [multFun, fstBits_append, sndBits_append]

/-- `SQR_n(x) = MULT_n(x, x) ∈ B_{n, 2n}` (`main.tex:280-281`). -/
@[expose] def sqrFun (n : ℕ) (x : BitString n) : BitString (n + n) :=
  multFun n (Fin.append x x)

/-- Decoding `sqrFun n x` yields `(natOfBits x)^2`. -/
@[simp] theorem natOfBits_sqrFun {n : ℕ} (x : BitString n) :
    natOfBits (sqrFun n x) = natOfBits x ^ 2 := by
  rw [sqrFun, natOfBits_multFun, sq]

/-- `SQRT_{2k}(x) = bin(⌊√(int(x))⌋) ∈ B_{2k, k}` (`main.tex:282-283`). -/
@[expose] def sqrtFun (k : ℕ) (x : BitString (k + k)) : BitString k :=
  binOfNat k (Nat.sqrt (natOfBits x))

/-- Decoding `sqrtFun k x` yields `Nat.sqrt (natOfBits x)`. -/
@[simp] theorem natOfBits_sqrtFun {k : ℕ} (x : BitString (k + k)) :
    natOfBits (sqrtFun k x) = Nat.sqrt (natOfBits x) := by
  have hlt : Nat.sqrt (natOfBits x) < 2 ^ k := by
    rw [Nat.sqrt_lt]
    simpa [pow_add] using natOfBits_lt x
  exact natOfBits_binOfNat hlt

/-- `DIV_n(x, y) = bin(⌊int(x) / int(y)⌋) ∈ B_{2n, n}` (`main.tex:284-287`). -/
@[expose] def divFun (n : ℕ) (xy : BitString (n + n)) : BitString n :=
  binOfNat n (natOfBits (fstBits xy) / natOfBits (sndBits xy))

/-- `MOD_n(x, y) = bin(int(x) mod int(y)) ∈ B_{2n, n}` (`main.tex:284-288`). -/
@[expose] def modFun (n : ℕ) (xy : BitString (n + n)) : BitString n :=
  binOfNat n (natOfBits (fstBits xy) % natOfBits (sndBits xy))

/-- Decoding `divFun n (Fin.append x y)` yields `natOfBits x / natOfBits y`. -/
@[simp] theorem natOfBits_divFun {n : ℕ} (x y : BitString n) :
    natOfBits (divFun n (Fin.append x y)) = natOfBits x / natOfBits y := by
  rw [divFun, fstBits_append, sndBits_append]
  exact natOfBits_binOfNat ((Nat.div_le_self _ _).trans_lt (natOfBits_lt x))

/-- Decoding `modFun n (Fin.append x y)` yields `natOfBits x % natOfBits y`. -/
@[simp] theorem natOfBits_modFun {n : ℕ} (x y : BitString n) :
    natOfBits (modFun n (Fin.append x y)) = natOfBits x % natOfBits y := by
  rw [modFun, fstBits_append, sndBits_append]
  exact natOfBits_binOfNat ((Nat.mod_le _ _).trans_lt (natOfBits_lt x))

/-- Euclidean division identity for `divFun` and `modFun` whenever `0 < natOfBits y`. -/
theorem divFun_modFun_spec {n : ℕ} (x y : BitString n) (hy : 0 < natOfBits y) :
    natOfBits x = natOfBits (divFun n (Fin.append x y)) * natOfBits y +
      natOfBits (modFun n (Fin.append x y)) ∧
      natOfBits (modFun n (Fin.append x y)) < natOfBits y := by
  rw [natOfBits_divFun, natOfBits_modFun]
  exact ⟨by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hy⟩

/-! ### Boolean Circuit Bases and Binary-Gate Size (`main.tex:292-431`) -/

/-- Binary-gate cost function: internal binary gates (arity `2`) have cost `1`, while unary and
constant gates have cost `0` (`main.tex:302-303`). -/
@[expose] def binaryCost (σ : Signature) (op : σ.Op) : ℕ :=
  if σ.Arity op = 2 then 1 else 0

/-- The binary-gate size of a `Cslib.Circuits.Circuit`: the number of internal binary gates
(`main.tex:302-303`). -/
@[expose] def binarySize {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : ℕ :=
  c.program.cost (binaryCost σ)

/-- `binarySize c` equals `c.program.cost (binaryCost σ)`. -/
theorem binarySize_eq_cost {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    binarySize c = c.program.cost (binaryCost σ) :=
  rfl

/-- Pointwise evaluation of `Circuit.eval` via `Program.trace` on output wires. -/
theorem circuit_eval_apply {σ : Signature} {U : Type*} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ U) (x : Fin n → U) (j : Fin m) :
    c.eval I x j = c.program.trace I x (c.outputs j) :=
  rfl

/-- Adding one gate increments `Program.cost` by its cost. -/
theorem program_cost_append {σ : Signature} {n k g₁ g₂ : ℕ} (p : Program σ n g₁)
    (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (cost : σ.Op → ℕ) :
    (p.append feed q).cost cost = p.cost cost + q.cost cost := by
  induction q with
  | empty => exact (Nat.add_zero _).symm
  | gate q line ih =>
    change ((p.append feed q).gate (line.mapWires _)).cost cost = _
    rw [Program.cost_gate, Program.cost_gate, Line.mapWires_op, ih, Nat.add_assoc]

/-- `Program.mapInputs` preserves `Program.cost`. -/
@[simp] theorem program_cost_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (cost : σ.Op → ℕ) :
    (p.mapInputs f).cost cost = p.cost cost := by
  induction p with
  | empty => rfl
  | gate p line ih => simp [Program.mapInputs_gate, Program.cost_gate, ih]

/-- Wiring circuits have binary-gate size `0`. -/
@[simp] theorem binarySize_wiring {σ : Signature} {n m : ℕ} (select : Fin m → Fin n) :
    binarySize (Circuit.wiring σ select) = 0 :=
  rfl

/-- Identity circuits have binary-gate size `0`. -/
@[simp] theorem binarySize_id {σ : Signature} (n : ℕ) :
    binarySize (Circuit.id σ n) = 0 :=
  rfl

/-- Sequential composition adds binary-gate sizes. -/
@[simp] theorem binarySize_comp {σ : Signature} {n m p : ℕ} (d : Circuit σ m p)
    (c : Circuit σ n m) :
    binarySize (d.comp c) = binarySize c + binarySize d :=
  program_cost_append c.program c.outputs d.program (binaryCost σ)

/-- Parallel composition adds binary-gate sizes. -/
@[simp] theorem binarySize_append {σ : Signature} {n m p : ℕ} (c : Circuit σ n m)
    (d : Circuit σ n p) :
    binarySize (c.append d) = binarySize c + binarySize d :=
  program_cost_append c.program Wire.input d.program (binaryCost σ)

/-- Relabeling inputs preserves binary-gate size. -/
@[simp] theorem binarySize_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) :
    binarySize (c.mapInputs f) = binarySize c :=
  program_cost_mapInputs f c.program (binaryCost σ)

/-- Selecting outputs preserves binary-gate size. -/
@[simp] theorem binarySize_comapOutputs {σ : Signature} {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : Circuit σ n m) :
    binarySize (c.comapOutputs f) = binarySize c :=
  rfl

/-- Single-gate circuit binary-gate size is `1` for binary operations and `0` otherwise. -/
@[simp] theorem binarySize_oneGate {σ : Signature} {n : ℕ} (op : σ.Op)
    (args : Fin (σ.Arity op) → Fin n) :
    binarySize (Circuit.oneGate op args) = if σ.Arity op = 2 then 1 else 0 := by
  simp [binarySize, binaryCost, Circuit.oneGate]

/-- Binary-gate size of `Circuit.pi` is the sum of component binary-gate sizes. -/
@[simp] theorem binarySize_pi {σ : Signature} {n m : ℕ} (cs : Fin m → Circuit σ n 1) :
    binarySize (Circuit.pi cs) = ∑ j, binarySize (cs j) := by
  induction m with
  | zero => simp [Circuit.pi]
  | succ m ih =>
    simp [Circuit.pi, binarySize_append, Fin.sum_univ_castSucc, ih]

/-- Binary-gate size is bounded above by total gate count. -/
theorem binarySize_le_size {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    binarySize c ≤ c.size := by
  have hmono : c.program.cost (binaryCost σ) ≤ c.program.cost (fun _ => 1) :=
    c.program.cost_mono fun op => by
      dsimp [binaryCost]
      split_ifs <;> omega
  simpa [binarySize] using hmono

/-- Extended minimum binary-gate complexity of `f` on support `S` under interpretation `I`. -/
noncomputable def eBinaryComplexityOn {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    (S : Set (BitString n)) (f : BitString n → BitString m) : ℕ∞ :=
  ⨅ c : {c : Circuit σ n m // c.ComputesOn I S f}, (binarySize c.1 : ℕ∞)

/-- Extended minimum binary-gate complexity of `f` on all inputs under interpretation `I`. -/
noncomputable def eBinaryComplexity {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    (f : BitString n → BitString m) : ℕ∞ :=
  eBinaryComplexityOn I Set.univ f

/-- Any circuit computing `f` on `S` upper-bounds `eBinaryComplexityOn I S f`. -/
theorem eBinaryComplexityOn_le_of_computesOn {σ : Signature} {n m : ℕ}
    {I : Interpretation σ Bool} {S : Set (BitString n)} {f : BitString n → BitString m}
    (c : Circuit σ n m) (hc : c.ComputesOn I S f) :
    eBinaryComplexityOn I S f ≤ binarySize c :=
  iInf_le (fun c : {c : Circuit σ n m // c.ComputesOn I S f} => (binarySize c.1 : ℕ∞)) ⟨c, hc⟩

/-- Lower-bound characterization of `eBinaryComplexityOn`. -/
theorem le_eBinaryComplexityOn_iff {σ : Signature} {n m : ℕ} {I : Interpretation σ Bool}
    {S : Set (BitString n)} {f : BitString n → BitString m} {k : ℕ∞} :
    k ≤ eBinaryComplexityOn I S f ↔
      ∀ c : Circuit σ n m, c.ComputesOn I S f → k ≤ binarySize c := by
  simp only [eBinaryComplexityOn, le_iInf_iff, Subtype.forall]

/-- Over a complete basis, `eBinaryComplexityOn` is finite. -/
theorem eBinaryComplexityOn_ne_top {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (S : Set (BitString n)) (f : BitString n → BitString m) :
    eBinaryComplexityOn I S f ≠ ⊤ := by
  obtain ⟨c, hc⟩ := Interpretation.IsComplete.exists_computes (I := I) f
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (binarySize c))
    (eBinaryComplexityOn_le_of_computesOn c (hc.computesOn S))

/-- Minimum binary-gate circuit complexity of `f` on support `S` over a complete basis. -/
noncomputable def binaryComplexityOn {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (S : Set (BitString n)) (f : BitString n → BitString m) : ℕ :=
  (eBinaryComplexityOn I S f).untop (eBinaryComplexityOn_ne_top I S f)

/-- Minimum binary-gate circuit complexity of `f` on all inputs over a complete basis. -/
noncomputable def binaryComplexity {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (f : BitString n → BitString m) : ℕ :=
  binaryComplexityOn I Set.univ f

/-- `binaryComplexity` is `binaryComplexityOn` with `Set.univ`. -/
theorem binaryComplexity_eq_binaryComplexityOn_univ {σ : Signature} {n m : ℕ}
    (I : Interpretation σ Bool) [I.IsComplete] (f : BitString n → BitString m) :
    binaryComplexity I f = binaryComplexityOn I Set.univ f := by
  rfl

/-- Casting `binaryComplexityOn` to `ℕ∞` equals `eBinaryComplexityOn`. -/
@[simp] theorem natCast_binaryComplexityOn {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (S : Set (BitString n)) (f : BitString n → BitString m) :
    (binaryComplexityOn I S f : ℕ∞) = eBinaryComplexityOn I S f :=
  WithTop.coe_untop _ _

/-- Casting `binaryComplexity` to `ℕ∞` equals `eBinaryComplexity`. -/
@[simp] theorem natCast_binaryComplexity {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (f : BitString n → BitString m) :
    (binaryComplexity I f : ℕ∞) = eBinaryComplexity I f :=
  natCast_binaryComplexityOn I Set.univ f

/-- Any circuit computing `f` on `S` bounds `binaryComplexityOn I S f`. -/
theorem binaryComplexityOn_le_of_computesOn {σ : Signature} {n m : ℕ}
    {I : Interpretation σ Bool} [I.IsComplete] {S : Set (BitString n)}
    {f : BitString n → BitString m} (c : Circuit σ n m) (hc : c.ComputesOn I S f) :
    binaryComplexityOn I S f ≤ binarySize c := by
  have h := eBinaryComplexityOn_le_of_computesOn c hc
  rw [← natCast_binaryComplexityOn] at h
  exact_mod_cast h

/-- Any circuit computing `f` bounds `binaryComplexity I f`. -/
theorem binaryComplexity_le_of_computes {σ : Signature} {n m : ℕ}
    {I : Interpretation σ Bool} [I.IsComplete] {f : BitString n → BitString m}
    (c : Circuit σ n m) (hc : c.Computes I f) :
    binaryComplexity I f ≤ binarySize c :=
  binaryComplexityOn_le_of_computesOn c (hc.computesOn Set.univ)

/-- Over a complete basis, `binaryComplexityOn I S f` is attained by some circuit. -/
theorem exists_computesOn_binarySize_eq {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (S : Set (BitString n)) (f : BitString n → BitString m) :
    ∃ c : Circuit σ n m, c.ComputesOn I S f ∧ binarySize c = binaryComplexityOn I S f := by
  obtain ⟨c0, hc0⟩ := Interpretation.IsComplete.exists_computes (I := I) f
  have : Nonempty {c : Circuit σ n m // c.ComputesOn I S f} := ⟨⟨c0, hc0.computesOn S⟩⟩
  obtain ⟨⟨c, hc⟩, hmin⟩ := ENat.exists_eq_iInf
    (fun c : {c : Circuit σ n m // c.ComputesOn I S f} => (binarySize c.1 : ℕ∞))
  refine ⟨c, hc, ?_⟩
  have hcast : (binarySize c : ℕ∞) = (binaryComplexityOn I S f : ℕ∞) := by
    rw [natCast_binaryComplexityOn]
    exact hmin
  exact_mod_cast hcast

/-- Over a complete basis, `binaryComplexity I f` is attained by some circuit. -/
theorem exists_computes_binarySize_eq {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (f : BitString n → BitString m) :
    ∃ c : Circuit σ n m, c.Computes I f ∧ binarySize c = binaryComplexity I f := by
  obtain ⟨c, hc, hs⟩ := exists_computesOn_binarySize_eq I Set.univ f
  exact ⟨c, (Circuit.computesOn_univ_iff c I f).mp hc, hs⟩

/-- Binary-gate complexity is bounded above by a circuit's binary size iff such a circuit exists. -/
theorem binaryComplexityOn_le_iff {σ : Signature} {n m : ℕ} {I : Interpretation σ Bool}
    [I.IsComplete] {S : Set (BitString n)} {f : BitString n → BitString m} {k : ℕ} :
    binaryComplexityOn I S f ≤ k ↔
      ∃ c : Circuit σ n m, c.ComputesOn I S f ∧ binarySize c ≤ k := by
  constructor
  · intro hk
    obtain ⟨c, hc, hs⟩ := exists_computesOn_binarySize_eq I S f
    exact ⟨c, hc, hs.trans_le hk⟩
  · rintro ⟨c, hc, hk⟩
    exact (binaryComplexityOn_le_of_computesOn c hc).trans hk

/-- Binary-gate complexity on all inputs is at most `k` iff a circuit of binary size `≤ k`
computes `f`. -/
theorem binaryComplexity_le_iff {σ : Signature} {n m : ℕ} {I : Interpretation σ Bool}
    [I.IsComplete] {f : BitString n → BitString m} {k : ℕ} :
    binaryComplexity I f ≤ k ↔ ∃ c : Circuit σ n m, c.Computes I f ∧ binarySize c ≤ k := by
  simpa [binaryComplexity] using binaryComplexityOn_le_iff (I := I) (S := Set.univ) (f := f)

/-- Binary-gate complexity of `g ∘ f` on `S` is at most the sum of complexities of `f` on `S`
and `g` on `f '' S`. -/
theorem binaryComplexityOn_comp_le {σ : Signature} {n m p : ℕ} (I : Interpretation σ Bool)
    [I.IsComplete] (S : Set (BitString n)) (f : BitString n → BitString m)
    (g : BitString m → BitString p) :
    binaryComplexityOn I S (g ∘ f) ≤
      binaryComplexityOn I S f + binaryComplexityOn I (f '' S) g := by
  obtain ⟨c, hc, hcs⟩ := exists_computesOn_binarySize_eq I S f
  obtain ⟨d, hd, hds⟩ := exists_computesOn_binarySize_eq I (f '' S) g
  have hle := binaryComplexityOn_le_of_computesOn (d.comp c) (hc.comp hd)
  rw [binarySize_comp, hcs, hds] at hle
  exact hle

/-- Full unary-and-binary Boolean basis `B₁ ∪ B₂` (with 0-ary constants so `n = 0` is complete)
(`main.tex:297-298, 350`). -/
inductive FullBinOp where
  /-- Nullary Boolean constant. -/
  | const (value : Bool)
  /-- Arbitrary unary Boolean operation from `B₁`. -/
  | unary (op : Bool → Bool)
  /-- Arbitrary binary Boolean operation from `B₂`. -/
  | binary (op : Bool → Bool → Bool)

/-- Signature of the full unary-and-binary basis `B₁ ∪ B₂`. -/
abbrev fullBinSignature : Signature where
  Op := FullBinOp
  Arity
    | .const _ => 0
    | .unary _ => 1
    | .binary _ => 2

/-- Standard Boolean interpretation of `fullBinSignature`. -/
@[expose] def fullBinInterpretation : Interpretation fullBinSignature Bool
  | .const b, _ => b
  | .unary f, x => f (x 0)
  | .binary f, x => f (x 0) (x 1)

/-- Constant gate evaluation under `fullBinInterpretation`. -/
@[simp] theorem fullBinInterpretation_const (b : Bool) (x : Fin 0 → Bool) :
    fullBinInterpretation (.const b) x = b :=
  rfl

/-- Unary gate evaluation under `fullBinInterpretation`. -/
@[simp] theorem fullBinInterpretation_unary (f : Bool → Bool) (x : Fin 1 → Bool) :
    fullBinInterpretation (.unary f) x = f (x 0) :=
  rfl

/-- Binary gate evaluation under `fullBinInterpretation`. -/
@[simp] theorem fullBinInterpretation_binary (f : Bool → Bool → Bool) (x : Fin 2 → Bool) :
    fullBinInterpretation (.binary f) x = f (x 0) (x 1) :=
  rfl

/-- XAIG basis operations: binary XOR (`⊕`), binary AND (`∧`), unary NOT (`¬`), and constants
(`main.tex:354-362`). -/
inductive XAIGOp where
  /-- Boolean constant (cost 0). -/
  | const (value : Bool)
  /-- Unary inverter `¬` (cost 0). -/
  | not
  /-- Binary conjunction `∧` (cost 1). -/
  | and
  /-- Binary exclusive-or `⊕` (cost 1). -/
  | xor
  deriving DecidableEq

/-- Signature of XAIG circuits. -/
abbrev xaigSignature : Signature where
  Op := XAIGOp
  Arity
    | .const _ => 0
    | .not => 1
    | .and | .xor => 2

/-- Standard Boolean interpretation of `xaigSignature`. -/
@[expose] def xaigInterpretation : Interpretation xaigSignature Bool
  | .const b, _ => b
  | .not, x => !x 0
  | .and, x => x 0 && x 1
  | .xor, x => x 0 ^^ x 1

/-- Constant gate evaluation under `xaigInterpretation`. -/
@[simp] theorem xaigInterpretation_const (b : Bool) (x : Fin 0 → Bool) :
    xaigInterpretation (.const b) x = b :=
  rfl

/-- Inverter gate evaluation under `xaigInterpretation`. -/
@[simp] theorem xaigInterpretation_not (x : Fin 1 → Bool) :
    xaigInterpretation .not x = !x 0 :=
  rfl

/-- Conjunction gate evaluation under `xaigInterpretation`. -/
@[simp] theorem xaigInterpretation_and (x : Fin 2 → Bool) :
    xaigInterpretation .and x = (x 0 && x 1) :=
  rfl

/-- Exclusive-or gate evaluation under `xaigInterpretation`. -/
@[simp] theorem xaigInterpretation_xor (x : Fin 2 → Bool) :
    xaigInterpretation .xor x = (x 0 ^^ x 1) :=
  rfl

/-- Non-XOR unary-and-binary Boolean basis `B₁ ∪ (B₂ \ {⊕, ≡})` (`main.tex:373-376`). -/
inductive NonXorBinOp where
  /-- Boolean constant (cost 0). -/
  | const (value : Bool)
  /-- Arbitrary unary Boolean operation from `B₁` (cost 0). -/
  | unary (op : Bool → Bool)
  /-- Binary Boolean operation outside `{⊕, ≡}` (cost 1). -/
  | binary (op : Bool → Bool → Bool) (hNotXor : op ≠ xor)
      (hNotXnor : op ≠ fun a b => !(xor a b))

/-- Signature of the non-XOR basis `B₁ ∪ (B₂ \ {⊕, ≡})`. -/
abbrev nonXorBinSignature : Signature where
  Op := NonXorBinOp
  Arity
    | .const _ => 0
    | .unary _ => 1
    | .binary _ _ _ => 2

/-- Standard Boolean interpretation of `nonXorBinSignature`. -/
@[expose] def nonXorBinInterpretation : Interpretation nonXorBinSignature Bool
  | .const b, _ => b
  | .unary f, x => f (x 0)
  | .binary f _ _, x => f (x 0) (x 1)

/-- Constant gate evaluation under `nonXorBinInterpretation`. -/
@[simp] theorem nonXorBinInterpretation_const (b : Bool) (x : Fin 0 → Bool) :
    nonXorBinInterpretation (.const b) x = b :=
  rfl

/-- Unary gate evaluation under `nonXorBinInterpretation`. -/
@[simp] theorem nonXorBinInterpretation_unary (f : Bool → Bool) (x : Fin 1 → Bool) :
    nonXorBinInterpretation (.unary f) x = f (x 0) :=
  rfl

/-- Binary gate evaluation under `nonXorBinInterpretation`. -/
@[simp] theorem nonXorBinInterpretation_binary (f : Bool → Bool → Bool)
    (h1 : f ≠ xor) (h2 : f ≠ fun a b => !(xor a b)) (x : Fin 2 → Bool) :
    nonXorBinInterpretation (.binary f h1 h2) x = f (x 0) (x 1) :=
  rfl

/-- AIG basis operations: binary AND (`∧`), unary NOT (`¬`), and constants (`main.tex:364-370`). -/
inductive AIGOp where
  /-- Boolean constant (cost 0). -/
  | const (value : Bool)
  /-- Unary inverter `¬` (cost 0). -/
  | not
  /-- Binary conjunction `∧` (cost 1). -/
  | and
  deriving DecidableEq

/-- Signature of AIG circuits. -/
abbrev aigSignature : Signature where
  Op := AIGOp
  Arity
    | .const _ => 0
    | .not => 1
    | .and => 2

/-- Standard Boolean interpretation of `aigSignature`. -/
@[expose] def aigInterpretation : Interpretation aigSignature Bool
  | .const b, _ => b
  | .not, x => !x 0
  | .and, x => x 0 && x 1

/-- Constant gate evaluation under `aigInterpretation`. -/
@[simp] theorem aigInterpretation_const (b : Bool) (x : Fin 0 → Bool) :
    aigInterpretation (.const b) x = b :=
  rfl

/-- Inverter gate evaluation under `aigInterpretation`. -/
@[simp] theorem aigInterpretation_not (x : Fin 1 → Bool) :
    aigInterpretation .not x = !x 0 :=
  rfl

/-- Conjunction gate evaluation under `aigInterpretation`. -/
@[simp] theorem aigInterpretation_and (x : Fin 2 → Bool) :
    aigInterpretation .and x = (x 0 && x 1) :=
  rfl

/-- Binary-gate cost for `fullBinSignature`. -/
@[simp] theorem binaryCost_fullBin (op : FullBinOp) :
    binaryCost fullBinSignature op = match op with
      | .binary _ => 1
      | _ => 0 := by
  cases op <;> rfl

/-- Binary-gate cost for `xaigSignature`. -/
@[simp] theorem binaryCost_xaig (op : XAIGOp) :
    binaryCost xaigSignature op = match op with
      | .and | .xor => 1
      | _ => 0 := by
  cases op <;> rfl

/-- Binary-gate cost for `nonXorBinSignature`. -/
@[simp] theorem binaryCost_nonXorBin (op : NonXorBinOp) :
    binaryCost nonXorBinSignature op = match op with
      | .binary _ _ _ => 1
      | _ => 0 := by
  cases op <;> rfl

/-- Binary-gate cost for `aigSignature`. -/
@[simp] theorem binaryCost_aig (op : AIGOp) :
    binaryCost aigSignature op = match op with
      | .and => 1
      | _ => 0 := by
  cases op <;> rfl

/-! ### Signed-Edge AIG Graph Representation (`main.tex:367-370`, Figure 2 right) -/

/-- An edge in a signed-edge AIG graph: either a wire with a negation flag (solid vs. dashed
wire in Figure 2 right) or a Boolean constant. -/
inductive AIGEdge (n g : ℕ) where
  /-- A constant Boolean value. -/
  | const (value : Bool)
  /-- A wire `w` together with an inversion flag `neg` (`true` for dashed/negated edge). -/
  | wire (w : Wire n g) (neg : Bool)
  deriving DecidableEq

/-- Negate a signed AIG edge. -/
@[expose] def AIGEdge.negate {n g : ℕ} : AIGEdge n g → AIGEdge n g
  | .const b => .const (!b)
  | .wire w neg => .wire w (!neg)

/-- Widen a signed AIG edge to a larger gate namespace. -/
@[expose] def AIGEdge.castSucc {n g : ℕ} : AIGEdge n g → AIGEdge n (g + 1)
  | .const b => .const b
  | .wire w neg => .wire w.castSucc neg

/-- One internal AND gate of a signed-edge AIG graph, storing two incoming wires and their
edge-inversion flags (`main.tex:367-370`). -/
@[ext] structure AIGNode (n g : ℕ) where
  /-- First incoming wire. -/
  leftWire : Wire n g
  /-- Inversion flag on the first incoming wire. -/
  leftNeg : Bool
  /-- Second incoming wire. -/
  rightWire : Wire n g
  /-- Inversion flag on the second incoming wire. -/
  rightNeg : Bool
  deriving DecidableEq

/-- A topologically ordered sequence of `g` signed-edge AND gates on `n` inputs. -/
inductive AIGProgram (n : ℕ) : ℕ → Type where
  /-- Empty AIG program with zero AND gates. -/
  | empty : AIGProgram n 0
  /-- Extend an AIG program by one signed-edge AND gate. -/
  | gate {g : ℕ} : AIGProgram n g → AIGNode n g → AIGProgram n (g + 1)

/-- Evaluate a signed-edge AIG program on input `x`, returning the values of its `g` internal
AND gates. -/
@[expose] def AIGProgram.eval {n g : ℕ} : AIGProgram n g → BitString n → Fin g → Bool
  | .empty, _ => Fin.elim0
  | .gate p node, x =>
    let prior := p.eval x
    let l := Wire.elim x prior node.leftWire ^^ node.leftNeg
    let r := Wire.elim x prior node.rightWire ^^ node.rightNeg
    Fin.lastCases (l && r) prior

/-- The last gate of an extended `AIGProgram` evaluates to the AND of its two signed inputs. -/
@[simp] theorem AIGProgram.eval_gate_last {n g : ℕ} (p : AIGProgram n g) (node : AIGNode n g)
    (x : BitString n) :
    (p.gate node).eval x (Fin.last g) =
      ((Wire.elim x (p.eval x) node.leftWire ^^ node.leftNeg) &&
        (Wire.elim x (p.eval x) node.rightWire ^^ node.rightNeg)) := by
  cases node
  simp [AIGProgram.eval]

/-- Earlier gates of an extended `AIGProgram` keep their values. -/
@[simp] theorem AIGProgram.eval_gate_castSucc {n g : ℕ} (p : AIGProgram n g) (node : AIGNode n g)
    (x : BitString n) (j : Fin g) :
    (p.gate node).eval x j.castSucc = p.eval x j := by
  cases node
  simp [AIGProgram.eval]

/-- Evaluate a signed AIG edge against input `x` and gate values `gates`. -/
@[expose] def AIGEdge.eval {n g : ℕ} (x : BitString n) (gates : Fin g → Bool) : AIGEdge n g → Bool
  | .const b => b
  | .wire w neg => Wire.elim x gates w ^^ neg

/-- Evaluation of a constant AIG edge. -/
@[simp] theorem AIGEdge.eval_const {n g : ℕ} (x : BitString n) (gates : Fin g → Bool) (b : Bool) :
    (AIGEdge.const b : AIGEdge n g).eval x gates = b :=
  rfl

/-- Evaluation of a wire AIG edge. -/
@[simp] theorem AIGEdge.eval_wire {n g : ℕ} (x : BitString n) (gates : Fin g → Bool)
    (w : Wire n g) (neg : Bool) :
    (AIGEdge.wire w neg).eval x gates = (Wire.elim x gates w ^^ neg) :=
  rfl

/-- Evaluation of a negated AIG edge negates the evaluated value. -/
@[simp] theorem AIGEdge.eval_negate {n g : ℕ} (x : BitString n) (gates : Fin g → Bool)
    (e : AIGEdge n g) : e.negate.eval x gates = !e.eval x gates := by
  cases e with
  | const b => rfl
  | wire w neg =>
    simp only [negate, eval]
    cases Wire.elim x gates w <;> cases neg <;> rfl

/-- Evaluation of a widened AIG edge after appending a gate preserves its value. -/
@[simp] theorem AIGEdge.eval_castSucc_gate {n g : ℕ} (p : AIGProgram n g) (node : AIGNode n g)
    (x : BitString n) (e : AIGEdge n g) :
    e.castSucc.eval x ((p.gate node).eval x) = e.eval x (p.eval x) := by
  cases node
  cases e with
  | const b => rfl
  | wire w neg =>
    cases w <;> simp [castSucc, eval, AIGProgram.eval]

/-- A signed-edge AIG circuit with `n` inputs, `m` outputs, and `size` internal AND gates
(`main.tex:367-370`, Figure 2 right). -/
structure AIGGraph (n m : ℕ) where
  /-- Number of internal AND gates. -/
  size : ℕ
  /-- Sequence of signed-edge AND gates. -/
  program : AIGProgram n size
  /-- Signed output edges. -/
  outputs : Fin m → AIGEdge n size

/-- Evaluate a signed-edge AIG graph on input `x`. -/
@[expose] def AIGGraph.eval {n m : ℕ} (G : AIGGraph n m) (x : BitString n) : BitString m :=
  fun j => (G.outputs j).eval x (G.program.eval x)

/-- Output `j` of an `AIGGraph` is the evaluation of its `j`-th output edge. -/
@[simp] theorem AIGGraph.eval_apply {n m : ℕ} (G : AIGGraph n m) (x : BitString n) (j : Fin m) :
    G.eval x j = (G.outputs j).eval x (G.program.eval x) :=
  rfl

/-- A signed-edge AIG graph computes `f` if its evaluation equals `f` on every input. -/
@[expose] def AIGGraph.Computes {n m : ℕ} (G : AIGGraph n m)
    (f : BitString n → BitString m) : Prop :=
  ∀ x, G.eval x = f x

end Papers.arxiv_2412_14933
