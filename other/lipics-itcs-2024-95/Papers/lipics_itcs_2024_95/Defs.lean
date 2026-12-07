/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Tzameret, Lu-Ming Zhang, "Stretching
   Demi-Bits and Nondeterministic-Secure Pseudorandomness", lipics-itcs-2024-95, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Nondeterminism
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Nondeterministic-Secure Pseudorandomness

This module formalizes the core definitions from Sections 1 and 3 of Iddo Tzameret and Lu-Ming
Zhang, *"Stretching Demi-Bits and Nondeterministic-Secure Pseudorandomness"* (LIPIcs ITCS 2024,
Article 95, `doi:10.4230/LIPIcs.ITCS.2024.95`), built on the canonical `Cslib` Boolean circuit,
complexity, and multi-tape Turing machine carriers.

## Main definitions

* `NondetCircuit`: nondeterministic (and co-nondeterministic) Boolean circuits (Definition 8),
  with size counting input, nondeterministic witness, and gate counts (Section 3.1).
* `uniformProb`: uniform probability over `{0, 1}^n`.
* `PolyCircuitGenerator`: `P/poly`-computable stretching generator families (Definition 11), plus
  `IsUniformPolyTimeGenerator` for uniform polynomial-time generators (Section 4.1).
* `CombinatorialProperty`, `IsNaturalProperty`, `IsUsefulAgainst`: natural proofs (Definition 10).
* `BreaksDet`, `stdHardness`, `IsStrongPRG`, `StrongPRGConjecture`: standard deterministic
  hardness and strong PRGs (Definitions 12–13, Conjecture 14).
* `BreaksSuper`, `superHardness`, `IsSuperBit`, `SuperBitConjecture`: nondeterministic
  (super-)hardness and super-bits (Definitions 1–2, 15–16, Conjecture 17).
* `BreaksDemi`, `demiHardness`, `IsDemiBit`, `IsSuperPolyDemiBit`, `DemiBitConjecture`:
  demi-hardness, exponential demi-bits, and super-polynomial demi-bits against `NP/poly`
  (Definitions 3–4, 19–20, Conjecture 21, Section 4.1).
* `IsIOSuperBit`, `IsIODemiBit`: infinitely often super-bits and demi-bits (Definition 22).

## Main results

* `superHardness_le_demiHardness`: `H_nh(g) ≤ H_dh(g)` for every generator `g` (Section 1.1, 3.5).
* `IsSuperBit.isDemiBit`: every super-bit is a demi-bit (Section 1.1).
* `uniformProb_append_avg` and `exists_fix_suffix_ge`: averaging lemmas over `BitString (a + b)`
  used in Lemma 23 and Theorem 25.
* `nonvacuity_polyCircuitGenerator`: unconditional non-degenerate witness of the definitions.
-/

public section

namespace Papers.lipics_itcs_2024_95

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open scoped ENNReal

/-! ### Uniform probability on bit strings -/

/-- The uniform probability over `{0, 1}^n` that a Boolean predicate `P` evaluates to `true`. -/
noncomputable def uniformProb {n : ℕ} (P : BitString n → Bool) : ℝ :=
  ((Finset.univ.filter fun x : BitString n => P x = true).card : ℝ) / (2 : ℝ) ^ n

theorem uniformProb_eq_card_div {n : ℕ} (P : BitString n → Bool) :
    uniformProb P =
      ((Finset.univ.filter fun x : BitString n => P x = true).card : ℝ) / (2 : ℝ) ^ n := by
  unfold uniformProb; rfl

theorem uniformProb_nonneg {n : ℕ} (P : BitString n → Bool) : 0 ≤ uniformProb P := by
  unfold uniformProb
  positivity

theorem uniformProb_le_one {n : ℕ} (P : BitString n → Bool) : uniformProb P ≤ 1 := by
  unfold uniformProb
  have hcard : (Finset.univ.filter fun x : BitString n => P x = true).card ≤ 2 ^ n := by
    calc (Finset.univ.filter fun x : BitString n => P x = true).card
        ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hcard

theorem uniformProb_congr {n : ℕ} {P Q : BitString n → Bool} (h : ∀ x, P x = Q x) :
    uniformProb P = uniformProb Q := by
  simp only [uniformProb, h]

theorem uniformProb_mono {n : ℕ} {P Q : BitString n → Bool}
    (h : ∀ x, P x = true → Q x = true) : uniformProb P ≤ uniformProb Q := by
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx

theorem uniformProb_eq_zero_iff {n : ℕ} {P : BitString n → Bool} :
    uniformProb P = 0 ↔ ∀ x : BitString n, P x = false := by
  unfold uniformProb
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  simp only [hpos, or_false, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, Bool.not_eq_true]

theorem uniformProb_const_false (n : ℕ) : uniformProb (fun _ : BitString n => false) = 0 :=
  uniformProb_eq_zero_iff.mpr fun _ => rfl

theorem uniformProb_const_true (n : ℕ) : uniformProb (fun _ : BitString n => true) = 1 := by
  unfold uniformProb
  simp

theorem uniformProb_eq_sum {n : ℕ} (P : BitString n → Bool) :
    uniformProb P = (∑ x : BitString n, if P x = true then (1 : ℝ) else 0) / (2 : ℝ) ^ n := by
  unfold uniformProb
  congr 1
  rw [Finset.sum_boole]

/-- Equivalence between `BitString (a + b)` and `BitString a × BitString b` via `Fin.append`. -/
def bitStringAppendEquiv (a b : ℕ) : BitString a × BitString b ≃ BitString (a + b) where
  toFun p := Fin.append p.1 p.2
  invFun z := (BitString.fstBits z, BitString.sndBits z)
  left_inv p := Prod.ext (BitString.fstBits_append p.1 p.2) (BitString.sndBits_append p.1 p.2)
  right_inv z := BitString.append_fstBits_sndBits z

@[simp] theorem bitStringAppendEquiv_apply (a b : ℕ) (x : BitString a) (y : BitString b) :
    bitStringAppendEquiv a b (x, y) = Fin.append x y := by
  unfold bitStringAppendEquiv; rfl

/-- Uniform probability over `BitString (a + b)` equals the average over the suffix `BitString b`
of the uniform probability over the prefix `BitString a`. -/
theorem uniformProb_append_avg {a b : ℕ} (P : BitString (a + b) → Bool) :
    uniformProb P =
      (∑ w : BitString b, uniformProb (fun x : BitString a => P (Fin.append x w))) /
        (2 : ℝ) ^ b := by
  rw [uniformProb_eq_sum]
  have hsum :
      (∑ z : BitString (a + b), if P z = true then (1 : ℝ) else 0) =
        ∑ w : BitString b, ∑ x : BitString a, if P (Fin.append x w) = true then (1 : ℝ) else 0 := by
    rw [← (bitStringAppendEquiv a b).sum_comp]
    rw [Fintype.sum_prod_type_right]
    rfl
  rw [hsum]
  simp_rw [uniformProb_eq_sum]
  rw [← Finset.sum_div, div_div, ← pow_add]

/-- Averaging principle on `BitString b`: if the average of `f` over `BitString b` is at least `c`,
then some `w : BitString b` achieves `f w ≥ c`. -/
theorem exists_ge_of_avg_ge {b : ℕ} {f : BitString b → ℝ} {c : ℝ}
    (h : c ≤ (∑ w : BitString b, f w) / (2 : ℝ) ^ b) :
    ∃ w : BitString b, c ≤ f w := by
  by_contra hall
  push Not at hall
  have hlt : ∑ w : BitString b, f w < ∑ _w : BitString b, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => hall w
  have hcard : (∑ _w : BitString b, c) = (2 : ℝ) ^ b * c := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard] at hlt
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hle : (2 : ℝ) ^ b * c ≤ ∑ w : BitString b, f w := by
    have := (le_div_iff₀ hpos).mp h
    linarith
  linarith

/-- Suffix-fixing averaging for a difference of uniform probabilities over `BitString (a + b)`. -/
theorem exists_fix_suffix_diff_ge {a b : ℕ} {P Q : BitString (a + b) → Bool} {c : ℝ}
    (h : c ≤ uniformProb P - uniformProb Q) :
    ∃ w : BitString b,
      c ≤ uniformProb (fun x : BitString a => P (Fin.append x w)) -
        uniformProb (fun x : BitString a => Q (Fin.append x w)) := by
  apply exists_ge_of_avg_ge
  rw [Finset.sum_sub_distrib, sub_div, ← uniformProb_append_avg P, ← uniformProb_append_avg Q]
  exact h

/-- Suffix-fixing averaging for a single uniform probability over `BitString (a + b)`. -/
theorem exists_fix_suffix_ge {a b : ℕ} {P : BitString (a + b) → Bool} {c : ℝ}
    (h : c ≤ uniformProb P) :
    ∃ w : BitString b, c ≤ uniformProb (fun x : BitString a => P (Fin.append x w)) := by
  apply exists_ge_of_avg_ge
  rw [← uniformProb_append_avg P]
  exact h

/-! ### Nondeterministic Boolean circuits (Definition 8) -/

/-- A nondeterministic (or co-nondeterministic) single-output Boolean circuit on `n` primary input
bits with `witnessLen` nondeterministic input bits (Definition 8). -/
@[ext]
structure NondetCircuit (n : ℕ) where
  /-- Number of nondeterministic input bits `|r̄|`. -/
  witnessLen : ℕ
  /-- Underlying De Morgan Boolean circuit on `n + witnessLen` inputs with `1` output bit. -/
  circuit : Circuit signature (n + witnessLen) 1

/-- Total size of a nondeterministic circuit (Section 3.1): input gates (`n`), nondeterministic
input gates (`witnessLen`), and internal gates (`circuit.size`). -/
@[expose] def NondetCircuit.size {n : ℕ} (D : NondetCircuit n) : ℕ :=
  n + D.witnessLen + D.circuit.size

theorem NondetCircuit.le_size_input {n : ℕ} (D : NondetCircuit n) : n ≤ D.size := by
  cases D; unfold NondetCircuit.size; omega

theorem NondetCircuit.witnessLen_le_size {n : ℕ} (D : NondetCircuit n) : D.witnessLen ≤ D.size := by
  cases D; unfold NondetCircuit.size; omega

theorem NondetCircuit.circuit_size_le_size {n : ℕ} (D : NondetCircuit n) :
    D.circuit.size ≤ D.size := by
  cases D; unfold NondetCircuit.size; omega

/-- Nondeterministic acceptance (Definition 8): `D` accepts `x` iff there exists an assignment `r`
to the nondeterministic bits such that `D.circuit(x, r) = 1`. -/
def NondetCircuit.accepts {n : ℕ} (D : NondetCircuit n) (x : BitString n) : Bool :=
  existsGuess (fun z : BitString (n + D.witnessLen) => D.circuit.eval interpretation z 0) x

/-- Co-nondeterministic acceptance (Definition 8): `D` accepts `x` iff every assignment `r` to the
nondeterministic bits yields `D.circuit(x, r) = 1`. -/
def NondetCircuit.coAccepts {n : ℕ} (D : NondetCircuit n) (x : BitString n) : Bool :=
  forallGuess (fun z : BitString (n + D.witnessLen) => D.circuit.eval interpretation z 0) x

theorem NondetCircuit.accepts_eq_true_iff {n : ℕ} (D : NondetCircuit n) (x : BitString n) :
    D.accepts x = true ↔
      ∃ r : BitString D.witnessLen, D.circuit.eval interpretation (Fin.append x r) 0 = true := by
  cases D; simp [NondetCircuit.accepts, existsGuess]

theorem NondetCircuit.accepts_eq_false_iff {n : ℕ} (D : NondetCircuit n) (x : BitString n) :
    D.accepts x = false ↔
      ∀ r : BitString D.witnessLen, D.circuit.eval interpretation (Fin.append x r) 0 = false := by
  cases D; simp [NondetCircuit.accepts, existsGuess]

theorem NondetCircuit.coAccepts_eq_true_iff {n : ℕ} (D : NondetCircuit n) (x : BitString n) :
    D.coAccepts x = true ↔
      ∀ r : BitString D.witnessLen, D.circuit.eval interpretation (Fin.append x r) 0 = true := by
  cases D; simp [NondetCircuit.coAccepts, forallGuess]

/-- Build a nondeterministic circuit from a deterministic verifier Boolean function with witness
length `w`, achieving optimal gate count `complexity interpretation (single V)`. -/
noncomputable def NondetCircuit.ofVerifier {n w : ℕ} (V : BooleanFunction (n + w)) :
    NondetCircuit n where
  witnessLen := w
  circuit :=
    Classical.choose (exists_computes_size_eq_complexity (I := interpretation) (f := single V))

theorem NondetCircuit.ofVerifier_size {n w : ℕ} (V : BooleanFunction (n + w)) :
    (NondetCircuit.ofVerifier V).size = n + w + complexity interpretation (single V) := by
  unfold NondetCircuit.size NondetCircuit.ofVerifier
  have h := Classical.choose_spec
    (exists_computes_size_eq_complexity (I := interpretation) (f := single V))
  dsimp only
  omega

theorem NondetCircuit.ofVerifier_accepts {n w : ℕ} (V : BooleanFunction (n + w))
    (x : BitString n) :
    (NondetCircuit.ofVerifier V).accepts x = existsGuess V x := by
  have h := Classical.choose_spec
    (exists_computes_size_eq_complexity (I := interpretation) (f := single V))
  have heval : ∀ z, (Classical.choose
      (exists_computes_size_eq_complexity (I := interpretation) (f := single V))).eval
        interpretation z 0 = V z :=
    Circuit.computes_single_iff.mp h.1
  simp only [NondetCircuit.accepts, NondetCircuit.ofVerifier, existsGuess, heval]

/-! ### Natural properties (Definition 10) -/

/-- A combinatorial property of Boolean functions (Section 3.3). -/
abbrev CombinatorialProperty := ∀ n : ℕ, Set (BooleanFunction n)

/-- A combinatorial property `C` is `Γ`-natural (Definition 10) if some sub-property `C' ⊆ C` is
constructible in `Γ` (on truth-table encodings) and large (`|C'_n| ≥ 2^{-O(n)} |F_n|`). -/
@[expose] def IsNaturalProperty (Γ : Set (Language Bool)) (C : CombinatorialProperty) : Prop :=
  ∃ C' : CombinatorialProperty,
    (∀ n, C' n ⊆ C n) ∧
    (∃ L ∈ Γ, ∀ (n : ℕ) (f : BooleanFunction n),
      f ∈ C' n ↔ (List.ofFn fun i : Fin (2 ^ n) => f ((BitString.equivFin n).symm i)) ∈ L) ∧
    (∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
      ((C' n).ncard : ℝ) ≥
        (2 : ℝ) ^ (-((c * n : ℕ) : ℝ)) * (Fintype.card (BooleanFunction n) : ℝ))

/-- A combinatorial property `C` is useful against a complexity class `Λ` (Definition 10) if no
function family in `Λ` belongs to `C` infinitely often. -/
@[expose] def IsUsefulAgainst (Λ : Set (Language Bool)) (C : CombinatorialProperty) : Prop :=
  ∀ f : ∀ n : ℕ, BooleanFunction n,
    (∃ᶠ n : ℕ in atTop, f n ∈ C n) →
    ({x : List Bool | f x.length (fun i => x[i]) = true} : Language Bool) ∉ Λ

/-! ### Generators (Definition 11) -/

/-- A `P/poly`-computable stretching generator family `g_n : {0, 1}^n → {0, 1}^{outLen n}`
(Definition 11). -/
structure PolyCircuitGenerator where
  /-- Stretching output length function `l : ℕ → ℕ`. -/
  outLen : ℕ → ℕ
  /-- Strictly stretching: `l(n) > n` for every `n`. -/
  stretching : ∀ n : ℕ, n < outLen n
  /-- Output length is polynomially bounded (since `g ∈ P/poly` has polynomial total size). -/
  outLen_poly : PolynomiallyBounded outLen
  /-- Evaluation map at each input length `n`. -/
  eval : ∀ n : ℕ, BitString n → BitString (outLen n)
  /-- `g` is computable in `P/poly` (polynomial-size Boolean circuits). -/
  inPPoly : PolynomiallyBounded (fun n => complexity interpretation (eval n))

/-- The total `List Bool → List Bool` function associated to a length-indexed generator family. -/
@[expose] def listEvalOfFamily {l : ℕ → ℕ} (g : ∀ n, BitString n → BitString (l n))
    (x : List Bool) : List Bool :=
  List.ofFn (g x.length fun i : Fin x.length => x[i])

theorem length_listEvalOfFamily {l : ℕ → ℕ} (g : ∀ n, BitString n → BitString (l n))
    (x : List Bool) : (listEvalOfFamily g x).length = l x.length := by
  simp [listEvalOfFamily]

theorem getElem_listEvalOfFamily {l : ℕ → ℕ}
    (g : ∀ n, BitString n → BitString (l n)) (x : List Bool) (j : ℕ) (hj : j < l x.length) :
    (listEvalOfFamily g x)[j]'(by rw [length_listEvalOfFamily]; exact hj) =
      g x.length (fun i => x[i.val]) ⟨j, hj⟩ := by
  have h : (listEvalOfFamily g x)[j]'(by rw [length_listEvalOfFamily]; exact hj) =
      (List.ofFn (g x.length fun i : Fin x.length => x[i]))[j]'(by
        rw [List.length_ofFn]; exact hj) := rfl
  rw [h, List.getElem_ofFn]; rfl

@[simp] theorem listEvalOfFamily_ofFn {l : ℕ → ℕ} (f : ∀ n, BitString n → BitString (l n))
    {n : ℕ} (v : BitString n) :
    listEvalOfFamily f (List.ofFn v) = List.ofFn (f n v) := by
  refine List.ext_getElem (by simp [length_listEvalOfFamily]) fun i hi _ => ?_
  have aux : ∀ {m : ℕ} (hm : n = m) (w : BitString m),
      (∀ j : Fin m, w j = v (Fin.cast hm.symm j)) →
      (f m w) ⟨i, by subst hm; simpa [length_listEvalOfFamily] using hi⟩ =
        (f n v) ⟨i, by simpa [length_listEvalOfFamily] using hi⟩ := by
    rintro m rfl w hw; rw [show w = v from funext hw]
  simp only [listEvalOfFamily, List.getElem_ofFn]
  exact aux List.length_ofFn.symm (fun j => (List.ofFn v)[j]) fun j => by
    simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl

/-- A generator family is computable in uniform polynomial time (Section 4.1) if its associated
bit-string map `List Bool → List Bool` is `Turing.MultiTapeTM.ComputableInPolyTime`. -/
@[expose] def IsUniformPolyTimeGenerator {l : ℕ → ℕ} (g : ∀ n, BitString n → BitString (l n)) :
    Prop :=
  Turing.MultiTapeTM.ComputableInPolyTime (listEvalOfFamily g)
    Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits

/-! ### Standard, nondeterministic (super-), and demi-hardness (Definitions 1–4, 12–22) -/

/-- A deterministic circuit of size at most `s` breaks `g` (Definition 12). -/
@[expose] def BreaksDet {n l : ℕ} (g : BitString n → BitString l) (s : ℕ) : Prop :=
  0 < s ∧ ∃ D : Circuit signature l 1,
    l + D.size ≤ s ∧
    |uniformProb (fun y => D.eval interpretation y 0) -
      uniformProb (fun x => D.eval interpretation (g x) 0)| ≥ (1 : ℝ) / s

/-- Standard deterministic hardness `H(g_n)` (Definition 12). -/
noncomputable def stdHardness {n l : ℕ} (g : BitString n → BitString l) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : BreaksDet g s), (s : ℕ∞)

/-- A generator `g` is a strong PRG (Definition 13). -/
@[expose] def IsStrongPRG (g : PolyCircuitGenerator) : Prop :=
  ∀ (D : ∀ n, Circuit signature (g.outLen n) 1),
    PolynomiallyBounded (fun n => (D n).size) →
    ∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in atTop,
      |uniformProb (fun y => (D n).eval interpretation y 0) -
        uniformProb (fun x => (D n).eval interpretation (g.eval n x) 0)| <
          (1 : ℝ) / (((p.eval n : ℕ) : ℝ) + 1)

/-- Conjecture 14: Strong PRGs exist. -/
@[expose] def StrongPRGConjecture : Prop :=
  ∃ g : PolyCircuitGenerator, IsStrongPRG g

/-- A nondeterministic circuit of size at most `s` breaks `g` in the super-bit sense
(Definitions 1 and 15). -/
@[expose] def BreaksSuper {n l : ℕ} (g : BitString n → BitString l) (s : ℕ) : Prop :=
  0 < s ∧ ∃ D : NondetCircuit l,
    D.size ≤ s ∧
    uniformProb D.accepts - uniformProb (fun x => D.accepts (g x)) ≥ (1 : ℝ) / s

/-- Nondeterministic hardness (super-hardness) `H_nh(g_n)` (Definitions 1 and 15). -/
noncomputable def superHardness {n l : ℕ} (g : BitString n → BitString l) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : BreaksSuper g s), (s : ℕ∞)

/-- A nondeterministic circuit of size at most `s` breaks `g` in the demi-bit sense
(Definitions 3 and 19). -/
@[expose] def BreaksDemi {n l : ℕ} (g : BitString n → BitString l) (s : ℕ) : Prop :=
  0 < s ∧ ∃ D : NondetCircuit l,
    D.size ≤ s ∧
    uniformProb D.accepts ≥ (1 : ℝ) / s ∧
    uniformProb (fun x => D.accepts (g x)) = 0

/-- Demi-hardness `H_dh(g_n)` (Definitions 3 and 19). -/
noncomputable def demiHardness {n l : ℕ} (g : BitString n → BitString l) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : BreaksDemi g s), (s : ℕ∞)

theorem BreaksDemi.breaksSuper {n l : ℕ} {g : BitString n → BitString l} {s : ℕ}
    (h : BreaksDemi g s) : BreaksSuper g s := by
  obtain ⟨hs, D, hsize, hacc, hzero⟩ := h
  exact ⟨hs, D, hsize, by linarith⟩

/-- Section 1.1 / 3.5 observation: `H_nh(g) ≤ H_dh(g)` for every generator `g`. -/
theorem superHardness_le_demiHardness {n l : ℕ} (g : BitString n → BitString l) :
    superHardness g ≤ demiHardness g := by
  unfold superHardness demiHardness
  exact le_iInf fun s => le_iInf fun hs => iInf₂_le s hs.breaksSuper

theorem superHardness_le_of_breaksSuper {n l : ℕ} {g : BitString n → BitString l} {s : ℕ}
    (h : BreaksSuper g s) : superHardness g ≤ (s : ℕ∞) :=
  iInf₂_le s h

theorem demiHardness_le_of_breaksDemi {n l : ℕ} {g : BitString n → BitString l} {s : ℕ}
    (h : BreaksDemi g s) : demiHardness g ≤ (s : ℕ∞) :=
  iInf₂_le s h

private theorem ofReal_le_toENNReal_iInf_iff {P : ℕ → Prop} {B : ℝ} :
    ENNReal.ofReal B ≤ (⨅ (s : ℕ) (_ : P s), (s : ℕ∞) : ℕ∞).toENNReal ↔
      ∀ s : ℕ, P s → B ≤ (s : ℝ) := by
  constructor
  · intro h s hs
    have hle : ENNReal.ofReal B ≤ (s : ℝ≥0∞) := by
      calc ENNReal.ofReal B
          ≤ (⨅ (k : ℕ) (_ : P k), (k : ℕ∞) : ℕ∞).toENNReal := h
        _ ≤ ((s : ℕ∞)).toENNReal := ENat.toENNReal_mono (iInf₂_le s hs)
        _ = (s : ℝ≥0∞) := by simp
    by_cases hB : 0 ≤ B
    · rw [← ENNReal.ofReal_natCast s] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg s)).mp hle
    · linarith [Nat.cast_nonneg (α := ℝ) s]
  · intro h
    by_cases hB : B ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hB]
      exact zero_le
    · push Not at hB
      have hceil : (⌈B⌉₊ : ℕ∞) ≤ ⨅ (s : ℕ) (_ : P s), (s : ℕ∞) := by
        refine le_iInf fun s => le_iInf fun hs => ?_
        exact_mod_cast Nat.ceil_le.mpr (h s hs)
      calc ENNReal.ofReal B
          ≤ ENNReal.ofReal (⌈B⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil B)
        _ = ((⌈B⌉₊ : ℕ∞)).toENNReal := by simp
        _ ≤ (⨅ (s : ℕ) (_ : P s), (s : ℕ∞) : ℕ∞).toENNReal := ENat.toENNReal_mono hceil

/-- Characterization of a lower bound `B ≤ H_nh(g)` avoiding `ℕ∞.toReal` pitfalls. -/
theorem ofReal_le_superHardness_iff {n l : ℕ} {g : BitString n → BitString l} {B : ℝ} :
    ENNReal.ofReal B ≤ (superHardness g : ℝ≥0∞) ↔ ∀ s : ℕ, BreaksSuper g s → B ≤ (s : ℝ) :=
  ofReal_le_toENNReal_iInf_iff

/-- Characterization of a lower bound `B ≤ H_dh(g)` avoiding `ℕ∞.toReal` pitfalls. -/
theorem ofReal_le_demiHardness_iff {n l : ℕ} {g : BitString n → BitString l} {B : ℝ} :
    ENNReal.ofReal B ≤ (demiHardness g : ℝ≥0∞) ↔ ∀ s : ℕ, BreaksDemi g s → B ≤ (s : ℝ) :=
  ofReal_le_toENNReal_iInf_iff

/-- Exponential super-hardness: `g` is a super-bit(s) generator (Definitions 2 and 16). -/
@[expose] def IsSuperBit (g : PolyCircuitGenerator) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ≤ (superHardness (g.eval n) : ℝ≥0∞)

/-- Exponential demi-hardness: `g` is a demi-bit(s) generator (Definitions 4 and 20). -/
@[expose] def IsDemiBit (g : PolyCircuitGenerator) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ≤ (demiHardness (g.eval n) : ℝ≥0∞)

/-- Super-polynomial demi-hardness against `NP/poly` (used in Proposition 26 and Section 4.1):
no polynomial-size (in output length) nondeterministic circuit breaks `g` for infinitely many
`n`. -/
@[expose] def IsSuperPolyDemiBit {l : ℕ → ℕ} (g : ∀ n, BitString n → BitString (l n)) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ (l n + 1) ^ k → ¬ BreaksDemi (g n) s

/-- Section 1.1 observation: every super-bit is also a demi-bit. -/
theorem IsSuperBit.isDemiBit {g : PolyCircuitGenerator} (hg : IsSuperBit g) : IsDemiBit g := by
  obtain ⟨ε, hε, hfreq⟩ := hg
  refine ⟨ε, hε, hfreq.mono fun n hn => hn.trans ?_⟩
  exact ENat.toENNReal_mono (superHardness_le_demiHardness (g.eval n))

/-- Infinitely often super-bits (Definition 22). -/
@[expose] def IsIOSuperBit (g : PolyCircuitGenerator) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ≤ (superHardness (g.eval n) : ℝ≥0∞)

/-- Infinitely often demi-bits (Definition 22). -/
@[expose] def IsIODemiBit (g : PolyCircuitGenerator) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ≤ (demiHardness (g.eval n) : ℝ≥0∞)

/-- Conjecture 17 (Super-bit conjecture [25]): there exists a 1-super-bit. -/
@[expose] def SuperBitConjecture : Prop :=
  ∃ g : PolyCircuitGenerator, (∀ n, g.outLen n = n + 1) ∧ IsSuperBit g

/-- Conjecture 21 (Demi-bit conjecture [25]): there exists a 1-demi-bit. -/
@[expose] def DemiBitConjecture : Prop :=
  ∃ g : PolyCircuitGenerator, (∀ n, g.outLen n = n + 1) ∧ IsDemiBit g

theorem superBitConjecture_imp_demiBitConjecture : SuperBitConjecture → DemiBitConjecture := by
  rintro ⟨g, hout, hsup⟩
  exact ⟨g, hout, hsup.isDemiBit⟩

/-! ### Non-vacuity witness -/

/-- The padding generator `x ↦ x ++ [false]` is a concrete non-degenerate `PolyCircuitGenerator`
broken by a linear-size nondeterministic circuit that checks the last bit. -/
theorem nonvacuity_polyCircuitGenerator :
    ∃ g : PolyCircuitGenerator,
      (∀ n, g.outLen n = n + 1) ∧
      (∀ n, BreaksDemi (g.eval n) (n + 2)) ∧
      (∀ n, superHardness (g.eval n) ≤ demiHardness (g.eval n)) := by
  let evalFn : ∀ n, BitString n → BitString (n + 1) :=
    fun n x => Fin.append x (fun _ : Fin 1 => false)
  have hpoly : PolynomiallyBounded (fun n => complexity interpretation (evalFn n)) := by
    refine PolynomiallyBounded.mono_of_le (g := fun _ => 2)
      (PolynomiallyBounded.const 2) fun n => ?_
    let ρ : Fin (n + 1) → Fin n ⊕ Bool := fun i =>
      if h : i.val < n then .inl ⟨i.val, h⟩ else .inr false
    have heq : evalFn n = substitute ρ := by
      funext x i
      by_cases h : i.val < n
      · have hcast : i = Fin.castAdd 1 ⟨i.val, h⟩ := by ext; rfl
        rw [hcast]
        simp only [evalFn, Fin.append_left, substitute, ρ, Fin.val_castAdd, h, dite_true,
          Sum.elim_inl]
      · have hlast : i = Fin.natAdd n 0 := by ext; dsimp; omega
        rw [hlast]
        simp [evalFn, substitute, ρ]
    rw [heq]
    exact complexity_substitute_le_two ρ
  let g : PolyCircuitGenerator :=
    { outLen := fun n => n + 1
      stretching := fun n => Nat.lt_succ_self n
      outLen_poly := PolynomiallyBounded.id.add (.const 1)
      eval := evalFn
      inPPoly := hpoly }
  refine ⟨g, fun _ => rfl, fun n => ?_, fun n => superHardness_le_demiHardness (g.eval n)⟩
  refine ⟨by omega, ?_⟩
  let C : Circuit signature ((n + 1) + 0) 1 :=
    Circuit.wiring signature fun _ => Fin.castAdd 0 (Fin.natAdd n 0)
  let D : NondetCircuit (n + 1) := ⟨0, C⟩
  have hacc : ∀ y : BitString (n + 1), D.accepts y = y (Fin.natAdd n 0) := by
    intro y
    simp only [D, C, NondetCircuit.accepts, existsGuess, Circuit.eval_wiring,
      Function.comp_apply, Fin.append_left]
    cases hy : y (Fin.natAdd n 0) <;> simp
  refine ⟨D, ?_, ?_, ?_⟩
  · simp only [D, C, g, NondetCircuit.size, Circuit.size_wiring]; omega
  · rw [uniformProb_congr hacc]
    have havg := uniformProb_append_avg (a := n) (b := 1)
      (fun y : BitString (n + 1) => y (Fin.natAdd n 0))
    rw [havg]
    have hsum :
        (∑ w : BitString 1,
          uniformProb (fun x : BitString n => (Fin.append x w) (Fin.natAdd n 0))) = 1 := by
      have h1 : ∀ w : BitString 1,
          uniformProb (fun x : BitString n => (Fin.append x w) (Fin.natAdd n 0)) =
            if w 0 = true then 1 else 0 := by
        intro w
        have hpt : ∀ x : BitString n, (Fin.append x w) (Fin.natAdd n 0) = w 0 := fun x =>
          Fin.append_right x w 0
        rw [uniformProb_congr hpt]
        cases hw : w 0
        · simp [uniformProb_const_false]
        · simp [uniformProb_const_true]
      simp_rw [h1]
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
      simp
    rw [hsum, pow_one]
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
    exact one_div_le_one_div_of_le (by norm_num) hn2
  · rw [uniformProb_eq_zero_iff]
    intro x
    rw [hacc]
    simp [g, evalFn]

end Papers.lipics_itcs_2024_95
