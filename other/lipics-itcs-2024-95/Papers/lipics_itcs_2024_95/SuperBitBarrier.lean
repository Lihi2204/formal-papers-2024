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

public import Papers.lipics_itcs_2024_95.Defs
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
import CslibFrontier.Crypto.Computational.GGM.Circuit
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized/Oracle Circuits and the Super-Bit Natural Proofs Barrier

This module formalizes Definitions 7 and 9 (Section 3.2) and Theorem 5 / Theorem 18
(Sections 1.2 & 3.5) of Iddo Tzameret and Lu-Ming Zhang, *"Stretching Demi-Bits and
Nondeterministic-Secure Pseudorandomness"* (LIPIcs ITCS 2024, Article 95,
`doi:10.4230/LIPIcs.ITCS.2024.95`).

## Main definitions

* `RandomizedCircuit`, `RandomizedCircuit.size`, `RandomizedCircuit.acceptProb`: randomized
  Boolean circuits with `randomLen` random input bits (Definition 7).
* `OracleCircuit`, `OracleCircuit.eval`, `OracleCircuit.size`: oracle Boolean circuits over
  `oracleSignature` (Definition 9).
* `NtildePQPoly`, `PPolyLang`: quasi-polynomial-size nondeterministic circuits (`N\tilde{P}/qpoly`)
  and `P/poly`.
* `superBitDouble`: length-doubling generator obtained by iterating a 1-super-bit generator `k`
  times.

## Main results

* `theorem5_rudich_barrier`, `theorem18_rudich_barrier`: Rudich's natural proofs barrier
  (Theorems 5 and 18): under `SuperBitConjecture`, no `N\tilde{P}/qpoly`-natural combinatorial
  property is useful against `P/poly`.
-/

public section

namespace Papers.lipics_itcs_2024_95

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.Crypto Filter Finset Function
open scoped BigOperators ENNReal

/-! ### Randomized circuits (Definition 7) -/

/-- A randomized (probabilistic) single-output Boolean circuit on `n` standard input bits with
`randomLen` random input bits (Definition 7, Section 3.2). -/
@[ext]
structure RandomizedCircuit (n : ℕ) where
  /-- Number of random input bits `|r̄|`. -/
  randomLen : ℕ
  /-- Underlying De Morgan Boolean circuit on `n + randomLen` inputs with `1` output bit. -/
  circuit : Circuit signature (n + randomLen) 1

/-- Total size of a randomized circuit (Section 3.1 & Definition 7): standard input gates (`n`),
random input gates (`randomLen`), and internal gates (`circuit.size`). -/
def RandomizedCircuit.size {n : ℕ} (C : RandomizedCircuit n) : ℕ :=
  n + C.randomLen + C.circuit.size

theorem RandomizedCircuit.le_size_input {n : ℕ} (C : RandomizedCircuit n) : n ≤ C.size := by
  cases C; unfold RandomizedCircuit.size; omega

theorem RandomizedCircuit.randomLen_le_size {n : ℕ} (C : RandomizedCircuit n) :
    C.randomLen ≤ C.size := by
  cases C; unfold RandomizedCircuit.size; omega

theorem RandomizedCircuit.circuit_size_le_size {n : ℕ} (C : RandomizedCircuit n) :
    C.circuit.size ≤ C.size := by
  cases C; unfold RandomizedCircuit.size; omega

/-- Acceptance probability of a randomized circuit `C` on input `x` over uniformly random bits
`r ∈ {0, 1}^{C.randomLen}` (Definition 7). -/
noncomputable def RandomizedCircuit.acceptProb {n : ℕ} (C : RandomizedCircuit n)
    (x : BitString n) : ℝ :=
  uniformProb (fun r : BitString C.randomLen =>
    C.circuit.eval interpretation (Fin.append x r) 0)

theorem RandomizedCircuit.acceptProb_nonneg {n : ℕ} (C : RandomizedCircuit n)
    (x : BitString n) : 0 ≤ C.acceptProb x :=
  uniformProb_nonneg (fun r => C.circuit.eval interpretation (Fin.append x r) 0)

theorem RandomizedCircuit.acceptProb_le_one {n : ℕ} (C : RandomizedCircuit n)
    (x : BitString n) : C.acceptProb x ≤ 1 :=
  uniformProb_le_one (fun r => C.circuit.eval interpretation (Fin.append x r) 0)

/-! ### Oracle circuits (Definition 9) -/

/-- An oracle Boolean circuit with `n` input bits and `m` output bits over `oracleSignature`
(Definition 9, Section 3.2), allowing oracle gates of arbitrary arity. -/
@[ext]
structure OracleCircuit (n m : ℕ) where
  /-- Underlying circuit over `oracleSignature`. -/
  circuit : Circuit oracleSignature n m

/-- Evaluate an oracle circuit relative to an oracle language `A : Language Bool` using
`oracleInterpretation A`. -/
noncomputable def OracleCircuit.eval {n m : ℕ} (C : OracleCircuit n m) (A : Language Bool)
    (x : BitString n) : BitString m :=
  C.circuit.eval (oracleInterpretation A) x

/-- Total size of an oracle circuit (counting input gates, De Morgan gates, and oracle gates,
matching Section 3.1). -/
def OracleCircuit.size {n m : ℕ} (C : OracleCircuit n m) : ℕ :=
  n + C.circuit.size

/-- Embed a standard De Morgan circuit into an oracle circuit with the same size and semantics. -/
def OracleCircuit.ofCircuit {n m : ℕ} (c : Circuit signature n m) : OracleCircuit n m :=
  ⟨c.mapOp toOracle⟩

@[simp]
theorem OracleCircuit.size_ofCircuit {n m : ℕ} (c : Circuit signature n m) :
    (OracleCircuit.ofCircuit c).size = n + c.size := by
  simp [OracleCircuit.size, OracleCircuit.ofCircuit]

@[simp]
theorem OracleCircuit.eval_ofCircuit {n m : ℕ} (c : Circuit signature n m) (A : Language Bool)
    (x : BitString n) :
    (OracleCircuit.ofCircuit c).eval A x = c.eval interpretation x := by
  simp only [OracleCircuit.eval, OracleCircuit.ofCircuit]
  exact Circuit.eval_mapOp c x

/-! ### Complexity classes `N\tilde{P}/qpoly` and `P/poly` -/

/-- Quasi-polynomial-size nondeterministic circuits (`N\tilde{P}/qpoly`, Sections 1.2 & 3.5). -/
def NtildePQPoly : Set (Language Bool) :=
  {L | ∃ (D : ∀ n, NondetCircuit n) (c : ℕ),
    (∀ᶠ n in Filter.atTop, (D n).size ≤ 2 ^ ((Nat.log2 (n + 2)) ^ c)) ∧
    ∀ x : List Bool, x ∈ L ↔ (D x.length).accepts (fun i => x[i]) = true}

/-- Alias for `Cslib.Circuits.Boolean.PPoly` as a set of Boolean languages. -/
abbrev PPolyLang : Set (Language Bool) := PPoly

/-! ### Helper infrastructure for hybrid arguments and circuit composition -/

private theorem uniformProb_eq_expect {n : ℕ} (P : BitString n → Bool) :
    uniformProb P = 𝔼 x : BitString n, if P x = true then (1 : ℝ) else 0 := by
  rw [uniformProb_eq_sum, Fintype.expect_eq_sum_div_card]
  simp

private def castBitString {m n : ℕ} (h : m = n) (x : BitString m) : BitString n :=
  fun i => x (Fin.cast h.symm i)

@[simp]
private theorem castBitString_apply {m n : ℕ} (h : m = n) (x : BitString m) (i : Fin n) :
    castBitString h x i = x (Fin.cast h.symm i) :=
  rfl

private theorem complexity_castBitString {m n : ℕ} (h : m = n) :
    complexity interpretation (castBitString h) = 0 := by
  change complexity interpretation (fun x => x ∘ Fin.cast h.symm) = 0
  exact complexity_wiring (Fin.cast h.symm)

private noncomputable def nondetPrecomp {a b : ℕ} (f : BitString a → BitString b)
    (D : NondetCircuit b) : NondetCircuit a :=
  NondetCircuit.ofVerifier fun z : BitString (a + D.witnessLen) =>
    D.circuit.eval interpretation (Fin.append (f (BitString.fstBits z)) (BitString.sndBits z)) 0

private theorem nondetPrecomp_accepts {a b : ℕ} (f : BitString a → BitString b)
    (D : NondetCircuit b) (x : BitString a) :
    (nondetPrecomp f D).accepts x = D.accepts (f x) := by
  rw [nondetPrecomp, NondetCircuit.ofVerifier_accepts, Bool.eq_iff_iff]
  simp only [existsGuess, decide_eq_true_eq, NondetCircuit.accepts_eq_true_iff,
    BitString.fstBits_append, BitString.sndBits_append]

private theorem nondetPrecomp_size_le {a b : ℕ} (f : BitString a → BitString b)
    (D : NondetCircuit b) :
    (nondetPrecomp f D).size ≤ a + 2 * D.size + complexity interpretation f := by
  have h1 : complexity interpretation (single fun y : BitString (b + D.witnessLen) =>
      D.circuit.eval interpretation y 0) ≤ D.circuit.size := by
    refine complexity_le_of_computes D.circuit ?_
    intro y
    funext i
    exact congrArg (D.circuit.eval interpretation y) (Subsingleton.elim i 0)
  have hfst_eq : (fun z : BitString (a + D.witnessLen) => f (BitString.fstBits z)) =
      f ∘ (fun z : BitString (a + D.witnessLen) => z ∘ Fin.castAdd D.witnessLen) := by
    funext z
    exact congrArg f (funext (BitString.fstBits_apply z))
  have hsnd_eq : (BitString.sndBits (a := a) (b := D.witnessLen)) =
      (fun z : BitString (a + D.witnessLen) => z ∘ Fin.natAdd a) := by
    funext z i; exact BitString.sndBits_apply z i
  have h2 : complexity interpretation (fun z : BitString (a + D.witnessLen) =>
      Fin.append (f (BitString.fstBits z)) (BitString.sndBits z)) ≤
      complexity interpretation f := by
    have hf : complexity interpretation (fun z : BitString (a + D.witnessLen) =>
        f (BitString.fstBits z)) ≤ complexity interpretation f := by
      rw [hfst_eq]
      have hcomp := complexity_comp_le (I := interpretation)
        (fun z : BitString (a + D.witnessLen) => z ∘ Fin.castAdd D.witnessLen) f
      simpa [complexity_wiring] using hcomp
    have hsnd : complexity interpretation (BitString.sndBits (a := a) (b := D.witnessLen)) = 0 := by
      rw [hsnd_eq]
      exact complexity_wiring (Fin.natAdd a)
    calc complexity interpretation (fun z : BitString (a + D.witnessLen) =>
          Fin.append (f (BitString.fstBits z)) (BitString.sndBits z))
        ≤ complexity interpretation
              (fun z : BitString (a + D.witnessLen) => f (BitString.fstBits z)) +
            complexity interpretation (BitString.sndBits (a := a) (b := D.witnessLen)) :=
          complexity_append_le _ _
      _ ≤ complexity interpretation f + 0 := add_le_add hf hsnd.le
      _ = complexity interpretation f := add_zero _
  have hcomp : complexity interpretation (single fun z : BitString (a + D.witnessLen) =>
      D.circuit.eval interpretation
        (Fin.append (f (BitString.fstBits z)) (BitString.sndBits z)) 0) ≤
      complexity interpretation f + D.circuit.size := by
    have h := complexity_comp_le (I := interpretation)
      (fun z : BitString (a + D.witnessLen) =>
        Fin.append (f (BitString.fstBits z)) (BitString.sndBits z))
      (single fun y => D.circuit.eval interpretation y 0)
    exact h.trans (Nat.add_le_add h2 h1)
  have hw := D.witnessLen_le_size
  have hc := D.circuit_size_le_size
  calc (nondetPrecomp f D).size
      = a + D.witnessLen + complexity interpretation (single fun z =>
          D.circuit.eval interpretation
            (Fin.append (f (BitString.fstBits z)) (BitString.sndBits z)) 0) := by
        rw [nondetPrecomp, NondetCircuit.ofVerifier_size]
    _ ≤ a + D.witnessLen + (complexity interpretation f + D.circuit.size) := by gcongr
    _ ≤ a + 2 * D.size + complexity interpretation f := by omega

private theorem breaksSuper_cast {n m l : ℕ} (h : m = l) {g : BitString n → BitString m}
    {s : ℕ} (hbr : BreaksSuper (fun x => castBitString h (g x)) s) :
    BreaksSuper g s := by
  cases h
  exact hbr

/-! ### Stretching a 1-super-bit to length `2 * k` -/

private def stretchStep {k : ℕ} (g : BitString k → BitString (k + 1)) :
    (m : ℕ) → BitString k → BitString (m + k)
  | 0, x => castBitString (Nat.zero_add k).symm x
  | m + 1, x =>
    castBitString (Nat.succ_add m k).symm
      (Fin.cons (g x 0) (stretchStep g m (Fin.tail (g x))))

/-- Stretch a `1`-super-bit generator `g : BitString k → BitString (k + 1)` to a length-doubling
generator `BitString k → BitString (2 * k)` by iterating `g` `k` times and outputting the `k`
generated bits together with the final `k`-bit state. -/
def superBitDouble {k : ℕ} (g : BitString k → BitString (k + 1)) :
    BitString k → BitString (2 * k) :=
  fun x => castBitString (Nat.two_mul k).symm (stretchStep g k x)

private theorem complexity_stretchStep_le {k : ℕ} (g : BitString k → BitString (k + 1)) :
    ∀ m, complexity interpretation (stretchStep g m) ≤ m * complexity interpretation g
  | 0 => by
    rw [show stretchStep g 0 = castBitString (Nat.zero_add k).symm from rfl,
      complexity_castBitString, zero_mul]
  | m + 1 => by
    let f₂ : BitString (k + 1) → BitString ((m + 1) + k) :=
      fun y => castBitString (Nat.succ_add m k).symm
        (Fin.cons (y 0) (stretchStep g m (Fin.tail y)))
    have hcomp : stretchStep g (m + 1) = f₂ ∘ g := rfl
    let w : Fin ((m + 1) + k) → Fin (1 + (m + k)) :=
      fun i => Fin.cases (0 : Fin (1 + (m + k))) (Fin.natAdd 1) (Fin.cast (Nat.succ_add m k) i)
    have hf₂_eq : f₂ = (fun z : BitString (1 + (m + k)) => z ∘ w) ∘
        (fun y : BitString (k + 1) =>
          Fin.append (single (fun u : BitString (k + 1) => u 0) y)
            (stretchStep g m (Fin.tail y))) := by
      funext y i
      dsimp only [f₂, Function.comp_apply, castBitString_apply, w]
      set j : Fin ((m + k) + 1) := Fin.cast (Nat.succ_add m k) i
      refine Fin.cases ?_ (fun t => ?_) j
      · simp only [Fin.cons_zero, Fin.cases_zero]
        exact (Fin.append_left (single (fun u : BitString (k + 1) => u 0) y)
          (stretchStep g m (Fin.tail y)) 0).symm
      · simp only [Fin.cons_succ, Fin.cases_succ]
        exact (Fin.append_right (single (fun u : BitString (k + 1) => u 0) y)
          (stretchStep g m (Fin.tail y)) t).symm
    have hf₂ : complexity interpretation f₂ ≤ complexity interpretation (stretchStep g m) := by
      rw [hf₂_eq]
      have h1 := complexity_comp_le (I := interpretation)
        (fun y : BitString (k + 1) =>
          Fin.append (single (fun u : BitString (k + 1) => u 0) y)
            (stretchStep g m (Fin.tail y)))
        (fun z : BitString (1 + (m + k)) => z ∘ w)
      rw [complexity_wiring, add_zero] at h1
      have h2 := complexity_append_le (I := interpretation)
        (fun y : BitString (k + 1) => single (fun u : BitString (k + 1) => u 0) y)
        (fun y : BitString (k + 1) => stretchStep g m (Fin.tail y))
      have hhead : complexity interpretation
          (fun y : BitString (k + 1) => single (fun u : BitString (k + 1) => u 0) y) = 0 :=
        complexity_single_proj (I := interpretation) (0 : Fin (k + 1))
      have htail_eq : (fun y : BitString (k + 1) => stretchStep g m (Fin.tail y)) =
          stretchStep g m ∘ (fun y : BitString (k + 1) => y ∘ Fin.succ) := rfl
      have htail : complexity interpretation
          (fun y : BitString (k + 1) => stretchStep g m (Fin.tail y)) ≤
          complexity interpretation (stretchStep g m) := by
        rw [htail_eq]
        have ht := complexity_comp_le (I := interpretation)
          (fun y : BitString (k + 1) => y ∘ Fin.succ) (stretchStep g m)
        simpa [complexity_wiring] using ht
      calc complexity interpretation ((fun z : BitString (1 + (m + k)) => z ∘ w) ∘
              fun y : BitString (k + 1) =>
                Fin.append (single (fun u : BitString (k + 1) => u 0) y)
                  (stretchStep g m (Fin.tail y)))
          ≤ complexity interpretation fun y : BitString (k + 1) =>
              Fin.append (single (fun u : BitString (k + 1) => u 0) y)
                (stretchStep g m (Fin.tail y)) := h1
        _ ≤ complexity interpretation
              (fun y : BitString (k + 1) => single (fun u : BitString (k + 1) => u 0) y) +
            complexity interpretation
              (fun y : BitString (k + 1) => stretchStep g m (Fin.tail y)) := h2
        _ ≤ 0 + complexity interpretation (stretchStep g m) := add_le_add hhead.le htail
        _ = complexity interpretation (stretchStep g m) := zero_add _
    calc complexity interpretation (stretchStep g (m + 1))
        ≤ complexity interpretation g + complexity interpretation f₂ := by
          rw [hcomp]; exact complexity_comp_le g f₂
      _ ≤ complexity interpretation g + m * complexity interpretation g :=
          Nat.add_le_add_left (hf₂.trans (complexity_stretchStep_le g m)) _
      _ = (m + 1) * complexity interpretation g := by ring

private theorem complexity_superBitDouble_le {k : ℕ} (g : BitString k → BitString (k + 1)) :
    complexity interpretation (superBitDouble g) ≤ k * complexity interpretation g := by
  have h := complexity_comp_le (I := interpretation)
    (stretchStep g k) (castBitString (Nat.two_mul k).symm)
  rw [complexity_castBitString, add_zero] at h
  exact h.trans (complexity_stretchStep_le g k)

private def stretchHybrid {k : ℕ} (g : BitString k → BitString (k + 1)) (j m : ℕ)
    (h : j + m = k) (r : BitString j) (s : BitString k) : BitString (2 * k) :=
  castBitString (by omega : j + (m + k) = 2 * k) (Fin.append r (stretchStep g m s))

private noncomputable def stretchHybridProb {k : ℕ} (g : BitString k → BitString (k + 1))
    (D : NondetCircuit (2 * k)) (j m : ℕ) (h : j + m = k) : ℝ :=
  𝔼 r : BitString j, 𝔼 s : BitString k,
    if D.accepts (stretchHybrid g j m h r s) = true then 1 else 0

private theorem stretchHybridProb_zero {k : ℕ} (g : BitString k → BitString (k + 1))
    (D : NondetCircuit (2 * k)) :
    stretchHybridProb g D 0 k (zero_add k) =
      uniformProb (fun s : BitString k => D.accepts (superBitDouble g s)) := by
  rw [stretchHybridProb, uniformProb_eq_expect]
  have h0 : ∀ (r : BitString 0) (s : BitString k),
      stretchHybrid g 0 k (zero_add k) r s = superBitDouble g s := by
    intro r s
    ext i
    simp only [stretchHybrid, superBitDouble, castBitString_apply]
    have hidx : Fin.cast (by omega : 0 + (k + k) = 2 * k).symm i =
        Fin.natAdd 0 (Fin.cast (Nat.two_mul k) i) := by
      ext; simp
    rw [hidx, Fin.append_right]
  simp only [h0, Fintype.expect_const]

private theorem stretchHybridProb_self {k : ℕ} (g : BitString k → BitString (k + 1))
    (D : NondetCircuit (2 * k)) :
    stretchHybridProb g D k 0 (add_zero k) = uniformProb D.accepts := by
  rw [stretchHybridProb, uniformProb_eq_expect]
  have hprod : (𝔼 r : BitString k, 𝔼 s : BitString k,
      if D.accepts (stretchHybrid g k 0 (add_zero k) r s) = true then (1 : ℝ) else 0) =
      𝔼 p : BitString k × BitString k,
        if D.accepts (stretchHybrid g k 0 (add_zero k) p.1 p.2) = true then (1 : ℝ) else 0 :=
    (Fintype.expect_prod_type (fun p : BitString k × BitString k =>
      if D.accepts (stretchHybrid g k 0 (add_zero k) p.1 p.2) = true then (1 : ℝ) else 0)).symm
  rw [hprod]
  let e : BitString k × BitString k ≃ BitString (2 * k) :=
    (bitStringAppendEquiv k k).trans (Equiv.cast (congrArg BitString (Nat.two_mul k).symm))
  refine Fintype.expect_equiv e _ _ fun ⟨r, s⟩ => ?_
  have heq : stretchHybrid g k 0 (add_zero k) r s = e (r, s) := by
    ext i
    simp only [stretchHybrid, e, Equiv.trans_apply, bitStringAppendEquiv_apply, Equiv.cast_apply,
      castBitString_apply]
    have hcast : ∀ (n m : ℕ) (h : n = m) (x : BitString n) (j : Fin m),
        cast (congrArg BitString h) x j = x (Fin.cast h.symm j) := by
      rintro n _ rfl x j; rfl
    rw [hcast (k + k) (2 * k) (Nat.two_mul k).symm (Fin.append r s) i]
    by_cases hi : (i : ℕ) < k
    · have h1 : Fin.cast (by omega : k + (0 + k) = 2 * k).symm i =
          Fin.castAdd (0 + k) ⟨i, hi⟩ := rfl
      have h2 : Fin.cast (Nat.two_mul k) i = Fin.castAdd k ⟨i, hi⟩ := rfl
      rw [h1, h2, Fin.append_left, Fin.append_left]
    · have hi' : (i : ℕ) - k < k := by omega
      have h1 : Fin.cast (by omega : k + (0 + k) = 2 * k).symm i =
          Fin.natAdd k (Fin.cast (Nat.zero_add k).symm ⟨(i : ℕ) - k, hi'⟩) := by
        ext; simp; omega
      have h2 : Fin.cast (Nat.two_mul k) i = Fin.natAdd k ⟨(i : ℕ) - k, hi'⟩ := by
        ext; simp; omega
      rw [h1, h2, Fin.append_right, Fin.append_right]
      simp [stretchStep]
  rw [heq]

private def stretchSliceMap {k : ℕ} (g : BitString k → BitString (k + 1)) (j m : ℕ)
    (h : j + (m + 1) = k) (r : BitString j) (u : BitString (k + 1)) : BitString (2 * k) :=
  castBitString (by omega : j + ((m + 1) + k) = 2 * k)
    (Fin.append r (castBitString (Nat.succ_add m k).symm
      (Fin.cons (u 0) (stretchStep g m (Fin.tail u)))))

private theorem stretchSliceMap_eval {k : ℕ} (g : BitString k → BitString (k + 1)) (j m : ℕ)
    (h : j + (m + 1) = k) (r : BitString j) (s : BitString k) :
    stretchSliceMap g j m h r (g s) = stretchHybrid g j (m + 1) h r s := by
  rfl

private theorem stretchSliceMap_next_hybrid {k : ℕ} (g : BitString k → BitString (k + 1))
    (D : NondetCircuit (2 * k)) (j m : ℕ) (h : j + (m + 1) = k) :
    (𝔼 r : BitString j, 𝔼 u : BitString (k + 1),
        if D.accepts (stretchSliceMap g j m h r u) = true then (1 : ℝ) else 0) =
      stretchHybridProb g D (j + 1) m (by omega) := by
  rw [stretchHybridProb]
  have hprod1 : (𝔼 r : BitString j, 𝔼 u : BitString (k + 1),
      if D.accepts (stretchSliceMap g j m h r u) = true then (1 : ℝ) else 0) =
      𝔼 p : BitString j × BitString (k + 1),
        if D.accepts (stretchSliceMap g j m h p.1 p.2) = true then (1 : ℝ) else 0 :=
    (Fintype.expect_prod_type (fun p : BitString j × BitString (k + 1) =>
      if D.accepts (stretchSliceMap g j m h p.1 p.2) = true then (1 : ℝ) else 0)).symm
  have hprod2 : (𝔼 r : BitString (j + 1), 𝔼 s : BitString k,
      if D.accepts (stretchHybrid g (j + 1) m (by omega) r s) = true then (1 : ℝ) else 0) =
      𝔼 p : BitString (j + 1) × BitString k,
        if D.accepts (stretchHybrid g (j + 1) m (by omega) p.1 p.2) = true then (1 : ℝ) else 0 :=
    (Fintype.expect_prod_type (fun p : BitString (j + 1) × BitString k =>
      if D.accepts (stretchHybrid g (j + 1) m (by omega) p.1 p.2) = true
      then (1 : ℝ) else 0)).symm
  rw [hprod1, hprod2]
  let e1 : BitString (k + 1) ≃ Bool × BitString k :=
    (Fin.consEquiv fun _ => Bool).symm
  let e2 : BitString j × Bool ≃ BitString (j + 1) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Bool)
  let e : BitString j × BitString (k + 1) ≃ BitString (j + 1) × BitString k :=
    ((Equiv.prodCongr (Equiv.refl _) e1).trans (Equiv.prodAssoc _ _ _).symm).trans
      (Equiv.prodCongr e2 (Equiv.refl _))
  refine Fintype.expect_equiv e _ _ fun ⟨r, u⟩ => ?_
  have heq : stretchSliceMap g j m h r u =
      stretchHybrid g (j + 1) m (by omega) (e (r, u)).1 (e (r, u)).2 := by
    ext i
    simp only [stretchSliceMap, stretchHybrid, castBitString_apply, e, e1, e2,
      Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply]
    by_cases hi1 : (i : ℕ) < j
    · have hL : Fin.cast (by omega : j + ((m + 1) + k) = 2 * k).symm i =
          Fin.castAdd ((m + 1) + k) ⟨i, hi1⟩ := rfl
      have hR : Fin.cast (by omega : (j + 1) + (m + k) = 2 * k).symm i =
          Fin.castAdd (m + k) (⟨i, hi1⟩ : Fin j).castSucc := rfl
      rw [hL, hR, Fin.append_left, Fin.append_left]
      simp [Fin.snoc, hi1]
    · by_cases hi2 : (i : ℕ) = j
      · have hL1 : Fin.cast (by omega : j + ((m + 1) + k) = 2 * k).symm i =
            Fin.natAdd j (Fin.cast (Nat.succ_add m k).symm 0) := by
          ext; simp [hi2]
        have hR : Fin.cast (by omega : (j + 1) + (m + k) = 2 * k).symm i =
            Fin.castAdd (m + k) (Fin.last j) := by
          ext; simp [hi2]
        rw [hL1, hR, Fin.append_right, Fin.append_left]
        simp [Fin.snocEquiv, Fin.consEquiv]
      · have hi3 : (i : ℕ) - (j + 1) < m + k := by omega
        let t : Fin (m + k) := ⟨(i : ℕ) - (j + 1), hi3⟩
        have hL1 : Fin.cast (by omega : j + ((m + 1) + k) = 2 * k).symm i =
            Fin.natAdd j (Fin.cast (Nat.succ_add m k).symm t.succ) := by
          ext; simp [t]; omega
        have hR : Fin.cast (by omega : (j + 1) + (m + k) = 2 * k).symm i =
            Fin.natAdd (j + 1) t := by
          ext; simp [t]; omega
        rw [hL1, hR, Fin.append_right, Fin.append_right]
        simp [Fin.consEquiv]
  rw [heq]

private theorem complexity_stretchSliceMap_le {k : ℕ} (g : BitString k → BitString (k + 1))
    (j m : ℕ) (h : j + (m + 1) = k) (r : BitString j) :
    complexity interpretation (stretchSliceMap g j m h r) ≤
      j + m * complexity interpretation g := by
  let fTail : BitString (k + 1) → BitString ((m + 1) + k) :=
    fun u => castBitString (Nat.succ_add m k).symm
      (Fin.cons (u 0) (stretchStep g m (Fin.tail u)))
  have hmap : stretchSliceMap g j m h r =
      castBitString (by omega : j + ((m + 1) + k) = 2 * k) ∘
        (fun u : BitString (k + 1) => Fin.append r (fTail u)) := rfl
  rw [hmap]
  have h1 := complexity_comp_le (I := interpretation)
    (fun u : BitString (k + 1) => Fin.append r (fTail u))
    (castBitString (by omega : j + ((m + 1) + k) = 2 * k))
  rw [complexity_castBitString, add_zero] at h1
  have h2 := complexity_append_le (I := interpretation)
    (fun _ : BitString (k + 1) => r) fTail
  have hr : complexity interpretation (fun _ : BitString (k + 1) => r) ≤ j := by
    refine (complexity_pi_le (I := interpretation) fun i _ => r i).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
    exact (Synthesis.const (r i)).complexity_le
  have hfTail : complexity interpretation fTail ≤ m * complexity interpretation g := by
    let w : Fin ((m + 1) + k) → Fin (1 + (m + k)) :=
      fun i => Fin.cases (0 : Fin (1 + (m + k))) (Fin.natAdd 1) (Fin.cast (Nat.succ_add m k) i)
    have hf_eq : fTail = (fun z : BitString (1 + (m + k)) => z ∘ w) ∘
        (fun u : BitString (k + 1) =>
          Fin.append (single (fun v : BitString (k + 1) => v 0) u)
            (stretchStep g m (Fin.tail u))) := by
      funext u i
      dsimp only [fTail, Function.comp_apply, castBitString_apply, w]
      set q : Fin ((m + k) + 1) := Fin.cast (Nat.succ_add m k) i
      refine Fin.cases ?_ (fun t => ?_) q
      · simp only [Fin.cons_zero, Fin.cases_zero]
        exact (Fin.append_left (single (fun v : BitString (k + 1) => v 0) u)
          (stretchStep g m (Fin.tail u)) 0).symm
      · simp only [Fin.cons_succ, Fin.cases_succ]
        exact (Fin.append_right (single (fun v : BitString (k + 1) => v 0) u)
          (stretchStep g m (Fin.tail u)) t).symm
    rw [hf_eq]
    have ha := complexity_comp_le (I := interpretation)
      (fun u : BitString (k + 1) =>
        Fin.append (single (fun v : BitString (k + 1) => v 0) u)
          (stretchStep g m (Fin.tail u)))
      (fun z : BitString (1 + (m + k)) => z ∘ w)
    rw [complexity_wiring, add_zero] at ha
    have hb := complexity_append_le (I := interpretation)
      (fun u : BitString (k + 1) => single (fun v : BitString (k + 1) => v 0) u)
      (fun u : BitString (k + 1) => stretchStep g m (Fin.tail u))
    have hhead : complexity interpretation
        (fun u : BitString (k + 1) => single (fun v : BitString (k + 1) => v 0) u) = 0 :=
      complexity_single_proj (I := interpretation) (0 : Fin (k + 1))
    have htail_eq : (fun u : BitString (k + 1) => stretchStep g m (Fin.tail u)) =
        stretchStep g m ∘ (fun u : BitString (k + 1) => u ∘ Fin.succ) := rfl
    have htail : complexity interpretation
        (fun u : BitString (k + 1) => stretchStep g m (Fin.tail u)) ≤
        m * complexity interpretation g := by
      rw [htail_eq]
      have ht := complexity_comp_le (I := interpretation)
        (fun u : BitString (k + 1) => u ∘ Fin.succ) (stretchStep g m)
      rw [complexity_wiring, zero_add] at ht
      exact ht.trans (complexity_stretchStep_le g m)
    calc complexity interpretation ((fun z : BitString (1 + (m + k)) => z ∘ w) ∘
            fun u : BitString (k + 1) =>
              Fin.append (single (fun v : BitString (k + 1) => v 0) u)
                (stretchStep g m (Fin.tail u)))
        ≤ complexity interpretation fun u : BitString (k + 1) =>
            Fin.append (single (fun v : BitString (k + 1) => v 0) u)
              (stretchStep g m (Fin.tail u)) := ha
      _ ≤ complexity interpretation
            (fun u : BitString (k + 1) => single (fun v : BitString (k + 1) => v 0) u) +
          complexity interpretation
            (fun u : BitString (k + 1) => stretchStep g m (Fin.tail u)) := hb
      _ ≤ 0 + m * complexity interpretation g := add_le_add hhead.le htail
      _ = m * complexity interpretation g := zero_add _
  calc complexity interpretation
          (castBitString (by omega : j + ((m + 1) + k) = 2 * k) ∘
            fun u : BitString (k + 1) => Fin.append r (fTail u))
      ≤ complexity interpretation fun u : BitString (k + 1) => Fin.append r (fTail u) := h1
    _ ≤ complexity interpretation (fun _ : BitString (k + 1) => r) +
          complexity interpretation fTail := h2
    _ ≤ j + m * complexity interpretation g := add_le_add hr hfTail

private theorem exists_nondet_of_superBitDouble {k : ℕ} (hk : 0 < k)
    (g : BitString k → BitString (k + 1)) (D : NondetCircuit (2 * k)) {δ : ℝ}
    (hadv : δ ≤ uniformProb D.accepts - uniformProb (fun s => D.accepts (superBitDouble g s))) :
    ∃ D' : NondetCircuit (k + 1),
      D'.size ≤ 2 * D.size + k * complexity interpretation g + 2 * k + 1 ∧
      δ / (k : ℝ) ≤ uniformProb D'.accepts - uniformProb (fun x => D'.accepts (g x)) := by
  let H : ℕ → ℝ := fun j =>
    if hj : j ≤ k then stretchHybridProb g D j (k - j) (Nat.add_sub_of_le hj) else 0
  have hH0 : H 0 = uniformProb (fun s => D.accepts (superBitDouble g s)) := by
    simp only [H, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    exact stretchHybridProb_zero g D
  have hHk : H k = uniformProb D.accepts := by
    simp only [H, le_refl, ↓reduceDIte, Nat.sub_self]
    exact stretchHybridProb_self g D
  have hsum : ∑ j ∈ Finset.range k, (H (j + 1) - H j) =
      uniformProb D.accepts - uniformProb (fun s => D.accepts (superBitDouble g s)) := by
    rw [Finset.sum_range_sub H k, hHk, hH0]
  have hex_j : ∃ j ∈ Finset.range k, δ / (k : ℝ) ≤ H (j + 1) - H j := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j ∈ Finset.range k, (H (j + 1) - H j) < ∑ _j ∈ Finset.range k, δ / (k : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj =>
        hall j hj
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)] at hlt
    linarith
  obtain ⟨j, hj_mem, hj_adv⟩ := hex_j
  rw [Finset.mem_range] at hj_mem
  let m := k - (j + 1)
  have hm : j + (m + 1) = k := by omega
  have hH_j : H j = stretchHybridProb g D j (m + 1) hm := by
    have hj_le : j ≤ k := by omega
    simp only [H, hj_le, ↓reduceDIte]
    congr 1; omega
  have hH_j1 : H (j + 1) = stretchHybridProb g D (j + 1) m (by omega) := by
    have hj1_le : j + 1 ≤ k := by omega
    simp only [H, hj1_le, ↓reduceDIte]
    rfl
  have havg : H (j + 1) - H j = (∑ r : BitString j,
      (uniformProb (nondetPrecomp (stretchSliceMap g j m hm r) D).accepts -
        uniformProb (fun s => (nondetPrecomp (stretchSliceMap g j m hm r) D).accepts (g s)))) /
      (2 : ℝ) ^ j := by
    rw [hH_j, hH_j1, ← stretchSliceMap_next_hybrid g D j m hm]
    rw [stretchHybridProb, ← Finset.expect_sub_distrib]
    have hterm : ∀ r : BitString j,
        ((𝔼 u : BitString (k + 1),
            if D.accepts (stretchSliceMap g j m hm r u) = true then (1 : ℝ) else 0) -
          (𝔼 s : BitString k,
            if D.accepts (stretchHybrid g j (m + 1) hm r s) = true then 1 else 0)) =
        uniformProb (nondetPrecomp (stretchSliceMap g j m hm r) D).accepts -
          uniformProb (fun s => (nondetPrecomp (stretchSliceMap g j m hm r) D).accepts (g s)) := by
      intro r
      rw [uniformProb_eq_expect, uniformProb_eq_expect]
      simp only [nondetPrecomp_accepts, stretchSliceMap_eval]
    simp_rw [hterm, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [havg] at hj_adv
  obtain ⟨r, hr⟩ := exists_ge_of_avg_ge hj_adv
  refine ⟨nondetPrecomp (stretchSliceMap g j m hm r) D, ?_, hr⟩
  have hsize := nondetPrecomp_size_le (stretchSliceMap g j m hm r) D
  have hsl := complexity_stretchSliceMap_le g j m hm r
  have hmul : m * complexity interpretation g ≤ k * complexity interpretation g :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### One-sided independent-samples and GGM hybrid arguments -/

private theorem expect_sub_expect_comp_le {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α → β) (T : (ι → β) → ℝ) {ε : ℝ}
    (hT : ∀ (c : ι → β) (i : ι), 𝔼 b, T (update c i b) - 𝔼 a, T (update c i (g a)) ≤ ε) :
    𝔼 y : ι → β, T y - 𝔼 s : ι → α, T (fun i => g (s i)) ≤ Fintype.card ι * ε := by
  let v : Finset ι → (ι → α) → (ι → β) → ι → β := fun S s y j => if j ∈ S then y j else g (s j)
  let H : Finset ι → ℝ := fun S => 𝔼 s, 𝔼 y, T (v S s y)
  have hstep (i : ι) (S : Finset ι) (hi : i ∉ S) : H (insert i S) - H S ≤ ε := by
    have hS : H S = 𝔼 s, 𝔼 y, 𝔼 a, T (update (v S s y) i (g a)) := by
      change 𝔼 s, 𝔼 y, T (v S s y) = _
      rw [← Fintype.expect_expect_update (fun s => 𝔼 y, T (v S s y)) i]
      refine expect_congr rfl fun s _ => ?_
      rw [expect_comm]
      refine expect_congr rfl fun y _ => expect_congr rfl fun a _ => congrArg T ?_
      funext j
      by_cases hj : j = i
      · subst hj; simp [v, hi]
      · simp [v, hj]
    have hS' : H (insert i S) = 𝔼 s, 𝔼 y, 𝔼 b, T (update (v S s y) i b) := by
      change 𝔼 s, 𝔼 y, T (v (insert i S) s y) = _
      refine expect_congr rfl fun s _ => ?_
      rw [← Fintype.expect_expect_update (fun y => T (v (insert i S) s y)) i]
      refine expect_congr rfl fun y _ => expect_congr rfl fun b _ => congrArg T ?_
      funext j
      by_cases hj : j = i
      · subst hj; simp [v]
      · simp [v, hj]
    rw [hS', hS, ← expect_sub_distrib]
    refine (expect_le_expect fun s _ => ?_).trans_eq (Fintype.expect_const ε)
    rw [← expect_sub_distrib]
    refine (expect_le_expect fun y _ => ?_).trans_eq (Fintype.expect_const ε)
    exact hT _ i
  have hind (S : Finset ι) : H S - H ∅ ≤ S.card * ε := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      calc H (insert i S) - H ∅ = (H (insert i S) - H S) + (H S - H ∅) := by ring
        _ ≤ ε + S.card * ε := add_le_add (hstep i S hi) ih
        _ = (insert i S).card * ε := by rw [card_insert_of_notMem hi]; push_cast; ring
  have h0 : H ∅ = 𝔼 s : ι → α, T (fun i => g (s i)) := by
    simp only [H, v, notMem_empty, ite_false, Fintype.expect_const]
  have h1 : H univ = 𝔼 y : ι → β, T y := by
    simp only [H, v, mem_univ, ite_true, Fintype.expect_const]
  simpa only [h0, h1, card_univ] using hind univ

private theorem exists_expect_sub_ge_of_expect_sub_expect_comp {ι α β : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α → β) (T : (ι → β) → ℝ) {δ : ℝ}
    (h : δ ≤ 𝔼 y : ι → β, T y - 𝔼 s : ι → α, T (fun i => g (s i))) :
    ∃ (c : ι → β) (i : ι),
      δ / (Fintype.card ι : ℝ) ≤ 𝔼 b, T (update c i b) - 𝔼 a, T (update c i (g a)) := by
  let f : (ι → β) × ι → ℝ := fun p => 𝔼 b, T (update p.1 p.2 b) - 𝔼 a, T (update p.1 p.2 (g a))
  obtain ⟨⟨c, i⟩, -, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  set M := Finset.univ.sup' Finset.univ_nonempty f
  have hle : ∀ c' i', f (c', i') ≤ M := fun c' i' =>
    Finset.le_sup' f (Finset.mem_univ (c', i'))
  have hbound := expect_sub_expect_comp_le g T (ε := M) hle
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  refine ⟨c, i, ?_⟩
  change δ / (Fintype.card ι : ℝ) ≤ f (c, i)
  rw [← hmax, div_le_iff₀ hcard]
  linarith

private theorem expect_comp_apply_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    [NeZero k] (F : (ι → Bool) → ℝ) :
    𝔼 L : ι → BitString k, F (fun x => L x 0) = 𝔼 f, F f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  let e : (ι → Fin (k + 1) → Bool) ≃ (ι → Bool) × (ι → Fin k → Bool) :=
    (Equiv.arrowCongr (Equiv.refl ι) (Fin.consEquiv fun _ => Bool).symm).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  exact (Fintype.expect_equiv e _ _ fun _ => rfl).trans
    (Fintype.expect_comp_fst (β := ι → Fin k → Bool) F)

private def ggmLeaves {k n : ℕ} (G : PRG.Generator (BitString k) (BitString (2 * k)))
    (j m : ℕ) (h : j + m = n) (labels : BitString j → BitString k) (x : BitString n) :
    BitString k :=
  GGM.evalBits G (labels fun i : Fin j => x ⟨i, by omega⟩) fun i : Fin m => x ⟨j + i, by omega⟩

private def ggmReshape {k j : ℕ} :
    (BitString j → BitString (2 * k)) ≃ (BitString (j + 1) → BitString k) :=
  ((Equiv.piCongrRight fun _ : BitString j => (BitString.blocksEquiv (m := 2) (k := k)).trans
    (Equiv.arrowCongr finTwoEquiv (Equiv.refl (BitString k)))).trans
    (Equiv.curry (BitString j) Bool (BitString k)).symm).trans
    (Equiv.arrowCongr ((Fin.snocEquiv fun _ : Fin (j + 1) => Bool).symm.trans
      (Equiv.prodComm _ _)).symm (Equiv.refl (BitString k)))

private theorem ggmReshape_apply {k j : ℕ} (Y : BitString j → BitString (2 * k))
    (p : BitString (j + 1)) :
    ggmReshape Y p = BitString.block (Y (Fin.init p)) (finTwoEquiv.symm (p (Fin.last j))) :=
  rfl

private theorem ggmLeaves_succ {k n j m : ℕ}
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (h : j + (m + 1) = n)
    (labels : BitString j → BitString k) :
    ggmLeaves G j (m + 1) h labels =
      ggmLeaves G (j + 1) m (by omega) (ggmReshape fun q => G (labels q)) := by
  funext x
  rw [ggmLeaves, GGM.evalBits_succ]
  exact congrArg (GGM.evalBits G _)
    (funext fun i => congrArg x (Fin.ext (by dsimp [Fin.tail]; omega)))

private noncomputable def ggmHybridProb {k n : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (D : NondetCircuit (2 ^ n))
    (j m : ℕ) (h : j + m = n) : ℝ :=
  𝔼 labels : BitString j → BitString k,
    if D.accepts (truthTable n fun x => ggmLeaves G j m h labels x 0) = true then 1 else 0

private theorem ggmHybridProb_zero {k n : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (D : NondetCircuit (2 ^ n)) :
    ggmHybridProb G D 0 n (zero_add n) =
      uniformProb (fun seed : BitString k => D.accepts (truthTable n (GGM.booleanFamily G n seed)))
        := by
  rw [ggmHybridProb, uniformProb_eq_expect]
  refine Fintype.expect_equiv (Equiv.funUnique (BitString 0) (BitString k)) _ _ fun L => ?_
  have hx (x : BitString n) : ggmLeaves G 0 n (zero_add n) L x =
      GGM.evalBits G (Equiv.funUnique (BitString 0) (BitString k) L) x :=
    congrArg₂ (GGM.evalBits G) (congrArg L (Subsingleton.elim _ _))
      (funext fun i => congrArg x (Fin.ext (zero_add _)))
  simp only [hx]
  rfl

private theorem ggmHybridProb_self {k n : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (D : NondetCircuit (2 ^ n)) :
    ggmHybridProb G D n 0 (add_zero n) = uniformProb D.accepts := by
  rw [ggmHybridProb, uniformProb_eq_expect]
  have h1 : (𝔼 labels : BitString n → BitString k,
      if D.accepts (truthTable n fun x => ggmLeaves G n 0 (add_zero n) labels x 0) = true
      then (1 : ℝ) else 0) =
      𝔼 labels : BitString n → BitString k,
        if D.accepts (truthTable n fun x => labels x 0) = true then 1 else 0 := by
    refine expect_congr rfl fun labels _ => ?_
    have hl : (fun x => ggmLeaves G n 0 (add_zero n) labels x 0) = fun x => labels x 0 := by
      funext x
      simp [ggmLeaves, GGM.evalBits_zero]
    rw [hl]
  rw [h1, expect_comp_apply_zero (F := fun f : BooleanFunction n =>
    if D.accepts (truthTable n f) = true then (1 : ℝ) else 0)]
  exact Fintype.expect_equiv (truthTable n) _ _ fun _ => rfl

private def ggmSliceMap {k n j m : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (h : j + 1 + m = n)
    (c : BitString j → BitString (2 * k)) (q : BitString j) (y : BitString (2 * k)) :
    BitString (2 ^ n) :=
  truthTable n fun x => ggmLeaves G (j + 1) m h (ggmReshape (update c q y)) x 0

private theorem complexity_ggmSliceMap_le {k n j m : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (h : j + 1 + m = n)
    (c : BitString j → BitString (2 * k)) (q : BitString j) :
    complexity interpretation (ggmSliceMap G h c q) ≤
      2 ^ n * (m * complexity interpretation ⇑G + 1) := by
  refine (complexity_pi_le (I := interpretation) fun i y =>
    ggmSliceMap G h c q y i).trans ?_
  refine (Finset.sum_le_sum (g :=
    fun _ => m * complexity interpretation ⇑G + 1) fun i _ => ?_).trans_eq
    (by simp)
  set p : BitString (j + 1) := fun l => ((BitString.equivFin n).symm i) ⟨l, by omega⟩
  simp only [ggmSliceMap, truthTable_apply, ggmLeaves, ggmReshape_apply]
  by_cases hp : Fin.init p = q
  · simpa only [p, hp, update_self] using
      (GGM.complexity_evalBits_block_le G _ _ 0).trans (Nat.le_succ _)
  · simpa only [p, update_of_ne hp] using
      (Synthesis.const _).complexity_le.trans (Nat.le_add_left _ _)

private theorem exists_nondet_of_ggm {k n : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (D : NondetCircuit (2 ^ n)) {δ : ℝ}
    (hδ : 0 < δ)
    (hadv : δ ≤ uniformProb D.accepts -
      uniformProb (fun seed : BitString k => D.accepts (truthTable n (GGM.booleanFamily G n seed))))
        :
    ∃ D' : NondetCircuit (2 * k),
      D'.size ≤ 2 * k + 2 * D.size + 2 ^ n * (n * complexity interpretation ⇑G + 1) ∧
      δ / (2 : ℝ) ^ n ≤ uniformProb D'.accepts - uniformProb (fun a => D'.accepts (G a)) := by
  let H : ℕ → ℝ := fun j =>
    if hj : j ≤ n then ggmHybridProb G D j (n - j) (Nat.add_sub_of_le hj) else 0
  have hH0 : H 0 =
      uniformProb (fun seed : BitString k => D.accepts (truthTable n (GGM.booleanFamily G n seed)))
        := by
    simp only [H, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    exact ggmHybridProb_zero G D
  have hHn : H n = uniformProb D.accepts := by
    simp only [H, le_refl, ↓reduceDIte, Nat.sub_self]
    exact ggmHybridProb_self G D
  have hsum : ∑ j ∈ Finset.range n, (H (j + 1) - H j) =
      uniformProb D.accepts -
        uniformProb (fun seed : BitString k =>
          D.accepts (truthTable n (GGM.booleanFamily G n seed))) := by
    rw [Finset.sum_range_sub H n, hHn, hH0]
  have hgeom : ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * (δ / (2 : ℝ) ^ n) < δ := by
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n]
    have hlt : ((2 : ℝ) ^ n - 1) / (2 - 1) < (2 : ℝ) ^ n := by linarith
    calc (((2 : ℝ) ^ n - 1) / (2 - 1)) * (δ / (2 : ℝ) ^ n)
        < (2 : ℝ) ^ n * (δ / (2 : ℝ) ^ n) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have hex_j : ∃ j ∈ Finset.range n, (2 : ℝ) ^ j * (δ / (2 : ℝ) ^ n) ≤ H (j + 1) - H j := by
    by_contra hall
    push Not at hall
    have hne : (Finset.range n).Nonempty := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hsum; linarith
      · exact Finset.nonempty_range_iff.mpr hn.ne'
    have hlt : ∑ j ∈ Finset.range n, (H (j + 1) - H j) <
        ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * (δ / (2 : ℝ) ^ n) :=
      Finset.sum_lt_sum_of_nonempty hne fun j hj => hall j hj
    linarith
  obtain ⟨j, hj_mem, hj_adv⟩ := hex_j
  rw [Finset.mem_range] at hj_mem
  let m := n - (j + 1)
  have hm : j + 1 + m = n := by omega
  have hH_j : H j = ggmHybridProb G D j (m + 1) (by omega) := by
    have hj_le : j ≤ n := by omega
    simp only [H, hj_le, ↓reduceDIte]
    congr 1; omega
  have hH_j1 : H (j + 1) = ggmHybridProb G D (j + 1) m hm := by
    have hj1_le : j + 1 ≤ n := by omega
    simp only [H, hj1_le, ↓reduceDIte]
    rfl
  rw [hH_j, hH_j1] at hj_adv
  have hdiff : ggmHybridProb G D (j + 1) m hm - ggmHybridProb G D j (m + 1) (by omega) =
      (𝔼 Y : BitString j → BitString (2 * k),
        (if D.accepts (truthTable n fun x => ggmLeaves G (j + 1) m hm (ggmReshape Y) x 0) = true
          then (1 : ℝ) else 0)) -
      (𝔼 L : BitString j → BitString k,
        (if D.accepts (truthTable n fun x => ggmLeaves G (j + 1) m hm
            (ggmReshape fun q => G (L q)) x 0) = true then (1 : ℝ) else 0)) := by
    rw [ggmHybridProb, ggmHybridProb]
    congr 1
    · exact (Fintype.expect_equiv ggmReshape _ _ fun _ => rfl).symm
    · simp only [ggmLeaves_succ G (by omega : j + (m + 1) = n)]
  rw [hdiff] at hj_adv
  let Tfun : (BitString j → BitString (2 * k)) → ℝ := fun Y =>
    if D.accepts (truthTable n fun x => ggmLeaves G (j + 1) m hm (ggmReshape Y) x 0) = true
    then 1 else 0
  have hcard_j : (Fintype.card (BitString j) : ℝ) = (2 : ℝ) ^ j := by
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hle_exp : (2 : ℝ) ^ j * (δ / (2 : ℝ) ^ n) ≤
      𝔼 Y : BitString j → BitString (2 * k), Tfun Y -
        𝔼 L : BitString j → BitString k, Tfun (fun q => G (L q)) := hj_adv
  obtain ⟨c, q, hcq⟩ := exists_expect_sub_ge_of_expect_sub_expect_comp (⇑G) Tfun hle_exp
  rw [hcard_j, mul_div_cancel_left₀ _ (by positivity)] at hcq
  refine ⟨nondetPrecomp (ggmSliceMap G hm c q) D, ?_, ?_⟩
  · have hsize := nondetPrecomp_size_le (ggmSliceMap G hm c q) D
    have hsl := complexity_ggmSliceMap_le G hm c q
    have hmn : m * complexity interpretation ⇑G ≤ n * complexity interpretation ⇑G :=
      Nat.mul_le_mul_right _ (by omega)
    have h2n : 2 ^ n * (m * complexity interpretation ⇑G + 1) ≤
        2 ^ n * (n * complexity interpretation ⇑G + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [uniformProb_eq_expect, uniformProb_eq_expect]
    simpa only [nondetPrecomp_accepts, Tfun, ggmSliceMap] using hcq

/-! ### Rudich's barrier (Theorem 5 / Theorem 18) -/

private theorem accepts_ofFn_eq (D : ∀ m, NondetCircuit m) {m : ℕ} (v : BitString m) :
    (D (List.ofFn v).length).accepts (fun i => (List.ofFn v)[i]) = (D m).accepts v := by
  have h : ∀ (k : ℕ) (hk : k = m) (f : Fin k → Bool),
      (D k).accepts f = (D m).accepts (f ∘ Fin.cast hk.symm) := by
    rintro k rfl f
    rfl
  rw [h (List.ofFn v).length List.length_ofFn]
  congr 1
  funext i
  simp

/-- **Theorem 5 / Theorem 18 ([25], Sections 1.2 & 3.5)**: Assuming `SuperBitConjecture`, there
are no `N\tilde{P}/qpoly`-natural combinatorial properties useful against `P/poly`. -/
theorem theorem5_rudich_barrier :
    SuperBitConjecture →
      ¬ ∃ C : CombinatorialProperty, IsNaturalProperty NtildePQPoly C ∧
        IsUsefulAgainst PPoly C := by
  rintro ⟨b, hb_len, ε, hε, hsuper⟩ ⟨C, hnat, huse⟩
  obtain ⟨C', hC'C, ⟨L, hL_nt, hL_tt⟩, a, hlarge⟩ := hnat
  obtain ⟨D, c, hD_size, hD_acc⟩ := hL_nt
  let b1 : ∀ k, BitString k → BitString (k + 1) := fun k x => castBitString (hb_len k) (b.eval k x)
  have hb1_comp : ∀ k, complexity interpretation (b1 k) ≤ complexity interpretation (b.eval k) := by
    intro k
    have h := complexity_comp_le (I := interpretation) (b.eval k) (castBitString (hb_len k))
    rw [complexity_castBitString, add_zero] at h
    exact h
  let G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k)) := fun k => ⟨superBitDouble (b1 k)⟩
  have hG_poly : PolynomiallyBounded fun k => complexity interpretation ⇑(G k) := by
    have hb_poly : PolynomiallyBounded fun k => complexity interpretation (b1 k) :=
      b.inPPoly.mono_of_le hb1_comp
    have hid : PolynomiallyBounded (fun k : ℕ => k) := PolynomiallyBounded.id
    exact (hid.mul hb_poly).mono_of_le fun k => complexity_superBitDouble_le (b1 k)
  let M : ℕ := max c 2
  obtain ⟨d, hd⟩ := exists_nat_gt (((M : ℝ) + 1) / ε)
  have hd_mul : (M : ℝ) + 1 < (d : ℝ) * ε := (div_lt_iff₀ hε).mp hd
  let kfn : ℕ → ℕ := fun n => (n + 1) ^ d
  have hkfn_pos : ∀ n, 0 < kfn n := fun n => Nat.pow_pos (Nat.succ_pos n)
  have : ∀ n, NeZero (kfn n) := fun n => ⟨(hkfn_pos n).ne'⟩
  have hkfn_poly : PolynomiallyBounded kfn :=
    PolynomiallyBounded.of_forall_le 1 d fun n => by simp [kfn]
  have huseful_ggm : ∀ᶠ n in atTop, ∀ seed : BitString (kfn n),
      GGM.booleanFamily (G (kfn n)) n seed ∉ C n := by
    by_contra hnot
    classical
    rw [Filter.not_eventually] at hnot
    push Not at hnot
    let f : ∀ n : ℕ, BooleanFunction n := fun n =>
      if h : ∃ seed : BitString (kfn n), GGM.booleanFamily (G (kfn n)) n seed ∈ C n
      then GGM.booleanFamily (G (kfn n)) n h.choose
      else fun _ => false
    have hf_freq : ∃ᶠ n in atTop, f n ∈ C n := by
      refine hnot.mono fun n hn => ?_
      dsimp only [f]
      rw [dite_eq_left hn]
      exact hn.choose_spec
    have hG_kfn_poly : PolynomiallyBounded fun n => complexity interpretation ⇑(G (kfn n)) :=
      hG_poly.comp hkfn_poly
    let Lf : Language Bool := {x : List Bool | f x.length (fun i => x[i]) = true}
    have hf_poly : Lf ∈ PPoly := by
      rw [mem_PPoly]
      have hbound : PolynomiallyBounded fun n =>
          n * (complexity interpretation ⇑(G (kfn n)) + 4 * kfn n) + 2 := by
        have h1 : PolynomiallyBounded (fun n : ℕ => n) := PolynomiallyBounded.id
        have h2 : PolynomiallyBounded (fun n => 4 * kfn n) :=
          (PolynomiallyBounded.const 4).mul hkfn_poly
        exact (h1.mul (hG_kfn_poly.add h2)).add (PolynomiallyBounded.const 2)
      refine hbound.mono_of_le fun n => ?_
      have hslice : Lf.slice n = f n := by
        ext x
        rw [Language.slice, Bool.eq_iff_iff, decide_eq_true_eq]
        change (f (List.ofFn x).length fun i => (List.ofFn x)[i]) = true ↔ f n x = true
        have h : ∀ (m : ℕ) (hm : m = n) (g : Fin m → Bool),
            (∀ i : Fin m, g i = x (Fin.cast hm i)) → f m g = f n x := by
          rintro m rfl g hg
          congr 1; exact funext hg
        rw [h _ List.length_ofFn _ fun i => by simp; rfl]
      rw [hslice]
      dsimp only [f]
      split_ifs with h
      · exact GGM.complexity_booleanFamily_le (G (kfn n)) n h.choose
      · exact (Synthesis.const false).complexity_le.trans (by omega)
    exact huse f hf_freq hf_poly
  have hD_size_2pow : ∀ᶠ n in atTop, (D (2 ^ n)).size ≤ 2 ^ ((n + 1) ^ c) := by
    have htend : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.lt_two_pow_self.le) tendsto_id
    filter_upwards [htend.eventually hD_size, eventually_ge_atTop 1] with n hn hn1
    refine hn.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left ?_ c))
    rw [Nat.log2_eq_log_two]
    have hle : 2 ^ n + 2 ≤ 2 ^ (n + 1) := by
      have : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right two_pos hn1
      rw [pow_succ]; omega
    calc Nat.log 2 (2 ^ n + 2) ≤ Nat.log 2 (2 ^ (n + 1)) := Nat.log_mono_right hle
      _ = (2 ^ (n + 1)).log2 := (Nat.log2_eq_log_two).symm
      _ = n + 1 := Nat.log2_two_pow
  have hsuper_kfn : ∀ᶠ n in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ ((kfn n : ℝ) ^ ε)) ≤ (superHardness (b.eval (kfn n)) : ℝ≥0∞) := by
    have htend : Tendsto kfn atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_id
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have : d = 0 := by omega
        subst this
        simp only [CharP.cast_eq_zero, zero_mul] at hd_mul
        linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      calc n ≤ n + 1 := Nat.le_succ n
        _ ≤ (n + 1) ^ d := Nat.le_self_pow (by omega) (n + 1)
    exact htend.eventually hsuper
  have hP1 : PolynomiallyBounded fun n =>
      6 * kfn n + 1 + 2 * kfn n * complexity interpretation (b.eval (kfn n)) := by
    have hcomp_b : PolynomiallyBounded fun n => complexity interpretation (b.eval (kfn n)) :=
      b.inPPoly.comp hkfn_poly
    exact (((PolynomiallyBounded.const 6).mul hkfn_poly).add (.const 1)).add
      (((PolynomiallyBounded.const 2).mul hkfn_poly).mul hcomp_b)
  have hP2 : PolynomiallyBounded fun n => 2 * (n * complexity interpretation ⇑(G (kfn n)) + 1) :=
    (PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.id.mul (hG_poly.comp hkfn_poly)).add (.const 1))
  have hP3 : PolynomiallyBounded fun n => kfn n * 2 :=
    hkfn_poly.mul (.const 2)
  have hacc_eq : ∀ n, uniformProb (D (2 ^ n)).accepts =
      ((C' n).ncard : ℝ) / (2 : ℝ) ^ (2 ^ n) := by
    intro n
    classical
    rw [uniformProb_eq_card_div]
    congr 1
    have hset : (Finset.univ.filter fun T : BitString (2 ^ n) =>
        (D (2 ^ n)).accepts T = true) =
        Finset.image (truthTable n) (Finset.univ.filter fun f : BooleanFunction n => f ∈ C' n) := by
      ext T
      obtain ⟨f, rfl⟩ := (truthTable n).surjective T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
      rw [hL_tt n f]
      change (D (2 ^ n)).accepts (truthTable n f) = true ↔ List.ofFn (truthTable n f) ∈ L
      have hacc := hD_acc (List.ofFn (truthTable n f))
      rw [hacc, accepts_ofFn_eq D (truthTable n f)]
    rw [hset, Finset.card_image_of_injective _ (truthTable n).injective]
    have hcoe : (↑(Finset.univ.filter fun f : BooleanFunction n => f ∈ C' n) :
        Set (BooleanFunction n)) = C' n := by
      ext f; simp
    rw [← Set.ncard_coe_finset, hcoe]
  obtain ⟨n, hn_use, hn_D, hn_large, hn_sup, hn_p1, hn_p2, hn_p3, hn_ge⟩ :=
    (huseful_ggm.and (hD_size_2pow.and (hlarge.and (hsuper_kfn.and
      (hP1.eventually_lt_two_pow.and (hP2.eventually_lt_two_pow.and
        (hP3.eventually_lt_two_pow.and (eventually_ge_atTop (max (a + 3) 4))))))))).exists
  have hzero : uniformProb (fun seed : BitString (kfn n) =>
      (D (2 ^ n)).accepts (truthTable n (GGM.booleanFamily (G (kfn n)) n seed))) = 0 := by
    rw [uniformProb_eq_zero_iff]
    intro seed
    have hnotC' : GGM.booleanFamily (G (kfn n)) n seed ∉ C' n :=
      fun hmem => hn_use seed (hC'C n hmem)
    rw [hL_tt n _] at hnotC'
    have hacc := hD_acc (List.ofFn (truthTable n (GGM.booleanFamily (G (kfn n)) n seed)))
    rw [accepts_ofFn_eq D (truthTable n (GGM.booleanFamily (G (kfn n)) n seed))] at hacc
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    exact hnotC' (hacc.mpr htrue)
  have hcard_fn : (Fintype.card (BooleanFunction n) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    simp [BooleanFunction]
  have hdens : (2 : ℝ) ^ (-((a * n : ℕ) : ℝ)) ≤ uniformProb (D (2 ^ n)).accepts := by
    rw [hacc_eq n, le_div_iff₀ (by positivity)]
    rwa [hcard_fn] at hn_large
  have hδ_pos : (0 : ℝ) < (2 : ℝ) ^ (-((a * n : ℕ) : ℝ)) := by positivity
  have hadv_ggm : (2 : ℝ) ^ (-((a * n : ℕ) : ℝ)) ≤
      uniformProb (D (2 ^ n)).accepts -
        uniformProb (fun seed : BitString (kfn n) =>
          (D (2 ^ n)).accepts (truthTable n (GGM.booleanFamily (G (kfn n)) n seed))) := by
    linarith
  obtain ⟨D1, hD1_size, hD1_adv⟩ := exists_nondet_of_ggm (G (kfn n)) (D (2 ^ n)) hδ_pos hadv_ggm
  obtain ⟨D2, hD2_size, hD2_adv⟩ :=
    exists_nondet_of_superBitDouble (hkfn_pos n) (b1 (kfn n)) D1 hD1_adv
  let s : ℕ := max D2.size (kfn n * 2 ^ (a * n + n))
  have hs_pos : 0 < s := by
    have : 0 < kfn n * 2 ^ (a * n + n) := Nat.mul_pos (hkfn_pos n) (by positivity)
    omega
  have hbr1 : BreaksSuper (b1 (kfn n)) s := by
    refine ⟨hs_pos, D2, le_max_left _ _, ?_⟩
    have hinv : (1 : ℝ) / (s : ℝ) ≤
        ((2 : ℝ) ^ (-((a * n : ℕ) : ℝ)) / (2 : ℝ) ^ n) / (kfn n : ℝ) := by
      have hpow_eq : (2 : ℝ) ^ (-((a * n : ℕ) : ℝ)) / (2 : ℝ) ^ n =
          ((2 : ℝ) ^ (a * n + n : ℕ))⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv, ← mul_inv, ← pow_add]
      rw [hpow_eq, one_div, div_eq_mul_inv, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have hle : kfn n * 2 ^ (a * n + n) ≤ s := le_max_right _ _
      exact_mod_cast (by simpa [mul_comm] using hle : 2 ^ (a * n + n) * kfn n ≤ s)
    exact hinv.trans hD2_adv
  have hbr : BreaksSuper (b.eval (kfn n)) s := breaksSuper_cast (hb_len (kfn n)) hbr1
  have hlow := (ofReal_le_superHardness_iff.mp hn_sup) s hbr
  have hs_bound : s ≤ 2 ^ ((n + 1) ^ M + 3) := by
    have hexp_an : (a + 2) * n ≤ (n + 1) ^ M := by
      have ha_n : (a + 2) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hn_sq : n * n ≤ (n + 1) ^ 2 := by rw [sq]; nlinarith
      have hM : (n + 1) ^ 2 ≤ (n + 1) ^ M :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right c 2)
      omega
    have hc_M : (n + 1) ^ c ≤ (n + 1) ^ M :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left c 2)
    have hn_M : n ≤ (n + 1) ^ M := by
      calc n ≤ (n + 1) ^ 2 := by rw [sq]; nlinarith
        _ ≤ (n + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right c 2)
    have hD2_le : D2.size ≤ 6 * kfn n + 1 + 2 * kfn n * complexity interpretation (b.eval (kfn n)) +
        4 * (D (2 ^ n)).size + 2 * 2 ^ n * (n * complexity interpretation ⇑(G (kfn n)) + 1) := by
      have hb_le := hb1_comp (kfn n)
      calc D2.size
          ≤ 2 * D1.size + kfn n * complexity interpretation (b1 (kfn n)) + 2 * kfn n + 1 :=
            hD2_size
        _ ≤ 2 * (2 * kfn n + 2 * (D (2 ^ n)).size +
              2 ^ n * (n * complexity interpretation ⇑(G (kfn n)) + 1)) +
              kfn n * complexity interpretation (b.eval (kfn n)) + 2 * kfn n + 1 := by
            gcongr
        _ ≤ 2 * (2 * kfn n + 2 * (D (2 ^ n)).size +
              2 ^ n * (n * complexity interpretation ⇑(G (kfn n)) + 1)) +
              2 * (kfn n * complexity interpretation (b.eval (kfn n))) + 2 * kfn n + 1 := by
            omega
        _ = 6 * kfn n + 1 + 2 * kfn n * complexity interpretation (b.eval (kfn n)) +
              4 * (D (2 ^ n)).size + 2 * 2 ^ n * (n * complexity interpretation ⇑(G (kfn n)) +
                1) := by
            ring
    have ht1 : 6 * kfn n + 1 + 2 * kfn n * complexity interpretation (b.eval (kfn n)) ≤
        2 ^ ((n + 1) ^ M) :=
      hn_p1.le.trans (Nat.pow_le_pow_right two_pos hn_M)
    have ht2 : 4 * (D (2 ^ n)).size ≤ 4 * 2 ^ ((n + 1) ^ M) :=
      Nat.mul_le_mul_left 4 (hn_D.trans (Nat.pow_le_pow_right two_pos hc_M))
    have ht3 : 2 * 2 ^ n * (n * complexity interpretation ⇑(G (kfn n)) + 1) ≤
        2 ^ ((n + 1) ^ M) := by
      calc 2 * 2 ^ n * (n * complexity interpretation ⇑(G (kfn n)) + 1)
          = 2 ^ n * (2 * (n * complexity interpretation ⇑(G (kfn n)) + 1)) := by ring
        _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hn_p2.le
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ ((a + 2) * n) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right n (by omega))
        _ ≤ 2 ^ ((n + 1) ^ M) := Nat.pow_le_pow_right two_pos hexp_an
    have ht4 : kfn n * 2 ^ (a * n + n) ≤ 2 ^ ((n + 1) ^ M) := by
      calc kfn n * 2 ^ (a * n + n) ≤ (kfn n * 2) * 2 ^ (a * n + n) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ n * 2 ^ (a * n + n) := Nat.mul_le_mul_right _ hn_p3.le
        _ = 2 ^ ((a + 2) * n) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ ((n + 1) ^ M) := Nat.pow_le_pow_right two_pos hexp_an
    have hpow3 : 6 * 2 ^ ((n + 1) ^ M) ≤ 2 ^ ((n + 1) ^ M + 3) := by
      rw [pow_add, mul_comm (2 ^ ((n + 1) ^ M)) (2 ^ 3)]
      exact Nat.mul_le_mul_right _ (by norm_num)
    have hD2_lt : D2.size ≤ 6 * 2 ^ ((n + 1) ^ M) := by omega
    have hs_le : s ≤ 6 * 2 ^ ((n + 1) ^ M) := by
      apply max_le hD2_lt
      exact ht4.trans (by omega)
    exact hs_le.trans hpow3
  have hexp_lt : ((n + 1) ^ M + 3 : ℝ) < (kfn n : ℝ) ^ ε := by
    have hk_eq : (kfn n : ℝ) ^ ε = ((n + 1 : ℝ)) ^ ((d : ℝ) * ε) := by
      simp only [kfn, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1 : (n + 1 : ℝ) ^ (M + 1 : ℕ) ≤ (kfn n : ℝ) ^ ε := by
      rw [hk_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
        (by exact_mod_cast hd_mul.le)
    have hnat : (n + 1) ^ M + 3 < (n + 1) ^ (M + 1) := by
      have hM1 : 1 ≤ (n + 1) ^ M := Nat.one_le_pow _ _ (by omega)
      have hn4 : 5 ≤ n + 1 := by omega
      have hmul : 5 * (n + 1) ^ M ≤ (n + 1) * (n + 1) ^ M := Nat.mul_le_mul_right _ hn4
      rw [pow_succ']
      omega
    have hnat_r : ((n + 1) ^ M + 3 : ℝ) < (n + 1 : ℝ) ^ (M + 1 : ℕ) := by exact_mod_cast hnat
    linarith
  have hpow_lt : (s : ℝ) < (2 : ℝ) ^ ((kfn n : ℝ) ^ ε) := by
    have hs_r : (s : ℝ) ≤ (2 : ℝ) ^ ((n + 1) ^ M + 3 : ℕ) := by exact_mod_cast hs_bound
    rw [← Real.rpow_natCast] at hs_r
    push_cast at hs_r
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt
    linarith
  linarith

/-- **Theorem 18 ([25], Section 3.5)**: Assuming `SuperBitConjecture`, there are no
`N\tilde{P}/qpoly`-natural combinatorial properties useful against `P/poly`. -/
theorem theorem18_rudich_barrier :
    SuperBitConjecture →
      ¬ ∃ C : CombinatorialProperty, IsNaturalProperty NtildePQPoly C ∧ IsUsefulAgainst PPoly C :=
  theorem5_rudich_barrier

end Papers.lipics_itcs_2024_95
