module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.RP
public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.GRHNonResidue

import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_00115.SLPConstruct
import Papers.arxiv_2403_00115.SqPolyBound

/-!
# `SqSLP` and `SqPolySLP` in `coRP` under GRH (§4.2)

Formalization under standard Lean axioms of Section 4.2 of *PosSLP and Sum of Squares*
(`arXiv:2403.00115`):

- `sqSLP_mem_coRP_of_grh`: under Dirichlet GRH (`DirichletGeneralizedRiemannHypothesis`),
  `SqSLP ∈ coRP`, decided by sampling a random odd modulus `b = 2 * r + 1` and computing the Jacobi
  symbol `(P.evalMod b / b)` in polynomial time via binary quadratic reciprocity.
- `padPolySLP`: identity padding of a `PolySLP` by `k` multiplication-by-`1` gates.
- `sqPolySLP_mem_coRP_of_grh`: Theorem (`thm:sqpolyslpincorp`), showing `SqPolySLP ∈ coRP` under
  Dirichlet GRH by combining `sqPolyRanBound` (on `padPolySLP P 67`) with `sqSLP_mem_coRP_of_grh`.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity PaperLib.NumberTheory.LSeries Turing.MultiTapeTM Polynomial
open PolySLP (encPolySLP)
open IntSLP (encIntSLP)

/-! ### Section 1: Polynomial-Time Binary Jacobi Symbol -/

section BinaryJacobi

private abbrev JacobiState := (ℕ × ℕ) × (Bool × Bool)

private abbrev encJacobiState : JacobiState ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encBool encBool)

/-- One binary quadratic-reciprocity step on state `((a, b), (neg, isZero))`. -/
private def jacobiStep (st : JacobiState) : JacobiState :=
  let a := st.1.1
  let b := st.1.2
  let neg := st.2.1
  let isZero := st.2.2
  if isZero then st
  else if decide (b ≤ 1) then ((1, 1), (neg, false))
  else if a == 0 then ((0, 1), (false, true))
  else if a == 1 then ((1, 1), (neg, false))
  else if a % 2 == 0 then
    ((a / 2, b), (xor neg (b % 8 == 3 || b % 8 == 5), false))
  else
    ((b % a, a), (xor neg (a % 4 == 3 && b % 4 == 3), false))

private def jacobiEvalState (st : JacobiState) : ℤ :=
  if st.2.2 then 0 else (if st.2.1 then -1 else 1) * jacobiSym (st.1.1 : ℤ) st.1.2

private def jacobiDone (st : JacobiState) : Prop :=
  st.2.2 = true ∨ st.1.2 ≤ 1

private theorem jacobiStep_done {st : JacobiState} (hdone : jacobiDone st) :
    jacobiDone (jacobiStep st) := by
  dsimp only [jacobiStep]
  rcases hdone with hz | hb
  · simp [hz, jacobiDone]
  · by_cases hz : st.2.2 = true
    · simp [hz, jacobiDone]
    · simp [hz, hb, jacobiDone]

private theorem jacobiStep_eval {st : JacobiState} (hb_odd : st.1.2 % 2 = 1) :
    jacobiEvalState (jacobiStep st) = jacobiEvalState st ∧
    (jacobiStep st).1.2 % 2 = 1 ∧
    ((st.1.1 < st.1.2 ∨ st.1.2 ≤ 1) →
      (jacobiStep st).1.1 < (jacobiStep st).1.2 ∨ (jacobiStep st).1.2 ≤ 1) ∧
    (jacobiStep st).1.1 ≤ max 1 (max st.1.1 st.1.2) ∧
    (jacobiStep st).1.2 ≤ max 1 (max st.1.1 st.1.2) := by
  rcases st with ⟨⟨a, b⟩, ⟨neg, isZero⟩⟩
  simp only at hb_odd ⊢
  dsimp only [jacobiStep]
  by_cases hz : isZero = true
  · subst hz
    simp only [↓reduceIte, jacobiEvalState, hb_odd, true_and]
    exact ⟨id, by omega, by omega⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hb1 : b ≤ 1
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      simp only [le_refl, decide_true, ↓reduceIte, jacobiEvalState, jacobiSym.one_right]
      exact ⟨by simp, by decide, fun _ => Or.inr trivial, by omega, by omega⟩
    · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [beq_self_eq_true, ↓reduceIte, jacobiEvalState, Nat.cast_zero]
        refine ⟨?_, by decide, fun _ => Or.inr le_rfl, by omega, by omega⟩
        rw [jacobiSym.zero_left (by omega : 1 < b), mul_zero]
        simp
      · simp only [beq_iff_eq, ha0, ↓reduceIte]
        by_cases ha1 : a = 1
        · subst ha1
          simp only [↓reduceIte, jacobiEvalState, Nat.cast_one, jacobiSym.one_left]
          exact ⟨by simp, by decide, fun _ => Or.inr le_rfl, by omega, by omega⟩
        · simp only [ha1, ↓reduceIte]
          by_cases ha_even : a % 2 = 0
          · simp only [ha_even, ↓reduceIte, jacobiEvalState]
            refine ⟨?_, hb_odd, fun h => ?_, by omega, by omega⟩
            · have hev := jacobiSym.even_odd (a := (a : ℤ)) (b := b)
                (by exact_mod_cast ha_even) hb_odd
              have hdiv : ((a : ℤ) / 2) = ((a / 2 : ℕ) : ℤ) := by
                exact_mod_cast (Int.natCast_ediv a 2).symm
              rw [hdiv] at hev
              rw [← hev]
              have h8b : (b % 8 == 3 || b % 8 == 5) = decide (b % 8 = 3 ∨ b % 8 = 5) := by
                by_cases h3 : b % 8 = 3 <;> by_cases h5 : b % 8 = 5 <;> simp [h3, h5]
              rw [h8b]
              cases neg <;> by_cases h8 : b % 8 = 3 ∨ b % 8 = 5 <;> simp [h8]
            · have hab : a < b := by tauto
              exact Or.inl (by omega)
          · simp only [ha_even, ↓reduceIte, jacobiEvalState]
            have ha_odd : a % 2 = 1 := by omega
            refine ⟨?_, ha_odd, fun _ => Or.inl (Nat.mod_lt b (by omega)),
              (Nat.mod_le b a).trans (by omega), by omega⟩
            have hqr := jacobiSym.quadratic_reciprocity_if ha_odd hb_odd
            rw [← hqr, jacobiSym.mod_left (b : ℤ) a, ← Int.natCast_mod]
            have h4b : (a % 4 == 3 && b % 4 == 3) = decide (a % 4 = 3 ∧ b % 4 = 3) := by
              by_cases h3 : a % 4 = 3 <;> by_cases h4 : b % 4 = 3 <;> simp [h3, h4]
            rw [h4b]
            cases neg <;> by_cases h4 : a % 4 = 3 ∧ b % 4 = 3 <;> simp [h4]

private theorem jacobiStep_halves {st : JacobiState}
    (hlt : st.1.1 < st.1.2) (hndone : ¬ jacobiDone st) (ha2 : 2 ≤ st.1.1) :
    2 * ((jacobiStep st).1.1 * (jacobiStep st).1.2) ≤ st.1.1 * st.1.2 := by
  rcases st with ⟨⟨a, b⟩, ⟨neg, isZero⟩⟩
  simp only [jacobiDone, not_or] at hndone hlt ha2 ⊢
  obtain ⟨hz, hb1⟩ := hndone
  have hz' : isZero = false := by cases isZero <;> simp_all
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  dsimp only [jacobiStep]
  simp only [hz', Bool.false_eq_true, ↓reduceIte, show ¬ b ≤ 1 by omega, decide_false,
    beq_iff_eq, ha0, ha1]
  by_cases ha_even : a % 2 = 0
  · simp only [ha_even, ↓reduceIte]
    have hdiv : 2 * (a / 2) = a := by omega
    exact le_of_eq (by calc 2 * (a / 2 * b) = (2 * (a / 2)) * b := by ring
      _ = a * b := by rw [hdiv])
  · simp only [ha_even, ↓reduceIte]
    have hq : 1 ≤ b / a := Nat.div_pos (by omega) (by omega)
    have hr : b % a < a := Nat.mod_lt b (by omega)
    have hdivmod : a * (b / a) + b % a = b := Nat.div_add_mod b a
    have h2r : 2 * (b % a) ≤ b := by
      have ha_le : a ≤ a * (b / a) := Nat.le_mul_of_pos_right a hq
      omega
    calc 2 * (b % a * a) = (2 * (b % a)) * a := by ring
      _ ≤ b * a := Nat.mul_le_mul_right a h2r
      _ = a * b := mul_comm b a

private theorem jacobiStep_of_le_one {st : JacobiState} (ha1 : st.1.1 ≤ 1) :
    jacobiDone (jacobiStep st) := by
  rcases st with ⟨⟨a, b⟩, ⟨neg, isZero⟩⟩
  simp only at ha1
  unfold jacobiStep
  by_cases hz : isZero = true
  · simp [hz, jacobiDone]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hb1 : b ≤ 1
    · simp [hb1, jacobiDone]
    · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp [jacobiDone]

/-- Number of binary reciprocity iterations for modulus `b`. -/
private def jacobiSteps (b : ℕ) : ℕ := 2 * (encNat b).length + 3

/-- Evaluate the binary Jacobi symbol predicate `jacobiSym (a : ℤ) b = -1` for odd `b`. -/
def jacobiSymNegOneBin (a b : ℕ) : Bool :=
  let st := jacobiStep^[jacobiSteps b] ((a % b, b), (false, false))
  !st.2.2 && st.2.1

private theorem jacobiStep_iter_inv (a b : ℕ) (hb : b % 2 = 1) :
    ∀ k : ℕ,
      let st := jacobiStep^[k] ((a % b, b), (false, false))
      jacobiEvalState st = jacobiSym (a : ℤ) b ∧
      st.1.2 % 2 = 1 ∧
      (st.1.1 < st.1.2 ∨ st.1.2 ≤ 1) ∧
      st.1.1 ≤ b ∧ st.1.2 ≤ b ∧
      (jacobiDone st ∨ st.1.1 ≤ 1 ∨ 2 ^ k * (st.1.1 * st.1.2) ≤ b * b) := by
  have hb_pos : 1 ≤ b := by omega
  intro k
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    refine ⟨?_, hb, Or.inl (Nat.mod_lt a (by omega)), (Nat.mod_lt a (by omega)).le, le_rfl,
      Or.inr (Or.inr (Nat.mul_le_mul_right b (Nat.mod_lt a (by omega)).le))⟩
    simp only [jacobiEvalState, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [jacobiSym.mod_left (a : ℤ) b, ← Int.natCast_mod]
  | succ k ih =>
    rcases ih with ⟨heval, hodd, hlt, ha_le, hb_le, hterm⟩
    rw [Function.iterate_succ_apply']
    set st := jacobiStep^[k] ((a % b, b), (false, false))
    obtain ⟨heval', hodd', hlt', ha_le', hb_le'⟩ := jacobiStep_eval hodd
    have hmax : max 1 (max st.1.1 st.1.2) ≤ b := by omega
    refine ⟨heval'.trans heval, hodd', hlt' hlt, ha_le'.trans hmax, hb_le'.trans hmax, ?_⟩
    rcases hterm with hdone | ha1 | hprod
    · exact Or.inl (jacobiStep_done hdone)
    · exact Or.inl (jacobiStep_of_le_one ha1)
    · by_cases hdone : jacobiDone st
      · exact Or.inl (jacobiStep_done hdone)
      · by_cases ha1 : st.1.1 ≤ 1
        · exact Or.inl (jacobiStep_of_le_one ha1)
        · have hlt_strict : st.1.1 < st.1.2 := hlt.resolve_right (fun h => hdone (Or.inr h))
          have hhalf := jacobiStep_halves hlt_strict hdone (by omega)
          right; right
          calc 2 ^ (k + 1) * ((jacobiStep st).1.1 * (jacobiStep st).1.2)
              = 2 ^ k * (2 * ((jacobiStep st).1.1 * (jacobiStep st).1.2)) := by
                rw [pow_succ]; ring
            _ ≤ 2 ^ k * (st.1.1 * st.1.2) := Nat.mul_le_mul_left _ hhalf
            _ ≤ b * b := hprod

/-- Exactness of `jacobiSymNegOneBin` for every odd modulus `b`. -/
theorem jacobiSymNegOneBin_eq_true_iff (a : ℕ) {b : ℕ} (hb : b % 2 = 1) :
    jacobiSymNegOneBin a b = true ↔ jacobiSym (a : ℤ) b = -1 := by
  have hb_pos : 1 ≤ b := by omega
  have h1 := jacobiStep_iter_inv a b hb (2 * (encNat b).length + 2)
  have h2 := jacobiStep_iter_inv a b hb (2 * (encNat b).length + 3)
  set st1 := jacobiStep^[2 * (encNat b).length + 2] ((a % b, b), (false, false))
  set st2 := jacobiStep^[2 * (encNat b).length + 3] ((a % b, b), (false, false))
  have hb_lt_pow : b < 2 ^ (encNat b).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.lt_size_self b
  have hpow_gt : b * b < 2 ^ (2 * (encNat b).length + 2) := by
    have hsq : b * b < 2 ^ (2 * (encNat b).length) := by
      calc b * b < 2 ^ (encNat b).length * 2 ^ (encNat b).length :=
            Nat.mul_lt_mul_of_lt_of_lt hb_lt_pow hb_lt_pow
        _ = 2 ^ (2 * (encNat b).length) := by rw [two_mul, pow_add]
    have hlt2 : 2 ^ (2 * (encNat b).length) < 2 ^ (2 * (encNat b).length + 2) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hdone2 : jacobiDone st2 := by
    have hst2_eq : st2 = jacobiStep st1 := Function.iterate_succ_apply' _ _ _
    rcases h1.2.2.2.2.2 with hd | ha1 | hprod
    · rw [hst2_eq]; exact jacobiStep_done hd
    · rw [hst2_eq]; exact jacobiStep_of_le_one ha1
    · by_cases hd : jacobiDone st1
      · rw [hst2_eq]; exact jacobiStep_done hd
      · by_cases ha1 : st1.1.1 ≤ 1
        · rw [hst2_eq]; exact jacobiStep_of_le_one ha1
        · have hpos : 1 ≤ st1.1.1 * st1.1.2 :=
            Nat.mul_pos (by omega) (by have := h1.2.1; omega)
          have hge : 2 ^ (2 * (encNat b).length + 2) ≤
              2 ^ (2 * (encNat b).length + 2) * (st1.1.1 * st1.1.2) :=
            Nat.le_mul_of_pos_right _ hpos
          omega
  have heval2 : jacobiEvalState st2 = jacobiSym (a : ℤ) b := h2.1
  have hodd2 : st2.1.2 % 2 = 1 := h2.2.1
  change (!st2.2.2 && st2.2.1) = true ↔ jacobiSym (a : ℤ) b = -1
  rw [← heval2]
  unfold jacobiEvalState
  rcases hdone2 with hz | hb1
  · simp [hz]
  · have hb_eq : st2.1.2 = 1 := by omega
    rw [hb_eq, jacobiSym.one_right, mul_one]
    cases st2.2.2 <;> cases st2.2.1 <;> simp

private theorem computableInPolyTime_jacobiStep :
    ComputableInPolyTime jacobiStep encJacobiState encJacobiState := by
  have ha : ComputableInPolyTime (fun st : JacobiState => st.1.1) encJacobiState encNat := by
    fun_prop
  have hb : ComputableInPolyTime (fun st : JacobiState => st.1.2) encJacobiState encNat := by
    fun_prop
  have hneg : ComputableInPolyTime (fun st : JacobiState => st.2.1) encJacobiState encBool := by
    fun_prop
  have hzero : ComputableInPolyTime (fun st : JacobiState => st.2.2) encJacobiState encBool := by
    fun_prop
  have hb_le1 : ComputableInPolyTime (fun st : JacobiState => decide (st.1.2 ≤ 1))
      encJacobiState encBool :=
    ComputableInPolyTime.binary_le' hb (ComputableInPolyTime.const 1)
  have ha_eq0 : ComputableInPolyTime (fun st : JacobiState => st.1.1 == 0)
      encJacobiState encBool :=
    ComputableInPolyTime.beq ha (ComputableInPolyTime.const 0)
  have ha_eq1 : ComputableInPolyTime (fun st : JacobiState => st.1.1 == 1)
      encJacobiState encBool :=
    ComputableInPolyTime.beq ha (ComputableInPolyTime.const 1)
  have ha_even : ComputableInPolyTime (fun st : JacobiState => st.1.1 % 2 == 0)
      encJacobiState encBool :=
    ComputableInPolyTime.beq (ha.binary_mod' (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)
  have hxor : ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hor : ComputableInPolyTime (fun p : Bool × Bool => p.1 || p.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hflip_even : ComputableInPolyTime
      (fun st : JacobiState => xor st.2.1 (st.1.2 % 8 == 3 || st.1.2 % 8 == 5))
      encJacobiState encBool := by
    have hm8 : ComputableInPolyTime (fun st : JacobiState => st.1.2 % 8) encJacobiState encNat :=
      hb.binary_mod' (ComputableInPolyTime.const 8)
    have h3 : ComputableInPolyTime (fun st : JacobiState => st.1.2 % 8 == 3)
        encJacobiState encBool := ComputableInPolyTime.beq hm8 (ComputableInPolyTime.const 3)
    have h5 : ComputableInPolyTime (fun st : JacobiState => st.1.2 % 8 == 5)
        encJacobiState encBool := ComputableInPolyTime.beq hm8 (ComputableInPolyTime.const 5)
    exact hxor.comp (hneg.prod (hor.comp (h3.prod h5)))
  have hflip_odd : ComputableInPolyTime
      (fun st : JacobiState => xor st.2.1 (st.1.1 % 4 == 3 && st.1.2 % 4 == 3))
      encJacobiState encBool := by
    have ha4 : ComputableInPolyTime (fun st : JacobiState => st.1.1 % 4 == 3)
        encJacobiState encBool :=
      ComputableInPolyTime.beq (ha.binary_mod' (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.const 3)
    have hb4 : ComputableInPolyTime (fun st : JacobiState => st.1.2 % 4 == 3)
        encJacobiState encBool :=
      ComputableInPolyTime.beq (hb.binary_mod' (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.const 3)
    exact hxor.comp (hneg.prod (hand.comp (ha4.prod hb4)))
  have hbr_odd : ComputableInPolyTime
      (fun st : JacobiState =>
        ((st.1.2 % st.1.1, st.1.1), (xor st.2.1 (st.1.1 % 4 == 3 && st.1.2 % 4 == 3), false)))
      encJacobiState encJacobiState :=
    ((hb.binary_mod' ha).prod ha).prod (hflip_odd.prod (ComputableInPolyTime.const false))
  have hbr_even : ComputableInPolyTime
      (fun st : JacobiState =>
        ((st.1.1 / 2, st.1.2), (xor st.2.1 (st.1.2 % 8 == 3 || st.1.2 % 8 == 5), false)))
      encJacobiState encJacobiState :=
    ((ha.binary_div' (ComputableInPolyTime.const 2)).prod hb).prod
      (hflip_even.prod (ComputableInPolyTime.const false))
  have hbr_one : ComputableInPolyTime
      (fun st : JacobiState => ((1, 1), (st.2.1, false)))
      encJacobiState encJacobiState :=
    (ComputableInPolyTime.const (1, 1)).prod (hneg.prod (ComputableInPolyTime.const false))
  have hbr_zero : ComputableInPolyTime
      (fun _ : JacobiState => ((0, 1), (false, true)))
      encJacobiState encJacobiState :=
    ComputableInPolyTime.const ((0, 1), (false, true))
  unfold jacobiStep
  exact ComputableInPolyTime.ite' hzero ComputableInPolyTime.id'
    (ComputableInPolyTime.ite' hb_le1 hbr_one
      (ComputableInPolyTime.ite' ha_eq0 hbr_zero
        (ComputableInPolyTime.ite' ha_eq1 hbr_one
          (ComputableInPolyTime.ite' ha_even hbr_even hbr_odd))))

/-- `jacobiSymNegOneBin` is computable in polynomial time on binary inputs. -/
@[fun_prop]
theorem computableInPolyTime_jacobiSymNegOneBin :
    ComputableInPolyTime (fun p : ℕ × ℕ => jacobiSymNegOneBin p.1 p.2)
      (encPair encNat encNat) encBool := by
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => jacobiSteps p.2)
      (encPair encNat encNat) encUnary := by
    unfold jacobiSteps
    have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => (encNat p.2).length)
        (encPair encNat encNat) encUnary :=
      (ComputableInPolyTime.encoding_length encNat).comp (ComputableInPolyTime.snd _ _)
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * (encNat p.2).length)
        (encPair encNat encNat) encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hlen)
    exact ComputableInPolyTime.unary_add.comp (h2.prod (ComputableInPolyTime.const 3))
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => ((p.1 % p.2, p.2), (false, false)))
      (encPair encNat encNat) encJacobiState :=
    (((ComputableInPolyTime.fst encNat encNat).binary_mod'
      (ComputableInPolyTime.snd encNat encNat)).prod (ComputableInPolyTime.snd encNat encNat)).prod
      (ComputableInPolyTime.const (false, false))
  have hbound : PolyBounded (fun p : ℕ × ℕ => (encPair encNat encNat p).length)
      (fun p => 8 * (encPair encNat encNat p).length + 40) :=
    ((PolyBounded.const 8).mul PolyBounded.self).add (PolyBounded.const 40)
  have hmax_step : ∀ (st : JacobiState),
      (jacobiStep st).1.1 ≤ max 1 (max st.1.1 st.1.2) ∧
      (jacobiStep st).1.2 ≤ max 1 (max st.1.1 st.1.2) := by
    rintro ⟨⟨a, b⟩, ⟨neg, isZero⟩⟩
    dsimp only [jacobiStep]
    by_cases hz : isZero = true
    · simp only [hz, ↓reduceIte]; omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; exact ⟨(Nat.mod_le b a).trans (by omega), by omega⟩
  have hstates_le : ∀ (a b i : ℕ),
      (jacobiStep^[i] ((a % b, b), (false, false))).1.1 ≤ max 1 (max a b) ∧
      (jacobiStep^[i] ((a % b, b), (false, false))).1.2 ≤ max 1 (max a b) := by
    intro a b i
    induction i with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact ⟨(Nat.mod_le a b).trans (by omega), by omega⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hs := hmax_step (jacobiStep^[i] ((a % b, b), (false, false)))
      omega
  have hiter := ComputableInPolyTime.iterate hcount hinit computableInPolyTime_jacobiStep
    (bound := fun p => 8 * (encPair encNat encNat p).length + 40) hbound (fun p i _ => by
      have ⟨h1, h2⟩ := hstates_le p.1 p.2 i
      set st := jacobiStep^[i] ((p.1 % p.2, p.2), (false, false))
      have hlen_max : (max 1 (max p.1 p.2)).size ≤
          (encNat p.1).length + (encNat p.2).length + 1 := by
        have hs1 : p.1.size = (encNat p.1).length := by simp [encNat_apply, Nat.size_eq_bits_len]
        have hs2 : p.2.size = (encNat p.2).length := by simp [encNat_apply, Nat.size_eq_bits_len]
        have h1s : (1 : ℕ).size = 1 := by decide
        rcases le_total p.1 p.2 with h12 | h21
        · rw [max_eq_right h12]
          rcases le_total 1 p.2 with h1p | hp1
          · rw [max_eq_right h1p]; omega
          · rw [max_eq_left hp1]; omega
        · rw [max_eq_left h21]
          rcases le_total 1 p.1 with h1p | hp1
          · rw [max_eq_right h1p]; omega
          · rw [max_eq_left hp1]; omega
      have ha_len : (encNat st.1.1).length ≤ (encNat p.1).length + (encNat p.2).length + 1 := by
        have := Nat.size_le_size h1
        rw [← Nat.size_eq_bits_len, ← encNat_apply] at this
        omega
      have hb_len : (encNat st.1.2).length ≤ (encNat p.1).length + (encNat p.2).length + 1 := by
        have := Nat.size_le_size h2
        rw [← Nat.size_eq_bits_len, ← encNat_apply] at this
        omega
      have hpair1 : (encNat p.1).length ≤ (encPair encNat encNat p).length :=
        length_le_encPair_left encNat encNat p
      have hpair2 : (encNat p.2).length ≤ (encPair encNat encNat p).length :=
        length_le_encPair_right encNat encNat p
      have hbool1 : (encBool st.2.1).length ≤ 1 := by simp [encBool_apply]
      have hbool2 : (encBool st.2.2).length ≤ 1 := by simp [encBool_apply]
      simp only [encJacobiState, length_encPair]
      omega)
  have hout : ComputableInPolyTime (fun st : JacobiState => !st.2.2 && st.2.1)
      encJacobiState encBool :=
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool => !p.2 && p.1)).comp
      (ComputableInPolyTime.snd _ _)
  exact hout.comp hiter

end BinaryJacobi

/-! ### Section 2: `SqSLP ∈ coRP` under GRH -/

section SqSLPCoRP

/-- Helper: counting accepting bit strings of length `m ≥ L` for a verifier reading only
the first `L` bits multiplies the prefix count by `2 ^ (m - L)`. -/
private theorem acceptCount_of_take_eq {α : Type} (V : α × List Bool → Bool) (a : α)
    {L m : ℕ} (hLm : L ≤ m)
    (htake : ∀ w : List Bool, w.length = m → V (a, w) = V (a, w.take L)) :
    acceptCount V a m = 2 ^ (m - L) *
      (Finset.univ.filter fun u : Fin L → Bool => V (a, List.ofFn u) = true).card := by
  classical
  let e : (Fin m → Bool) ≃ (Fin L → Bool) × (Fin (m - L) → Bool) :=
    { toFun := fun r => (fun i => r ⟨i.1, by omega⟩, fun j => r ⟨L + j.1, by omega⟩)
      invFun := fun p i =>
        if hi : i.1 < L then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - L, by omega⟩
      left_inv := fun r => by
        funext i
        by_cases hi : i.1 < L
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · simp [show ¬ L + i.1 < L by omega] }
  have htake_eq : ∀ r : Fin m → Bool,
      (List.ofFn r).take L = List.ofFn (e r).1 := by
    intro r
    apply List.ext_getElem (by simp [hLm])
    intro i hi₁ hi₂
    simp [e]
  have hcard_eq : acceptCount V a m =
      (Finset.univ.filter fun p : (Fin L → Bool) × (Fin (m - L) → Bool) =>
        V (a, List.ofFn p.1) = true).card := by
    unfold acceptCount
    refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [htake (List.ofFn r) (by simp), htake_eq] at hr
      exact hr.2
    · intro r₁ _ r₂ _ h; exact e.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      rw [htake (List.ofFn (e.symm p)) (by simp), htake_eq, e.apply_symm_apply]
      exact hp.2
  rw [hcard_eq]
  have hprod : (Finset.univ.filter fun p : (Fin L → Bool) × (Fin (m - L) → Bool) =>
      V (a, List.ofFn p.1) = true) =
      (Finset.univ.filter fun u : Fin L → Bool => V (a, List.ofFn u) = true) ×ˢ
        (Finset.univ : Finset (Fin (m - L) → Bool)) := by
    ext ⟨u, v⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.mul_comm]

/-- Random odd modulus `b = 2 * ofBits (r.take (4 * P.size + 100)) + 1` used by the `SqSLPᶜ`
verifier. -/
private def sqSLPB (p : IntSLP × List Bool) : ℕ :=
  2 * ofBits (p.2.take (4 * p.1.size + 100)) + 1

/-- Base one-sided-error verifier for `SqSLPᶜ`: reads `4 * P.size + 100` random bits as `r`,
sets `b = 2 * r + 1`, and accepts iff `(P.evalMod b / b) = -1`. -/
private def sqSLPBaseVerifier (p : IntSLP × List Bool) : Bool :=
  jacobiSymNegOneBin (p.1.evalMod (sqSLPB p)) (sqSLPB p)

private theorem computableInPolyTime_sqSLPLen :
    ComputableInPolyTime (fun p : IntSLP × List Bool => 4 * p.1.size + 100)
      (encPair encIntSLP encBits) encUnary := by
  have hP := ComputableInPolyTime.fst encIntSLP encBits
  have hs := IntSLP.computableInPolyTime_size.comp hP
  have h4s := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hs)
  exact h4s.unary_add' (ComputableInPolyTime.const 100)

private theorem computableInPolyTime_sqSLPB :
    ComputableInPolyTime sqSLPB (encPair encIntSLP encBits) encNat := by
  have hr := ComputableInPolyTime.snd encIntSLP encBits
  have htake := ComputableInPolyTime.bitsTakeWithInput hr computableInPolyTime_sqSLPLen
  have hidx := ComputableInPolyTime.bitsToNat.comp htake
  exact ((ComputableInPolyTime.const 2).binary_mul' hidx).binary_add' (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_sqSLPMod :
    ComputableInPolyTime (fun p : IntSLP × List Bool => p.1.evalMod (sqSLPB p))
      (encPair encIntSLP encBits) encNat :=
  IntSLP.computableInPolyTime_evalMod.comp
    ((ComputableInPolyTime.fst encIntSLP encBits).prod computableInPolyTime_sqSLPB)

private theorem computableInPolyTime_sqSLPBaseVerifier :
    ComputableInPolyTime sqSLPBaseVerifier (encPair encIntSLP encBits) encBool := by
  have h1 : ComputableInPolyTime
      (fun p : IntSLP × List Bool => (p.1.evalMod (sqSLPB p), sqSLPB p))
      (encPair encIntSLP encBits) (encPair encNat encNat) :=
    computableInPolyTime_sqSLPMod.prod computableInPolyTime_sqSLPB
  have h2 := computableInPolyTime_jacobiSymNegOneBin.comp h1
  exact h2.of_enc_eq fun p => by
    dsimp only [Function.comp_apply, sqSLPBaseVerifier]

/-- Under Dirichlet GRH, `SqSLP` belongs to `coRP`. -/
theorem sqSLP_mem_coRP_of_grh (hGRH : DirichletGeneralizedRiemannHypothesis) :
    SqSLP ∈ coRP encIntSLP := by
  rw [mem_coRP, mem_RP]
  let p₁ : Polynomial ℕ := 4 * Polynomial.X + 100
  let q₁ : Polynomial ℕ := 100 * (Polynomial.X + 25)
  refine ⟨q₁ * p₁, repeatAny encIntSLP q₁ p₁ sqSLPBaseVerifier,
    computableInPolyTime_repeatAny computableInPolyTime_sqSLPBaseVerifier q₁ p₁, ?_⟩
  intro P
  have hsize_le : P.size ≤ (encIntSLP P).length :=
    SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) P.gates
  have hLp : 4 * P.size + 100 ≤ p₁.eval (encIntSLP P).length := by
    simp only [p₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega
  constructor
  · intro hnsq
    have hnsq' : ¬ IsSquareInt P.eval := hnsq
    refine two_pow_le_two_mul_acceptCount_repeatAny ?_
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 4 * P.size + 100 := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = p₁.eval (encIntSLP P).length := ⟨_, rfl⟩
    rw [← hm]
    have hLm : L ≤ m := by omega
    have hcnt := acceptCount_of_take_eq sqSLPBaseVerifier P hLm (fun w _ => by
      simp only [sqSLPBaseVerifier, sqSLPB, ← hL, List.take_take, min_self])
    rw [hcnt]
    have hbij : (Finset.univ.filter fun u : Fin L → Bool =>
          sqSLPBaseVerifier (P, List.ofFn u) = true).card =
        ((Finset.range (2 ^ L)).filter fun r => jacobiSym P.eval (2 * r + 1) = -1).card := by
      refine Finset.card_bij (fun u _ => ofBits (List.ofFn u)) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [ofBits_ofFn]; exact (Cslib.BitString.equivFin L u).2
        · have htake : (List.ofFn u).take L = List.ofFn u :=
            List.take_of_length_le (by rw [List.length_ofFn])
          have hu' : jacobiSymNegOneBin (P.evalMod (2 * ofBits (List.ofFn u) + 1))
              (2 * ofBits (List.ofFn u) + 1) = true := by
            simpa only [sqSLPBaseVerifier, sqSLPB, ← hL, htake] using hu.2
          have hodd : (2 * ofBits (List.ofFn u) + 1) % 2 = 1 := by omega
          have hjac := (jacobiSymNegOneBin_eq_true_iff _ hodd).mp hu'
          have hmodEq := P.evalMod_modEq (m := 2 * ofBits (List.ofFn u) + 1) (by omega)
          rwa [jacobiSym.mod_left' hmodEq] at hjac
      · intro u₁ _ u₂ _ heq
        have hlen : (List.ofFn u₁).length = (List.ofFn u₂).length := by
          rw [List.length_ofFn, List.length_ofFn]
        have hlist := ofBits_injective_of_length_eq hlen heq
        exact List.ofFn_injective hlist
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        let u : Fin L → Bool := (Cslib.BitString.equivFin L).symm ⟨r, hr.1⟩
        have hof : ofBits (List.ofFn u) = r := by
          rw [ofBits_ofFn]; simp [u]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hof⟩
        have htake : (List.ofFn u).take L = List.ofFn u :=
          List.take_of_length_le (by rw [List.length_ofFn])
        simp only [sqSLPBaseVerifier, sqSLPB, ← hL, htake, hof]
        have hodd : (2 * r + 1) % 2 = 1 := by omega
        rw [jacobiSymNegOneBin_eq_true_iff _ hodd]
        have hmodEq := P.evalMod_modEq (m := 2 * r + 1) (by omega)
        rw [jacobiSym.mod_left' hmodEq]
        exact hr.2
    rw [hbij]
    have hgrh : 2 ^ L ≤ 100 * (P.size + 25) *
        ((Finset.range (2 ^ L)).filter fun r => jacobiSym P.eval (2 * r + 1) = -1).card := by
      rw [hL]
      exact exists_many_odd_nonresidue_of_grh hGRH hnsq' P.natAbs_eval_le
    have hq_ge : 100 * (P.size + 25) ≤ q₁.eval (encIntSLP P).length := by
      simp only [q₁, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
    calc 2 ^ m = 2 ^ (m - L) * 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hLm]
      _ ≤ 2 ^ (m - L) * (100 * (P.size + 25) *
            ((Finset.range (2 ^ L)).filter fun r => jacobiSym P.eval (2 * r + 1) = -1).card) :=
          Nat.mul_le_mul_left _ hgrh
      _ ≤ 2 ^ (m - L) * (q₁.eval (encIntSLP P).length *
            ((Finset.range (2 ^ L)).filter fun r => jacobiSym P.eval (2 * r + 1) = -1).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_ge)
      _ = q₁.eval (encIntSLP P).length * (2 ^ (m - L) *
            ((Finset.range (2 ^ L)).filter fun r => jacobiSym P.eval (2 * r + 1) = -1).card) := by
          ring
  · intro hsq x
    have hsq' : IsSquareInt P.eval := by
      simpa [mem_SqSLP] using hsq
    let x' : Cslib.BitString (q₁.eval (encIntSLP P).length * p₁.eval (encIntSLP P).length) :=
      x ∘ Fin.cast (Polynomial.eval_mul.symm)
    have hof_x : List.ofFn x = List.ofFn x' := by
      apply List.ext_getElem (by simp [Polynomial.eval_mul])
      intro k hk₁ hk₂; simp [x']
    rw [hof_x, ← Bool.not_eq_true, repeatAny_ofFn_eq_true_iff]
    rintro ⟨i, hi⟩
    simp only [sqSLPBaseVerifier, sqSLPB] at hi
    set b := 2 * ofBits ((List.ofFn (Cslib.BitString.block x' i)).take (4 * P.size + 100)) + 1
    have hodd : b % 2 = 1 := by omega
    have hjac := (jacobiSymNegOneBin_eq_true_iff _ hodd).mp hi
    have hmodEq := P.evalMod_modEq (m := b) (by omega)
    rw [jacobiSym.mod_left' hmodEq] at hjac
    obtain ⟨y, hy⟩ := hsq'
    rw [hy, jacobiSym.pow_left] at hjac
    have hnn : (0 : ℤ) ≤ (jacobiSym y b) ^ 2 := sq_nonneg _
    omega

end SqSLPCoRP

/-! ### Section 3: Identity Padding and `SqPolySLP ∈ coRP` under GRH (`thm:sqpolyslpincorp`) -/

section SqPolySLPCoRP

/-- Build `k` identity copy gates `b_{start + i + 1} = 1 * b_{start + i}` preserving the
output value while increasing the gate count by `k`. -/
private def padCopyGates (start k : ℕ) : List SLPGate :=
  (List.range k).map fun i => ⟨.mul, 0, start + i⟩

private theorem isValidGates_padCopyGates {initLen : ℕ} (hinit : 2 ≤ initLen)
    {gs : List SLPGate} (hgs : IsValidGates initLen gs) (k : ℕ) :
    IsValidGates initLen (gs ++ padCopyGates (initLen - 1 + gs.length) k) := by
  refine isValidGates_append hgs ?_
  intro i hi
  simp only [padCopyGates, List.length_map, List.length_range] at hi
  simp only [padCopyGates, List.getElem_map, List.getElem_range]
  omega

private theorem evalOutput_padCopyGates {R : Type*} [Ring R] {init : List R}
    (hinit : 2 ≤ init.length) (h0 : init.getD 0 0 = 1) (gs : List SLPGate) (k : ℕ) :
    evalOutput init (gs ++ padCopyGates (init.length - 1 + gs.length) k) = evalOutput init gs := by
  induction k with
  | zero => simp [padCopyGates]
  | succ k ih =>
    have hstep : padCopyGates (init.length - 1 + gs.length) (k + 1) =
        padCopyGates (init.length - 1 + gs.length) k ++
          [⟨.mul, 0, init.length - 1 + gs.length + k⟩] := by
      simp [padCopyGates, List.range_succ]
    rw [hstep, ← List.append_assoc, evalOutput_append_singleton, SLPOp.eval_mul]
    have hreg0 : (evalRegs init (gs ++ padCopyGates (init.length - 1 + gs.length) k)).getD 0 0 =
        1 := by
      have h := getD_evalRegs_append_left init []
        (gs ++ padCopyGates (init.length - 1 + gs.length) k) (j := 0) (by omega)
      simp only [evalRegs_nil] at h
      exact h.trans h0
    have hlast := evalOutput_eq_getD_last (init := init)
      (List.ne_nil_of_length_pos (by omega))
      (gs ++ padCopyGates (init.length - 1 + gs.length) k)
    have hlen : init.length + (gs ++ padCopyGates (init.length - 1 + gs.length) k).length - 1 =
        init.length - 1 + gs.length + k := by
      simp [padCopyGates]; omega
    rw [hlen] at hlast
    rw [hreg0, one_mul, ← hlast, ih]

/-- Pad a `PolySLP` with `k` multiplication-by-`1` gates so its size becomes `P.size + k`
while computing the exact same polynomial. -/
def padPolySLP (P : PolySLP) (k : ℕ) : PolySLP :=
  ⟨P.gates ++ padCopyGates (1 + P.gates.length) k,
    isValidGates_padCopyGates (by decide) P.valid k⟩

@[simp]
theorem eval_padPolySLP (P : PolySLP) (k : ℕ) : (padPolySLP P k).eval = P.eval := by
  rw [PolySLP.eval_eq_evalOutput, PolySLP.eval_eq_evalOutput]
  dsimp only [padPolySLP]
  exact evalOutput_padCopyGates (init := [1, Polynomial.X]) (by simp) (by simp) P.gates k

@[simp]
theorem size_padPolySLP (P : PolySLP) (k : ℕ) : (padPolySLP P k).size = P.size + k := by
  rw [PolySLP.size_eq_length, PolySLP.size_eq_length]
  simp [padPolySLP, padCopyGates]

private theorem polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)

private theorem two_mul_sqPolyRanBound_le (s' : ℕ) (hs' : 67 ≤ s') :
    2 * (2 ^ 800 * s' ^ 5 * 2 ^ (183 * s')) ≤ 2 ^ (200 * s') := by
  have hs_pow : s' ^ 5 ≤ 2 ^ (5 * s') := by
    have h1 : s' ≤ 2 ^ s' := Nat.lt_two_pow_self.le
    calc s' ^ 5 ≤ (2 ^ s') ^ 5 := Nat.pow_le_pow_left h1 5
      _ = 2 ^ (5 * s') := by rw [← pow_mul, mul_comm]
  calc 2 * (2 ^ 800 * s' ^ 5 * 2 ^ (183 * s'))
      ≤ 2 * (2 ^ 800 * 2 ^ (5 * s') * 2 ^ (183 * s')) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_pow))
    _ = 2 ^ (801 + 188 * s') := by
        rw [show 801 + 188 * s' = 1 + (800 + (5 * s' + 183 * s')) by omega,
          pow_add, pow_add, pow_add, pow_one]
        simp only [Nat.mul_assoc]
    _ ≤ 2 ^ (200 * s') := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Theorem (`thm:sqpolyslpincorp`)**: Under the Generalized Riemann Hypothesis for Dirichlet
`L`-functions, `SqPolySLP` belongs to `coRP`. -/
theorem sqPolySLP_mem_coRP_of_grh (hGRH : DirichletGeneralizedRiemannHypothesis) :
    SqPolySLP ∈ coRP encPolySLP := by
  classical
  obtain ⟨p_int, V_int, hV_int, hDec_int⟩ :=
    (mem_RP.mp (mem_coRP.mp (sqSLP_mem_coRP_of_grh hGRH)))
  -- Substituted integer SLP `Q(P, r₁) = P(ofBits r₁ + 1)` is polynomial-time.
  let mkQ : PolySLP × List Bool → IntSLP := fun q =>
    q.1.substIntSLP (IntSLP.ofNatBinary (ofBits q.2 + 1))
  have hmkQ : ComputableInPolyTime mkQ (encPair encPolySLP encBits) encIntSLP := by
    have hP : ComputableInPolyTime (fun q : PolySLP × List Bool => q.1)
        (encPair encPolySLP encBits) encPolySLP := ComputableInPolyTime.fst _ _
    have ht : ComputableInPolyTime (fun q : PolySLP × List Bool => ofBits q.2 + 1)
        (encPair encPolySLP encBits) encNat :=
      (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd _ _)).binary_add'
        (ComputableInPolyTime.const 1)
    exact PolySLP.computableInPolyTime_substIntSLP.comp
      (hP.prod (IntSLP.computableInPolyTime_ofNatBinary.comp ht))
  -- Uniform polynomial bound `R` on `(encIntSLP (mkQ (P, r₁))).length` for `r₁.length = L₁(P)`.
  obtain ⟨C₀, D₀, hC₀⟩ := hmkQ.polyBounded_length.exists_le
  let R : Polynomial ℕ := Polynomial.C C₀ * (402 * Polynomial.X + 27000) ^ D₀
  have hQ_len_le : ∀ (P : PolySLP) (r₁ : List Bool),
      r₁.length = 200 * (P.size + 67) →
      (encIntSLP (mkQ (P, r₁))).length ≤ R.eval (encPolySLP P).length := by
    intro P r₁ hr₁
    have hP_size : P.size ≤ (encPolySLP P).length :=
      SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) P.gates
    have hpair_le : (encPair encPolySLP encBits (P, r₁)).length + 1 ≤
        402 * (encPolySLP P).length + 27000 := by
      simp only [length_encPair, encBits_apply, hr₁]
      omega
    have h1 := hC₀ (P, r₁)
    have h2 : C₀ * ((encPair encPolySLP encBits (P, r₁)).length + 1) ^ D₀ ≤
        R.eval (encPolySLP P).length := by
      simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X]
      exact Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hpair_le D₀)
    exact h1.trans h2
  -- Total random-tape polynomial `p_poly = 200 * (X + 67) + p_int(R(X))`.
  let p_poly : Polynomial ℕ := 200 * (Polynomial.X + 67) + p_int.comp R
  let V_base : PolySLP × List Bool → Bool := fun x =>
    let L₁ := 200 * (x.1.size + 67)
    let Q := mkQ (x.1, x.2.take L₁)
    V_int (Q, (x.2.drop L₁).take (p_int.eval (encIntSLP Q).length))
  have hV_base : ComputableInPolyTime V_base (encPair encPolySLP encBits) encBool := by
    have hP : ComputableInPolyTime (fun x : PolySLP × List Bool => x.1)
        (encPair encPolySLP encBits) encPolySLP := ComputableInPolyTime.fst _ _
    have hr : ComputableInPolyTime (fun x : PolySLP × List Bool => x.2)
        (encPair encPolySLP encBits) encBits := ComputableInPolyTime.snd _ _
    have hs : ComputableInPolyTime (fun x : PolySLP × List Bool => x.1.size)
        (encPair encPolySLP encBits) encUnary :=
      PolySLP.computableInPolyTime_size.comp hP
    have hL₁ : ComputableInPolyTime (fun x : PolySLP × List Bool => 200 * (x.1.size + 67))
        (encPair encPolySLP encBits) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 200).prod
          (ComputableInPolyTime.unary_add.comp (hs.prod (ComputableInPolyTime.const 67))))
    have hr₁ : ComputableInPolyTime
        (fun x : PolySLP × List Bool => x.2.take (200 * (x.1.size + 67)))
        (encPair encPolySLP encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hr hL₁
    have hQ : ComputableInPolyTime
        (fun x : PolySLP × List Bool => mkQ (x.1, x.2.take (200 * (x.1.size + 67))))
        (encPair encPolySLP encBits) encIntSLP :=
      hmkQ.comp (hP.prod hr₁)
    have hdrop : ComputableInPolyTime
        (fun x : PolySLP × List Bool => x.2.drop (200 * (x.1.size + 67)))
        (encPair encPolySLP encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput hr hL₁
    have hL₂ : ComputableInPolyTime
        (fun x : PolySLP × List Bool =>
          p_int.eval (encIntSLP (mkQ (x.1, x.2.take (200 * (x.1.size + 67))))).length)
        (encPair encPolySLP encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p_int).comp
        ((ComputableInPolyTime.encoding_length encIntSLP).comp hQ)
    have hr₂ : ComputableInPolyTime
        (fun x : PolySLP × List Bool =>
          (x.2.drop (200 * (x.1.size + 67))).take
            (p_int.eval (encIntSLP (mkQ (x.1, x.2.take (200 * (x.1.size + 67))))).length))
        (encPair encPolySLP encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hdrop hL₂
    exact hV_int.comp (hQ.prod hr₂)
  -- Amplify success probability `≥ 1 / 4` to `≥ 1 / 2` via `4` independent trials.
  rw [mem_coRP, mem_RP]
  refine ⟨4 * p_poly, repeatAny encPolySLP 4 p_poly V_base,
    computableInPolyTime_repeatAny hV_base 4 p_poly, ?_⟩
  intro P
  have hP_size : P.size ≤ (encPolySLP P).length :=
    SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) P.gates
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, L₁ = 200 * (P.size + 67) := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = p_poly.eval (encPolySLP P).length := ⟨_, rfl⟩
  have hL₁_le_m : L₁ ≤ m := by
    have hm : m = 200 * ((encPolySLP P).length + 67) +
        p_int.eval (R.eval (encPolySLP P).length) := by
      simp [hm_def, p_poly, Polynomial.eval_comp]
    omega
  have hL₂_le : ∀ r₁ : List Bool, r₁.length = L₁ →
      p_int.eval (encIntSLP (mkQ (P, r₁))).length ≤ m - L₁ := by
    intro r₁ hr₁
    have h1 := polynomial_eval_mono p_int (hQ_len_le P r₁ (hr₁.trans hL₁))
    have hm : m = 200 * ((encPolySLP P).length + 67) +
        p_int.eval (R.eval (encPolySLP P).length) := by
      simp [hm_def, p_poly, Polynomial.eval_comp]
    omega
  constructor
  · intro hnsq
    have hnsq' : ¬ ∃ g : ℤ[X], P.eval = g ^ 2 := hnsq
    refine two_pow_le_two_mul_acceptCount_repeatAny ?_
    rw [Polynomial.eval_ofNat, ← hm_def]
    -- Split `Fin m → Bool` into `(u : Fin L₁ → Bool) × (v : Fin (m - L₁) → Bool)`.
    let e : (Fin m → Bool) ≃ (Fin L₁ → Bool) × (Fin (m - L₁) → Bool) :=
      { toFun := fun r => (fun i => r ⟨i.1, by omega⟩, fun j => r ⟨L₁ + j.1, by omega⟩)
        invFun := fun p i =>
          if hi : i.1 < L₁ then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - L₁, by omega⟩
        left_inv := fun r => by
          funext i
          by_cases hi : i.1 < L₁
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp only; omega
        right_inv := fun p => by
          ext i
          · simp [i.2]
          · simp [show ¬ L₁ + i.1 < L₁ by omega] }
    have hsplit_take : ∀ r : Fin m → Bool, (List.ofFn r).take L₁ = List.ofFn (e r).1 := by
      intro r; apply List.ext_getElem (by simp [hL₁_le_m]); intro i _ _; simp [e]
    have hsplit_drop : ∀ r : Fin m → Bool, (List.ofFn r).drop L₁ = List.ofFn (e r).2 := by
      intro r; apply List.ext_getElem (by simp); intro i _ _; simp [e]
    -- Count accepting pairs via fiber sum over `u : Fin L₁ → Bool`.
    have hacc_sum : acceptCount V_base P m =
        ∑ u : Fin L₁ → Bool,
          (Finset.univ.filter fun v : Fin (m - L₁) → Bool =>
            V_int (mkQ (P, List.ofFn u),
              (List.ofFn v).take (p_int.eval (encIntSLP (mkQ (P, List.ofFn u))).length)) =
            true).card := by
      have hcard_eq : acceptCount V_base P m =
          (Finset.univ.filter fun p : (Fin L₁ → Bool) × (Fin (m - L₁) → Bool) =>
            V_int (mkQ (P, List.ofFn p.1),
              (List.ofFn p.2).take
                (p_int.eval (encIntSLP (mkQ (P, List.ofFn p.1))).length)) = true).card := by
        unfold acceptCount
        refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa only [V_base, ← hL₁, hsplit_take, hsplit_drop] using hr.2
        · intro r₁ _ r₂ _ h; exact e.injective h
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
          simpa only [V_base, ← hL₁, hsplit_take, hsplit_drop, e.apply_symm_apply] using hp.2
      rw [hcard_eq, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
    -- Identify good `u : Fin L₁ → Bool` where `Q(P, u) ∉ SqSLP`.
    let GoodU : Finset (Fin L₁ → Bool) :=
      Finset.univ.filter fun u : Fin L₁ → Bool => mkQ (P, List.ofFn u) ∉ SqSLP
    have hGoodU_card : 2 ^ L₁ ≤ 2 * GoodU.card := by
      set P' := padPolySLP P 67
      have hP'_eval : P'.eval = P.eval := eval_padPolySLP P 67
      have hP'_size : P'.size = P.size + 67 := size_padPolySLP P 67
      have hnsq_P' : ¬ ∃ g : ℤ[X], P'.eval = g ^ 2 := by rwa [hP'_eval]
      have hbound_P' := sqPolyRanBound P' (by omega) hnsq_P'
      rw [hP'_eval, hP'_size] at hbound_P'
      have hhalf_lt : 2 * {t : ℕ | 1 ≤ t ∧ t ≤ 2 ^ L₁ ∧
          IsSquareInt (P.eval.eval (t : ℤ))}.ncard < 2 ^ L₁ := by
        rw [hL₁]
        have h2 := Nat.mul_lt_mul_of_pos_left hbound_P' (by norm_num : 0 < 2)
        exact lt_of_lt_of_le h2 (two_mul_sqPolyRanBound_le (P.size + 67) (by omega))
      let BadU : Finset (Fin L₁ → Bool) :=
        Finset.univ.filter fun u : Fin L₁ → Bool => mkQ (P, List.ofFn u) ∈ SqSLP
      have hBadU_eq : BadU.card =
          {t : ℕ | 1 ≤ t ∧ t ≤ 2 ^ L₁ ∧ IsSquareInt (P.eval.eval (t : ℤ))}.ncard := by
        have hnc : {t : ℕ | 1 ≤ t ∧ t ≤ 2 ^ L₁ ∧ IsSquareInt (P.eval.eval (t : ℤ))}.ncard =
            ((Finset.Icc 1 (2 ^ L₁)).filter fun t : ℕ =>
              IsSquareInt (P.eval.eval (t : ℤ))).card := by
          rw [← Set.ncard_coe_finset]
          congr 1; ext t; simp [Finset.mem_Icc, and_assoc]
        rw [hnc]
        refine Finset.card_bij (fun u _ => ofBits (List.ofFn u) + 1) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          have hlt : ofBits (List.ofFn u) < 2 ^ L₁ := by
            rw [ofBits_ofFn]; exact (Cslib.BitString.equivFin L₁ u).2
          have hev : (mkQ (P, List.ofFn u)).eval =
              P.eval.eval ((ofBits (List.ofFn u) + 1 : ℕ) : ℤ) := by
            simp [mkQ, PolySLP.eval_substIntSLP, IntSLP.eval_ofNatBinary]
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa [mem_SqSLP, hev] using hu.2⟩
        · intro u₁ _ u₂ _ heq
          have heq' : ofBits (List.ofFn u₁) = ofBits (List.ofFn u₂) := by omega
          exact List.ofFn_injective (ofBits_injective_of_length_eq (by simp) heq')
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_Icc] at ht
          let u : Fin L₁ → Bool := (Cslib.BitString.equivFin L₁).symm ⟨t - 1, by omega⟩
          have hof : ofBits (List.ofFn u) + 1 = t := by
            rw [ofBits_ofFn]; simp [u]; omega
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hof⟩
          have hev : (mkQ (P, List.ofFn u)).eval = P.eval.eval (t : ℤ) := by
            simp [mkQ, PolySLP.eval_substIntSLP, IntSLP.eval_ofNatBinary, hof]
          simpa [mem_SqSLP, hev] using ht.2
      have hsplit_U : BadU.card + GoodU.card = 2 ^ L₁ := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin L₁ → Bool)))
          (p := fun u => mkQ (P, List.ofFn u) ∈ SqSLP)
        simpa [BadU, GoodU, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
      omega
    -- For every good `u ∈ GoodU`, at least half of `v : Fin (m - L₁) → Bool` accept.
    have hfiber_ge : ∀ u ∈ GoodU,
        2 ^ (m - L₁) ≤ 2 * (Finset.univ.filter fun v : Fin (m - L₁) → Bool =>
          V_int (mkQ (P, List.ofFn u),
            (List.ofFn v).take (p_int.eval (encIntSLP (mkQ (P, List.ofFn u))).length)) =
          true).card := by
      intro u hu
      rw [Finset.mem_filter] at hu
      set Q := mkQ (P, List.ofFn u)
      set L₂ := p_int.eval (encIntSLP Q).length
      have hL₂_le' : L₂ ≤ m - L₁ := hL₂_le (List.ofFn u) (by simp)
      have hQ_yes : Q ∈ SqSLPᶜ := hu.2
      have hQ_acc : 2 ^ L₂ ≤ 2 * acceptCount V_int Q L₂ := (hDec_int Q).1 hQ_yes
      let V_Q : IntSLP × List Bool → Bool := fun y => V_int (y.1, y.2.take L₂)
      have hcnt := acceptCount_of_take_eq V_Q Q hL₂_le' (fun w _ => by
        simp [V_Q, List.take_take])
      have hcnt_eq : (Finset.univ.filter fun v : Fin (m - L₁) → Bool =>
            V_int (Q, (List.ofFn v).take L₂) = true).card =
          2 ^ (m - L₁ - L₂) * acceptCount V_int Q L₂ := by
        have h1 : acceptCount V_Q Q (m - L₁) =
            (Finset.univ.filter fun v : Fin (m - L₁) → Bool =>
              V_int (Q, (List.ofFn v).take L₂) = true).card := rfl
        have h2 : (Finset.univ.filter fun w : Fin L₂ → Bool =>
              V_Q (Q, List.ofFn w) = true).card =
            acceptCount V_int Q L₂ := by
          unfold acceptCount
          refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
          have ht : (List.ofFn w).take L₂ = List.ofFn w :=
            List.take_of_length_le (by rw [List.length_ofFn])
          simp only [V_Q, ht]
        rw [← h1, hcnt, h2]
      rw [hcnt_eq]
      calc 2 ^ (m - L₁) = 2 ^ (m - L₁ - L₂) * 2 ^ L₂ := by
            rw [← pow_add, Nat.sub_add_cancel hL₂_le']
        _ ≤ 2 ^ (m - L₁ - L₂) * (2 * acceptCount V_int Q L₂) :=
            Nat.mul_le_mul_left _ hQ_acc
        _ = 2 * (2 ^ (m - L₁ - L₂) * acceptCount V_int Q L₂) := by ring
    -- Sum over `GoodU` to obtain `2 ^ m ≤ 4 * acceptCount V_base P m`.
    have hsum_good : GoodU.card * 2 ^ (m - L₁) ≤ 2 * acceptCount V_base P m := by
      rw [hacc_sum, Finset.mul_sum]
      calc GoodU.card * 2 ^ (m - L₁) = ∑ _u ∈ GoodU, 2 ^ (m - L₁) := by simp
        _ ≤ ∑ u ∈ GoodU, 2 * (Finset.univ.filter fun v : Fin (m - L₁) → Bool =>
              V_int (mkQ (P, List.ofFn u),
                (List.ofFn v).take (p_int.eval (encIntSLP (mkQ (P, List.ofFn u))).length)) =
              true).card := Finset.sum_le_sum hfiber_ge
        _ ≤ ∑ u : Fin L₁ → Bool, 2 * (Finset.univ.filter fun v : Fin (m - L₁) → Bool =>
              V_int (mkQ (P, List.ofFn u),
                (List.ofFn v).take (p_int.eval (encIntSLP (mkQ (P, List.ofFn u))).length)) =
              true).card := Finset.sum_le_sum_of_subset (Finset.subset_univ GoodU)
    calc 2 ^ m = 2 ^ L₁ * 2 ^ (m - L₁) := by rw [← pow_add, Nat.add_sub_cancel' hL₁_le_m]
      _ ≤ (2 * GoodU.card) * 2 ^ (m - L₁) := Nat.mul_le_mul_right _ hGoodU_card
      _ = 2 * (GoodU.card * 2 ^ (m - L₁)) := by ring
      _ ≤ 2 * (2 * acceptCount V_base P m) := Nat.mul_le_mul_left 2 hsum_good
      _ = 4 * acceptCount V_base P m := by ring
  · intro hsq x
    have hsq' : ∃ g : ℤ[X], P.eval = g ^ 2 := by simpa [mem_SqPolySLP] using hsq
    let x' : Cslib.BitString ((4 : Polynomial ℕ).eval (encPolySLP P).length *
        p_poly.eval (encPolySLP P).length) :=
      x ∘ Fin.cast (Polynomial.eval_mul.symm)
    have hof_x : List.ofFn x = List.ofFn x' := by
      apply List.ext_getElem (by simp [Polynomial.eval_mul])
      intro k hk₁ hk₂; simp [x']
    rw [hof_x, ← Bool.not_eq_true, repeatAny_ofFn_eq_true_iff]
    rintro ⟨i, hi⟩
    set w := List.ofFn (Cslib.BitString.block x' i)
    have hw_len : w.length = m := by simp [w, hm_def]
    set r₁ := w.take L₁
    have hr₁_len : r₁.length = L₁ := by simp [r₁, hw_len, hL₁_le_m]
    set Q := mkQ (P, r₁)
    set L₂ := p_int.eval (encIntSLP Q).length
    have hL₂_le' : L₂ ≤ m - L₁ := hL₂_le r₁ hr₁_len
    have hr₂_len : ((w.drop L₁).take L₂).length = L₂ := by
      simp [hw_len, hL₂_le']
    have hQ_no : Q ∉ SqSLPᶜ := by
      simp only [Set.mem_compl_iff, not_not, mem_SqSLP]
      obtain ⟨g, hg⟩ := hsq'
      refine ⟨g.eval ((ofBits r₁ + 1 : ℕ) : ℤ), ?_⟩
      simp [Q, mkQ, PolySLP.eval_substIntSLP, IntSLP.eval_ofNatBinary, hg]
    let v : Fin L₂ → Bool := fun j => ((w.drop L₁).take L₂)[j.1]'(by omega)
    have hv_eq : List.ofFn v = (w.drop L₁).take L₂ :=
      List.ext_getElem (by simp [hr₂_len]) fun j _ _ => by simp [v]
    have hfalse := (hDec_int Q).2 hQ_no v
    rw [hv_eq] at hfalse
    simp only [V_base, ← hL₁, w, r₁, Q, L₂, hfalse] at hi
    exact Bool.false_ne_true hi

end SqPolySLPCoRP

end Papers.arxiv_2403_00115
