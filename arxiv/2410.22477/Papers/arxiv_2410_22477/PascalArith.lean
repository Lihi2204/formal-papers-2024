module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PascalMath
public import CslibFrontier.Computability.WordRAM.Realization.Signed
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realized Word-RAM Arithmetic and Newton-Coefficient Subroutines

This module constructs and verifies `Realizes .exact` (width-blind, deterministic) Word-RAM
subroutines for signed multiplication, exact `Nat.log 2`, integer exponentiation, and the Newton
forward-difference table `newtonCoeff`.

## Main definitions

* `signedMulProg`, `log2Prog`, `powProg`, `newtonCombineProg`, `newtonCoeffProg`.

## Main results

* `signed_encode_eq`: representation-independent `Signed.encode` formula.
* `signedMulProg_realizes`, `signedMulProg_spec`, `log2Prog_realizes`, `log2Prog_spec`,
  `powProg_realizes`, `powProg_spec`, `newtonCoeffProg_realizes`, `newtonCoeffProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

/-! ### 1. Pure Arithmetic Subroutines (`signedMulProg`, `log2Prog`, `powProg`) -/

/-- Representation-independent identity for `Signed.encode z`. -/
theorem signed_encode_eq (z : ℤ) :
    Signed.encode z = 2 * z.natAbs + if z < 0 then 1 else 0 := by
  have h1 := Signed.encode_div_two z
  have h2 := Signed.encode_mod_two z
  omega

/-- Exact signed integer multiplication on `Signed.encode` words (`work = 0`, `memoryCost = 0`). -/
def signedMulProg (xy : ℕ × ℕ) : Memory.Prog ℕ :=
  let x := Prod.fst xy
  let y := Prod.snd xy
  let prod := (x / 2) * (y / 2)
  let neg := (x % 2 + y % 2) % 2
  pure (if prod = 0 then 0 else if neg = 1 then 2 * prod + 1 else 2 * prod)

/-- Safety predicate for `signedMulProg`. -/
abbrev SignedMulSafe (w : ℕ) (xy : ℕ × ℕ) (_ : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (2 * ((Prod.fst xy / 2) * (Prod.snd xy / 2)) + 1)

theorem signedMulProg_realizes :
    Realizes .exact signedMulProg (appendWords wordWords wordWords) wordWords
      SignedMulSafe (fun _ _ => 0) := by
  unfold signedMulProg
  realize
  all_goals first
    | decide
    | exact h.1
    | exact h.1.of_le (by omega)
    | exact h.2
    | exact h.2.of_le (by omega)

/-- Exact specification of `signedMulProg`: computes `Signed.encode (a * b)` with zero memory
cost and unchanged state. -/
theorem signedMulProg_spec {w : ℕ} (a b : ℤ) (s : Memory.State)
    (hfit : Fits w (2 * (a.natAbs * b.natAbs) + 2)) :
    SignedMulSafe w (Signed.encode a, Signed.encode b) s ∧
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (signedMulProg (Signed.encode a, Signed.encode b))) ∧
    memoryCost (signedMulProg (Signed.encode a, Signed.encode b)) s = 0 ∧
    (Memory.spec 0).clientState s (signedMulProg (Signed.encode a, Signed.encode b)) = s ∧
    (Memory.spec 0).clientResult s (signedMulProg (Signed.encode a, Signed.encode b)) =
      Signed.encode (a * b) := by
  have hda : Signed.encode a / 2 = a.natAbs := Signed.encode_div_two a
  have hdb : Signed.encode b / 2 = b.natAbs := Signed.encode_div_two b
  have hma : Signed.encode a % 2 = if a < 0 then 1 else 0 := Signed.encode_mod_two a
  have hmb : Signed.encode b % 2 = if b < 0 then 1 else 0 := Signed.encode_mod_two b
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by rw [hda, hdb]; omega)⟩,
    validHistory_pure w s _, memoryCost_pure _ _,
    by rw [signedMulProg, StateTransitionSpec.clientState_pure], ?_⟩
  rw [signedMulProg, StateTransitionSpec.clientResult_pure]
  dsimp only
  rw [hda, hdb, hma, hmb, signed_encode_eq (a * b)]
  have hnatAbs : a.natAbs * b.natAbs = (a * b).natAbs := (Int.natAbs_mul a b).symm
  by_cases hp : a.natAbs * b.natAbs = 0
  · have hab0 : a * b = 0 := Int.natAbs_eq_zero.mp (hnatAbs.symm.trans hp)
    simp [hp, hab0]
  · simp only [hp, ↓reduceIte]
    have ha0 : a ≠ 0 := fun h => hp (by simp [h])
    have hb0 : b ≠ 0 := fun h => hp (by simp [h])
    have hlt_iff : ((if a < 0 then 1 else 0) + (if b < 0 then 1 else 0)) % 2 = 1 ↔ a * b < 0 := by
      rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
      · simp [ha, hb, not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le]
      · simp [ha, not_lt.mpr hb.le, mul_neg_of_neg_of_pos ha hb]
      · simp [not_lt.mpr ha.le, hb, mul_neg_of_pos_of_neg ha hb]
      · simp [not_lt.mpr ha.le, not_lt.mpr hb.le, not_lt.mpr (mul_pos ha hb).le]
    by_cases hneg : a * b < 0
    · have h1 := hlt_iff.mpr hneg
      rw [ite_eq_left h1, ite_eq_left hneg, hnatAbs]
    · have h0 : ¬((if a < 0 then 1 else 0) + (if b < 0 then 1 else 0)) % 2 = 1 :=
        fun h => hneg (hlt_iff.mp h)
      rw [ite_eq_right h0, ite_eq_right hneg, hnatAbs, Nat.add_zero]

/-- One halving step of `log2Prog`. -/
def log2Step (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let cur := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  pure (if cur < 2 then (cur, acc) else (cur / 2, acc + 1))

/-- Safety predicate for `log2Step`. -/
abbrev Log2StepSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (Prod.snd (Prod.snd x) + 1)

theorem log2Step_realizes :
    Realizes .exact log2Step (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) Log2StepSafe (fun _ _ => 0) := by
  unfold log2Step
  realize
  all_goals first
    | decide
    | exact h.1
    | exact h.2

/-- Exact `Nat.log 2 n` in `n` pure iterations (`work = n`, `memoryCost = 0`). -/
def log2Prog (n : ℕ) : Memory.Prog ℕ := do
  let res ← iterate log2Step 0 n (n, 0)
  pure (Prod.snd res)

/-- Safety predicate for `log2Prog`. -/
abbrev Log2Safe (w : ℕ) (n : ℕ) (s : Memory.State) : Prop :=
  Fits w 2 ∧ iterationSafe log2Step Log2StepSafe w 0 n (n, 0) s

theorem log2Prog_realizes :
    Realizes .exact log2Prog wordWords wordWords Log2Safe (fun n _ => n) := by
  unfold log2Prog
  realize [log2Step_realizes]
  all_goals first
    | exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
    | (have hwk : ∀ m a s, iterationWork log2Step (fun _ _ => 0) 0 m a s = m := by
         intro m; induction m with
         | zero => intro _ _; simp [iterationWork]
         | succ m ih => intro a s; simp only [iterationWork, ih]; omega
       rw [hwk])

/-- Exact specification of `log2Prog n`: returns `Nat.log 2 n` with zero memory cost. -/
theorem log2Prog_spec {w : ℕ} (n : ℕ) (s : Memory.State) (hfit : Fits w (n + 2)) :
    Log2Safe w n s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (log2Prog n)) ∧
    memoryCost (log2Prog n) s = 0 ∧
    (Memory.spec 0).clientState s (log2Prog n) = s ∧
    (Memory.spec 0).clientResult s (log2Prog n) = Nat.log 2 n := by
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun k p st =>
    st = s ∧ p.2 ≤ k ∧
    (n = 0 → p.1 = 0 ∧ p.2 = 0) ∧
    (1 ≤ n → 1 ≤ p.1 ∧ Nat.log 2 p.1 + p.2 = Nat.log 2 n ∧
      (p.1 = 1 ∨ k + Nat.log 2 p.1 ≤ Nat.log 2 n))
  have hiter := iterate_spec_full log2Step Log2StepSafe (fun _ _ => 0) 0 0 0 n Inv
    (fun k hk p st hinv => by
      rcases p with ⟨cur, acc⟩
      obtain ⟨rfl, hacc, hz, hpos⟩ := hinv
      dsimp only at hacc hz hpos
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega)⟩,
        validHistory_pure w _ _, by rw [log2Step, memoryCost_pure], le_rfl, ?_⟩
      rw [log2Step, StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
      dsimp only
      by_cases hlt : cur < 2
      · rw [ite_eq_left hlt]
        refine ⟨rfl, by omega, hz, fun hn => ?_⟩
        obtain ⟨hc1, hsum, _⟩ := hpos hn
        exact ⟨hc1, hsum, Or.inl (by omega)⟩
      · rw [ite_eq_right hlt]
        refine ⟨rfl, by omega, fun hn0 => absurd (hz hn0).1 (by omega), fun hn => ?_⟩
        obtain ⟨hc1, hsum, hor⟩ := hpos hn
        have hle : k + Nat.log 2 cur ≤ Nat.log 2 n := by
          rcases hor with rfl | hle
          · omega
          · exact hle
        have hlog_div : Nat.log 2 cur = Nat.log 2 (cur / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) (by omega)
        dsimp only
        exact ⟨by omega, by omega, Or.inr (by omega)⟩)
    (n, 0) s ⟨rfl, le_rfl, fun hn0 => ⟨hn0, rfl⟩,
      fun hn => ⟨hn, by simp, Or.inr (by simp)⟩⟩
  obtain ⟨hst, _, hz, hpos⟩ := hiter.2.2.2.2
  have hres : ((Memory.spec 0).clientResult s (iterate log2Step 0 n (n, 0))).2 = Nat.log 2 n := by
    by_cases hn0 : n = 0
    · subst hn0; simpa using (hz rfl).2
    · obtain ⟨_, hsum, hor⟩ := hpos (by omega)
      have hlog_lt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
      rcases hor with h1 | hle
      · rw [h1, Nat.log_one_right, Nat.zero_add] at hsum; exact hsum
      · omega
  have heq : log2Prog n = (iterate log2Step 0 n (n, 0) >>= fun res => pure res.2) := rfl
  refine ⟨⟨hfit.of_le (by omega), hiter.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [heq]; exact validHistory_bind_step hiter.2.1 (validHistory_pure w _ _)
  · rw [heq, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have := hiter.2.2.1; omega
  · rw [heq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hst
  · rw [heq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    exact hres

/-- One multiplication step of `powProg`. -/
def powStep (x : ℕ × ℕ) : Memory.Prog ℕ :=
  pure (Prod.snd x * Prod.fst x)

/-- Safety predicate for `powStep`. -/
abbrev PowStepSafe (w : ℕ) (x : ℕ × ℕ) (_ : Memory.State) : Prop :=
  Fits w (Prod.snd x * Prod.fst x)

theorem powStep_realizes :
    Realizes .exact powStep (appendWords wordWords wordWords) wordWords
      PowStepSafe (fun _ _ => 0) := by
  unfold powStep
  realize
  exact h

/-- Exact exponentiation `base ^ exp` in `exp` pure iterations (`work = exp`, `memoryCost = 0`). -/
def powProg (args : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate powStep (Prod.fst args) (Prod.snd args) 1

/-- Safety predicate for `powProg`. -/
abbrev PowSafe (w : ℕ) (args : ℕ × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe powStep PowStepSafe w (Prod.fst args) (Prod.snd args) 1 s

theorem powProg_realizes :
    Realizes .exact powProg (appendWords wordWords wordWords) wordWords
      PowSafe (fun args _ => Prod.snd args) := by
  unfold powProg
  realize [powStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · have hwk : ∀ m a s, iterationWork powStep (fun _ _ => 0) d.1 m a s = m := by
      intro m; induction m with
      | zero => intro _ _; simp [iterationWork]
      | succ m ih => intro a s; simp only [iterationWork, ih]; omega
    rw [hwk]

/-- Exact specification of `powProg (base, exp)`: returns `base ^ exp` with zero memory cost. -/
theorem powProg_spec {w : ℕ} (base exp : ℕ) (s : Memory.State)
    (hfit : Fits w (max 1 base ^ exp + 1)) :
    PowSafe w (base, exp) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (powProg (base, exp))) ∧
    memoryCost (powProg (base, exp)) s = 0 ∧
    (Memory.spec 0).clientState s (powProg (base, exp)) = s ∧
    (Memory.spec 0).clientResult s (powProg (base, exp)) = base ^ exp := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun k acc st => st = s ∧ acc = base ^ k
  have h1_le_max : 1 ≤ max 1 base := le_max_left 1 base
  have hiter := iterate_spec_full powStep PowStepSafe (fun _ _ => 0) base 0 0 exp Inv
    (fun k hk acc st hinv => by
      obtain ⟨rfl, rfl⟩ := hinv
      have hpow_le : base ^ k * base ≤ max 1 base ^ exp := by
        rw [← Nat.pow_succ]
        calc base ^ (k + 1) ≤ max 1 base ^ (k + 1) := Nat.pow_le_pow_left (le_max_right 1 base) _
          _ ≤ max 1 base ^ exp := Nat.pow_le_pow_right h1_le_max hk
      refine ⟨hfit.of_le (by dsimp only; omega), validHistory_pure w _ _,
        by rw [powStep, memoryCost_pure], le_rfl, ?_⟩
      rw [powStep, StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
      exact ⟨rfl, (Nat.pow_succ base k).symm⟩)
    1 s ⟨rfl, by simp⟩
  have h1_le : 1 ≤ max 1 base ^ exp := Nat.one_le_pow _ _ h1_le_max
  have hmc0 : memoryCost (powProg (base, exp)) s = 0 := by
    have hmc := hiter.2.2.1
    rw [Nat.mul_zero] at hmc
    exact Nat.le_zero.mp hmc
  exact ⟨⟨hfit.of_le (by omega), hiter.1⟩, hiter.2.1, hmc0, hiter.2.2.2.2.1, hiter.2.2.2.2.2⟩

/-! ### 2. Realized `newtonCoeffProg` (`O(q^2)`) -/

/-- Environment for computing `Signed.encode (newtonCoeff aNat bNat q t)` into `[base, base + q]`.
-/
structure NewtonEnv where
  /-- Constant shift `aNat` in `(aNat - bNat · z) ^ q`. -/ aNat : ℕ
  /-- Linear slope `bNat` in `(aNat - bNat · z) ^ q`. -/ bNat : ℕ
  /-- Polynomial degree `q`. -/ q : ℕ
  /-- Base address of the Newton coefficient array. -/ base : ℕ

/-- Word encoding of `NewtonEnv`. -/
word_enc_structure encNewtonEnv : NewtonEnv where
  aNat : wordWords, bNat : wordWords, q : wordWords, base : wordWords

/-- Pure helper computing one Newton recurrence combination
`(a*t - b) * cCur + (a*t) * cPrev` on signed-encoded words (`work = 0`, `memoryCost = 0`). -/
def newtonCombineProg (args : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let at2 := Prod.fst (Prod.fst args)
  let b2 := Prod.snd (Prod.fst args)
  let cCur := Prod.fst (Prod.snd args)
  let cPrev := Prod.snd (Prod.snd args)
  let coef ← signedSubProg (at2, b2)
  let t1 ← signedMulProg (coef, cCur)
  let t2 ← signedMulProg (at2, cPrev)
  signedAddProg (t1, t2)

/-- Safety predicate for `newtonCombineProg`. -/
abbrev NewtonCombineSafe (w : ℕ) (args : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let at2 := Prod.fst (Prod.fst args)
  let b2 := Prod.snd (Prod.fst args)
  let cCur := Prod.fst (Prod.snd args)
  let cPrev := Prod.snd (Prod.snd args)
  let coef := (Memory.spec 0).clientResult s (signedSubProg (at2, b2))
  let t1 := (Memory.spec 0).clientResult s (signedMulProg (coef, cCur))
  let t2 := (Memory.spec 0).clientResult s (signedMulProg (at2, cPrev))
  Fits w 2 ∧ Fits w (b2 + 1) ∧ Fits w (2 * (at2 / 2 + b2 / 2) + 1) ∧
  SignedMulSafe w (coef, cCur) s ∧
  SignedMulSafe w (at2, cPrev) s ∧
  Fits w (2 * (t1 / 2 + t2 / 2) + 1)

theorem newtonCombineProg_realizes :
    Realizes .exact newtonCombineProg
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      wordWords NewtonCombineSafe (fun _ _ => 0) := by
  unfold newtonCombineProg
  realize [signedSubProg_realizes, signedMulProg_realizes, signedAddProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2

/-- Exact specification of `newtonCombineProg`. -/
theorem newtonCombineProg_spec {w : ℕ} (atNat bNat : ℕ) (cCur cPrev : ℤ) (s : Memory.State)
    (hfit : Fits w (2 * ((atNat + bNat) * cCur.natAbs + atNat * cPrev.natAbs + atNat + bNat) + 4)) :
    let args := ((2 * atNat, 2 * bNat), (Signed.encode cCur, Signed.encode cPrev))
    let res : ℤ := ((atNat : ℤ) - (bNat : ℤ)) * cCur + (atNat : ℤ) * cPrev
    NewtonCombineSafe w args s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (newtonCombineProg args)) ∧
    memoryCost (newtonCombineProg args) s = 0 ∧
    (Memory.spec 0).clientState s (newtonCombineProg args) = s ∧
    (Memory.spec 0).clientResult s (newtonCombineProg args) = Signed.encode res := by
  dsimp only
  have hat_enc : 2 * atNat = Signed.encode (atNat : ℤ) := by
    rw [signed_encode_eq]; simp
  have hb_enc : 2 * bNat = Signed.encode (bNat : ℤ) := by
    rw [signed_encode_eq]; simp
  have hcoef : (Memory.spec 0).clientResult s (signedSubProg (2 * atNat, 2 * bNat)) =
      Signed.encode ((atNat : ℤ) - (bNat : ℤ)) := by
    rw [hat_enc, hb_enc, clientResult_signedSubProg]
  have hdiff_abs : ((atNat : ℤ) - (bNat : ℤ)).natAbs ≤ atNat + bNat := by
    have h1 : |(atNat : ℤ) - (bNat : ℤ)| ≤ (atNat : ℤ) + (bNat : ℤ) := by
      calc |(atNat : ℤ) - (bNat : ℤ)| ≤ |(atNat : ℤ)| + |(bNat : ℤ)| := abs_sub _ _
        _ = (atNat : ℤ) + (bNat : ℤ) := by simp
    exact_mod_cast (Int.natCast_natAbs _).symm ▸ h1
  have hmul1_le : ((atNat : ℤ) - (bNat : ℤ)).natAbs * cCur.natAbs ≤ (atNat + bNat) * cCur.natAbs :=
    Nat.mul_le_mul_right _ hdiff_abs
  have hm1 := signedMulProg_spec ((atNat : ℤ) - (bNat : ℤ)) cCur s (hfit.of_le (by omega))
  have hm2 := signedMulProg_spec (atNat : ℤ) cPrev s
    (hfit.of_le (by rw [Int.natAbs_natCast]; omega))
  have hprog_eq : newtonCombineProg ((2 * atNat, 2 * bNat),
        (Signed.encode cCur, Signed.encode cPrev)) =
      (signedSubProg (2 * atNat, 2 * bNat) >>= fun coef =>
        signedMulProg (coef, Signed.encode cCur) >>= fun t1 =>
        signedMulProg (2 * atNat, Signed.encode cPrev) >>= fun t2 =>
        signedAddProg (t1, t2)) := rfl
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
      hfit.of_le (by dsimp only; omega), ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hcoef]; exact hm1.1
  · rw [hat_enc]; exact hm2.1
  · rw [hcoef, hm1.2.2.2.2, hat_enc, hm2.2.2.2.2, Signed.encode_div_two, Signed.encode_div_two,
      Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact hfit.of_le (by omega)
  · rw [hprog_eq]
    refine validHistory_bind_step (validHistory_signedSubProg w s _) ?_
    rw [clientState_signedSubProg, clientResult_width, hcoef]
    refine validHistory_bind_step hm1.2.1 ?_
    rw [clientState_width, hm1.2.2.2.1, clientResult_width, hm1.2.2.2.2, hat_enc]
    refine validHistory_bind_step hm2.2.1 ?_
    rw [clientState_width, hm2.2.2.2.1, clientResult_width, hm2.2.2.2.2]
    exact validHistory_signedAddProg w s _
  · rw [hprog_eq, memoryCost_bind', memoryCost_signedSubProg, clientState_signedSubProg,
      memoryCost_bind', hcoef, hm1.2.2.1, clientState_width 0, hm1.2.2.2.1,
      memoryCost_bind', hat_enc, hm2.2.2.1, clientState_width 0, hm2.2.2.2.1,
      memoryCost_signedAddProg]
  · rw [hprog_eq, StateTransitionSpec.clientState_bind, clientState_signedSubProg, hcoef,
      StateTransitionSpec.clientState_bind, hm1.2.2.2.1, hm1.2.2.2.2,
      StateTransitionSpec.clientState_bind, hat_enc, hm2.2.2.2.1, hm2.2.2.2.2,
      clientState_signedAddProg]
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, clientState_signedSubProg, hcoef,
      StateTransitionSpec.clientResult_bind, hm1.2.2.2.1, hm1.2.2.2.2,
      StateTransitionSpec.clientResult_bind, hat_enc, hm2.2.2.2.1, hm2.2.2.2.2,
      clientResult_signedAddProg]

/-- One backward inner step updating `t = q - r` (`1 ≤ t ≤ q`) in `newtonCoeffProg`. -/
def newtonInnerStep (x : NewtonEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let r := Prod.snd x
  let t := env.q - r
  let cCur ← Memory.read (env.base + t)
  let cPrev ← Memory.read (env.base + (t - 1))
  let sum ← newtonCombineProg ((2 * (env.aNat * t), 2 * env.bNat), (cCur, cPrev))
  Memory.write (env.base + t) sum
  pure (r + 1)

/-- Safety predicate for `newtonInnerStep`. -/
abbrev NewtonInnerSafe (w : ℕ) (x : NewtonEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let r := Prod.snd x
  let t := env.q - r
  r < env.q ∧ Fits w 2 ∧ Fits w (env.base + env.q + 1) ∧ Fits w (r + 1) ∧
  Fits w (2 * (env.aNat * t)) ∧ Fits w (2 * env.bNat) ∧
  NewtonCombineSafe w ((2 * (env.aNat * t), 2 * env.bNat),
    (s.mem (env.base + t), s.mem (env.base + (t - 1)))) s

theorem newtonInnerStep_realizes :
    Realizes .exact newtonInnerStep (appendWords encNewtonEnv wordWords) wordWords
      NewtonInnerSafe (fun _ _ => 0) := by
  unfold newtonInnerStep
  realize [newtonCombineProg_realizes]
  all_goals first
    | (have := h.1; omega)
    | exact h.2.1
    | exact h.2.2.1.of_le (by omega)
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.1.of_le (by omega)
    | exact h.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2

/-- One outer degree step `k → k + 1` of `newtonCoeffProg`. -/
def newtonOuterStep (x : NewtonEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let k := Prod.snd x
  let _ ← iterate newtonInnerStep env env.q 0
  let c0 ← Memory.read env.base
  let negB ← signedSubProg (0, 2 * env.bNat)
  let next0 ← signedMulProg (negB, c0)
  Memory.write env.base next0
  pure (k + 1)

/-- Safety predicate for `newtonOuterStep`. -/
abbrev NewtonOuterSafe (w : ℕ) (x : NewtonEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let k := Prod.snd x
  let s1 := (Memory.spec 0).clientState s (iterate newtonInnerStep env env.q 0)
  let c0 := s1.mem env.base
  let negB := (Memory.spec 0).clientResult s1 (signedSubProg (0, 2 * env.bNat))
  Fits w 2 ∧ Fits w (k + 1) ∧ Fits w (2 * env.bNat + 1) ∧
  iterationSafe newtonInnerStep NewtonInnerSafe w env env.q 0 s ∧
  SignedMulSafe w (negB, c0) s1

theorem newtonOuterStep_realizes :
    Realizes .exact newtonOuterStep (appendWords encNewtonEnv wordWords) wordWords
      NewtonOuterSafe (fun x _ => (Prod.fst x).q) := by
  unfold newtonOuterStep
  realize [newtonInnerStep_realizes, signedSubProg_realizes, signedMulProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.1.of_le (by omega)
    | exact iterationSafe_imp h.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact h.2.2.2.2

/-- Zero-initializes `[base, base + q]`, writes `Signed.encode 1 = 2` at `base`, and iterates
`newtonOuterStep` `q` times. -/
def newtonCoeffProg (env : NewtonEnv) : Memory.Prog ℕ := do
  let _ ← zeroFillProg (env.base, env.q + 1)
  Memory.write env.base 2
  iterate newtonOuterStep env env.q 0

/-- Safety predicate for `newtonCoeffProg`. -/
abbrev NewtonCoeffSafe (w : ℕ) (env : NewtonEnv) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.base, env.q + 1))
  let s2 : Memory.State := { s1 with mem := Function.update s1.mem env.base 2 }
  Fits w 2 ∧ Fits w (env.q + 1) ∧ ZeroFillSafe w (env.base, env.q + 1) s ∧
  iterationSafe newtonOuterStep NewtonOuterSafe w env env.q 0 s2

theorem newtonCoeffProg_realizes :
    Realizes .exact newtonCoeffProg encNewtonEnv wordWords
      NewtonCoeffSafe (fun env _ => env.q + 1 + env.q * (env.q + 1)) := by
  unfold newtonCoeffProg
  realize [zeroFillProg_realizes, newtonOuterStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact iterationSafe_imp h.2.2.2 (fun _ => rfl) (fun _ _ hs => hs)
    | (have hwk : ∀ m a s,
           iterationWork newtonOuterStep (fun _ _ => d.q) d m a s = m * (d.q + 1) := by
         intro m; induction m with
         | zero => intro _ _; simp [iterationWork]
         | succ m ih => intro a s; simp only [iterationWork, ih]; ring
       rw [hwk])

/-- Exact specification of `newtonCoeffProg`: populates `mem (base + t) = Signed.encode
(newtonCoeff aNat bNat q t)` for all `t ≤ q` in `O(q^2)` memory operations. -/
theorem newtonCoeffProg_spec {w : ℕ} (aNat bNat q base : ℕ) (s₀ : Memory.State)
    (hfr : base + q + 1 ≤ s₀.frontier)
    (hfit : Fits w (base + q + 4 * (2 * aNat * q + bNat + 1) ^ (q + 1) + 16)) :
    let env : NewtonEnv := ⟨aNat, bNat, q, base⟩
    NewtonCoeffSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (newtonCoeffProg env)) ∧
    memoryCost (newtonCoeffProg env) s₀ ≤ (q + 1) + q * (3 * q + 2) + 1 ∧
    let s' := (Memory.spec 0).clientState s₀ (newtonCoeffProg env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < base ∨ base + q + 1 ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ t ≤ q, s'.mem (base + t) = Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) q t)) := by
  dsimp only
  let env : NewtonEnv := ⟨aNat, bNat, q, base⟩
  set B : ℕ := 2 * aNat * q + bNat + 1 with hB_def
  have hB1 : 1 ≤ B := by omega
  have hpow_mono : ∀ {e₁ e₂ : ℕ}, e₁ ≤ e₂ → B ^ e₁ ≤ B ^ e₂ :=
    fun h => Nat.pow_le_pow_right hB1 h
  have hB_le_pow : B ≤ B ^ (q + 1) := by
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ (q + 1) := hpow_mono (by omega)
  have hfitB : Fits w (base + q + 4 * B ^ (q + 1) + 16) := by simpa only [hB_def] using hfit
  have habs_le : ∀ k ≤ q, ∀ t, (newtonCoeff (aNat : ℤ) (bNat : ℤ) k t).natAbs ≤ B ^ k := by
    intro k hk t
    have h1 := abs_newtonCoeff_le (aNat : ℤ) (bNat : ℤ) k t
    have h2 : (2 * |(aNat : ℤ)| * (k : ℤ) + |(bNat : ℤ)|) ^ k ≤ (B : ℤ) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      simp only [Int.abs_natCast, hB_def]; push_cast
      have : (aNat : ℤ) * (k : ℤ) ≤ (aNat : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (Int.natCast_nonneg _)
      linarith
    exact_mod_cast (Int.natCast_natAbs _).symm ▸ (h1.trans h2)
  have hzf := zeroFillProg_spec base (q + 1) s₀ (by omega) (hfitB.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s₀ (zeroFillProg (base, q + 1))
  let s2 : Memory.State := { s1 with mem := Function.update s1.mem base 2 }
  have hs2_fr : s2.frontier = s₀.frontier := hzf.2.2.2.1
  have hs2_out : ∀ a, a < base ∨ base + q + 1 ≤ a → s2.mem a = s₀.mem a := by
    intro a ha
    dsimp only [s2]
    rw [Function.update_of_ne (by omega)]
    exact hzf.2.2.2.2.1 a (by rcases ha with h | h <;> [left; right] <;> omega)
  have hs2_init : ∀ t ≤ q,
      s2.mem (base + t) = Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) 0 t) := by
    intro t ht
    cases t with
    | zero => rw [newtonCoeff_zero_zero, signed_encode_eq]; simp [s2]
    | succ t' =>
      rw [newtonCoeff_zero_succ, signed_encode_eq]
      dsimp only [s2]
      rw [Function.update_of_ne (by omega), hzf.2.2.2.2.2 (t' + 1) (by omega)]; simp
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun k kCur st =>
    k = kCur ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < base ∨ base + q + 1 ≤ a → st.mem a = s₀.mem a) ∧
    (∀ t ≤ q, st.mem (base + t) = Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) k t))
  have houter := iterate_spec_full newtonOuterStep NewtonOuterSafe (fun x _ => (Prod.fst x).q)
    env (3 * q + 2) q q InvOut
    (fun k hk kCur st hinvOut => by
      obtain ⟨rfl, hstfr, hstout, hstval⟩ := hinvOut
      let InvIn : ℕ → ℕ → Memory.State → Prop := fun r rCur st' =>
        r = rCur ∧ st'.frontier = s₀.frontier ∧
        (∀ a, a < base ∨ base + q + 1 ≤ a → st'.mem a = s₀.mem a) ∧
        (∀ t ≤ q - r,
          st'.mem (base + t) = Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) k t)) ∧
        (∀ t, q - r < t → t ≤ q →
          st'.mem (base + t) = Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) (k + 1) t))
      have hinner := iterate_spec_full newtonInnerStep NewtonInnerSafe (fun _ _ => 0)
        env 3 0 q InvIn
        (fun r hr rCur st' hinvIn => by
          obtain ⟨rfl, hfr', hout', hlo', hhi'⟩ := hinvIn
          set t := q - r
          have ht1 : 1 ≤ t := by omega
          have htq : t ≤ q := by omega
          have hcur : st'.mem (base + t) =
              Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) k t) := hlo' t (by omega)
          have hprev : st'.mem (base + (t - 1)) =
              Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) k (t - 1)) :=
            hlo' (t - 1) (by omega)
          have hat_le : aNat * t ≤ aNat * q := Nat.mul_le_mul_left aNat htq
          have hcCur_abs := habs_le k (by omega) t
          have hcPrev_abs := habs_le k (by omega) (t - 1)
          have h2aq_le : 2 * (aNat * q) = 2 * aNat * q := by ring
          have hcomb_bound : (aNat * t + bNat) * (newtonCoeff (aNat : ℤ) (bNat : ℤ) k t).natAbs +
              (aNat * t) * (newtonCoeff (aNat : ℤ) (bNat : ℤ) k (t - 1)).natAbs +
              aNat * t + bNat ≤ 2 * B ^ (q + 1) := by
            have h1 : (aNat * t + bNat) * (newtonCoeff (aNat : ℤ) (bNat : ℤ) k t).natAbs ≤
                (aNat * q + bNat) * B ^ k := Nat.mul_le_mul (by omega) hcCur_abs
            have h2 : (aNat * t) * (newtonCoeff (aNat : ℤ) (bNat : ℤ) k (t - 1)).natAbs ≤
                (aNat * q) * B ^ k := Nat.mul_le_mul hat_le hcPrev_abs
            have h3 : (aNat * q + bNat) * B ^ k + (aNat * q) * B ^ k ≤ B * B ^ k := by
              calc (aNat * q + bNat) * B ^ k + (aNat * q) * B ^ k
                  = (2 * aNat * q + bNat) * B ^ k := by ring
                _ ≤ B * B ^ k := Nat.mul_le_mul_right _ (by omega)
            have h4 : B * B ^ k = B ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have h5 : B ^ (k + 1) ≤ B ^ (q + 1) := hpow_mono (by omega)
            omega
          have hcomb := newtonCombineProg_spec (aNat * t) bNat
            (newtonCoeff (aNat : ℤ) (bNat : ℤ) k t)
            (newtonCoeff (aNat : ℤ) (bNat : ℤ) k (t - 1)) st'
            (hfitB.of_le (by omega))
          have hrec_eq : (((aNat * t : ℕ) : ℤ) - (bNat : ℤ)) *
                newtonCoeff (aNat : ℤ) (bNat : ℤ) k t +
              ((aNat * t : ℕ) : ℤ) * newtonCoeff (aNat : ℤ) (bNat : ℤ) k (t - 1) =
              newtonCoeff (aNat : ℤ) (bNat : ℤ) (k + 1) t := by
            obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
            rw [ht', newtonCoeff_succ_succ]
            push_cast; simp
          have hstep_eq : newtonInnerStep (env, r) =
              (Memory.read (base + t) >>= fun cCur =>
                Memory.read (base + (t - 1)) >>= fun cPrev =>
                newtonCombineProg ((2 * (aNat * t), 2 * bNat), (cCur, cPrev)) >>= fun sum =>
                Memory.write (base + t) sum >>= fun _ => pure (r + 1)) := rfl
          have hsafe : NewtonInnerSafe w (env, r) st' := by
            have hat_eq : aNat * (q - r) = aNat * t := rfl
            refine ⟨hr, hfitB.of_le (by omega), hfitB.of_le (by dsimp only [env]; omega),
              hfitB.of_le (by omega), hfitB.of_le (by dsimp only [env]; rw [hat_eq]; omega),
              hfitB.of_le (by dsimp only [env]; omega), ?_⟩
            dsimp only [env]; rw [hcur, hprev]; exact hcomb.1
          refine ⟨hsafe, ?_, ?_, le_rfl, ?_⟩
          · rw [hstep_eq]
            refine validHistory_read_bind (by rw [hfr']; omega)
              (validHistory_read_bind (by rw [hfr']; omega) ?_)
            rw [hcur, hprev]
            refine validHistory_bind_step hcomb.2.1 ?_
            rw [clientState_width, hcomb.2.2.2.1, clientResult_width, hcomb.2.2.2.2, hrec_eq]
            have hfit_res : Fits w
                (Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) (k + 1) t)) := by
              have hle := Signed.encode_le_two_mul_add_one (habs_le (k + 1) hk t)
              have hp : B ^ (k + 1) ≤ B ^ (q + 1) := hpow_mono (by omega)
              exact hfitB.of_le (by omega)
            exact validHistory_write_bind (by rw [hfr']; omega) hfit_res (validHistory_pure w _ _)
          · rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hcur, hprev,
              memoryCost_bind', hcomb.2.2.1, clientState_width 0, hcomb.2.2.2.1,
              memoryCost_bind', memoryCost_write, memoryCost_pure]
          · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, hcur, hprev, StateTransitionSpec.clientResult_bind,
              hcomb.2.2.2.1, hcomb.2.2.2.2, StateTransitionSpec.clientResult_bind,
              clientState_write, StateTransitionSpec.clientResult_pure,
              StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
              StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
              hcur, hprev, StateTransitionSpec.clientState_bind, hcomb.2.2.2.1, hcomb.2.2.2.2,
              StateTransitionSpec.clientState_bind, clientState_write,
              StateTransitionSpec.clientState_pure, hrec_eq]
            refine ⟨rfl, hfr', fun a ha => ?_, fun t' ht' => ?_, fun t' ht'1 ht'2 => ?_⟩
            · dsimp only
              rw [Function.update_of_ne (show a ≠ base + t by omega)]
              exact hout' a ha
            · dsimp only
              rw [Function.update_of_ne (show base + t' ≠ base + t by omega)]
              exact hlo' t' (by omega)
            · dsimp only
              by_cases hteq : t' = t
              · subst hteq; simp
              · rw [Function.update_of_ne (show base + t' ≠ base + t by omega)]
                exact hhi' t' (by omega) ht'2)
        0 st ⟨rfl, hstfr, hstout, fun t ht => hstval t (by omega), fun _ h1 h2 => by omega⟩
      set s' := (Memory.spec 0).clientState st (iterate newtonInnerStep env q 0)
      obtain ⟨_, hfr', hout', hlo', hhi'⟩ := hinner.2.2.2.2
      have hc0 : s'.mem base = Signed.encode (newtonCoeff (aNat : ℤ) (bNat : ℤ) k 0) := by
        simpa using hlo' 0 (by omega)
      have hnegB : (Memory.spec 0).clientResult s' (signedSubProg (0, 2 * bNat)) =
          Signed.encode (-(bNat : ℤ)) := by
        have h0 : (0 : ℕ) = Signed.encode 0 := by rw [signed_encode_eq]; simp
        have hb : 2 * bNat = Signed.encode (bNat : ℤ) := by rw [signed_encode_eq]; simp
        change (Memory.spec 0).clientResult s'
            (signedSubProg (0, 2 * bNat)) = Signed.encode (-(bNat : ℤ))
        conv_lhs => arg 3; arg 1; rw [h0, hb]
        rw [clientResult_signedSubProg, zero_sub]
      have hmul0_le : bNat * (newtonCoeff (aNat : ℤ) (bNat : ℤ) k 0).natAbs ≤ B ^ (q + 1) := by
        have h1 : bNat * (newtonCoeff (aNat : ℤ) (bNat : ℤ) k 0).natAbs ≤ B * B ^ k :=
          Nat.mul_le_mul (by omega) (habs_le k (by omega) 0)
        have h2 : B * B ^ k = B ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h3 : B ^ (k + 1) ≤ B ^ (q + 1) := hpow_mono (by omega)
        omega
      have hmul0 := signedMulProg_spec (-(bNat : ℤ))
        (newtonCoeff (aNat : ℤ) (bNat : ℤ) k 0) s'
        (hfitB.of_le (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega))
      have hstep_eq : newtonOuterStep (env, k) =
          (iterate newtonInnerStep env q 0 >>= fun _ =>
            Memory.read base >>= fun c0 =>
            signedSubProg (0, 2 * bNat) >>= fun negB =>
            signedMulProg (negB, c0) >>= fun next0 =>
            Memory.write base next0 >>= fun _ => pure (k + 1)) := rfl
      have hsafe_out : NewtonOuterSafe w (env, k) st := by
        refine ⟨hfitB.of_le (by omega), hfitB.of_le (by omega),
          hfitB.of_le (by dsimp only [env]; omega), hinner.1, ?_⟩
        dsimp only [env]; rw [hnegB, hc0]; exact hmul0.1
      refine ⟨hsafe_out, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]
        refine validHistory_bind_step hinner.2.1 ?_
        rw [clientState_width]
        refine validHistory_read_bind (by rw [hfr']; omega) ?_
        refine validHistory_bind_step (validHistory_signedSubProg w s' _) ?_
        rw [clientState_signedSubProg, clientResult_width, hnegB, hc0]
        refine validHistory_bind_step hmul0.2.1 ?_
        rw [clientState_width, hmul0.2.2.2.1, clientResult_width, hmul0.2.2.2.2]
        have hfit0 : Fits w
            (Signed.encode (-(bNat : ℤ) * newtonCoeff (aNat : ℤ) (bNat : ℤ) k 0)) := by
          have hle := Signed.encode_le_two_mul_add_one
            (z := -(bNat : ℤ) * newtonCoeff (aNat : ℤ) (bNat : ℤ) k 0) le_rfl
          rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at hle
          exact hfitB.of_le (by omega)
        exact validHistory_write_bind (by rw [hfr']; omega) hfit0 (validHistory_pure w _ _)
      · rw [hstep_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_read,
          clientState_read, clientResult_read, memoryCost_bind', memoryCost_signedSubProg,
          clientState_signedSubProg, memoryCost_bind', hnegB, hc0, hmul0.2.2.1,
          clientState_width 0, hmul0.2.2.2.1, memoryCost_bind', memoryCost_write, memoryCost_pure]
        have := hinner.2.2.1; omega
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
          clientResult_read, clientState_read, StateTransitionSpec.clientResult_bind,
          clientState_signedSubProg, hnegB, StateTransitionSpec.clientResult_bind, hc0,
          hmul0.2.2.2.1, hmul0.2.2.2.2, StateTransitionSpec.clientResult_bind, clientState_write,
          StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
          clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
          clientState_signedSubProg, hnegB, StateTransitionSpec.clientState_bind, hc0,
          hmul0.2.2.2.1, hmul0.2.2.2.2, StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
        refine ⟨rfl, hfr', fun a ha => ?_, fun t ht => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (show a ≠ base by omega)]
          exact hout' a ha
        · dsimp only
          cases t with
          | zero => rw [Nat.add_zero, newtonCoeff_succ_zero]; simp
          | succ t' =>
            rw [Function.update_of_ne (show base + (t' + 1) ≠ base by omega)]
            exact hhi' (t' + 1) (by omega) ht)
    0 s2 ⟨rfl, hs2_fr, hs2_out, hs2_init⟩
  have hprog_eq : newtonCoeffProg env =
      (zeroFillProg (base, q + 1) >>= fun _ =>
        Memory.write base 2 >>= fun _ => iterate newtonOuterStep env q 0) := rfl
  refine ⟨⟨hfitB.of_le (by omega), hfitB.of_le (by dsimp only [env]; omega), hzf.1, houter.1⟩,
    ?_, ?_, ?_⟩
  · rw [hprog_eq]
    refine validHistory_bind_step hzf.2.1 ?_
    rw [clientState_width]
    refine validHistory_write_bind (by rw [hzf.2.2.2.1]; omega) (hfitB.of_le (by omega))
      houter.2.1
  · rw [hprog_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_write,
      clientState_write]
    have h1 := hzf.2.2.1
    have h2 : memoryCost (iterate newtonOuterStep env q 0) s2 ≤ q * (3 * q + 2) := houter.2.2.1
    dsimp only [s2, s1] at h2; omega
  · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      clientState_write]
    exact ⟨houter.2.2.2.2.2.1, houter.2.2.2.2.2.2.1, houter.2.2.2.2.2.2.2⟩


end Papers.arxiv_2410_22477
