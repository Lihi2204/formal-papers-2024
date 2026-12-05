module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_10497.FastModExp
public import Papers.arxiv_2401_10497.ArithMachine

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Memory-Optimized $O(1)$-Register Realization for Factored Modular Exponentiation

Operational register-machine formalization of Theorem 3.2 of
Anay Aggarwal and Manu Isaacs, *An Elementary Method For Fast Modular Exponentiation With Factored
Modulus* (`arXiv:2401.10497`), under standard Lean axioms.

Using a fixed constant `24` natural-number registers (`Fin 24`), `memOptFastModExpProg` executes
the factored modular exponentiation algorithm with direct extended-Euclidean modular inversion
at each binomial step, achieving
$$O\left(H_{\mathcal{T}}(m) \log(H_{\mathcal{T}}(m)) + \sum_{i=1}^k t_i \log p_i\right)$$
elementary register operations.

## Main declarations

- `Papers.arxiv_2401_10497.toArithEnv`: canonical register-machine input environment for
  `(F, t, a, n)`.
- `Papers.arxiv_2401_10497.memOptFastModExpProg`: `24`-register straight-line realization of
  Theorem 3.2.
- `Papers.arxiv_2401_10497.memOptFastModExpProg_eval`: functional correctness
  `evalArithProg (toArithEnv F t a n) (memOptFastModExpProg F t a n) 0 = a ^ n % F.modulus`.
- `Papers.arxiv_2401_10497.memOptFastModExpProg_length_le`: explicit instruction-count bound
  $98 \ell (\log_2 \ell + 1) + 58 \sum_{i=1}^k t_i (\log_2 p_i + 1) + 39 k + 81$.

## Source correspondence

- Section 3, Theorem 3.2 (`\label{main-memory-optimized}`, lines 359–366):
  `toArithEnv`, `memOptFastModExpProg`, `memOptFastModExpProg_eval`,
  `memOptFastModExpProg_length_le`.

## Formalization Notes

Uses the repaired truncation length `F.truncLen t` and shrinking-modulus binomial recurrence
`Nat.modBinom` from `Papers.arxiv_2401_10497.InversePairs`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10497

/-- Canonical arithmetic register-machine input environment for `(F, t, a, n)`. -/
def toArithEnv {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    Nat.ArithEnv k where
  m := F.modulus
  a := a
  n := n
  primes := F.primes
  exps := F.exps
  params := t

@[simp] theorem toArithEnv_m {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    (toArithEnv F t a n).m = F.modulus := rfl

@[simp] theorem toArithEnv_a {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    (toArithEnv F t a n).a = a := rfl

@[simp] theorem toArithEnv_n {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    (toArithEnv F t a n).n = n := rfl

@[simp] theorem toArithEnv_primes {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    (toArithEnv F t a n).primes = F.primes := rfl

@[simp] theorem toArithEnv_exps {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    (toArithEnv F t a n).exps = F.exps := rfl

@[simp] theorem toArithEnv_params {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    (toArithEnv F t a n).params = t := rfl

/-- Register `0` of the 24-register arithmetic machine (accumulator `sum`). -/
abbrev reg0 : Fin 24 := 0
/-- Register `1` of the 24-register arithmetic machine (modulus `m`). -/
abbrev reg1 : Fin 24 := 1
/-- Register `2` of the 24-register arithmetic machine (base `a`). -/
abbrev reg2 : Fin 24 := 2
/-- Register `3` of the 24-register arithmetic machine (exponent `n`). -/
abbrev reg3 : Fin 24 := 3
/-- Register `4` of the 24-register arithmetic machine (sub-totient `Φ`). -/
abbrev reg4 : Fin 24 := 4
/-- Register `5` of the 24-register arithmetic machine (quotient `q = ⌊n / Φ⌋`). -/
abbrev reg5 : Fin 24 := 5
/-- Register `6` of the 24-register arithmetic machine (remainder `r = n mod Φ`). -/
abbrev reg6 : Fin 24 := 6
/-- Register `7` of the 24-register arithmetic machine (base shift `c = (a^Φ - 1) mod m`). -/
abbrev reg7 : Fin 24 := 7
/-- Register `8` of the 24-register arithmetic machine (running power `c^i mod m`). -/
abbrev reg8 : Fin 24 := 8
/-- Register `9` of the 24-register arithmetic machine (modular binomial coefficient). -/
abbrev reg9 : Fin 24 := 9
/-- Register `10` of the 24-register arithmetic machine (reduced modulus `B_i`). -/
abbrev reg10 : Fin 24 := 10
/-- Register `11` of the 24-register arithmetic machine (general scratch register 1). -/
abbrev reg11 : Fin 24 := 11
/-- Register `12` of the 24-register arithmetic machine (general scratch register 2). -/
abbrev reg12 : Fin 24 := 12
/-- Register `13` of the 24-register arithmetic machine (general scratch register 3). -/
abbrev reg13 : Fin 24 := 13
/-- Register `14` of the 24-register arithmetic machine (general scratch register 4). -/
abbrev reg14 : Fin 24 := 14
/-- Register `15` of the 24-register arithmetic machine (loop counter `i`). -/
abbrev reg15 : Fin 24 := 15
/-- Register `16` of the 24-register arithmetic machine (extended Euclidean scratch 1). -/
abbrev reg16 : Fin 24 := 16
/-- Register `17` of the 24-register arithmetic machine (extended Euclidean scratch 2). -/
abbrev reg17 : Fin 24 := 17
/-- Register `18` of the 24-register arithmetic machine (extended Euclidean scratch 3). -/
abbrev reg18 : Fin 24 := 18
/-- Register `19` of the 24-register arithmetic machine (extended Euclidean scratch 4). -/
abbrev reg19 : Fin 24 := 19
/-- Register `20` of the 24-register arithmetic machine (extended Euclidean scratch 5). -/
abbrev reg20 : Fin 24 := 20
/-- Register `21` of the 24-register arithmetic machine (extended Euclidean scratch 6). -/
abbrev reg21 : Fin 24 := 21
/-- Register `22` of the 24-register arithmetic machine (extended Euclidean scratch 7). -/
abbrev reg22 : Fin 24 := 22
/-- Register `23` of the 24-register arithmetic machine (extended Euclidean scratch 8). -/
abbrev reg23 : Fin 24 := 23

theorem reg1_val : (reg1 : Fin 24).val = 1 := rfl
theorem reg14_val : (reg14 : Fin 24).val = 14 := rfl
theorem reg15_val : (reg15 : Fin 24).val = 15 := rfl

/-- Register-machine initialization routine loading $m, a, n$ and computing $\Phi = \varphi(T)$
in register `4` on `24` registers. -/
def memOptInitProg {k : ℕ} (t : Fin k → ℕ) : List (Nat.ArithInstr k 24) :=
  [.loadSlot reg1 .slotM, .loadSlot reg2 .slotA, .loadSlot reg3 .slotN, .loadOne reg4] ++
    (List.finRange k).flatMap fun i ↦
      [.loadSlot reg11 (.slotP i)] ++
        Nat.constPowProg reg12 reg11 reg13 (t i - 1) ++
        [.mul reg4 reg4 reg12, .loadOne reg13, .sub reg12 reg11 reg13, .mul reg4 reg4 reg12]

lemma eval_memOptInitProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ)
    (init : Fin 24 → ℕ) :
    let regs := Nat.evalArithProgFrom (toArithEnv F t a n) init (memOptInitProg t)
    regs reg1 = F.modulus ∧ regs reg2 = a ∧ regs reg3 = n ∧ regs reg4 = F.subTotient t := by
  let env := toArithEnv F t a n
  have hstep : ∀ (i : Fin k) (s : Fin 24 → ℕ),
      let body : List (Nat.ArithInstr k 24) :=
        [.loadSlot reg11 (.slotP i)] ++ Nat.constPowProg reg12 reg11 reg13 (t i - 1) ++
          [.mul reg4 reg4 reg12, .loadOne reg13, .sub reg12 reg11 reg13, .mul reg4 reg4 reg12]
      let s' := Nat.evalArithProgFrom env s body
      s' reg1 = s reg1 ∧ s' reg2 = s reg2 ∧ s' reg3 = s reg3 ∧
      s' reg4 = s reg4 * (F.primes i ^ (t i - 1) * (F.primes i - 1)) := by
    intro i s; dsimp only
    rw [Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append]
    set s1 := Nat.evalArithProgFrom env s [.loadSlot reg11 (.slotP i)]
    have hs1 : s1 reg1 = s reg1 ∧ s1 reg2 = s reg2 ∧ s1 reg3 = s reg3 ∧ s1 reg4 = s reg4 ∧
        s1 reg11 = F.primes i := by
      simp only [s1, env, toArithEnv, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
        Nat.ArithInstr.step_loadSlot, Nat.ArithEnv.read_slotP, Function.update_apply, Fin.ext_iff]
      norm_num
    set s2 := Nat.evalArithProgFrom env s1 (Nat.constPowProg reg12 reg11 reg13 (t i - 1))
    have hs2_pres : ∀ r : Fin 24, r ≠ reg12 → r ≠ reg13 → s2 r = s1 r := by
      intro r hr12 hr13
      refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s1 _ fun ins hins ↦ ?_
      rcases Nat.constPowProg_dst_mem reg12 reg11 reg13 (t i - 1) ins hins with h | h <;>
        (rw [h]; first | exact hr12.symm | exact hr13.symm)
    have hs2_12 : s2 reg12 = F.primes i ^ (t i - 1) := by
      dsimp only [s2]
      rw [Nat.evalArithProgFrom_constPowProg env s1 (by decide) (t i - 1), hs1.2.2.2.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne env s2 _
        (by intro ins hins
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
            rcases hins with rfl | rfl | rfl | rfl <;>
              (intro h; have := congrArg Fin.val h; simp at this)),
        hs2_pres reg1 (by decide) (by decide), hs1.1]
    · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne env s2 _
        (by intro ins hins
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
            rcases hins with rfl | rfl | rfl | rfl <;>
              (intro h; have := congrArg Fin.val h; simp at this)),
        hs2_pres reg2 (by decide) (by decide), hs1.2.1]
    · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne env s2 _
        (by intro ins hins
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
            rcases hins with rfl | rfl | rfl | rfl <;>
              (intro h; have := congrArg Fin.val h; simp at this)),
        hs2_pres reg3 (by decide) (by decide), hs1.2.2.1]
    · simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
        Nat.ArithInstr.step_mul, Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_sub,
        Function.update_apply, Fin.ext_iff]
      norm_num
      rw [hs2_pres reg4 (by decide) (by decide), hs2_pres reg11 (by decide) (by decide),
        hs1.2.2.2.1, hs1.2.2.2.2, hs2_12]
      ring
  have hfold : ∀ (l : List (Fin k)) (s : Fin 24 → ℕ),
      let s' := Nat.evalArithProgFrom env s (l.flatMap fun i ↦
        [.loadSlot reg11 (.slotP i)] ++ Nat.constPowProg reg12 reg11 reg13 (t i - 1) ++
          [.mul reg4 reg4 reg12, .loadOne reg13, .sub reg12 reg11 reg13, .mul reg4 reg4 reg12])
      s' reg1 = s reg1 ∧ s' reg2 = s reg2 ∧ s' reg3 = s reg3 ∧
      s' reg4 = s reg4 * (l.map fun i ↦ F.primes i ^ (t i - 1) * (F.primes i - 1)).prod := by
    intro l; induction l with
    | nil => intro s; simp
    | cons i is ih =>
      intro s
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons, Nat.evalArithProgFrom_append]
      have h1 := hstep i s
      dsimp only at h1
      rw [Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append] at h1
      refine ⟨(ih _).1.trans h1.1, (ih _).2.1.trans h1.2.1, (ih _).2.2.1.trans h1.2.2.1, ?_⟩
      rw [(ih _).2.2.2, h1.2.2.2, mul_assoc]
  dsimp only
  rw [memOptInitProg, Nat.evalArithProgFrom_append]
  set s0 := Nat.evalArithProgFrom env init
    [.loadSlot reg1 .slotM, .loadSlot reg2 .slotA, .loadSlot reg3 .slotN, .loadOne reg4]
  have hs0 : s0 reg1 = F.modulus ∧ s0 reg2 = a ∧ s0 reg3 = n ∧ s0 reg4 = 1 := by
    simp only [s0, env, toArithEnv, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_loadSlot, Nat.ArithInstr.step_loadOne, Nat.ArithEnv.read_slotM,
      Nat.ArithEnv.read_slotA, Nat.ArithEnv.read_slotN, Function.update_apply, Fin.ext_iff]
    norm_num
  have hf := hfold (List.finRange k) s0
  refine ⟨hf.1.trans hs0.1, hf.2.1.trans hs0.2.1, hf.2.2.1.trans hs0.2.2.1, ?_⟩
  rw [hf.2.2.2, hs0.2.2.2, one_mul, Nat.FactoredModulus.subTotient_def,
    ← List.prod_toFinset _ (List.nodup_finRange k), List.toFinset_finRange]

/-- Single binomial-term update step on `24` registers for Theorem 3.2. -/
def memOptBinomStepProg {k : ℕ} (L_inv i : ℕ) : List (Nat.ArithInstr k 24) :=
  [.mul reg11 reg9 reg8, .add reg0 reg0 reg11, .mod reg0 reg0 reg1,
   .mul reg8 reg8 reg7, .mod reg8 reg8 reg1] ++
    Nat.loadNatConstProg reg11 reg13 i ++
    [.loadOne reg13, .add reg12 reg11 reg13,
     .mod reg13 reg5 reg10, .add reg13 reg13 reg10, .mod reg14 reg11 reg10, .sub reg13 reg13 reg14,
     .mod reg13 reg13 reg10, .mul reg13 reg9 reg13, .mod reg20 reg13 reg10] ++
    Nat.boundedGcdProg reg11 reg10 reg12 reg13 reg14 reg15 reg16 reg17 reg18 reg19 L_inv ++
    [.div reg10 reg10 reg11, .div reg13 reg12 reg11, .div reg12 reg20 reg11] ++
    Nat.boundedInvModProg reg14 reg13 reg10 reg15 reg16 reg17 reg18 reg19 reg20 reg21 reg22 reg23
      reg11 L_inv ++
    [.mul reg9 reg12 reg14, .mod reg9 reg9 reg10]

private lemma memOptBinomStepProg_preserves_low {k : ℕ} (env : Nat.ArithEnv k)
    (regs : Fin 24 → ℕ) (L_inv i : ℕ) {r : Fin 24}
    (hr0 : r ≠ reg0) (hr8 : r ≠ reg8) (hr9 : r ≠ reg9) (hr10 : r ≠ reg10) (hr_hi : r.val < 11) :
    Nat.evalArithProgFrom env regs (memOptBinomStepProg L_inv i) r = regs r := by
  refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env regs _ fun ins hins ↦ ?_
  simp only [memOptBinomStepProg, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hins
  rcases hins with (((((h1 | h2) | h3) | h4) | h5) | h6) | (rfl | rfl)
  · rcases h1 with rfl | rfl | rfl | rfl | rfl
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · exact Ne.symm hr0
    · exact Ne.symm hr0
    · exact Ne.symm hr8
    · exact Ne.symm hr8
  · rcases Nat.loadNatConstProg_dst_mem reg11 reg13 i ins h2 with h | h <;>
      (rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega)
  · rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; have := congrArg Fin.val h; simp at this; omega)
  · rcases Nat.boundedGcdProg_dst_mem reg11 reg10 reg12 reg13 reg14 reg15 reg16 reg17 reg18 reg19
      L_inv ins h4 with h | h | h | h | h | h | h | h <;>
      (rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega)
  · rcases h5 with rfl | rfl | rfl
    · exact Ne.symm hr10
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · intro h; have := congrArg Fin.val h; simp at this; omega
  · rcases Nat.boundedInvModProg_dst_mem reg14 reg13 reg10 reg15 reg16 reg17 reg18 reg19 reg20
      reg21 reg22 reg23 reg11 L_inv ins h6 with
      h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega)
  · exact Ne.symm hr9
  · exact Ne.symm hr9

private lemma eval_memOptBinomStepProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (a n L_inv i : ℕ) (hiL : i + 1 ≤ L_inv) (regs : Fin 24 → ℕ)
    (hm : regs reg1 = F.modulus) (hq : regs reg5 = n / F.subTotient t)
    (hc : regs reg7 = (a ^ F.subTotient t % F.modulus + F.modulus - 1) % F.modulus)
    (hB : regs reg10 = Nat.binomModulus F.modulus i) :
    let env := toArithEnv F t a n
    let regs' := Nat.evalArithProgFrom env regs (memOptBinomStepProg L_inv i)
    let m := F.modulus
    let q := n / F.subTotient t
    let c := (a ^ F.subTotient t % m + m - 1) % m
    let B := Nat.binomModulus m i
    let d := B.gcd (i + 1)
    let B' := Nat.binomModulus m (i + 1)
    let w := (i + 1) / d
    let x := (regs reg9 * ((q % B + B - i % B) % B)) % B
    regs' reg0 = (regs reg0 + regs reg9 * regs reg8) % m ∧
      regs' reg8 = (regs reg8 * c) % m ∧
      regs' reg9 = ((x / d) * (((w : ZMod B')⁻¹).val)) % B' ∧
      regs' reg10 = B' := by
  let env := toArithEnv F t a n
  dsimp only
  let p1 : List (Nat.ArithInstr k 24) :=
    [.mul reg11 reg9 reg8, .add reg0 reg0 reg11, .mod reg0 reg0 reg1,
     .mul reg8 reg8 reg7, .mod reg8 reg8 reg1]
  let p2 : List (Nat.ArithInstr k 24) := Nat.loadNatConstProg reg11 reg13 i
  let p3 : List (Nat.ArithInstr k 24) :=
    [.loadOne reg13, .add reg12 reg11 reg13,
     .mod reg13 reg5 reg10, .add reg13 reg13 reg10, .mod reg14 reg11 reg10, .sub reg13 reg13 reg14,
     .mod reg13 reg13 reg10, .mul reg13 reg9 reg13, .mod reg20 reg13 reg10]
  let p4 : List (Nat.ArithInstr k 24) :=
    Nat.boundedGcdProg reg11 reg10 reg12 reg13 reg14 reg15 reg16 reg17 reg18 reg19 L_inv
  let p5 : List (Nat.ArithInstr k 24) :=
    [.div reg10 reg10 reg11, .div reg13 reg12 reg11, .div reg12 reg20 reg11]
  let p6 : List (Nat.ArithInstr k 24) :=
    Nat.boundedInvModProg reg14 reg13 reg10 reg15 reg16 reg17 reg18 reg19 reg20 reg21 reg22 reg23
      reg11 L_inv
  let p7 : List (Nat.ArithInstr k 24) := [.mul reg9 reg12 reg14, .mod reg9 reg9 reg10]
  have hsplit : memOptBinomStepProg (k := k) L_inv i =
      p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 := rfl
  rw [hsplit, Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append,
    Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append,
    Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append]
  set s1 := Nat.evalArithProgFrom env regs p1
  have hs1 : s1 reg0 = (regs reg0 + regs reg9 * regs reg8) % F.modulus ∧
      s1 reg8 = (regs reg8 * ((a ^ F.subTotient t % F.modulus + F.modulus - 1) % F.modulus)) %
        F.modulus ∧
      s1 reg5 = n / F.subTotient t ∧ s1 reg9 = regs reg9 ∧
      s1 reg10 = Nat.binomModulus F.modulus i := by
    simp only [s1, p1, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_mul, Nat.ArithInstr.step_add, Nat.ArithInstr.step_mod,
      Function.update_apply, Fin.ext_iff]
    norm_num
    exact ⟨by rw [hm], by rw [hc, hm, Nat.mul_mod_mod], hq, hB⟩
  set s2 := Nat.evalArithProgFrom env s1 p2
  have hs2_pres : ∀ r : Fin 24, r ≠ reg11 → r ≠ reg13 → s2 r = s1 r := by
    intro r hr11 hr13
    refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s1 _ fun ins hins ↦ ?_
    rcases Nat.loadNatConstProg_dst_mem reg11 reg13 i ins hins with h | h <;>
      (rw [h]; first | exact hr11.symm | exact hr13.symm)
  have hs2_11 : s2 reg11 = i := by
    dsimp only [s2, p2]; exact Nat.evalArithProgFrom_loadNatConstProg env s1 (by decide) i
  set s3 := Nat.evalArithProgFrom env s2 p3
  have hs3_pres : ∀ r : Fin 24, r.val < 12 → s3 r = s2 r := by
    intro r hr
    refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s2 _ fun ins hins ↦ ?_
    simp only [p3, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; have := congrArg Fin.val h; simp at this; omega)
  have hs3_12 : s3 reg12 = i + 1 := by
    simp only [s3, p3, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_add, Nat.ArithInstr.step_mod,
      Nat.ArithInstr.step_sub, Nat.ArithInstr.step_mul, Function.update_apply, Fin.ext_iff]
    norm_num
    rw [hs2_11]
  have hs3_20 : s3 reg20 =
      (regs reg9 *
        ((n / F.subTotient t % Nat.binomModulus F.modulus i + Nat.binomModulus F.modulus i -
          i % Nat.binomModulus F.modulus i) % Nat.binomModulus F.modulus i)) %
        Nat.binomModulus F.modulus i := by
    simp only [s3, p3, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_add, Nat.ArithInstr.step_mod,
      Nat.ArithInstr.step_sub, Nat.ArithInstr.step_mul, Function.update_apply, Fin.ext_iff]
    norm_num
    rw [hs2_11, (hs2_pres reg5 (by decide) (by decide)).trans hs1.2.2.1,
      (hs2_pres reg9 (by decide) (by decide)).trans hs1.2.2.2.1,
      (hs2_pres reg10 (by decide) (by decide)).trans hs1.2.2.2.2]
  set s4 := Nat.evalArithProgFrom env s3 p4
  have hs4_pres : ∀ r : Fin 24, r ∈ [reg0, reg8, reg9, reg10, reg12, reg20] → s4 r = s3 r := by
    intro r hr
    refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s3 _ fun ins hins ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases Nat.boundedGcdProg_dst_mem reg11 reg10 reg12 reg13 reg14 reg15 reg16 reg17 reg18 reg19
      L_inv ins hins with h | h | h | h | h | h | h | h <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [h]; decide)
  have hs4_11 : s4 reg11 = (Nat.binomModulus F.modulus i).gcd (i + 1) := by
    have hB3 : s3 reg10 = Nat.binomModulus F.modulus i :=
      (hs3_pres reg10 (by decide)).trans
        ((hs2_pres reg10 (by decide) (by decide)).trans hs1.2.2.2.2)
    dsimp only [s4, p4]
    rw [Nat.evalArithProgFrom_boundedGcdProg env s3 (by decide) (by decide)
      (by rw [hs3_12]; exact hiL), hB3, hs3_12]
  set s5 := Nat.evalArithProgFrom env s4 p5
  have hs5 : s5 reg0 = s1 reg0 ∧ s5 reg8 = s1 reg8 ∧ s5 reg9 = regs reg9 ∧
      s5 reg10 = Nat.binomModulus F.modulus (i + 1) ∧
      s5 reg13 = (i + 1) / (Nat.binomModulus F.modulus i).gcd (i + 1) ∧
      s5 reg12 =
        ((regs reg9 *
          ((n / F.subTotient t % Nat.binomModulus F.modulus i + Nat.binomModulus F.modulus i -
            i % Nat.binomModulus F.modulus i) % Nat.binomModulus F.modulus i)) %
          Nat.binomModulus F.modulus i) /
          (Nat.binomModulus F.modulus i).gcd (i + 1) := by
    simp only [s5, p5, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_div, Function.update_apply, Fin.ext_iff]
    norm_num
    rw [(hs4_pres reg0 (by simp)).trans ((hs3_pres reg0 (by decide)).trans
        (hs2_pres reg0 (by decide) (by decide))),
      (hs4_pres reg8 (by simp)).trans ((hs3_pres reg8 (by decide)).trans
        (hs2_pres reg8 (by decide) (by decide))),
      (hs4_pres reg9 (by simp)).trans ((hs3_pres reg9 (by decide)).trans
        ((hs2_pres reg9 (by decide) (by decide)).trans hs1.2.2.2.1)),
      (hs4_pres reg10 (by simp)).trans ((hs3_pres reg10 (by decide)).trans
        ((hs2_pres reg10 (by decide) (by decide)).trans hs1.2.2.2.2)),
      (hs4_pres reg12 (by simp)).trans hs3_12, hs4_pres reg20 (by simp),
      hs3_20, hs4_11, ← Nat.binomModulus_succ]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [Nat.mul_mod_mod]
  set s6 := Nat.evalArithProgFrom env s5 p6
  have hs6_pres : ∀ r : Fin 24, r ∈ [reg0, reg8, reg9, reg10, reg12] → s6 r = s5 r := by
    intro r hr
    refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s5 _ fun ins hins ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases Nat.boundedInvModProg_dst_mem reg14 reg13 reg10 reg15 reg16 reg17 reg18 reg19 reg20
      reg21 reg22 reg23 reg11 L_inv ins hins with
      h | h | h | h | h | h | h | h | h | h | h <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> (rw [h]; decide)
  have hs6_14 : s6 reg14 =
      ((((i + 1) / (Nat.binomModulus F.modulus i).gcd (i + 1) : ℕ) :
        ZMod (Nat.binomModulus F.modulus (i + 1)))⁻¹).val := by
    have hwL : s5 reg13 ≤ L_inv := by rw [hs5.2.2.2.2.1]; exact (Nat.div_le_self _ _).trans hiL
    have hm1 : 1 ≤ s5 reg10 := by
      rw [hs5.2.2.2.1]; exact Nat.binomModulus_pos F.modulus_pos (i + 1)
    have hcop : Nat.Coprime (s5 reg13) (s5 reg10) := by
      rw [hs5.2.2.2.2.1, hs5.2.2.2.1]; exact Nat.coprime_div_gcd_binomModulus_succ F.modulus_pos i
    dsimp only [s6, p6]
    rw [Nat.evalArithProgFrom_boundedInvModProg env s5 (by decide) (by decide) hwL hm1 hcop,
      hs5.2.2.2.2.1, hs5.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne env s6 _
      (by intro ins hins
          simp only [p7, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl <;>
            (intro h; have := congrArg Fin.val h; simp at this)),
      hs6_pres reg0 (by simp), hs5.1, hs1.1]
  · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne env s6 _
      (by intro ins hins
          simp only [p7, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl <;>
            (intro h; have := congrArg Fin.val h; simp at this)),
      hs6_pres reg8 (by simp), hs5.2.1, hs1.2.1]
  · simp only [p7, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_mul, Nat.ArithInstr.step_mod, Function.update_apply, Fin.ext_iff]
    norm_num
    rw [hs6_pres reg12 (by simp), hs6_pres reg10 (by simp), hs6_14, hs5.2.2.2.1, hs5.2.2.2.2.2,
      Nat.mul_mod_mod, ← Nat.binomModulus_succ]
  · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne env s6 _
      (by intro ins hins
          simp only [p7, List.mem_cons, List.not_mem_nil, or_false] at hins
          rcases hins with rfl | rfl <;>
            (intro h; have := congrArg Fin.val h; simp at this)),
      hs6_pres reg10 (by simp), hs5.2.2.2.1]

/-- Pre-loop computation of $q = n / \Phi$, $r = n \bmod \Phi$, and
$c = (a^\Phi - 1) \bmod m$ on `24` registers. -/
def memOptPreLoopProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    List (Nat.ArithInstr k 24) :=
  [.div reg5 reg3 reg4, .mod reg6 reg3 reg4] ++
    Nat.varModPowProg reg11 reg2 reg4 reg1 reg12 reg13 reg14 reg15 reg16 reg17
      (Nat.log2 (F.subTotient t) + 1) ++
    [.add reg11 reg11 reg1, .loadOne reg12, .sub reg11 reg11 reg12, .mod reg7 reg11 reg1]

theorem memOptPreLoopProg_def {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    memOptPreLoopProg F t =
      [.div reg5 reg3 reg4, .mod reg6 reg3 reg4] ++
        Nat.varModPowProg reg11 reg2 reg4 reg1 reg12 reg13 reg14 reg15 reg16 reg17
          (Nat.log2 (F.subTotient t) + 1) ++
        [.add reg11 reg11 reg1, .loadOne reg12, .sub reg11 reg11 reg12, .mod reg7 reg11 reg1] :=
  rfl

/-- Post-loop multiplication by $a^r \bmod m$ on `24` registers. -/
def memOptPostLoopProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    List (Nat.ArithInstr k 24) :=
  Nat.varModPowProg reg11 reg2 reg6 reg1 reg12 reg13 reg14 reg15 reg16 reg17
    (Nat.log2 (F.subTotient t) + 1) ++
    [.mul reg0 reg0 reg11, .mod reg0 reg0 reg1]

theorem memOptPostLoopProg_def {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    memOptPostLoopProg F t =
      Nat.varModPowProg reg11 reg2 reg6 reg1 reg12 reg13 reg14 reg15 reg16 reg17
        (Nat.log2 (F.subTotient t) + 1) ++
        [.mul reg0 reg0 reg11, .mod reg0 reg0 reg1] :=
  rfl

/-- Full post-initialization `24`-register body of Theorem 3.2. -/
def memOptTailProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    List (Nat.ArithInstr k 24) :=
  memOptPreLoopProg F t ++
    [.loadZero reg0, .loadOne reg11, .mod reg8 reg11 reg1,
     .copy reg9 reg8, .copy reg10 reg1] ++
    (List.range (F.truncLen t)).flatMap (memOptBinomStepProg (F.truncLen t)) ++
    memOptPostLoopProg F t

private lemma lt_two_pow_log2_succ (x : ℕ) : x < 2 ^ (Nat.log2 x + 1) := by
  cases x with | zero => simp | succ y => exact Nat.lt_log2_self

lemma eval_memOptPreLoopProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (a n : ℕ) (init : Fin 24 → ℕ)
    (hm : init reg1 = F.modulus) (ha_reg : init reg2 = a)
    (hn_reg : init reg3 = n) (hphi_reg : init reg4 = F.subTotient t) :
    let regs := Nat.evalArithProgFrom (toArithEnv F t a n) init (memOptPreLoopProg F t)
    regs reg1 = F.modulus ∧ regs reg2 = a ∧ regs reg5 = n / F.subTotient t ∧
      regs reg6 = n % F.subTotient t ∧
      regs reg7 = (a ^ F.subTotient t % F.modulus + F.modulus - 1) % F.modulus := by
  let env := toArithEnv F t a n
  dsimp only [memOptPreLoopProg]
  rw [Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append]
  set s2 := Nat.evalArithProgFrom env init [.div reg5 reg3 reg4, .mod reg6 reg3 reg4]
  have hs2 : s2 reg1 = F.modulus ∧ s2 reg2 = a ∧ s2 reg4 = F.subTotient t ∧
      s2 reg5 = n / F.subTotient t ∧ s2 reg6 = n % F.subTotient t := by
    simp only [s2, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_div, Nat.ArithInstr.step_mod, Function.update_apply, Fin.ext_iff]
    norm_num
    exact ⟨hm, ha_reg, hphi_reg, by rw [hn_reg, hphi_reg], by rw [hn_reg, hphi_reg]⟩
  set s3 := Nat.evalArithProgFrom env s2
    (Nat.varModPowProg reg11 reg2 reg4 reg1 reg12 reg13 reg14 reg15 reg16 reg17
      (Nat.log2 (F.subTotient t) + 1))
  have hs3_pres : ∀ reg : Fin 24, reg.val < 11 → s3 reg = s2 reg := by
    intro reg hreg
    refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s2 _ fun ins hins ↦ ?_
    rcases Nat.varModPowProg_dst_mem reg11 reg2 reg4 reg1 reg12 reg13 reg14 reg15 reg16 reg17 _
      ins hins with h | h | h | h | h | h | h <;>
      (rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hs3_11 : s3 reg11 = a ^ F.subTotient t % F.modulus := by
    dsimp only [s3]
    rw [Nat.evalArithProgFrom_varModPowProg env s2 (by decide) (by decide)
      (by rw [hs2.1]; exact F.modulus_pos)
      (by rw [hs2.2.2.1]; exact lt_two_pow_log2_succ _), hs2.2.1, hs2.2.2.1, hs2.1]
  simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
    Nat.ArithInstr.step_add, Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_sub,
    Nat.ArithInstr.step_mod, Function.update_apply, Fin.ext_iff]
  norm_num
  rw [hs3_pres reg1 (by decide), hs3_pres reg2 (by decide), hs3_pres reg5 (by decide),
    hs3_pres reg6 (by decide), hs2.1, hs2.2.1, hs2.2.2.2.1, hs2.2.2.2.2, hs3_11]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma eval_memOptPostLoopProg {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) (init : Fin 24 → ℕ)
    (h0 : init reg0 = (∑ i ∈ Finset.range (F.truncLen t),
      Nat.modBinom F.modulus (n / F.subTotient t) i *
        ((a ^ F.subTotient t % F.modulus + F.modulus - 1) % F.modulus) ^ i) % F.modulus)
    (hm : init reg1 = F.modulus) (ha_reg : init reg2 = a)
    (hr : init reg6 = n % F.subTotient t) :
    Nat.evalArithProgFrom (toArithEnv F t a n) init (memOptPostLoopProg F t) reg0 =
      a ^ n % F.modulus := by
  let env := toArithEnv F t a n
  set Φ := F.subTotient t; set r := n % Φ; set q := n / Φ; set m := F.modulus
  set c := (a ^ Φ % m + m - 1) % m; set ell := F.truncLen t
  have hm_pos : 0 < m := F.modulus_pos
  dsimp only [memOptPostLoopProg]
  rw [Nat.evalArithProgFrom_append]
  set s7 := Nat.evalArithProgFrom env init
    (Nat.varModPowProg reg11 reg2 reg6 reg1 reg12 reg13 reg14 reg15 reg16 reg17
      (Nat.log2 Φ + 1))
  have hs7_pres : ∀ reg : Fin 24, reg.val < 11 → s7 reg = init reg := by
    intro reg hreg
    refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env init _ fun ins hins ↦ ?_
    rcases Nat.varModPowProg_dst_mem reg11 reg2 reg6 reg1 reg12 reg13 reg14 reg15 reg16 reg17 _
      ins hins with h | h | h | h | h | h | h <;>
      (rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hr_lt_B : r < 2 ^ (Nat.log2 Φ + 1) :=
    lt_of_lt_of_le (Nat.mod_lt n (F.subTotient_pos t)) (Nat.le_of_lt (lt_two_pow_log2_succ Φ))
  have hs7_11 : s7 reg11 = a ^ r % m := by
    dsimp only [s7]
    rw [Nat.evalArithProgFrom_varModPowProg env init (by decide) (by decide)
      (by rw [hm]; exact hm_pos) (by rw [hr]; exact hr_lt_B), ha_reg, hr, hm]
  simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
    Nat.ArithInstr.step_mul, Nat.ArithInstr.step_mod, Function.update_apply, Fin.ext_iff]
  norm_num
  rw [hs7_pres reg0 (by decide), hs7_pres reg1 (by decide), hs7_11, h0, hm]
  rcases eq_or_ne m 1 with hm1 | hm_ne1
  · rw [hm1]; simp only [Nat.mod_one]
  have hc_prop := F.subModulus_dvd_pow_subTotient_mod_sub_one ht ha (by omega : 1 < m)
  have hzmod := ZMod.pow_eq_pow_mod_mul_truncBinom F ht ha n
  dsimp only at hzmod
  have hval := congrArg ZMod.val hzmod
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_mul, ← Nat.cast_pow, ZMod.val_natCast,
    Nat.mul_comm] at hval
  have hbase : (a : ZMod m) ^ F.subTotient t - 1 = ((a ^ F.subTotient t % m - 1 : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hc_prop.1, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
  have hsum_cast :
      (((∑ i ∈ Finset.range ell, Nat.modBinom m q i * c ^ i) : ℕ) : ZMod m).val =
        (∑ i ∈ Finset.range ell, (q.choose i : ZMod m) * ((a : ZMod m) ^ Φ - 1) ^ i).val := by
    congr 1; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, c_zmod_cast hm_pos hc_prop.1]
    change ((Nat.modBinom m q i : ℕ) : ZMod m) * ((a : ZMod m) ^ F.subTotient t - 1) ^ i =
      (q.choose i : ZMod m) * ((a : ZMod m) ^ F.subTotient t - 1) ^ i
    rw [hbase]
    exact F.cast_mul_pow_eq_choose_mul_pow (fun j ↦ (ht j).1) hc_prop.2
      (Nat.modBinom_modEq_choose hm_pos q i)
  rw [ZMod.val_natCast] at hsum_cast
  rw [Nat.mul_mod, hsum_cast, ← Nat.mul_mod, ← hval]

lemma eval_memOptTailProg {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) (init : Fin 24 → ℕ)
    (hm : init reg1 = F.modulus) (ha_reg : init reg2 = a)
    (hn_reg : init reg3 = n) (hphi_reg : init reg4 = F.subTotient t) :
    Nat.evalArithProgFrom (toArithEnv F t a n) init (memOptTailProg F t) reg0 =
      a ^ n % F.modulus := by
  let env := toArithEnv F t a n
  set Φ := F.subTotient t; set r := n % Φ; set q := n / Φ; set m := F.modulus
  set c := (a ^ Φ % m + m - 1) % m; set ell := F.truncLen t
  dsimp only [memOptTailProg]
  rw [Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append]
  have hs4 := eval_memOptPreLoopProg F t a n init hm ha_reg hn_reg hphi_reg
  set s4 := Nat.evalArithProgFrom env init (memOptPreLoopProg F t)
  set s5 := Nat.evalArithProgFrom env s4
    [.loadZero reg0, .loadOne reg11, .mod reg8 reg11 reg1, .copy reg9 reg8, .copy reg10 reg1]
  have hs5 : s5 reg0 = 0 ∧ s5 reg1 = m ∧ s5 reg2 = a ∧ s5 reg5 = q ∧ s5 reg6 = r ∧ s5 reg7 = c ∧
      s5 reg8 = 1 % m ∧ s5 reg9 = 1 % m ∧ s5 reg10 = m := by
    simp only [s5, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_loadZero, Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_mod,
      Nat.ArithInstr.step_copy, Function.update_apply, Fin.ext_iff]
    norm_num
    exact ⟨hs4.1, hs4.2.1, hs4.2.2.1, hs4.2.2.2.1, hs4.2.2.2.2, by rw [hs4.1], hs4.1⟩
  have hloop : ∀ j ≤ ell,
      let sj := Nat.evalArithProgFrom env s5 ((List.range j).flatMap (memOptBinomStepProg ell))
      sj reg0 = (∑ i ∈ Finset.range j, Nat.modBinom m q i * c ^ i) % m ∧
      sj reg1 = m ∧ sj reg2 = a ∧ sj reg5 = q ∧ sj reg6 = r ∧ sj reg7 = c ∧
      sj reg8 = c ^ j % m ∧ sj reg9 = Nat.modBinom m q j ∧ sj reg10 = Nat.binomModulus m j := by
    intro j; induction j with
    | zero => intro _; simp [hs5]
    | succ j ih =>
      intro hj; rcases ih (by omega) with ⟨h0, h1, h2, h5, h6, h7, h8, h9, h10⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        Nat.evalArithProgFrom_append]
      set sj := Nat.evalArithProgFrom env s5 ((List.range j).flatMap (memOptBinomStepProg ell))
      have hstep := eval_memOptBinomStepProg F t a n ell j hj sj h1 h5 h7 h10
      dsimp only at hstep
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep.1, h0, h8, h9, Finset.sum_range_succ, Nat.add_mod, Nat.mod_mod,
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      all_goals try exact (memOptBinomStepProg_preserves_low env sj ell j (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans ‹_›
      · rw [hstep.2.1, h8, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · rw [hstep.2.2.1, h9]; rfl
      · exact hstep.2.2.2
  rcases hloop ell le_rfl with ⟨hsum_ell, hm_ell, ha_ell, _, hr_ell, _, _, _, _⟩
  exact eval_memOptPostLoopProg F ht ha n _ hsum_ell hm_ell ha_ell hr_ell

/-- Memory-optimized `24`-register straight-line realization of Theorem 3.2, using a fixed
constant `24` registers independent of
$k, m, n, e_i, t_i$. -/
def memOptFastModExpProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (_a _n : ℕ) :
    List (Nat.ArithInstr k 24) :=
  memOptInitProg t ++ memOptTailProg F t

theorem memOptFastModExpProg_def {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) :
    memOptFastModExpProg F t a n = memOptInitProg t ++ memOptTailProg F t := rfl

/-- Functional correctness of `memOptFastModExpProg` (Theorem 3.2): executing the `24`-register
straight-line program from zero-initialized registers yields `a ^ n % F.modulus` in register `0`. -/
theorem memOptFastModExpProg_eval {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F t a n) (memOptFastModExpProg F t a n) reg0 =
      a ^ n % F.modulus := by
  have hinit := eval_memOptInitProg F t a n (fun _ ↦ 0)
  rw [Nat.evalArithProg_def, memOptFastModExpProg, Nat.evalArithProgFrom_append]
  exact eval_memOptTailProg F ht ha n _ hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2

lemma initProg_length_le {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    (memOptInitProg t).length ≤
      2 * (∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1)) + 11 * k + 4 := by
  have hflat : ∀ l : List (Fin k),
      (l.flatMap fun i ↦ [.loadSlot reg11 (.slotP i)] ++
        Nat.constPowProg reg12 reg11 reg13 (t i - 1) ++
        [.mul reg4 reg4 reg12, .loadOne reg13, .sub reg12 reg11 reg13,
         .mul reg4 reg4 reg12]).length ≤
        (l.map fun i ↦ 2 * (t i * (Nat.log2 (F.primes i) + 1)) + 11).sum := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        List.map_cons, List.sum_cons]
      have hp_ge2 : 2 ≤ F.primes i := (F.prime_primes i).two_le
      have hlogp : 1 ≤ Nat.log2 (F.primes i) := by rw [Nat.log2_def]; simp [hp_ge2]
      have hpow := Nat.constPowProg_length_le (k := k) reg12 reg11 reg13 (t i - 1)
      have hlogt : Nat.log2 (t i - 1) ≤ t i := (log2_le_self (t i - 1)).trans (Nat.sub_le _ _)
      have hmul : 2 * t i ≤ t i * (Nat.log2 (F.primes i) + 1) := by
        calc 2 * t i = t i * 2 := by ring
          _ ≤ t i * (Nat.log2 (F.primes i) + 1) := Nat.mul_le_mul_left (t i) (by omega)
      omega
  have hsum_eq :
      ((List.finRange k).map fun i ↦ 2 * (t i * (Nat.log2 (F.primes i) + 1)) + 11).sum =
        2 * (∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1)) + 11 * k := by
    rw [← List.sum_toFinset _ (List.nodup_finRange k), List.toFinset_finRange,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm k 11]
  simp only [memOptInitProg, List.length_append, List.length_cons, List.length_nil]
  have hf := hflat (List.finRange k); rw [hsum_eq] at hf; omega

lemma sum_log2_primes_le {k : ℕ} (F : Nat.FactoredModulus k) {t : Fin k → ℕ}
    (ht : ∀ i, 1 ≤ t i) :
    ∑ i : Fin k, (Nat.log2 (F.primes i) + 1) ≤
      ∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1) :=
  Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left _ (ht i)

/-- Explicit step-count bound for `memOptFastModExpProg` (Theorem 3.2):
$O(H_{\mathcal{T}}(m) \log(H_{\mathcal{T}}(m)) + \sum_{i=1}^k t_i \log p_i)$ elementary
instructions on `24` registers (for $t_i \ge 1$). -/
theorem memOptFastModExpProg_length_le {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i) (a n : ℕ) :
    (memOptFastModExpProg F t a n).length ≤
      98 * F.truncLen t * (Nat.log2 (F.truncLen t) + 1) +
        58 * (∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1)) +
        39 * k + 81 := by
  have hinit := initProg_length_le F t
  have hstep : ∀ i < F.truncLen t,
      (memOptBinomStepProg (k := k) (F.truncLen t) i).length ≤
        98 * (Nat.log2 (F.truncLen t) + 1) := by
    intro i hi
    have hc := Nat.loadNatConstProg_length_le (k := k) reg11 reg13 i
    have hg := Nat.boundedGcdProg_length_le (k := k) reg11 reg10 reg12 reg13 reg14 reg15 reg16
      reg17 reg18 reg19 (F.truncLen t)
    have hi_inv := Nat.boundedInvModProg_length_le (k := k) reg14 reg13 reg10 reg15 reg16 reg17
      reg18 reg19 reg20 reg21 reg22 reg23 reg11 (F.truncLen t)
    have hlog_i : Nat.log2 i ≤ Nat.log2 (F.truncLen t) := log2_mono (by omega)
    simp only [memOptBinomStepProg, List.length_append, List.length_cons, List.length_nil]
    omega
  have hloop :
      ((List.range (F.truncLen t)).flatMap (memOptBinomStepProg (k := k) (F.truncLen t))).length ≤
        98 * F.truncLen t * (Nat.log2 (F.truncLen t) + 1) := by
    have hgen : ∀ s ≤ F.truncLen t,
        ((List.range s).flatMap (memOptBinomStepProg (k := k) (F.truncLen t))).length ≤
          98 * s * (Nat.log2 (F.truncLen t) + 1) := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have h1 := ih (by omega); have h2 := hstep s (by omega)
        have hmul : 98 * (s + 1) * (Nat.log2 (F.truncLen t) + 1) =
            98 * s * (Nat.log2 (F.truncLen t) + 1) + 98 * (Nat.log2 (F.truncLen t) + 1) := by ring
        omega
    exact hgen (F.truncLen t) le_rfl
  have hpow1 := Nat.varModPowProg_length_le (k := k) reg11 reg2 reg4 reg1 reg12 reg13 reg14 reg15
    reg16 reg17 (Nat.log2 (F.subTotient t) + 1)
  have hpow2 := Nat.varModPowProg_length_le (k := k) reg11 reg2 reg6 reg1 reg12 reg13 reg14 reg15
    reg16 reg17 (Nat.log2 (F.subTotient t) + 1)
  have hBphi := log2_subTotient_add_one_le F t
  have hsum := sum_log2_primes_le F ht
  simp only [memOptFastModExpProg, memOptTailProg, memOptPreLoopProg, memOptPostLoopProg,
    List.length_append, List.length_cons, List.length_nil]
  omega

end Papers.arxiv_2401_10497

end
