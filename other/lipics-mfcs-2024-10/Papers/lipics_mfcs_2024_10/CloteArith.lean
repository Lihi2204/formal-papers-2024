module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and Juha
   Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential
   Equations", lipics-mfcs-2024-10, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.Algebras

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Assembly and Arithmetic Primitives in Clote's Algebras `A₀` and `TC₀`

This module proves that Clote's function algebras `A₀` and `TC₀` (`InCloteAlg m`) contain
`1`, `sg`, `cosg`, Boolean connectives, `÷ 2`, `α ∘ ℓ`, `2^ℓ(·) * ·`, length addition and
multiplication, length comparison, `α(ℓ(x) - ℓ(y))`, the Bit-Assembly Principle, bounded
quantification `< ℓ(W)`, `=`, `<`, `if`, carry-lookahead addition `+`, and borrow-lookahead
truncated subtraction `-`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Helper Combinators and Bit-Manipulation Lemmas -/

section CloteSimulations

variable {m : Bool}

theorem inCloteAlg_constOne (p : ℕ) : InCloteAlg m (fun (_ : Fin p → ℕ) ↦ 1) := by
  have heq : (fun (_ : Fin p → ℕ) ↦ 1) = fun v ↦ s1 ((fun (_ : Fin p → ℕ) ↦ 0) v) := by
    funext v; simp [s1]
  rw [heq]; exact inCloteAlg_of_un (op := s1) .s1 (.constZero p)

theorem inCloteAlg_of_s0 {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ s0 (a v)) := inCloteAlg_of_un (op := s0) .s0 ha

theorem inCloteAlg_of_s1 {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ s1 (a v)) := inCloteAlg_of_un (op := s1) .s1 ha

theorem inCloteAlg_of_binLen {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ binLen (a v)) := inCloteAlg_of_un (op := binLen) .binLen ha

theorem inCloteAlg_of_bitOf {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ bitOf (a v) (b v)) := inCloteAlg_of_bin (op := bitOf) .bitOf ha hb

theorem inCloteAlg_of_smash {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ smash (a v) (b v)) := inCloteAlg_of_bin (op := smash) .smash ha hb

theorem inCloteAlg_of_mul (hm : m = true) {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ a v * b v) := inCloteAlg_of_bin (op := (· * ·)) (.mul hm) ha hb

private theorem sum_two_pow_eq_alpha (n : ℕ) :
    ∑ u ∈ Finset.range n, 2 ^ u = alpha n := by
  induction n with
  | zero => simp [alpha]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, alpha, alpha, pow_succ']
    have := Nat.two_pow_pos n
    omega

private theorem alpha_div_two_pow_sub {u n : ℕ} (hu : u < n) :
    alpha n / 2 ^ (n - u) = alpha u := by
  rw [alpha, alpha]
  have hp1 := Nat.two_pow_pos (n - u)
  have hp2 : 2 ^ u * 2 ^ (n - u) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hdiv : 2 ^ n - 1 = 2 ^ (n - u) * (2 ^ u - 1) + (2 ^ (n - u) - 1) := by
    zify [Nat.one_le_two_pow, hp1]
    linarith [hp2]
  rw [hdiv, Nat.mul_add_div hp1, Nat.div_eq_of_lt (by omega), add_zero]

private theorem bitOf_alpha_eq_ite (n k : ℕ) :
    bitOf (alpha n) k = if k < n then 1 else 0 := by
  split_ifs with hk
  · have hsum : ∑ u ∈ Finset.range n, bitOf (alpha n) u * 2 ^ u = alpha n := by
      simpa [binLen_alpha] using sum_bitOf_mul_two_pow (alpha n)
    have hones : ∑ u ∈ Finset.range n, 1 * 2 ^ u = alpha n := by
      simpa only [one_mul] using sum_two_pow_eq_alpha n
    by_contra hne
    have hlt : bitOf (alpha n) k = 0 := by have := bitOf_le_one (alpha n) k; omega
    have hlt_sum : ∑ u ∈ Finset.range n, bitOf (alpha n) u * 2 ^ u <
        ∑ u ∈ Finset.range n, 1 * 2 ^ u := by
      refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨k, Finset.mem_range.mpr hk, ?_⟩
      · have := bitOf_le_one (alpha n) u
        nlinarith [Nat.two_pow_pos u]
      · rw [hlt, zero_mul, one_mul]
        exact Nat.two_pow_pos k
    omega
  · apply bitOf_eq_zero_of_ge
    rw [binLen_alpha]
    omega

private theorem sum_bitOf_mul_two_pow_of_le {n x : ℕ} (hle : binLen x ≤ n) :
    ∑ j ∈ Finset.range n, bitOf x j * 2 ^ j = x := by
  have hsplit : Finset.range n = Finset.range (binLen x) ∪ Finset.Ico (binLen x) n := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
    rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega)]
  rw [sum_bitOf_mul_two_pow]
  have hz : ∑ j ∈ Finset.Ico (binLen x) n, bitOf x j * 2 ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [bitOf_eq_zero_of_ge hj.1, zero_mul]
  rw [hz, add_zero]

/-! ### Sign, Boolean Connectives, Shifts, and Length Comparisons -/

theorem inCloteAlg_sgNat : InCloteAlg m (fun v : Fin 1 → ℕ ↦ sgNat (v 0)) := by
  have heq : (fun v : Fin 1 → ℕ ↦ sgNat (v 0)) = fun v ↦ bitOf 1 (bitOf (smash (v 0) 1) 0) := by
    funext v
    cases hv : v 0 with
    | zero =>
      simp only [smash, binLen_zero, zero_mul, pow_zero, sgNat, lt_self_iff_false, ite_false]
      have h10 : bitOf 1 0 = 1 := by rw [bitOf_eq_div_mod]; simp
      have h11 : bitOf 1 1 = 0 := by rw [bitOf_eq_div_mod]; simp
      rw [h10, h11]
    | succ k =>
      have hpos : 0 < binLen (k + 1) := binLen_pos_iff.mpr (Nat.succ_pos k)
      have hsm : smash (k + 1) 1 = 2 ^ binLen (k + 1) := by simp [smash]
      have hb0 : bitOf (2 ^ binLen (k + 1)) 0 = 0 := by
        rw [bitOf_eq_div_mod, pow_zero, Nat.div_one]
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [ht, pow_succ']
        omega
      have h10 : bitOf 1 0 = 1 := by rw [bitOf_eq_div_mod]; simp
      simp [hsm, hb0, h10, sgNat]
  rw [heq]
  exact inCloteAlg_of_bitOf (inCloteAlg_constOne 1)
    (inCloteAlg_of_bitOf (inCloteAlg_of_smash (.proj 1 0) (inCloteAlg_constOne 1))
      (.constZero 1))

theorem inCloteAlg_of_sg {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ sgNat (a v)) :=
  inCloteAlg_of_un (op := sgNat) inCloteAlg_sgNat ha

theorem inCloteAlg_cosgNat : InCloteAlg m (fun v : Fin 1 → ℕ ↦ cosgNat (v 0)) := by
  have heq : (fun v : Fin 1 → ℕ ↦ cosgNat (v 0)) = fun v ↦ bitOf (smash (v 0) 1) 0 := by
    funext v
    cases hv : v 0 with
    | zero =>
      simp only [smash, binLen_zero, zero_mul, pow_zero, cosgNat, sgNat,
        lt_self_iff_false, ite_false, Nat.sub_zero]
      rw [bitOf_eq_div_mod]; simp
    | succ k =>
      have hpos : 0 < binLen (k + 1) := binLen_pos_iff.mpr (Nat.succ_pos k)
      have hsm : smash (k + 1) 1 = 2 ^ binLen (k + 1) := by simp [smash]
      have hb0 : bitOf (2 ^ binLen (k + 1)) 0 = 0 := by
        rw [bitOf_eq_div_mod, pow_zero, Nat.div_one]
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [ht, pow_succ']
        omega
      simp [hsm, hb0, cosgNat, sgNat]
  rw [heq]
  exact inCloteAlg_of_bitOf (inCloteAlg_of_smash (.proj 1 0) (inCloteAlg_constOne 1))
    (.constZero 1)

theorem inCloteAlg_of_cosg {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ cosgNat (a v)) :=
  inCloteAlg_of_un (op := cosgNat) inCloteAlg_cosgNat ha

theorem inCloteAlg_and01 :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∧ sgNat (v 1) = 1 then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∧ sgNat (v 1) = 1 then 1 else 0) =
      fun v ↦ bitOf (sgNat (v 0)) (cosgNat (v 1)) := by
    funext v
    by_cases h0 : 0 < v 0 <;> by_cases h1 : 0 < v 1 <;>
      simp [sgNat, cosgNat, h0, h1, bitOf_eq_div_mod]
  rw [heq]
  exact inCloteAlg_of_bitOf (inCloteAlg_of_sg (.proj 2 0)) (inCloteAlg_of_cosg (.proj 2 1))

theorem inCloteAlg_of_and01 {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if sgNat (a v) = 1 ∧ sgNat (b v) = 1 then 1 else 0) :=
  inCloteAlg_of_bin (op := fun x y ↦ if sgNat x = 1 ∧ sgNat y = 1 then 1 else 0)
    inCloteAlg_and01 ha hb

theorem inCloteAlg_or01 :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∨ sgNat (v 1) = 1 then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∨ sgNat (v 1) = 1 then 1 else 0) =
      fun v ↦ cosgNat (if sgNat (cosgNat (v 0)) = 1 ∧ sgNat (cosgNat (v 1)) = 1 then 1 else 0) := by
    funext v
    by_cases h0 : 0 < v 0 <;> by_cases h1 : 0 < v 1 <;>
      simp [sgNat, cosgNat, h0, h1]
  rw [heq]
  exact inCloteAlg_of_cosg
    (inCloteAlg_of_and01 (inCloteAlg_of_cosg (.proj 2 0)) (inCloteAlg_of_cosg (.proj 2 1)))

theorem inCloteAlg_of_or01 {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if sgNat (a v) = 1 ∨ sgNat (b v) = 1 then 1 else 0) :=
  inCloteAlg_of_bin (op := fun x y ↦ if sgNat x = 1 ∨ sgNat y = 1 then 1 else 0)
    inCloteAlg_or01 ha hb

theorem inCloteAlg_xor01 :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) ≠ sgNat (v 1) then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) ≠ sgNat (v 1) then 1 else 0) = fun v ↦
      if sgNat (if sgNat (v 0) = 1 ∧ sgNat (cosgNat (v 1)) = 1 then 1 else 0) = 1 ∨
         sgNat (if sgNat (cosgNat (v 0)) = 1 ∧ sgNat (v 1) = 1 then 1 else 0) = 1
      then 1 else 0 := by
    funext v
    by_cases h0 : 0 < v 0 <;> by_cases h1 : 0 < v 1 <;>
      simp [sgNat, cosgNat, h0, h1]
  rw [heq]
  exact inCloteAlg_of_or01
    (inCloteAlg_of_and01 (.proj 2 0) (inCloteAlg_of_cosg (.proj 2 1)))
    (inCloteAlg_of_and01 (inCloteAlg_of_cosg (.proj 2 0)) (.proj 2 1))

theorem inCloteAlg_of_xor01 {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if sgNat (a v) ≠ sgNat (b v) then 1 else 0) :=
  inCloteAlg_of_bin (op := fun x y ↦ if sgNat x ≠ sgNat y then 1 else 0)
    inCloteAlg_xor01 ha hb

theorem inCloteAlg_div2 : InCloteAlg m (fun v : Fin 1 → ℕ ↦ div2 (v 0)) := by
  have heq : (fun v : Fin 1 → ℕ ↦ div2 (v 0)) =
      crn (fun (_ : Fin 0 → ℕ) ↦ 0)
        (fun v : Fin 1 → ℕ ↦ bitOf (v 0) 0)
        (fun v : Fin 1 → ℕ ↦ bitOf (v 0) 0) := by
    funext v
    rw [← Fin.cons_self_tail v]
    generalize v 0 = x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      cases x with
      | zero => simp [crn_zero, div2]
      | succ x =>
        rcases Nat.even_or_odd' (x + 1) with ⟨q, hq | hq⟩
        · have hq0 : q ≠ 0 := by omega
          have hqlt : q < x + 1 := by omega
          rw [hq]
          change _ = crn _ _ _ (Fin.cons (s0 q) _)
          rw [crn_s0 _ _ _ hq0 _, ← ih q hqlt]
          simp only [Fin.cons_zero, div2, bitOf_eq_div_mod, pow_zero, Nat.div_one]
          omega
        · have hqlt : q < x + 1 := by omega
          rw [hq]
          change _ = crn _ _ _ (Fin.cons (s1 q) _)
          rw [crn_s1 _ _ _ q _, ← ih q hqlt]
          simp only [Fin.cons_zero, div2, bitOf_eq_div_mod, pow_zero, Nat.div_one]
          omega
  rw [heq]
  refine .crn (.constZero 0)
    (inCloteAlg_of_bitOf (.proj 1 0) (.constZero 1))
    (inCloteAlg_of_bitOf (.proj 1 0) (.constZero 1))
    (fun _ ↦ bitOf_le_one _ _) (fun _ ↦ bitOf_le_one _ _)

theorem inCloteAlg_of_div2 {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ div2 (a v)) :=
  inCloteAlg_of_un (op := div2) inCloteAlg_div2 ha

theorem inCloteAlg_ones : InCloteAlg m (fun v : Fin 1 → ℕ ↦ alpha (binLen (v 0))) := by
  have heq : (fun v : Fin 1 → ℕ ↦ alpha (binLen (v 0))) =
      crn (fun (_ : Fin 0 → ℕ) ↦ 0) (fun (_ : Fin 1 → ℕ) ↦ 1) (fun (_ : Fin 1 → ℕ) ↦ 1) := by
    funext v
    rw [← Fin.cons_self_tail v]
    generalize v 0 = x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      cases x with
      | zero => simp [crn_zero, alpha]
      | succ x =>
        rcases Nat.even_or_odd' (x + 1) with ⟨q, hq | hq⟩
        · have hq0 : q ≠ 0 := by omega
          have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
          have hqlt : q < x + 1 := by omega
          rw [hq]
          change _ = crn _ _ _ (Fin.cons (s0 q) _)
          rw [crn_s0 _ _ _ hq0 _, ← ih q hqlt]
          simp only [Fin.cons_zero]
          rw [binLen_s0_of_pos hqpos, alpha, alpha, pow_succ']
          have := Nat.two_pow_pos (binLen q)
          omega
        · have hqlt : q < x + 1 := by omega
          rw [hq]
          change _ = crn _ _ _ (Fin.cons (s1 q) _)
          rw [crn_s1 _ _ _ q _, ← ih q hqlt]
          simp only [Fin.cons_zero]
          rw [binLen_s1, alpha, alpha, pow_succ']
          have := Nat.two_pow_pos (binLen q)
          omega
  rw [heq]
  exact .crn (.constZero 0) (inCloteAlg_constOne 1) (inCloteAlg_constOne 1)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

theorem inCloteAlg_of_ones {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ alpha (binLen (a v))) :=
  inCloteAlg_of_un (op := fun x ↦ alpha (binLen x)) inCloteAlg_ones ha

theorem inCloteAlg_lshift :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ 2 ^ binLen (v 0) * v 1) := by
  have heq : (fun v : Fin 2 → ℕ ↦ 2 ^ binLen (v 0) * v 1) =
      crn (fun v : Fin 1 → ℕ ↦ v 0) (fun (_ : Fin 2 → ℕ) ↦ 0) (fun (_ : Fin 2 → ℕ) ↦ 0) := by
    funext v
    rw [← Fin.cons_self_tail v]
    have htail : Fin.tail v = Fin.cons (v 1) finZeroElim := by
      funext i; fin_cases i; rfl
    rw [htail]
    generalize v 0 = t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero =>
        simp only [Fin.cons_zero, binLen_zero, pow_zero, one_mul, crn_zero]
        rfl
      | succ t =>
        rcases Nat.even_or_odd' (t + 1) with ⟨q, hq | hq⟩
        · have hq0 : q ≠ 0 := by omega
          have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
          have hqlt : q < t + 1 := by omega
          rw [hq]
          change _ = crn _ _ _ (Fin.cons (s0 q) _)
          rw [crn_s0 _ _ _ hq0 _]
          have ihq := ih q hqlt
          simp only [Fin.cons_zero, Fin.cons_one] at ihq ⊢
          rw [← ihq, binLen_s0_of_pos hqpos, pow_succ']
          ring
        · have hqlt : q < t + 1 := by omega
          rw [hq]
          change _ = crn _ _ _ (Fin.cons (s1 q) _)
          rw [crn_s1 _ _ _ q _]
          have ihq := ih q hqlt
          simp only [Fin.cons_zero, Fin.cons_one] at ihq ⊢
          rw [← ihq, binLen_s1, pow_succ']
          ring
  rw [heq]
  exact .crn (.proj 1 0) (.constZero 2) (.constZero 2)
    (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)

theorem inCloteAlg_of_lshift {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ 2 ^ binLen (a v) * b v) :=
  inCloteAlg_of_bin (op := fun x y ↦ 2 ^ binLen x * y) inCloteAlg_lshift ha hb

theorem inCloteAlg_twoPowLen : InCloteAlg m (fun v : Fin 1 → ℕ ↦ 2 ^ binLen (v 0)) := by
  have heq : (fun v : Fin 1 → ℕ ↦ 2 ^ binLen (v 0)) = fun v ↦ smash (v 0) 1 := by
    funext v; simp [smash]
  rw [heq]
  exact inCloteAlg_of_smash (.proj 1 0) (inCloteAlg_constOne 1)

theorem inCloteAlg_of_twoPowLen {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ 2 ^ binLen (a v)) :=
  inCloteAlg_of_un (op := fun x ↦ 2 ^ binLen x) inCloteAlg_twoPowLen ha

theorem inCloteAlg_lenAdd : InCloteAlg m (fun v : Fin 2 → ℕ ↦ binLen (v 0) + binLen (v 1)) := by
  have heq : (fun v : Fin 2 → ℕ ↦ binLen (v 0) + binLen (v 1)) =
      fun v ↦ binLen (div2 (2 ^ binLen (v 1) * s1 (alpha (binLen (v 0))))) := by
    funext v
    have hs1 : s1 (alpha (binLen (v 0))) = alpha (binLen (v 0) + 1) := by
      simp [s1, alpha, pow_succ']; have := Nat.two_pow_pos (binLen (v 0)); omega
    have hpos : 0 < s1 (alpha (binLen (v 0))) := by simp [s1]
    rw [div2, mul_comm, binLen_div_two, binLen_mul_two_pow_of_pos hpos, hs1, binLen_alpha]
    omega
  rw [heq]
  exact inCloteAlg_of_binLen
    (inCloteAlg_of_div2
      (inCloteAlg_of_lshift (.proj 2 1)
        (inCloteAlg_of_s1 (inCloteAlg_of_ones (.proj 2 0)))))

theorem inCloteAlg_of_lenAdd {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ binLen (a v) + binLen (b v)) :=
  inCloteAlg_of_bin (op := fun x y ↦ binLen x + binLen y) inCloteAlg_lenAdd ha hb

theorem inCloteAlg_lenMul : InCloteAlg m (fun v : Fin 2 → ℕ ↦ binLen (v 0) * binLen (v 1)) := by
  have heq : (fun v : Fin 2 → ℕ ↦ binLen (v 0) * binLen (v 1)) =
      fun v ↦ binLen (div2 (smash (v 0) (v 1))) := by
    funext v
    simp [div2, smash, binLen_div_two]
  rw [heq]
  exact inCloteAlg_of_binLen (inCloteAlg_of_div2 .smash)

theorem inCloteAlg_of_lenMul {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ binLen (a v) * binLen (b v)) :=
  inCloteAlg_of_bin (op := fun x y ↦ binLen x * binLen y) inCloteAlg_lenMul ha hb

theorem inCloteAlg_leLen :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if binLen (v 0) ≤ binLen (v 1) then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if binLen (v 0) ≤ binLen (v 1) then 1 else 0) =
      fun v ↦ bitOf (s1 (alpha (binLen (v 1)))) (binLen (v 0)) := by
    funext v
    have hs1 : s1 (alpha (binLen (v 1))) = alpha (binLen (v 1) + 1) := by
      simp [s1, alpha, pow_succ']; have := Nat.two_pow_pos (binLen (v 1)); omega
    rw [hs1, bitOf_alpha_eq_ite]
    split_ifs <;> omega
  rw [heq]
  exact inCloteAlg_of_bitOf
    (inCloteAlg_of_s1 (inCloteAlg_of_ones (.proj 2 1)))
    (inCloteAlg_of_binLen (.proj 2 0))

theorem inCloteAlg_of_leLen {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if binLen (a v) ≤ binLen (b v) then 1 else 0) :=
  inCloteAlg_of_bin (op := fun x y ↦ if binLen x ≤ binLen y then 1 else 0)
    inCloteAlg_leLen ha hb

theorem inCloteAlg_ltLen :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if binLen (v 0) < binLen (v 1) then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if binLen (v 0) < binLen (v 1) then 1 else 0) =
      fun v ↦ cosgNat (if binLen (v 1) ≤ binLen (v 0) then 1 else 0) := by
    funext v
    split_ifs <;> simp [cosgNat, sgNat] <;> omega
  rw [heq]
  exact inCloteAlg_of_cosg (inCloteAlg_of_leLen (.proj 2 1) (.proj 2 0))

theorem inCloteAlg_of_ltLen {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if binLen (a v) < binLen (b v) then 1 else 0) :=
  inCloteAlg_of_bin (op := fun x y ↦ if binLen x < binLen y then 1 else 0)
    inCloteAlg_ltLen ha hb

theorem inCloteAlg_eqLen :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if binLen (v 0) = binLen (v 1) then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if binLen (v 0) = binLen (v 1) then 1 else 0) =
      fun v ↦
        if sgNat (if binLen (v 0) ≤ binLen (v 1) then 1 else 0) = 1 ∧
           sgNat (if binLen (v 1) ≤ binLen (v 0) then 1 else 0) = 1
        then 1 else 0 := by
    funext v
    split_ifs <;> simp [sgNat] at * <;> omega
  rw [heq]
  exact inCloteAlg_of_and01 inCloteAlg_leLen (inCloteAlg_of_leLen (.proj 2 1) (.proj 2 0))

theorem inCloteAlg_alphaLenSub :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ alpha (binLen (v 0) - binLen (v 1))) := by
  let subBit : (Fin 2 → ℕ) → ℕ :=
    fun v ↦ cosgNat (bitOf (alpha (binLen (v 1))) (binLen (v 0)))
  have hsubBit : InCloteAlg m subBit :=
    inCloteAlg_of_cosg (inCloteAlg_of_bitOf (inCloteAlg_of_ones (.proj 2 1))
      (inCloteAlg_of_binLen (.proj 2 0)))
  have hcrn := InCloteAlg.crn (.constZero 1) hsubBit hsubBit
    (fun _ ↦ cosgNat_le_one _) (fun _ ↦ cosgNat_le_one _)
  have hval : ∀ z q, crn (fun _ ↦ 0) subBit subBit
      (Fin.cons (alpha (binLen z)) (Fin.cons q finZeroElim)) = alpha (binLen z - binLen q) := by
    intro z q
    rw [crn_eq_sum_prefix, binLen_alpha, mul_zero, zero_add]
    have hsum : ∀ u ∈ Finset.range (binLen z),
        2 ^ (binLen z - 1 - u) *
          (if bitOf (alpha (binLen z)) (binLen z - 1 - u) = 0
           then subBit (Fin.cons (alpha (binLen z) / 2 ^ (binLen z - u)) (Fin.cons q finZeroElim))
           else subBit (Fin.cons (alpha (binLen z) / 2 ^ (binLen z - u))
             (Fin.cons q finZeroElim))) =
        2 ^ (binLen z - 1 - u) * (if binLen q ≤ u then 1 else 0) := by
      intro u hu
      have hum : u < binLen z := Finset.mem_range.mp hu
      have hdiv_len : binLen (alpha (binLen z) / 2 ^ (binLen z - u)) = u := by
        rw [alpha_div_two_pow_sub hum, binLen_alpha]
      dsimp only [subBit]
      simp only [Fin.cons_zero, Fin.cons_one, ite_self, hdiv_len, bitOf_alpha_eq_ite]
      split_ifs <;> simp [cosgNat, sgNat] <;> omega
    rw [Finset.sum_congr rfl hsum]
    by_cases hle : binLen q ≤ binLen z
    · have hpart : ∑ u ∈ Finset.range (binLen z),
          2 ^ (binLen z - 1 - u) * (if binLen q ≤ u then 1 else 0) =
          ∑ k ∈ Finset.range (binLen z - binLen q), 2 ^ k := by
        have hite_mul : ∀ u, 2 ^ (binLen z - 1 - u) * (if binLen q ≤ u then 1 else 0) =
            if binLen q ≤ u then 2 ^ (binLen z - 1 - u) else 0 := fun u ↦ by
          split_ifs <;> simp
        simp_rw [hite_mul]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (binLen z)).filter (fun u ↦ binLen q ≤ u) =
            Finset.Ico (binLen q) (binLen z) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hfilt]
        refine Finset.sum_bij (fun u _ ↦ binLen z - 1 - u) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_Ico] at hu; rw [Finset.mem_range]; omega
        · intro u₁ hu₁ u₂ hu₂ heq; rw [Finset.mem_Ico] at hu₁ hu₂; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨binLen z - 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro u _; simp
      rw [hpart, sum_two_pow_eq_alpha]
    · have hsub : binLen z - binLen q = 0 := by omega
      rw [hsub, alpha, pow_zero, Nat.sub_self]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hum : u < binLen z := Finset.mem_range.mp hu
      have hnot : ¬(binLen q ≤ u) := by omega
      simp [hnot]
  have heq : (fun v : Fin 2 → ℕ ↦ alpha (binLen (v 0) - binLen (v 1))) =
      fun v ↦ crn (fun _ ↦ 0) subBit subBit
        (Fin.cons (alpha (binLen (v 0))) (Fin.cons (v 1) finZeroElim)) := by
    funext v; exact (hval (v 0) (v 1)).symm
  rw [heq]
  let gs : Fin 2 → (Fin 2 → ℕ) → ℕ :=
    Fin.cons (fun v ↦ alpha (binLen (v 0))) (fun _ v ↦ v 1)
  have hgs : ∀ i, InCloteAlg m (gs i) :=
    Fin.cases (inCloteAlg_of_ones (.proj 2 0)) (fun _ ↦ .proj 2 1)
  have hc := InCloteAlg.comp (gs := gs) hcrn hgs
  convert hc using 1
  funext v; congr 1; funext i
  fin_cases i <;> rfl

theorem inCloteAlg_of_alphaLenSub {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ alpha (binLen (a v) - binLen (b v))) :=
  inCloteAlg_of_bin (op := fun x y ↦ alpha (binLen x - binLen y))
    inCloteAlg_alphaLenSub ha hb

/-! ### Bit-Assembly Principle and Bounded Quantification -/

/-- **Bit-Assembly Principle in `A₀`/`TC₀`**: given a bound function `W : (Fin p → ℕ) → ℕ` and
a `{0, 1}`-valued predicate `(q, y) ↦ P (binLen q) y` in `InCloteAlg m`, the integer
`∑ j < binLen (W y), P j y * 2^j` is in `InCloteAlg m`. -/
theorem inCloteAlg_bitAssemble {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (P : ℕ → (Fin p → ℕ) → ℕ) (hW : InCloteAlg m W)
    (hP : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ P (binLen (v 0)) (Fin.tail v)))
    (hP_le : ∀ j y, P j y ≤ 1) :
    InCloteAlg m (fun y ↦ ∑ j ∈ Finset.range (binLen (W y)), P j y * 2 ^ j) := by
  let hStep : (Fin (p + 2) → ℕ) → ℕ := fun v ↦
    P (binLen (alpha (binLen (v 1) - binLen (s1 (v 0))))) (Fin.tail (Fin.tail v))
  have hhStep : InCloteAlg m hStep := by
    have hr : InCloteAlg m (fun v : Fin (p + 2) → ℕ ↦
        alpha (binLen (v 1) - binLen (s1 (v 0)))) :=
      inCloteAlg_of_alphaLenSub (.proj (p + 2) 1) (inCloteAlg_of_s1 (.proj (p + 2) 0))
    let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
      Fin.cons (fun v ↦ alpha (binLen (v 1) - binLen (s1 (v 0))))
        (fun i v ↦ v i.succ.succ)
    have hgs : ∀ i, InCloteAlg m (gs i) :=
      Fin.cases hr (fun i ↦ .proj (p + 2) i.succ.succ)
    have heq_s : hStep = fun v ↦ P (binLen (gs 0 v)) (Fin.tail fun i ↦ gs i v) := rfl
    rw [heq_s]
    exact InCloteAlg.comp (gs := gs) hP hgs
  have hcrn := InCloteAlg.crn (.constZero (p + 1)) hhStep hhStep
    (fun _ ↦ hP_le _ _) (fun _ ↦ hP_le _ _)
  have hval : ∀ y : Fin p → ℕ,
      crn (fun _ ↦ 0) hStep hStep
        (Fin.cons (alpha (binLen (W y))) (Fin.cons (W y) y)) =
      ∑ j ∈ Finset.range (binLen (W y)), P j y * 2 ^ j := by
    intro y
    rw [crn_eq_sum_prefix, binLen_alpha, mul_zero, zero_add]
    have hterm : ∀ u ∈ Finset.range (binLen (W y)),
        2 ^ (binLen (W y) - 1 - u) *
          (if bitOf (alpha (binLen (W y))) (binLen (W y) - 1 - u) = 0
           then hStep (Fin.cons (alpha (binLen (W y)) / 2 ^ (binLen (W y) - u))
             (Fin.cons (W y) y))
           else hStep (Fin.cons (alpha (binLen (W y)) / 2 ^ (binLen (W y) - u))
             (Fin.cons (W y) y))) =
        2 ^ (binLen (W y) - 1 - u) * P (binLen (W y) - 1 - u) y := by
      intro u hu
      have hum : u < binLen (W y) := Finset.mem_range.mp hu
      have hdiv_len : binLen (alpha (binLen (W y)) / 2 ^ (binLen (W y) - u)) = u := by
        rw [alpha_div_two_pow_sub hum, binLen_alpha]
      dsimp only [hStep, s1]
      simp only [ite_self, Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
      have hk : binLen (alpha (binLen (W y) -
          binLen (2 * (alpha (binLen (W y)) / 2 ^ (binLen (W y) - u)) + 1))) =
          binLen (W y) - 1 - u := by
        rw [binLen_s1, hdiv_len, binLen_alpha]; omega
      rw [hk]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun u _ ↦ binLen (W y) - 1 - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_range] at hu ⊢; omega
    · intro u₁ hu₁ u₂ hu₂ heq; rw [Finset.mem_range] at hu₁ hu₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨binLen (W y) - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro u _; ring
  have heq : (fun y : Fin p → ℕ ↦ ∑ j ∈ Finset.range (binLen (W y)), P j y * 2 ^ j) =
      fun y ↦ crn (fun _ ↦ 0) hStep hStep
        (Fin.cons (alpha (binLen (W y))) (Fin.cons (W y) y)) := by
    funext y; exact (hval y).symm
  rw [heq]
  let gs : Fin (p + 2) → (Fin p → ℕ) → ℕ :=
    Fin.cons (fun y ↦ alpha (binLen (W y))) (Fin.cons W (fun i y ↦ y i))
  have hgs : ∀ i, InCloteAlg m (gs i) :=
    Fin.cases (inCloteAlg_of_ones hW) (Fin.cases hW (fun i ↦ .proj p i))
  have hc := InCloteAlg.comp (gs := gs) hcrn hgs
  convert hc using 1
  funext y; congr 1; funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ k => rfl

/-- Bounded existential quantification `< binLen (W y)` in `InCloteAlg m`. -/
theorem inCloteAlg_exists_lt_binLen {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (P : ℕ → (Fin p → ℕ) → ℕ) (hW : InCloteAlg m W)
    (hP : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ P (binLen (v 0)) (Fin.tail v)))
    (hP_le : ∀ j y, P j y ≤ 1) :
    InCloteAlg m (fun y ↦ if ∃ j < binLen (W y), sgNat (P j y) = 1 then 1 else 0) := by
  have heq : (fun y : Fin p → ℕ ↦ if ∃ j < binLen (W y), sgNat (P j y) = 1 then 1 else 0) =
      fun y ↦ sgNat (∑ j ∈ Finset.range (binLen (W y)), P j y * 2 ^ j) := by
    funext y
    by_cases hex : ∃ j < binLen (W y), sgNat (P j y) = 1
    · have ⟨j, hj, hPj⟩ := hex
      simp only [hex, ite_true]
      symm
      rw [sgNat_eq_one_iff]
      have hPj1 : P j y = 1 := by have := hP_le j y; rw [sgNat_eq_one_iff] at hPj; omega
      have hle := Finset.single_le_sum (f := fun k ↦ P k y * 2 ^ k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj)
      have hpos : 0 < P j y * 2 ^ j := by rw [hPj1, one_mul]; exact Nat.two_pow_pos j
      omega
    · simp only [hex, ite_false]
      symm
      rw [sgNat_eq_zero_iff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j < binLen (W y) := Finset.mem_range.mp hj
      have hnot : sgNat (P j y) ≠ 1 := fun h ↦ hex ⟨j, hj', h⟩
      have hP0 : P j y = 0 := by rw [ne_eq, sgNat_eq_one_iff] at hnot; omega
      simp [hP0]
  rw [heq]
  exact inCloteAlg_of_sg (inCloteAlg_bitAssemble W P hW hP hP_le)

/-- Bounded universal quantification `< binLen (W y)` in `InCloteAlg m`. -/
theorem inCloteAlg_forall_lt_binLen {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (P : ℕ → (Fin p → ℕ) → ℕ) (hW : InCloteAlg m W)
    (hP : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ P (binLen (v 0)) (Fin.tail v)))
    (_hP_le : ∀ j y, P j y ≤ 1) :
    InCloteAlg m (fun y ↦ if ∀ j < binLen (W y), sgNat (P j y) = 1 then 1 else 0) := by
  have heq : (fun y : Fin p → ℕ ↦ if ∀ j < binLen (W y), sgNat (P j y) = 1 then 1 else 0) =
      fun y ↦ cosgNat (if ∃ j < binLen (W y), sgNat (cosgNat (P j y)) = 1 then 1 else 0) := by
    funext y
    by_cases hall : ∀ j < binLen (W y), sgNat (P j y) = 1
    · have hne : ¬∃ j < binLen (W y), sgNat (cosgNat (P j y)) = 1 := by
        rintro ⟨j, hj, hcj⟩
        have := hall j hj
        rw [sgNat_eq_one_iff] at this hcj
        simp only [cosgNat, sgNat] at hcj
        split_ifs at hcj; omega
      have hl : (if ∀ j < binLen (W y), sgNat (P j y) = 1 then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hall h
      have hr : (if ∃ j < binLen (W y), sgNat (cosgNat (P j y)) = 1 then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [hl, hr]; rfl
    · have hex : ∃ j < binLen (W y), sgNat (cosgNat (P j y)) = 1 := by
        push Not at hall
        rcases hall with ⟨j, hj, hnj⟩
        refine ⟨j, hj, ?_⟩
        rw [ne_eq, sgNat_eq_one_iff] at hnj
        rw [sgNat_eq_one_iff]
        simp only [cosgNat, sgNat]
        split_ifs; omega
      have hl : (if ∀ j < binLen (W y), sgNat (P j y) = 1 then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hall
      have hr : (if ∃ j < binLen (W y), sgNat (cosgNat (P j y)) = 1 then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hex h
      rw [hl, hr]; rfl
  rw [heq]
  exact inCloteAlg_of_cosg
    (inCloteAlg_exists_lt_binLen W (fun j y ↦ cosgNat (P j y)) hW
      (inCloteAlg_of_cosg hP) (fun _ _ ↦ cosgNat_le_one _))

/-! ### Equality, Order, Conditional, Addition, and Subtraction in `A₀` -/

theorem inCloteAlg_eqNat :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if v 0 = v 1 then 1 else 0) := by
  let P : ℕ → (Fin 2 → ℕ) → ℕ := fun j v ↦
    if sgNat (bitOf (v 0) j) ≠ sgNat (bitOf (v 1) j) then 1 else 0
  have hP : InCloteAlg m (fun v : Fin 3 → ℕ ↦ P (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_of_xor01
      (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0)))
      (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0)))
  have hdiff := inCloteAlg_exists_lt_binLen (fun v : Fin 2 → ℕ ↦ v 0) P
    (.proj 2 0) hP (fun _ _ ↦ by dsimp [P]; split_ifs <;> omega)
  have heq : (fun v : Fin 2 → ℕ ↦ if v 0 = v 1 then 1 else 0) = fun v : Fin 2 → ℕ ↦
      if sgNat (if binLen (v 0) = binLen (v 1) then 1 else 0) = 1 ∧
         sgNat (cosgNat (if ∃ j < binLen (v 0), sgNat (P j v) = 1 then 1 else 0)) = 1
      then 1 else 0 := by
    funext v
    by_cases he : v 0 = v 1
    · have hno : ¬∃ j < binLen (v 0), sgNat (P j v) = 1 := by
        rintro ⟨j, _, hj⟩
        dsimp only [P] at hj
        split_ifs at hj with hne
        · rw [he] at hne; exact hne rfl
        · simp at hj
      have hl : binLen (v 0) = binLen (v 1) := congrArg binLen he
      have hsub : (if ∃ j < binLen (v 0), sgNat (P j v) = 1 then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hno
      simp only [eq_true he, ite_true]
      symm
      rw [ite_eq_left_iff]
      intro hnot
      exfalso; apply hnot
      rw [hsub]
      simp [hl, cosgNat, sgNat]
    · by_cases hl : binLen (v 0) = binLen (v 1)
      · have hex : ∃ j < binLen (v 0), sgNat (P j v) = 1 := by
          by_contra hnone
          push Not at hnone
          apply he
          rw [← sum_bitOf_mul_two_pow (v 0), ← sum_bitOf_mul_two_pow (v 1), hl]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j < binLen (v 0) := by rw [hl]; exact Finset.mem_range.mp hj
          have hnj := hnone j hj'
          dsimp only [P] at hnj
          split_ifs at hnj with hne
          · simp [sgNat] at hnj
          · push Not at hne
            have h0 := bitOf_le_one (v 0) j; have h1 := bitOf_le_one (v 1) j
            have : bitOf (v 0) j = bitOf (v 1) j := by
              interval_cases bitOf (v 0) j <;> interval_cases bitOf (v 1) j <;> simp_all [sgNat]
            rw [this]
        have hsub : (if ∃ j < binLen (v 0), sgNat (P j v) = 1 then 1 else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hex h
        simp only [eq_false he, ite_false]
        symm
        rw [ite_eq_right_iff]
        intro hbad
        rw [hsub] at hbad
        simp [cosgNat, sgNat] at hbad
      · simp [he, hl, sgNat]
  rw [heq]
  exact inCloteAlg_of_and01 inCloteAlg_eqLen (inCloteAlg_of_cosg hdiff)

theorem inCloteAlg_of_eqNat {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if a v = b v then 1 else 0) :=
  inCloteAlg_of_bin (op := fun x y ↦ if x = y then 1 else 0) inCloteAlg_eqNat ha hb

theorem inCloteAlg_ltNat :
    InCloteAlg m (fun v : Fin 2 → ℕ ↦ if v 0 < v 1 then 1 else 0) := by
  let eqBit : ℕ → (Fin 2 → ℕ) → ℕ := fun k v ↦
    cosgNat (if sgNat (bitOf (v 0) k) ≠ sgNat (bitOf (v 1) k) then 1 else 0)
  let upperEq : ℕ → (Fin 2 → ℕ) → ℕ := fun j v ↦
    if ∀ k < binLen (v 1),
      sgNat (if sgNat (if j < k then 1 else 0) = 1 then eqBit k v else 1) = 1
    then 1 else 0
  let ltSameLen : (Fin 2 → ℕ) → ℕ := fun v ↦
    if ∃ j < binLen (v 1),
      sgNat (if sgNat (cosgNat (bitOf (v 0) j)) = 1 ∧ sgNat (bitOf (v 1) j) = 1
        then upperEq j v else 0) = 1
    then 1 else 0
  have heqBit : InCloteAlg m (fun v : Fin 3 → ℕ ↦ eqBit (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_of_cosg
      (inCloteAlg_of_xor01
        (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0)))
        (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0))))
  have hupperEq : InCloteAlg m (fun v : Fin 3 → ℕ ↦ upperEq (binLen (v 0)) (Fin.tail v)) := by
    let Q : ℕ → (Fin 3 → ℕ) → ℕ := fun k v ↦
      if binLen (v 0) < k then eqBit k (Fin.tail v) else 1
    have hQ : InCloteAlg m (fun v : Fin 4 → ℕ ↦ Q (binLen (v 0)) (Fin.tail v)) := by
      have hc : InCloteAlg m (fun v : Fin 4 → ℕ ↦ if binLen (v 1) < binLen (v 0) then 1 else 0) :=
        inCloteAlg_of_ltLen (.proj 4 1) (.proj 4 0)
      have ha : InCloteAlg m (fun v : Fin 4 → ℕ ↦
          eqBit (binLen (v 0)) (Fin.tail (Fin.tail v))) := by
        let gs : Fin 3 → (Fin 4 → ℕ) → ℕ :=
          Fin.cons (fun v ↦ v 0) (fun i v ↦ v i.succ.succ)
        have hgs : ∀ i, InCloteAlg m (gs i) := Fin.cases (.proj 4 0) (fun i ↦ .proj 4 i.succ.succ)
        have heq_s : (fun v : Fin 4 → ℕ ↦ eqBit (binLen (v 0)) (Fin.tail (Fin.tail v))) =
            fun v ↦ eqBit (binLen (gs 0 v)) (Fin.tail fun i ↦ gs i v) := rfl
        rw [heq_s]
        exact InCloteAlg.comp (gs := gs) heqBit hgs
      have heq_ite : (fun v : Fin 4 → ℕ ↦ Q (binLen (v 0)) (Fin.tail v)) = fun v ↦
          if sgNat (if sgNat (if binLen (v 1) < binLen (v 0) then 1 else 0) = 1 ∧
              sgNat (eqBit (binLen (v 0)) (Fin.tail (Fin.tail v))) = 1 then 1 else 0) = 1 ∨
             sgNat (cosgNat (if binLen (v 1) < binLen (v 0) then 1 else 0)) = 1
          then 1 else 0 := by
        funext v
        dsimp only [Q, eqBit]
        have hft0 : Fin.tail v 0 = v 1 := rfl
        rw [hft0]
        split_ifs <;> simp [sgNat, cosgNat] at *
      rw [heq_ite]
      exact inCloteAlg_of_or01 (inCloteAlg_of_and01 hc ha) (inCloteAlg_of_cosg hc)
    have hfor := inCloteAlg_forall_lt_binLen (fun v : Fin 3 → ℕ ↦ v 2) Q (.proj 3 2) hQ
      (fun _ _ ↦ by dsimp [Q]; split_ifs <;> [exact cosgNat_le_one _; exact le_rfl])
    have heq_u : (fun v : Fin 3 → ℕ ↦ upperEq (binLen (v 0)) (Fin.tail v)) =
        fun v : Fin 3 → ℕ ↦ if ∀ k < binLen (v 2), sgNat (Q k v) = 1 then 1 else 0 := by
      funext v
      dsimp only [upperEq, Q]
      congr 1
      refine propext (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
      have hcb : eqBit k (Fin.tail v) ≤ 1 := cosgNat_le_one _
      by_cases hk : binLen (v 0) < k <;> simp [hk, sgNat]
    rw [heq_u]
    exact hfor
  have hltSame : InCloteAlg m ltSameLen := by
    let P : ℕ → (Fin 2 → ℕ) → ℕ := fun j v ↦
      if sgNat (if sgNat (cosgNat (bitOf (v 0) j)) = 1 ∧ sgNat (bitOf (v 1) j) = 1
        then 1 else 0) = 1 ∧
        sgNat (upperEq j v) = 1
      then 1 else 0
    have hP : InCloteAlg m (fun v : Fin 3 → ℕ ↦ P (binLen (v 0)) (Fin.tail v)) :=
      inCloteAlg_of_and01
        (inCloteAlg_of_and01
          (inCloteAlg_of_cosg (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0))))
          (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0))))
        hupperEq
    have hex := inCloteAlg_exists_lt_binLen (fun v : Fin 2 → ℕ ↦ v 1) P (.proj 2 1) hP
      (fun _ _ ↦ by dsimp [P]; split_ifs <;> omega)
    have heq_lt : ltSameLen =
        fun v : Fin 2 → ℕ ↦ if ∃ j < binLen (v 1), sgNat (P j v) = 1 then 1 else 0 := by
      funext v
      dsimp only [ltSameLen, P]
      congr 1
      refine propext (exists_congr fun j ↦ and_congr_right fun _ ↦ ?_)
      simp [sgNat]
    rw [heq_lt]
    exact hex
  have hbit_mod : ∀ x n j, j < n → bitOf (x % 2 ^ n) j = bitOf x j := by
    intro x n j hj
    have hdvd : 2 ^ (j + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
    have hdiv_lt : ∀ y, bitOf y j = (y % 2 ^ (j + 1)) / 2 ^ j := fun y ↦ by
      rw [bitOf_eq_div_mod, pow_succ, Nat.mod_mul_right_div_self]
    rw [hdiv_lt, hdiv_lt, Nat.mod_mod_of_dvd x hdvd]
  have hmsb : ∀ n a b, a < 2 ^ n → b < 2 ^ n →
      (a < b ↔ ∃ j < n, bitOf a j = 0 ∧ bitOf b j = 1 ∧
        ∀ k < n, j < k → bitOf a k = bitOf b k) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hb
      rw [pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0; simp
    | succ n ih =>
      intro a b ha hb
      have hdiva : a / 2 ^ n = bitOf a n := by
        rw [bitOf_eq_div_mod, Nat.mod_eq_of_lt
          (Nat.div_lt_of_lt_mul (by rwa [← pow_succ]))]
      have hdivb : b / 2 ^ n = bitOf b n := by
        rw [bitOf_eq_div_mod, Nat.mod_eq_of_lt
          (Nat.div_lt_of_lt_mul (by rwa [← pow_succ]))]
      have ha_split : a = bitOf a n * 2 ^ n + a % 2 ^ n := by
        rw [← hdiva, mul_comm (a / 2 ^ n)]; exact (Nat.div_add_mod a (2 ^ n)).symm
      have hb_split : b = bitOf b n * 2 ^ n + b % 2 ^ n := by
        rw [← hdivb, mul_comm (b / 2 ^ n)]; exact (Nat.div_add_mod b (2 ^ n)).symm
      by_cases htop : bitOf a n = bitOf b n
      · have hmod_lt : a < b ↔ a % 2 ^ n < b % 2 ^ n := by
          conv_lhs => rw [ha_split, hb_split, htop]
          omega
        rw [hmod_lt, ih (a % 2 ^ n) (b % 2 ^ n)
          (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.mod_lt _ (Nat.two_pow_pos n))]
        constructor
        · rintro ⟨j, hjn, h0, h1, hup⟩
          refine ⟨j, Nat.lt_succ_of_lt hjn, ?_, ?_, ?_⟩
          · rwa [← hbit_mod a n j hjn]
          · rwa [← hbit_mod b n j hjn]
          · intro k hks hjk
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hks) with hkn | rfl
            · rw [← hbit_mod a n k hkn, ← hbit_mod b n k hkn]; exact hup k hkn hjk
            · exact htop
        · rintro ⟨j, hjs, h0, h1, hup⟩
          have hne_n : j ≠ n := by
            rintro rfl
            rw [htop] at h0
            exact absurd (h0.symm.trans h1) (by omega)
          have hjn : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hjs) hne_n
          refine ⟨j, hjn, ?_, ?_, ?_⟩
          · rwa [hbit_mod a n j hjn]
          · rwa [hbit_mod b n j hjn]
          · intro k hkn hjk
            rw [hbit_mod a n k hkn, hbit_mod b n k hkn]; exact hup k (Nat.lt_succ_of_lt hkn) hjk
      · have hba := bitOf_le_one a n
        have hbb := bitOf_le_one b n
        have h0 : bitOf a n = 0 ∧ bitOf b n = 1 ↔ a < b := by
          have ham := Nat.mod_lt a (Nat.two_pow_pos n)
          have hbm := Nat.mod_lt b (Nat.two_pow_pos n)
          have ha01 : bitOf a n = 0 ∨ bitOf a n = 1 := by omega
          have hb01 : bitOf b n = 0 ∨ bitOf b n = 1 := by omega
          rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
          · exact absurd (ha0.trans hb0.symm) htop
          · rw [ha0, zero_mul, zero_add] at ha_split
            rw [hb1, one_mul] at hb_split
            exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨ha0, hb1⟩⟩
          · rw [ha1, one_mul] at ha_split
            rw [hb0, zero_mul, zero_add] at hb_split
            exact ⟨fun ⟨h, _⟩ ↦ by omega, fun _ ↦ by omega⟩
          · exact absurd (ha1.trans hb1.symm) htop
        constructor
        · intro hlt
          have h01 := h0.mpr hlt
          exact ⟨n, Nat.lt_succ_self n, h01.1, h01.2, fun k hks hnk ↦ by omega⟩
        · rintro ⟨j, hjs, hja, hjb, hup⟩
          by_cases hjn : j = n
          · subst hjn; exact h0.mp ⟨hja, hjb⟩
          · have hltj : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hjs) hjn
            exact absurd (hup n (Nat.lt_succ_self n) hltj) htop
  have heq : (fun v : Fin 2 → ℕ ↦ if v 0 < v 1 then 1 else 0) = fun v : Fin 2 → ℕ ↦
      if sgNat (if binLen (v 0) < binLen (v 1) then 1 else 0) = 1 ∨
         sgNat (if sgNat (if binLen (v 0) = binLen (v 1) then 1 else 0) = 1 ∧
           sgNat (ltSameLen v) = 1 then 1 else 0) = 1
      then 1 else 0 := by
    funext v
    by_cases hlt_len : binLen (v 0) < binLen (v 1)
    · have hlt : v 0 < v 1 :=
        (lt_two_pow_binLen (v 0)).trans_le
          ((Nat.pow_le_pow_right (by omega) (by omega : binLen (v 0) ≤ binLen (v 1) - 1)).trans
            (two_pow_pred_le_of_pos (binLen_pos_iff.mp (by omega : 0 < binLen (v 1)))))
      simp [hlt_len, hlt, sgNat]
    · by_cases heq_len : binLen (v 0) = binLen (v 1)
      · have hiff := hmsb (binLen (v 1)) (v 0) (v 1)
          (by rw [← heq_len]; exact lt_two_pow_binLen (v 0)) (lt_two_pow_binLen (v 1))
        have hlt_eq : (v 0 < v 1) ↔ ltSameLen v = 1 := by
          rw [hiff]
          dsimp only [ltSameLen]
          constructor
          · rintro ⟨j, hj, h0, h1, hup⟩
            have hu : upperEq j v = 1 := by
              dsimp only [upperEq]
              exact ite_eq_left_iff.mpr fun h ↦ absurd (fun k hk ↦ by
                by_cases hjk : j < k
                · simp [hjk, eqBit, hup k hk hjk, cosgNat, sgNat]
                · simp [hjk, sgNat]) h
            have hex : ∃ j < binLen (v 1),
                sgNat (if sgNat (cosgNat (bitOf (v 0) j)) = 1 ∧ sgNat (bitOf (v 1) j) = 1
                  then upperEq j v else 0) = 1 :=
              ⟨j, hj, by simp [h0, h1, hu, cosgNat, sgNat]⟩
            exact ite_eq_left_iff.mpr fun h ↦ absurd hex h
          · intro hval
            split_ifs at hval with hex
            rcases hex with ⟨j, hj, hP⟩
            have hu01 : upperEq j v = 0 ∨ upperEq j v = 1 := by
              dsimp only [upperEq]; split_ifs <;> omega
            have hc : sgNat (cosgNat (bitOf (v 0) j)) = 1 ∧ sgNat (bitOf (v 1) j) = 1 ∧
                upperEq j v = 1 := by
              rw [sgNat_eq_one_iff] at hP
              split_ifs at hP with hcond
              · exact ⟨hcond.1, hcond.2, by omega⟩
              · exact absurd hP (by omega)
            refine ⟨j, hj, ?_, ?_, ?_⟩
            · have := bitOf_le_one (v 0) j
              interval_cases bitOf (v 0) j
              · rfl
              · simp [cosgNat, sgNat] at hc
            · have := bitOf_le_one (v 1) j
              interval_cases bitOf (v 1) j
              · simp [sgNat] at hc
              · rfl
            · intro k hk hjk
              have hall : ∀ k < binLen (v 1),
                  sgNat (if sgNat (if j < k then 1 else 0) = 1 then eqBit k v else 1) = 1 := by
                have hu1 := hc.2.2
                dsimp only [upperEq] at hu1
                split_ifs at hu1 with h
                exact h
              have hku := hall k hk
              simp only [hjk, ite_true] at hku
              have ha := bitOf_le_one (v 0) k
              have hb := bitOf_le_one (v 1) k
              interval_cases ha_v : bitOf (v 0) k <;> interval_cases hb_v : bitOf (v 1) k <;>
                simp [ha_v, hb_v, eqBit, cosgNat, sgNat] at hku <;> omega
        by_cases hlt : v 0 < v 1
        · have hl1 := hlt_eq.mp hlt
          simp [heq_len, hlt, hl1, sgNat]
        · have hl0 : ltSameLen v = 0 := by
            by_contra hne
            have hl1 : ltSameLen v = 1 := by
              dsimp only [ltSameLen] at hne ⊢; split_ifs at hne ⊢ <;> omega
            exact hlt (hlt_eq.mpr hl1)
          simp [heq_len, hlt, hl0, sgNat]
      · have hgt : binLen (v 1) < binLen (v 0) := by omega
        have hlt_false : ¬(v 0 < v 1) := by
          have h1 := lt_two_pow_binLen (v 1)
          have h2 : 2 ^ binLen (v 1) ≤ 2 ^ (binLen (v 0) - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h3 := two_pow_pred_le_of_pos (binLen_pos_iff.mp (by omega : 0 < binLen (v 0)))
          omega
        simp [hlt_len, heq_len, hlt_false, sgNat]
  rw [heq]
  exact inCloteAlg_of_or01 inCloteAlg_ltLen (inCloteAlg_of_and01 inCloteAlg_eqLen hltSame)

theorem inCloteAlg_of_ltNat {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if a v < b v then 1 else 0) :=
  inCloteAlg_of_bin (op := fun x y ↦ if x < y then 1 else 0) inCloteAlg_ltNat ha hb

theorem inCloteAlg_ifFn :
    InCloteAlg m (fun v : Fin 3 → ℕ ↦ if v 0 = 0 then v 1 else v 2) := by
  let P : ℕ → (Fin 3 → ℕ) → ℕ := fun j v ↦
    if sgNat (v 0) = 0 then bitOf (v 1) j else bitOf (v 2) j
  have hP_eq : (fun v : Fin 4 → ℕ ↦ P (binLen (v 0)) (Fin.tail v)) = fun v ↦
      if sgNat (if sgNat (cosgNat (v 1)) = 1 ∧
            sgNat (bitOf (v 2) (binLen (v 0))) = 1 then 1 else 0) = 1 ∨
         sgNat (if sgNat (v 1) = 1 ∧
            sgNat (bitOf (v 3) (binLen (v 0))) = 1 then 1 else 0) = 1
      then 1 else 0 := by
    funext v
    dsimp only [P]
    have hft0 : Fin.tail v 0 = v 1 := rfl
    have hft1 : Fin.tail v 1 = v 2 := rfl
    have hft2 : Fin.tail v 2 = v 3 := rfl
    rw [hft0, hft1, hft2]
    by_cases hv : v 1 = 0
    · have := bitOf_le_one (v 2) (binLen (v 0))
      interval_cases bitOf (v 2) (binLen (v 0)) <;> simp [hv, sgNat, cosgNat]
    · have hpos : 0 < v 1 := Nat.pos_of_ne_zero hv
      have := bitOf_le_one (v 3) (binLen (v 0))
      interval_cases bitOf (v 3) (binLen (v 0)) <;> simp [hpos, sgNat, cosgNat]
  have hP : InCloteAlg m (fun v : Fin 4 → ℕ ↦ P (binLen (v 0)) (Fin.tail v)) := by
    rw [hP_eq]
    exact inCloteAlg_of_or01
      (inCloteAlg_of_and01 (inCloteAlg_of_cosg (.proj 4 1))
        (inCloteAlg_of_bitOf (.proj 4 2) (inCloteAlg_of_binLen (.proj 4 0))))
      (inCloteAlg_of_and01 (.proj 4 1)
        (inCloteAlg_of_bitOf (.proj 4 3) (inCloteAlg_of_binLen (.proj 4 0))))
  let W : (Fin 3 → ℕ) → ℕ := fun v ↦
    2 ^ binLen (v 2) * s1 (alpha (binLen (v 1)))
  have hW : InCloteAlg m W :=
    inCloteAlg_of_lshift (.proj 3 2) (inCloteAlg_of_s1 (inCloteAlg_of_ones (.proj 3 1)))
  have hba := inCloteAlg_bitAssemble W P hW hP (fun j v ↦ by
    dsimp [P]; split_ifs <;> exact bitOf_le_one _ _)
  have heq : (fun v : Fin 3 → ℕ ↦ if v 0 = 0 then v 1 else v 2) =
      fun v ↦ ∑ j ∈ Finset.range (binLen (W v)), P j v * 2 ^ j := by
    funext v
    have hWlen : binLen (W v) = binLen (v 1) + 1 + binLen (v 2) := by
      dsimp only [W]
      have hs1 : s1 (alpha (binLen (v 1))) = alpha (binLen (v 1) + 1) := by
        simp [s1, alpha, pow_succ']; have := Nat.two_pow_pos (binLen (v 1)); omega
      rw [mul_comm, binLen_mul_two_pow_of_pos (by simp [s1]), hs1, binLen_alpha]
    by_cases hv : v 0 = 0
    · simp only [hv, P, sgNat_zero, ↓reduceIte]
      exact (sum_bitOf_mul_two_pow_of_le (by omega)).symm
    · have hpos : 0 < v 0 := Nat.pos_of_ne_zero hv
      simp only [hv, P, sgNat, hpos, ↓reduceIte, Nat.one_ne_zero]
      exact (sum_bitOf_mul_two_pow_of_le (by omega)).symm
  rw [heq]
  exact hba

theorem inCloteAlg_of_if {p : ℕ} {c a b : (Fin p → ℕ) → ℕ}
    (hc : InCloteAlg m c) (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ if c v = 0 then a v else b v) :=
  inCloteAlg_of_ter (op := fun x y z ↦ if x = 0 then y else z) inCloteAlg_ifFn hc ha hb

private noncomputable def lookaheadBit {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (gen prop : ℕ → (Fin p → ℕ) → ℕ) (j : ℕ) (v : Fin p → ℕ) : ℕ :=
  if ∃ k < binLen (W v), k < j ∧ gen k v = 1 ∧
      ∀ i < binLen (W v), k < i → i < j → prop i v = 1
  then 1 else 0

private theorem inCloteAlg_lookaheadBit {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (gen prop : ℕ → (Fin p → ℕ) → ℕ) (hW : InCloteAlg m W)
    (hgen : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ gen (binLen (v 0)) (Fin.tail v)))
    (hprop : InCloteAlg m (fun v : Fin (p + 1) → ℕ ↦ prop (binLen (v 0)) (Fin.tail v)))
    (hgen_le : ∀ k v, gen k v ≤ 1) (hprop_le : ∀ k v, prop k v ≤ 1) :
    InCloteAlg m
      (fun v : Fin (p + 1) → ℕ ↦ lookaheadBit W gen prop (binLen (v 0)) (Fin.tail v)) := by
  let Q : ℕ → (Fin (p + 2) → ℕ) → ℕ := fun i u ↦
    if binLen (u 0) < i ∧ i < binLen (u 1) then prop i (Fin.tail (Fin.tail u)) else 1
  have hQ : InCloteAlg m (fun u : Fin (p + 3) → ℕ ↦ Q (binLen (u 0)) (Fin.tail u)) := by
    have hcond : InCloteAlg m (fun u : Fin (p + 3) → ℕ ↦
        if sgNat (if binLen (u 1) < binLen (u 0) then 1 else 0) = 1 ∧
           sgNat (if binLen (u 0) < binLen (u 2) then 1 else 0) = 1 then 1 else 0) :=
      inCloteAlg_of_and01
        (inCloteAlg_of_ltLen (.proj (p + 3) 1) (.proj (p + 3) 0))
        (inCloteAlg_of_ltLen (.proj (p + 3) 0) (.proj (p + 3) 2))
    have hp : InCloteAlg m (fun u : Fin (p + 3) → ℕ ↦
        prop (binLen (u 0)) (Fin.tail (Fin.tail (Fin.tail u)))) := by
      let gs : Fin (p + 1) → (Fin (p + 3) → ℕ) → ℕ :=
        Fin.cons (fun u ↦ u 0) (fun i u ↦ u i.succ.succ.succ)
      have hgs : ∀ i, InCloteAlg m (gs i) :=
        Fin.cases (.proj (p + 3) 0) (fun i ↦ .proj (p + 3) i.succ.succ.succ)
      have heq_s : (fun u : Fin (p + 3) → ℕ ↦
          prop (binLen (u 0)) (Fin.tail (Fin.tail (Fin.tail u)))) =
          fun u ↦ prop (binLen (gs 0 u)) (Fin.tail fun i ↦ gs i u) := rfl
      rw [heq_s]
      exact InCloteAlg.comp (gs := gs) hprop hgs
    have heqQ : (fun u : Fin (p + 3) → ℕ ↦ Q (binLen (u 0)) (Fin.tail u)) = fun u ↦
        if (if sgNat (if binLen (u 1) < binLen (u 0) then 1 else 0) = 1 ∧
              sgNat (if binLen (u 0) < binLen (u 2) then 1 else 0) = 1 then 1 else 0) = 0
        then 1 else prop (binLen (u 0)) (Fin.tail (Fin.tail (Fin.tail u))) := by
      funext u
      dsimp only [Q]
      have h0 : Fin.tail u 0 = u 1 := rfl
      have h1 : Fin.tail u 1 = u 2 := rfl
      rw [h0, h1]
      by_cases hlt1 : binLen (u 1) < binLen (u 0) <;>
        by_cases hlt2 : binLen (u 0) < binLen (u 2) <;>
        simp [hlt1, hlt2, sgNat]
    rw [heqQ]
    exact inCloteAlg_of_if hcond (inCloteAlg_constOne (p + 3)) hp
  have hW4 : InCloteAlg m (fun u : Fin (p + 2) → ℕ ↦ W (Fin.tail (Fin.tail u))) :=
    InCloteAlg.comp (gs := fun i u ↦ u i.succ.succ) hW (fun i ↦ .proj (p + 2) i.succ.succ)
  have hfor := inCloteAlg_forall_lt_binLen
    (fun u : Fin (p + 2) → ℕ ↦ W (Fin.tail (Fin.tail u))) Q hW4 hQ
    (fun i u ↦ by dsimp [Q]; split_ifs <;> [exact hprop_le _ _; omega])
  let P : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun k u ↦
    if sgNat (if k < binLen (u 0) then 1 else 0) = 1 ∧
       sgNat (if sgNat (gen k (Fin.tail u)) = 1 ∧
         sgNat (if ∀ i < binLen (W (Fin.tail u)),
           sgNat (Q i (Fin.cons (alpha k) u)) = 1 then 1 else 0) = 1 then 1 else 0) = 1
    then 1 else 0
  have hP : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦ P (binLen (w 0)) (Fin.tail w)) := by
    have hkj : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦
        if binLen (w 0) < binLen (w 1) then 1 else 0) :=
      inCloteAlg_of_ltLen (.proj (p + 2) 0) (.proj (p + 2) 1)
    have hg4 : InCloteAlg m (fun w : Fin (p + 2) → ℕ ↦
        gen (binLen (w 0)) (Fin.tail (Fin.tail w))) := by
      let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
        Fin.cons (fun w ↦ w 0) (fun i w ↦ w i.succ.succ)
      have hgs : ∀ i, InCloteAlg m (gs i) :=
        Fin.cases (.proj (p + 2) 0) (fun i ↦ .proj (p + 2) i.succ.succ)
      have heq_s : (fun w : Fin (p + 2) → ℕ ↦ gen (binLen (w 0)) (Fin.tail (Fin.tail w))) =
          fun w ↦ gen (binLen (gs 0 w)) (Fin.tail fun i ↦ gs i w) := rfl
      rw [heq_s]
      exact InCloteAlg.comp (gs := gs) hgen hgs
    have heqP : (fun w : Fin (p + 2) → ℕ ↦ P (binLen (w 0)) (Fin.tail w)) =
        fun w : Fin (p + 2) → ℕ ↦
        if sgNat (if binLen (w 0) < binLen (w 1) then 1 else 0) = 1 ∧
           sgNat (if sgNat (gen (binLen (w 0)) (Fin.tail (Fin.tail w))) = 1 ∧
             sgNat (if ∀ i < binLen (W (Fin.tail (Fin.tail w))), sgNat (Q i w) = 1
               then 1 else 0) = 1
             then 1 else 0) = 1
        then 1 else 0 := by
      funext w
      dsimp only [P]
      have hQeq : ∀ i, Q i (Fin.cons (alpha (binLen (w 0))) (Fin.tail w)) = Q i w := by
        intro i; dsimp only [Q]
        simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons, binLen_alpha]
        rfl
      have htail0 : Fin.tail w 0 = w 1 := rfl
      rw [htail0]
      simp only [hQeq]
    rw [heqP]
    exact inCloteAlg_of_and01 hkj (inCloteAlg_of_and01 hg4 hfor)
  have hW3 : InCloteAlg m (fun u : Fin (p + 1) → ℕ ↦ W (Fin.tail u)) :=
    InCloteAlg.comp (gs := fun i u ↦ u i.succ) hW (fun i ↦ .proj (p + 1) i.succ)
  have hex := inCloteAlg_exists_lt_binLen (fun u : Fin (p + 1) → ℕ ↦ W (Fin.tail u))
    P hW3 hP (fun _ _ ↦ by dsimp [P]; split_ifs <;> omega)
  have heqL : (fun u : Fin (p + 1) → ℕ ↦
        lookaheadBit W gen prop (binLen (u 0)) (Fin.tail u)) =
      fun u : Fin (p + 1) → ℕ ↦
        if ∃ k < binLen (W (Fin.tail u)), sgNat (P k u) = 1 then 1 else 0 := by
    funext u
    dsimp only [lookaheadBit]
    congr 1
    refine propext (exists_congr fun k ↦ and_congr_right fun _ ↦ ?_)
    have hg1 := hgen_le k (Fin.tail u)
    have hQeq : (∀ i < binLen (W (Fin.tail u)),
        sgNat (Q i (Fin.cons (alpha k) u)) = 1) ↔
        (∀ i < binLen (W (Fin.tail u)), k < i → i < binLen (u 0) → prop i (Fin.tail u) = 1) := by
      dsimp only [Q]
      simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons, binLen_alpha]
      constructor
      · intro hall i hiw hki hij
        have h := hall i hiw
        have hp1 := hprop_le i (Fin.tail u)
        simp only [hki, hij, and_self, ite_true, sgNat_eq_one_iff] at h
        omega
      · intro hall i hiw
        split_ifs with hcond
        · rw [hall i hiw hcond.1 hcond.2]; rfl
        · rfl
    have hsg_ite : ∀ (c : Prop) [Decidable c], sgNat (if c then 1 else 0) = 1 ↔ c := by
      intro c _; by_cases h : c <;> simp [h, sgNat]
    dsimp only [P]
    simp only [hsg_ite]
    rw [hQeq, sgNat_eq_one_iff]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
    constructor <;> omega
  rw [heqL]
  exact hex

private theorem lookaheadBit_zero {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (gen prop : ℕ → (Fin p → ℕ) → ℕ) (v : Fin p → ℕ) :
    lookaheadBit W gen prop 0 v = 0 := by
  simp [lookaheadBit]

private theorem lookaheadBit_succ {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (gen prop : ℕ → (Fin p → ℕ) → ℕ) {j : ℕ} {v : Fin p → ℕ}
    (hj : j < binLen (W v)) :
    lookaheadBit W gen prop (j + 1) v =
      if gen j v = 1 ∨ (prop j v = 1 ∧ lookaheadBit W gen prop j v = 1) then 1 else 0 := by
  dsimp only [lookaheadBit]
  have hiff : (∃ k < binLen (W v), k < j + 1 ∧ gen k v = 1 ∧
        ∀ i < binLen (W v), k < i → i < j + 1 → prop i v = 1) ↔
      (gen j v = 1 ∨ (prop j v = 1 ∧
        ∃ k < binLen (W v), k < j ∧ gen k v = 1 ∧
          ∀ i < binLen (W v), k < i → i < j → prop i v = 1)) := by
    constructor
    · rintro ⟨k, hkw, hkj1, hg, hall⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkj1) with hkj | rfl
      · exact Or.inr ⟨hall j hj hkj (Nat.lt_succ_self j), k, hkw, hkj, hg,
          fun i hiw hki hij ↦ hall i hiw hki (Nat.lt_succ_of_lt hij)⟩
      · exact Or.inl hg
    · rintro (hg | ⟨hpj, k, hkw, hkj, hg, hall⟩)
      · exact ⟨j, hj, Nat.lt_succ_self j, hg, fun i _ _ _ ↦ by omega⟩
      · refine ⟨k, hkw, Nat.lt_succ_of_lt hkj, hg, fun i hiw hki hij1 ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij1) with hij | rfl
        · exact hall i hiw hki hij
        · exact hpj
  by_cases hg : gen j v = 1
  · simp [hg, hiff.mpr (Or.inl hg)]
  · by_cases hp : prop j v = 1 <;>
      by_cases hex : ∃ k < binLen (W v), k < j ∧ gen k v = 1 ∧
        ∀ i < binLen (W v), k < i → i < j → prop i v = 1 <;>
      simp [hg, hp, hex, hiff]

private theorem mod_pow_succ_eq (x j : ℕ) :
    x % 2 ^ (j + 1) = bitOf x j * 2 ^ j + x % 2 ^ j := by
  have hdvd : 2 ^ j ∣ 2 ^ (j + 1) := ⟨2, pow_succ 2 j⟩
  have h1 := (Nat.div_add_mod (x % 2 ^ (j + 1)) (2 ^ j)).symm
  rw [Nat.mod_mod_of_dvd x hdvd, mul_comm (2 ^ j), pow_succ, Nat.mod_mul_right_div_self,
    ← bitOf_eq_div_mod] at h1
  exact h1

/-- Addition in `A₀` via carry lookahead + Bit-Assembly. -/
theorem inCloteAlg_add : InCloteAlg m (fun v : Fin 2 → ℕ ↦ v 0 + v 1) := by
  let gen : ℕ → (Fin 2 → ℕ) → ℕ := fun k v ↦
    if sgNat (bitOf (v 0) k) = 1 ∧ sgNat (bitOf (v 1) k) = 1 then 1 else 0
  let propBit : ℕ → (Fin 2 → ℕ) → ℕ := fun k v ↦
    if sgNat (bitOf (v 0) k) = 1 ∨ sgNat (bitOf (v 1) k) = 1 then 1 else 0
  let W : (Fin 2 → ℕ) → ℕ := fun v ↦
    s1 (2 ^ binLen (v 1) * s1 (alpha (binLen (v 0))))
  have hW : InCloteAlg m W :=
    inCloteAlg_of_s1 (inCloteAlg_of_lshift (.proj 2 1)
      (inCloteAlg_of_s1 (inCloteAlg_of_ones (.proj 2 0))))
  have hWlen : ∀ v : Fin 2 → ℕ, binLen (W v) = binLen (v 0) + 1 + binLen (v 1) + 1 := by
    intro v
    have hs1 : 2 * alpha (binLen (v 0)) + 1 = alpha (binLen (v 0) + 1) := by
      simp [alpha, pow_succ']; have := Nat.two_pow_pos (binLen (v 0)); omega
    dsimp only [W, s1]
    rw [binLen_s1, mul_comm, binLen_mul_two_pow_of_pos (by omega), hs1, binLen_alpha]
  let carry := lookaheadBit W gen propBit
  let sumBit : ℕ → (Fin 2 → ℕ) → ℕ := fun j v ↦
    if sgNat (if sgNat (bitOf (v 0) j) ≠ sgNat (bitOf (v 1) j) then 1 else 0) ≠
       sgNat (carry j v)
    then 1 else 0
  have hgen : InCloteAlg m (fun v : Fin 3 → ℕ ↦ gen (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_of_and01 (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0)))
      (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0)))
  have hprop : InCloteAlg m (fun v : Fin 3 → ℕ ↦ propBit (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_of_or01 (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0)))
      (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0)))
  have hcarry : InCloteAlg m (fun v : Fin 3 → ℕ ↦ carry (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_lookaheadBit W gen propBit hW hgen hprop
      (fun _ _ ↦ by dsimp [gen]; split_ifs <;> omega)
      (fun _ _ ↦ by dsimp [propBit]; split_ifs <;> omega)
  have hsumBit : InCloteAlg m (fun v : Fin 3 → ℕ ↦ sumBit (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_of_xor01 (inCloteAlg_of_xor01
      (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0)))
      (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0)))) hcarry
  have hba := inCloteAlg_bitAssemble W sumBit hW hsumBit
    (fun _ _ ↦ by dsimp [sumBit]; split_ifs <;> omega)
  have hcarry_rec : ∀ a b j,
      let v : Fin 2 → ℕ := Fin.cons a (Fin.cons b finZeroElim)
      (j ≤ binLen (W v) → carry j v = (a % 2 ^ j + b % 2 ^ j) / 2 ^ j) ∧
      (j < binLen (W v) → sumBit j v = ((a + b) / 2 ^ j) % 2) := by
    intro a b j
    set v : Fin 2 → ℕ := Fin.cons a (Fin.cons b finZeroElim)
    have hcar_ind : ∀ j ≤ binLen (W v), carry j v = (a % 2 ^ j + b % 2 ^ j) / 2 ^ j := by
      intro j hj
      induction j with
      | zero => simp [carry, lookaheadBit_zero, Nat.mod_one]
      | succ j ih =>
        have ihj := ih (by omega)
        have hstep := lookaheadBit_succ W gen propBit (by omega : j < binLen (W v))
        have ha_lt := Nat.mod_lt a (Nat.two_pow_pos j)
        have hb_lt := Nat.mod_lt b (Nat.two_pow_pos j)
        have hc_lt : (a % 2 ^ j + b % 2 ^ j) / 2 ^ j ≤ 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos j)]; omega
        have hba := bitOf_le_one a j; have hbb := bitOf_le_one b j
        change lookaheadBit W gen propBit (j + 1) v = _
        rw [hstep, show lookaheadBit W gen propBit j v = carry j v from rfl, ihj]
        have hsum_mod : a % 2 ^ (j + 1) + b % 2 ^ (j + 1) =
            (bitOf a j + bitOf b j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j) * 2 ^ j +
              (a % 2 ^ j + b % 2 ^ j) % 2 ^ j := by
          have hdivm := (Nat.div_add_mod (a % 2 ^ j + b % 2 ^ j) (2 ^ j)).symm
          rw [mod_pow_succ_eq a j, mod_pow_succ_eq b j]; linarith
        rw [hsum_mod, show 2 ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ']]
        have hdiv_eq : ((bitOf a j + bitOf b j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j) * 2 ^ j +
            (a % 2 ^ j + b % 2 ^ j) % 2 ^ j) / (2 * 2 ^ j) =
            (bitOf a j + bitOf b j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j) / 2 := by
          have := Nat.mod_lt (a % 2 ^ j + b % 2 ^ j) (Nat.two_pow_pos j)
          rw [mul_comm 2 (2 ^ j), ← Nat.div_div_eq_div_mul, mul_comm _ (2 ^ j),
            Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt this, add_zero]
        rw [hdiv_eq]
        dsimp only [gen, propBit, v]
        simp only [Fin.cons_zero, Fin.cons_one, sgNat]
        interval_cases bitOf a j <;> interval_cases bitOf b j <;>
          interval_cases (a % 2 ^ j + b % 2 ^ j) / 2 ^ j <;> simp
    refine ⟨hcar_ind j, fun hj ↦ ?_⟩
    have hc_val := hcar_ind j (by omega)
    have hsplit : (a + b) / 2 ^ j =
        (a / 2 ^ j) + (b / 2 ^ j) + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j := by
      have ha_s := Nat.div_add_mod a (2 ^ j); have hb_s := Nat.div_add_mod b (2 ^ j)
      have hm_s := Nat.div_add_mod (a % 2 ^ j + b % 2 ^ j) (2 ^ j)
      have hm_lt := Nat.mod_lt (a % 2 ^ j + b % 2 ^ j) (Nat.two_pow_pos j)
      have : a + b = 2 ^ j * (a / 2 ^ j + b / 2 ^ j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j) +
          (a % 2 ^ j + b % 2 ^ j) % 2 ^ j := by linarith
      rw [this, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hm_lt, add_zero]
    rw [hsplit]; dsimp only [sumBit, v]; rw [hc_val]
    have hba := bitOf_le_one a j; have hbb := bitOf_le_one b j
    have ha_lt := Nat.mod_lt a (Nat.two_pow_pos j); have hb_lt := Nat.mod_lt b (Nat.two_pow_pos j)
    have hc_le : (a % 2 ^ j + b % 2 ^ j) / 2 ^ j ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos j)]; omega
    have hm2_a : bitOf a j = (a / 2 ^ j) % 2 := bitOf_eq_div_mod a j
    have hm2_b : bitOf b j = (b / 2 ^ j) % 2 := bitOf_eq_div_mod b j
    have hmod2 : (a / 2 ^ j + b / 2 ^ j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j) % 2 =
        (bitOf a j + bitOf b j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j) % 2 := by omega
    rw [hmod2]; simp only [Fin.cons_zero, Fin.cons_one, sgNat]
    interval_cases bitOf a j <;> interval_cases bitOf b j <;>
      interval_cases (a % 2 ^ j + b % 2 ^ j) / 2 ^ j <;> simp
  have heq : (fun v : Fin 2 → ℕ ↦ v 0 + v 1) =
      fun v ↦ ∑ j ∈ Finset.range (binLen (W v)), sumBit j v * 2 ^ j := by
    funext v
    have hWbound : v 0 + v 1 < 2 ^ binLen (W v) := by
      have ha : v 0 < 2 ^ binLen (v 0) := lt_two_pow_binLen (v 0)
      have hb : v 1 < 2 ^ binLen (v 1) := lt_two_pow_binLen (v 1)
      have hw := hWlen v
      have hp1 : 2 ^ binLen (v 0) ≤ 2 ^ (binLen (W v) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : 2 ^ binLen (v 1) ≤ 2 ^ (binLen (W v) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp3 : 2 ^ binLen (W v) = 2 * 2 ^ (binLen (W v) - 1) := by
        rw [← pow_succ', show binLen (W v) - 1 + 1 = binLen (W v) by omega]
      omega
    have hbl : binLen (v 0 + v 1) ≤ binLen (W v) := binLen_le_iff.mpr hWbound
    have hveq : v = Fin.cons (v 0) (Fin.cons (v 1) finZeroElim) := by
      funext i; fin_cases i <;> rfl
    have hterms : ∑ j ∈ Finset.range (binLen (W v)), sumBit j v * 2 ^ j =
        ∑ j ∈ Finset.range (binLen (W v)), bitOf (v 0 + v 1) j * 2 ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < binLen (W v) := Finset.mem_range.mp hj
      have hr := (hcarry_rec (v 0) (v 1) j).2 (by rw [← hveq]; exact hj')
      rw [← hveq] at hr
      rw [hr, bitOf_eq_div_mod]
    rw [hterms, sum_bitOf_mul_two_pow_of_le hbl]
  rw [heq]
  exact hba

theorem inCloteAlg_of_add {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ a v + b v) :=
  inCloteAlg_of_bin (op := (· + ·)) inCloteAlg_add ha hb

/-- Truncated subtraction `a - b` in `A₀` via borrow lookahead + Bit-Assembly. -/
theorem inCloteAlg_sub : InCloteAlg m (fun v : Fin 2 → ℕ ↦ v 0 - v 1) := by
  let bgen : ℕ → (Fin 2 → ℕ) → ℕ := fun k v ↦
    if sgNat (cosgNat (bitOf (v 0) k)) = 1 ∧ sgNat (bitOf (v 1) k) = 1 then 1 else 0
  let bprop : ℕ → (Fin 2 → ℕ) → ℕ := fun k v ↦
    if sgNat (if sgNat (bitOf (v 0) k) ≠ sgNat (bitOf (v 1) k) then 1 else 0) = 1
    then 0 else 1
  let W : (Fin 2 → ℕ) → ℕ := fun v ↦ v 0
  have hW : InCloteAlg m W := .proj 2 0
  let borrow := lookaheadBit W bgen bprop
  let diffBit : ℕ → (Fin 2 → ℕ) → ℕ := fun j v ↦
    if sgNat (if sgNat (bitOf (v 0) j) ≠ sgNat (bitOf (v 1) j) then 1 else 0) ≠
       sgNat (borrow j v)
    then 1 else 0
  have hbgen : InCloteAlg m (fun v : Fin 3 → ℕ ↦ bgen (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_of_and01 (inCloteAlg_of_cosg
      (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0))))
      (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0)))
  have hbprop : InCloteAlg m (fun v : Fin 3 → ℕ ↦ bprop (binLen (v 0)) (Fin.tail v)) := by
    have heq : (fun v : Fin 3 → ℕ ↦ bprop (binLen (v 0)) (Fin.tail v)) = fun v ↦
        cosgNat (if sgNat (bitOf (v 1) (binLen (v 0))) ≠ sgNat (bitOf (v 2) (binLen (v 0)))
          then 1 else 0) := by
      funext v; dsimp [bprop]
      have h0 : Fin.tail v 0 = v 1 := rfl; have h1 : Fin.tail v 1 = v 2 := rfl
      rw [h0, h1]; split_ifs <;> simp [cosgNat, sgNat] at *
    rw [heq]
    exact inCloteAlg_of_cosg (inCloteAlg_of_xor01
      (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0)))
      (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0))))
  have hborrow : InCloteAlg m (fun v : Fin 3 → ℕ ↦ borrow (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_lookaheadBit W bgen bprop hW hbgen hbprop
      (fun _ _ ↦ by dsimp [bgen]; split_ifs <;> omega)
      (fun _ _ ↦ by dsimp [bprop]; split_ifs <;> omega)
  have hdiffBit : InCloteAlg m (fun v : Fin 3 → ℕ ↦ diffBit (binLen (v 0)) (Fin.tail v)) :=
    inCloteAlg_of_xor01 (inCloteAlg_of_xor01
      (inCloteAlg_of_bitOf (.proj 3 1) (inCloteAlg_of_binLen (.proj 3 0)))
      (inCloteAlg_of_bitOf (.proj 3 2) (inCloteAlg_of_binLen (.proj 3 0)))) hborrow
  let subLe : (Fin 2 → ℕ) → ℕ := fun v ↦ ∑ j ∈ Finset.range (binLen (W v)), diffBit j v * 2 ^ j
  have hsubLe : InCloteAlg m subLe :=
    inCloteAlg_bitAssemble W diffBit hW hdiffBit
      (fun _ _ ↦ by dsimp [diffBit]; split_ifs <;> omega)
  have hborrow_rec : ∀ a b j, b ≤ a →
      let v : Fin 2 → ℕ := Fin.cons a (Fin.cons b finZeroElim)
      (j ≤ binLen a → borrow j v = if a % 2 ^ j < b % 2 ^ j then 1 else 0) ∧
      (j < binLen a → diffBit j v = ((a - b) / 2 ^ j) % 2) := by
    intro a b j hba
    set v : Fin 2 → ℕ := Fin.cons a (Fin.cons b finZeroElim)
    have hbor : ∀ j ≤ binLen a, borrow j v = if a % 2 ^ j < b % 2 ^ j then 1 else 0 := by
      intro j hj
      induction j with
      | zero => simp [borrow, lookaheadBit_zero, Nat.mod_one]
      | succ j ih =>
        have ihj := ih (by omega)
        have hstep := lookaheadBit_succ W bgen bprop (j := j) (v := v)
          (by simp only [W, v, Fin.cons_zero]; omega)
        have ha_mod := mod_pow_succ_eq a j; have hb_mod := mod_pow_succ_eq b j
        have ha_lt := Nat.mod_lt a (Nat.two_pow_pos j)
        have hb_lt := Nat.mod_lt b (Nat.two_pow_pos j)
        have hba_bit := bitOf_le_one a j; have hbb_bit := bitOf_le_one b j
        change lookaheadBit W bgen bprop (j + 1) v = _
        rw [hstep, show lookaheadBit W bgen bprop j v = borrow j v from rfl, ihj]
        dsimp only [bgen, bprop, v]
        simp only [Fin.cons_zero, Fin.cons_one, cosgNat, sgNat]
        by_cases hltm : a % 2 ^ j < b % 2 ^ j <;>
          interval_cases bitOf a j <;> interval_cases bitOf b j <;>
          simp_all <;> omega
    refine ⟨hbor j, fun hj ↦ ?_⟩
    have hborj := hbor j (by omega)
    have hmod_rel : a % 2 ^ j + (a / 2 ^ j) * 2 ^ j = a :=
      mul_comm (a / 2 ^ j) (2 ^ j) ▸ Nat.mod_add_div a (2 ^ j)
    have hb_rel : b % 2 ^ j + (b / 2 ^ j) * 2 ^ j = b :=
      mul_comm (b / 2 ^ j) (2 ^ j) ▸ Nat.mod_add_div b (2 ^ j)
    have ha_lt := Nat.mod_lt a (Nat.two_pow_pos j)
    have hb_lt := Nat.mod_lt b (Nat.two_pow_pos j)
    have hdiv_sub : (a - b) / 2 ^ j =
        a / 2 ^ j - b / 2 ^ j - if a % 2 ^ j < b % 2 ^ j then 1 else 0 := by
      split_ifs with hltm
      · have hle_q : b / 2 ^ j + 1 ≤ a / 2 ^ j := by
          by_contra hgt
          have hmul : (a / 2 ^ j) * 2 ^ j ≤ (b / 2 ^ j) * 2 ^ j :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hdiff_eq : a - b = 2 ^ j * (a / 2 ^ j - b / 2 ^ j - 1) +
            (2 ^ j + a % 2 ^ j - b % 2 ^ j) := by
          zify [hba, show b / 2 ^ j ≤ a / 2 ^ j by omega,
            show 1 ≤ a / 2 ^ j - b / 2 ^ j by omega,
            show b % 2 ^ j ≤ 2 ^ j + a % 2 ^ j by omega]
          nlinarith [hmod_rel, hb_rel]
        have hz : (2 ^ j + a % 2 ^ j - b % 2 ^ j) / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiff_eq, Nat.mul_add_div (Nat.two_pow_pos j), hz, add_zero]
      · have hle_q : b / 2 ^ j ≤ a / 2 ^ j := by
          by_contra hgt
          have hmul : (a / 2 ^ j + 1) * 2 ^ j ≤ (b / 2 ^ j) * 2 ^ j :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hmul; omega
        have hdiff_eq : a - b = 2 ^ j * (a / 2 ^ j - b / 2 ^ j) +
            (a % 2 ^ j - b % 2 ^ j) := by
          zify [hba, hle_q, show b % 2 ^ j ≤ a % 2 ^ j by omega]; nlinarith [hmod_rel, hb_rel]
        have hz : (a % 2 ^ j - b % 2 ^ j) / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiff_eq, Nat.mul_add_div (Nat.two_pow_pos j), hz, add_zero, Nat.sub_zero]
    rw [hdiv_sub]
    dsimp only [diffBit, v]
    rw [hborj]
    have hba_bit := bitOf_le_one a j; have hbb_bit := bitOf_le_one b j
    have hm2a : bitOf a j = (a / 2 ^ j) % 2 := bitOf_eq_div_mod a j
    have hm2b : bitOf b j = (b / 2 ^ j) % 2 := bitOf_eq_div_mod b j
    have hq_ge : (if a % 2 ^ j < b % 2 ^ j then 1 else 0) ≤ a / 2 ^ j - b / 2 ^ j := by
      split_ifs with hltm
      · by_contra hnot
        have hmul : (a / 2 ^ j) * 2 ^ j ≤ (b / 2 ^ j) * 2 ^ j :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · exact Nat.zero_le _
    have hq_ge2 : b / 2 ^ j ≤ a / 2 ^ j := by
      by_contra hnot
      have hmul : (a / 2 ^ j + 1) * 2 ^ j ≤ (b / 2 ^ j) * 2 ^ j :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hmul; omega
    have hmod2 : (a / 2 ^ j - b / 2 ^ j - if a % 2 ^ j < b % 2 ^ j then 1 else 0) % 2 =
        ((a / 2 ^ j) % 2 + (b / 2 ^ j) % 2 + if a % 2 ^ j < b % 2 ^ j then 1 else 0) % 2 := by
      omega
    rw [hmod2, ← hm2a, ← hm2b]
    simp only [Fin.cons_zero, Fin.cons_one, sgNat]
    by_cases hltm : a % 2 ^ j < b % 2 ^ j <;>
      interval_cases ha_b : bitOf a j <;> interval_cases hb_b : bitOf b j <;>
      simp [hltm]
  have heq : (fun v : Fin 2 → ℕ ↦ v 0 - v 1) =
      fun v ↦ if (if v 0 < v 1 then 1 else 0) = 0 then subLe v else 0 := by
    funext v
    by_cases hlt : v 0 < v 1
    · have : v 0 - v 1 = 0 := by omega
      simp [hlt, this]
    · have hle : v 1 ≤ v 0 := by omega
      simp only [hlt, ite_false, ite_true]; dsimp only [subLe, W]
      have hveq : v = Fin.cons (v 0) (Fin.cons (v 1) finZeroElim) := by
        funext i; fin_cases i <;> rfl
      have hterms : ∑ j ∈ Finset.range (binLen (v 0)), diffBit j v * 2 ^ j =
          ∑ j ∈ Finset.range (binLen (v 0)), bitOf (v 0 - v 1) j * 2 ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < binLen (v 0) := Finset.mem_range.mp hj
        have hr := (hborrow_rec (v 0) (v 1) j hle).2 hj'
        rw [← hveq] at hr; rw [hr, bitOf_eq_div_mod]
      rw [hterms, sum_bitOf_mul_two_pow_of_le (binLen_mono (Nat.sub_le _ _))]
  rw [heq]; exact inCloteAlg_of_if inCloteAlg_ltNat hsubLe (.constZero 2)

theorem inCloteAlg_of_sub {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ a v - b v) := inCloteAlg_of_bin (op := (· - ·)) inCloteAlg_sub ha hb

end CloteSimulations
end Papers.lipics_mfcs_2024_10
