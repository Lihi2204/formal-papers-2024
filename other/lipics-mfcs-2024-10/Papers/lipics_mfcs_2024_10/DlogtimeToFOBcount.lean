module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CircuitModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Formulas for Powers of 2, Binary Length, and Bounded `bcount`

Provides the bounded first-order arithmetic (`FO(≤, +, ×, BIT)`) primitives needed for the
forward direction of Barrington–Immerman–Straubing (1990):
1. `isPow2EqFormula`: `y = 2 ^ t`
2. `binLenFormula`: `l = binLen x`
3. `bcountEqFormula`: `bcount x = s` on small `m`-bit domains (`x < 2 ^ m`) when an ambient bound
   `B > 2 ^ (10 * m + 1000)` is available, using chunk lookup tables and block-mask
   multiplication `P * M`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

theorem two_pow_binLen_add_one_le (n : ℕ) :
    2 ^ (binLen n + 1) ≤ (n + 2) ^ 3 := by
  have h1 : 2 ^ (binLen n + 1) ≤ 4 * (n + 2) := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hbl : 1 ≤ binLen n := binLen_pos_iff.mpr hn
      have hle := two_pow_pred_le_of_pos hn
      have hp : 2 ^ (binLen n + 1) = 4 * 2 ^ (binLen n - 1) := by
        rw [show binLen n + 1 = (binLen n - 1) + 2 by omega, pow_add]
        ring
      omega
  have h2 : 4 * (n + 2) ≤ (n + 2) ^ 3 := by
    have : 4 ≤ (n + 2) ^ 2 := by nlinarith
    nlinarith
  omega

private theorem testBit_eq_false_of_lt {x b : ℕ} (h : x < 2 ^ b) : x.testBit b = false := by
  simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]

private theorem testBit_binLen_sub_one {p : ℕ} (hp : 0 < p) :
    p.testBit (binLen p - 1) = true := by
  have hbl : 1 ≤ binLen p := binLen_pos_iff.mpr hp
  have hlo : 2 ^ (binLen p - 1) ≤ p := two_pow_pred_le_of_pos hp
  have hhi : p < 2 * 2 ^ (binLen p - 1) := by
    have h2 := lt_two_pow_binLen p
    conv_rhs at h2 => rw [show binLen p = (binLen p - 1) + 1 by omega, pow_succ']
    exact h2
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hq : p / 2 ^ (binLen p - 1) = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hlo) (by omega)
  rw [hq]

private theorem fin_cons_comp_succ {α : Type*} {m : ℕ} (x : α) (f : Fin m → α) :
    Fin.cons x f ∘ Fin.succ = f := by
  funext i; rfl

private theorem fin_ofNat_eq_succ {m k : ℕ} (hk : k + 1 < m + 2) :
    (OfNat.ofNat (k + 1) : Fin (m + 2)) = Fin.succ (OfNat.ofNat k) := by
  apply Fin.ext
  change (k + 1) % (m + 2) = (k % (m + 1)) + 1
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]

private theorem fin_cons_1 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 1) → α) :
    Fin.cons (α := fun _ ↦ α) v f 1 = f 0 := by
  rw [fin_ofNat_eq_succ (k := 0) (by omega), Fin.cons_succ]

private theorem fin_cons_2 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 2) → α) :
    Fin.cons (α := fun _ ↦ α) v f 2 = f 1 := by
  rw [fin_ofNat_eq_succ (k := 1) (by omega), Fin.cons_succ]

private theorem fin_cons_3 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 3) → α) :
    Fin.cons (α := fun _ ↦ α) v f 3 = f 2 := by
  rw [fin_ofNat_eq_succ (k := 2) (by omega), Fin.cons_succ]

private theorem fin_cons_4 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 4) → α) :
    Fin.cons (α := fun _ ↦ α) v f 4 = f 3 := by
  rw [fin_ofNat_eq_succ (k := 3) (by omega), Fin.cons_succ]

private theorem fin_cons_5 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 5) → α) :
    Fin.cons (α := fun _ ↦ α) v f 5 = f 4 := by
  rw [fin_ofNat_eq_succ (k := 4) (by omega), Fin.cons_succ]

private theorem fin_cons_6 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 6) → α) :
    Fin.cons (α := fun _ ↦ α) v f 6 = f 5 := by
  rw [fin_ofNat_eq_succ (k := 5) (by omega), Fin.cons_succ]

private theorem fin_cons_7 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 7) → α) :
    Fin.cons (α := fun _ ↦ α) v f 7 = f 6 := by
  rw [fin_ofNat_eq_succ (k := 6) (by omega), Fin.cons_succ]

private theorem fin_cons_8 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 8) → α) :
    Fin.cons (α := fun _ ↦ α) v f 8 = f 7 := by
  rw [fin_ofNat_eq_succ (k := 7) (by omega), Fin.cons_succ]

private theorem fin_cons_9 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 9) → α) :
    Fin.cons (α := fun _ ↦ α) v f 9 = f 8 := by
  rw [fin_ofNat_eq_succ (k := 8) (by omega), Fin.cons_succ]

private theorem fin_cons_10 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 10) → α) :
    Fin.cons (α := fun _ ↦ α) v f 10 = f 9 := by
  rw [fin_ofNat_eq_succ (k := 9) (by omega), Fin.cons_succ]

private theorem fin_cons_11 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 11) → α) :
    Fin.cons (α := fun _ ↦ α) v f 11 = f 10 := by
  rw [fin_ofNat_eq_succ (k := 10) (by omega), Fin.cons_succ]

private theorem fin_cons_12 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 12) → α) :
    Fin.cons (α := fun _ ↦ α) v f 12 = f 11 := by
  rw [fin_ofNat_eq_succ (k := 11) (by omega), Fin.cons_succ]

theorem pow_sum_mul_two_pow_lt {N W : ℕ} (c : ℕ → ℕ)
    (hc : ∀ d < N, c d < 2 ^ W) :
    (∑ d ∈ Finset.range N, c d * 2 ^ (d * W)) < 2 ^ (N * W) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, pow_add]
    have hlt := ih (fun d hd ↦ hc d (Nat.lt_succ_of_lt hd))
    have hcN : c N + 1 ≤ 2 ^ W := hc N (Nat.lt_succ_self N)
    calc (∑ d ∈ Finset.range N, c d * 2 ^ (d * W)) + c N * 2 ^ (N * W)
        < 2 ^ (N * W) + c N * 2 ^ (N * W) := by omega
      _ = (c N + 1) * 2 ^ (N * W) := by ring
      _ ≤ 2 ^ W * 2 ^ (N * W) := Nat.mul_le_mul_right _ hcN
      _ = 2 ^ (N * W) * 2 ^ W := mul_comm _ _

theorem testBit_sum_mul_two_pow_block {N W : ℕ} (c : ℕ → ℕ)
    (hc : ∀ d < N, c d < 2 ^ W) {d₀ b : ℕ} (hb : b < W) :
    (∑ d ∈ Finset.range N, c d * 2 ^ (d * W)).testBit (d₀ * W + b) =
      if d₀ < N then (c d₀).testBit b else false := by
  by_cases hd₀ : d₀ < N
  · simp only [hd₀, ↓reduceIte]
    have hN : N = d₀ + (1 + (N - (d₀ + 1))) := by omega
    have hsplit : ∑ d ∈ Finset.range N, c d * 2 ^ (d * W) =
        (∑ d ∈ Finset.range d₀, c d * 2 ^ (d * W)) +
        2 ^ (d₀ * W) * (c d₀ + 2 ^ W *
          ∑ j ∈ Finset.range (N - (d₀ + 1)), c (d₀ + 1 + j) * 2 ^ (j * W)) := by
      conv_lhs => rw [hN, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
      simp only [add_zero]
      rw [mul_add]
      congr 1; congr 1
      · rw [mul_comm]
      · rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : (d₀ + 1 + j) * W = d₀ * W + (W + j * W) := by ring
        rw [← add_assoc d₀ 1 j, hexp, pow_add, pow_add]
        ring
    have hlow : (∑ d ∈ Finset.range d₀, c d * 2 ^ (d * W)) < 2 ^ (d₀ * W) :=
      pow_sum_mul_two_pow_lt c (fun d hd ↦ hc d (lt_trans hd hd₀))
    rw [hsplit]
    have htb : ∀ x y : ℕ, x < 2 ^ (d₀ * W) →
        (x + 2 ^ (d₀ * W) * y).testBit (d₀ * W + b) = y.testBit b := by
      intro x y hx
      simp only [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left x y (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, zero_add]
    rw [htb _ _ hlow]
    have hmod : (c d₀ + 2 ^ W *
        ∑ j ∈ Finset.range (N - (d₀ + 1)), c (d₀ + 1 + j) * 2 ^ (j * W)).testBit b =
        (c d₀).testBit b := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ W = 2 ^ b * 2 ^ (W - b) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hb)]
      have heven : 2 ∣ 2 ^ (W - b) := dvd_pow_self 2 (by omega)
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
      obtain ⟨t, ht⟩ := heven
      rw [ht, show 2 * t * ∑ j ∈ Finset.range (N - (d₀ + 1)), c (d₀ + 1 + j) * 2 ^ (j * W) =
        2 * (t * ∑ j ∈ Finset.range (N - (d₀ + 1)), c (d₀ + 1 + j) * 2 ^ (j * W)) by ring,
        Nat.add_mul_mod_self_left]
    exact hmod
  · simp only [hd₀, ↓reduceIte]
    have hlt : (∑ d ∈ Finset.range N, c d * 2 ^ (d * W)) < 2 ^ (N * W) :=
      pow_sum_mul_two_pow_lt c hc
    have hge : N * W ≤ d₀ * W + b := by
      have : N ≤ d₀ := Nat.le_of_not_lt hd₀
      nlinarith
    have hlt2 : (∑ d ∈ Finset.range N, c d * 2 ^ (d * W)) < 2 ^ (d₀ * W + b) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge)
    exact testBit_eq_false_of_lt hlt2

/-- Bounded `ArithFormula` expressing `y = 2 ^ t`. -/
@[expose] def isPow2EqFormula {a : ℕ} (y t : ArithTerm a) : ArithFormula a :=
  .and (.lt (.const 0) y)
    (.and (.bit y t)
      (.all y (.or (.eq (.var 0) (t.relabel Fin.succ))
        (.not (.bit (y.relabel Fin.succ) (.var 0))))))

theorem eval_isPow2EqFormula {a : ℕ} (n : ℕ) (env : Fin a → ℕ) (y t : ArithTerm a) :
    (isPow2EqFormula y t).eval n env =
      decide (y.eval n env = 2 ^ (t.eval n env)) := by
  rw [Bool.eq_iff_iff]
  simp only [isPow2EqFormula, ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval_all,
    ArithFormula.eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ, Fin.cons_zero]
  constructor
  · rintro ⟨_, hbit, hall⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_two_pow]
    by_cases hk : k = t.eval n env
    · subst hk; simp [hbit]
    · have hk' : t.eval n env ≠ k := Ne.symm hk
      simp only [hk', decide_false]
      by_cases hky : k < y.eval n env
      · rcases hall k hky with h | h
        · exact absurd h hk
        · exact h
      · have hlt2 : y.eval n env < 2 ^ k := by
          have : y.eval n env < 2 ^ (y.eval n env) := Nat.lt_two_pow_self
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hky))
        exact testBit_eq_false_of_lt hlt2
  · intro heq
    rw [heq]
    refine ⟨Nat.two_pow_pos _, by simp, fun k _ ↦ ?_⟩
    by_cases hk : k = t.eval n env
    · left; exact hk
    · right; simp [Ne.symm hk]

/-- Bounded `ArithFormula` expressing `l = binLen x`. -/
@[expose] def binLenFormula {a : ℕ} (x l : ArithTerm a) : ArithFormula a :=
  .or (.and (.eq x (.const 0)) (.eq l (.const 0)))
    (.and (.lt (.const 0) x)
      (.ex (.add x (.const 1))
        (.and (.eq (l.relabel Fin.succ) (.add (.var 0) (.const 1)))
          (.ex (.add (x.relabel Fin.succ) (.const 1))
            (.and (isPow2EqFormula (.var 0) (.var 1))
              (.and (.le (.var 0) (x.relabel (Fin.succ ∘ Fin.succ)))
                (.lt (x.relabel (Fin.succ ∘ Fin.succ)) (.mul (.const 2) (.var 0)))))))))

theorem eval_binLenFormula {a : ℕ} (n : ℕ) (env : Fin a → ℕ) (x l : ArithTerm a) :
    (binLenFormula x l).eval n env = decide (l.eval n env = binLen (x.eval n env)) := by
  rw [Bool.eq_iff_iff]
  simp only [binLenFormula, ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
    eval_isPow2EqFormula, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
    fin_cons_comp_succ, Fin.cons_zero]
  set xv := x.eval n env
  set lv := l.eval n env
  constructor
  · rintro (⟨hx0, hl0⟩ | ⟨_, l', _, hl_eq, p2, _, hpow, hle, hlt⟩)
    · rw [hx0, hl0]; simp
    · change lv = l' + 1 at hl_eq
      have hpow' : p2 = 2 ^ l' := by simpa [Fin.cons_succ] using hpow
      rw [hpow'] at hle hlt
      have hbl : binLen xv = l' + 1 := by
        apply Nat.le_antisymm
        · exact binLen_le_iff.mpr (by rw [pow_succ']; exact hlt)
        · by_contra hcon
          have hle1 : binLen xv ≤ l' := by omega
          have := lt_two_pow_binLen xv
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle1
          omega
      omega
  · intro heq
    by_cases hx0 : xv = 0
    · left; exact ⟨hx0, by simpa [hx0] using heq⟩
    · right
      have hxpos : 0 < xv := Nat.pos_of_ne_zero hx0
      have hbl1 : 1 ≤ binLen xv := binLen_pos_iff.mpr hxpos
      have hx_le : binLen xv ≤ xv := binLen_le_iff.mpr Nat.lt_two_pow_self
      have hl'lt : binLen xv - 1 < xv + 1 := by omega
      have hpow_pred : 2 ^ (binLen xv - 1) < xv + 1 :=
        lt_of_le_of_lt (two_pow_pred_le_of_pos hxpos) (by omega)
      refine ⟨hxpos, binLen xv - 1, hl'lt, ?_, 2 ^ (binLen xv - 1), hpow_pred, ?_, ?_, ?_⟩
      · omega
      · rfl
      · exact two_pow_pred_le_of_pos hxpos
      · have h2 := lt_two_pow_binLen xv
        conv_rhs at h2 => rw [show binLen xv = (binLen xv - 1) + 1 by omega, pow_succ']
        exact h2

private theorem testBit_two_pow_sub_one_eq (k b : ℕ) :
    (2 ^ k - 1).testBit b = decide (b < k) := by
  by_cases hbk : b < k
  · simp only [hbk, decide_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hd1 : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hposk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hposb : 0 < 2 ^ b := Nat.two_pow_pos _
    have h1b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hposkb : 1 ≤ 2 ^ (k - b) := Nat.one_le_two_pow
    have heven : 2 ∣ 2 ^ (k - b) := dvd_pow_self 2 (by omega)
    have heq : 2 ^ k - 1 = (2 ^ b - 1) + 2 ^ b * (2 ^ (k - b) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← hd1]
      have hbk_le : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [heq, Nat.add_mul_div_left _ _ hposb, Nat.div_eq_of_lt (by omega), zero_add]
    omega
  · simp only [hbk, decide_false]
    have hlt : 2 ^ k - 1 < 2 ^ b := by
      have := Nat.two_pow_pos k
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hbk)
      omega
    exact testBit_eq_false_of_lt hlt

private theorem eq_add_two_pow_decomp_of_bit_false {u k : ℕ}
    (hlo : ∀ b < k, u.testBit b = true) (huk : u.testBit k = false) :
    u = (2 ^ k - 1) + 2 ^ (k + 1) * (u / 2 ^ (k + 1)) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hbk : b < k
  · rw [hlo b hbk]
    have hpow : 2 ^ (k + 1) = 2 ^ b * 2 ^ (k + 1 - b) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hdvd : 2 ∣ 2 ^ (k + 1 - b) := dvd_pow_self 2 (by omega)
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, show 2 * t * (u / (2 ^ b * (2 * t))) = 2 * (t * (u / (2 ^ b * (2 * t)))) by ring,
      Nat.add_mul_mod_self_left]
    simpa [Nat.testBit_eq_decide_div_mod_eq, hbk] using
      (testBit_two_pow_sub_one_eq k b).symm
  · by_cases hbeq : b = k
    · subst hbeq; rw [huk]
      symm
      simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
      have hposb : 0 < 2 ^ b := Nat.two_pow_pos _
      rw [pow_succ', show 2 * 2 ^ b * (u / (2 * 2 ^ b)) =
        2 ^ b * (2 * (u / (2 * 2 ^ b))) by ring, Nat.add_mul_div_left _ _ hposb,
        Nat.div_eq_of_lt (by omega), zero_add]
      omega
    · have he1 : k + 1 ≤ b := by omega
      have hlt1 : 2 ^ k - 1 < 2 ^ (k + 1) := by
        rw [pow_succ']; have := Nat.two_pow_pos k; omega
      have hexp : 2 ^ b = 2 ^ (k + 1) * 2 ^ (b - (k + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le he1]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      simp only [hexp, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt1, zero_add]

private theorem testBit_add_two_pow_of_bit_false {p j b : ℕ} (hpbj : p.testBit j = false) :
    (p + 2 ^ j).testBit b = (p.testBit b || decide (b = j)) := by
  have hp_eq : p = p % 2 ^ j + 2 ^ (j + 1) * (p / 2 ^ (j + 1)) := by
    have hmod : p % 2 ^ (j + 1) = p % 2 ^ j := by
      have : (p / 2 ^ j) % 2 = 0 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using hpbj
      rw [pow_succ, Nat.mod_mul, this]; simp
    have := Nat.div_add_mod p (2 ^ (j + 1))
    omega
  by_cases hlt : b < j
  · have hd : 2 ^ j = 2 ^ b * 2 ^ (j - b) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have heven : 2 ∣ 2 ^ (j - b) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := heven
    have hbj : b ≠ j := by omega
    simp only [hbj, decide_false, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
    have hsum : p + 2 ^ j = 2 ^ b * (2 * t) + p := by rw [hd, ht]; ring
    rw [hsum, Nat.mul_add_div (Nat.two_pow_pos b), Nat.add_mod, Nat.mul_mod_right,
      zero_add, Nat.mod_mod]
  · by_cases heq : b = j
    · subst heq
      simp only [decide_true, Bool.or_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have hlt1 : p % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
      have hstep : p + 2 ^ b = p % 2 ^ b + 2 ^ b * (1 + 2 * (p / 2 ^ (b + 1))) := by
        conv_lhs => rw [hp_eq]
        rw [pow_succ']
        ring
      rw [hstep, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hlt1, zero_add]
      omega
    · have hgt : j + 1 ≤ b := by omega
      have hlt1 : p % 2 ^ j + 2 ^ j < 2 ^ (j + 1) := by
        have := Nat.mod_lt p (Nat.two_pow_pos j); rw [pow_succ']; omega
      have hlt2 : p % 2 ^ j < 2 ^ (j + 1) :=
        lt_trans (Nat.mod_lt _ (Nat.two_pow_pos j))
          (by rw [pow_succ']; have := Nat.two_pow_pos j; omega)
      have hexp : 2 ^ b = 2 ^ (j + 1) * 2 ^ (b - (j + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hgt]
      have hbj : b ≠ j := by omega
      simp only [hbj, decide_false, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
      have hp1 : p + 2 ^ j = (p % 2 ^ j + 2 ^ j) + 2 ^ (j + 1) * (p / 2 ^ (j + 1)) := by
        conv_lhs => rw [hp_eq]
        ring
      conv_lhs => rw [hp1]; simp only [hexp, ← Nat.div_div_eq_div_mul]
      conv_rhs => rw [hp_eq]; simp only [hexp, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt1, zero_add,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt2, zero_add]

private theorem bcount_add_two_pow_of_bit_false {p j : ℕ} (hpbj : p.testBit j = false) :
    bcount (p + 2 ^ j) = bcount p + 1 := by
  have hbl : binLen p ≤ binLen (p + 2 ^ j) := binLen_mono (Nat.le_add_right _ _)
  dsimp [bcount]
  rw [Finset.sum_subset (Finset.range_mono hbl) (fun x _ hx ↦ by
    rw [Finset.mem_range] at hx; exact bitOf_eq_zero_of_ge (by omega))]
  have hjmem : j ∈ Finset.range (binLen (p + 2 ^ j)) := by
    rw [Finset.mem_range]
    by_contra hcon
    have hle : binLen (p + 2 ^ j) ≤ j := Nat.le_of_not_lt hcon
    have := lt_two_pow_binLen (p + 2 ^ j)
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle
    have : 2 ^ j ≤ p + 2 ^ j := Nat.le_add_left _ _
    omega
  have hdiff : ∀ x ∈ Finset.range (binLen (p + 2 ^ j)),
      bitOf (p + 2 ^ j) x = bitOf p x + (if x = j then 1 else 0) := by
    intro x _
    have h1 := testBit_add_two_pow_of_bit_false (b := x) hpbj
    by_cases hxj : x = j
    · subst hxj
      have hbit1 : (p + 2 ^ x).testBit x = true := by rw [h1]; simp
      simp [bitOf, hpbj, hbit1]
    · simp [bitOf, h1, hxj]
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hjmem]

/-- Helper asserting `v = u + 1` in binary over `W` bits when `u, v < 2^W`. -/
@[expose] def slotIncFormula {a : ℕ} (tbl W p1 p2 : ArithTerm a) : ArithFormula a :=
  .ex W
    (.and
      (.all (.var 0)
        (.and (.bit (tbl.relabel (Fin.succ ∘ Fin.succ))
            (.add (.mul (p1.relabel (Fin.succ ∘ Fin.succ)) (W.relabel (Fin.succ ∘ Fin.succ)))
              (.var 0)))
          (.not (.bit (tbl.relabel (Fin.succ ∘ Fin.succ))
            (.add (.mul (p2.relabel (Fin.succ ∘ Fin.succ)) (W.relabel (Fin.succ ∘ Fin.succ)))
              (.var 0))))))
      (.and
        (.not (.bit (tbl.relabel Fin.succ)
          (.add (.mul (p1.relabel Fin.succ) (W.relabel Fin.succ)) (.var 0))))
        (.and
          (.bit (tbl.relabel Fin.succ)
            (.add (.mul (p2.relabel Fin.succ) (W.relabel Fin.succ)) (.var 0)))
          (.all (W.relabel Fin.succ)
            (.or (.le (.var 0) (.var 1))
              (.or
                (.and (.bit (tbl.relabel (Fin.succ ∘ Fin.succ))
                    (.add (.mul (p2.relabel (Fin.succ ∘ Fin.succ))
                      (W.relabel (Fin.succ ∘ Fin.succ))) (.var 0)))
                  (.bit (tbl.relabel (Fin.succ ∘ Fin.succ))
                    (.add (.mul (p1.relabel (Fin.succ ∘ Fin.succ))
                      (W.relabel (Fin.succ ∘ Fin.succ))) (.var 0))))
                (.and
                  (.not (.bit (tbl.relabel (Fin.succ ∘ Fin.succ))
                    (.add (.mul (p2.relabel (Fin.succ ∘ Fin.succ))
                      (W.relabel (Fin.succ ∘ Fin.succ))) (.var 0))))
                  (.not (.bit (tbl.relabel (Fin.succ ∘ Fin.succ))
                    (.add (.mul (p1.relabel (Fin.succ ∘ Fin.succ))
                      (W.relabel (Fin.succ ∘ Fin.succ))) (.var 0)))))))))))

private theorem eval_slotIncFormula {a : ℕ} (n : ℕ) (env : Fin a → ℕ)
    (tbl W p1 p2 : ArithTerm a) (u v : ℕ) (hu : u < 2 ^ (W.eval n env))
    (hv : v < 2 ^ (W.eval n env))
    (hu_bits : ∀ b < W.eval n env, (tbl.eval n env).testBit (p1.eval n env * W.eval n env + b) =
      u.testBit b)
    (hv_bits : ∀ b < W.eval n env, (tbl.eval n env).testBit (p2.eval n env * W.eval n env + b) =
      v.testBit b) :
    (slotIncFormula tbl W p1 p2).eval n env = decide (v = u + 1) := by
  rw [Bool.eq_iff_iff]
  simp only [slotIncFormula, ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_all,
    ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc, fin_cons_comp_succ,
    Fin.cons_zero, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  set Wv := W.eval n env
  set p1v := p1.eval n env
  set p2v := p2.eval n env
  set tv := tbl.eval n env
  have hiff : (∃ k < Wv,
      (∀ b < k, u.testBit b = true ∧ v.testBit b = false) ∧
      u.testBit k = false ∧ v.testBit k = true ∧
      (∀ b < Wv, k < b → v.testBit b = u.testBit b)) ↔ v = u + 1 := by
    have hsucc_testBit : ∀ u' k b : ℕ, (2 ^ k + 2 ^ (k + 1) * u').testBit b =
        if b < k then false else if b = k then true else u'.testBit (b - (k + 1)) := by
      intro u' k b
      by_cases hbk : b < k
      · simp only [hbk, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        have hd1 : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hd2 : 2 ^ (k + 1) = 2 ^ b * 2 ^ (k + 1 - b) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hd1, hd2, mul_assoc (2 ^ b), ← mul_add, Nat.mul_div_right _ (Nat.two_pow_pos _)]
        have he1 : 2 ∣ 2 ^ (k - b) := dvd_pow_self 2 (by omega)
        have he2 : 2 ∣ 2 ^ (k + 1 - b) := dvd_pow_self 2 (by omega)
        obtain ⟨t1, ht1⟩ := he1
        obtain ⟨t2, ht2⟩ := he2
        rw [ht1, ht2, show 2 * t1 + 2 * t2 * u' = 2 * (t1 + t2 * u') by ring]
        omega
      · by_cases hbeq : b = k
        · subst hbeq
          simp only [lt_self_iff_false, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq,
            decide_eq_true_eq]
          rw [pow_succ', show 2 ^ b + 2 * 2 ^ b * u' = 2 ^ b * (1 + 2 * u') by ring,
            Nat.mul_div_right _ (Nat.two_pow_pos _)]
          omega
        · have he1 : k + 1 ≤ b := by omega
          simp only [hbk, hbeq, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
          have hexp : 2 ^ b = 2 ^ (k + 1) * 2 ^ (b - (k + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le he1]
          have hlt1 : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ']; have := Nat.two_pow_pos k; omega
          rw [hexp, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt1, zero_add]
    constructor
    · rintro ⟨k, hk, hlo, huk, hvk, hhi⟩
      have hu_eq := eq_add_two_pow_decomp_of_bit_false (fun b hb ↦ (hlo b hb).1) huk
      have hu1_eq : u + 1 = 2 ^ k + 2 ^ (k + 1) * (u / 2 ^ (k + 1)) := by
        have := Nat.one_le_two_pow (n := k)
        conv_lhs => rw [hu_eq]
        omega
      apply Nat.eq_of_testBit_eq
      intro b
      rw [hu1_eq, hsucc_testBit]
      by_cases hbk : b < k
      · simp [hbk, (hlo b hbk).2]
      · by_cases hbeq : b = k
        · subst hbeq; simp [hvk]
        · have hklt : k < b := by omega
          simp only [hbk, hbeq, ↓reduceIte]
          have he1 : k + 1 ≤ b := by omega
          have hsub : (u / 2 ^ (k + 1)).testBit (b - (k + 1)) = u.testBit b := by
            simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← pow_add,
              Nat.add_sub_of_le he1]
          rw [hsub]
          by_cases hbW : b < Wv
          · exact hhi b hbW hklt
          · have hgeW : Wv ≤ b := Nat.le_of_not_lt hbW
            have hvb : v.testBit b = false :=
              testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hgeW))
            have hub : u.testBit b = false :=
              testBit_eq_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hgeW))
            rw [hvb, hub]
    · intro hvu
      subst hvu
      have hex : ∃ k < Wv, u.testBit k = false := by
        by_contra hcon
        push Not at hcon
        have hall1 : ∀ b < Wv, u.testBit b = true := fun b hb ↦ by
          cases htb : u.testBit b
          · exact absurd htb (hcon b hb)
          · rfl
        have hueq : u = 2 ^ Wv - 1 := by
          apply Nat.eq_of_testBit_eq
          intro b
          rw [testBit_two_pow_sub_one_eq]
          by_cases hb : b < Wv
          · simp [hb, hall1 b hb]
          · simp only [hb, decide_false]
            exact testBit_eq_false_of_lt
              (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))
        omega
      let k := Nat.find hex
      have hk_spec : k < Wv ∧ u.testBit k = false := Nat.find_spec hex
      have hk_min : ∀ b < k, u.testBit b = true := fun b hb ↦ by
        by_contra hnb
        exact absurd ⟨lt_trans hb hk_spec.1, Bool.eq_false_iff.mpr hnb⟩ (Nat.find_min hex hb)
      have hu_eq := eq_add_two_pow_decomp_of_bit_false hk_min hk_spec.2
      have hu1_eq : u + 1 = 2 ^ k + 2 ^ (k + 1) * (u / 2 ^ (k + 1)) := by
        have := Nat.one_le_two_pow (n := k)
        conv_lhs => rw [hu_eq]
        omega
      refine ⟨k, hk_spec.1, fun b hb ↦ ⟨hk_min b hb, ?_⟩, hk_spec.2, ?_, fun b _ hkb ↦ ?_⟩
      · rw [hu1_eq, hsucc_testBit]; simp [hb]
      · rw [hu1_eq, hsucc_testBit]; simp
      · rw [hu1_eq, hsucc_testBit]
        simp only [show ¬(b < k) by omega, show b ≠ k by omega, ↓reduceIte]
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← pow_add,
          Nat.add_sub_of_le (by omega : k + 1 ≤ b)]
  rw [← hiff]
  constructor
  · rintro ⟨k, hk, hlo, huk, hvk, hhi⟩
    refine ⟨k, hk, fun b hb ↦ ?_, ?_, ?_, fun b hb hkb ↦ ?_⟩
    · have := hlo b hb
      rwa [hu_bits b (lt_trans hb hk), hv_bits b (lt_trans hb hk)] at this
    · rwa [← hu_bits k hk]
    · rwa [← hv_bits k hk]
    · rcases hhi b hb with hle | hbits
      · change b ≤ k at hle; omega
      · rw [hv_bits b hb, hu_bits b hb] at hbits
        rcases hbits with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rintro ⟨k, hk, hlo, huk, hvk, hhi⟩
    refine ⟨k, hk, fun b hb ↦ ?_, ?_, ?_, fun b hb ↦ ?_⟩
    · have := hlo b hb
      rwa [← hu_bits b (lt_trans hb hk), ← hv_bits b (lt_trans hb hk)] at this
    · rwa [hu_bits k hk]
    · rwa [hv_bits k hk]
    · by_cases hle : b ≤ k
      · left; simpa [Fin.cons_succ] using hle
      · right
        have heq := hhi b hb (by omega)
        rw [hv_bits b hb, hu_bits b hb]
        cases hvb : v.testBit b <;> cases hub : u.testBit b
        · right; exact ⟨rfl, rfl⟩
        · rw [hvb, hub] at heq; cases heq
        · rw [hvb, hub] at heq; cases heq
        · left; exact ⟨rfl, rfl⟩

/-- Small-domain population count formula `bcount x = s` for `x < 2 ^ m` whenever `B` dominates
`2 ^ (10 * m + 1000)` and `m ≥ 1`. Quantifies chunk size `r`, slot width `W`, chunk count `q`,
power witnesses, lookup table `tbl`, packed chunk counts `P`, and ones-mask `M` below `B`. -/
@[expose] def bcountEqFormula {a : ℕ} (B x s m : ArithTerm a) : ArithFormula a :=
  let f10 : Fin a → Fin (a + 10) :=
    fun i ↦ (((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ).succ
  let r := ArithTerm.var (9 : Fin (a + 10))
  let W := ArithTerm.var (8 : Fin (a + 10))
  let q := ArithTerm.var (7 : Fin (a + 10))
  let q' := ArithTerm.var (6 : Fin (a + 10))
  let powR := ArithTerm.var (5 : Fin (a + 10))
  let powW := ArithTerm.var (4 : Fin (a + 10))
  let powQ := ArithTerm.var (3 : Fin (a + 10))
  let tbl := ArithTerm.var (2 : Fin (a + 10))
  let P := ArithTerm.var (1 : Fin (a + 10))
  let M := ArithTerm.var (0 : Fin (a + 10))
  let x10 := x.relabel f10
  let s10 := s.relabel f10
  let m10 := m.relabel f10
  let cTbl0 : ArithFormula (a + 10) :=
    .all W (.not (.bit (tbl.relabel Fin.succ) (.var 0)))
  let cTblStep : ArithFormula (a + 10) :=
    .all powR
      (.all (r.relabel Fin.succ)
        (.all (powR.relabel (Fin.succ ∘ Fin.succ))
          (.or (.not (.and (isPow2EqFormula (.var 0) (.var 1))
                 (.not (.bit (.var 2) (.var 1)))))
            (slotIncFormula
              (tbl.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
              (W.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
              (.var 2) (.add (.var 2) (.var 0))))))
  let cP : ArithFormula (a + 10) :=
    .all q
      (.all (powR.relabel Fin.succ)
        (.or
          (.not (.all (r.relabel (Fin.succ ∘ Fin.succ))
            (.or
              (.and (.bit (.var 1) (.var 0))
                (.bit (x10.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
                  (.add (.mul (.var 2) (r.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ)))
                    (.var 0))))
              (.and (.not (.bit (.var 1) (.var 0)))
                (.not (.bit (x10.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
                  (.add (.mul (.var 2) (r.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ)))
                    (.var 0))))))))
          (.all (W.relabel (Fin.succ ∘ Fin.succ))
            (.or
              (.and (.bit (P.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
                  (.add (.mul (.var 2) (W.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))) (.var 0)))
                (.bit (tbl.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
                  (.add (.mul (.var 1) (W.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))) (.var 0))))
              (.and (.not (.bit (P.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
                  (.add (.mul (.var 2) (W.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))) (.var 0))))
                (.not (.bit (tbl.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
                  (.add (.mul (.var 1) (W.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ)))
                    (.var 0)))))))))
  let cM : ArithFormula (a + 10) :=
    .all q
      (.all (W.relabel Fin.succ)
        (.or
          (.and (.bit (M.relabel (Fin.succ ∘ Fin.succ))
              (.add (.mul (.var 1) (W.relabel (Fin.succ ∘ Fin.succ))) (.var 0)))
            (.eq (.var 0) (.const 0)))
          (.and (.not (.bit (M.relabel (Fin.succ ∘ Fin.succ))
              (.add (.mul (.var 1) (W.relabel (Fin.succ ∘ Fin.succ))) (.var 0))))
            (.not (.eq (.var 0) (.const 0))))))
  let cPM : ArithFormula (a + 10) :=
    .all W
      (.or
        (.and (.bit (.mul (P.relabel Fin.succ) (M.relabel Fin.succ))
            (.add (.mul (q'.relabel Fin.succ) (W.relabel Fin.succ)) (.var 0)))
          (.bit (s10.relabel Fin.succ) (.var 0)))
        (.and (.not (.bit (.mul (P.relabel Fin.succ) (M.relabel Fin.succ))
            (.add (.mul (q'.relabel Fin.succ) (W.relabel Fin.succ)) (.var 0))))
          (.not (.bit (s10.relabel Fin.succ) (.var 0)))))
  let body : ArithFormula (a + 10) :=
    .and (.le (.const 1) r)
    (.and (.le r (.add m10 (.const 1)))
    (.and (.eq q (.add q' (.const 1)))
    (.and (.le m10 (.mul q r))
    (.and (.lt (.mul q r) powW)
    (.and (.lt s10 powW)
    (.and (isPow2EqFormula powR r)
    (.and (isPow2EqFormula powW W)
    (.and (isPow2EqFormula powQ (.mul q W))
    (.and (.lt P powQ)
    (.and (.lt M powQ)
    (.and cTbl0 (.and cTblStep (.and cP (.and cM cPM))))))))))))))
  let B1 := B.relabel Fin.succ
  let B2 := B1.relabel Fin.succ
  let B3 := B2.relabel Fin.succ
  let B4 := B3.relabel Fin.succ
  let B5 := B4.relabel Fin.succ
  let B6 := B5.relabel Fin.succ
  let B7 := B6.relabel Fin.succ
  let B8 := B7.relabel Fin.succ
  let B9 := B8.relabel Fin.succ
  .ex B (.ex B1 (.ex B2 (.ex B3 (.ex B4 (.ex B5 (.ex B6 (.ex B7 (.ex B8 (.ex B9 body)))))))))

private theorem bcount_chunk_sum {x m r q : ℕ} (hx : x < 2 ^ m) (hmq : m ≤ q * r) :
    bcount x = ∑ i ∈ Finset.range q,
      bcount (∑ j ∈ Finset.range r, (if x.testBit (i * r + j) then 1 else 0) * 2 ^ j) := by
  have h1 : ∀ i, bcount (∑ j ∈ Finset.range r,
      (if x.testBit (i * r + j) then 1 else 0) * 2 ^ j) =
      ∑ j ∈ Finset.range r, if x.testBit (i * r + j) then 1 else 0 := by
    intro i
    let d : ℕ → ℕ := fun j ↦ if x.testBit (i * r + j) then 1 else 0
    have hd : ∀ j, d j ≤ 1 := fun j ↦ by dsimp [d]; split_ifs <;> omega
    have hsum_lt : (∑ j ∈ Finset.range r, d j * 2 ^ j) < 2 ^ r := by
      have := pow_sum_mul_two_pow_lt (N := r) (W := 1) d (fun j _ ↦ by
        dsimp [d]; split_ifs <;> omega)
      simpa using this
    have hbl : binLen (∑ j ∈ Finset.range r, d j * 2 ^ j) ≤ r := binLen_le_iff.mpr hsum_lt
    have hsub := Finset.sum_subset (f := fun j ↦ bitOf (∑ j ∈ Finset.range r, d j * 2 ^ j) j)
      (Finset.range_mono hbl) (fun j _ hj ↦ by
        rw [Finset.mem_range] at hj
        exact bitOf_eq_zero_of_ge (Nat.le_of_not_lt hj))
    dsimp only [bcount]
    change ∑ j ∈ Finset.range (binLen (∑ j ∈ Finset.range r, d j * 2 ^ j)),
      bitOf (∑ j ∈ Finset.range r, d j * 2 ^ j) j = _
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hbo := LayeredCircuit.bitOf_sum_mul_two_pow r d hd j
    simp only [hj, ↓reduceIte] at hbo
    exact hbo
  simp only [h1]
  have hxm : binLen x ≤ m := binLen_le_iff.mpr hx
  have hbc : bcount x = ∑ k ∈ Finset.range (q * r), if x.testBit k then 1 else 0 := by
    dsimp only [bcount]
    rw [Finset.sum_subset (Finset.range_mono (le_trans hxm hmq)) (fun k _ hk ↦ by
      rw [Finset.mem_range] at hk
      exact bitOf_eq_zero_of_ge (by omega))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [bitOf]
  rw [hbc]
  clear h1 hbc hxm hx hmq
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

private theorem pm_convolution_eq {q W : ℕ} (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range q, f i * 2 ^ (i * W)) * (∑ i ∈ Finset.range q, 1 * 2 ^ (i * W)) =
      ∑ d ∈ Finset.range (2 * q),
        (∑ i ∈ Finset.range q, if d - i < q ∧ i ≤ d then f i else 0) * 2 ^ (d * W) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, one_mul]
  calc ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, f i * 2 ^ (i * W) * 2 ^ (j * W)
      = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, f i * 2 ^ ((i + j) * W) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← pow_add, add_mul]
    _ = ∑ i ∈ Finset.range q, ∑ d ∈ Finset.range (2 * q),
          (if d - i < q ∧ i ≤ d then f i else 0) * 2 ^ (d * W) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have h2q : 2 * q = (i + q) + (q - i) := by omega
        conv_rhs => rw [h2q, Finset.sum_range_add, Finset.sum_range_add]
        have hzero1 : ∑ d ∈ Finset.range i,
            (if d - i < q ∧ i ≤ d then f i else 0) * 2 ^ (d * W) = 0 :=
          Finset.sum_eq_zero fun d hd ↦ by
            rw [Finset.mem_range] at hd
            simp [show ¬(d - i < q ∧ i ≤ d) by omega]
        have hzero2 : ∑ x ∈ Finset.range (q - i),
            (if i + q + x - i < q ∧ i ≤ i + q + x then f i else 0) *
              2 ^ ((i + q + x) * W) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            simp [show ¬(i + q + x - i < q ∧ i ≤ i + q + x) by omega]
        rw [hzero1, hzero2, zero_add, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [Nat.add_sub_cancel_left, hj, Nat.le_add_right, and_self, ↓reduceIte]
    _ = ∑ d ∈ Finset.range (2 * q),
          (∑ i ∈ Finset.range q, if d - i < q ∧ i ≤ d then f i else 0) * 2 ^ (d * W) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_mul]

private theorem fin_cons_comp_succ10 {α : Type*} {a : ℕ}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : α) (env : Fin a → α) :
    Fin.cons v0 (Fin.cons v1 (Fin.cons v2 (Fin.cons v3 (Fin.cons v4
      (Fin.cons v5 (Fin.cons v6 (Fin.cons v7 (Fin.cons v8 (Fin.cons v9 env))))))))) ∘
      (fun i : Fin a ↦ (((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ).succ) =
    env := by
  funext i; rfl

theorem eval_bcountEqFormula {a : ℕ} (n : ℕ) (env : Fin a → ℕ)
    (B x s m : ArithTerm a)
    (hx : x.eval n env < 2 ^ (m.eval n env))
    (hm1 : 1 ≤ m.eval n env)
    (hB : 2 ^ (10 * m.eval n env + 1000) < B.eval n env) :
    (bcountEqFormula B x s m).eval n env =
      decide (bcount (x.eval n env) = s.eval n env) := by
  set Bv := B.eval n env
  set xv := x.eval n env
  set sv := s.eval n env
  set mv := m.eval n env
  rw [Bool.eq_iff_iff]
  constructor
  · intro hev
    simp only [bcountEqFormula, ArithFormula.eval] at hev
    simp only [ArithTerm.eval_relabel, fin_cons_comp_succ, decide_eq_true_eq] at hev
    rcases hev with ⟨rv, _, Wv, _, qv, _, qv', _, powRv, _, powWv, _, powQv, _,
      tblv, _, Pv, _, Mv, _, hev⟩
    simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval_all,
      eval_isPow2EqFormula, ArithFormula.eval, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hev
    simp only [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
      fin_cons_comp_succ, fin_cons_comp_succ10, Fin.cons_zero] at hev
    simp only [Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5,
      fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9] at hev
    rcases hev with ⟨hr1, _, hqq', hmqr, hqrW, hsW, hpowR, hpowW, hpowQ, hPQ, hMQ,
      htbl0, htblStep, hPspec, hMspec, hPMspec⟩
    let slotTbl : ℕ → ℕ := fun p ↦
      ∑ b ∈ Finset.range Wv, (if tblv.testBit (p * Wv + b) then 1 else 0) * 2 ^ b
    have hslotTbl_lt : ∀ p, slotTbl p < 2 ^ Wv := fun p ↦ by
      dsimp only [slotTbl]
      have := pow_sum_mul_two_pow_lt (N := Wv) (W := 1)
        (fun b ↦ if tblv.testBit (p * Wv + b) then 1 else 0) (fun _ _ ↦ by split_ifs <;> omega)
      simpa using this
    have hslotTbl_bit : ∀ p b, b < Wv → (slotTbl p).testBit b = tblv.testBit (p * Wv + b) :=
      fun p b hb ↦ by
        dsimp only [slotTbl]
        have := LayeredCircuit.bitOf_sum_mul_two_pow Wv
          (fun b ↦ if tblv.testBit (p * Wv + b) then 1 else 0)
          (fun _ ↦ by split_ifs <;> omega) b
        simp only [hb, ↓reduceIte, bitOf] at this
        cases htb : tblv.testBit (p * Wv + b) <;> cases hsb : (slotTbl p).testBit b <;>
          simp_all [slotTbl]
    have htbl_0 : slotTbl 0 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < Wv
      · rw [hslotTbl_bit 0 b hb]
        simpa [Nat.zero_mul, zero_add] using htbl0 b hb
      · simp [testBit_eq_false_of_lt (lt_of_lt_of_le (hslotTbl_lt 0)
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))]
    have htbl_step : ∀ p < 2 ^ rv, ∀ j < rv, p.testBit j = false →
        slotTbl (p + 2 ^ j) = slotTbl p + 1 := by
      intro p hp j hj hbj
      have hp' : p < powRv := hpowR ▸ hp
      have hpowJ : 2 ^ j < powRv := by
        rw [hpowR]; exact Nat.pow_lt_pow_right (by omega) hj
      have hstep := htblStep p hp' j hj (2 ^ j) hpowJ
      rcases hstep with hbad | hinc
      · simp [hbj, decide_true] at hbad
      · have hinc' := hinc
        rw [eval_slotIncFormula _ _ _ _ _ _ (slotTbl p) (slotTbl (p + 2 ^ j))
          (by simpa [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
            fin_cons_comp_succ, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
            fin_cons_11] using hslotTbl_lt p)
          (by simpa [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
            fin_cons_comp_succ, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
            fin_cons_11] using hslotTbl_lt (p + 2 ^ j))] at hinc'
        · exact of_decide_eq_true (by
            simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
              fin_cons_4, fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9,
              fin_cons_10, fin_cons_11] using hinc')
        · intro b hb
          simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10, fin_cons_11]
            using (hslotTbl_bit p b (by simpa [ArithTerm.eval, ArithTerm.eval_relabel,
              ← Function.comp_assoc, fin_cons_comp_succ, Fin.cons_zero, fin_cons_1, fin_cons_2,
              fin_cons_3, fin_cons_4, fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9,
              fin_cons_10, fin_cons_11] using hb)).symm
        · intro b hb
          simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10, fin_cons_11]
            using (hslotTbl_bit (p + 2 ^ j) b (by simpa [ArithTerm.eval, ArithTerm.eval_relabel,
              ← Function.comp_assoc, fin_cons_comp_succ, Fin.cons_zero, fin_cons_1, fin_cons_2,
              fin_cons_3, fin_cons_4, fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9,
              fin_cons_10, fin_cons_11] using hb)).symm
    have htbl_exact : ∀ k p, p < 2 ^ rv → bcount p = k → slotTbl p = k := by
      intro k
      induction k with
      | zero =>
        intro p _ hbc
        have hp0 : p = 0 := by
          by_contra hne
          have hpos : 0 < p := Nat.pos_of_ne_zero hne
          have hb1 : 1 ≤ binLen p := binLen_pos_iff.mpr hpos
          have htop : bitOf p (binLen p - 1) = 1 := by simp [bitOf, testBit_binLen_sub_one hpos]
          have hmem : binLen p - 1 ∈ Finset.range (binLen p) := Finset.mem_range.mpr (by omega)
          have hge : bitOf p (binLen p - 1) ≤ bcount p :=
            Finset.single_le_sum (f := fun j ↦ bitOf p j) (fun _ _ ↦ Nat.zero_le _) hmem
          omega
        subst hp0; exact htbl_0
      | succ k ih =>
        intro p hp hbc
        have hpne : p ≠ 0 := by intro h0; subst h0; simp [bcount] at hbc
        have hpos : 0 < p := Nat.pos_of_ne_zero hpne
        have hex : ∃ j < rv, p.testBit j = true := by
          refine ⟨binLen p - 1, ?_, testBit_binLen_sub_one hpos⟩
          have : binLen p ≤ rv := binLen_le_iff.mpr hp
          have := binLen_pos_iff.mpr hpos
          omega
        rcases hex with ⟨j, hj, hbj⟩
        let p0 := p - 2 ^ j
        have hp0_lt : 2 ^ j ≤ p := Nat.ge_two_pow_of_testBit hbj
        have hp0_add : p0 + 2 ^ j = p := Nat.sub_add_cancel hp0_lt
        have hp0_bit : p0.testBit j = false := by
          simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
          have h1 : p / 2 ^ j = (p - 2 ^ j) / 2 ^ j + 1 := by
            conv_lhs => rw [← hp0_add, Nat.add_div_right _ (Nat.two_pow_pos j)]
          have h2 : (p / 2 ^ j) % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using hbj
          rw [h1] at h2; dsimp [p0]; omega
        have hbc0 : bcount p = bcount p0 + 1 := by
          rw [← hp0_add]; exact bcount_add_two_pow_of_bit_false hp0_bit
        have hstep := htbl_step p0 (lt_of_le_of_lt (Nat.sub_le _ _) hp) j hj hp0_bit
        rw [hp0_add] at hstep
        rw [hstep, ih p0 (lt_of_le_of_lt (Nat.sub_le _ _) hp) (by omega)]
    let chunk : ℕ → ℕ := fun i ↦
      ∑ j ∈ Finset.range rv, (if xv.testBit (i * rv + j) then 1 else 0) * 2 ^ j
    have hchunk_lt : ∀ i, chunk i < 2 ^ rv := fun i ↦ by
      dsimp only [chunk]
      have := pow_sum_mul_two_pow_lt (N := rv) (W := 1)
        (fun j ↦ if xv.testBit (i * rv + j) then 1 else 0) (fun _ _ ↦ by split_ifs <;> omega)
      simpa using this
    have hchunk_bit : ∀ i j, j < rv → (chunk i).testBit j = xv.testBit (i * rv + j) :=
      fun i j hj ↦ by
        dsimp only [chunk]
        have := LayeredCircuit.bitOf_sum_mul_two_pow rv
          (fun j ↦ if xv.testBit (i * rv + j) then 1 else 0)
          (fun _ ↦ by split_ifs <;> omega) j
        simp only [hj, ↓reduceIte, bitOf] at this
        cases htb : xv.testBit (i * rv + j) <;> cases hcb : (chunk i).testBit j <;>
          simp_all [chunk]
    have hP_eq : Pv = ∑ i ∈ Finset.range qv, bcount (chunk i) * 2 ^ (i * Wv) := by
      have hbc_lt : ∀ i < qv, bcount (chunk i) < 2 ^ Wv := fun i _ ↦ by
        have h1 : bcount (chunk i) ≤ rv := by
          have := binLen_le_iff.mpr (hchunk_lt i)
          calc bcount (chunk i) ≤ binLen (chunk i) := by
                dsimp [bcount]
                calc ∑ j ∈ Finset.range (binLen (chunk i)), bitOf (chunk i) j
                    ≤ ∑ _ ∈ Finset.range (binLen (chunk i)), 1 :=
                      Finset.sum_le_sum fun _ _ ↦ bitOf_le_one _ _
                  _ = binLen (chunk i) := by simp
            _ ≤ rv := this
        have : rv ≤ qv * rv := Nat.le_mul_of_pos_left rv (by omega)
        have : qv * rv < 2 ^ Wv := hpowW ▸ hqrW
        omega
      apply Nat.eq_of_testBit_eq
      intro idx
      by_cases hidx : idx < qv * Wv
      · have hWvpos : 0 < Wv := by
          by_contra h0; have : Wv = 0 := by omega
          subst this; simp at hpowW; omega
        let i := idx / Wv
        let b := idx % Wv
        have hiq : i < qv := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hbW : b < Wv := Nat.mod_lt idx hWvpos
        have hidx_eq : idx = i * Wv + b := by rw [mul_comm]; exact (Nat.div_add_mod idx Wv).symm
        rw [hidx_eq, testBit_sum_mul_two_pow_block (fun i ↦ bcount (chunk i)) hbc_lt hbW]
        simp only [hiq, ↓reduceIte]
        have hch_lt_R : chunk i < powRv := hpowR ▸ hchunk_lt i
        have hP1 := hPspec i hiq (chunk i) hch_lt_R
        rcases hP1 with hbad | hP2
        · exfalso
          rw [decide_eq_false_iff_not] at hbad
          apply hbad
          intro j hj
          rw [hchunk_bit i j hj]
          cases xv.testBit (i * rv + j) <;> simp
        · have hP2' := hP2 b hbW
          have htbl_val : slotTbl (chunk i) = bcount (chunk i) :=
            htbl_exact (bcount (chunk i)) (chunk i) (hchunk_lt i) rfl
          rw [← htbl_val, hslotTbl_bit (chunk i) b hbW]
          rcases hP2' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · have hge : qv * Wv ≤ idx := Nat.le_of_not_lt hidx
        have hf1 : Pv.testBit idx = false :=
          testBit_eq_false_of_lt (lt_of_lt_of_le (hpowQ ▸ hPQ)
            (Nat.pow_le_pow_right (by omega) hge))
        have hf2 : (∑ i ∈ Finset.range qv, bcount (chunk i) * 2 ^ (i * Wv)).testBit idx =
            false :=
          testBit_eq_false_of_lt (lt_of_lt_of_le
            (pow_sum_mul_two_pow_lt (fun i ↦ bcount (chunk i)) hbc_lt)
            (Nat.pow_le_pow_right (by omega) hge))
        rw [hf1, hf2]
    have hM_eq : Mv = ∑ i ∈ Finset.range qv, 1 * 2 ^ (i * Wv) := by
      have h1lt : ∀ i < qv, (1 : ℕ) < 2 ^ Wv := fun _ _ ↦ by
        have := hpowW ▸ hqrW
        have : 1 ≤ qv * rv := Nat.mul_pos (by omega) (by omega)
        omega
      apply Nat.eq_of_testBit_eq
      intro idx
      by_cases hidx : idx < qv * Wv
      · have hWvpos : 0 < Wv := by
          by_contra h0; have : Wv = 0 := by omega
          subst this; simp at hpowW; omega
        let i := idx / Wv
        let b := idx % Wv
        have hiq : i < qv := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hbW : b < Wv := Nat.mod_lt idx hWvpos
        have hidx_eq : idx = i * Wv + b := by rw [mul_comm]; exact (Nat.div_add_mod idx Wv).symm
        rw [hidx_eq, testBit_sum_mul_two_pow_block (fun _ ↦ 1) h1lt hbW]
        simp only [hiq, ↓reduceIte]
        have hM1 := hMspec i hiq b hbW
        by_cases hb0 : b = 0
        · rw [hb0] at hM1 ⊢
          simp only [Nat.testBit_zero, Nat.mod_two_of_bodd, decide_true] at hM1 ⊢
          rcases hM1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · cases h2
        · have hf : (1 : ℕ).testBit b = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 1 < 2 ^ b := Nat.one_lt_two_pow hb0
            simp [Nat.div_eq_of_lt hpow]
          rw [hf]
          rcases hM1 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd h2 hb0
          · exact h1
      · have hge : qv * Wv ≤ idx := Nat.le_of_not_lt hidx
        have hf1 : Mv.testBit idx = false :=
          testBit_eq_false_of_lt (lt_of_lt_of_le (hpowQ ▸ hMQ)
            (Nat.pow_le_pow_right (by omega) hge))
        have hf2 : (∑ i ∈ Finset.range qv, 1 * 2 ^ (i * Wv)).testBit idx = false :=
          testBit_eq_false_of_lt (lt_of_lt_of_le
            (pow_sum_mul_two_pow_lt (fun _ ↦ 1) h1lt)
            (Nat.pow_le_pow_right (by omega) hge))
        rw [hf1, hf2]
    let S : ℕ → ℕ := fun d ↦
      ∑ i ∈ Finset.range qv, if d - i < qv ∧ i ≤ d then bcount (chunk i) else 0
    have hPM_eq : Pv * Mv = ∑ d ∈ Finset.range (2 * qv), S d * 2 ^ (d * Wv) := by
      rw [hP_eq, hM_eq]; exact pm_convolution_eq (fun i ↦ bcount (chunk i))
    have hS_lt : ∀ d, S d < 2 ^ Wv := fun d ↦ by
      dsimp only [S]
      have hle : (∑ i ∈ Finset.range qv, if d - i < qv ∧ i ≤ d then bcount (chunk i) else 0) ≤
          ∑ _ ∈ Finset.range qv, rv := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · calc bcount (chunk i) ≤ binLen (chunk i) := by
                dsimp [bcount]
                calc ∑ j ∈ Finset.range (binLen (chunk i)), bitOf (chunk i) j
                    ≤ ∑ _ ∈ Finset.range (binLen (chunk i)), 1 :=
                      Finset.sum_le_sum fun _ _ ↦ bitOf_le_one _ _
                  _ = binLen (chunk i) := by simp
            _ ≤ rv := binLen_le_iff.mpr (hchunk_lt i)
        · exact Nat.zero_le _
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      have : qv * rv < 2 ^ Wv := hpowW ▸ hqrW
      omega
    have hSq'_eq : S qv' = bcount xv := by
      rw [bcount_chunk_sum hx hmqr]
      dsimp only [S, chunk]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [show qv' - i < qv ∧ i ≤ qv' by omega]
    have hsv_eq : sv = S qv' := by
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < Wv
      · have hPM1 := hPMspec b hb
        have hPM2 : (Pv * Mv).testBit (qv' * Wv + b) = (S qv').testBit b := by
          rw [hPM_eq, testBit_sum_mul_two_pow_block S (fun d _ ↦ hS_lt d) hb]
          simp [show qv' < 2 * qv by omega]
        rw [← hPM2]
        dsimp only [sv]
        rcases hPM1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · have hge : Wv ≤ b := Nat.le_of_not_lt hb
        have hf1 : sv.testBit b = false :=
          testBit_eq_false_of_lt (lt_of_lt_of_le (hpowW ▸ hsW)
            (Nat.pow_le_pow_right (by omega) hge))
        have hf2 : (S qv').testBit b = false :=
          testBit_eq_false_of_lt (lt_of_lt_of_le (hS_lt qv')
            (Nat.pow_le_pow_right (by omega) hge))
        rw [hf1, hf2]
    rw [hsv_eq, hSq'_eq]; exact decide_eq_true rfl
  · intro hs_eq
    have hsv_eq : sv = bcount xv := (of_decide_eq_true hs_eq).symm
    let rv : ℕ := if mv < 64 then 1 else binLen mv / 2
    let Wv : ℕ := if mv < 64 then 7 else binLen (mv + rv) + 1
    let qv : ℕ := if mv < 64 then mv else (mv + rv - 1) / rv
    have hmv_le : binLen mv ≤ mv := binLen_le_iff.mpr Nat.lt_two_pow_self
    have hrv_pos : 1 ≤ rv := by
      dsimp [rv]; split_ifs with h
      · exact le_rfl
      · have : 7 ≤ binLen mv := by
          by_contra hcon
          have hbl : binLen mv ≤ 6 := by omega
          have := lt_two_pow_binLen mv
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hbl
          omega
        omega
    have hrv_le : rv ≤ mv + 1 := by
      dsimp [rv]; split_ifs <;> omega
    have hqv_pos : 1 ≤ qv := by
      dsimp [qv]; split_ifs with h
      · exact hm1
      · exact Nat.div_pos (by omega) hrv_pos
    have hmqr : mv ≤ qv * rv := by
      dsimp [qv]; split_ifs with h
      · simp [rv, h]
      · have hmod := Nat.div_add_mod (mv + rv - 1) rv
        have hlt := Nat.mod_lt (mv + rv - 1) hrv_pos
        rw [mul_comm rv] at hmod
        omega
    have hqr_lt_W : qv * rv < 2 ^ Wv := by
      dsimp [qv, rv, Wv]; split_ifs with h
      · simp; omega
      · have hdiv : ((mv + binLen mv / 2 - 1) / (binLen mv / 2)) * (binLen mv / 2) ≤
            mv + binLen mv / 2 - 1 := Nat.div_mul_le_self _ _
        have h2 := lt_two_pow_binLen (mv + binLen mv / 2)
        have : 2 ^ (binLen (mv + binLen mv / 2)) ≤ 2 ^ (binLen (mv + binLen mv / 2) + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have hsum_le : bcount xv ≤ mv := by
      have h1 : bcount xv ≤ binLen xv := by
        dsimp [bcount]
        calc ∑ j ∈ Finset.range (binLen xv), bitOf xv j
            ≤ ∑ _ ∈ Finset.range (binLen xv), 1 := Finset.sum_le_sum fun _ _ ↦ bitOf_le_one _ _
          _ = binLen xv := by simp
      exact le_trans h1 (binLen_le_iff.mpr hx)
    have hs_lt_W : sv < 2 ^ Wv := by
      rw [hsv_eq]; exact lt_of_le_of_lt (le_trans hsum_le hmqr) hqr_lt_W
    have h2r_le : 2 ^ rv ≤ 2 * mv + 2 := by
      dsimp [rv]; split_ifs with h
      · omega
      · have h2 : 2 ^ (binLen mv / 2) ≤ 2 ^ (binLen mv) :=
          Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
        have hpos : 0 < mv := hm1
        have hbl := two_pow_pred_le_of_pos hpos
        have hbl1 : 1 ≤ binLen mv := binLen_pos_iff.mpr hpos
        have : 2 ^ binLen mv = 2 * 2 ^ (binLen mv - 1) := by
          conv_lhs => rw [show binLen mv = (binLen mv - 1) + 1 by omega, pow_succ']
        omega
    have hqW_le : qv * Wv ≤ 4 * mv + 500 := by
      dsimp [qv, Wv, rv]; split_ifs with h
      · omega
      · have hge64 : 64 ≤ mv := Nat.le_of_not_lt h
        have hbl7 : 7 ≤ binLen mv := by
          by_contra hcon
          have hbl : binLen mv ≤ 6 := by omega
          have := lt_two_pow_binLen mv
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hbl
          omega
        have hW2 : binLen (mv + binLen mv / 2) + 1 ≤ binLen mv + 2 := by
          have hle : mv + binLen mv / 2 ≤ 2 * mv := by omega
          have hbl := binLen_mono hle
          have hbl2 : binLen (2 * mv) ≤ binLen mv + 1 := by
            apply binLen_le_iff.mpr
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_left (lt_two_pow_binLen mv) (by omega)
          omega
        have hq1 : (mv + binLen mv / 2 - 1) / (binLen mv / 2) ≤ mv / (binLen mv / 2) + 1 := by
          have hlt : ((mv + binLen mv / 2 - 1) / (binLen mv / 2)) * (binLen mv / 2) <
              (mv / (binLen mv / 2) + 2) * (binLen mv / 2) := by
            have h1 := Nat.div_add_mod mv (binLen mv / 2)
            have h2 := Nat.mod_lt mv (by omega : 0 < binLen mv / 2)
            have h3 := Nat.div_mul_le_self (mv + binLen mv / 2 - 1) (binLen mv / 2)
            have h4 : (mv / (binLen mv / 2) + 2) * (binLen mv / 2) =
                binLen mv / 2 * (mv / (binLen mv / 2)) + 2 * (binLen mv / 2) := by ring
            omega
          have hlt2 := Nat.lt_of_mul_lt_mul_right hlt
          omega
        have hmul1 : (mv / (binLen mv / 2) + 1) * (binLen mv + 2) ≤
            (mv / (binLen mv / 2)) * (3 * (binLen mv / 2)) + (binLen mv + 2) := by
          have hle' : mv / (binLen mv / 2) * (binLen mv + 2) ≤
              mv / (binLen mv / 2) * (3 * (binLen mv / 2)) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
        have hmul2 : (mv / (binLen mv / 2)) * (3 * (binLen mv / 2)) ≤ 3 * mv := by
          rw [mul_comm 3 _, ← mul_assoc]
          have := Nat.div_mul_le_self mv (binLen mv / 2)
          omega
        calc ((mv + binLen mv / 2 - 1) / (binLen mv / 2)) * (binLen (mv + binLen mv / 2) + 1)
            ≤ (mv / (binLen mv / 2) + 1) * (binLen mv + 2) := Nat.mul_le_mul hq1 hW2
          _ ≤ (mv / (binLen mv / 2)) * (3 * (binLen mv / 2)) + (binLen mv + 2) := hmul1
          _ ≤ 4 * mv + 500 := by omega
    have h2rW_le : 2 ^ rv * Wv ≤ 4 * mv + 500 := by
      dsimp [rv, Wv]; split_ifs with h
      · omega
      · have hge64 : 64 ≤ mv := Nat.le_of_not_lt h
        have hbl7 : 7 ≤ binLen mv := by
          by_contra hcon
          have hbl : binLen mv ≤ 6 := by omega
          have := lt_two_pow_binLen mv
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hbl
          omega
        have hpow_le : (2 ^ (binLen mv / 2)) ^ 2 ≤ 2 * mv := by
          rw [← pow_mul]
          have h1 : 2 ^ (binLen mv / 2 * 2) ≤ 2 ^ binLen mv :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ binLen mv = 2 * 2 ^ (binLen mv - 1) := by
            conv_lhs => rw [show binLen mv = (binLen mv - 1) + 1 by omega, pow_succ']
          have h3 := two_pow_pred_le_of_pos (by omega : 0 < mv)
          omega
        have hW2 : binLen (mv + binLen mv / 2) + 1 ≤ binLen mv + 2 := by
          have hle : mv + binLen mv / 2 ≤ 2 * mv := by omega
          have hbl := binLen_mono hle
          have hbl2 : binLen (2 * mv) ≤ binLen mv + 1 := by
            apply binLen_le_iff.mpr
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_left (lt_two_pow_binLen mv) (by omega)
          omega
        have hlog_sq : (binLen mv + 2) ^ 2 ≤ 8 * mv + 400 := by
          have hpow_k : ∀ k : ℕ, (k + 2) ^ 2 ≤ 4 * 2 ^ (k - 1) + 20 := by
            intro k; induction k with
            | zero => simp
            | succ k ihk =>
              cases k with
              | zero => simp
              | succ k =>
                cases k with
                | zero => simp
                | succ k =>
                  simp only [Nat.add_sub_cancel] at ihk ⊢
                  have hk1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
                  have hlt_pow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
                  nlinarith
          have h1 := hpow_k (binLen mv)
          have h3 := two_pow_pred_le_of_pos (by omega : 0 < mv)
          omega
        have hsq_le : (2 ^ (binLen mv / 2) * (binLen (mv + binLen mv / 2) + 1)) ^ 2 ≤
            (4 * mv + 500) ^ 2 := by
          rw [mul_pow]
          have hle1 : (binLen (mv + binLen mv / 2) + 1) ^ 2 ≤ (binLen mv + 2) ^ 2 :=
            Nat.pow_le_pow_left hW2 2
          have hle2 : (2 ^ (binLen mv / 2)) ^ 2 * (binLen (mv + binLen mv / 2) + 1) ^ 2 ≤
              (2 * mv) * (8 * mv + 400) :=
            Nat.mul_le_mul hpow_le (hle1.trans hlog_sq)
          nlinarith
        exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq_le
    let chunk : ℕ → ℕ := fun i ↦
      ∑ j ∈ Finset.range rv, (if xv.testBit (i * rv + j) then 1 else 0) * 2 ^ j
    let tblv : ℕ := ∑ p ∈ Finset.range (2 ^ rv), bcount p * 2 ^ (p * Wv)
    let Pv : ℕ := ∑ i ∈ Finset.range qv, bcount (chunk i) * 2 ^ (i * Wv)
    let Mv : ℕ := ∑ i ∈ Finset.range qv, 1 * 2 ^ (i * Wv)
    have hbc_lt_W : ∀ p < 2 ^ rv, bcount p < 2 ^ Wv := fun p hp ↦ by
      have h1 : bcount p ≤ binLen p := by
        dsimp [bcount]
        calc ∑ j ∈ Finset.range (binLen p), bitOf p j
            ≤ ∑ _ ∈ Finset.range (binLen p), 1 := Finset.sum_le_sum fun _ _ ↦ bitOf_le_one _ _
          _ = binLen p := by simp
      have h2 : binLen p ≤ rv := binLen_le_iff.mpr hp
      have : rv ≤ qv * rv := Nat.le_mul_of_pos_left rv hqv_pos
      omega
    have hchunk_lt_R : ∀ i, chunk i < 2 ^ rv := fun i ↦ by
      dsimp [chunk]
      have := pow_sum_mul_two_pow_lt (N := rv) (W := 1)
        (fun j ↦ if xv.testBit (i * rv + j) then 1 else 0) (fun _ _ ↦ by split_ifs <;> omega)
      simpa using this
    have hchunk_bc_lt_W : ∀ i, bcount (chunk i) < 2 ^ Wv := fun i ↦
      hbc_lt_W (chunk i) (hchunk_lt_R i)
    have h1_lt_W : 1 < 2 ^ Wv := by
      have : 1 ≤ qv * rv := Nat.mul_pos hqv_pos hrv_pos
      omega
    have htblv_lt : tblv < Bv := by
      have ht := pow_sum_mul_two_pow_lt (N := 2 ^ rv) (W := Wv) bcount hbc_lt_W
      exact lt_of_lt_of_le ht (le_trans (Nat.pow_le_pow_right (by omega)
        (le_trans h2rW_le (by omega))) (le_of_lt hB))
    have hpowQ_lt : 2 ^ (qv * Wv) < Bv :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (le_trans hqW_le (by omega))) hB
    have hPv_lt_Q : Pv < 2 ^ (qv * Wv) :=
      pow_sum_mul_two_pow_lt (N := qv) (W := Wv) (fun i ↦ bcount (chunk i))
        (fun i _ ↦ hchunk_bc_lt_W i)
    have hMv_lt_Q : Mv < 2 ^ (qv * Wv) :=
      pow_sum_mul_two_pow_lt (N := qv) (W := Wv) (fun _ ↦ 1) (fun _ _ ↦ h1_lt_W)
    have hWv_pos : 0 < Wv := by dsimp [Wv]; split_ifs <;> omega
    have hWv_le_qW : Wv ≤ qv * Wv := Nat.le_mul_of_pos_left Wv hqv_pos
    have hpowW_lt : 2 ^ Wv < Bv :=
      lt_of_le_of_lt
        (Nat.pow_le_pow_right (by omega) (le_trans hWv_le_qW (le_trans hqW_le (by omega))))
        hB
    have hpowR_lt : 2 ^ rv < Bv := by
      have h1 : 2 ^ rv ≤ 2 ^ rv * Wv := Nat.le_mul_of_pos_right (2 ^ rv) hWv_pos
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
        (le_trans (le_trans (le_of_lt Nat.lt_two_pow_self) h1) (le_trans h2rW_le (by omega)))) hB
    have hrv_lt : rv < Bv := lt_trans Nat.lt_two_pow_self hpowR_lt
    have hWv_lt : Wv < Bv := lt_trans Nat.lt_two_pow_self hpowW_lt
    have hqv_lt : qv < Bv := by
      have : qv ≤ qv * Wv := Nat.le_mul_of_pos_right qv hWv_pos
      exact lt_of_le_of_lt this (lt_trans Nat.lt_two_pow_self hpowQ_lt)
    have hqv'_lt : qv - 1 < Bv := lt_of_le_of_lt (Nat.sub_le _ _) hqv_lt
    simp only [bcountEqFormula, ArithFormula.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
      decide_eq_true_eq]
    refine ⟨rv, hrv_lt, Wv, hWv_lt, qv, hqv_lt, qv - 1, hqv'_lt,
      2 ^ rv, hpowR_lt, 2 ^ Wv, hpowW_lt, 2 ^ (qv * Wv), hpowQ_lt,
      tblv, htblv_lt, Pv, lt_trans hPv_lt_Q hpowQ_lt, Mv, lt_trans hMv_lt_Q hpowQ_lt, ?_⟩
    simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval_all,
      eval_isPow2EqFormula, ArithFormula.eval, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    simp only [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
      fin_cons_comp_succ, fin_cons_comp_succ10, Fin.cons_zero]
    simp only [Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5,
      fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9]
    refine ⟨hrv_pos, hrv_le, by omega, hmqr, hqr_lt_W, hs_lt_W, trivial, trivial, trivial,
      hPv_lt_Q, hMv_lt_Q, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      have hb0 := testBit_sum_mul_two_pow_block bcount hbc_lt_W hb (d₀ := 0)
      dsimp only [tblv]
      rw [show b = 0 * Wv + b by omega, hb0]
      simp [Nat.two_pow_pos rv, bcount]
    · intro p hp j hj powJ _
      by_cases hpre : powJ = 2 ^ j ∧ p.testBit j = false
      · rcases hpre with ⟨hpowJ_eq, hpbj⟩
        right
        subst hpowJ_eq
        have hp'lt : p + 2 ^ j < 2 ^ rv := by
          have hge : ∀ b ≥ rv, (p + 2 ^ j).testBit b = false := fun b hb ↦ by
            rw [testBit_add_two_pow_of_bit_false hpbj]
            have hf1 : p.testBit b = false :=
              testBit_eq_false_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) hb))
            have hf2 : decide (b = j) = false := by rw [decide_eq_false_iff_not]; omega
            rw [hf1, hf2]; rfl
          by_contra hcon
          have hgeR : 2 ^ rv ≤ p + 2 ^ j := Nat.le_of_not_lt hcon
          have hblR : rv + 1 ≤ binLen (p + 2 ^ j) := by
            by_contra hcon2
            have hleR : binLen (p + 2 ^ j) ≤ rv := by omega
            have := lt_two_pow_binLen (p + 2 ^ j)
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hleR
            omega
          have hpos : 0 < p + 2 ^ j := by have := Nat.two_pow_pos j; omega
          have htop := testBit_binLen_sub_one hpos
          rw [hge _ (by omega)] at htop
          cases htop
        rw [eval_slotIncFormula _ _ _ _ _ _ (bcount p) (bcount (p + 2 ^ j))]
        · rw [decide_eq_true_iff]
          simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
            fin_cons_11] using bcount_add_two_pow_of_bit_false hpbj
        · simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
            fin_cons_11] using hbc_lt_W p hp
        · simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
            fin_cons_11] using hbc_lt_W (p + 2 ^ j) hp'lt
        · intro b hb
          simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
            fin_cons_11, tblv, hp] using
            testBit_sum_mul_two_pow_block bcount hbc_lt_W
              (by simpa [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
                fin_cons_comp_succ, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
                fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
                fin_cons_11] using hb) (d₀ := p)
        · intro b hb
          simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
            fin_cons_11, tblv, hp'lt] using
            testBit_sum_mul_two_pow_block bcount hbc_lt_W
              (by simpa [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
                fin_cons_comp_succ, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
                fin_cons_5, fin_cons_6, fin_cons_7, fin_cons_8, fin_cons_9, fin_cons_10,
                fin_cons_11] using hb) (d₀ := p + 2 ^ j)
      · left
        simp only [Bool.and_eq_false_imp, Bool.not_eq_false', decide_eq_true_eq]
        intro h1
        exact Bool.eq_true_of_not_eq_false (fun h2 ↦ hpre ⟨h1, h2⟩)
    · intro i hiq p hp
      by_cases hp_eq : p = chunk i
      · subst hp_eq
        right
        intro b hb
        have hPbit := testBit_sum_mul_two_pow_block (N := qv) (fun i ↦ bcount (chunk i))
          (fun i _ ↦ hchunk_bc_lt_W i) hb (d₀ := i)
        have hTbit := testBit_sum_mul_two_pow_block (N := 2 ^ rv) bcount hbc_lt_W hb (d₀ := chunk i)
        simp only [hiq, ↓reduceIte, hchunk_lt_R i] at hPbit hTbit
        dsimp only [Pv, tblv]
        rw [hPbit, hTbit]
        cases (bcount (chunk i)).testBit b <;> simp
      · left
        rw [decide_eq_false_iff_not]
        intro hbits
        apply hp_eq
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < rv
        · have h1 := hbits j hj
          have hbit : (chunk i).testBit j = xv.testBit (i * rv + j) := by
            dsimp [chunk]
            have := LayeredCircuit.bitOf_sum_mul_two_pow rv
              (fun j ↦ if xv.testBit (i * rv + j) then 1 else 0)
              (fun _ ↦ by split_ifs <;> omega) j
            simp only [hj, ↓reduceIte, bitOf] at this
            cases htb : xv.testBit (i * rv + j) <;> cases hcb : (chunk i).testBit j <;>
              simp_all [chunk]
          rw [hbit]
          rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · have hge : rv ≤ j := Nat.le_of_not_lt hj
          have hf1 : p.testBit j = false :=
            testBit_eq_false_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) hge))
          have hf2 : (chunk i).testBit j = false :=
            testBit_eq_false_of_lt
              (lt_of_lt_of_le (hchunk_lt_R i) (Nat.pow_le_pow_right (by omega) hge))
          rw [hf1, hf2]
    · intro i hiq b hb
      have hMbit := testBit_sum_mul_two_pow_block (N := qv) (W := Wv) (fun _ ↦ 1)
        (fun _ _ ↦ h1_lt_W) hb (d₀ := i)
      simp only [hiq, ↓reduceIte] at hMbit
      dsimp only [Mv]
      rw [hMbit]
      by_cases hb0 : b = 0
      · subst hb0; left; simp
      · right
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 1 < 2 ^ b := Nat.one_lt_two_pow hb0
        simp [Nat.div_eq_of_lt hpow, hb0]
    · intro b hb
      let qv' := qv - 1
      let S : ℕ → ℕ := fun d ↦
        ∑ i ∈ Finset.range qv, if d - i < qv ∧ i ≤ d then bcount (chunk i) else 0
      have hPM_eq : Pv * Mv = ∑ d ∈ Finset.range (2 * qv), S d * 2 ^ (d * Wv) :=
        pm_convolution_eq (fun i ↦ bcount (chunk i))
      have hS_lt : ∀ d, S d < 2 ^ Wv := fun d ↦ by
        dsimp only [S]
        have hle : (∑ i ∈ Finset.range qv, if d - i < qv ∧ i ≤ d then bcount (chunk i) else 0) ≤
            ∑ _ ∈ Finset.range qv, rv := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · calc bcount (chunk i) ≤ binLen (chunk i) := by
                  dsimp [bcount]
                  calc ∑ j ∈ Finset.range (binLen (chunk i)), bitOf (chunk i) j
                      ≤ ∑ _ ∈ Finset.range (binLen (chunk i)), 1 :=
                        Finset.sum_le_sum fun _ _ ↦ bitOf_le_one _ _
                    _ = binLen (chunk i) := by simp
              _ ≤ rv := binLen_le_iff.mpr (hchunk_lt_R i)
          · exact Nat.zero_le _
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
        omega
      have hSq'_eq : S qv' = bcount xv := by
        rw [bcount_chunk_sum hx hmqr]
        dsimp only [S, chunk]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        simp [show qv' - i < qv ∧ i ≤ qv' by omega]
      have hPMbit :=
        testBit_sum_mul_two_pow_block (N := 2 * qv) S (fun d _ ↦ hS_lt d) hb (d₀ := qv')
      simp only [show qv' < 2 * qv by omega, ↓reduceIte, hSq'_eq] at hPMbit
      rw [← hPM_eq] at hPMbit
      change ((Pv * Mv).testBit (qv' * Wv + b) = true ∧ sv.testBit b = true) ∨
        ((Pv * Mv).testBit (qv' * Wv + b) = false ∧ sv.testBit b = false)
      rw [hPMbit, hsv_eq]
      cases (bcount xv).testBit b <;> simp

end Papers.lipics_mfcs_2024_10
