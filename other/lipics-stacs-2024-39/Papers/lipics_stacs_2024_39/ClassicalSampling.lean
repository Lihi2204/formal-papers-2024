module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Amplification
public import Mathlib.Data.Fintype.Perm
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.LowerBounds

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Sampling Primitives (Fact 22 & Parity Test Helpers)

This module formalizes the finite-probability sampling primitives of Section 3.2 of
`lipics-stacs-2024-39`:

* **Fact 22** (`fact22_gap_sampling_general`, `fact22_gap_sampling_one_third`,
  `fact22_gap_sampling_one_sixth`): estimating whether the density of a predicate `P` on a finite
  nonempty set `S` is at most `β - ε` or at least `β + ε` from `O(β / ε^2)` uniform i.i.d. samples
  using finite Chebyshev's inequality.
* **Bit-string encoding & random parity inner-product helpers**: `bitsToNat`, `natToBits`,
  `padPowTwo`, `bitParity`, and the random-mask collision probability `card_filter_forall_parity_eq`
  used by noisy binary search in `DiffCoordSample`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Finset

/-! ### Bit-String Encodings of Natural Numbers -/

/-- Decode a length-`k` bitstring into a natural number (LSB-first). -/
@[expose] def bitsToNat : {k : ℕ} → BitString k → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (Fin.tail b)

/-- Encode a natural number into `k` bits (LSB-first). -/
@[expose] def natToBits : (k : ℕ) → ℕ → BitString k
  | 0, _ => Fin.elim0
  | k + 1, m => Fin.cons (decide (m % 2 = 1)) (natToBits k (m / 2))

theorem bitsToNat_lt : ∀ {k : ℕ} (b : BitString k), bitsToNat b < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
    have ih := bitsToNat_lt (Fin.tail b)
    simp only [bitsToNat, pow_succ']
    split_ifs <;> omega

theorem bitsToNat_natToBits : ∀ (k m : ℕ), m < 2 ^ k → bitsToNat (natToBits k m) = m
  | 0, m, hm => by simp only [pow_zero] at hm; simp [bitsToNat]; omega
  | k + 1, m, hm => by
    rw [pow_succ'] at hm
    have ih := bitsToNat_natToBits k (m / 2) (by omega)
    simp only [natToBits, bitsToNat, Fin.cons_zero, Fin.tail_cons, ih]
    by_cases h : m % 2 = 1 <;> simp [h] <;> omega

/-! ### Fact 22: Gap Sampling via Finite Chebyshev Bound -/

/-- Threshold decision rule for gap sampling: returns `true` when the sample count of `P` is at
most `β * T`. -/
@[expose] noncomputable def gapSampleDecision {S : Type*} (P : S → Bool) (β : ℝ) {T : ℕ}
    (v : Fin T → S) : Bool := by
  classical
  exact decide ((#(univ.filter fun t : Fin T ↦ P (v t) = true) : ℝ) ≤ β * T)

theorem gapSampleDecision_eq_true_iff {S : Type*} (P : S → Bool) (β : ℝ) {T : ℕ}
    (v : Fin T → S) :
    gapSampleDecision P β v = true ↔
      by classical exact (#(univ.filter fun t : Fin T ↦ P (v t) = true) : ℝ) ≤ β * T := by
  classical
  simp [gapSampleDecision]

theorem gapSampleDecision_eq_false_iff {S : Type*} (P : S → Bool) (β : ℝ) {T : ℕ}
    (v : Fin T → S) :
    gapSampleDecision P β v = false ↔
      by classical exact β * T < (#(univ.filter fun t : Fin T ↦ P (v t) = true) : ℝ) := by
  classical
  simp [gapSampleDecision]

private theorem sum_centered_eq_zero {S : Type*} [Fintype S] [Nonempty S] (P : S → Bool) :
    let p : ℝ := (#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S
    ∑ s : S, ((if P s = true then (1 : ℝ) else 0) - p) = 0 := by
  intro p
  have hcard : (Fintype.card S : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum1 : ∑ s : S, (if P s = true then (1 : ℝ) else 0) =
      (#(univ.filter fun s : S ↦ P s = true) : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum1]
  change (#(univ.filter fun s : S ↦ P s = true) : ℝ) -
      (Fintype.card S : ℝ) * ((#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S) = 0
  field_simp [hcard]
  ring

private theorem sum_sq_centered_one {S : Type*} [Fintype S] [Nonempty S] (P : S → Bool) :
    let p : ℝ := (#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S
    ∑ s : S, ((if P s = true then (1 : ℝ) else 0) - p) ^ 2 =
      (Fintype.card S : ℝ) * (p * (1 - p)) := by
  intro p
  have hcard : (Fintype.card S : ℝ) ≠ 0 := by positivity
  have hsum1 : ∑ s : S, (if P s = true then (1 : ℝ) else 0) = (Fintype.card S : ℝ) * p := by
    rw [Finset.sum_boole]
    change (#(univ.filter fun s : S ↦ P s = true) : ℝ) =
      (Fintype.card S : ℝ) * ((#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S)
    field_simp [hcard]
  have hsum2 : ∑ s : S, (if P s = true then (1 : ℝ) else 0) ^ 2 =
      (Fintype.card S : ℝ) * p := by
    rw [← hsum1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> norm_num
  calc ∑ s : S, ((if P s = true then (1 : ℝ) else 0) - p) ^ 2
      = ∑ s : S, ((if P s = true then (1 : ℝ) else 0) ^ 2 -
          2 * p * (if P s = true then (1 : ℝ) else 0) + p ^ 2) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
    _ = (∑ s : S, (if P s = true then (1 : ℝ) else 0) ^ 2) -
          2 * p * (∑ s : S, (if P s = true then (1 : ℝ) else 0)) +
          (Fintype.card S : ℝ) * p ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card S : ℝ) * p - 2 * p * ((Fintype.card S : ℝ) * p) +
          (Fintype.card S : ℝ) * p ^ 2 := by rw [hsum2, hsum1]
    _ = (Fintype.card S : ℝ) * (p * (1 - p)) := by ring

private theorem sum_sq_centered_iid {S : Type*} [Fintype S] [Nonempty S] (P : S → Bool) (T : ℕ) :
    let p : ℝ := (#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S
    let f : S → ℝ := fun s ↦ (if P s = true then (1 : ℝ) else 0) - p
    ∑ v : Fin T → S, (∑ t : Fin T, f (v t)) ^ 2 =
      (T : ℝ) * (Fintype.card S : ℝ) ^ T * (p * (1 - p)) := by
  intro p f
  have hf0 : ∑ s : S, f s = 0 := sum_centered_eq_zero P
  have hfsq : ∑ s : S, f s ^ 2 = (Fintype.card S : ℝ) * (p * (1 - p)) := sum_sq_centered_one P
  induction T with
  | zero => simp
  | succ T ih =>
    let e : (Fin (T + 1) → S) ≃ S × (Fin T → S) :=
      { toFun := fun v ↦ (v 0, Fin.tail v)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun v ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm]
    have hrewrite : ∑ q : S × (Fin T → S), (∑ t : Fin (T + 1), f (e.symm q t)) ^ 2 =
        ∑ a : S, ∑ w : Fin T → S,
          (f a ^ 2 + 2 * f a * (∑ t : Fin T, f (w t)) + (∑ t : Fin T, f (w t)) ^ 2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      have hsplit : ∑ t : Fin (T + 1), f (Fin.cons (α := fun _ ↦ S) a w t) =
          f a + ∑ t : Fin T, f (w t) := by
        rw [Fin.sum_univ_succ]; rfl
      change (∑ t : Fin (T + 1), f (Fin.cons (α := fun _ ↦ S) a w t)) ^ 2 = _
      rw [hsplit]; ring
    rw [hrewrite]
    have hsplit_sum :
        (∑ a : S, ∑ w : Fin T → S,
          (f a ^ 2 + 2 * f a * (∑ t : Fin T, f (w t)) + (∑ t : Fin T, f (w t)) ^ 2)) =
        (∑ a : S, ∑ _w : Fin T → S, f a ^ 2) +
        (∑ a : S, ∑ w : Fin T → S, 2 * f a * (∑ t : Fin T, f (w t))) +
        (∑ _a : S, ∑ w : Fin T → S, (∑ t : Fin T, f (w t)) ^ 2) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit_sum]
    have hterm1 : (∑ a : S, ∑ _w : Fin T → S, f a ^ 2) =
        (Fintype.card S : ℝ) ^ (T + 1) * (p * (1 - p)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum, hfsq, pow_succ]
      push_cast; ring
    have hterm2 : (∑ a : S, ∑ w : Fin T → S, 2 * f a * (∑ t : Fin T, f (w t))) = 0 := by
      have hfactor : ∀ a : S, (∑ w : Fin T → S, 2 * f a * (∑ t : Fin T, f (w t))) =
          (2 * f a) * (∑ w : Fin T → S, ∑ t : Fin T, f (w t)) := fun a ↦ by
        rw [Finset.mul_sum]
      simp_rw [hfactor, ← Finset.sum_mul, ← Finset.mul_sum, hf0, mul_zero, zero_mul]
    have hterm3 : (∑ _a : S, ∑ w : Fin T → S, (∑ t : Fin T, f (w t)) ^ 2) =
        (T : ℝ) * (Fintype.card S : ℝ) ^ (T + 1) * (p * (1 - p)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih]
      rw [pow_succ]; ring
    rw [hterm1, hterm2, hterm3, add_zero]
    push_cast; ring

/-- **Fact 22** (general sample count version): `T ≥ C * β / ε^2` uniform i.i.d. samples give
error at most `2 / C`. -/
theorem fact22_gap_sampling_general {S : Type*} [Fintype S] [Nonempty S] (P : S → Bool)
    {β ε : ℝ} (hε_pos : 0 < ε) (hεβ : ε ≤ β) (hβ1 : β + ε ≤ 1) (C : ℝ) (hC_pos : 0 < C)
    (T : ℕ) (hT : C * β / ε ^ 2 ≤ T) :
    let p : ℝ := (#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S
    ∀ expected : Bool, (expected = true → p ≤ β - ε) → (expected = false → β + ε ≤ p) →
      (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ expected) : ℝ) /
          (Fintype.card S : ℝ) ^ T ≤ 2 / C := by
  classical
  intro p expected htrue hfalse
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.card_filter_le (univ : Finset S) _).trans_eq (Finset.card_univ)
  have hβ_pos : 0 < β := lt_of_lt_of_le hε_pos hεβ
  have hT_pos : (0 : ℝ) < T := by
    have h1 : 0 < C * β / ε ^ 2 := by positivity
    linarith
  have hM_pos : (0 : ℝ) < (Fintype.card S : ℝ) ^ T := by positivity
  let S_v : (Fin T → S) → ℝ := fun v ↦ (#(univ.filter fun t : Fin T ↦ P (v t) = true) : ℝ)
  have hcheb : ∀ δ : ℝ, 0 < δ →
      (#(univ.filter fun v : Fin T → S ↦ δ ≤ |S_v v - T * p|) : ℝ) /
          (Fintype.card S : ℝ) ^ T ≤ (T * (p * (1 - p))) / δ ^ 2 := by
    intro δ hδ
    let errSet := univ.filter fun v : Fin T → S ↦ δ ≤ |S_v v - T * p|
    have hbound1 : (#errSet : ℝ) * δ ^ 2 ≤ ∑ v ∈ errSet, (S_v v - T * p) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hv' : δ ≤ |S_v v - T * p| := (mem_filter.mp hv).2
      calc δ ^ 2 ≤ |S_v v - T * p| ^ 2 := by nlinarith
        _ = (S_v v - T * p) ^ 2 := sq_abs _
    have hbound2 : ∑ v ∈ errSet, (S_v v - T * p) ^ 2 ≤ ∑ v : Fin T → S, (S_v v - T * p) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun v ↦ sq_nonneg _
    have hvar : ∑ v : Fin T → S, (S_v v - T * p) ^ 2 =
        (T : ℝ) * (Fintype.card S : ℝ) ^ T * (p * (1 - p)) := by
      have hrewrite : ∀ v : Fin T → S,
          S_v v - T * p = ∑ t : Fin T, ((if P (v t) = true then (1 : ℝ) else 0) - p) := by
        intro v
        simp only [S_v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole]
      simp_rw [hrewrite]
      exact sum_sq_centered_iid P T
    have hmul : (#errSet : ℝ) * δ ^ 2 ≤ (T : ℝ) * (Fintype.card S : ℝ) ^ T * (p * (1 - p)) :=
      hbound1.trans (hbound2.trans_eq hvar)
    rw [div_le_div_iff₀ hM_pos (sq_pos_of_pos hδ)]
    linarith
  cases hexp : expected
  · have hp_ge : β + ε ≤ p := hfalse hexp
    have herr_sub : (univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ false) ⊆
        (univ.filter fun v : Fin T → S ↦ (T : ℝ) * (p - β) ≤ |S_v v - T * p|) := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and, ne_eq, Bool.not_eq_false] at hv ⊢
      have hv' : S_v v ≤ β * T := by
        simpa only [gapSampleDecision, S_v, decide_eq_true_eq] using hv
      calc (T : ℝ) * (p - β) = T * p - β * T := by ring
        _ ≤ T * p - S_v v := by linarith
        _ ≤ |T * p - S_v v| := le_abs_self _
        _ = |S_v v - T * p| := abs_sub_comm _ _
    have hprob_le : (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ false) : ℝ) /
          (Fintype.card S : ℝ) ^ T ≤ (T * (p * (1 - p))) / ((T : ℝ) * (p - β)) ^ 2 := by
      have hcard_le : (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ false) : ℝ) ≤
          (#(univ.filter fun v : Fin T → S ↦ (T : ℝ) * (p - β) ≤ |S_v v - T * p|) : ℝ) := by
        exact_mod_cast Finset.card_le_card herr_sub
      exact (div_le_div_of_nonneg_right hcard_le hM_pos.le).trans
        (hcheb ((T : ℝ) * (p - β)) (mul_pos hT_pos (by linarith)))
    by_cases hp2β : p ≤ 2 * β
    · have hnum : p * (1 - p) ≤ 2 * β := by nlinarith
      have hden : (T : ℝ) * ε ^ 2 ≤ (T : ℝ) * (p - β) ^ 2 := by
        have hpe : ε ≤ p - β := by linarith
        have hsq : ε ^ 2 ≤ (p - β) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq hT_pos.le
      calc (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ false) : ℝ) /
            (Fintype.card S : ℝ) ^ T
          ≤ (T * (p * (1 - p))) / ((T : ℝ) * (p - β)) ^ 2 := hprob_le
        _ = (p * (1 - p)) / (T * (p - β) ^ 2) := by
            rw [mul_pow]; field_simp [hT_pos.ne']
        _ ≤ (2 * β) / (T * ε ^ 2) := by
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
        _ ≤ (2 * β) / (C * β) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            rw [div_le_iff₀ (sq_pos_of_pos hε_pos)] at hT
            linarith
        _ = 2 / C := by field_simp [hβ_pos.ne']
    · push Not at hp2β
      have hp_pos : 0 < p := by linarith
      have hp_half : p / 2 < p - β := by linarith
      have hnum : p * (1 - p) ≤ p := by nlinarith
      have hden : (T : ℝ) * (p / 2) ^ 2 ≤ (T : ℝ) * (p - β) ^ 2 := by
        have hsq : (p / 2) ^ 2 ≤ (p - β) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq hT_pos.le
      have hTC : C * β / ε ^ 2 ≤ T := hT
      calc (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ false) : ℝ) /
            (Fintype.card S : ℝ) ^ T
          ≤ (T * (p * (1 - p))) / ((T : ℝ) * (p - β)) ^ 2 := hprob_le
        _ = (p * (1 - p)) / (T * (p - β) ^ 2) := by
            rw [mul_pow]; field_simp [hT_pos.ne']
        _ ≤ p / (T * (p / 2) ^ 2) := by
            exact div_le_div₀ hp_pos.le hnum (by positivity) hden
        _ = 4 / (T * p) := by
            field_simp [hp_pos.ne', hT_pos.ne']; ring
        _ ≤ 4 / (T * (2 * β)) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = 2 / (T * β) := by field_simp [hβ_pos.ne', hT_pos.ne']; ring
        _ ≤ 2 / ((C * β / ε ^ 2) * β) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hTC hβ_pos.le)
        _ = (2 / C) * (ε / β) ^ 2 := by
            field_simp [hC_pos.ne', hβ_pos.ne', hε_pos.ne']
        _ ≤ (2 / C) * 1 := by
            have h1 : ε / β ≤ 1 := (div_le_one hβ_pos).mpr hεβ
            have hsq : (ε / β) ^ 2 ≤ 1 := by nlinarith [div_nonneg hε_pos.le hβ_pos.le]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 / C := mul_one _
  · have hp_le : p ≤ β - ε := htrue hexp
    have herr_sub : (univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ true) ⊆
        (univ.filter fun v : Fin T → S ↦ (T : ℝ) * ε ≤ |S_v v - T * p|) := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and, ne_eq, Bool.not_eq_true] at hv ⊢
      have hv' : β * T < S_v v := by
        simpa only [gapSampleDecision, S_v, decide_eq_false_iff_not, not_le] using hv
      calc (T : ℝ) * ε ≤ (T : ℝ) * (β - p) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hT_pos.le
        _ = β * T - T * p := by ring
        _ ≤ S_v v - T * p := by linarith
        _ ≤ |S_v v - T * p| := le_abs_self _
    have hprob_le : (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ true) : ℝ) /
          (Fintype.card S : ℝ) ^ T ≤ (T * (p * (1 - p))) / ((T : ℝ) * ε) ^ 2 := by
      have hcard_le : (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ true) : ℝ) ≤
          (#(univ.filter fun v : Fin T → S ↦ (T : ℝ) * ε ≤ |S_v v - T * p|) : ℝ) := by
        exact_mod_cast Finset.card_le_card herr_sub
      exact (div_le_div_of_nonneg_right hcard_le hM_pos.le).trans
        (hcheb ((T : ℝ) * ε) (mul_pos hT_pos hε_pos))
    have hnum : p * (1 - p) ≤ β := by
      have : p ≤ β := by linarith
      nlinarith
    calc (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ true) : ℝ) /
          (Fintype.card S : ℝ) ^ T
        ≤ (T * (p * (1 - p))) / ((T : ℝ) * ε) ^ 2 := hprob_le
      _ = (p * (1 - p)) / (T * ε ^ 2) := by
          rw [mul_pow]; field_simp [hT_pos.ne']
      _ ≤ β / (T * ε ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * β) / (T * ε ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2 * β) / (C * β) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          rw [div_le_iff₀ (sq_pos_of_pos hε_pos)] at hT
          linarith
      _ = 2 / C := by field_simp [hβ_pos.ne']

/-- **Fact 22** (error at most `1 / 3` with `T = ⌈6 * β / ε^2⌉` uniform samples). -/
theorem fact22_gap_sampling_one_third {S : Type*} [Fintype S] [Nonempty S] (P : S → Bool)
    {β ε : ℝ} (hε_pos : 0 < ε) (hεβ : ε ≤ β) (hβ1 : β + ε ≤ 1) :
    let T := Nat.ceil (6 * β / ε ^ 2)
    let p : ℝ := (#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S
    ∀ expected : Bool, (expected = true → p ≤ β - ε) → (expected = false → β + ε ≤ p) →
      (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ expected) : ℝ) /
          (Fintype.card S : ℝ) ^ T ≤ 1 / 3 := by
  intro T p expected ht hf
  have h := fact22_gap_sampling_general P hε_pos hεβ hβ1 6 (by norm_num) T
    (Nat.le_ceil _) expected ht hf
  linarith

/-- **Fact 22** (sharper `1 / 6` error variant with `T = ⌈12 * β / ε^2⌉` uniform samples). -/
theorem fact22_gap_sampling_one_sixth {S : Type*} [Fintype S] [Nonempty S] (P : S → Bool)
    {β ε : ℝ} (hε_pos : 0 < ε) (hεβ : ε ≤ β) (hβ1 : β + ε ≤ 1) :
    let T := Nat.ceil (12 * β / ε ^ 2)
    let p : ℝ := (#(univ.filter fun s : S ↦ P s = true) : ℝ) / Fintype.card S
    ∀ expected : Bool, (expected = true → p ≤ β - ε) → (expected = false → β + ε ≤ p) →
      (#(univ.filter fun v : Fin T → S ↦ gapSampleDecision P β v ≠ expected) : ℝ) /
          (Fintype.card S : ℝ) ^ T ≤ 1 / 6 := by
  intro T p expected ht hf
  have h := fact22_gap_sampling_general P hε_pos hεβ hβ1 12 (by norm_num) T
    (Nat.le_ceil _) expected ht hf
  linarith

/-! ### Fact 23: Uniform Differing-Coordinate Sampling via Noisy Binary Search -/

/-- Pad a bitstring `x : BitString n` with `false` on indices `n ≤ i < 2^d`. -/
@[expose] def padPowTwo (n d : ℕ) (x : BitString n) : BitString (2 ^ d) :=
  fun i ↦ if h : i.val < n then x ⟨i.val, h⟩ else false

theorem padPowTwo_apply (n d : ℕ) (x : BitString n) (i : Fin (2 ^ d)) :
    padPowTwo n d x i = if h : i.val < n then x ⟨i.val, h⟩ else false := rfl

/-- The parity inner product `⟨u, r⟩ mod 2` of two bitstrings. -/
@[expose] def bitParity {m : ℕ} (u r : BitString m) : Bool :=
  (univ.filter fun i : Fin m ↦ u i = true ∧ r i = true).card % 2 = 1

theorem card_filter_eq_parity_ne {m : ℕ} {u₁ u₂ : BitString m} (hne : u₁ ≠ u₂) :
    (#(univ.filter fun r : BitString m ↦ bitParity u₁ r ≠ bitParity u₂ r) : ℝ) /
        (2 ^ m : ℝ) = 1 / 2 := by
  classical
  have hex : ∃ i₀ : Fin m, u₁ i₀ ≠ u₂ i₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let flip : BitString m ≃ BitString m :=
    { toFun := fun r i ↦ if i = i₀ then !r i else r i
      invFun := fun r i ↦ if i = i₀ then !r i else r i
      left_inv := fun r ↦ funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
      right_inv := fun r ↦ funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi] }
  have hflip_xor : ∀ r : BitString m,
      bitParity u₁ (flip r) ≠ bitParity u₂ (flip r) ↔ bitParity u₁ r = bitParity u₂ r := by
    intro r
    have hcard_xor : ∀ u : BitString m,
        bitParity u (flip r) = if u i₀ = true then !bitParity u r else bitParity u r := by
      intro u
      simp only [bitParity]
      let S0 := univ.filter fun i : Fin m ↦ i ≠ i₀ ∧ u i = true ∧ r i = true
      have hs0_mem : i₀ ∉ S0 := by simp [S0]
      have hnot : (univ.filter fun i : Fin m ↦ u i = true ∧ flip r i = true) =
          if u i₀ = true ∧ flip r i₀ = true then insert i₀ S0 else S0 := by
        ext i
        by_cases hi : i = i₀
        · subst hi; by_cases h : u i = true ∧ flip r i = true <;> simp [h, S0]
        · split_ifs <;> simp [S0, flip, hi]
      have horig : (univ.filter fun i : Fin m ↦ u i = true ∧ r i = true) =
          if u i₀ = true ∧ r i₀ = true then insert i₀ S0 else S0 := by
        ext i
        by_cases hi : i = i₀
        · subst hi; by_cases h : u i = true ∧ r i = true <;> simp [h, S0]
        · split_ifs <;> simp [S0, hi]
      rw [hnot, horig]
      by_cases hu : u i₀ = true
      · have hflip_i0 : flip r i₀ = !r i₀ := by simp [flip]
        rcases Nat.mod_two_eq_zero_or_one #S0 with hs0 | hs0
        · cases hr0 : r i₀ <;>
            simp [hu, hflip_i0, hr0, card_insert_of_notMem hs0_mem, Nat.add_mod, hs0]
        · cases hr0 : r i₀ <;>
            simp [hu, hflip_i0, hr0, card_insert_of_notMem hs0_mem, Nat.add_mod, hs0]
      · simp [hu]
    rw [hcard_xor u₁, hcard_xor u₂]
    cases hu1 : u₁ i₀ <;> cases hu2 : u₂ i₀
    · exact absurd (hu1.trans hu2.symm) hi₀
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases bitParity u₁ r <;> cases bitParity u₂ r <;> simp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases bitParity u₁ r <;> cases bitParity u₂ r <;> simp
    · exact absurd (hu1.trans hu2.symm) hi₀
  let S_ne := univ.filter fun r : BitString m ↦ bitParity u₁ r ≠ bitParity u₂ r
  let S_eq := univ.filter fun r : BitString m ↦ bitParity u₁ r = bitParity u₂ r
  have hdisj : Disjoint S_ne S_eq := by
    rw [disjoint_filter]
    intro r _ h1 h2
    exact h1 h2
  have hunion : S_ne ∪ S_eq = univ := by
    ext r
    simp only [S_ne, S_eq, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact ne_or_eq _ _
  have hbij : #S_ne = #S_eq := by
    refine Finset.card_bij (fun r _ ↦ flip r) ?_ ?_ ?_
    · intro r hr
      simp only [S_ne, S_eq, mem_filter, mem_univ, true_and] at hr ⊢
      by_contra hne'
      exact hr ((hflip_xor r).mp hne')
    · intro r₁ _ r₂ _ h
      exact flip.injective h
    · intro s hs
      simp only [S_eq, mem_filter, mem_univ, true_and] at hs
      refine ⟨flip s, mem_filter.mpr ⟨mem_univ _, ?_⟩, flip.left_inv s⟩
      exact (hflip_xor s).mpr hs
  have htot : #S_ne + #S_eq = 2 ^ m := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hcard_ne : (#S_ne : ℝ) = (2 ^ m : ℝ) / 2 := by
    have : 2 * #S_ne = 2 ^ m := by omega
    have hcast : ((2 * #S_ne : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  change (#S_ne : ℝ) / (2 ^ m : ℝ) = 1 / 2
  rw [hcard_ne]
  have h2m : (2 ^ m : ℝ) ≠ 0 := by positivity
  field_simp [h2m]

theorem card_filter_eq_parity_eq {m : ℕ} {u₁ u₂ : BitString m} (hne : u₁ ≠ u₂) :
    (#(univ.filter fun r : BitString m ↦ bitParity u₁ r = bitParity u₂ r) : ℝ) /
        (2 ^ m : ℝ) = 1 / 2 := by
  classical
  let S_ne := univ.filter fun r : BitString m ↦ bitParity u₁ r ≠ bitParity u₂ r
  let S_eq := univ.filter fun r : BitString m ↦ bitParity u₁ r = bitParity u₂ r
  have hdisj : Disjoint S_ne S_eq := by rw [disjoint_filter]; intro _ _ h1 h2; exact h1 h2
  have hunion : S_ne ∪ S_eq = univ := by
    ext r
    simp only [S_ne, S_eq, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact ne_or_eq _ _
  have htot : (#S_ne : ℝ) + (#S_eq : ℝ) = (2 ^ m : ℝ) := by
    have hnat : #S_ne + #S_eq = 2 ^ m := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    exact_mod_cast hnat
  have hne_prob := card_filter_eq_parity_ne hne
  have h2m : (2 ^ m : ℝ) ≠ 0 := by positivity
  have hne' : (#S_ne : ℝ) = (2 ^ m : ℝ) / 2 := by
    change (#S_ne : ℝ) / (2 ^ m : ℝ) = 1 / 2 at hne_prob
    field_simp [h2m] at hne_prob ⊢; linarith
  change (#S_eq : ℝ) / (2 ^ m : ℝ) = 1 / 2
  have heq' : (#S_eq : ℝ) = (2 ^ m : ℝ) / 2 := by linarith
  rw [heq']; field_simp [h2m]

theorem card_filter_forall_parity_eq {m : ℕ} (B : ℕ) {u₁ u₂ : BitString m}
    (hne : u₁ ≠ u₂) :
    (#(univ.filter fun r : Fin B → BitString m ↦ ∀ j, bitParity u₁ (r j) = bitParity u₂ (r j)) :
        ℝ) / ((2 ^ m : ℝ) ^ B) = (1 / 2 : ℝ) ^ B := by
  classical
  induction B with
  | zero => simp
  | succ B ih =>
    let e : (Fin (B + 1) → BitString m) ≃ BitString m × (Fin B → BitString m) :=
      { toFun := fun r ↦ (r 0, Fin.tail r)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun r ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let S₁ := univ.filter fun r₀ : BitString m ↦ bitParity u₁ r₀ = bitParity u₂ r₀
    let S₂ := univ.filter fun rs : Fin B → BitString m ↦
      ∀ j, bitParity u₁ (rs j) = bitParity u₂ (rs j)
    let S := univ.filter fun r : Fin (B + 1) → BitString m ↦
      ∀ j, bitParity u₁ (r j) = bitParity u₂ (r j)
    have hcard : #S = #S₁ * #S₂ := by
      rw [← Finset.card_product S₁ S₂]
      refine Finset.card_bij (fun r _ ↦ e r) ?_ ?_ ?_
      · intro r hr
        simp only [S, S₁, S₂, mem_filter, mem_univ, true_and, mem_product, e,
          Equiv.coe_fn_mk] at hr ⊢
        exact ⟨hr 0, fun j ↦ hr j.succ⟩
      · intro r₁ _ r₂ _ h
        exact e.injective h
      · rintro ⟨r₀, rs⟩ hmem
        simp only [S₁, S₂, mem_product, mem_filter, mem_univ, true_and] at hmem
        refine ⟨e.symm (r₀, rs), mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_⟩, e.right_inv (r₀, rs)⟩
        refine Fin.cases hmem.1 (fun j' ↦ hmem.2 j') j
    change (#S : ℝ) / (2 ^ m : ℝ) ^ (B + 1) = (1 / 2 : ℝ) ^ (B + 1)
    rw [hcard, Nat.cast_mul, pow_succ', pow_succ', mul_div_mul_comm]
    rw [card_filter_eq_parity_eq hne, ih]

end Papers.lipics_stacs_2024_39
