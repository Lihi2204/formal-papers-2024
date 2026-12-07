module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.Operators

import Mathlib.Topology.Algebra.InfiniteSum.Module
import Papers.arxiv_2401_06501.BranchHelpers

/-!
# Analytic Differential-Recursion Branches for `ℱ₂⁽¹⁾`

Extension of `DifferentialRecursionsFirst.lean` covering the convergent analytic branches on
`‖x‖ + ‖y‖ < 1` under the zero-step or non-negative integer discrete-parameter hypotheses
(`k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁` and `k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂`) across all 5 multi-step
contiguous recursions, 10 first-order `(θ, φ)` differential relations, and 45 combined differential
recursion relations for `discreteAppellF2₁` (`arXiv:2401.06501v1`), proved under standard Lean
axioms.

## Source correspondence

- Section 5, `main.tex` lines 415–535: analytic `‖x‖ + ‖y‖ < 1` branches of the multi-step
  contiguous recursions, first-order `(θ, φ)` relations, and 45 combined differential recursions
  for `ℱ₂⁽¹⁾`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Internal Pochhammer, Shift-Summability, and Core Helpers -/

private lemma poch_add_mul_left (c : ℂ) (n : ℕ) :
    c * (ascPochhammer ℂ n).eval (c + 1) = (c + n) * (ascPochhammer ℂ n).eval c := by
  rw [← ascPochhammer_eval_succ_left, ascPochhammer_succ_eval, mul_comm]

private lemma poch_div_sub_one {c : ℂ} (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (n : ℕ) :
    (c - 1) / (ascPochhammer ℂ n).eval (c - 1) = (c - 1 + n) / (ascPochhammer ℂ n).eval c := by
  rcases n with _ | n'
  · simp
  · have hc0 : c - 1 ≠ 0 := by simpa using hc 0
    have hc' : ∀ j : ℕ, c + (j : ℂ) ≠ 0 := fun j h ↦ hc (j + 1) (by push_cast; linear_combination h)
    have hcm : c + (n' : ℂ) ≠ 0 := hc' n'
    have hpm : (ascPochhammer ℂ n').eval c ≠ 0 := ascPochhammer_eval_ne_zero hc' n'
    rw [ascPochhammer_eval_succ_left (c - 1) n', sub_add_cancel, ascPochhammer_succ_eval]
    push_cast; field_simp [hc0, hcm, hpm]; ring

private lemma ascPochhammer_neg_nat_lt_zero {L n : ℕ} (h : L < n) :
    (ascPochhammer ℂ n).eval (-(L : ℂ)) = 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
  rw [hd, show L + d + 1 = L + (d + 1) by omega, ascPochhammer_eval_add_nat]
  rw [show -(L : ℂ) + (L : ℂ) = 0 by ring, ascPochhammer_eval_succ_left]
  simp

private def f21Core (b₂ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
    ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n

private lemma f21Term_eq_core (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (m n : ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
        (ascPochhammer ℂ m).eval c₁) * f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y m n := by
  simp only [discreteAppellF2₁Term_def, f21Core]; ring

private lemma fall_shift_complex (t : ℂ) (m k : ℕ) :
    (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) *
        ((-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-(t - k))) /
        (m.factorial : ℂ) =
      (m + 1 : ℂ) * ((-1 : ℂ) ^ ((m + 1) * k) *
        (ascPochhammer ℂ ((m + 1) * k)).eval (-t)) / ((m + 1).factorial : ℂ) := by
  have h1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (m * k) = (-1 : ℂ) ^ ((m + 1) * k) := by
    rw [← pow_add]; congr 1; ring
  have h2 : (ascPochhammer ℂ k).eval (-t) * (ascPochhammer ℂ (m * k)).eval (-(t - k)) =
      (ascPochhammer ℂ ((m + 1) * k)).eval (-t) := by
    rw [show -(t - k) = -t + k by ring, show (m + 1) * k = k + m * k by ring,
      ascPochhammer_eval_add_nat]
  rw [show (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) *
      ((-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-(t - k))) =
      ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (m * k)) * ((ascPochhammer ℂ k).eval (-t) *
        (ascPochhammer ℂ (m * k)).eval (-(t - k))) by ring, h1, h2, Nat.factorial_succ]
  push_cast; field_simp [Nat.cast_add_one_ne_zero m]

private lemma tsum_shift_fst_one {f : ℕ × ℕ → ℂ} (h0 : ∀ n : ℕ, f (0, n) = 0) :
    (∑' p : ℕ × ℕ, f p) = ∑' q : ℕ × ℕ, f (q.1 + 1, q.2) := by
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1 + 1, q.2)
  have hg : Function.Injective g := fun q₁ q₂ h ↦ by
    rcases q₁ with ⟨m₁, n₁⟩; rcases q₂ with ⟨m₂, n₂⟩
    simp only [g, Prod.mk.injEq, add_left_inj] at h
    ext <;> simp [h]
  refine (hg.tsum_eq (f := f) fun p hp ↦ ?_).symm
  rcases p with ⟨m, n⟩
  rcases m with _ | m'
  · exact absurd (h0 n) hp
  · exact ⟨(m', n), rfl⟩

private lemma summable_shift_fst_one {f : ℕ × ℕ → ℂ} (h0 : ∀ n : ℕ, f (0, n) = 0)
    (hs : Summable (fun q : ℕ × ℕ ↦ f (q.1 + 1, q.2))) : Summable f := by
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1 + 1, q.2)
  have hg : Function.Injective g := fun q₁ q₂ h ↦ by
    rcases q₁ with ⟨m₁, n₁⟩; rcases q₂ with ⟨m₂, n₂⟩
    simp only [g, Prod.mk.injEq, add_left_inj] at h
    ext <;> simp [h]
  refine (hg.summable_iff (f := f) fun p hp ↦ ?_).mp hs
  rcases p with ⟨m, n⟩
  rcases m with _ | m'
  · exact h0 n
  · exact absurd ⟨(m', n), rfl⟩ hp

private lemma tsum_shift_snd_one {f : ℕ × ℕ → ℂ} (h0 : ∀ m : ℕ, f (m, 0) = 0) :
    (∑' p : ℕ × ℕ, f p) = ∑' q : ℕ × ℕ, f (q.1, q.2 + 1) := by
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1, q.2 + 1)
  have hg : Function.Injective g := fun q₁ q₂ h ↦ by
    rcases q₁ with ⟨m₁, n₁⟩; rcases q₂ with ⟨m₂, n₂⟩
    simp only [g, Prod.mk.injEq, add_left_inj] at h
    ext <;> simp [h]
  refine (hg.tsum_eq (f := f) fun p hp ↦ ?_).symm
  rcases p with ⟨m, n⟩
  rcases n with _ | n'
  · exact absurd (h0 m) hp
  · exact ⟨(m, n'), rfl⟩

private lemma summable_shift_snd_one {f : ℕ × ℕ → ℂ} (h0 : ∀ m : ℕ, f (m, 0) = 0)
    (hs : Summable (fun q : ℕ × ℕ ↦ f (q.1, q.2 + 1))) : Summable f := by
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1, q.2 + 1)
  have hg : Function.Injective g := fun q₁ q₂ h ↦ by
    rcases q₁ with ⟨m₁, n₁⟩; rcases q₂ with ⟨m₂, n₂⟩
    simp only [g, Prod.mk.injEq, add_left_inj] at h
    ext <;> simp [h]
  refine (hg.summable_iff (f := f) fun p hp ↦ ?_).mp hs
  rcases p with ⟨m, n⟩
  rcases n with _ | n'
  · exact h0 m
  · exact absurd ⟨(m, n'), rfl⟩ hp

private lemma f21_shift_x_sum_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) (pref : ℂ) :
    let g : ℕ × ℕ → ℂ := fun p ↦
      (p.1 : ℂ) * (pref * (ascPochhammer ℂ (p.1 - 1 + p.2)).eval (a + 1) *
        (ascPochhammer ℂ (p.1 - 1)).eval (b₁ + 1) / (ascPochhammer ℂ (p.1 - 1)).eval (c₁ + 1)) *
        f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y p.1 p.2
    Summable g ∧
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * pref *
          discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
        ∑' p : ℕ × ℕ, g p := by
  intro g
  have hg0 : ∀ n : ℕ, g (0, n) = 0 := fun n ↦ by simp [g]
  have hterm : ∀ m n : ℕ, g (m + 1, n) =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * pref *
        discreteAppellF2₁Term (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y (m, n) := by
    intro m n
    rw [f21Term_eq_core]; have hsh := fall_shift_complex t₁ m k₁
    simp only [g, f21Core, Nat.add_sub_cancel, pow_succ' x m]
    calc
      _ = ((m + 1 : ℂ) * ((-1 : ℂ) ^ ((m + 1) * k₁) *
            (ascPochhammer ℂ ((m + 1) * k₁)).eval (-t₁)) / ((m + 1).factorial : ℂ)) *
          ((pref * (ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval (b₁ + 1) /
            (ascPochhammer ℂ m).eval (c₁ + 1)) * ((ascPochhammer ℂ n).eval b₂ *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
            ((ascPochhammer ℂ n).eval c₂ * (n.factorial : ℂ)) * (x * x ^ m) * y ^ n)) := by
            push_cast; ring
      _ = _ := by rw [← hsh]; ring
  have hcase : (k₁ = 0 ∨ ∃ n₁' : ℕ, t₁ - (k₁ : ℂ) = n₁') ∨
      (∃ n₁ : ℕ, t₁ = n₁ ∧ n₁ < k₁) := by
    rcases ht₁ with rfl | ⟨n₁, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · by_cases hk : k₁ ≤ n₁
      · exact Or.inl (Or.inr ⟨n₁ - k₁, by rw [Nat.cast_sub hk]⟩)
      · exact Or.inr ⟨n₁, rfl, lt_of_not_ge hk⟩
  rcases hcase with ht₁' | ⟨n₁, rfl, hlt⟩
  · have hs := (summable_discreteAppellF2₁Term (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂
      (t₁ - k₁) t₂ k₁ k₂ ht₁' ht₂ hxy).mul_left
      (((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * pref)
    have hs' : Summable (fun q : ℕ × ℕ ↦ g (q.1 + 1, q.2)) :=
      hs.congr fun q ↦ (hterm q.1 q.2).symm
    refine ⟨summable_shift_fst_one hg0 hs', ?_⟩
    rw [tsum_shift_fst_one hg0, discreteAppellF2₁_def, ← tsum_mul_left]
    exact tsum_congr fun q ↦ (hterm q.1 q.2).symm
  · have hz0 : (ascPochhammer ℂ k₁).eval (-(n₁ : ℂ)) = 0 := ascPochhammer_neg_nat_lt_zero hlt
    have hgz : ∀ p : ℕ × ℕ, g p = 0 := fun p ↦ by
      rcases p with ⟨m, n⟩
      rcases m with _ | m'
      · exact hg0 n
      · have hmk : n₁ < (m' + 1) * k₁ :=
          lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k₁ (Nat.succ_pos m'))
        simp only [g, f21Core, ascPochhammer_neg_nat_lt_zero hmk]; ring
    refine ⟨summable_zero.congr fun p ↦ (hgz p).symm, ?_⟩
    simp only [hz0, mul_zero, zero_mul, tsum_congr hgz, tsum_zero]

private lemma f21_y_sum_core_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    let g : ℕ × ℕ → ℂ := fun p ↦
      (p.2 : ℂ) * ((ascPochhammer ℂ (p.1 + (p.2 - 1))).eval (a + 1) *
        (ascPochhammer ℂ p.1).eval b₁ / (ascPochhammer ℂ p.1).eval c₁) *
        f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y p.1 p.2
    Summable g ∧
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
          discreteAppellF2₁ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y =
        ∑' p : ℕ × ℕ, g p := by
  intro g
  have hg0 : ∀ m : ℕ, g (m, 0) = 0 := fun m ↦ by simp [g]
  have hterm : ∀ m n : ℕ, g (m, n + 1) =
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
        discreteAppellF2₁Term (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y (m, n) := by
    intro m n
    rw [f21Term_eq_core]; have hsh := fall_shift_complex t₂ n k₂
    have hb := (ascPochhammer_eval_succ_left b₂ n).symm
    have hc := (ascPochhammer_eval_succ_left c₂ n).symm
    simp only [g, f21Core, Nat.add_sub_cancel, pow_succ' y n]
    calc
      _ = ((n + 1 : ℂ) * ((-1 : ℂ) ^ ((n + 1) * k₂) *
            (ascPochhammer ℂ ((n + 1) * k₂)).eval (-t₂)) / ((n + 1).factorial : ℂ)) *
          (((ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval b₁ /
            (ascPochhammer ℂ m).eval c₁) * ((ascPochhammer ℂ (n + 1)).eval b₂ *
            ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) /
            ((ascPochhammer ℂ (n + 1)).eval c₂ * (m.factorial : ℂ)) * x ^ m * (y * y ^ n))) := by
            push_cast; ring
      _ = _ := by rw [← hsh, ← hb, ← hc]; ring
  have hcase : (k₂ = 0 ∨ ∃ n₂' : ℕ, t₂ - (k₂ : ℂ) = n₂') ∨
      (∃ n₂ : ℕ, t₂ = n₂ ∧ n₂ < k₂) := by
    rcases ht₂ with rfl | ⟨n₂, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · by_cases hk : k₂ ≤ n₂
      · exact Or.inl (Or.inr ⟨n₂ - k₂, by rw [Nat.cast_sub hk]⟩)
      · exact Or.inr ⟨n₂, rfl, lt_of_not_ge hk⟩
  rcases hcase with ht₂' | ⟨n₂, rfl, hlt⟩
  · have hs := (summable_discreteAppellF2₁Term (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1)
      t₁ (t₂ - k₂) k₁ k₂ ht₁ ht₂' hxy).mul_left
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂)
    have hs' : Summable (fun q : ℕ × ℕ ↦ g (q.1, q.2 + 1)) :=
      hs.congr fun q ↦ (hterm q.1 q.2).symm
    refine ⟨summable_shift_snd_one hg0 hs', ?_⟩
    rw [tsum_shift_snd_one hg0, discreteAppellF2₁_def, ← tsum_mul_left]
    exact tsum_congr fun q ↦ (hterm q.1 q.2).symm
  · have hz0 : (ascPochhammer ℂ k₂).eval (-(n₂ : ℂ)) = 0 := ascPochhammer_neg_nat_lt_zero hlt
    have hgz : ∀ p : ℕ × ℕ, g p = 0 := fun p ↦ by
      rcases p with ⟨m, n⟩
      rcases n with _ | n'
      · exact hg0 m
      · have hnk : n₂ < (n' + 1) * k₂ :=
          lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k₂ (Nat.succ_pos n'))
        simp only [g, f21Core, ascPochhammer_neg_nat_lt_zero hnk]; ring
    refine ⟨summable_zero.congr fun p ↦ (hgz p).symm, ?_⟩
    simp only [hz0, mul_zero, zero_mul, zero_div, tsum_congr hgz, tsum_zero]

/-! ### Section 2: Multi-Step Contiguous Recursions on `‖x‖ + ‖y‖ < 1` -/

private lemma f21_step_add_a_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
          discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
          discreteAppellF2₁ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  obtain ⟨hsx, hx⟩ := f21_shift_x_sum_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy (b₁ / c₁)
  obtain ⟨hsy, hy⟩ := f21_y_sum_core_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  have hsa := summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  rw [add_assoc, show ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
      discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * (b₁ / c₁) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, hy, discreteAppellF2₁_def, discreteAppellF2₁_def, ← hsx.tsum_add hsy,
    ← hsa.tsum_add (hsx.add hsy)]
  refine tsum_congr fun p ↦ ?_
  rcases p with ⟨m, n⟩
  simp only [f21Term_eq_core]
  have hdiff : ∀ k : ℕ, (ascPochhammer ℂ (k + 1)).eval (a + 1) =
      (ascPochhammer ℂ (k + 1)).eval a + (k + 1 : ℂ) * (ascPochhammer ℂ k).eval (a + 1) :=
    fun k ↦ by rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
  rcases m with _ | m' <;> rcases n with _ | n'
  · simp
  · simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    rw [hdiff n']; push_cast; ring
  · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [hdiff m', ascPochhammer_eval_succ_left b₁ m', ascPochhammer_eval_succ_left c₁ m']
    push_cast; ring
  · simp only [Nat.add_sub_cancel]
    rw [show m' + 1 + (n' + 1) = (m' + 1 + n') + 1 by ring, hdiff (m' + 1 + n'),
      show m' + (n' + 1) = m' + 1 + n' by ring,
      ascPochhammer_eval_succ_left b₁ m', ascPochhammer_eval_succ_left c₁ m']
    push_cast; ring

private lemma f21_step_add_b₁_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y := by
  obtain ⟨hsx, hx⟩ := f21_shift_x_sum_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy (a / c₁)
  have hsb := summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  rw [show ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
      discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * (a / c₁) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, discreteAppellF2₁_def, discreteAppellF2₁_def, ← hsb.tsum_add hsx]
  refine tsum_congr fun p ↦ ?_
  rcases p with ⟨m, n⟩
  simp only [f21Term_eq_core]
  rcases m with _ | m'
  · simp
  · have hb : (ascPochhammer ℂ (m' + 1)).eval (b₁ + 1) = (ascPochhammer ℂ (m' + 1)).eval b₁ +
        (m' + 1 : ℂ) * (ascPochhammer ℂ m').eval (b₁ + 1) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
    simp only [Nat.add_sub_cancel]
    rw [hb, show m' + 1 + n = m' + n + 1 by ring, ascPochhammer_eval_succ_left a (m' + n),
      ascPochhammer_eval_succ_left c₁ m']; push_cast; ring

private lemma f21_step_sub_c₁_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * b₁ * x *
          discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y /
            ((c₁ - 1) * c₁) := by
  obtain ⟨hsx, hx⟩ := f21_shift_x_sum_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
    (a * b₁ / ((c₁ - 1) * c₁))
  have hsc := summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  rw [show (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * b₁ * x *
      discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y /
        ((c₁ - 1) * c₁) =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * (a * b₁ / ((c₁ - 1) * c₁)) *
        discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, discreteAppellF2₁_def, discreteAppellF2₁_def, ← hsc.tsum_add hsx]
  refine tsum_congr fun p ↦ ?_
  rcases p with ⟨m, n⟩
  simp only [f21Term_eq_core]
  rcases m with _ | m'
  · simp
  · have hc0 : c₁ - 1 ≠ 0 := by simpa using hc₁ 0
    have hinv : 1 / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1) =
        1 / (ascPochhammer ℂ (m' + 1)).eval c₁ +
          (m' + 1 : ℂ) / ((c₁ - 1) * (ascPochhammer ℂ (m' + 1)).eval c₁) := by
      refine mul_left_cancel₀ hc0 ?_
      calc
        _ = (c₁ - 1) / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1) := by ring
        _ = (c₁ - 1 + ↑(m' + 1)) / (ascPochhammer ℂ (m' + 1)).eval c₁ :=
          poch_div_sub_one hc₁ (m' + 1)
        _ = (c₁ - 1) / (ascPochhammer ℂ (m' + 1)).eval c₁ +
              (↑m' + 1) / (ascPochhammer ℂ (m' + 1)).eval c₁ := by push_cast; rw [add_div]
        _ = _ := by rw [mul_add, mul_one_div, mul_div_assoc', mul_div_mul_left _ _ hc0]
    simp only [Nat.add_sub_cancel]
    calc
      _ = ((ascPochhammer ℂ (m' + 1 + n)).eval a * (ascPochhammer ℂ (m' + 1)).eval b₁) *
            (1 / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1)) *
            f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y (m' + 1) n := by ring
      _ = _ := by
        rw [hinv, show m' + 1 + n = m' + n + 1 by ring, ascPochhammer_eval_succ_left a (m' + n),
          ascPochhammer_eval_succ_left b₁ m', ascPochhammer_eval_succ_left c₁ m']
        simp only [div_eq_mul_inv, mul_inv]; push_cast; ring

/-- Multi-step contiguous recursion shifting `a` to `a + s` on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾`
under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_recursion_add_a_of_summable (s : ℕ) (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ (a + s) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + r) (b₁ + 1) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + r) b₁ (b₂ + 1) c₁ (c₂ + 1)
            t₁ (t₂ - k₂) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      f21_step_add_a_summable (a + s) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s)]
    push_cast; ring

/-- Multi-step contiguous recursion shifting `a` to `a - s` on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾`
under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_recursion_sub_a_of_summable (s : ℕ) (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ (a - s) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (a - r) (b₁ + 1) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (a - r) b₁ (b₂ + 1) c₁ (c₂ + 1)
            t₁ (t₂ - k₂) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f21_step_add_a_summable (a - (s + 1 : ℕ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
    rw [show a - ((s + 1 : ℕ) : ℂ) + 1 = a - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih - hstep

/-- Multi-step contiguous recursion shifting `b₁` to `b₁ + s` on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾`
under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_recursion_add_b₁_of_summable (s : ℕ) (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a (b₁ + s) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + 1) (b₁ + r) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      f21_step_add_b₁_summable a (b₁ + s) b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s)]
    push_cast; ring

/-- Multi-step contiguous recursion shifting `b₁` to `b₁ - s` on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾`
under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_recursion_sub_b₁_of_summable (s : ℕ) (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a (b₁ - s) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (a + 1) (b₁ - r) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f21_step_add_b₁_summable a (b₁ - (s + 1 : ℕ)) b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
    rw [show b₁ - ((s + 1 : ℕ) : ℂ) + 1 = b₁ - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ]; linear_combination ih - hstep

/-- Multi-step contiguous recursion shifting `c₁` to `c₁ - s` on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾`
under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_recursion_sub_c₁_of_summable (s : ℕ) (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ (c₁ - s) c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * b₁ * x *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + 1) (b₁ + 1) b₂ (c₁ + 2 - r) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y / ((c₁ - r) * (c₁ - r + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc_prev : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ (m + 1) (by push_cast; linear_combination h)
    have hc_step : ∀ m : ℕ, (c₁ - (s : ℂ)) - 1 + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ m (by push_cast; linear_combination h)
    have hstep := f21_step_sub_c₁_summable a b₁ b₂ (c₁ - s) c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hc_step hxy
    rw [show c₁ - ((s + 1 : ℕ) : ℂ) = (c₁ - (s : ℂ)) - 1 by push_cast; ring, hstep, ih hc_prev,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      show c₁ - (s : ℂ) + 1 = c₁ + 2 - ((s + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((c₁ - (s : ℂ)) - 1) * (c₁ - (s : ℂ)) =
        (c₁ - ((s + 1 : ℕ) : ℂ)) * (c₁ - ((s + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
    ring

/-! ### Section 3: First-Order `(θ, φ)` Differential Relations on `‖x‖ + ‖y‖ < 1` -/

private def linOp (α β γ : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α * G x y + β * eulerThetaX G x y + γ * eulerPhiY G x y

private lemma rw_tp (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftThetaPhi c G = linOp c 1 1 G :=
  funext fun _ ↦ funext fun _ ↦ by simp only [eulerShiftThetaPhi_apply, linOp, one_mul]

private lemma rw_t (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftTheta c G = linOp c 1 0 G :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [eulerShiftTheta_apply, linOp, one_mul, zero_mul, add_zero]

private lemma rw_p (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftPhi c G = linOp c 0 1 G :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [eulerShiftPhi_apply, linOp, one_mul, zero_mul, add_zero]

private lemma linOp_const_mul (α β γ c : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) :
    linOp α β γ (fun u v ↦ c * G u v) x y = c * linOp α β γ G x y := by
  simp only [linOp, eulerThetaX_const_mul, eulerPhiY_const_mul]; ring

private lemma linOp_congr_ball {α β γ : ℂ} {G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ}
    (hxy : ‖x‖ + ‖y‖ < 1) (h : ∀ u v : ℂ, ‖u‖ + ‖v‖ < 1 → G₁ u v = G₂ u v) :
    linOp α β γ G₁ x y = linOp α β γ G₂ x y := by
  have hx : ∀ᶠ u in nhds x, G₁ u y = G₂ u y := by
    refine Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 - ‖y‖)).mem_nhds
      (by simp [Metric.mem_ball, dist_zero_right]; linarith)) fun u hu ↦ h u y ?_
    simp only [Metric.mem_ball, dist_zero_right] at hu; linarith
  have hy : ∀ᶠ v in nhds y, G₁ x v = G₂ x v := by
    refine Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 - ‖x‖)).mem_nhds
      (by simp [Metric.mem_ball, dist_zero_right]; linarith)) fun v hv ↦ h x v ?_
    simp only [Metric.mem_ball, dist_zero_right] at hv; linarith
  simp only [linOp, eulerThetaX_def, eulerPhiY_def, h x y hxy,
    Filter.EventuallyEq.deriv_eq hx, Filter.EventuallyEq.deriv_eq hy]

private lemma f21_mul_eq_linOp_summable {s α β γ a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ : ℂ}
    {k₁ k₂ : ℕ} (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1)
    (h : ∀ m n : ℕ,
      s * discreteAppellF2₁Term a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y (m, n) =
        (α + β * (m : ℂ) + γ * (n : ℂ)) *
          discreteAppellF2₁Term a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ x y (m, n)) :
    s * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y =
      linOp α β γ (fun u v ↦
        discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ u v) x y := by
  have heul := discreteAppellF2₁_eulerLin_of_summable α β γ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂
    ht₁ ht₂ hxy
  change linOp α β γ (fun u v ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ u v) x y =
    _ at heul
  rw [heul, discreteAppellF2₁_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [h p.1 p.2]
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]; ring

/-- First-order differential relation (1) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_a_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftThetaPhi a
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_tp]
  refine f21_mul_eq_linOp_summable ht₁ ht₂ hxy fun m n ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rw [show a * ((ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ * ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      ((a * (ascPochhammer ℂ (m + n)).eval (a + 1)) * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ * ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
  push_cast; ring

/-- First-order differential relation (2) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_a_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftThetaPhi (a - 1)
        (fun u v ↦ discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      (a - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₁_diff_rel_a_add_of_summable (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy).symm

/-- First-order differential relation (3) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_b₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftTheta b₁
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_t]
  refine f21_mul_eq_linOp_summable ht₁ ht₂ hxy fun m n ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rw [show b₁ * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (b₁ + 1) *
      (ascPochhammer ℂ n).eval b₂ * ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      ((ascPochhammer ℂ (m + n)).eval a * (b₁ * (ascPochhammer ℂ m).eval (b₁ + 1)) *
      (ascPochhammer ℂ n).eval b₂ * ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
  ring

/-- First-order differential relation (4) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_b₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftTheta (b₁ - 1)
        (fun u v ↦ discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      (b₁ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₁_diff_rel_b₁_add_of_summable a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy).symm

/-- First-order differential relation (5) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_b₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₂ * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftPhi b₂
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_p]
  refine f21_mul_eq_linOp_summable ht₁ ht₂ hxy fun m n ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rw [show b₂ * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval (b₂ + 1) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (b₂ * (ascPochhammer ℂ n).eval (b₂ + 1)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
  ring

/-- First-order differential relation (6) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_b₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftPhi (b₂ - 1)
        (fun u v ↦ discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      (b₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₁_diff_rel_b₂_add_of_summable a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy).symm

/-- First-order differential relation (7) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_c₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftTheta (c₁ - 1)
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_t]
  refine f21_mul_eq_linOp_summable ht₁ ht₂ hxy fun m n ↦ ?_
  have hp := poch_div_sub_one hc₁ m
  simp only [discreteAppellF2₁Term_def]
  rw [show (c₁ - 1) * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval (c₁ - 1) * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((c₁ - 1) / (ascPochhammer ℂ m).eval (c₁ - 1)) /
      ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) *
      x ^ m * y ^ n by ring, hp]
  ring

/-- First-order differential relation (8) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftTheta c₁
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y =
      c₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₁_diff_rel_c₁_sub_of_summable a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
      (fun m ↦ by simpa [add_sub_cancel_right] using hc₁ m) hxy).symm

/-- First-order differential relation (9) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (c₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      eulerShiftPhi (c₂ - 1)
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_p]
  refine f21_mul_eq_linOp_summable ht₁ ht₂ hxy fun m n ↦ ?_
  have hp := poch_div_sub_one hc₂ n
  simp only [discreteAppellF2₁Term_def]
  rw [show (c₂ - 1) * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval (c₂ - 1) *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((c₂ - 1) / (ascPochhammer ℂ n).eval (c₂ - 1)) /
      ((ascPochhammer ℂ m).eval c₁ * (m.factorial : ℂ) * (n.factorial : ℂ)) *
      x ^ m * y ^ n by ring, hp]
  ring

/-- First-order differential relation (10) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rel_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftPhi c₂
        (fun u v ↦ discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y =
      c₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₁_diff_rel_c₂_sub_of_summable a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ ht₁ ht₂
      (fun n ↦ by simpa [add_sub_cancel_right] using hc₂ n) hxy).symm

/-! ### Section 4: Combined `(θ, φ)` Differential Recursion Relations on `‖x‖ + ‖y‖ < 1` -/

private lemma rel_a_add_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    a * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v =
      linOp a 1 1 (fun s w ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_tp]
  exact discreteAppellF2₁_diff_rel_a_add_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ huv

private lemma rel_a_sub_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    linOp (a - 1) 1 1
        (fun s w ↦ discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (a - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_tp]
  exact discreteAppellF2₁_diff_rel_a_sub_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ huv

private lemma rel_b₁_add_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    b₁ * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v =
      linOp b₁ 1 0 (fun s w ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_b₁_add_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ huv

private lemma rel_b₁_sub_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    linOp (b₁ - 1) 1 0
        (fun s w ↦ discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (b₁ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_b₁_sub_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ huv

private lemma rel_b₂_add_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    b₂ * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v =
      linOp b₂ 0 1 (fun s w ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_b₂_add_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ huv

private lemma rel_b₂_sub_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    linOp (b₂ - 1) 0 1
        (fun s w ↦ discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (b₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_b₂_sub_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ huv

private lemma rel_c₁_sub_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v =
      linOp (c₁ - 1) 1 0
        (fun s w ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_c₁_sub_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hc₁ huv

private lemma rel_c₁_add_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    linOp c₁ 1 0
        (fun s w ↦ discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ s w) u v =
      c₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_c₁_add_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hc₁ huv

private lemma rel_c₂_sub_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    (c₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v =
      linOp (c₂ - 1) 0 1
        (fun s w ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_c₂_sub_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hc₂ huv

private lemma rel_c₂_add_s {a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    linOp c₂ 0 1
        (fun s w ↦ discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ s w) u v =
      c₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_c₂_add_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hc₂ huv

private lemma diff_rec_rr_s {p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ}
    {k₁ k₂ : ℕ} (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1)
    (h1 : ∀ u v, ‖u‖ + ‖v‖ < 1 → p₁ * G₁ u v = linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v)
    (h2 : ∀ u v, ‖u‖ + ‖v‖ < 1 → p₂ * G₂ u v = linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v) :
    p₁ * linOp α₂ β₂ γ₂ G₁ x y - p₂ * linOp α₁ β₁ γ₁ G₂ x y = 0 := by
  have hcomm := discreteAppellF2₁_eulerLin_comm_of_summable α₁ β₁ γ₁ α₂ β₂ γ₂
    a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  change linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v) x y =
    linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v) x y at hcomm
  rw [← linOp_const_mul, linOp_congr_ball hxy h1,
    ← linOp_const_mul, linOp_congr_ball hxy h2, hcomm, sub_self]

private lemma diff_rec_rl_s {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ}
    {k₁ k₂ : ℕ} {G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) (hp : p = p₁ * p₂)
    (h1 : ∀ u v, ‖u‖ + ‖v‖ < 1 → p₁ * G₁ u v = linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v)
    (h2 : ∀ u v, ‖u‖ + ‖v‖ < 1 → linOp α₂ β₂ γ₂ G₂ u v =
      p₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) :
    p * G₁ x y - linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ G₂ u v) x y = 0 := by
  rw [linOp_congr_ball hxy h2, linOp_const_mul, ← h1 x y hxy, hp]; ring

private lemma diff_rec_rl_swap_s
    {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ : ℂ}
    {k₁ k₂ : ℕ} (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {G₁ : ℂ → ℂ → ℂ} {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) (hp : p = p₁ * p₂)
    (h1 : ∀ u v, ‖u‖ + ‖v‖ < 1 → p₁ * G₁ u v = linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v)
    (h2 : ∀ u v, ‖u‖ + ‖v‖ < 1 → linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ s w) u v =
      p₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) :
    p * G₁ x y - linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ s w) u v) x y = 0 := by
  have hcomm := discreteAppellF2₁_eulerLin_comm_of_summable α₁ β₁ γ₁ α₂ β₂ γ₂
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  change linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ s w) u v) x y =
    linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ s w) u v) x y at hcomm
  rw [← hcomm]; exact diff_rec_rl_s hxy hp h1 h2

private lemma diff_rec_lr_swap_s
    {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ : ℂ}
    {k₁ k₂ : ℕ} (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {G₂ : ℂ → ℂ → ℂ} {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) (hp : p = p₂ * p₁)
    (h1 : ∀ u v, ‖u‖ + ‖v‖ < 1 → linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ s w) u v =
      p₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v)
    (h2 : ∀ u v, ‖u‖ + ‖v‖ < 1 → p₂ * G₂ u v = linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v) :
    linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ s w) u v) x y -
      p * G₂ x y = 0 := by
  have h := diff_rec_rl_swap_s ht₁ ht₂ hxy hp h2 h1
  linear_combination -h

private lemma diff_rec_ll_s {p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ}
    {k₁ k₂ : ℕ} {G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : linOp α₁ β₁ γ₁ G₁ x y =
      p₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y)
    (h2 : linOp α₂ β₂ γ₂ G₂ x y =
      p₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y) :
    p₂ * linOp α₁ β₁ γ₁ G₁ x y - p₁ * linOp α₂ β₂ γ₂ G₂ x y = 0 := by
  rw [h1, h2]; ring

private lemma hc_sub_to_add {c : ℂ} (hc : ∀ m : ℕ, c - 1 + (m : ℂ) ≠ 0) :
    ∀ m : ℕ, c + (m : ℂ) ≠ 0 :=
  fun m h ↦ hc (m + 1) (by push_cast; linear_combination h)

/-- Combined differential recursion (1) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_a_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * (a - 1) * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftThetaPhi (a - 1) (fun p q ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_a_sub_s ht₁ ht₂ h)

/-- Combined differential recursion (2) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * (b₁ - 1) * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₁_sub_s ht₁ ht₂ h)

/-- Combined differential recursion (3) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * (b₂ - 1) * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₂_sub_s ht₁ ht₂ h)

/-- Combined differential recursion (4) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * c₁ * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_add_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (5) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * c₂ * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_add_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (6) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      b₁ * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)

/-- Combined differential recursion (7) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      b₂ * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)

/-- Combined differential recursion (8) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (9) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    a * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_a_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (10) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      b₁ * (a - 1) * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_a_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)

/-- Combined differential recursion (11) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      b₂ * (a - 1) * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_a_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)

/-- Combined differential recursion (12) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (a - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_a_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (13) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (a - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_a_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (14) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (b₁ - 1) * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_ll_s (rel_a_sub_s ht₁ ht₂ hxy) (rel_b₁_sub_s ht₁ ht₂ hxy)

/-- Combined differential recursion (15) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (b₂ - 1) * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_ll_s (rel_a_sub_s ht₁ ht₂ hxy) (rel_b₂_sub_s ht₁ ht₂ hxy)

/-- Combined differential recursion (16) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₁ * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_ll_s (rel_a_sub_s ht₁ ht₂ hxy) (rel_c₁_add_s ht₁ ht₂ hc₁ hxy)

/-- Combined differential recursion (17) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₂ * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_ll_s (rel_a_sub_s ht₁ ht₂ hxy) (rel_c₂_add_s ht₁ ht₂ hc₂ hxy)

/-- Combined differential recursion (18) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * (b₁ - 1) * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta b₁ (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₁_sub_s ht₁ ht₂ h)

/-- Combined differential recursion (19) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      b₂ * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)

/-- Combined differential recursion (20) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * (b₂ - 1) * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta b₁ (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₂_sub_s ht₁ ht₂ h)

/-- Combined differential recursion (21) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (22) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (23) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * c₁ * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_add_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (24) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₁ * c₂ * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₁_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_add_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (25) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_b₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₂ * (b₁ - 1) * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi b₂ (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₁_sub_s ht₁ ht₂ h)

/-- Combined differential recursion (26) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_b₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₂ * (b₂ - 1) * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi b₂ (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl_s hxy rfl (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_b₂_sub_s ht₁ ht₂ h)

/-- Combined differential recursion (27) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₂ * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (28) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₂ * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (29) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₂ * c₁ * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_add_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (30) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    b₂ * c₂ * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₂_add_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_add_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (31) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_b₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (b₂ - 1) * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₁ - 1) * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_ll_s (rel_b₁_sub_s ht₁ ht₂ hxy) (rel_b₂_sub_s ht₁ ht₂ hxy)

/-- Combined differential recursion (32) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftTheta (b₁ - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (b₁ - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₁_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (33) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftTheta (b₁ - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (b₁ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₁_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (34) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₁ * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₁ - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_ll_s (rel_b₁_sub_s ht₁ ht₂ hxy) (rel_c₁_add_s ht₁ ht₂ hc₁ hxy)

/-- Combined differential recursion (35) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₂ * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₁ - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_ll_s (rel_b₁_sub_s ht₁ ht₂ hxy) (rel_c₂_add_s ht₁ ht₂ hc₂ hxy)

/-- Combined differential recursion (36) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₁_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftPhi (b₂ - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (b₂ - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₂_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)

/-- Combined differential recursion (37) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftPhi (b₂ - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (b₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_p]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy rfl (fun _ _ h ↦ rel_b₂_sub_s ht₁ ht₂ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (38) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₁ * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₂ - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_ll_s (rel_b₂_sub_s ht₁ ht₂ hxy) (rel_c₁_add_s ht₁ ht₂ hc₁ hxy)

/-- Combined differential recursion (39) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₂ * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₂ - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_ll_s (rel_b₂_sub_s ht₁ ht₂ hxy) (rel_c₂_add_s ht₁ ht₂ hc₂ hxy)

/-- Combined differential recursion (40) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₁_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₁ * (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl_s hxy (mul_comm _ _) (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)
    (fun _ _ h ↦ rel_c₁_add_s ht₁ ht₂ (hc_sub_to_add hc₁) h)

/-- Combined differential recursion (41) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    (c₁ - 1) * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_s ht₁ ht₂ hxy (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (42) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₂ * (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_s hxy (mul_comm _ _) (fun _ _ h ↦ rel_c₁_sub_s ht₁ ht₂ hc₁ h)
    (fun _ _ h ↦ rel_c₂_add_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (43) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_c₁_add_c₂_sub_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      c₁ * (c₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap_s ht₁ ht₂ hxy (mul_comm _ _) (fun _ _ h ↦ rel_c₁_add_s ht₁ ht₂ hc₁ h)
    (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)

/-- Combined differential recursion (44) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_c₁_add_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₂ * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y -
      c₁ * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_ll_s (rel_c₁_add_s ht₁ ht₂ hc₁ hxy) (rel_c₂_add_s ht₁ ht₂ hc₂ hxy)

/-- Combined differential recursion (45) on `‖x‖ + ‖y‖ < 1` for `ℱ₂⁽¹⁾` under `ht₁, ht₂`. -/
theorem discreteAppellF2₁_diff_rec_c₂_sub_c₂_add_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    c₂ * (c₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi (c₂ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl_s hxy (mul_comm _ _) (fun _ _ h ↦ rel_c₂_sub_s ht₁ ht₂ hc₂ h)
    (fun _ _ h ↦ rel_c₂_add_s ht₁ ht₂ (hc_sub_to_add hc₂) h)

end Papers.arxiv_2401_06501

end
