module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2403_10678.PermutationAttempt
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import Mathlib.Data.Fin.Rev
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-permutations and Section 4 examples

This module formalizes Theorem 4.4 and the subsequent examples from Section 4 of
*On the $N$-set occupancy problem* (Demeter–Zhang), using standard Lean axioms:

* `quasiPerm_of_inv_dist_gap`: Theorem 4.4 constructing quasi-permutations satisfying both
  dyadic harmonic sum bounds `(1)` and `(2)` from `|f n - f m| ≥ c / |n - m|`.
* `fract_mul_badlyApproximable_gap` and `fract_mul_quadraticIrrational_gap`: verification of
  Theorem 4.4's hypothesis for `f n = Int.fract (n * θ)` with badly approximable and quadratic
  irrational `θ`.
* `irrational_fract_lineTube_ge_sqrt`: Dirichlet collinearity failure for `N * Int.fract (n * θ)`
  giving `⌊√N⌋` collinear points for every irrational `θ`.
* `bitReversePerm`, `bitReversePerm_involutive`, `bitReversePerm_eq_sum`,
  `card_fixedPoints_bitReversePerm_ge`, and `bitReversePerm_lineTube_ge_sqrt`: the base-2
  bit-reversal permutation and its `2 ^ (t / 2)` fixed-point palindromes.
-/

public section

namespace Papers.arxiv_2403_10678

private lemma one_le_abs_sub_fin {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    (1 : ℝ) ≤ |(n : ℝ) - m| := by
  have hne : (n : ℤ) ≠ m := by exact_mod_cast Fin.val_ne_of_ne hnm
  have h1 : (1 : ℤ) ≤ |(n : ℤ) - m| := Int.one_le_abs (sub_ne_zero.mpr hne)
  exact_mod_cast h1

private lemma abs_sub_fin_pos {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    0 < |(n : ℝ) - m| :=
  lt_of_lt_of_le zero_lt_one (one_le_abs_sub_fin hnm)

private lemma abs_sub_fin_lt {N : ℕ} (n m : Fin N) : |(n : ℝ) - m| < N := by
  have hn : (n : ℝ) < N := by exact_mod_cast n.isLt
  have hm : (m : ℝ) < N := by exact_mod_cast m.isLt
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [abs_lt]
  constructor <;> linarith

private lemma exists_two_pow_gt (x : ℝ) : ∃ k : ℕ, x < (2 : ℝ) ^ k := by
  refine ⟨Nat.ceil x + 1, ?_⟩
  have h1 : x ≤ Nat.ceil x := Nat.le_ceil x
  have h2 : (Nat.ceil x : ℝ) < (2 : ℝ) ^ Nat.ceil x := by
    exact_mod_cast Nat.lt_two_pow_self (n := Nat.ceil x)
  have h3 : (2 : ℝ) ^ Nat.ceil x < (2 : ℝ) ^ (Nat.ceil x + 1) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  linarith

/-! ### Theorem 4.4: quasi-permutations from reciprocal separation -/

private lemma card_separated_nat_le {S : Finset ℕ} {k : ℕ} {Δ : ℝ}
    (hΔpos : 0 < Δ) (hΔlt : Δ < (2 : ℝ) ^ k)
    (hbound : ∀ x ∈ S, 2 ^ k ≤ x ∧ x < 2 ^ (k + 1))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Δ ≤ |(x : ℝ) - y|) :
    (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ k / Δ := by
  have haux : ∀ n : ℕ, ∀ A : Finset ℕ, A.card = n →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Δ ≤ |(x : ℝ) - y|) →
      (hA : A.Nonempty) →
      ((n : ℝ) - 1) * Δ ≤ (A.max' hA : ℝ) - (A.min' hA : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro A hcard _ hA
      rw [Finset.card_eq_zero.mp hcard] at hA
      exact False.elim (Finset.not_nonempty_empty hA)
    | succ m ih =>
      intro A hcard hsepA hA
      rcases m with _ | m'
      · have : A.max' hA = A.min' hA := by
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
          simp
        simp [this]
      · let a := A.min' hA
        have haA : a ∈ A := Finset.min'_mem A hA
        let A' := A.erase a
        have hA'card : A'.card = m' + 1 := by
          rw [Finset.card_erase_of_mem haA, hcard]
          simp
        have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
        let b := A'.min' hA'ne
        have hbA' : b ∈ A' := Finset.min'_mem A' hA'ne
        have hbA : b ∈ A := Finset.mem_of_mem_erase hbA'
        have hab : a < b := lt_of_le_of_ne (Finset.min'_le A b hbA)
          (Finset.ne_of_mem_erase hbA').symm
        have hΔab : Δ ≤ (b : ℝ) - a := by
          have h1 := hsepA a haA b hbA hab.ne
          rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hab)), neg_sub] at h1
          exact h1
        have hmax : A'.max' hA'ne ≤ A.max' hA :=
          Finset.max'_le A' _ _ fun x hx ↦ Finset.le_max' A x (Finset.mem_of_mem_erase hx)
        have ih_A' := ih A' hA'card
          (fun x hx y hy hxy ↦ hsepA x (Finset.mem_of_mem_erase hx) y
            (Finset.mem_of_mem_erase hy) hxy) hA'ne
        have hmaxR : (A'.max' hA'ne : ℝ) ≤ A.max' hA := by exact_mod_cast hmax
        push_cast at ih_A' ⊢
        linarith
  by_cases hSne : S.Nonempty
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hSne)) with h1 | h2
    · rw [← h1, Nat.cast_one]
      have h1_le : 1 ≤ (2 : ℝ) ^ k / Δ := (one_le_div hΔpos).mpr hΔlt.le
      calc (1 : ℝ) ≤ 2 * 1 := by norm_num
        _ ≤ 2 * ((2 : ℝ) ^ k / Δ) := by linarith
        _ = 2 * (2 : ℝ) ^ k / Δ := by ring
    · have hgap := haux S.card S rfl hsep hSne
      have hmin_ge : (2 : ℝ) ^ k ≤ (S.min' hSne : ℝ) := by
        exact_mod_cast (hbound _ (Finset.min'_mem S hSne)).1
      have hmax_lt : (S.max' hSne : ℝ) < (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast (hbound _ (Finset.max'_mem S hSne)).2
      have hdiff_lt : (S.max' hSne : ℝ) - (S.min' hSne : ℝ) < (2 : ℝ) ^ k := by
        rw [pow_succ] at hmax_lt
        linarith
      have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      have hle_two : (S.card : ℝ) ≤ 2 * ((S.card : ℝ) - 1) := by linarith
      have hle_div : (S.card : ℝ) - 1 ≤ (2 : ℝ) ^ k / Δ :=
        (le_div_iff₀ hΔpos).mpr (hgap.trans hdiff_lt.le)
      calc (S.card : ℝ) ≤ 2 * ((S.card : ℝ) - 1) := hle_two
        _ ≤ 2 * ((2 : ℝ) ^ k / Δ) := by linarith
        _ = 2 * (2 : ℝ) ^ k / Δ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma dyadic_shell_card_le {N : ℕ} {π : Fin N → ℝ} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → c * N / |(m₁ : ℝ) - m₂| ≤ |π m₁ - π m₂|)
    {n : Fin N} {k : ℕ} {B : ℝ} (hB : 0 < B) (A : Finset (Fin N))
    (hA_dist : ∀ m ∈ A, m ≠ n ∧ (2 : ℝ) ^ k ≤ |(n : ℝ) - m| ∧ |(n : ℝ) - m| < (2 : ℝ) ^ (k + 1))
    (hA_val : ∀ m ∈ A, |π m - π n| ≤ B) :
    (A.card : ℝ) ≤ 8 * (2 : ℝ) ^ k * B / (c * N) := by
  by_cases hAne : A.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hAne
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt m₀.isLt
    have hm₀_d := hA_dist m₀ hm₀
    have hm₀_v := hA_val m₀ hm₀
    have hcN_lt : c * N < (2 : ℝ) ^ (k + 1) * B := by
      have h1 := hsep m₀ n hm₀_d.1
      rw [abs_sub_comm (m₀ : ℝ) n] at h1
      have hd_pos : 0 < |(n : ℝ) - m₀| := abs_sub_fin_pos hm₀_d.1.symm
      have hmul : c * N ≤ |π m₀ - π n| * |(n : ℝ) - m₀| := (div_le_iff₀ hd_pos).mp h1
      calc c * N ≤ |π m₀ - π n| * |(n : ℝ) - m₀| := hmul
        _ ≤ B * |(n : ℝ) - m₀| := mul_le_mul_of_nonneg_right hm₀_v hd_pos.le
        _ < B * (2 : ℝ) ^ (k + 1) := mul_lt_mul_of_pos_left hm₀_d.2.2 hB
        _ = (2 : ℝ) ^ (k + 1) * B := by ring
    let Δ : ℝ := c * N / (2 * B)
    have hΔpos : 0 < Δ := by positivity
    have hΔlt : Δ < (2 : ℝ) ^ k := by
      dsimp only [Δ]
      rw [div_lt_iff₀ (by positivity)]
      calc c * N < (2 : ℝ) ^ (k + 1) * B := hcN_lt
        _ = (2 : ℝ) ^ k * (2 * B) := by rw [pow_succ]; ring
    let Apos := A.filter (fun m ↦ n < m)
    let Aneg := A.filter (fun m ↦ m < n)
    have hA_card : A.card = Apos.card + Aneg.card := by
      have hdisj : Disjoint Apos Aneg := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_filter] at hm1 hm2
        exact lt_asymm hm1.2 hm2.2
      have hunion : A = Apos ∪ Aneg := by
        ext m
        simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hm
          rcases lt_or_gt_of_ne (hA_dist m hm).1 with hlt | hlt
          · exact Or.inr ⟨hm, hlt⟩
          · exact Or.inl ⟨hm, hlt⟩
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      conv_lhs => rw [hunion, Finset.card_union_of_disjoint hdisj]
    let Spos : Finset ℕ := Apos.image (fun m ↦ m.val - n.val)
    let Sneg : Finset ℕ := Aneg.image (fun m ↦ n.val - m.val)
    have hSpos_card : Spos.card = Apos.card := by
      refine Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      exact Fin.ext (by omega)
    have hSneg_card : Sneg.card = Aneg.card := by
      refine Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      exact Fin.ext (by omega)
    have hSpos_le : (Spos.card : ℝ) ≤ 2 * (2 : ℝ) ^ k / Δ := by
      refine card_separated_nat_le hΔpos hΔlt ?_ ?_
      · intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hmA := (Finset.mem_filter.mp hm).1
        have hlt := (Finset.mem_filter.mp hm).2
        have hd := hA_dist m hmA
        rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt)), neg_sub] at hd
        have hcast : ((m.val - n.val : ℕ) : ℝ) = (m : ℝ) - n := Nat.cast_sub (le_of_lt hlt)
        have hlo : ((2 ^ k : ℕ) : ℝ) ≤ ((m.val - n.val : ℕ) : ℝ) := by
          push_cast; rw [hcast]; exact hd.2.1
        have hhi : ((m.val - n.val : ℕ) : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
          push_cast; rw [hcast]; exact hd.2.2
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      · intro x hx y hy hxy
        obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hy
        have h1lt := (Finset.mem_filter.mp hm₁).2
        have h2lt := (Finset.mem_filter.mp hm₂).2
        have hm12 : m₁ ≠ m₂ := fun h ↦ hxy (by rw [h])
        have hpi : |π m₁ - π m₂| ≤ 2 * B := by
          calc |π m₁ - π m₂| ≤ |π m₁ - π n| + |π n - π m₂| := abs_sub_le _ _ _
            _ = |π m₁ - π n| + |π m₂ - π n| := by rw [abs_sub_comm (π n) (π m₂)]
            _ ≤ B + B := add_le_add (hA_val m₁ (Finset.mem_filter.mp hm₁).1)
                (hA_val m₂ (Finset.mem_filter.mp hm₂).1)
            _ = 2 * B := by ring
        have hgap := (hsep m₁ m₂ hm12).trans hpi
        have hd_pos : 0 < |(m₁ : ℝ) - m₂| := abs_sub_fin_pos hm12
        have hsub_eq : |((m₁.val - n.val : ℕ) : ℝ) - ((m₂.val - n.val : ℕ) : ℝ)| =
            |(m₁ : ℝ) - m₂| := by
          rw [Nat.cast_sub (le_of_lt h1lt), Nat.cast_sub (le_of_lt h2lt)]
          ring_nf
        rw [hsub_eq]
        rw [div_le_iff₀ hd_pos] at hgap
        dsimp only [Δ]
        rw [div_le_iff₀ (by positivity)]
        linarith
    have hSneg_le : (Sneg.card : ℝ) ≤ 2 * (2 : ℝ) ^ k / Δ := by
      refine card_separated_nat_le hΔpos hΔlt ?_ ?_
      · intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hmA := (Finset.mem_filter.mp hm).1
        have hlt := (Finset.mem_filter.mp hm).2
        have hd := hA_dist m hmA
        rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt))] at hd
        have hcast : ((n.val - m.val : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub (le_of_lt hlt)
        have hlo : ((2 ^ k : ℕ) : ℝ) ≤ ((n.val - m.val : ℕ) : ℝ) := by
          push_cast; rw [hcast]; exact hd.2.1
        have hhi : ((n.val - m.val : ℕ) : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
          push_cast; rw [hcast]; exact hd.2.2
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      · intro x hx y hy hxy
        obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hy
        have h1lt := (Finset.mem_filter.mp hm₁).2
        have h2lt := (Finset.mem_filter.mp hm₂).2
        have hm12 : m₁ ≠ m₂ := fun h ↦ hxy (by rw [h])
        have hpi : |π m₁ - π m₂| ≤ 2 * B := by
          calc |π m₁ - π m₂| ≤ |π m₁ - π n| + |π n - π m₂| := abs_sub_le _ _ _
            _ = |π m₁ - π n| + |π m₂ - π n| := by rw [abs_sub_comm (π n) (π m₂)]
            _ ≤ B + B := add_le_add (hA_val m₁ (Finset.mem_filter.mp hm₁).1)
                (hA_val m₂ (Finset.mem_filter.mp hm₂).1)
            _ = 2 * B := by ring
        have hgap := (hsep m₁ m₂ hm12).trans hpi
        have hd_pos : 0 < |(m₁ : ℝ) - m₂| := abs_sub_fin_pos hm12
        have hsub_eq : |((n.val - m₁.val : ℕ) : ℝ) - ((n.val - m₂.val : ℕ) : ℝ)| =
            |(m₁ : ℝ) - m₂| := by
          rw [Nat.cast_sub (le_of_lt h1lt), Nat.cast_sub (le_of_lt h2lt),
            abs_sub_comm (m₁ : ℝ) m₂]
          ring_nf
        rw [hsub_eq]
        rw [div_le_iff₀ hd_pos] at hgap
        dsimp only [Δ]
        rw [div_le_iff₀ (by positivity)]
        linarith
    have hsum_cast : (A.card : ℝ) = (Spos.card : ℝ) + (Sneg.card : ℝ) := by
      have : A.card = Spos.card + Sneg.card := by rw [hA_card, hSpos_card, hSneg_card]
      exact_mod_cast this
    rw [hsum_cast]
    calc (Spos.card : ℝ) + (Sneg.card : ℝ) ≤ 2 * (2 : ℝ) ^ k / Δ + 2 * (2 : ℝ) ^ k / Δ :=
          add_le_add hSpos_le hSneg_le
      _ = 8 * (2 : ℝ) ^ k * B / (c * N) := by
          dsimp only [Δ]
          field_simp [hc.ne', hNpos.ne', hB.ne']
          ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma sum_range_two_pow (K : ℕ) :
    ∑ k ∈ Finset.range K, (2 : ℝ) ^ k = (2 : ℝ) ^ K - 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_range_inv_two_pow_lt (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 : ℝ) / (2 : ℝ) ^ r < 2 := by
  have h : ∑ r ∈ Finset.range R, (1 : ℝ) / (2 : ℝ) ^ r = 2 - 2 * (1 / (2 : ℝ) ^ R) := by
    induction R with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hpos : (0 : ℝ) < 2 * (1 / (2 : ℝ) ^ R) := by positivity
  linarith

private lemma exists_dyadic_band {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_two_pow_gt x
  have hex : ∃ k : ℕ, x < (2 : ℝ) ^ (k + 1) := ⟨k, hk.trans (pow_lt_pow_right₀ (by norm_num)
    (Nat.lt_succ_self k))⟩
  classical
  let k₀ := Nat.find hex
  refine ⟨k₀, ?_, Nat.find_spec hex⟩
  rcases hk₀ : k₀ with _ | k'
  · simpa using hx
  · exact le_of_not_gt (Nat.find_min hex (by omega))

private lemma exists_inv_dyadic_band {x B : ℝ} (hx : 0 < x) (hB : x ≤ 2 * B) :
    ∃ r : ℕ, B / (2 : ℝ) ^ r < x ∧ x ≤ 2 * B / (2 : ℝ) ^ r := by
  obtain ⟨r, hr⟩ := exists_two_pow_gt (B / x)
  have hex : ∃ r : ℕ, B / (2 : ℝ) ^ r < x := by
    refine ⟨r, ?_⟩
    rw [div_lt_iff₀ (pow_pos (by norm_num) r)]
    rw [div_lt_iff₀ hx] at hr
    linarith
  classical
  let r₀ := Nat.find hex
  refine ⟨r₀, Nat.find_spec hex, ?_⟩
  rcases hr₀ : r₀ with _ | r'
  · simpa using hB
  · have hnot : ¬ B / (2 : ℝ) ^ r' < x := Nat.find_min hex (by omega)
    have hle : x ≤ B / (2 : ℝ) ^ r' := le_of_not_gt hnot
    calc x ≤ B / (2 : ℝ) ^ r' := hle
      _ = 2 * B / (2 : ℝ) ^ (r' + 1) := by rw [pow_succ]; ring

private lemma dyadic_dist_partition {N : ℕ} (n : Fin N) (A : Finset (Fin N))
    (hAne : ∀ m ∈ A, m ≠ n) :
    let An : ℕ → Finset (Fin N) := fun k ↦
      A.filter (fun m ↦ (2 : ℝ) ^ k ≤ |(n : ℝ) - m| ∧ |(n : ℝ) - m| < (2 : ℝ) ^ (k + 1))
    A = (Finset.range N).biUnion An ∧
      ((Finset.range N) : Set ℕ).PairwiseDisjoint An := by
  classical
  intro An
  refine ⟨?_, ?_⟩
  · ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, An, Finset.mem_filter]
    constructor
    · intro hm
      obtain ⟨k, hk1, hk2⟩ := exists_dyadic_band (one_le_abs_sub_fin (hAne m hm).symm)
      have hk_lt : k < N := by
        have h1 : (2 : ℝ) ^ k < N := hk1.trans_lt (abs_sub_fin_lt n m)
        have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
        exact_mod_cast h2.trans h1
      exact ⟨k, hk_lt, hm, hk1, hk2⟩
    · rintro ⟨_, _, hm, _⟩
      exact hm
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
      linarith [hm₁.2.2, hm₂.2.1]
    · have : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hlt
      linarith [hm₂.2.2, hm₁.2.1]

/-- Quasi-permutation construction from reciprocal distance separation: if `f : ℕ → [0, 1]`
satisfies `|f n - f m| ≥ c / |n - m|` for `1 ≤ n ≠ m`, then `π_N i := N * f (i.val + 1)` is
separated by at least `c` and satisfies uniform dyadic harmonic sum bounds `64 / c`. -/
theorem quasiPerm_of_inv_dist_gap {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf01 : ∀ n : ℕ, 0 ≤ f n ∧ f n ≤ 1)
    (hgap : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≠ m → c / |(n : ℝ) - m| ≤ |f n - f m|)
    (N : ℕ) :
    let π : Fin N → ℝ := fun i ↦ (N : ℝ) * f (i.val + 1)
    (∀ i j : Fin N, i ≠ j → c ≤ |π i - π j|) ∧
    (∀ n : Fin N, ∑ m ∈ dyadicSlopeSet π 0 n, 1 / |(n : ℝ) - m| ≤ 64 / c) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ n : Fin N,
      ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| ≤ 64 / c) := by
  classical
  intro π
  have hsep : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → c * N / |(m₁ : ℝ) - m₂| ≤ |π m₁ - π m₂| := by
    intro m₁ m₂ hm
    have hne : m₁.val + 1 ≠ m₂.val + 1 := fun h ↦ hm (Fin.ext (by omega))
    have hcast : |((m₁.val + 1 : ℕ) : ℝ) - ((m₂.val + 1 : ℕ) : ℝ)| = |(m₁ : ℝ) - m₂| := by
      push_cast; ring_nf
    have hg := hgap (m₁.val + 1) (m₂.val + 1) (Nat.succ_pos _) (Nat.succ_pos _) hne
    rw [hcast] at hg
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc c * N / |(m₁ : ℝ) - m₂| = N * (c / |(m₁ : ℝ) - m₂|) := by ring
      _ ≤ N * |f (m₁.val + 1) - f (m₂.val + 1)| := mul_le_mul_of_nonneg_left hg hN0
      _ = |N * (f (m₁.val + 1) - f (m₂.val + 1))| := by
          rw [abs_mul, abs_of_nonneg hN0]
      _ = |π m₁ - π m₂| := by dsimp only [π]; ring_nf
  have hqperm : ∀ i j : Fin N, i ≠ j → c ≤ |π i - π j| := by
    intro i j hij
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
    have hd_pos : 0 < |(i : ℝ) - j| := abs_sub_fin_pos hij
    have hd_lt : |(i : ℝ) - j| < N := abs_sub_fin_lt i j
    have h1 : c ≤ c * N / |(i : ℝ) - j| := by
      rw [le_div_iff₀ hd_pos]
      exact mul_le_mul_of_nonneg_left hd_lt.le hc.le
    exact h1.trans (hsep i j hij)
  have hpi_bound : ∀ m₁ m₂ : Fin N, |π m₁ - π m₂| ≤ N := by
    intro m₁ m₂
    have h1 := hf01 (m₁.val + 1)
    have h2 := hf01 (m₂.val + 1)
    have hdiff : |f (m₁.val + 1) - f (m₂.val + 1)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc |π m₁ - π m₂| = (N : ℝ) * |f (m₁.val + 1) - f (m₂.val + 1)| := by
          dsimp only [π]; rw [← mul_sub, abs_mul, abs_of_nonneg hN0]
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiff hN0
      _ = N := mul_one _
  refine ⟨hqperm, ?_, ?_⟩
  · intro n
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt n.isLt
    let A₀ := dyadicSlopeSet π 0 n
    let An : ℕ → Finset (Fin N) := fun k ↦
      A₀.filter (fun m ↦ (2 : ℝ) ^ k ≤ |(n : ℝ) - m| ∧ |(n : ℝ) - m| < (2 : ℝ) ^ (k + 1))
    obtain ⟨hpart_k, hdisj_k⟩ := dyadic_dist_partition n A₀ (fun m hm ↦
      (mem_dyadicSlopeSet_zero.mp hm).1)
    have hAn_sum : ∀ k ∈ Finset.range N,
        ∑ m ∈ An k, 1 / |(n : ℝ) - m| ≤
          if (2 : ℝ) ^ k < N then 32 * (2 : ℝ) ^ k / (c * N) else 0 := by
      intro k _
      by_cases hkN : (2 : ℝ) ^ k < N
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkN))]
        let R : ℕ := Nat.ceil (4 * (2 : ℝ) ^ (2 * k) / (c * N)) + 1
        let Bkr : ℕ → Finset (Fin N) := fun r ↦
          (An k).filter (fun m ↦
            (2 : ℝ) ^ k / (2 : ℝ) ^ r < |π m - π n| ∧
              |π m - π n| ≤ 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ r)
        have hpart_r : An k = (Finset.range R).biUnion Bkr := by
          ext m
          simp only [Finset.mem_biUnion, Finset.mem_range, Bkr, Finset.mem_filter]
          constructor
          · intro hm
            have hmA := (Finset.mem_filter.mp hm).1
            have hmd := (Finset.mem_filter.mp hm).2
            have hmn := (mem_dyadicSlopeSet_zero.mp hmA).1
            have hpi_pos : 0 < |π m - π n| := by
              have h1 := hsep m n hmn
              have : 0 < c * N / |(m : ℝ) - n| := div_pos (mul_pos hc hNpos)
                (abs_sub_fin_pos hmn)
              exact lt_of_lt_of_le this h1
            have hpi_le : |π m - π n| ≤ 2 * (2 : ℝ) ^ k := by
              have hslope := (mem_dyadicSlopeSet_zero.mp hmA).2
              rw [abs_sub_comm (π n) (π m)] at hslope
              have hd_pos : 0 < |(n : ℝ) - m| := abs_sub_fin_pos hmn.symm
              rw [div_le_one hd_pos] at hslope
              have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
              linarith [hmd.2]
            obtain ⟨r, hr1, hr2⟩ := exists_inv_dyadic_band hpi_pos hpi_le
            have hr_lt : r < R := by
              have h1 : c * N / (2 : ℝ) ^ (k + 1) < |π m - π n| := by
                have hgap_m := hsep m n hmn
                rw [abs_sub_comm (m : ℝ) n] at hgap_m
                have hc_div : c * N / (2 : ℝ) ^ (k + 1) < c * N / |(n : ℝ) - m| :=
                  div_lt_div_of_pos_left (mul_pos hc hNpos) (abs_sub_fin_pos hmn.symm) hmd.2
                exact hc_div.trans_le hgap_m
              have h2 : c * N / (2 : ℝ) ^ (k + 1) < 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ r :=
                h1.trans_le hr2
              have hpow_r : (2 : ℝ) ^ r < 4 * (2 : ℝ) ^ (2 * k) / (c * N) := by
                rw [lt_div_iff₀ (by positivity)]
                rw [div_lt_div_iff₀ (pow_pos (by norm_num) (k + 1))
                  (pow_pos (by norm_num) r)] at h2
                calc (2 : ℝ) ^ r * (c * N) = c * N * (2 : ℝ) ^ r := by ring
                  _ < 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) := h2
                  _ = 4 * (2 : ℝ) ^ (2 * k) := by rw [two_mul, pow_add, pow_succ]; ring
              have hr_pow : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self
              have hceil : 4 * (2 : ℝ) ^ (2 * k) / (c * N) ≤ (R : ℝ) - 1 := by
                dsimp only [R]; push_cast
                linarith [Nat.le_ceil (4 * (2 : ℝ) ^ (2 * k) / (c * N))]
              have hr_real : (r : ℝ) < (R : ℝ) - 1 := hr_pow.trans (hpow_r.trans_le hceil)
              exact_mod_cast (by linarith : (r : ℝ) < R)
            exact ⟨r, hr_lt, hm, hr1, hr2⟩
          · rintro ⟨_, _, hm, _⟩
            exact hm
        have hdisj_r : ((Finset.range R) : Set ℕ).PairwiseDisjoint Bkr := by
          intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro m hm₁ hm₂
          rw [Finset.mem_filter] at hm₁ hm₂
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hle : 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ r₂ ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ r₁ := by
              have hpow : (2 : ℝ) ^ (r₁ + 1) ≤ (2 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hlt
              rw [pow_succ] at hpow
              rw [div_le_div_iff₀ (pow_pos (by norm_num) r₂) (pow_pos (by norm_num) r₁)]
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
            linarith [hm₁.2.1, hm₂.2.2]
          · have hle : 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ r₁ ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ r₂ := by
              have hpow : (2 : ℝ) ^ (r₂ + 1) ≤ (2 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hlt
              rw [pow_succ] at hpow
              rw [div_le_div_iff₀ (pow_pos (by norm_num) r₁) (pow_pos (by norm_num) r₂)]
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
            linarith [hm₂.2.1, hm₁.2.2]
        have hBkr_sum : ∀ r ∈ Finset.range R,
            ∑ m ∈ Bkr r, 1 / |(n : ℝ) - m| ≤
              (16 * (2 : ℝ) ^ k / (c * N)) * (1 / (2 : ℝ) ^ r) := by
          intro r _
          have hcard_r := dyadic_shell_card_le hc hsep
            (B := 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ r) (by positivity) (Bkr r)
            (fun m hm ↦ by
              have hmAn := (Finset.mem_filter.mp hm).1
              have hmn := (mem_dyadicSlopeSet_zero.mp (Finset.mem_filter.mp hmAn).1).1
              exact ⟨hmn, (Finset.mem_filter.mp hmAn).2⟩)
            (fun m hm ↦ (Finset.mem_filter.mp hm).2.2)
          have hterm : ∀ m ∈ Bkr r, 1 / |(n : ℝ) - m| ≤ 1 / (2 : ℝ) ^ k := fun m hm ↦
            one_div_le_one_div_of_le (by positivity)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1
          calc ∑ m ∈ Bkr r, 1 / |(n : ℝ) - m|
              ≤ ∑ _m ∈ Bkr r, 1 / (2 : ℝ) ^ k := Finset.sum_le_sum hterm
            _ = ((Bkr r).card : ℝ) * (1 / (2 : ℝ) ^ k) := by simp
            _ ≤ (8 * (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ k / (2 : ℝ) ^ r) / (c * N)) *
                (1 / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hcard_r (by positivity)
            _ = (16 * (2 : ℝ) ^ k / (c * N)) * (1 / (2 : ℝ) ^ r) := by
              have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
              have h2r : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
              field_simp [h2k, h2r, hc.ne', hNpos.ne']
              ring
        calc ∑ m ∈ An k, 1 / |(n : ℝ) - m|
            = ∑ r ∈ Finset.range R, ∑ m ∈ Bkr r, 1 / |(n : ℝ) - m| := by
              conv_lhs => rw [hpart_r, Finset.sum_biUnion (fun i hi j hj hij ↦ hdisj_r hi hj hij)]
          _ ≤ ∑ r ∈ Finset.range R, (16 * (2 : ℝ) ^ k / (c * N)) * (1 / (2 : ℝ) ^ r) :=
              Finset.sum_le_sum hBkr_sum
          _ = (16 * (2 : ℝ) ^ k / (c * N)) * ∑ r ∈ Finset.range R, (1 / (2 : ℝ) ^ r) := by
              rw [Finset.mul_sum]
          _ ≤ (16 * (2 : ℝ) ^ k / (c * N)) * 2 :=
              mul_le_mul_of_nonneg_left (sum_range_inv_two_pow_lt R).le (by positivity)
          _ = 32 * (2 : ℝ) ^ k / (c * N) := by ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkN h))]
        have hemp : An k = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          exact hkN ((Finset.mem_filter.mp hm).2.1.trans_lt (abs_sub_fin_lt n m))
        simp [hemp]
    have hsum_A₀ :
        ∑ m ∈ A₀, 1 / |(n : ℝ) - m| ≤
          ∑ k ∈ Finset.range N, if (2 : ℝ) ^ k < N then 32 * (2 : ℝ) ^ k / (c * N) else 0 := by
      conv_lhs => rw [hpart_k, Finset.sum_biUnion (fun i hi j hj hij ↦ hdisj_k hi hj hij)]
      exact Finset.sum_le_sum hAn_sum
    rcases Nat.eq_zero_or_pos (N - 1) with hN1 | hN2
    · have hN_eq1 : N = 1 := by have := n.isLt; omega
      have hemp : A₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        exact (mem_dyadicSlopeSet_zero.mp hm).1 (Fin.ext (by omega))
      simp only [A₀] at hemp
      rw [hemp, Finset.sum_empty]
      positivity
    · obtain ⟨M, hM⟩ := exists_two_pow_gt (N : ℝ)
      have hex : ∃ k : ℕ, (N : ℝ) ≤ (2 : ℝ) ^ k := ⟨M, hM.le⟩
      let K0 := Nat.find hex
      have hK0_spec : (N : ℝ) ≤ (2 : ℝ) ^ K0 := Nat.find_spec hex
      have hK0_pos : 1 ≤ K0 := by
        by_contra h0
        have hK0_0 : K0 = 0 := by omega
        rw [hK0_0, pow_zero] at hK0_spec
        have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
        linarith
      have hK0_lt : (2 : ℝ) ^ (K0 - 1) < N :=
        lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hK0_pos zero_lt_one))
      have hsum_K0 :
          (∑ k ∈ Finset.range N, if (2 : ℝ) ^ k < N then 32 * (2 : ℝ) ^ k / (c * N) else 0) ≤
            (32 / (c * N)) * ∑ k ∈ Finset.range K0, (2 : ℝ) ^ k := by
        have hsub : (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k < N) ⊆ Finset.range K0 := by
          intro k hk
          rw [Finset.mem_filter] at hk
          rw [Finset.mem_range]
          by_contra hge
          have h2 : (2 : ℝ) ^ K0 ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_lt hge)
          linarith [hk.2]
        rw [← Finset.sum_filter, Finset.mul_sum]
        calc ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k < N), 32 * (2 : ℝ) ^ k / (c * N)
            = ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k < N),
                (32 / (c * N)) * (2 : ℝ) ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ ∑ k ∈ Finset.range K0, (32 / (c * N)) * (2 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hgeo : ∑ k ∈ Finset.range K0, (2 : ℝ) ^ k < 2 * N := by
        rw [sum_range_two_pow]
        have hpow : (2 : ℝ) ^ K0 = 2 * (2 : ℝ) ^ (K0 - 1) := by
          have : K0 = (K0 - 1) + 1 := (Nat.sub_add_cancel hK0_pos).symm
          conv_lhs => rw [this, pow_succ]
          ring
        linarith
      calc ∑ m ∈ A₀, 1 / |(n : ℝ) - m|
          ≤ (32 / (c * N)) * ∑ k ∈ Finset.range K0, (2 : ℝ) ^ k := hsum_A₀.trans hsum_K0
        _ ≤ (32 / (c * N)) * (2 * N) := mul_le_mul_of_nonneg_left hgeo.le (by positivity)
        _ = 64 / c := by field_simp [hNpos.ne', hc.ne']; ring
  · intro j hj n
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt n.isLt
    let Aj := dyadicSlopeSet π j n
    let An : ℕ → Finset (Fin N) := fun k ↦
      Aj.filter (fun m ↦ (2 : ℝ) ^ k ≤ |(n : ℝ) - m| ∧ |(n : ℝ) - m| < (2 : ℝ) ^ (k + 1))
    obtain ⟨hpart_k, hdisj_k⟩ := dyadic_dist_partition n Aj (fun m hm ↦
      ((mem_dyadicSlopeSet_of_pos hj).mp hm).1)
    have hAn_sum : ∀ k ∈ Finset.range N,
        ∑ m ∈ An k, 1 / |(n : ℝ) - m| ≤
          if (2 : ℝ) ^ (j + k) < 2 * N then 16 * (2 : ℝ) ^ (j + k) / (c * N) else 0 := by
      intro k _
      by_cases hkN : (2 : ℝ) ^ (j + k) < 2 * N
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkN))]
        have hval : ∀ m ∈ An k, |π m - π n| ≤ (2 : ℝ) ^ (j + k + 1) := by
          intro m hm
          have hmAj := (Finset.mem_filter.mp hm).1
          have hmd := (Finset.mem_filter.mp hm).2
          have hm_mem := (mem_dyadicSlopeSet_of_pos hj).mp hmAj
          have hd_pos : 0 < |(n : ℝ) - m| := abs_sub_fin_pos hm_mem.1.symm
          rw [abs_sub_comm (π m) (π n)]
          calc |π n - π m| ≤ (2 : ℝ) ^ j * |(n : ℝ) - m| :=
                (div_le_iff₀ hd_pos).mp hm_mem.2.2
            _ ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (k + 1) :=
                mul_le_mul_of_nonneg_left hmd.2.le (by positivity)
            _ = (2 : ℝ) ^ (j + k + 1) := by rw [← pow_add]; ring_nf
        have hcard_k := dyadic_shell_card_le hc hsep
          (B := (2 : ℝ) ^ (j + k + 1)) (by positivity) (An k)
          (fun m hm ↦ ⟨((mem_dyadicSlopeSet_of_pos hj).mp (Finset.mem_filter.mp hm).1).1,
            (Finset.mem_filter.mp hm).2⟩) hval
        have hterm : ∀ m ∈ An k, 1 / |(n : ℝ) - m| ≤ 1 / (2 : ℝ) ^ k := fun m hm ↦
          one_div_le_one_div_of_le (by positivity) (Finset.mem_filter.mp hm).2.1
        calc ∑ m ∈ An k, 1 / |(n : ℝ) - m|
            ≤ ∑ _m ∈ An k, 1 / (2 : ℝ) ^ k := Finset.sum_le_sum hterm
          _ = ((An k).card : ℝ) * (1 / (2 : ℝ) ^ k) := by simp
          _ ≤ (8 * (2 : ℝ) ^ k * (2 : ℝ) ^ (j + k + 1) / (c * N)) * (1 / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hcard_k (by positivity)
          _ = 16 * (2 : ℝ) ^ (j + k) / (c * N) := by
              have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
              rw [pow_succ (2 : ℝ) (j + k)]
              field_simp [h2k, hc.ne', hNpos.ne']
              ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkN h))]
        have hemp : An k = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          have hmAj := (Finset.mem_filter.mp hm).1
          have hmd := (Finset.mem_filter.mp hm).2
          have hm_mem := (mem_dyadicSlopeSet_of_pos hj).mp hmAj
          have hd_pos : 0 < |(n : ℝ) - m| := abs_sub_fin_pos hm_mem.1.symm
          have hgt : (2 : ℝ) ^ (j - 1) * |(n : ℝ) - m| < |π n - π m| :=
            (lt_div_iff₀ hd_pos).mp hm_mem.2.1
          have hpow_lt : (2 : ℝ) ^ (j - 1 + k) < |π n - π m| := by
            have h1 : (2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (j - 1) * |(n : ℝ) - m| :=
              mul_le_mul_of_nonneg_left hmd.1 (by positivity)
            rw [pow_add]
            exact h1.trans_lt hgt
          have hpiN : |π n - π m| ≤ N := hpi_bound n m
          have h2N : (2 : ℝ) ^ (j + k) < 2 * N := by
            have hj_eq : j + k = (j - 1 + k) + 1 := by omega
            rw [hj_eq, pow_succ']
            linarith
          exact hkN h2N
        simp [hemp]
    have hsum_Aj :
        ∑ m ∈ Aj, 1 / |(n : ℝ) - m| ≤
          ∑ k ∈ Finset.range N,
            if (2 : ℝ) ^ (j + k) < 2 * N then 16 * (2 : ℝ) ^ (j + k) / (c * N) else 0 := by
      conv_lhs => rw [hpart_k, Finset.sum_biUnion (fun i hi j hj hij ↦ hdisj_k hi hj hij)]
      exact Finset.sum_le_sum hAn_sum
    by_cases h0 : (2 : ℝ) ^ j < 2 * N
    · obtain ⟨M, hM⟩ := exists_two_pow_gt (2 * (N : ℝ))
      have hex : ∃ k : ℕ, 2 * (N : ℝ) ≤ (2 : ℝ) ^ (j + k) :=
        ⟨M, hM.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left M j))⟩
      let K0 := Nat.find hex
      have hK0_spec : 2 * (N : ℝ) ≤ (2 : ℝ) ^ (j + K0) := Nat.find_spec hex
      have hK0_pos : 1 ≤ K0 := by
        by_contra hle
        have hK0_0 : K0 = 0 := by omega
        rw [hK0_0, add_zero] at hK0_spec
        linarith
      have hK0_lt : (2 : ℝ) ^ (j + (K0 - 1)) < 2 * N :=
        lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hK0_pos zero_lt_one))
      have hsum_K0 :
          (∑ k ∈ Finset.range N,
            if (2 : ℝ) ^ (j + k) < 2 * N then 16 * (2 : ℝ) ^ (j + k) / (c * N) else 0) ≤
            (16 * (2 : ℝ) ^ j / (c * N)) * ∑ k ∈ Finset.range K0, (2 : ℝ) ^ k := by
        have hsub : (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ (j + k) < 2 * N) ⊆
            Finset.range K0 := by
          intro k hk
          rw [Finset.mem_filter] at hk
          rw [Finset.mem_range]
          by_contra hge
          have h2 : (2 : ℝ) ^ (j + K0) ≤ (2 : ℝ) ^ (j + k) :=
            pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left (Nat.le_of_not_lt hge) j)
          linarith [hk.2]
        rw [← Finset.sum_filter, Finset.mul_sum]
        calc ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ (j + k) < 2 * N),
              16 * (2 : ℝ) ^ (j + k) / (c * N)
            = ∑ k ∈ (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ (j + k) < 2 * N),
                (16 * (2 : ℝ) ^ j / (c * N)) * (2 : ℝ) ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [pow_add]
              ring
          _ ≤ ∑ k ∈ Finset.range K0, (16 * (2 : ℝ) ^ j / (c * N)) * (2 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hgeo : (2 : ℝ) ^ j * ∑ k ∈ Finset.range K0, (2 : ℝ) ^ k < 4 * N := by
        rw [sum_range_two_pow]
        have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ K0 = 2 * (2 : ℝ) ^ (j + (K0 - 1)) := by
          have : K0 = (K0 - 1) + 1 := (Nat.sub_add_cancel hK0_pos).symm
          conv_lhs => rw [this, ← pow_add, show j + (K0 - 1 + 1) = (j + (K0 - 1)) + 1 by omega,
            pow_succ']
        have hposj : 0 < (2 : ℝ) ^ j := by positivity
        nlinarith
      calc ∑ m ∈ Aj, 1 / |(n : ℝ) - m|
          ≤ (16 * (2 : ℝ) ^ j / (c * N)) * ∑ k ∈ Finset.range K0, (2 : ℝ) ^ k :=
            hsum_Aj.trans hsum_K0
        _ = (16 / (c * N)) * ((2 : ℝ) ^ j * ∑ k ∈ Finset.range K0, (2 : ℝ) ^ k) := by ring
        _ ≤ (16 / (c * N)) * (4 * N) := mul_le_mul_of_nonneg_left hgeo.le (by positivity)
        _ = 64 / c := by field_simp [hNpos.ne', hc.ne']; ring
    · have hzero : ∀ k ∈ Finset.range N,
          (if (2 : ℝ) ^ (j + k) < 2 * N then 16 * (2 : ℝ) ^ (j + k) / (c * N) else 0) = 0 := by
        intro k _
        have hge : 2 * (N : ℝ) ≤ (2 : ℝ) ^ (j + k) :=
          (not_lt.mp h0).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j k))
        exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le_of_gt h) hge)
      calc ∑ m ∈ Aj, 1 / |(n : ℝ) - m|
          ≤ ∑ k ∈ Finset.range N,
            if (2 : ℝ) ^ (j + k) < 2 * N then 16 * (2 : ℝ) ^ (j + k) / (c * N) else 0 := hsum_Aj
        _ = 0 := Finset.sum_eq_zero hzero
        _ ≤ 64 / c := by positivity

/-! ### Section 4 examples: badly approximable numbers, Dirichlet collinearity, bit reversal -/

/-- For any badly approximable `θ : ℝ`, `f n = Int.fract (n * θ)` satisfies the reciprocal
separation condition `|f n - f m| ≥ c / |n - m|`. -/
theorem fract_mul_badlyApproximable_gap {θ : ℝ} (hθ : TauCeti.BadlyApproximable θ) :
    ∃ c > (0 : ℝ), ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≠ m →
      c / |(n : ℝ) - m| ≤ |Int.fract ((n : ℝ) * θ) - Int.fract ((m : ℝ) * θ)| := by
  obtain ⟨c, hc, hbad⟩ := TauCeti.badlyApproximable_iff.mp hθ
  refine ⟨c, hc, fun n m _ _ hnm ↦ ?_⟩
  have haux : ∀ a b : ℕ, b < a →
      c / |(a : ℝ) - b| ≤ |Int.fract ((a : ℝ) * θ) - Int.fract ((b : ℝ) * θ)| := by
    intro a b hba
    let q : ℕ := a - b
    have hq_pos : 0 < q := Nat.sub_pos_of_lt hba
    have hq_cast : (q : ℝ) = (a : ℝ) - b := Nat.cast_sub hba.le
    have habs : |(a : ℝ) - b| = q := by
      rw [← hq_cast, abs_of_pos (by exact_mod_cast hq_pos)]
    let k : ℤ := ⌊(a : ℝ) * θ⌋ - ⌊(b : ℝ) * θ⌋
    have hdiff : Int.fract ((a : ℝ) * θ) - Int.fract ((b : ℝ) * θ) = (q : ℝ) * θ - k := by
      simp only [Int.fract, k, hq_cast]
      push_cast
      ring
    have hround : |(q : ℝ) * θ - round ((q : ℝ) * θ)| ≤ |(q : ℝ) * θ - k| := round_le _ k
    have hq_bad := hbad q hq_pos
    rw [habs, div_le_iff₀ (by exact_mod_cast hq_pos), hdiff, mul_comm]
    exact hq_bad.trans (mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg q))
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · rw [abs_sub_comm (n : ℝ) m, abs_sub_comm (Int.fract _) (Int.fract _)]
    exact haux m n hlt
  · exact haux n m hgt

/-- Corollary for quadratic irrationals: `f n = Int.fract (n * θ)` satisfies the reciprocal
separation condition. -/
theorem fract_mul_quadraticIrrational_gap {θ : ℝ} (hθ : Real.IsQuadraticIrrational θ) :
    ∃ c > (0 : ℝ), ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≠ m →
      c / |(n : ℝ) - m| ≤ |Int.fract ((n : ℝ) * θ) - Int.fract ((m : ℝ) * θ)| :=
  fract_mul_badlyApproximable_gap hθ.badlyApproximable

/-- Collinearity lower bound for `π_N(n) = N * Int.fract (n * θ)`: for every irrational `θ` and
every `N ≥ 1`, Dirichlet's theorem produces `⌊√N⌋` collinear points in `lineTube`. -/
theorem irrational_fract_lineTube_ge_sqrt {θ : ℝ} (hθ : Irrational θ) {C₀ : ℝ} (hC₀ : 0 < C₀)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ α β : ℝ,
      (Nat.floor (Real.sqrt N) : ℝ) ≤
        ((lineTube N (fun i ↦ (N : ℝ) * Int.fract (((i.val + 1 : ℕ) : ℝ) * θ)) C₀ α β).card :
          ℝ) := by
  let M : ℕ := Nat.floor (Real.sqrt N)
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hMpos : 0 < M := Nat.floor_pos.mpr hsqrt1
  have hM_le : (M : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  have hMsq : M * M ≤ N := by
    have hsq : (M : ℝ) * M ≤ N := by
      calc (M : ℝ) * M ≤ Real.sqrt N * Real.sqrt N :=
            mul_self_le_mul_self (Nat.cast_nonneg M) hM_le
        _ = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    exact_mod_cast hsq
  obtain ⟨r, hr_bound, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hMpos
  let q : ℕ := r.den
  let a : ℤ := r.num
  have hqpos : 0 < q := r.den_pos
  have hqM : q ≤ M := hr_den
  have hq_real : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hrat : (r : ℝ) = (a : ℝ) / q := Rat.cast_def r
  have hq_err : |(q : ℝ) * θ - a| ≤ 1 / ((M : ℝ) + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hr_bound hq_real.le
    rw [← abs_of_pos hq_real, ← abs_mul, abs_of_pos hq_real] at hmul
    have hlhs : (q : ℝ) * (θ - r) = (q : ℝ) * θ - a := by
      rw [hrat]; field_simp [hq_real.ne']
    have hrhs : (q : ℝ) * (1 / (((M : ℝ) + 1) * q)) = 1 / ((M : ℝ) + 1) := by
      field_simp [hq_real.ne']
    rwa [hlhs, hrhs] at hmul
  have hne0 : (q : ℝ) * θ - a ≠ 0 := by
    intro heq
    have hθ_rat : θ = ((a / (q : ℤ) : ℚ) : ℝ) := by
      push_cast
      linarith [eq_div_of_mul_eq hq_real.ne' (by linarith : θ * q = a)]
    exact hθ ⟨a / (q : ℤ), hθ_rat.symm⟩
  let α : ℝ := (N : ℝ) * ((q : ℝ) * θ - a) / q
  let π : Fin N → ℝ := fun i ↦ (N : ℝ) * Int.fract (((i.val + 1 : ℕ) : ℝ) * θ)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hApos : 0 < max |α| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrhs_nn : 0 ≤ C₀ * max |α| 1 / N := by positivity
  let idxOf : Fin M → Fin N := fun l ↦ ⟨(l.val + 1) * q - 1, by
    have hl1 : l.val + 1 ≤ M := l.isLt
    have hprod : (l.val + 1) * q ≤ N := (Nat.mul_le_mul hl1 hqM).trans hMsq
    have hpos : 1 ≤ (l.val + 1) * q := Nat.mul_pos (Nat.succ_pos _) hqpos
    omega⟩
  have hidx_inj : Function.Injective idxOf := by
    intro l₁ l₂ heq
    have h1 : 1 ≤ (l₁.val + 1) * q := Nat.mul_pos (Nat.succ_pos _) hqpos
    have h2 : 1 ≤ (l₂.val + 1) * q := Nat.mul_pos (Nat.succ_pos _) hqpos
    have hval := congrArg Fin.val heq
    dsimp only [idxOf] at hval
    have hmul : (l₁.val + 1) * q = (l₂.val + 1) * q := by omega
    exact Fin.ext (by nlinarith [hqpos])
  have hidx_val : ∀ l : Fin M, (idxOf l).val + 1 = (l.val + 1) * q := by
    intro l
    have hpos : 1 ≤ (l.val + 1) * q := Nat.mul_pos (Nat.succ_pos _) hqpos
    dsimp only [idxOf]
    omega
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · refine ⟨α, -1, ?_⟩
    have hsub : (Finset.univ : Finset (Fin M)).image idxOf ⊆ lineTube N π C₀ α (-1) := by
      intro i hi
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
      rw [mem_lineTube]
      let δ : ℝ := (a : ℝ) - (q : ℝ) * θ
      have hδ_pos : 0 < δ := sub_pos.mpr (by linarith)
      have hδ_le : δ ≤ 1 / ((M : ℝ) + 1) := by
        dsimp only [δ]
        exact (le_abs_self _).trans (by simpa [abs_sub_comm] using hq_err)
      have hl_le : ((l.val + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast l.isLt
      have hlδ_pos : 0 < ((l.val + 1 : ℕ) : ℝ) * δ :=
        mul_pos (by exact_mod_cast Nat.succ_pos l.val) hδ_pos
      have hlδ_lt : ((l.val + 1 : ℕ) : ℝ) * δ < 1 := by
        calc ((l.val + 1 : ℕ) : ℝ) * δ ≤ (M : ℝ) * (1 / ((M : ℝ) + 1)) :=
              mul_le_mul hl_le hδ_le hδ_pos.le (Nat.cast_nonneg M)
          _ = (M : ℝ) / ((M : ℝ) + 1) := by ring
          _ < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      have hl_cast : ((l.val + 1 : ℕ) : ℝ) = (l.val : ℝ) + 1 := by push_cast; rfl
      have hlδ_pos' : 0 < ((l.val : ℝ) + 1) * δ := by rwa [← hl_cast]
      have hlδ_lt' : ((l.val : ℝ) + 1) * δ < 1 := by rwa [← hl_cast]
      have harg : (((idxOf l).val + 1 : ℕ) : ℝ) * θ =
          ((l.val + 1 : ℕ) : ℝ) * (a : ℝ) - ((l.val + 1 : ℕ) : ℝ) * δ := by
        rw [hidx_val l, Nat.cast_mul]; dsimp only [δ]; ring
      have ha_eq : ((l.val + 1 : ℕ) : ℝ) * (a : ℝ) =
          ((((l.val + 1 : ℕ) : ℤ) * a : ℤ) : ℝ) := by rw [Int.cast_mul, Int.cast_natCast]
      have hfl : ⌊(((idxOf l).val + 1 : ℕ) : ℝ) * θ⌋ = ((l.val + 1 : ℕ) : ℤ) * a - 1 := by
        rw [harg, ha_eq, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfr : Int.fract ((((idxOf l).val + 1 : ℕ) : ℝ) * θ) =
          1 + ((l.val + 1 : ℕ) : ℝ) * ((q : ℝ) * θ - a) := by
        rw [Int.fract, hfl, harg]
        push_cast
        dsimp only [δ]
        ring
      have hzero : α * (((idxOf l : ℝ) + 1) / N) - π (idxOf l) / N - (-1) = 0 := by
        have hcast : (idxOf l : ℝ) + 1 = ((l.val + 1 : ℕ) : ℝ) * q := by
          calc (idxOf l : ℝ) + 1
              = (((idxOf l).val + 1 : ℕ) : ℝ) := by push_cast; rfl
            _ = (((l.val + 1) * q : ℕ) : ℝ) := congrArg Nat.cast (hidx_val l)
            _ = ((l.val + 1 : ℕ) : ℝ) * q := Nat.cast_mul _ _
        dsimp only [π, α]
        rw [hfr, hcast]
        field_simp [hNpos.ne', hq_real.ne']
        ring
      rw [hzero, abs_zero]
      exact hrhs_nn
    have hcard : M ≤ (lineTube N π C₀ α (-1)).card := by
      calc M = (Finset.univ : Finset (Fin M)).card := by simp
        _ = ((Finset.univ : Finset (Fin M)).image idxOf).card :=
            (Finset.card_image_of_injective _ hidx_inj).symm
        _ ≤ (lineTube N π C₀ α (-1)).card := Finset.card_le_card hsub
    exact_mod_cast hcard
  · refine ⟨α, 0, ?_⟩
    have hsub : (Finset.univ : Finset (Fin M)).image idxOf ⊆ lineTube N π C₀ α 0 := by
      intro i hi
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
      rw [mem_lineTube]
      let δ : ℝ := (q : ℝ) * θ - a
      have hδ_pos : 0 < δ := hpos
      have hδ_le : δ ≤ 1 / ((M : ℝ) + 1) := by
        dsimp only [δ]
        rwa [abs_of_pos hδ_pos] at hq_err
      have hl_le : ((l.val + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast l.isLt
      have hlδ_pos : 0 ≤ ((l.val + 1 : ℕ) : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
      have hlδ_lt : ((l.val + 1 : ℕ) : ℝ) * δ < 1 := by
        calc ((l.val + 1 : ℕ) : ℝ) * δ ≤ (M : ℝ) * (1 / ((M : ℝ) + 1)) :=
              mul_le_mul hl_le hδ_le hδ_pos.le (Nat.cast_nonneg M)
          _ = (M : ℝ) / ((M : ℝ) + 1) := by ring
          _ < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      have hl_cast : ((l.val + 1 : ℕ) : ℝ) = (l.val : ℝ) + 1 := by push_cast; rfl
      have hlδ_pos' : 0 ≤ ((l.val : ℝ) + 1) * δ := by rwa [← hl_cast]
      have hlδ_lt' : ((l.val : ℝ) + 1) * δ < 1 := by rwa [← hl_cast]
      have harg : (((idxOf l).val + 1 : ℕ) : ℝ) * θ =
          ((l.val + 1 : ℕ) : ℝ) * (a : ℝ) + ((l.val + 1 : ℕ) : ℝ) * δ := by
        rw [hidx_val l, Nat.cast_mul]; dsimp only [δ]; ring
      have ha_eq : ((l.val + 1 : ℕ) : ℝ) * (a : ℝ) =
          ((((l.val + 1 : ℕ) : ℤ) * a : ℤ) : ℝ) := by rw [Int.cast_mul, Int.cast_natCast]
      have hfl : ⌊(((idxOf l).val + 1 : ℕ) : ℝ) * θ⌋ = ((l.val + 1 : ℕ) : ℤ) * a := by
        rw [harg, ha_eq, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfr : Int.fract ((((idxOf l).val + 1 : ℕ) : ℝ) * θ) =
          ((l.val + 1 : ℕ) : ℝ) * ((q : ℝ) * θ - a) := by
        rw [Int.fract, hfl, harg]
        push_cast
        dsimp only [δ]
        ring
      have hzero : α * (((idxOf l : ℝ) + 1) / N) - π (idxOf l) / N - 0 = 0 := by
        have hcast : (idxOf l : ℝ) + 1 = ((l.val + 1 : ℕ) : ℝ) * q := by
          calc (idxOf l : ℝ) + 1
              = (((idxOf l).val + 1 : ℕ) : ℝ) := by push_cast; rfl
            _ = (((l.val + 1) * q : ℕ) : ℝ) := congrArg Nat.cast (hidx_val l)
            _ = ((l.val + 1 : ℕ) : ℝ) * q := Nat.cast_mul _ _
        dsimp only [π, α]
        rw [hfr, hcast]
        field_simp [hNpos.ne', hq_real.ne']
        ring
      rw [hzero, abs_zero]
      exact hrhs_nn
    have hcard : M ≤ (lineTube N π C₀ α 0).card := by
      calc M = (Finset.univ : Finset (Fin M)).card := by simp
        _ = ((Finset.univ : Finset (Fin M)).image idxOf).card :=
            (Finset.card_image_of_injective _ hidx_inj).symm
        _ ≤ (lineTube N π C₀ α 0).card := Finset.card_le_card hsub
    exact_mod_cast hcard

private def fromBits (t : ℕ) (b : Fin t → Bool) : ℕ :=
  ∑ k : Fin t, if b k then 2 ^ (k : ℕ) else 0

private lemma sum_range_two_pow_nat (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma fromBits_lt (t : ℕ) (b : Fin t → Bool) : fromBits t b < 2 ^ t := by
  have hle : fromBits t b ≤ ∑ k : Fin t, 2 ^ (k : ℕ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    cases b k <;> simp
  have hsum : ∑ k : Fin t, 2 ^ (k : ℕ) = 2 ^ t - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k) t]
    exact sum_range_two_pow_nat t
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma fromBits_injective (t : ℕ) : Function.Injective (fromBits t) := by
  classical
  intro b₁ b₂ heq
  by_contra hne
  have hne_ex : ∃ k : Fin t, b₁ k ≠ b₂ k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let S := Finset.univ.filter (fun k : Fin t ↦ b₁ k ≠ b₂ k)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne_ex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k₀ := S.max' hSne
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hSne
  have hk₀_ne : b₁ k₀ ≠ b₂ k₀ := (Finset.mem_filter.mp hk₀_mem).2
  have habove : ∀ j : Fin t, k₀ < j → b₁ j = b₂ j := by
    intro j hj
    by_contra hjd
    have hle : j ≤ k₀ := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjd⟩)
    exact not_lt_of_ge hle hj
  let L := Finset.univ.filter (fun j : Fin t ↦ j < k₀)
  let R := Finset.univ.filter (fun j : Fin t ↦ k₀ < j)
  have hsplit : ∀ b : Fin t → Bool,
      fromBits t b =
        (∑ j ∈ L, if b j then 2 ^ (j : ℕ) else 0) +
        (if b k₀ then 2 ^ (k₀ : ℕ) else 0) +
        (∑ j ∈ R, if b j then 2 ^ (j : ℕ) else 0) := by
    intro b
    have hdisjLR : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1 hj2
      exact lt_asymm hj1.2 hj2.2
    have hk₀L : k₀ ∉ L := by simp [L]
    have hk₀R : k₀ ∉ R := by simp [R]
    have hunion : (Finset.univ : Finset (Fin t)) = insert k₀ (L ∪ R) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff, L, R]
      exact (eq_or_ne j k₀).imp id fun h ↦ lt_or_gt_of_ne h
    dsimp only [fromBits]
    rw [hunion, Finset.sum_insert (Finset.notMem_union.mpr ⟨hk₀L, hk₀R⟩),
      Finset.sum_union hdisjLR]
    ring
  have hR_eq :
      (∑ j ∈ R, if b₁ j then 2 ^ (j : ℕ) else 0) =
        ∑ j ∈ R, if b₂ j then 2 ^ (j : ℕ) else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [habove j (Finset.mem_filter.mp hj).2]
  have hL_lt : ∀ b : Fin t → Bool,
      (∑ j ∈ L, if b j then 2 ^ (j : ℕ) else 0) < 2 ^ (k₀ : ℕ) := by
    intro b
    have hle1 : (∑ j ∈ L, if b j then 2 ^ (j : ℕ) else 0) ≤ ∑ j ∈ L, 2 ^ (j : ℕ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      cases b j <;> simp
    have hsub : L.image Fin.val ⊆ Finset.range k₀.val := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)
    have hle2 : ∑ j ∈ L, 2 ^ (j : ℕ) ≤ ∑ x ∈ Finset.range k₀.val, 2 ^ x := by
      have hinj : (L : Set (Fin t)).InjOn Fin.val := fun _ _ _ _ h ↦ Fin.ext h
      rw [← Finset.sum_image (f := fun x ↦ 2 ^ x) hinj]
      exact Finset.sum_le_sum_of_subset hsub
    have hsum := sum_range_two_pow_nat k₀.val
    have h1 : 1 ≤ 2 ^ k₀.val := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [hsplit b₁, hsplit b₂, hR_eq] at heq
  have hlt1 := hL_lt b₁
  have hlt2 := hL_lt b₂
  cases h1 : b₁ k₀ <;> cases h2 : b₂ k₀
  · exact hk₀_ne (h1.trans h2.symm)
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at heq
    omega
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at heq
    omega
  · exact hk₀_ne (h1.trans h2.symm)

private noncomputable def bitsEquiv (t : ℕ) : (Fin t → Bool) ≃ Fin (2 ^ t) := by
  classical
  let f : (Fin t → Bool) → Fin (2 ^ t) := fun b ↦ ⟨fromBits t b, fromBits_lt t b⟩
  have hfinj : Function.Injective f := fun b₁ b₂ h ↦
    fromBits_injective t (congrArg Fin.val h)
  have hcard : Fintype.card (Fin t → Bool) = Fintype.card (Fin (2 ^ t)) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)

/-- The base-2 bit-reversal permutation on `Fin (2 ^ t)` sending
`n = ∑_{k=0}^{t-1} a_k 2^k` to `∑_{k=0}^{t-1} a_k 2^{t - 1 - k}`. -/
noncomputable def bitReversePerm (t : ℕ) : Equiv.Perm (Fin (2 ^ t)) :=
  (bitsEquiv t).symm.trans ((Equiv.piCongrLeft' (fun _ ↦ Bool) Fin.revPerm).trans (bitsEquiv t))

/-- `bitReversePerm t` is an involution. -/
theorem bitReversePerm_involutive (t : ℕ) (n : Fin (2 ^ t)) :
    bitReversePerm t (bitReversePerm t n) = n := by
  dsimp only [bitReversePerm]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  have hrev : (Equiv.piCongrLeft' (fun _ ↦ Bool) Fin.revPerm)
      ((Equiv.piCongrLeft' (fun _ ↦ Bool) Fin.revPerm) ((bitsEquiv t).symm n)) =
        (bitsEquiv t).symm n := by
    ext k
    simp [Equiv.piCongrLeft', Fin.revPerm_symm]
  rw [hrev, Equiv.apply_symm_apply]

/-- Base-2 formula for `bitReversePerm t`: if `b : Fin t → Bool` is the binary digit vector of
`n`, then `(bitReversePerm t n).val = ∑ k : Fin t, if b k then 2 ^ (t - 1 - k.val) else 0`. -/
theorem bitReversePerm_eq_sum (t : ℕ) (n : Fin (2 ^ t)) (b : Fin t → Bool)
    (hb : n.val = ∑ k : Fin t, if b k then 2 ^ (k : ℕ) else 0) :
    (bitReversePerm t n).val = ∑ k : Fin t, if b k then 2 ^ (t - 1 - (k : ℕ)) else 0 := by
  have hn : n = bitsEquiv t b := Fin.ext (hb.trans rfl)
  rw [hn]
  dsimp only [bitReversePerm]
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
  have hval : ∀ c : Fin t → Bool, (bitsEquiv t c).val = fromBits t c := fun _ ↦ rfl
  rw [hval]
  dsimp only [fromBits]
  have hcomp :
      (∑ k : Fin t,
        if (Equiv.piCongrLeft' (fun _ ↦ Bool) Fin.revPerm b) k then 2 ^ (k : ℕ) else 0) =
        ∑ k : Fin t, if b (Fin.rev k) then 2 ^ (k : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Equiv.piCongrLeft', Fin.revPerm_symm]
  rw [hcomp]
  have heq := Equiv.sum_comp Fin.revPerm (fun k : Fin t ↦ if b k then 2 ^ (Fin.rev k : ℕ) else 0)
  calc ∑ k : Fin t, (if b (Fin.rev k) then 2 ^ (k : ℕ) else 0)
      = ∑ k : Fin t, (if b (Fin.rev k) then 2 ^ ((Fin.rev (Fin.rev k) : ℕ)) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fin.rev_rev]
    _ = ∑ k : Fin t, (if b k then 2 ^ (Fin.rev k : ℕ) else 0) := heq
    _ = ∑ k : Fin t, (if b k then 2 ^ (t - 1 - (k : ℕ)) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fin.val_rev]
          by_cases hbk : b k = true <;> simp [hbk]; omega

private def palBits (t : ℕ) (b : Fin (t / 2) → Bool) (k : Fin t) : Bool :=
  if h : k.val < t / 2 then b ⟨k.val, h⟩
  else if h' : t - 1 - k.val < t / 2 then b ⟨t - 1 - k.val, h'⟩
  else false

private lemma palBits_rev (t : ℕ) (b : Fin (t / 2) → Bool) (k : Fin t) :
    palBits t b (Fin.rev k) = palBits t b k := by
  have hk : k.val < t := k.isLt
  dsimp only [palBits]
  rw [Fin.val_rev]
  split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)

/-- At least `2 ^ (t / 2)` elements of `Fin (2 ^ t)` are fixed by `bitReversePerm t`
(base-2 palindromes). -/
theorem card_fixedPoints_bitReversePerm_ge (t : ℕ) :
    2 ^ (t / 2) ≤ ((Finset.univ : Finset (Fin (2 ^ t))).filter
      (fun n ↦ bitReversePerm t n = n)).card := by
  classical
  let pal : (Fin (t / 2) → Bool) → Fin (2 ^ t) := fun b ↦ bitsEquiv t (palBits t b)
  have hpal_inj : Function.Injective pal := by
    intro b₁ b₂ heq
    have hbits : palBits t b₁ = palBits t b₂ := (bitsEquiv t).injective heq
    ext ⟨k, hk⟩
    have h := congrFun hbits ⟨k, by omega⟩
    simpa [palBits, hk] using h
  have hpal_fix : ∀ b : Fin (t / 2) → Bool, bitReversePerm t (pal b) = pal b := by
    intro b
    dsimp only [pal, bitReversePerm]
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
    congr 1
    ext k
    simpa [Equiv.piCongrLeft', Fin.revPerm_symm] using palBits_rev t b k
  have hsub : (Finset.univ : Finset (Fin (t / 2) → Bool)).image pal ⊆
      Finset.univ.filter (fun n ↦ bitReversePerm t n = n) := by
    intro n hn
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpal_fix b⟩
  calc 2 ^ (t / 2) = (Finset.univ : Finset (Fin (t / 2) → Bool)).card := by
        simp [Fintype.card_bool, Fintype.card_fin]
    _ = ((Finset.univ : Finset (Fin (t / 2) → Bool)).image pal).card :=
        (Finset.card_image_of_injective _ hpal_inj).symm
    _ ≤ (Finset.univ.filter (fun n ↦ bitReversePerm t n = n)).card := Finset.card_le_card hsub

/-- Lower bound for the bit-reversal permutation on `lineTube`: base-2 palindromes lie on the
diagonal `y = x`, yielding a tube with at least `2 ^ (t / 2)` points. -/
theorem bitReversePerm_lineTube_ge_sqrt (t : ℕ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ α β : ℝ,
      (2 : ℝ) ^ (t / 2) ≤
        ((lineTube (2 ^ t) (fun i ↦ (bitReversePerm t i : ℝ) + 1) C₀ α β).card : ℝ) := by
  refine ⟨1, 0, ?_⟩
  have hsub : (Finset.univ : Finset (Fin (2 ^ t))).filter (fun n ↦ bitReversePerm t n = n) ⊆
      lineTube (2 ^ t) (fun i ↦ (bitReversePerm t i : ℝ) + 1) C₀ 1 0 := by
    intro n hn
    have hfix : bitReversePerm t n = n := (Finset.mem_filter.mp hn).2
    rw [mem_lineTube, hfix]
    have hzero : 1 * (((n : ℝ) + 1) / ((2 ^ t : ℕ) : ℝ)) - ((n : ℝ) + 1) / ((2 ^ t : ℕ) : ℝ) -
        0 = 0 := by ring
    rw [hzero, abs_zero]
    have hNpos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by positivity
    positivity
  have hcard := (card_fixedPoints_bitReversePerm_ge t).trans (Finset.card_le_card hsub)
  exact_mod_cast hcard

/-- Slope-interval overlap lower bound for `π_N(n) = N * Int.fract (n * θ)`: for every
`C₁ > 0`, irrational `θ`, and `N ≥ 2`, `maxIntervalOverlap π_N C₁ ≥ c * √N`. -/
theorem irrational_fract_maxIntervalOverlap_ge_sqrt {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ c > (0 : ℝ), ∀ {θ : ℝ}, Irrational θ → ∀ (N : ℕ), 2 ≤ N →
      c * Real.sqrt (N : ℝ) ≤
        (maxIntervalOverlap
          (fun i : Fin N ↦ (N : ℝ) * Int.fract (((i.val + 1 : ℕ) : ℝ) * θ)) C₁).toReal := by
  obtain ⟨K₁, _, hK₁, _, hequiv⟩ := lineTube_card_equiv_maxIntervalOverlap 1 C₁ one_pos hC₁
  refine ⟨1 / (2 * K₁), by positivity, fun {θ} hθ N hN ↦ ?_⟩
  let π : Fin N → ℝ := fun i ↦ (N : ℝ) * Int.fract (((i.val + 1 : ℕ) : ℝ) * θ)
  obtain ⟨α, β, htube⟩ := irrational_fract_lineTube_ge_sqrt hθ one_pos (by omega : 1 ≤ N)
  have hle := (hequiv N hN π).1 α β
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
  have hfl : Real.sqrt (N : ℝ) / 2 ≤ (Nat.floor (Real.sqrt (N : ℝ)) : ℝ) := by
    by_cases h2 : 2 ≤ Real.sqrt (N : ℝ)
    · have hlt := Nat.lt_floor_add_one (Real.sqrt (N : ℝ))
      linarith
    · have h1fl : (1 : ℝ) ≤ (Nat.floor (Real.sqrt (N : ℝ)) : ℝ) := by
        exact_mod_cast Nat.le_floor (by exact_mod_cast hsqrt1)
      linarith
  have hcomb : Real.sqrt (N : ℝ) / 2 ≤ K₁ * (maxIntervalOverlap π C₁).toReal :=
    hfl.trans (htube.trans hle)
  calc 1 / (2 * K₁) * Real.sqrt (N : ℝ)
      = (Real.sqrt (N : ℝ) / 2) / K₁ := by ring
    _ ≤ (K₁ * (maxIntervalOverlap π C₁).toReal) / K₁ :=
        div_le_div_of_nonneg_right hcomb hK₁.le
    _ = (maxIntervalOverlap π C₁).toReal := by field_simp [hK₁.ne']

/-- Slope-interval overlap lower bound for the base-2 bit-reversal permutation: for every
`C₁ > 0` and `t ≥ 1`, `maxIntervalOverlap` on `Fin (2 ^ t)` is at least `c * √(2 ^ t)`. -/
theorem bitReversePerm_maxIntervalOverlap_ge_sqrt {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ c > (0 : ℝ), ∀ t : ℕ, 1 ≤ t →
      c * Real.sqrt ((2 ^ t : ℕ) : ℝ) ≤
        (maxIntervalOverlap (fun i : Fin (2 ^ t) ↦ (bitReversePerm t i : ℝ) + 1) C₁).toReal := by
  obtain ⟨K₁, _, hK₁, _, hequiv⟩ := lineTube_card_equiv_maxIntervalOverlap 1 C₁ one_pos hC₁
  refine ⟨1 / (2 * K₁), by positivity, fun t ht ↦ ?_⟩
  let π : Fin (2 ^ t) → ℝ := fun i ↦ (bitReversePerm t i : ℝ) + 1
  obtain ⟨α, β, htube⟩ := bitReversePerm_lineTube_ge_sqrt t one_pos
  have hN2 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hle := (hequiv (2 ^ t) hN2 π).1 α β
  have hsq : Real.sqrt ((2 ^ t : ℕ) : ℝ) / 2 ≤ (2 : ℝ) ^ (t / 2) := by
    have hnat : 2 ^ t ≤ 4 * 2 ^ (2 * (t / 2)) := by
      have hdiv : t ≤ 2 * (t / 2) + 1 := by omega
      calc 2 ^ t ≤ 2 ^ (2 * (t / 2) + 1) := Nat.pow_le_pow_right (by norm_num) hdiv
        _ = 2 * 2 ^ (2 * (t / 2)) := by rw [pow_succ']
        _ ≤ 4 * 2 ^ (2 * (t / 2)) := by omega
    have hreal : ((2 ^ t : ℕ) : ℝ) ≤ (2 * (2 : ℝ) ^ (t / 2)) ^ 2 := by
      have h1 : ((2 ^ t : ℕ) : ℝ) ≤ ((4 * 2 ^ (2 * (t / 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
      have h2 : ((4 * 2 ^ (2 * (t / 2)) : ℕ) : ℝ) = (2 * (2 : ℝ) ^ (t / 2)) ^ 2 := by
        push_cast; rw [mul_pow, ← pow_mul]; ring_nf
      linarith
    have hsqrt_le : Real.sqrt ((2 ^ t : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (t / 2) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
    linarith
  have hcomb : Real.sqrt ((2 ^ t : ℕ) : ℝ) / 2 ≤
      K₁ * (maxIntervalOverlap (fun i : Fin (2 ^ t) ↦ (bitReversePerm t i : ℝ) + 1) C₁).toReal :=
    hsq.trans (htube.trans hle)
  calc 1 / (2 * K₁) * Real.sqrt ((2 ^ t : ℕ) : ℝ)
      = (Real.sqrt ((2 ^ t : ℕ) : ℝ) / 2) / K₁ := by ring
    _ ≤ _ := (div_le_iff₀' hK₁).mpr hcomb

end Papers.arxiv_2403_10678
