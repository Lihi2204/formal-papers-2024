module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11319.PeriodicZeroInf

import Papers.arxiv_2412_11319.PeriodicAllOne

/-!
# Ultimately Periodic Shift Sequences: Trichotomy, Kepler Set, and Remarks

This module combines the eventually-all-one branch (`PeriodicAllOne`) and the infinitely-many-zeros
branch (`PeriodicZeroInf`) into the unified trichotomy theorem for ultimately periodic shift
sequences (Theorem 6.5), derives its Kepler-set corollary (Remark 6.6),
formalizes Remark 6.7, and verifies the attainment examples from the
proof of Theorem 6.5 (periods `2, 3, 4, 6` for `u ≡ 0` and the rank-`1` constant-map example for
periodic block `01111` at `a = 0, b = 1`).

## Main declarations

* `periodic_trichotomy`: unified Theorem 6.5 and Remark 6.6 for any ultimately
  periodic binary sequence `u` of period `l > 0` and preperiod `m`.
* `keplerSet_of_eventually_periodic`: Remark 6.6 consequence on the Kepler set of `metaFib a b u`.
* `hasBoundedGaps_resetSet_of_periodic_contains_010`,
  `metaFibRatRatio_periodic_of_contains_010`,
  `metaFibRatRatio_periodic_of_contains_010_of_ge_two`,
  `projRatioSeq_periodic_of_contains_010`,
  `projRatioSeq_periodic_of_contains_010_of_ge_two`: Part 1 of Remark 6.7.
* `periodic011Seq`, `resetSet_periodic011Seq`, `not_hasBoundedGaps_resetSet_periodic011Seq`,
  `metaFib_periodic011Seq_add_six`, `metaFib_periodic011Seq_ne_zero_iff`,
  `projRatioSeq_periodic011Seq_add_six`: Part 2 of Remark 6.7,
  showing that `u_{3n} = 0, u_{3n+1} = u_{3n+2} = 1` with `a^2 + 2b = 0` gives six interleaving
  geometric sequences of ratio `-b^2`, all nonzero iff `(a, b) ∉ {(0, 0), (2, -2)}`, even though
  `resetSet u = {0}` does not have bounded gaps.
* `metaFib_zeroSeq_period_two`, `metaFib_zeroSeq_period_three`, `metaFib_zeroSeq_period_four`,
  `metaFib_zeroSeq_period_six`, `metaFib_zeroSeq_minimal_period_witnesses`: attainment of periods
  `2, 3, 4, 6` in Theorem 6.5 for `u ≡ 0`.
* `periodic01111Seq`, `periodStepMat_zero_one_periodic01111Seq`: rank-`1` constant Möbius map
  example (`a = 0, b = 1`, periodic block `01111`).

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`:
  * Theorem 6.5 (`\label{period}`, lines 495–600): `periodic_trichotomy`,
    `metaFib_zeroSeq_period_{two,three,four,six}`, `metaFib_zeroSeq_minimal_period_witnesses`,
    `periodic01111Seq`, `periodStepMat_zero_one_periodic01111Seq`.
  * Remark 6.6 (lines 602–604): `keplerSet_of_eventually_periodic`.
  * Remark 6.7 (`\label{rem_periodic_010}`, lines 606–609):
    `hasBoundedGaps_resetSet_of_periodic_contains_010`,
    `metaFibRatRatio_periodic_of_contains_010{_of_ge_two}`,
    `projRatioSeq_periodic_of_contains_010{_of_ge_two}`,
    `periodic011Seq`, `resetSet_periodic011Seq`, `not_hasBoundedGaps_resetSet_periodic011Seq`,
    `metaFib_periodic011Seq_add_six`, `metaFib_periodic011Seq_ne_zero_iff`,
    `projRatioSeq_periodic011Seq_add_six`.
-/

public section

open scoped OnePoint

namespace Papers.arxiv_2412_11319

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Combined trichotomy and Kepler-set consequences -/

private lemma periodic_mul_of_periodic {α : Type*} {g : ℕ → α} {t p : ℕ}
    (h : ∀ n ≥ t, g (n + p) = g n) (k : ℕ) :
    ∀ n ≥ t, g (n + p * k) = g n := by
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    rw [Nat.mul_succ, ← Nat.add_assoc, h (n + p * k) (by omega), ih n hn]

/-- Trichotomy and Kepler-set classification for ultimately periodic binary shift sequences:
for any integers `a, b` and any ultimately periodic binary sequence `u` of period `l > 0` and
preperiod `m` (`∀ n ≥ m, u (n + l) = u n`), the ratio sequence of `f = metaFib a b u` satisfies
one of three topological regimes (with `t = periodPreperiod u m`):
1. `realSeqRatioSet f` and `seqRatioSet f` are finite, with `keplerSet f` finite of size `≤ 6 * l`,
   and either `projRatioSeq f` is eventually periodic of period `l` from `t + l`, or eventually
   periodic of period `r * l` (`r ∈ {1, 2, 3, 4, 6}`) from `t`, or `u` is eventually `1` with
   `b = 0, a ≠ 0` and `projRatioSeq f` has period `2` from `t + 1`, or `f` is eventually zero
   from `t + 2 * l`;
2. `accPtSetOnePoint (realSeqRatioSet f)` and `keplerSet f` are finite of cardinality `≤ l`;
3. `realSeqRatioSet f` is dense in `ℝ` and `keplerSet f = Set.univ`. -/
theorem periodic_trichotomy (a b : ℤ) (u : ℕ → Fin 2) (m l : ℕ) (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) :
    ((realSeqRatioSet (metaFib a b u)).Finite ∧ (seqRatioSet (metaFib a b u)).Finite ∧
      ((∀ n ≥ periodPreperiod u m + l,
          projRatioSeq (metaFib a b u) (n + l) = projRatioSeq (metaFib a b u) n) ∨
        (∃ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∀ n ≥ periodPreperiod u m,
          projRatioSeq (metaFib a b u) (n + r * l) = projRatioSeq (metaFib a b u) n) ∨
        ((∀ n ≥ m, u n = 1) ∧ b = 0 ∧ a ≠ 0 ∧ ∀ n ≥ periodPreperiod u m + 1,
          projRatioSeq (metaFib a b u) (n + 2) = projRatioSeq (metaFib a b u) n) ∨
        (∀ n ≥ periodPreperiod u m + 2 * l, metaFib a b u n = 0)) ∧
      (keplerSet (metaFib a b u)).Finite ∧ (keplerSet (metaFib a b u)).ncard ≤ 6 * l) ∨
    ((accPtSetOnePoint (realSeqRatioSet (metaFib a b u))).Finite ∧
      (accPtSetOnePoint (realSeqRatioSet (metaFib a b u))).ncard ≤ l ∧
      (keplerSet (metaFib a b u)).Finite ∧ (keplerSet (metaFib a b u)).ncard ≤ l) ∨
    (Dense (realSeqRatioSet (metaFib a b u)) ∧ keplerSet (metaFib a b u) = Set.univ) := by
  by_cases hz : ∃ k ≥ m, u k = 0
  · rcases periodic_exists_zero_trichotomy a b u m l hl hper hz with
      ⟨h1, h2, h3 | h3 | h3, hk1, hk2⟩ | hacc | hdense
    · exact Or.inl ⟨h1, h2, Or.inl h3, hk1, hk2⟩
    · exact Or.inl ⟨h1, h2, Or.inr (Or.inl h3), hk1, hk2⟩
    · exact Or.inl ⟨h1, h2, Or.inr (Or.inr (Or.inr h3)), hk1, hk2⟩
    · exact Or.inr (Or.inl hacc)
    · exact Or.inr (Or.inr hdense)
  · have h1 : ∀ n ≥ m, u n = 1 := by
      intro n hn
      rcases fin2_cases (u n) with h0 | h1'
      · exact (hz ⟨n, hn, h0⟩).elim
      · exact h1'
    rcases periodic_all_one_trichotomy a b u m h1 with
      ⟨hf1, hf2, hper1 | hper2 | hper3 | ⟨r, hr, hperR⟩, hk1, hk2⟩ | ⟨ha1, ha2, hk1, hk2⟩ | hdense
    · left
      refine ⟨hf1, hf2, Or.inr (Or.inl ⟨1, by decide, ?_⟩), hk1, by omega⟩
      simpa only [one_mul] using periodic_mul_of_periodic hper1 l
    · left
      refine ⟨hf1, hf2, Or.inl ?_, hk1, by omega⟩
      intro n hn
      simpa only [one_mul] using periodic_mul_of_periodic hper2 l n (by omega)
    · left
      exact ⟨hf1, hf2, Or.inr (Or.inr (Or.inl ⟨h1, hper3⟩)), hk1, by omega⟩
    · left
      have hr' : r ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
        tauto
      exact ⟨hf1, hf2, Or.inr (Or.inl ⟨r, hr', periodic_mul_of_periodic hperR l⟩), hk1, by omega⟩
    · right; left
      exact ⟨ha1, by omega, hk1, by omega⟩
    · right; right
      exact hdense

/-- For any ultimately periodic binary sequence `u` of period `l > 0` and preperiod `m`, the
Kepler set of `metaFib a b u` is either finite of cardinality at most `6 * l` or the entire
one-point compactification `OnePoint ℝ`. -/
theorem keplerSet_of_eventually_periodic (a b : ℤ) (u : ℕ → Fin 2) (m l : ℕ) (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) :
    ((keplerSet (metaFib a b u)).Finite ∧ (keplerSet (metaFib a b u)).ncard ≤ 6 * l) ∨
      keplerSet (metaFib a b u) = Set.univ := by
  rcases periodic_trichotomy a b u m l hl hper with
    ⟨_, _, _, hk1, hk2⟩ | ⟨_, _, hk1, hk2⟩ | ⟨_, hk⟩
  · exact Or.inl ⟨hk1, hk2⟩
  · exact Or.inl ⟨hk1, by omega⟩
  · exact Or.inr hk

/-! ### 2. Reset blocks `010` and periodic `011` counterexample -/

private lemma periodic_add_mul {u : ℕ → Fin 2} {m l : ℕ}
    (hper : ∀ n ≥ m, u (n + l) = u n) :
    ∀ j, ∀ n ≥ m, u (n + j * l) = u n := by
  intro j
  induction j with
  | zero => intro n _; simp
  | succ j ih =>
    intro n hn
    rw [Nat.succ_mul, ← Nat.add_assoc, hper (n + j * l) (by omega), ih n hn]

/-- If an ultimately periodic binary sequence `u` of period `l > 0` and preperiod `m` contains
the block `010` at some index `k ≥ m`, then its reset set `resetSet u` has bounded gaps. -/
theorem hasBoundedGaps_resetSet_of_periodic_contains_010 {u : ℕ → Fin 2} {m l k : ℕ} (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) (hk : m ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 1) (h2 : u (k + 2) = 0) :
    ∃ c > 0, HasBoundedGaps (resetSet u) c := by
  classical
  set k₀ : ℕ := k + 2 * l
  have hmem_shift : ∀ j : ℕ, k₀ + j * l ∈ resetSet u := by
    intro j
    rw [mem_resetSet_iff]
    left
    have ha : k₀ + j * l = k + (j + 2) * l := by dsimp only [k₀]; ring
    rw [ha, show k + (j + 2) * l + 1 = (k + 1) + (j + 2) * l by ring,
      show k + (j + 2) * l + 2 = (k + 2) + (j + 2) * l by ring,
      periodic_add_mul hper (j + 2) k hk,
      periodic_add_mul hper (j + 2) (k + 1) (by omega),
      periodic_add_mul hper (j + 2) (k + 2) (by omega)]
    exact ⟨h0, h1, h2⟩
  have hinf : (resetSet u).Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
    have hle := hB (hmem_shift (B + 1))
    have : B + 1 ≤ (B + 1) * l := Nat.le_mul_of_pos_right (B + 1) hl
    omega
  refine ⟨k₀, by omega, hinf, ?_⟩
  intro i
  set x := Nat.nth (· ∈ resetSet u) i
  set y := Nat.nth (· ∈ resetSet u) (i + 1)
  have hmono : Monotone (Nat.nth (· ∈ resetSet u)) := Nat.nth_monotone hinf
  by_cases hx : x < k₀
  · have hk₀_mem : k₀ ∈ resetSet u := by simpa using hmem_shift 0
    have hj : Nat.nth (· ∈ resetSet u) (Nat.count (· ∈ resetSet u) k₀) = k₀ :=
      Nat.nth_count hk₀_mem
    have hij : i < Nat.count (· ∈ resetSet u) k₀ := by
      by_contra! hle
      have := hmono hle
      rw [hj] at this
      exact absurd this (not_le_of_gt hx)
    have hy_le : y ≤ k₀ := by
      have := hmono (Nat.succ_le_of_lt hij)
      rwa [hj] at this
    omega
  · push Not at hx
    set j : ℕ := (x - k₀) / l + 1
    have hlt : x < k₀ + j * l := by
      have hdiv : x - k₀ < ((x - k₀) / l + 1) * l := by
        have := Nat.div_add_mod (x - k₀) l
        have hmod := Nat.mod_lt (x - k₀) hl
        nlinarith
      dsimp only [j]
      omega
    have hle_step : k₀ + j * l - x ≤ l := by
      have hdiv : ((x - k₀) / l) * l ≤ x - k₀ := Nat.div_mul_le_self (x - k₀) l
      dsimp only [j]
      rw [Nat.add_mul, one_mul]
      omega
    have hj' : Nat.nth (· ∈ resetSet u) (Nat.count (· ∈ resetSet u) (k₀ + j * l)) =
        k₀ + j * l :=
      Nat.nth_count (hmem_shift j)
    have hij : i < Nat.count (· ∈ resetSet u) (k₀ + j * l) := by
      by_contra! hle
      have := hmono hle
      rw [hj'] at this
      exact absurd this (not_le_of_gt hlt)
    have hy_le : y ≤ k₀ + j * l := by
      have := hmono (Nat.succ_le_of_lt hij)
      rwa [hj'] at this
    have : l ≤ k₀ := by omega
    omega

private lemma metaFib_cross_mul_of_periodic_010 {R : Type*} [CommRing R] (a b : R)
    {u : ℕ → Fin 2} {m l k₀ : ℕ} (hper : ∀ n ≥ m, u (n + l) = u n)
    (hk₀_m : m ≤ k₀) (hk₀_2 : 2 ≤ k₀)
    (h0 : u k₀ = 0) (h1 : u (k₀ + 1) = 1) (h2 : u (k₀ + 2) = 0) :
    ∀ d : ℕ, metaFib a b u (k₀ + d) * metaFib a b u (k₀ + l) =
      metaFib a b u (k₀ + l + d) * metaFib a b u k₀ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [mul_comm]
    | 1 =>
      rw [metaFib_succ_eq_of_zero_one a b u hk₀_2 h0 h1,
        metaFib_succ_eq_of_zero_one a b u (by omega)
          (by rw [hper k₀ hk₀_m, h0]) (by rw [show k₀ + l + 1 = k₀ + 1 + l by omega,
            hper (k₀ + 1) (by omega), h1])]
      ring
    | 2 =>
      rw [metaFib_add_two_eq_of_reset a b u hk₀_2 h0 h1 h2,
        metaFib_succ_eq_of_zero_one a b u hk₀_2 h0 h1,
        metaFib_add_two_eq_of_reset a b u (by omega)
          (by rw [hper k₀ hk₀_m, h0])
          (by rw [show k₀ + l + 1 = k₀ + 1 + l by omega, hper (k₀ + 1) (by omega), h1])
          (by rw [show k₀ + l + 2 = k₀ + 2 + l by omega, hper (k₀ + 2) (by omega), h2]),
        metaFib_succ_eq_of_zero_one a b u (by omega)
          (by rw [hper k₀ hk₀_m, h0])
          (by rw [show k₀ + l + 1 = k₀ + 1 + l by omega, hper (k₀ + 1) (by omega), h1])]
      ring
    | d + 3 =>
      have hu_eq : u (k₀ + l + (d + 3)) = u (k₀ + (d + 3)) := by
        rw [show k₀ + l + (d + 3) = k₀ + (d + 3) + l by omega, hper _ (by omega)]
      rcases fin2_cases (u (k₀ + (d + 3))) with hu | hu
      · rw [metaFib_of_eq_zero a b u (by omega) hu,
          metaFib_of_eq_zero a b u (by omega) (hu_eq.trans hu)]
        have h1' := ih (d + 2) (by omega)
        have h2' := ih (d + 1) (by omega)
        simp only [show k₀ + (d + 3) - 1 = k₀ + (d + 2) by omega,
          show k₀ + (d + 3) - 2 = k₀ + (d + 1) by omega,
          show k₀ + l + (d + 3) - 1 = k₀ + l + (d + 2) by omega,
          show k₀ + l + (d + 3) - 2 = k₀ + l + (d + 1) by omega]
        linear_combination a * h1' + b * h2'
      · rw [metaFib_of_eq_one a b u (by omega) hu,
          metaFib_of_eq_one a b u (by omega) (hu_eq.trans hu)]
        have h1' := ih (d + 1) (by omega)
        have h2' := ih d (by omega)
        simp only [show k₀ + (d + 3) - 2 = k₀ + (d + 1) by omega,
          show k₀ + (d + 3) - 3 = k₀ + d by omega,
          show k₀ + l + (d + 3) - 2 = k₀ + l + (d + 1) by omega,
          show k₀ + l + (d + 3) - 3 = k₀ + l + d by omega]
        linear_combination a * h1' + b * h2'

/-- Rational-function ratio periodicity from a `010` reset at index `k ≥ max m 2`: if `u` is
ultimately periodic of period `l` from `m` and contains `010` at `k ≥ max m 2`, then
`metaFibRatRatio u` is periodic of period `l` from `k` onward. -/
theorem metaFibRatRatio_periodic_of_contains_010_of_ge_two {u : ℕ → Fin 2} {m l k : ℕ}
    (hper : ∀ n ≥ m, u (n + l) = u n) (hkm : m ≤ k) (hk2 : 2 ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 1) (h2 : u (k + 2) = 0) :
    ∀ n ≥ k, metaFibRatRatio u (n + l) = metaFibRatRatio u n := by
  intro n hn
  rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
  have hc0 := metaFib_cross_mul_of_periodic_010 paramA paramB hper hkm hk2 h0 h1 h2 d
  have hc1 := metaFib_cross_mul_of_periodic_010 paramA paramB hper hkm hk2 h0 h1 h2 (d + 1)
  have hfk_ne : metaFib paramA paramB u k ≠ 0 := metaFibRat_ne_zero u k
  have hfkl_ne : metaFib paramA paramB u (k + l) ≠ 0 := metaFibRat_ne_zero u (k + l)
  have hfn_ne : metaFib paramA paramB u (k + d) ≠ 0 := metaFibRat_ne_zero u (k + d)
  have hfnl_ne : metaFib paramA paramB u (k + d + l) ≠ 0 := metaFibRat_ne_zero u (k + d + l)
  rw [metaFibRatRatio_def, metaFibRatRatio_def, metaFibRat_def, div_eq_div_iff hfnl_ne hfn_ne]
  have hc0' : metaFib paramA paramB u (k + d) * metaFib paramA paramB u (k + l) =
      metaFib paramA paramB u (k + d + l) * metaFib paramA paramB u k := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc0
  have hc1' : metaFib paramA paramB u (k + d + 1) * metaFib paramA paramB u (k + l) =
      metaFib paramA paramB u (k + d + l + 1) * metaFib paramA paramB u k := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc1
  have hprod :
      (metaFib paramA paramB u (k + d + l + 1) * metaFib paramA paramB u (k + d)) *
        (metaFib paramA paramB u k * metaFib paramA paramB u (k + l)) =
      (metaFib paramA paramB u (k + d + 1) * metaFib paramA paramB u (k + d + l)) *
        (metaFib paramA paramB u k * metaFib paramA paramB u (k + l)) := by
    calc
      (metaFib paramA paramB u (k + d + l + 1) * metaFib paramA paramB u (k + d)) *
          (metaFib paramA paramB u k * metaFib paramA paramB u (k + l))
          = (metaFib paramA paramB u (k + d + l + 1) * metaFib paramA paramB u k) *
              (metaFib paramA paramB u (k + d) * metaFib paramA paramB u (k + l)) := by ring
      _ = (metaFib paramA paramB u (k + d + 1) * metaFib paramA paramB u (k + l)) *
            (metaFib paramA paramB u (k + d + l) * metaFib paramA paramB u k) := by
          rw [← hc1', hc0']
      _ = (metaFib paramA paramB u (k + d + 1) * metaFib paramA paramB u (k + d + l)) *
            (metaFib paramA paramB u k * metaFib paramA paramB u (k + l)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hfk_ne hfkl_ne) hprod

private lemma two_le_period_of_contains_010 {u : ℕ → Fin 2} {m l k : ℕ} (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) (hkm : m ≤ k) (h0 : u k = 0) (h1 : u (k + 1) = 1) :
    2 ≤ l := by
  by_contra hlt
  have hl1 : l = 1 := by omega
  have hcontr : u (k + 1) = u k := by simpa [hl1] using hper k hkm
  rw [h0, h1] at hcontr
  exact one_ne_zero hcontr

/-- Rational-function ratio periodicity from any periodic `010` reset: if `u` is ultimately
periodic of period `l > 0` from `m` and contains `010` at any index `k ≥ m`, then
`metaFibRatRatio u` is periodic of period `l` from `k + l` onward. -/
theorem metaFibRatRatio_periodic_of_contains_010 {u : ℕ → Fin 2} {m l k : ℕ} (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) (hkm : m ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 1) (h2 : u (k + 2) = 0) :
    ∀ n ≥ k + l, metaFibRatRatio u (n + l) = metaFibRatRatio u n := by
  have hl2 : 2 ≤ l := two_le_period_of_contains_010 hl hper hkm h0 h1
  exact metaFibRatRatio_periodic_of_contains_010_of_ge_two hper (by omega) (by omega)
    (by rw [hper k hkm, h0])
    (by rw [show k + l + 1 = k + 1 + l by omega, hper (k + 1) (by omega), h1])
    (by rw [show k + l + 2 = k + 2 + l by omega, hper (k + 2) (by omega), h2])

private lemma metaFib_zero_of_reset_zero {R : Type*} [CommRing R] (a b : R)
    {u : ℕ → Fin 2} {k₀ : ℕ} (hk₀_2 : 2 ≤ k₀)
    (h0 : u k₀ = 0) (h1 : u (k₀ + 1) = 1) (h2 : u (k₀ + 2) = 0)
    (hfk : metaFib a b u k₀ = 0) :
    ∀ d : ℕ, metaFib a b u (k₀ + d) = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simpa using hfk
    | 1 => rw [metaFib_succ_eq_of_zero_one a b u hk₀_2 h0 h1, hfk]
    | 2 => rw [metaFib_add_two_eq_of_reset a b u hk₀_2 h0 h1 h2,
        metaFib_succ_eq_of_zero_one a b u hk₀_2 h0 h1, hfk, mul_zero]
    | d + 3 =>
      rcases fin2_cases (u (k₀ + (d + 3))) with hu | hu
      · rw [metaFib_of_eq_zero a b u (by omega) hu]
        simp only [show k₀ + (d + 3) - 1 = k₀ + (d + 2) by omega,
          show k₀ + (d + 3) - 2 = k₀ + (d + 1) by omega,
          ih (d + 2) (by omega), ih (d + 1) (by omega), mul_zero, add_zero]
      · rw [metaFib_of_eq_one a b u (by omega) hu]
        simp only [show k₀ + (d + 3) - 2 = k₀ + (d + 1) by omega,
          show k₀ + (d + 3) - 3 = k₀ + d by omega,
          ih (d + 1) (by omega), ih d (by omega), mul_zero, add_zero]

/-- Projective integer ratio periodicity from a `010` reset at index `k ≥ max m 2`: if `u` is
ultimately periodic of period `l` from `m` and contains `010` at `k ≥ max m 2`, then for every
`(a, b) : ℤ × ℤ`, the projective ratio sequence `projRatioSeq (metaFib a b u)` is periodic of
period `l` from `k + l` onward. -/
theorem projRatioSeq_periodic_of_contains_010_of_ge_two (a b : ℤ) {u : ℕ → Fin 2} {m l k : ℕ}
    (hper : ∀ n ≥ m, u (n + l) = u n) (hkm : m ≤ k) (hk2 : 2 ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 1) (h2 : u (k + 2) = 0) :
    ∀ n ≥ k + l, projRatioSeq (metaFib a b u) (n + l) = projRatioSeq (metaFib a b u) n := by
  set f := metaFib a b u
  by_cases hfk : f k = 0
  · have hzero : ∀ n ≥ k, f n = 0 := fun n hn ↦ by
      have := metaFib_zero_of_reset_zero a b hk2 h0 h1 h2 hfk (n - k)
      rwa [show k + (n - k) = n by omega] at this
    intro n hn
    simp only [projRatioSeq_def, hzero (n + l) (by omega), hzero (n + l + 1) (by omega),
      hzero n (by omega), hzero (n + 1) (by omega), ↓reduceIte]
  · by_cases hfkl : f (k + l) = 0
    · have hzero : ∀ n ≥ k + l, f n = 0 := fun n hn ↦ by
        have hcross : f (k + (n - (k + l))) * f (k + l) =
            f (k + l + (n - (k + l))) * f k :=
          metaFib_cross_mul_of_periodic_010 a b hper hkm hk2 h0 h1 h2 (n - (k + l))
        rw [hfkl, mul_zero, show k + l + (n - (k + l)) = n by omega] at hcross
        exact (mul_eq_zero.mp hcross.symm).resolve_right hfk
      intro n hn
      simp only [projRatioSeq_def, hzero (n + l) (by omega), hzero (n + l + 1) (by omega),
        hzero n (by omega), hzero (n + 1) (by omega), ↓reduceIte]
    · intro n hn
      have hnk : k ≤ n := by omega
      rcases Nat.exists_eq_add_of_le hnk with ⟨d, rfl⟩
      have hc0 := metaFib_cross_mul_of_periodic_010 a b hper hkm hk2 h0 h1 h2 d
      have hc1 := metaFib_cross_mul_of_periodic_010 a b hper hkm hk2 h0 h1 h2 (d + 1)
      have hc0' : f (k + d) * f (k + l) = f (k + d + l) * f k := by
        simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc0
      have hc1' : f (k + d + 1) * f (k + l) = f (k + d + l + 1) * f k := by
        simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc1
      rw [projRatioSeq_def, projRatioSeq_def]
      by_cases hfn : f (k + d) = 0
      · have hfnl : f (k + d + l) = 0 := by
          rw [hfn, zero_mul] at hc0'
          exact (mul_eq_zero.mp hc0'.symm).resolve_right hfk
        simp only [hfn, hfnl, ↓reduceIte]
        by_cases hfn1 : f (k + d + 1) = 0
        · have hfnl1 : f (k + d + l + 1) = 0 := by
            rw [hfn1, zero_mul] at hc1'
            exact (mul_eq_zero.mp hc1'.symm).resolve_right hfk
          simp [hfn1, hfnl1]
        · have hfnl1 : f (k + d + l + 1) ≠ 0 := by
            intro hzero
            rw [hzero, zero_mul] at hc1'
            exact hfn1 ((mul_eq_zero.mp hc1').resolve_right hfkl)
          simp [hfn1, hfnl1]
      · have hfnl : f (k + d + l) ≠ 0 := by
          intro hzero
          rw [hzero, zero_mul] at hc0'
          exact hfn ((mul_eq_zero.mp hc0').resolve_right hfkl)
        simp only [hfn, hfnl, ↓reduceIte]
        congr 1
        have hfn_r : (f (k + d) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfn
        have hfnl_r : (f (k + d + l) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfnl
        have hfk_r : (f k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfk
        have hfkl_r : (f (k + l) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfkl
        have hc0r : (f (k + d) : ℝ) * (f (k + l) : ℝ) = (f (k + d + l) : ℝ) * (f k : ℝ) := by
          exact_mod_cast hc0'
        have hc1r : (f (k + d + 1) : ℝ) * (f (k + l) : ℝ) =
            (f (k + d + l + 1) : ℝ) * (f k : ℝ) := by
          exact_mod_cast hc1'
        rw [div_eq_div_iff hfnl_r hfn_r]
        apply mul_right_cancel₀ (mul_ne_zero hfk_r hfkl_r)
        calc
          ((f (k + d + l + 1) : ℝ) * (f (k + d) : ℝ)) * ((f k : ℝ) * (f (k + l) : ℝ))
              = ((f (k + d + l + 1) : ℝ) * (f k : ℝ)) * ((f (k + d) : ℝ) * (f (k + l) : ℝ)) := by
                ring
          _ = ((f (k + d + 1) : ℝ) * (f (k + l) : ℝ)) * ((f (k + d + l) : ℝ) * (f k : ℝ)) := by
              rw [← hc1r, hc0r]
          _ = ((f (k + d + 1) : ℝ) * (f (k + d + l) : ℝ)) * ((f k : ℝ) * (f (k + l) : ℝ)) := by
              ring

/-- Projective integer ratio periodicity from any periodic `010` reset: if `u` is ultimately
periodic of period `l > 0` from `m` and contains `010` at any index `k ≥ m`, then for every
`(a, b) : ℤ × ℤ`, `projRatioSeq (metaFib a b u)` is periodic of period `l` from `k + 2 * l`
onward. -/
theorem projRatioSeq_periodic_of_contains_010 (a b : ℤ) {u : ℕ → Fin 2} {m l k : ℕ}
    (hl : 0 < l) (hper : ∀ n ≥ m, u (n + l) = u n) (hkm : m ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 1) (h2 : u (k + 2) = 0) :
    ∀ n ≥ k + 2 * l,
      projRatioSeq (metaFib a b u) (n + l) = projRatioSeq (metaFib a b u) n := by
  have hl2 : 2 ≤ l := two_le_period_of_contains_010 hl hper hkm h0 h1
  simpa only [show k + l + l = k + 2 * l by omega] using
    projRatioSeq_periodic_of_contains_010_of_ge_two a b (k := k + l) hper (by omega) (by omega)
      (by rw [hper k hkm, h0])
      (by rw [show k + l + 1 = k + 1 + l by omega, hper (k + 1) (by omega), h1])
      (by rw [show k + l + 2 = k + 2 + l by omega, hper (k + 2) (by omega), h2])

private lemma projRatioSeq_add_of_int_mul {f : ℕ → ℤ} {p : ℕ} {c : ℤ} (hc : c ≠ 0)
    (hmul : ∀ n : ℕ, f (n + p) = c * f n) :
    ∀ n : ℕ, projRatioSeq f (n + p) = projRatioSeq f n := by
  intro n
  have h0 : f (n + p) = c * f n := hmul n
  have h1 : f (n + p + 1) = c * f (n + 1) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmul (n + 1)
  rw [projRatioSeq_def, projRatioSeq_def]
  by_cases hfn : f n = 0
  · have hfnp : f (n + p) = 0 := by rw [h0, hfn, mul_zero]
    simp only [hfn, hfnp, ↓reduceIte]
    by_cases hfn1 : f (n + 1) = 0
    · have hfnp1 : f (n + p + 1) = 0 := by rw [h1, hfn1, mul_zero]
      simp [hfn1, hfnp1]
    · have hfnp1 : f (n + p + 1) ≠ 0 := by rw [h1]; exact mul_ne_zero hc hfn1
      simp [hfn1, hfnp1]
  · have hfnp : f (n + p) ≠ 0 := by rw [h0]; exact mul_ne_zero hc hfn
    simp only [hfn, hfnp, ↓reduceIte]
    congr 1
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have h0R : (f (n + p) : ℝ) = (c : ℝ) * (f n : ℝ) := by exact_mod_cast h0
    have h1R : (f (n + p + 1) : ℝ) = (c : ℝ) * (f (n + 1) : ℝ) := by exact_mod_cast h1
    rw [h0R, h1R, mul_div_mul_left _ _ hcR]

/-- The `3`-periodic binary sequence `0, 1, 1, 0, 1, 1, ...`
(`u_{3n} = 0, u_{3n+1} = u_{3n+2} = 1`). -/
def periodic011Seq (n : ℕ) : Fin 2 :=
  if n % 3 = 0 then 0 else 1

/-- Definitional unfolding of `periodic011Seq`. -/
theorem periodic011Seq_def (n : ℕ) :
    periodic011Seq n = if n % 3 = 0 then 0 else 1 := by
  unfold periodic011Seq; rfl

/-- `periodic011Seq` is `3`-periodic. -/
theorem periodic011Seq_add_three (n : ℕ) : periodic011Seq (n + 3) = periodic011Seq n := by
  simp [periodic011Seq_def, Nat.add_mod_right]

/-- `periodic011Seq` never contains the block `010`, so its reset set is the singleton `{0}`. -/
theorem resetSet_periodic011Seq : resetSet periodic011Seq = {0} := by
  ext n
  simp only [mem_resetSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h0, _, h2⟩ | rfl)
    · exfalso
      simp only [periodic011Seq_def] at h0 h2
      have hmod0 : n % 3 = 0 := by
        by_contra h
        simp [h] at h0
      simp [show (n + 2) % 3 ≠ 0 by omega] at h2
    · rfl
  · rintro rfl; exact Or.inr rfl

/-- In particular, `resetSet periodic011Seq` does not have bounded gaps. -/
theorem not_hasBoundedGaps_resetSet_periodic011Seq :
    ¬ ∃ c : ℕ, HasBoundedGaps (resetSet periodic011Seq) c := by
  rintro ⟨c, hinf, _⟩
  rw [resetSet_periodic011Seq] at hinf
  exact hinf (Set.finite_singleton 0)

/-- Whenever `a^2 + 2b = 0` in a commutative ring `R`, `metaFib a b periodic011Seq` satisfies
`f(n + 6) = -b^2 * f(n)` for all `n : ℕ`, splitting into six interleaving geometric sequences of
common ratio `-b^2`. -/
theorem metaFib_periodic011Seq_add_six {R : Type*} [CommRing R] {a b : R}
    (hab : a ^ 2 + 2 * b = 0) :
    ∀ n : ℕ, metaFib a b periodic011Seq (n + 6) = -(b ^ 2) * metaFib a b periodic011Seq n := by
  have hf3 : metaFib a b periodic011Seq 3 = b * (a - 1) := by
    rw [metaFib_of_eq_zero a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, metaFib_two, metaFib_one]
    linear_combination hab
  have hf4 : metaFib a b periodic011Seq 4 = b * (a - 1) := by
    rw [metaFib_of_eq_one a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, metaFib_two, metaFib_one]
    linear_combination hab
  have hf5 : metaFib a b periodic011Seq 5 = -(b ^ 2) := by
    rw [metaFib_of_eq_one a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, hf3, metaFib_two]
    linear_combination b * hab
  have hf6 : metaFib a b periodic011Seq 6 = -(b ^ 2) := by
    rw [metaFib_of_eq_zero a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, hf5, hf4]
    ring
  have hf7 : metaFib a b periodic011Seq 7 = -(b ^ 2) := by
    rw [metaFib_of_eq_one a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, hf5, hf4]
    ring
  have hf8 : metaFib a b periodic011Seq 8 = -(b ^ 2) * (a + b) := by
    rw [metaFib_of_eq_one a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, hf6, hf5]
    ring
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simpa using hf6
    | 1 => simpa using hf7
    | 2 => simpa using hf8
    | n + 3 =>
      have hu : periodic011Seq (n + 3 + 6) = periodic011Seq (n + 3) := by
        rw [show n + 3 + 6 = (n + 3 + 3) + 3 by omega, periodic011Seq_add_three,
          periodic011Seq_add_three]
      rcases fin2_cases (periodic011Seq (n + 3)) with h0 | h1
      · rw [metaFib_of_eq_zero a b periodic011Seq (by omega) (hu.trans h0),
          metaFib_of_eq_zero a b periodic011Seq (by omega) h0]
        simp only [show n + 3 + 6 - 1 = (n + 2) + 6 by omega,
          show n + 3 + 6 - 2 = (n + 1) + 6 by omega,
          show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
          ih (n + 2) (by omega), ih (n + 1) (by omega)]
        ring
      · rw [metaFib_of_eq_one a b periodic011Seq (by omega) (hu.trans h1),
          metaFib_of_eq_one a b periodic011Seq (by omega) h1]
        simp only [show n + 3 + 6 - 2 = (n + 1) + 6 by omega,
          show n + 3 + 6 - 3 = n + 6 by omega,
          show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega,
          ih (n + 1) (by omega), ih n (by omega)]
        ring

/-- For integers `a, b` with `a^2 + 2b = 0`, all terms of `metaFib a b periodic011Seq` are
nonzero if and only if `(a, b) ≠ (0, 0)` and `(a, b) ≠ (2, -2)`. -/
theorem metaFib_periodic011Seq_ne_zero_iff {a b : ℤ} (hab : a ^ 2 + 2 * b = 0) :
    (∀ n : ℕ, metaFib a b periodic011Seq n ≠ 0) ↔
      (a, b) ≠ (0, 0) ∧ (a, b) ≠ (2, -2) := by
  have hf3 : metaFib a b periodic011Seq 3 = b * (a - 1) := by
    rw [metaFib_of_eq_zero a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, metaFib_two, metaFib_one]
    linear_combination hab
  have hf4 : metaFib a b periodic011Seq 4 = b * (a - 1) := by
    rw [metaFib_of_eq_one a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, metaFib_two, metaFib_one]
    linear_combination hab
  have hf5 : metaFib a b periodic011Seq 5 = -(b ^ 2) := by
    rw [metaFib_of_eq_one a b periodic011Seq (by omega) (by simp [periodic011Seq_def])]
    simp only [Nat.reduceSub, hf3, metaFib_two]
    linear_combination b * hab
  constructor
  · intro hne
    have h2 : a + b ≠ 0 := by simpa using hne 2
    constructor <;> intro heq <;> rcases Prod.mk.inj heq with ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨h00, h22⟩
    have hb : b ≠ 0 := by
      intro hb0
      have ha0 : a = 0 := by
        have : a ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      exact h00 (Prod.ext ha0 hb0)
    have hab_sum : a + b ≠ 0 := by
      intro hsum
      have hb_eq : b = -a := by linarith
      have hfac : a * (a - 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with ha0 | ha2
      · exact h00 (Prod.ext ha0 (by omega))
      · exact h22 (Prod.ext (by omega) (by omega))
    have ha_ne1 : a - 1 ≠ 0 := by
      intro ha1
      have : a = 1 := by omega
      subst this
      omega
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp
      | 2 => simpa using hab_sum
      | 3 => rw [hf3]; exact mul_ne_zero hb ha_ne1
      | 4 => rw [hf4]; exact mul_ne_zero hb ha_ne1
      | 5 => rw [hf5]; exact neg_ne_zero.mpr (pow_ne_zero 2 hb)
      | n + 6 =>
        rw [metaFib_periodic011Seq_add_six hab n]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hb)) (ih n (by omega))

/-- For integers `a, b` with `a^2 + 2b = 0` and `b ≠ 0`, the projective ratio sequence
`projRatioSeq (metaFib a b periodic011Seq)` is periodic of period `6` (and hence
`realSeqRatioSet` is finite), even though `resetSet periodic011Seq = {0}` does not have bounded
gaps. -/
theorem projRatioSeq_periodic011Seq_add_six {a b : ℤ} (hab : a ^ 2 + 2 * b = 0) (hb : b ≠ 0) :
    ∀ n : ℕ, projRatioSeq (metaFib a b periodic011Seq) (n + 6) =
      projRatioSeq (metaFib a b periodic011Seq) n :=
  projRatioSeq_add_of_int_mul (neg_ne_zero.mpr (pow_ne_zero 2 hb))
    (metaFib_periodic011Seq_add_six hab)

/-! ### 3. Period attainment and rank-one examples -/

private lemma metaFib_zeroSeq_rec {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    metaFib a b (fun _ ↦ 0) (n + 2) =
      a * metaFib a b (fun _ ↦ 0) (n + 1) + b * metaFib a b (fun _ ↦ 0) n := by
  rw [metaFib_of_eq_zero a b (fun _ ↦ 0) (by omega) rfl]
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]

/-- Period-`2` family for the constant-zero shift `u ≡ 0`: when `a = 0` and `b ≠ 0`,
`f(n + 2) = b * f(n)` and `projRatioSeq f` has period `2`. -/
theorem metaFib_zeroSeq_period_two {b : ℤ} (hb : b ≠ 0) :
    (∀ n : ℕ, metaFib (0 : ℤ) b (fun _ ↦ 0) (n + 2) = b * metaFib (0 : ℤ) b (fun _ ↦ 0) n) ∧
    (∀ n : ℕ, projRatioSeq (metaFib (0 : ℤ) b (fun _ ↦ 0)) (n + 2) =
      projRatioSeq (metaFib (0 : ℤ) b (fun _ ↦ 0)) n) := by
  have hmul : ∀ n, metaFib (0 : ℤ) b (fun _ ↦ 0) (n + 2) = b * metaFib (0 : ℤ) b (fun _ ↦ 0) n :=
    fun n ↦ by rw [metaFib_zeroSeq_rec]; ring
  exact ⟨hmul, projRatioSeq_add_of_int_mul hb hmul⟩

/-- Period-`3` family for the constant-zero shift `u ≡ 0`: when `a ≠ 0` and `b = -a^2`,
`f(n + 3) = -a^3 * f(n)` and `projRatioSeq f` has period `3`. -/
theorem metaFib_zeroSeq_period_three {a : ℤ} (ha : a ≠ 0) :
    (∀ n : ℕ, metaFib a (-(a ^ 2)) (fun _ ↦ 0) (n + 3) =
      -(a ^ 3) * metaFib a (-(a ^ 2)) (fun _ ↦ 0) n) ∧
    (∀ n : ℕ, projRatioSeq (metaFib a (-(a ^ 2)) (fun _ ↦ 0)) (n + 3) =
      projRatioSeq (metaFib a (-(a ^ 2)) (fun _ ↦ 0)) n) := by
  have hmul : ∀ n, metaFib a (-(a ^ 2)) (fun _ ↦ 0) (n + 3) =
      -(a ^ 3) * metaFib a (-(a ^ 2)) (fun _ ↦ 0) n := fun n ↦ by
    rw [show n + 3 = (n + 1) + 2 by omega, metaFib_zeroSeq_rec, metaFib_zeroSeq_rec]
    ring
  exact ⟨hmul, projRatioSeq_add_of_int_mul (neg_ne_zero.mpr (pow_ne_zero 3 ha)) hmul⟩

/-- Period-`4` family for the constant-zero shift `u ≡ 0`: when `a = 2k ≠ 0` and
`b = -2k^2` (`-a^2 / 2`), `f(n + 4) = -4k^4 * f(n)` and `projRatioSeq f` has period `4`. -/
theorem metaFib_zeroSeq_period_four {k : ℤ} (hk : k ≠ 0) :
    (∀ n : ℕ, metaFib (2 * k) (-(2 * k ^ 2)) (fun _ ↦ 0) (n + 4) =
      -(4 * k ^ 4) * metaFib (2 * k) (-(2 * k ^ 2)) (fun _ ↦ 0) n) ∧
    (∀ n : ℕ, projRatioSeq (metaFib (2 * k) (-(2 * k ^ 2)) (fun _ ↦ 0)) (n + 4) =
      projRatioSeq (metaFib (2 * k) (-(2 * k ^ 2)) (fun _ ↦ 0)) n) := by
  have hmul : ∀ n, metaFib (2 * k) (-(2 * k ^ 2)) (fun _ ↦ 0) (n + 4) =
      -(4 * k ^ 4) * metaFib (2 * k) (-(2 * k ^ 2)) (fun _ ↦ 0) n := fun n ↦ by
    rw [show n + 4 = (n + 2) + 2 by omega, metaFib_zeroSeq_rec,
      show n + 2 + 1 = (n + 1) + 2 by omega, metaFib_zeroSeq_rec, metaFib_zeroSeq_rec]
    ring
  have hc : -(4 * k ^ 4) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 4 hk))
  exact ⟨hmul, projRatioSeq_add_of_int_mul hc hmul⟩

/-- Period-`6` family for the constant-zero shift `u ≡ 0`: when `a = 6k ≠ 0` and
`b = -12k^2` (`-a^2 / 3`), `f(n + 6) = -1728 k^6 * f(n)` and `projRatioSeq f` has period
`6`. -/
theorem metaFib_zeroSeq_period_six {k : ℤ} (hk : k ≠ 0) :
    (∀ n : ℕ, metaFib (6 * k) (-(12 * k ^ 2)) (fun _ ↦ 0) (n + 6) =
      -(1728 * k ^ 6) * metaFib (6 * k) (-(12 * k ^ 2)) (fun _ ↦ 0) n) ∧
    (∀ n : ℕ, projRatioSeq (metaFib (6 * k) (-(12 * k ^ 2)) (fun _ ↦ 0)) (n + 6) =
      projRatioSeq (metaFib (6 * k) (-(12 * k ^ 2)) (fun _ ↦ 0)) n) := by
  have hmul : ∀ n, metaFib (6 * k) (-(12 * k ^ 2)) (fun _ ↦ 0) (n + 6) =
      -(1728 * k ^ 6) * metaFib (6 * k) (-(12 * k ^ 2)) (fun _ ↦ 0) n := fun n ↦ by
    rw [show n + 6 = (n + 4) + 2 by omega, metaFib_zeroSeq_rec,
      show n + 4 + 1 = (n + 3) + 2 by omega, metaFib_zeroSeq_rec,
      show n + 3 + 1 = (n + 2) + 2 by omega, metaFib_zeroSeq_rec,
      show n + 2 + 1 = (n + 1) + 2 by omega, metaFib_zeroSeq_rec, metaFib_zeroSeq_rec]
    ring
  have hc : -(1728 * k ^ 6) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 hk))
  exact ⟨hmul, projRatioSeq_add_of_int_mul hc hmul⟩

/-- Concrete minimal-period witnesses showing that every order `r ∈ {2, 3, 4, 6}` is strictly
attained for `u ≡ 0`: `(0, 2)` has least period `2`, `(1, -1)` has least period `3`, `(2, -2)` has
least period `4`, and `(6, -12)` has least period `6`. -/
theorem metaFib_zeroSeq_minimal_period_witnesses :
    (projRatioSeq (metaFib (0 : ℤ) 2 (fun _ ↦ 0)) 1 ≠
      projRatioSeq (metaFib (0 : ℤ) 2 (fun _ ↦ 0)) 0) ∧
    (projRatioSeq (metaFib (1 : ℤ) (-1) (fun _ ↦ 0)) 1 ≠
      projRatioSeq (metaFib (1 : ℤ) (-1) (fun _ ↦ 0)) 0) ∧
    (projRatioSeq (metaFib (2 : ℤ) (-2) (fun _ ↦ 0)) 2 ≠
      projRatioSeq (metaFib (2 : ℤ) (-2) (fun _ ↦ 0)) 0) ∧
    (projRatioSeq (metaFib (6 : ℤ) (-12) (fun _ ↦ 0)) 2 ≠
      projRatioSeq (metaFib (6 : ℤ) (-12) (fun _ ↦ 0)) 0) ∧
    (projRatioSeq (metaFib (6 : ℤ) (-12) (fun _ ↦ 0)) 3 ≠
      projRatioSeq (metaFib (6 : ℤ) (-12) (fun _ ↦ 0)) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [projRatioSeq_def, projRatioSeq_def]
    simp only [metaFib_one, metaFib_zero]
    norm_num
  · rw [projRatioSeq_def, projRatioSeq_def]
    simp only [metaFib_one, metaFib_zero]
    norm_num
  · have hf3 : metaFib (2 : ℤ) (-2) (fun _ ↦ 0) 3 = -2 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, metaFib_zeroSeq_rec]; simp
    have hf2 : metaFib (2 : ℤ) (-2) (fun _ ↦ 0) 2 = 0 := by simp
    rw [projRatioSeq_def, projRatioSeq_def]
    simp only [hf2, hf3, metaFib_zero, ↓reduceIte]
    norm_num
  · have hf2 : metaFib (6 : ℤ) (-12) (fun _ ↦ 0) 2 = -6 := by simp
    have hf3 : metaFib (6 : ℤ) (-12) (fun _ ↦ 0) 3 = -48 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, metaFib_zeroSeq_rec]; simp
    rw [projRatioSeq_def, projRatioSeq_def]
    simp only [hf2, hf3, metaFib_zero]
    norm_num
  · have hf2 : metaFib (6 : ℤ) (-12) (fun _ ↦ 0) 2 = -6 := by simp
    have hf3 : metaFib (6 : ℤ) (-12) (fun _ ↦ 0) 3 = -48 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, metaFib_zeroSeq_rec]; simp
    have hf4 : metaFib (6 : ℤ) (-12) (fun _ ↦ 0) 4 = -216 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, metaFib_zeroSeq_rec, hf3, hf2]; norm_num
    rw [projRatioSeq_def, projRatioSeq_def]
    simp only [hf3, hf4, metaFib_zero]
    norm_num

/-- The `5`-periodic binary sequence with repeating block `01111`. -/
def periodic01111Seq (n : ℕ) : Fin 2 :=
  if n % 5 = 0 then 0 else 1

/-- Definitional unfolding of `periodic01111Seq`. -/
theorem periodic01111Seq_def (n : ℕ) :
    periodic01111Seq n = if n % 5 = 0 then 0 else 1 := by
  unfold periodic01111Seq; rfl

/-- For `a = 0`, `b = 1`, and the `5`-periodic block `01111`, the period-step matrix
`periodStepMat 0 1 periodic01111Seq 5 5` is the rank-`1` idempotent `[[0, 1], [0, 1]]`
(corresponding to the constant Möbius map `T_{0,1,1,1,1}(z) = 1`), and `projRatioSeq` is periodic
of period `5` from `t + 5` onward. -/
theorem periodStepMat_zero_one_periodic01111Seq :
    (∀ n, periodic01111Seq (n + 5) = periodic01111Seq n) ∧
    periodStepMat (0 : ℤ) 1 periodic01111Seq 5 5 = ![![0, 1], ![0, 1]] ∧
    (∀ n ≥ periodPreperiod periodic01111Seq 5 + 5,
      projRatioSeq (metaFib (0 : ℤ) 1 periodic01111Seq) (n + 5) =
        projRatioSeq (metaFib (0 : ℤ) 1 periodic01111Seq) n) := by
  have hper : ∀ n, periodic01111Seq (n + 5) = periodic01111Seq n := fun n ↦ by
    simp [periodic01111Seq_def, Nat.add_mod_right]
  have hc3 : periodLinCoeff (0 : ℤ) 1 periodic01111Seq 5 3 = (0, 1) := by
    rw [show (3 : ℕ) = 0 + 3 by rfl, periodLinCoeff_add_three]
    have hu : periodic01111Seq (5 + 0 + 1) ≠ 0 := by simp [periodic01111Seq_def]
    simp [hu]
  have hc4 : periodLinCoeff (0 : ℤ) 1 periodic01111Seq 5 4 = (1, 0) := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, periodLinCoeff_add_three]
    have hu : periodic01111Seq (5 + 1 + 1) ≠ 0 := by simp [periodic01111Seq_def]
    simp [hu]
  have hc5 : periodLinCoeff (0 : ℤ) 1 periodic01111Seq 5 5 = (0, 1) := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, periodLinCoeff_add_three]
    have hu : periodic01111Seq (5 + 2 + 1) ≠ 0 := by simp [periodic01111Seq_def]
    simp [hu]
  have hc6 : periodLinCoeff (0 : ℤ) 1 periodic01111Seq 5 6 = (0, 1) := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, periodLinCoeff_add_three]
    have hu : periodic01111Seq (5 + 3 + 1) ≠ 0 := by simp [periodic01111Seq_def]
    simp [hu, hc3]
  have hmat : periodStepMat (0 : ℤ) 1 periodic01111Seq 5 5 = ![![0, 1], ![0, 1]] := by
    rw [periodStepMat_def, periodPairMat_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc5, hc6]
  have hf_one : ∀ n : ℕ, metaFib (0 : ℤ) 1 periodic01111Seq n = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | n + 3 =>
        rcases fin2_cases (periodic01111Seq (n + 3)) with h0 | h1
        · rw [metaFib_of_eq_zero (0 : ℤ) 1 periodic01111Seq (by omega) h0]
          simp [ih (n + 1) (by omega)]
        · rw [metaFib_of_eq_one (0 : ℤ) 1 periodic01111Seq (by omega) h1]
          simp [ih n (by omega)]
  refine ⟨hper, hmat, fun n _ ↦ ?_⟩
  simp [projRatioSeq_def, hf_one]

end Papers.arxiv_2412_11319
