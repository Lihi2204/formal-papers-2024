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

public import Papers.arxiv_2412_11319.PeriodicDynamics

import Papers.arxiv_2412_11319.PeriodicAllOneComplex
import Papers.arxiv_2412_11319.PeriodicAllOneReal

/-!
# Eventually-All-One Branch of the Periodic Trichotomy Theorem

This module combines the real-root and complex-root branches (`PeriodicAllOneReal` and
`PeriodicAllOneComplex`) into the eventually-all-one case (`∀ n ≥ m, u n = 1`) of Theorem 6.5 and
Remark 6.6 from Section 6 of Miska, Sobolewski, and Ulas (`arXiv:2412.11319v2`), together with the
sharp `b = 0` preperiod discrepancy verification (`counterexample_period_preperiod_b_eq_zero`).

## Main declarations

* `periodic_all_one_trichotomy`: complete trichotomy for `metaFib a b u` when `u` is eventually
  constantly `1` (finite/eventually periodic with explicit periods/preperiods and Kepler-set bound
  `≤ 6`, single accumulation point and Kepler-set bound `≤ 1`, or dense in `ℝ` with universal
  Kepler set `OnePoint ℝ`).
* `allOneAfterFour`, `allOneAfterFour_def`, `counterexample_period_preperiod_b_eq_zero`: sharp
  preperiod counterexample for `b = 0`.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5, lines 495–600 (eventually-all-one branch,
  lines 509–533) and Remark 6.6 (lines 602–604).

## Formalization notes

See `Papers/arxiv_2412_11319/README.md` (`## Formalization Notes`) for the `b = 0` preperiod
adjustment (`t + 1` vs. `t` at period `2`) and `CubicPeriodParams.lean` for the sign of `a` in the
period-`4` and period-`6` parameterizations in line 527.
-/

public section

open scoped OnePoint Topology

namespace Papers.arxiv_2412_11319

/-- The eventually-all-one branch (`∀ n ≥ m, u n = 1`) of Theorem 6.5 and
Remark 6.6 from `arXiv:2412.11319v2`: the consecutive ratio sequence of `f = metaFib a b u` is
either finite/eventually periodic (with preperiod `t = periodPreperiod u m` or `t + 1` and
Kepler set of size at most `6`), has at most `1` accumulation point in `OnePoint ℝ` (with Kepler
set of size at most `1`), or has `realSeqRatioSet f` dense in `ℝ` with Kepler set `Set.univ`. -/
theorem periodic_all_one_trichotomy (a b : ℤ) (u : ℕ → Fin 2) (m : ℕ)
    (h1 : ∀ n ≥ m, u n = 1) :
    ((realSeqRatioSet (metaFib a b u)).Finite ∧ (seqRatioSet (metaFib a b u)).Finite ∧
      ((∀ n ≥ periodPreperiod u m,
          projRatioSeq (metaFib a b u) (n + 1) = projRatioSeq (metaFib a b u) n) ∨
        (∀ n ≥ periodPreperiod u m + 1,
          projRatioSeq (metaFib a b u) (n + 1) = projRatioSeq (metaFib a b u) n) ∨
        (b = 0 ∧ a ≠ 0 ∧ ∀ n ≥ periodPreperiod u m + 1,
          projRatioSeq (metaFib a b u) (n + 2) = projRatioSeq (metaFib a b u) n) ∨
        (∃ r ∈ ({3, 4, 6} : Finset ℕ), ∀ n ≥ periodPreperiod u m,
          projRatioSeq (metaFib a b u) (n + r) = projRatioSeq (metaFib a b u) n)) ∧
      (keplerSet (metaFib a b u)).Finite ∧ (keplerSet (metaFib a b u)).ncard ≤ 6) ∨
    ((accPtSetOnePoint (realSeqRatioSet (metaFib a b u))).Finite ∧
      (accPtSetOnePoint (realSeqRatioSet (metaFib a b u))).ncard ≤ 1 ∧
      (keplerSet (metaFib a b u)).Finite ∧ (keplerSet (metaFib a b u)).ncard ≤ 1) ∨
    (Dense (realSeqRatioSet (metaFib a b u)) ∧ keplerSet (metaFib a b u) = Set.univ) := by
  set f := metaFib a b u
  set t := periodPreperiod u m
  have mk_per1 : (∀ n ≥ t, projRatioSeq f (n + 1) = projRatioSeq f n) →
      (realSeqRatioSet f).Finite ∧ (seqRatioSet f).Finite ∧
        ((∀ n ≥ t, projRatioSeq f (n + 1) = projRatioSeq f n) ∨
          (∀ n ≥ t + 1, projRatioSeq f (n + 1) = projRatioSeq f n) ∨
          (b = 0 ∧ a ≠ 0 ∧ ∀ n ≥ t + 1, projRatioSeq f (n + 2) = projRatioSeq f n) ∨
          (∃ r ∈ ({3, 4, 6} : Finset ℕ), ∀ n ≥ t, projRatioSeq f (n + r) = projRatioSeq f n)) ∧
        (keplerSet f).Finite ∧ (keplerSet f).ncard ≤ 6 := fun hper ↦ by
    have hfin := finite_realSeqRatioSet_of_eventually_periodic one_pos hper
    have hk := keplerSet_ncard_le_of_eventually_periodic one_pos hper
    exact ⟨hfin.1, hfin.2, Or.inl hper, hk.1, by omega⟩
  have mk_perR : ∀ r ∈ ({3, 4, 6} : Finset ℕ),
      (∀ n ≥ t, projRatioSeq f (n + r) = projRatioSeq f n) →
      (realSeqRatioSet f).Finite ∧ (seqRatioSet f).Finite ∧
        ((∀ n ≥ t, projRatioSeq f (n + 1) = projRatioSeq f n) ∨
          (∀ n ≥ t + 1, projRatioSeq f (n + 1) = projRatioSeq f n) ∨
          (b = 0 ∧ a ≠ 0 ∧ ∀ n ≥ t + 1, projRatioSeq f (n + 2) = projRatioSeq f n) ∨
          (∃ r ∈ ({3, 4, 6} : Finset ℕ), ∀ n ≥ t, projRatioSeq f (n + r) = projRatioSeq f n)) ∧
        (keplerSet f).Finite ∧ (keplerSet f).ncard ≤ 6 := fun r hr hper ↦ by
    have hr_pos : 0 < r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega
    have hr_le : r ≤ 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega
    have hfin := finite_realSeqRatioSet_of_eventually_periodic hr_pos hper
    have hk := keplerSet_ncard_le_of_eventually_periodic hr_pos hper
    exact ⟨hfin.1, hfin.2, Or.inr (Or.inr (Or.inr ⟨r, hr, hper⟩)), hk.1, le_trans hk.2 hr_le⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · left
      have hzero : ∀ n ≥ 2, f n = 0 := by
        intro n hn
        induction n using Nat.strongRecOn with
        | ind k ih =>
          match k with
          | 0 => omega
          | 1 => omega
          | 2 => simp [f, ha, hb]
          | j + 3 =>
            rw [show f (j + 3) = metaFib a b u (j + 3) from rfl,
              metaFib_of_ge_three a b u (by omega), ha, hb]
            simp
      have hproj0 : ∀ n ≥ 1, projRatioSeq f n = ((0 : ℝ) : OnePoint ℝ) := by
        intro n hn
        rcases eq_or_lt_of_le hn with rfl | hgt
        · rw [projRatioSeq_def]
          have hf1 : f 1 = 1 := metaFib_one a b u
          have hf2 : f 2 = 0 := hzero 2 le_rfl
          simp [hf1, hf2]
        · rw [projRatioSeq_def, hzero n hgt, hzero (n + 1) (by omega)]
          simp
      have hper : ∀ n ≥ t + 1, projRatioSeq f (n + 1) = projRatioSeq f n := fun n hn ↦ by
        rw [hproj0 (n + 1) (by omega), hproj0 n (by omega)]
      have hfin := finite_realSeqRatioSet_of_eventually_periodic one_pos hper
      have hk := keplerSet_ncard_le_of_eventually_periodic one_pos hper
      exact ⟨hfin.1, hfin.2, Or.inr (Or.inl hper), hk.1, by omega⟩
    · left
      refine mk_perR 3 (by decide) fun n hn ↦ ?_
      have h0 : f (n + 3) = b * f n := by
        have hr := metaFib_all_one_rec a b u m h1 (n - t)
        rw [show periodPreperiod u m + (n - t) = n by omega, ha, zero_mul, zero_add] at hr
        simpa [f, ha] using hr
      have h1' : f (n + 3 + 1) = b * f (n + 1) := by
        have hr := metaFib_all_one_rec a b u m h1 (n - t + 1)
        rw [show periodPreperiod u m + (n - t + 1) + 3 = n + 3 + 1 by omega,
          show periodPreperiod u m + (n - t + 1) = n + 1 by omega, ha, zero_mul, zero_add] at hr
        simpa [f, ha] using hr
      exact projRatioSeq_eq_of_mul_const hb h0 h1'
  · by_cases hb : b = 0
    · left
      have hper : ∀ n ≥ t + 1, projRatioSeq f (n + 2) = projRatioSeq f n := fun n hn ↦ by
        have h0 : f (n + 2) = a * f n := by
          have hr := metaFib_all_one_rec a b u m h1 (n - (t + 1))
          rw [show periodPreperiod u m + (n - (t + 1)) + 3 = n + 2 by omega,
            show periodPreperiod u m + (n - (t + 1)) + 1 = n by omega, hb, zero_mul, add_zero] at hr
          simpa [f, hb] using hr
        have h1' : f (n + 2 + 1) = a * f (n + 1) := by
          have hr := metaFib_all_one_rec a b u m h1 (n - (t + 1) + 1)
          rw [show periodPreperiod u m + (n - (t + 1) + 1) + 3 = n + 2 + 1 by omega,
            show periodPreperiod u m + (n - (t + 1) + 1) + 1 = n + 1 by omega,
            hb, zero_mul, add_zero] at hr
          simpa [f, hb] using hr
        exact projRatioSeq_eq_of_mul_const ha h0 h1'
      have hfin := finite_realSeqRatioSet_of_eventually_periodic (by omega : 0 < 2) hper
      have hk := keplerSet_ncard_le_of_eventually_periodic (by omega : 0 < 2) hper
      exact ⟨hfin.1, hfin.2, Or.inr (Or.inr (Or.inl ⟨hb, ha, hper⟩)), hk.1, by omega⟩
    · rcases lt_trichotomy (4 * (a : ℝ) ^ 3 - 27 * (b : ℝ) ^ 2) 0 with hD | hD | hD
      · rcases periodic_all_one_complex_roots ha hb h1 hD with
          (hper1 | ⟨r, hr, hperR⟩) | ⟨p, htend⟩ | hdense
        · exact Or.inl (mk_per1 hper1)
        · exact Or.inl (mk_perR r hr hperR)
        · exact Or.inr (Or.inl (single_accPt_of_tendsto_tail htend))
        · exact Or.inr (Or.inr hdense)
      · rcases periodic_all_one_double_root ha hb h1 hD with hper1 | ⟨p, htend⟩
        · exact Or.inl (mk_per1 hper1)
        · exact Or.inr (Or.inl (single_accPt_of_tendsto_tail htend))
      · rcases periodic_all_one_three_real_roots hb h1 hD with hper1 | ⟨p, htend⟩
        · exact Or.inl (mk_per1 hper1)
        · exact Or.inr (Or.inl (single_accPt_of_tendsto_tail htend))

/-- Binary shift sequence equal to `0` for `n < 4` and `1` for `n ≥ 4`. -/
def allOneAfterFour (n : ℕ) : Fin 2 :=
  if n < 4 then 0 else 1

/-- Definitional unfolding of `allOneAfterFour`. -/
theorem allOneAfterFour_def (n : ℕ) :
    allOneAfterFour n = if n < 4 then 0 else 1 := by
  unfold allOneAfterFour; rfl

private lemma metaFib_two_zero_allOneAfterFour_pos (n : ℕ) :
    0 < metaFib (2 : ℤ) 0 allOneAfterFour n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | j + 3 =>
      rw [metaFib_of_ge_three (2 : ℤ) 0 allOneAfterFour (by omega)]
      have hprev := ih (j + 3 - (allOneAfterFour (j + 3) : ℕ) - 1) (by omega)
      omega

private lemma metaFib_two_zero_allOneAfterFour_vals :
    metaFib (2 : ℤ) 0 allOneAfterFour 0 = 1 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 1 = 1 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 2 = 2 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 3 = 4 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 4 = 4 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 5 = 8 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 6 = 8 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 7 = 16 ∧
    metaFib (2 : ℤ) 0 allOneAfterFour 8 = 16 := by
  have h0 : metaFib (2 : ℤ) 0 allOneAfterFour 0 = 1 := by simp
  have h1 : metaFib (2 : ℤ) 0 allOneAfterFour 1 = 1 := by simp
  have h2 : metaFib (2 : ℤ) 0 allOneAfterFour 2 = 2 := by simp
  have h3 : metaFib (2 : ℤ) 0 allOneAfterFour 3 = 4 := by
    rw [metaFib_of_eq_zero 2 0 allOneAfterFour (by omega) (by simp [allOneAfterFour_def])]
    simp [h2]
  have h4 : metaFib (2 : ℤ) 0 allOneAfterFour 4 = 4 := by
    rw [metaFib_of_eq_one 2 0 allOneAfterFour (by omega) (by simp [allOneAfterFour_def])]
    simp [h2]
  have h5 : metaFib (2 : ℤ) 0 allOneAfterFour 5 = 8 := by
    rw [metaFib_of_eq_one 2 0 allOneAfterFour (by omega) (by simp [allOneAfterFour_def])]
    simp [h3]
  have h6 : metaFib (2 : ℤ) 0 allOneAfterFour 6 = 8 := by
    rw [metaFib_of_eq_one 2 0 allOneAfterFour (by omega) (by simp [allOneAfterFour_def])]
    simp [h4]
  have h7 : metaFib (2 : ℤ) 0 allOneAfterFour 7 = 16 := by
    rw [metaFib_of_eq_one 2 0 allOneAfterFour (by omega) (by simp [allOneAfterFour_def])]
    simp [h5]
  have h8 : metaFib (2 : ℤ) 0 allOneAfterFour 8 = 16 := by
    rw [metaFib_of_eq_one 2 0 allOneAfterFour (by omega) (by simp [allOneAfterFour_def])]
    simp [h6]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Sharp counterexample to the preperiod `t` claim in Theorem 6.5 when `b = 0`:
for `a = 2, b = 0, m = 4, l = 1` (`t = periodPreperiod allOneAfterFour 4 = 1`), every term of
`metaFib 2 0 allOneAfterFour` is nonzero, `projRatioSeq` is not ultimately constant at preperiod
`t + 1 = 2`, fails periodicity at preperiod `t = 1` for every `r ∈ {1, 2, 3, 4, 6}`, and is
ultimately periodic of period `2` with preperiod `t + 1 = 2`. -/
theorem counterexample_period_preperiod_b_eq_zero :
    (∀ n ≥ 4, allOneAfterFour (n + 1) = allOneAfterFour n) ∧
    (∀ n ≥ 4, allOneAfterFour n = 1) ∧
    periodPreperiod allOneAfterFour 4 = 1 ∧
    (∀ n, metaFib (2 : ℤ) 0 allOneAfterFour n ≠ 0) ∧
    ¬ (∀ n ≥ 1 + 1, projRatioSeq (metaFib (2 : ℤ) 0 allOneAfterFour) (n + 1) =
        projRatioSeq (metaFib (2 : ℤ) 0 allOneAfterFour) n) ∧
    (∀ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ¬ (∀ n ≥ 1, projRatioSeq (metaFib (2 : ℤ) 0 allOneAfterFour) (n + r) =
          projRatioSeq (metaFib (2 : ℤ) 0 allOneAfterFour) n)) ∧
    (∀ n ≥ 1 + 1, projRatioSeq (metaFib (2 : ℤ) 0 allOneAfterFour) (n + 2) =
        projRatioSeq (metaFib (2 : ℤ) 0 allOneAfterFour) n) := by
  set f := metaFib (2 : ℤ) 0 allOneAfterFour
  have hu1 : ∀ n ≥ 4, allOneAfterFour n = 1 := fun n hn ↦ by
    simp [allOneAfterFour_def, show ¬ n < 4 by omega]
  have hper_u : ∀ n ≥ 4, allOneAfterFour (n + 1) = allOneAfterFour n := fun n hn ↦ by
    rw [hu1 (n + 1) (by omega), hu1 n hn]
  have ht : periodPreperiod allOneAfterFour 4 = 1 := periodPreperiod_of_all_one hu1
  have hne : ∀ n, f n ≠ 0 := fun n ↦ (metaFib_two_zero_allOneAfterFour_pos n).ne'
  obtain ⟨_, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩ := metaFib_two_zero_allOneAfterFour_vals
  have hr1 : projRatioSeq f 1 = ((2 : ℝ) : OnePoint ℝ) := by
    rw [projRatioSeq_of_ne_zero (hne 1)]; simp [f, hf2, hf1]
  have hr2 : projRatioSeq f 2 = ((2 : ℝ) : OnePoint ℝ) := by
    rw [projRatioSeq_of_ne_zero (hne 2)]; simp [f, hf3, hf2]; norm_num
  have hr3 : projRatioSeq f 3 = ((1 : ℝ) : OnePoint ℝ) := by
    rw [projRatioSeq_of_ne_zero (hne 3)]; simp [f, hf4, hf3]
  have hr5 : projRatioSeq f 5 = ((1 : ℝ) : OnePoint ℝ) := by
    rw [projRatioSeq_of_ne_zero (hne 5)]; simp [f, hf6, hf5]
  have hr7 : projRatioSeq f 7 = ((1 : ℝ) : OnePoint ℝ) := by
    rw [projRatioSeq_of_ne_zero (hne 7)]; simp [f, hf8, hf7]
  have h12_ne : ((1 : ℝ) : OnePoint ℝ) ≠ ((2 : ℝ) : OnePoint ℝ) := fun h ↦ by
    have : (1 : ℝ) = 2 := OnePoint.coe_injective h
    norm_num at this
  have hnot_per1 : ¬ (∀ n ≥ 1 + 1, projRatioSeq f (n + 1) = projRatioSeq f n) := fun h ↦ by
    have h23 := h 2 le_rfl
    rw [hr3, hr2] at h23
    exact h12_ne h23
  have hnot_t : ∀ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ¬ (∀ n ≥ 1, projRatioSeq f (n + r) = projRatioSeq f n) := by
    intro r hr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have h23 := h 2 (by omega); rw [hr3, hr2] at h23; exact h12_ne h23
    · have h13 := h 1 le_rfl; rw [hr3, hr1] at h13; exact h12_ne h13
    · have h25 := h 2 (by omega); rw [hr5, hr2] at h25; exact h12_ne h25
    · have h15 := h 1 le_rfl; rw [hr5, hr1] at h15; exact h12_ne h15
    · have h17 := h 1 le_rfl; rw [hr7, hr1] at h17; exact h12_ne h17
  have hper2 : ∀ n ≥ 1 + 1, projRatioSeq f (n + 2) = projRatioSeq f n := fun n hn ↦ by
    have hrec_step : ∀ k ≥ 2, f (k + 2) = 2 * f k := fun k hk ↦ by
      dsimp only [f]
      rw [metaFib_of_eq_one 2 0 allOneAfterFour (by omega) (hu1 (k + 2) (by omega))]
      simp
    exact projRatioSeq_eq_of_mul_const (by norm_num : (2 : ℤ) ≠ 0)
      (hrec_step n hn) (by simpa [Nat.add_assoc] using hrec_step (n + 1) (by omega))
  exact ⟨hper_u, hu1, ht, hne, hnot_per1, hnot_t, hper2⟩

end Papers.arxiv_2412_11319
