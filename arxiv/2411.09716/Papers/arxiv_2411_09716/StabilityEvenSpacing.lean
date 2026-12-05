module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2411_09716.StabilityAnalysis

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Tables: Even-Spacing Perfection and Expected Stable Matching Count

This module formalizes the second half of Section 4 (`\label{sec:analysis}`) of Kenny Peng,
*"Stable Tables"* (`arXiv:2411.09716v1`):

1. **Even-spacing characterization (`isPerfect_uniqueStableMatching_iff`,
   `\label{lem:unmatched-conditions}`(ii))**: in the unique stable matching $\mu_\pi$ of a
   regular preference profile $\pi$, no person is unmatched (`IsPerfect`) if and only if there is
   an even number of seats strictly between any two adjacent natural pairs (`IsEvenSpaced π`).
2. **Expected number of stable matchings (`expectedNumStableMatchings`,
   `tendsto_expectedNumStableMatchings`, Section 4, line 294)**: under uniform $\pi \in \Pi_n$,
   the expected number of stable matchings is $1$ for $n \in \{1, 2\}$, $1 + 2^{1-n}$ for even
   $n \ge 4$, and $1 - 2^{1-n}$ for odd $n \ge 3$, converging to $1$ as $n \to \infty$.

## Main declarations

- `Papers.«arxiv-2411.09716».isPerfect_uniqueStableMatching_iff`: characterization of when
  `uniqueStableMatching π hreg` is perfect via `IsEvenSpaced π`
  (`\label{lem:unmatched-conditions}`(ii)).
- `Papers.«arxiv-2411.09716».expectedNumStableMatchings`: expected number of stable matchings
  under uniform random preferences $\pi \in \Pi_n$.
- `Papers.«arxiv-2411.09716».expectedNumStableMatchings_one`,
  `Papers.«arxiv-2411.09716».expectedNumStableMatchings_two`,
  `Papers.«arxiv-2411.09716».expectedNumStableMatchings_two_mul`,
  `Papers.«arxiv-2411.09716».expectedNumStableMatchings_two_mul_add_one`: exact formulas for
  $n = 1$, $n = 2$, even $n \ge 4$, and odd $n \ge 3$.
- `Papers.«arxiv-2411.09716».tendsto_expectedNumStableMatchings`: convergence of the expected
  number of stable matchings to $1$ as $n \to \infty$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.09716v1`):

- `sec:analysis` (line 294): `expectedNumStableMatchings`, `expectedNumStableMatchings_one`,
  `expectedNumStableMatchings_two_mul`, `expectedNumStableMatchings_two_mul_add_one`, and
  `tendsto_expectedNumStableMatchings`.
- `sec:analysis` (lines 304, 328): `isPerfect_uniqueStableMatching_iff`
  (`\label{lem:unmatched-conditions}`(ii)).
-/

@[expose] public section

namespace Papers.arxiv_2411_09716

open scoped Fin.NatCast
open Filter Topology

/-! ### 1. Even-spacing characterization of perfect regular matchings
(`lem:unmatched-conditions`(ii)) -/

section EvenSpacingPerfection

/-- In the unique stable matching $\mu_\pi$ of a regular preference profile `π`, no person is
unmatched (`IsPerfect`) if and only if there is an even number of seats between any two adjacent
natural pairs (`IsEvenSpaced π`, `\label{lem:unmatched-conditions}`(ii)). -/
theorem isPerfect_uniqueStableMatching_iff {n : ℕ} [NeZero n] {π : PrefProfile n}
    (hreg : IsRegular π) :
    (uniqueStableMatching π hreg).IsPerfect ↔ IsEvenSpaced π := by
  simp only [TableMatching.isPerfect_def, isUnmatched_uniqueStableMatching_iff hreg, not_and]
  constructor
  · intro hno a ha
    by_contra hodd_gap
    have hodd_g : Odd (naturalPairGap π a) := Nat.not_even_iff_odd.mp hodd_gap
    let d := nextNaturalPairDist π a
    have hd2 : 2 ≤ d := two_le_nextNaturalPairDist ha
    have hd_eq : d = naturalPairGap π a + 2 := (naturalPairGap_add_two ha).symm
    have hd_odd : Odd d := hd_eq ▸ hodd_g.add_even (by decide)
    have hd3 : 3 ≤ d := by
      obtain ⟨u, hu⟩ := hd_odd
      omega
    have hd_le : d ≤ n := nextNaturalPairDist_le π a
    have hexR : ∃ r : ℕ, 1 ≤ r ∧ r ≤ d ∧ π (a + (r : Fin n)) = .right :=
      ⟨d, by omega, le_rfl, (isNaturalPair_add_nextNaturalPairDist ha).1⟩
    let r₀ := Nat.find hexR
    have hr₀_spec := Nat.find_spec hexR
    have hr₀_ge1 : 1 ≤ r₀ := hr₀_spec.1
    have hr₀_le_d : r₀ ≤ d := hr₀_spec.2.1
    have hr₀_R : π (a + (r₀ : Fin n)) = .right := hr₀_spec.2.2
    have hr₀_ge2 : 2 ≤ r₀ := by
      rcases eq_or_lt_of_le hr₀_ge1 with h1 | h2
      · have h1R : π (a + 1) = .right := by
          simpa [r₀, ← h1] using hr₀_R
        exact absurd (ha.2.symm.trans h1R) (by decide)
      · exact h2
    have hleft_block : ∀ r : ℕ, 1 ≤ r → r < r₀ → π (a + (r : Fin n)) = .left := by
      intro r hr1 hrr₀
      exact PrefDir.ne_right_iff_eq_left.mp fun hR ↦
        Nat.find_min hexR hrr₀ ⟨hr1, hrr₀.le.trans hr₀_le_d, hR⟩
    have hright_block : ∀ r : ℕ, r₀ ≤ r → r ≤ d → π (a + (r : Fin n)) = .right := by
      intro r hr_ge hr_le
      by_contra hneR
      have hrL : π (a + (r : Fin n)) = .left := PrefDir.ne_right_iff_eq_left.mp hneR
      have hex_pair : ∃ k : ℕ, r₀ ≤ k ∧ k < r ∧ IsNaturalPair π (a + (k : Fin n)) := by
        have hdiff : 1 ≤ r - r₀ := by
          rcases eq_or_lt_of_le hr_ge with rfl | hlt
          · exact absurd (hr₀_R.symm.trans hrL) (by decide)
          · omega
        obtain ⟨m, hm⟩ : ∃ m, r - r₀ = m + 1 := ⟨r - r₀ - 1, by omega⟩
        have hstep : ∀ m : ℕ, r₀ + m < r → π (a + ((r₀ + m + 1 : ℕ) : Fin n)) = .left →
            ∃ k, r₀ ≤ k ∧ k < r ∧ IsNaturalPair π (a + (k : Fin n)) := by
          intro m
          induction m with
          | zero =>
            intro hlt hL1
            refine ⟨r₀, le_rfl, hlt, hr₀_R, ?_⟩
            simpa [Nat.cast_add, add_assoc] using hL1
          | succ m ihm =>
            intro hlt hL2
            rcases PrefDir.eq_left_or_eq_right (π (a + ((r₀ + m + 1 : ℕ) : Fin n))) with hL1 | hR1
            · exact ihm (by omega) hL1
            · refine ⟨r₀ + m + 1, by omega, hlt, hR1, ?_⟩
              have hnat : r₀ + m + 1 + 1 = r₀ + (m + 1) + 1 := by omega
              have heq_idx : a + ((r₀ + m + 1 : ℕ) : Fin n) + 1 =
                  a + ((r₀ + (m + 1) + 1 : ℕ) : Fin n) := by
                rw [add_assoc a]
                congr 1
                norm_cast
              rw [heq_idx]
              exact hL2
        refine hstep m (by omega) ?_
        have heq_r : r₀ + m + 1 = r := by omega
        rwa [heq_r]
      obtain ⟨k, hk_ge, hk_lt, hk_pair⟩ := hex_pair
      exact not_isNaturalPair_add_of_lt (by omega) (by omega : k < d) hk_pair
    have hd1_L : π (a + ((d + 1 : ℕ) : Fin n)) = .left := by
      simpa [Nat.cast_add, add_assoc] using (isNaturalPair_add_nextNaturalPairDist ha).2
    have h_s_val : ∀ r : ℕ, 1 ≤ r → r ≤ r₀ → leftDistToRight π (a + (r : Fin n)) = r := by
      intro r hr1 hr_le
      rw [leftDistToRight_eq_iff hr1]
      refine ⟨?_, fun k hk1 hkr ↦ ?_⟩
      · have hsub : a + (r : Fin n) - (r : Fin n) = a := add_sub_cancel_right a _
        rw [hsub]
        exact ha.1
      · have hsub : a + (r : Fin n) - (k : Fin n) = a + ((r - k : ℕ) : Fin n) := by
          rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hkr.le]
        rw [hsub]
        exact hleft_block (r - k) (by omega) (by omega)
    have h_t_val : ∀ r : ℕ, r₀ - 1 ≤ r → r ≤ d →
        rightDistToLeft π (a + (r : Fin n)) = d + 1 - r := by
      intro r hr_ge hr_le
      rw [rightDistToLeft_eq_iff (by omega)]
      refine ⟨?_, fun k hk1 hkt ↦ ?_⟩
      · have hadd : a + (r : Fin n) + ((d + 1 - r : ℕ) : Fin n) = a + ((d + 1 : ℕ) : Fin n) := by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        rw [hadd]
        exact hd1_L
      · have hadd : a + (r : Fin n) + (k : Fin n) = a + ((r + k : ℕ) : Fin n) := by
          rw [add_assoc, ← Nat.cast_add]
        rw [hadd]
        exact hright_block (r + k) (by omega) (by omega)
    rcases Nat.even_or_odd r₀ with hr₀_ev | hr₀_odd
    · have hs_ev : Even (leftDistToRight π (a + (r₀ : Fin n))) := by
        rw [h_s_val r₀ hr₀_ge1 le_rfl]
        exact hr₀_ev
      have ht_ev : Even (rightDistToLeft π (a + (r₀ : Fin n))) := by
        rw [h_t_val r₀ (by omega) hr₀_le_d]
        obtain ⟨u, hu⟩ := hd_odd
        obtain ⟨v, hv⟩ := hr₀_ev
        exact ⟨u + 1 - v, by omega⟩
      exact hno (a + (r₀ : Fin n)) hs_ev ht_ev
    · have hs_ev : Even (leftDistToRight π (a + ((r₀ - 1 : ℕ) : Fin n))) := by
        rw [h_s_val (r₀ - 1) (by omega) (by omega)]
        obtain ⟨u, hu⟩ := hr₀_odd
        exact ⟨u, by omega⟩
      have ht_ev : Even (rightDistToLeft π (a + ((r₀ - 1 : ℕ) : Fin n))) := by
        rw [h_t_val (r₀ - 1) le_rfl (by omega)]
        obtain ⟨u, hu⟩ := hd_odd
        obtain ⟨v, hv⟩ := hr₀_odd
        exact ⟨u + 1 - v, by omega⟩
      exact hno (a + ((r₀ - 1 : ℕ) : Fin n)) hs_ev ht_ev
  · intro hev_sp i hsev htev
    let s := leftDistToRight π i
    let t := rightDistToLeft π i
    have hs1 : 1 ≤ s := hreg.leftDistToRight_pos i
    have ht1 : 1 ≤ t := hreg.rightDistToLeft_pos i
    have hs2 : 2 ≤ s := by
      rcases eq_or_lt_of_le hs1 with h1 | h2
      · dsimp [s] at h1
        rw [← h1] at hsev
        exact absurd hsev (by decide)
      · exact h2
    have ht2 : 2 ≤ t := by
      rcases eq_or_lt_of_le ht1 with h1 | h2
      · dsimp [t] at h1
        rw [← h1] at htev
        exact absurd htev (by decide)
      · exact h2
    let a : Fin n := i - (s : Fin n)
    have haR : π a = .right := hreg.apply_sub_leftDistToRight i
    have ha1L : π (a + 1) = .left := by
      have heq : a + 1 = i - ((s - 1 : ℕ) : Fin n) := by
        dsimp [a]
        rw [eq_sub_iff_add_eq, add_assoc]
        have h1 : (1 : Fin n) + ((s - 1 : ℕ) : Fin n) = (s : Fin n) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
          exact congrArg Nat.cast (by omega)
        rw [h1, sub_add_cancel]
      rw [heq]
      exact apply_sub_of_lt_leftDistToRight (by omega) (by omega)
    have ha_pair : IsNaturalPair π a := ⟨haR, ha1L⟩
    have hd_eq : nextNaturalPairDist π a = s + t - 1 := by
      rw [nextNaturalPairDist_eq_iff (by omega)]
      refine ⟨?_, fun k hk1 hkd ⟨hkR, hkL⟩ ↦ ?_⟩
      · have heq1 : a + ((s + t - 1 : ℕ) : Fin n) = i + ((t - 1 : ℕ) : Fin n) := by
          dsimp [a]
          have hst : s + t - 1 = s + (t - 1) := by omega
          rw [hst, Nat.cast_add, ← add_assoc, sub_add_cancel]
        have heq2 : a + ((s + t - 1 : ℕ) : Fin n) + 1 = i + (t : Fin n) := by
          rw [heq1, add_assoc]
          have h1 : ((t - 1 : ℕ) : Fin n) + 1 = (t : Fin n) := by
            rw [add_comm _ 1, ← Nat.cast_one, ← Nat.cast_add]
            exact congrArg Nat.cast (by omega)
          rw [h1]
        rw [heq1] at heq2
        rw [isNaturalPair_iff, heq1, heq2]
        exact ⟨apply_add_of_lt_rightDistToLeft (by omega) (by omega),
          hreg.apply_add_rightDistToLeft i⟩
      · by_cases hks : k ≤ s - 1
        · have heq : a + (k : Fin n) = i - ((s - k : ℕ) : Fin n) := by
            dsimp [a]
            rw [eq_sub_iff_add_eq, add_assoc]
            have h1 : (k : Fin n) + ((s - k : ℕ) : Fin n) = (s : Fin n) := by
              rw [← Nat.cast_add]
              exact congrArg Nat.cast (by omega)
            rw [h1, sub_add_cancel]
          rw [heq] at hkR
          have hL := apply_sub_of_lt_leftDistToRight (π := π) (i := i) (by omega : 1 ≤ s - k)
            (by omega : s - k < s)
          exact absurd (hL.symm.trans hkR) (by decide)
        · have heq2 : a + (k : Fin n) + 1 = i + ((k + 1 - s : ℕ) : Fin n) := by
            dsimp [a]
            rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_assoc]
            have h1 : (k : Fin n) + 1 = ((k + 1 - s : ℕ) : Fin n) + (s : Fin n) := by
              rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]
              exact congrArg Nat.cast (by omega)
            rw [h1, add_assoc]
          rw [heq2] at hkL
          have hR := apply_add_of_lt_rightDistToLeft (π := π) (i := i) (by omega : 1 ≤ k + 1 - s)
            (by omega : k + 1 - s < t)
          exact absurd (hR.symm.trans hkL) (by decide)
    have hgap_even : Even (naturalPairGap π a) := hev_sp a ha_pair
    rw [naturalPairGap_def, hd_eq] at hgap_even
    obtain ⟨u, hu⟩ := hsev
    obtain ⟨v, hv⟩ := htev
    obtain ⟨w, hw⟩ := hgap_even
    omega

end EvenSpacingPerfection

/-! ### 2. Expected number of stable matchings (`prop:stable` discussion, line 294) -/

section ExpectedStableCount

/-- Expected number of stable matchings on an `n`-person circular table under uniformly random
preferences $\pi \in \Pi_n$: `1` for `n = 1` or `n = 2`, `1 + (1 / 2) ^ (n - 1)` for even `n ≥ 4`,
and `1 - (1 / 2) ^ (n - 1)` for odd `n ≥ 3`. -/
noncomputable def expectedNumStableMatchings (n : ℕ) [NeZero n] : ℝ :=
  (∑ π : PrefProfile n, (Fintype.card {μ : TableMatching n // IsStable π μ} : ℝ)) / (2 : ℝ) ^ n

private lemma expectedNumStableMatchings_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    expectedNumStableMatchings a = expectedNumStableMatchings b := by
  subst h
  rfl

/-- For `n = 1`, there is a unique profile and a unique stable matching, so the expected count is
`1`. -/
theorem expectedNumStableMatchings_one : expectedNumStableMatchings 1 = 1 := by
  simp only [expectedNumStableMatchings]
  have hcard : ∀ π : PrefProfile 1, Fintype.card {μ : TableMatching 1 // IsStable π μ} = 1 := by
    intro π
    rw [← Finset.card_univ, Finset.card_eq_one]
    refine ⟨⟨TableMatching.emptyMatching, isStable_fin_one_emptyMatching π⟩, ?_⟩
    ext ⟨μ, _⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    apply DFunLike.ext (g := TableMatching.emptyMatching)
    intro i
    exact Subsingleton.elim (μ i) (TableMatching.emptyMatching i)
  simp [hcard]

/-- For `n = 2`, every preference profile has a unique stable matching (`0 ↔ 1`), so the expected
count is `1`. -/
theorem expectedNumStableMatchings_two : expectedNumStableMatchings 2 = 1 := by
  simp only [expectedNumStableMatchings, card_isStable_fin_two, Nat.cast_one, Finset.sum_const,
    Finset.card_univ, card_prefProfile, nsmul_eq_mul, mul_one]
  norm_num

/-- Exact closed form for `expectedNumStableMatchings (2 * m)` for any `2 ≤ m` (`2 * m ≥ 4`). -/
theorem expectedNumStableMatchings_two_mul (m : ℕ) [NeZero (2 * m)] (hm : 2 ≤ m) :
    expectedNumStableMatchings (2 * m) = 1 + (1 / 2 : ℝ) ^ (2 * m - 1) := by
  rw [expectedNumStableMatchings]
  have hterm : ∀ π : PrefProfile (2 * m),
      (Fintype.card {μ : TableMatching (2 * m) // IsStable π μ} : ℝ) =
        1 + if IsIrregular π then 1 else 0 := by
    intro π
    by_cases hreg : IsRegular π
    · have hirr : ¬ IsIrregular π := fun h ↦ h hreg
      have h1 : Fintype.card {μ : TableMatching (2 * m) // IsStable π μ} = 1 := by
        rw [← Finset.card_univ, Finset.card_eq_one]
        refine ⟨⟨uniqueStableMatching π hreg, isStable_uniqueStableMatching hreg⟩, ?_⟩
        ext ⟨μ, hst⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (eq_uniqueStableMatching_of_isStable hreg hst)
      simp [hirr, h1]
    · have hirr : IsIrregular π := hreg
      have h2 := card_isStable_of_isIrregular_of_two_mul hm hirr
      simp [hirr, h2]
      norm_num
  have hsum_irr : (Finset.univ.filter (fun π : PrefProfile (2 * m) ↦ IsIrregular π)).card = 2 := by
    rw [Finset.card_eq_two]
    refine ⟨fun _ ↦ .right, fun _ ↦ .left, ?_, ?_⟩
    · intro h
      have : (fun _ : Fin (2 * m) ↦ PrefDir.right) 0 = (fun _ : Fin (2 * m) ↦ PrefDir.left) 0 :=
        congrFun h 0
      cases this
    · ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isIrregular_iff,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp (fun hR ↦ funext hR) (fun hL ↦ funext hL),
        fun h ↦ h.imp (fun hR i ↦ by rw [hR]) (fun hL i ↦ by rw [hL])⟩
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    card_prefProfile, hsum_irr, nsmul_eq_mul, mul_one]
  push_cast
  have hpow : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
  rw [hpow]
  have hne : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]
  ring_nf
  rw [← mul_pow]
  norm_num

/-- Exact closed form for `expectedNumStableMatchings (2 * m + 1)` for any `1 ≤ m`. -/
theorem expectedNumStableMatchings_two_mul_add_one (m : ℕ) (hm : 1 ≤ m) :
    expectedNumStableMatchings (2 * m + 1) = 1 - (1 / 2 : ℝ) ^ (2 * m) := by
  rw [expectedNumStableMatchings]
  have hterm : ∀ π : PrefProfile (2 * m + 1),
      (Fintype.card {μ : TableMatching (2 * m + 1) // IsStable π μ} : ℝ) =
        1 - if IsIrregular π then 1 else 0 := by
    intro π
    by_cases hreg : IsRegular π
    · have hirr : ¬ IsIrregular π := fun h ↦ h hreg
      have h1 : Fintype.card {μ : TableMatching (2 * m + 1) // IsStable π μ} = 1 := by
        rw [← Finset.card_univ, Finset.card_eq_one]
        refine ⟨⟨uniqueStableMatching π hreg, isStable_uniqueStableMatching hreg⟩, ?_⟩
        ext ⟨μ, hst⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (eq_uniqueStableMatching_of_isStable hreg hst)
      simp [hirr, h1]
    · have hirr : IsIrregular π := hreg
      have hno := not_exists_isStable_of_isIrregular_of_odd hirr ⟨m, rfl⟩ (by omega)
      have h0 : Fintype.card {μ : TableMatching (2 * m + 1) // IsStable π μ} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨μ, hst⟩ ↦ hno ⟨μ, hst⟩⟩
      simp [hirr, h0]
  have hsum_irr :
      (Finset.univ.filter (fun π : PrefProfile (2 * m + 1) ↦ IsIrregular π)).card = 2 := by
    rw [Finset.card_eq_two]
    refine ⟨fun _ ↦ .right, fun _ ↦ .left, ?_, ?_⟩
    · intro h
      have : (fun _ : Fin (2 * m + 1) ↦ PrefDir.right) 0 =
          (fun _ : Fin (2 * m + 1) ↦ PrefDir.left) 0 := congrFun h 0
      cases this
    · ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isIrregular_iff,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp (fun hR ↦ funext hR) (fun hL ↦ funext hL),
        fun h ↦ h.imp (fun hR i ↦ by rw [hR]) (fun hL i ↦ by rw [hL])⟩
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    card_prefProfile, hsum_irr, nsmul_eq_mul, mul_one]
  push_cast
  have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by rw [pow_succ']
  rw [hpow]
  have hne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]
  ring_nf
  rw [← mul_pow]
  norm_num

/-- As the table size `n` grows, the expected number of stable matchings converges to `1`. -/
theorem tendsto_expectedNumStableMatchings :
    Tendsto (fun n : ℕ ↦ expectedNumStableMatchings (n + 1)) atTop (nhds 1) := by
  have h_lower : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have h_upper : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 / 2 : ℝ) ^ n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_lower h_upper (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases n with _ | _ | k
    · rw [expectedNumStableMatchings_one]; norm_num
    · rw [expectedNumStableMatchings_two]; norm_num
    · rcases Nat.even_or_odd (k + 3) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm2 : 2 ≤ m := by omega
        have hne : NeZero (2 * m) := ⟨by omega⟩
        rw [expectedNumStableMatchings_congr (show k + 3 = 2 * m by omega),
          expectedNumStableMatchings_two_mul m hm2]
        have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
        have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * m - 1) := by positivity
        linarith
      · have hm1 : 1 ≤ m := by omega
        rw [expectedNumStableMatchings_congr (show k + 3 = 2 * m + 1 by omega),
          expectedNumStableMatchings_two_mul_add_one m hm1]
        have hpow : k + 2 = 2 * m := by omega
        rw [hpow]
  · rcases n with _ | _ | k
    · rw [expectedNumStableMatchings_one]; norm_num
    · rw [expectedNumStableMatchings_two]; norm_num
    · rcases Nat.even_or_odd (k + 3) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm2 : 2 ≤ m := by omega
        have hne : NeZero (2 * m) := ⟨by omega⟩
        rw [expectedNumStableMatchings_congr (show k + 3 = 2 * m by omega),
          expectedNumStableMatchings_two_mul m hm2]
        have hpow : k + 2 = 2 * m - 1 := by omega
        rw [hpow]
      · have hm1 : 1 ≤ m := by omega
        rw [expectedNumStableMatchings_congr (show k + 3 = 2 * m + 1 by omega),
          expectedNumStableMatchings_two_mul_add_one m hm1]
        have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
        have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * m) := by positivity
        linarith

end ExpectedStableCount

end Papers.arxiv_2411_09716
