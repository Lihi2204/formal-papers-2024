module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.MultiClassModel
public import Papers.arxiv_2403_11443.SamplePath

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor

/-!
# Multi-Class Pathwise Invariants, Two-Class Reductions, and Cone Exit Coupling

This module establishes the pathwise invariants, two-class policy couplings, and cone-exit
decompositions for the multi-class `β`-LT policy from Section 3 of Banerjee, Erera, and Toriello
(`arXiv:2403.11443v1`, `_main.tex` lines 449–476, using the repaired upper threshold index
`β_{K - 1}` from `Errata.erratum_line471_repaired`) under standard Lean axioms:

- **Pathwise invariants & regret bounds**: `multiLtEvalList_invariants`,
  `multi_pathwise_regret_nonneg`, and `multi_pathwise_regret_le_mul_abs`.
- **Two-class reductions**: `multiLtEvalList_zero_eq_twoClass`,
  `multiPolicyRevenue_low_eq_hindsight`, and `multiPolicyRevenue_high_eq_hindsight`.
- **Cone-exit coupling**: `coneUpperPreSet`, `coneUpperPreSet_characterization`,
  `coneLower_coupling`, `coneUpper_coupling`, and `coneLower_samplePath_at_exit`.

## Main declarations

- `Papers.«arxiv-2403.11443».multiRegimeParams_cuts`,
  `Papers.«arxiv-2403.11443».multiLtEvalList_invariants`,
  `Papers.«arxiv-2403.11443».multi_pathwise_regret_nonneg`,
  `Papers.«arxiv-2403.11443».multi_pathwise_regret_le_mul_abs`.
- `Papers.«arxiv-2403.11443».multiLtEvalList_zero_eq_twoClass`,
  `Papers.«arxiv-2403.11443».multiPolicyRevenue_low_eq_hindsight`,
  `Papers.«arxiv-2403.11443».multiPolicyRevenue_high_eq_hindsight`.
- `Papers.«arxiv-2403.11443».hitGridRem`, `Papers.«arxiv-2403.11443».hitGridElapsed`,
  `Papers.«arxiv-2403.11443».coneUpperPreSet`,
  `Papers.«arxiv-2403.11443».coneUpperPreSet_characterization`,
  `Papers.«arxiv-2403.11443».coneLower_coupling`,
  `Papers.«arxiv-2403.11443».coneUpper_coupling`,
  `Papers.«arxiv-2403.11443».coneLower_samplePath_at_exit`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v1`), Section 3 (lines 449–476). Line 471 is formalized using the
  repaired threshold index `β_{K - 1}` (`β ⟨K - 2, _⟩` in 0-based indexing) from
  `Errata.erratum_line471_repaired`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Pathwise Invariants and Regret Bounds -/

/-- Structural cutoff bounds for `multiRegimeParams K β n μ T` when `2 < K`. -/
theorem multiRegimeParams_cuts {K : ℕ} (hK : 2 < K) (β : Fin (K - 1) → ℝ)
    (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    let p := multiRegimeParams K β n μ T
    p.2.2.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 + 1 ∧ p.2.2.1 + 1 < K := by
  rw [multiRegimeParams_def]; simp only [hK, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private def multiInvPred {K : ℕ} (cut n : ℕ) (cnt : Fin K → ℕ)
    (st : ℕ × ℤ × (Fin K → ℕ)) : Prop :=
  st.1 = st.2.1.toNat ∧ (∀ i, st.2.2 i ≤ cnt i) ∧ (∑ i : Fin K, st.2.2 i) ≤ n ∧
    (∀ i : Fin K, cut + 1 < (i : ℕ) → st.2.2 i = 0) ∧
    (0 ≤ st.2.1 → (∀ i : Fin K, (i : ℕ) ≤ cut → st.2.2 i = cnt i) ∧
      (∑ i : Fin K, (st.2.2 i : ℤ)) + st.2.1 = n) ∧
    (st.2.1 < 0 → (∑ i : Fin K, st.2.2 i) = n ∧
      (∑ i : Fin K, if (i : ℕ) ≤ cut then cnt i - st.2.2 i else 0) ≤ (-st.2.1).toNat)

private theorem multiInv_accept {K : ℕ} {cut n : ℕ} {cnt : Fin K → ℕ}
    {p : ℕ} {z : ℤ} {a : Fin K → ℕ} (h : multiInvPred cut n cnt (p, z, a))
    (hp : 0 < p) (c : Fin K) (hc : (c : ℕ) ≤ cut + 1) :
    multiInvPred cut n (fun i ↦ cnt i + if c = i then 1 else 0)
      (p - 1, z - 1, Function.update a c (a c + 1)) := by
  rcases h with ⟨hpz, hle, hsum, hzero, hpos, hneg⟩
  dsimp only at hpz hle hsum hzero hpos hneg
  have hsum_upd : ∑ i : Fin K, Function.update a c (a c + 1) i = (∑ i : Fin K, a i) + 1 := by
    have hpt (i : Fin K) :
        Function.update a c (a c + 1) i = a i + (if i = c then 1 else 0) := by
      by_cases hi : i = c <;> simp [hi]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hsum_updZ : (∑ i : Fin K, (Function.update a c (a c + 1) i : ℤ)) =
      (∑ i : Fin K, (a i : ℤ)) + 1 := by exact_mod_cast hsum_upd
  have hz1 : 0 ≤ z - 1 := by omega
  obtain ⟨hpos1, hpos2⟩ := hpos (by omega)
  refine ⟨by dsimp only; omega, fun i ↦ ?_, ?_, fun i hi ↦ ?_, fun _ ↦ ⟨fun i hi ↦ ?_, ?_⟩,
    fun hlt ↦ absurd hlt (not_lt.mpr hz1)⟩
  · by_cases hic : c = i
    · subst hic; simp only [Function.update_self, ↓reduceIte]
      exact Nat.add_le_add_right (hle c) 1
    · simp only [hic, Function.update_of_ne (Ne.symm hic), ↓reduceIte, add_zero]; exact hle i
  · dsimp only; rw [hsum_upd]
    have hcast : ((∑ i : Fin K, a i : ℕ) : ℤ) = ∑ i : Fin K, (a i : ℤ) := Nat.cast_sum _ _
    omega
  · simp [show i ≠ c from fun he ↦ by rw [he] at hi; omega, hzero i hi]
  · by_cases hic : i = c
    · subst hic; simp [hpos1 i hi]
    · simp [hic, show c ≠ i from fun h ↦ hic h.symm, hpos1 i hi]
  · dsimp only; rw [hsum_updZ]; omega

private theorem multiInv_drop {K : ℕ} {cut n : ℕ} {cnt : Fin K → ℕ}
    {p : ℕ} {z : ℤ} {a : Fin K → ℕ} (h : multiInvPred cut n cnt (p, z, a))
    (hp0 : ¬ 0 < p) (c : Fin K) :
    multiInvPred cut n (fun i ↦ cnt i + if c = i then 1 else 0) (0, z - 1, a) := by
  rcases h with ⟨hpz, hle, hsum, hzero, hpos, hneg⟩
  dsimp only at hpz hle hsum hzero hpos hneg
  have hsum_n : ∑ i : Fin K, a i = n := by
    rcases lt_or_ge z 0 with hlt | heq
    · exact (hneg hlt).1
    · have hz0 : z = 0 := by omega
      have h2 := (hpos heq).2; rw [hz0, add_zero] at h2
      exact_mod_cast (by simpa [Nat.cast_sum] using h2 : ((∑ i : Fin K, a i : ℕ) : ℤ) = n)
  have hrej : (∑ i : Fin K, if (i : ℕ) ≤ cut then
      (cnt i + if c = i then 1 else 0) - a i else 0) ≤
      (∑ i : Fin K, if (i : ℕ) ≤ cut then cnt i - a i else 0) + 1 := by
    have hpt (i : Fin K) :
        (if (i : ℕ) ≤ cut then (cnt i + if c = i then 1 else 0) - a i else 0) ≤
          (if (i : ℕ) ≤ cut then cnt i - a i else 0) + (if i = c then 1 else 0) := by
      have hi := hle i
      by_cases he : c = i
      · subst he; by_cases hc : (c : ℕ) ≤ cut <;> simp [hc]; omega
      · have hne : i ≠ c := fun h ↦ he h.symm
        by_cases hc : (i : ℕ) ≤ cut <;> simp [hc, he, hne]
    exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp)
  refine ⟨by dsimp only; omega, fun i ↦ (hle i).trans (Nat.le_add_right _ _), hsum, hzero,
    fun hz ↦ by dsimp only at hz; omega, fun _ ↦ ⟨hsum_n, ?_⟩⟩
  dsimp only
  rcases lt_or_ge z 0 with hlt | heq
  · have h2 := (hneg hlt).2; omega
  · have hzero_rej : (∑ i : Fin K, if (i : ℕ) ≤ cut then cnt i - a i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : (i : ℕ) ≤ cut
        · simp [hi, (hpos heq).1 i hi]
        · simp [hi]
    omega

private theorem multiInv_skip {K : ℕ} {cut n : ℕ} {cnt : Fin K → ℕ}
    {st : ℕ × ℤ × (Fin K → ℕ)} (h : multiInvPred cut n cnt st)
    (c : Fin K) (hc : ¬ (c : ℕ) ≤ cut) :
    multiInvPred cut n (fun i ↦ cnt i + if c = i then 1 else 0) st := by
  rcases h with ⟨hpz, hle, hsum, hzero, hpos, hneg⟩
  refine ⟨hpz, fun i ↦ (hle i).trans (Nat.le_add_right _ _), hsum, hzero, fun hz ↦ ?_,
    fun hz ↦ ?_⟩
  · refine ⟨fun i hi ↦ ?_, (hpos hz).2⟩
    simp [show c ≠ i from fun hci ↦ hc (hci ▸ hi), (hpos hz).1 i hi]
  · refine ⟨(hneg hz).1, (le_of_eq ?_).trans (hneg hz).2⟩
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : (i : ℕ) ≤ cut
      · simp [hi, show c ≠ i from fun hci ↦ hc (hci ▸ hi)]
      · simp [hi]

/-- Exact pathwise invariants of `multiLtEvalList T U preCut cut β_cut n events`. -/
theorem multiLtEvalList_invariants {K : ℕ} (T U : ℝ≥0) {preCut cut : ℕ}
    (hcut : cut ≤ preCut) (hpre : preCut ≤ cut + 1) (β_cut : ℝ) (n : ℕ)
    (events : List (ℝ≥0 × Fin K)) :
    let res := multiLtEvalList T U preCut cut β_cut n events
    let cnt (i : Fin K) := (events.filter (fun ev ↦ decide (ev.2 = i))).length
    res.1 = res.2.1.toNat ∧ (∀ i, res.2.2 i ≤ cnt i) ∧ (∑ i : Fin K, res.2.2 i) ≤ n ∧
      (∀ i : Fin K, cut + 1 < (i : ℕ) → res.2.2 i = 0) ∧
      (0 ≤ res.2.1 → (∀ i : Fin K, (i : ℕ) ≤ cut → res.2.2 i = cnt i) ∧
        (∑ i : Fin K, (res.2.2 i : ℤ)) + res.2.1 = n) ∧
      (res.2.1 < 0 → (∑ i : Fin K, res.2.2 i) = n ∧
        (∑ i : Fin K, if (i : ℕ) ≤ cut then cnt i - res.2.2 i else 0) ≤ (-res.2.1).toNat) := by
  change multiInvPred cut n (fun i ↦ (events.filter (fun ev ↦ decide (ev.2 = i))).length)
    (multiLtEvalList T U preCut cut β_cut n events)
  induction events using List.reverseRecOn with
  | nil => simp [multiLtEvalList_def, multiInvPred]
  | append_singleton xs ev ih =>
    rw [multiLtEvalList_def, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [multiLtEvalList_def] at ih
    have hcnt (i : Fin K) : ((xs ++ [ev]).filter (fun x ↦ decide (x.2 = i))).length =
        (xs.filter (fun x ↦ decide (x.2 = i))).length + (if ev.2 = i then 1 else 0) := by
      rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases h : ev.2 = i <;> simp [h]
    simp_rw [hcnt]; rw [Int.toNat_natCast] at ih ⊢
    generalize xs.foldl (multiLtStep T U preCut cut β_cut) (n, (n : ℤ), fun _ ↦ 0) = st at ih ⊢
    rcases st with ⟨p, z, a⟩; rcases ev with ⟨v, c⟩; rw [multiLtStep_def]; dsimp only
    by_cases hv : v ≤ U
    · simp only [hv, ↓reduceIte]
      by_cases hc : (c : ℕ) ≤ preCut
      · simp only [hc, ↓reduceIte]
        by_cases hp : 0 < p
        · simp only [hp, ↓reduceIte]; exact multiInv_accept ih hp c (hc.trans hpre)
        · simp only [hp, ↓reduceIte]; exact multiInv_drop ih hp c
      · simp only [hc, ↓reduceIte]; exact multiInv_skip ih c (fun hle ↦ hc (hle.trans hcut))
    · simp only [hv, ↓reduceIte]
      by_cases hc1 : (c : ℕ) ≤ cut
      · simp only [hc1, ↓reduceIte]
        by_cases hp : 0 < p
        · simp only [hp, ↓reduceIte]; exact multiInv_accept ih hp c (by omega)
        · simp only [hp, ↓reduceIte]; exact multiInv_drop ih hp c
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : (c : ℕ) = cut + 1
        · simp only [hc2, ↓reduceIte]
          split_ifs with hcond
          · exact multiInv_accept ih hcond.1 c (by omega)
          · exact multiInv_skip ih c hc1
        · simp only [hc2, ↓reduceIte]; exact multiInv_skip ih c hc1

/-- Pathwise regret of the multi-class `β`-LT policy is non-negative for antitone non-negative
prices `p` and `2 < K`. -/
theorem multi_pathwise_regret_nonneg {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) (β : Fin (K - 1) → ℝ)
    (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    0 ≤ multiHindsightRevenue K p n μ T - multiPolicyRevenue K p β n μ T := by
  obtain ⟨hcut, hpre, _⟩ := multiRegimeParams_cuts hK β n μ T
  have hinv := multiLtEvalList_invariants T (multiRegimeParams K β n μ T).1 hcut hpre
    (multiRegimeParams K β n μ T).2.2.2 n (multiArrivalEvents K μ T)
  simp_rw [length_filter_multiArrivalEvents] at hinv
  rw [multiPolicyRevenue_def, multiLTPolicy_def]; dsimp only
  exact sub_nonneg.mpr (multiHindsightRevenue_optimal hp_nn hp_anti n μ T hinv.2.1 hinv.2.2.1)

/-- Pathwise regret of the multi-class `β`-LT policy is bounded above by `p₀ * |finalExtInv|`. -/
theorem multi_pathwise_regret_le_mul_abs {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) (β : Fin (K - 1) → ℝ)
    (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    multiHindsightRevenue K p n μ T - multiPolicyRevenue K p β n μ T ≤
      p ⟨0, by omega⟩ * |((multiLTPolicy K β n μ T).2.1 : ℝ)| := by
  obtain ⟨hcut, hpre, _⟩ := multiRegimeParams_cuts hK β n μ T
  set cut := (multiRegimeParams K β n μ T).2.2.1
  set res := multiLTPolicy K β n μ T
  have hres_eq : res = multiLtEvalList T (multiRegimeParams K β n μ T).1
      (multiRegimeParams K β n μ T).2.1 cut (multiRegimeParams K β n μ T).2.2.2 n
      (multiArrivalEvents K μ T) := by dsimp [res]; rw [multiLTPolicy_def]
  have hinv := multiLtEvalList_invariants T (multiRegimeParams K β n μ T).1 hcut hpre
    (multiRegimeParams K β n μ T).2.2.2 n (multiArrivalEvents K μ T)
  rw [← hres_eq] at hinv
  simp_rw [length_filter_multiArrivalEvents] at hinv
  rcases hinv with ⟨_, hle, _, hzero, hpos, hneg⟩
  set h := multiHindsightCounts K n μ T
  obtain ⟨hh_arr, hh_cap⟩ := multiHindsightCounts_feasible K n μ T
  have hD : ∀ m : ℕ, m ≤ K → (∑ i : Fin K,
      if (i : ℕ) < m then (h i : ℝ) - (res.2.2 i : ℝ) else 0) ≤ |(res.2.1 : ℝ)| := by
    intro m hm
    rcases le_or_gt 0 res.2.1 with hz | hz
    · obtain ⟨hpos1, hpos2⟩ := hpos hz
      rw [abs_of_nonneg (Int.cast_nonneg hz)]
      by_cases hm_le : m ≤ cut + 1
      · refine (Finset.sum_le_sum (g := fun _ ↦ (0 : ℝ)) fun i _ ↦ ?_).trans
          (by rw [Finset.sum_const_zero]; exact Int.cast_nonneg hz)
        by_cases hi : (i : ℕ) < m
        · simp only [hi, ↓reduceIte, hpos1 i (by omega), sub_nonpos, Nat.cast_le]
          exact hh_arr i
        · simp [hi]
      · have hle_n : (∑ i : Fin K, if (i : ℕ) < m then (h i : ℝ) else 0) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.sum_le_sum fun i _ ↦ by
            split_ifs <;> [exact le_rfl; exact Nat.zero_le _]).trans hh_cap
        have ha_eq : (∑ i : Fin K, if (i : ℕ) < m then (res.2.2 i : ℝ) else 0) =
            ∑ i : Fin K, (res.2.2 i : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : (i : ℕ) < m
          · simp [hi]
          · simp only [hi, ↓reduceIte]; exact_mod_cast (hzero i (by omega)).symm
        have hsumR : (∑ i : Fin K, (res.2.2 i : ℝ)) + (res.2.1 : ℝ) = (n : ℝ) := by
          exact_mod_cast hpos2
        have hite (i : Fin K) : (if (i : ℕ) < m then (h i : ℝ) - (res.2.2 i : ℝ) else 0) =
            (if (i : ℕ) < m then (h i : ℝ) else 0) -
              (if (i : ℕ) < m then (res.2.2 i : ℝ) else 0) := by
          by_cases hi : (i : ℕ) < m <;> simp [hi]
        simp_rw [hite, Finset.sum_sub_distrib]; linarith
    · obtain ⟨hneg1, hneg2⟩ := hneg hz
      rw [abs_of_neg (Int.cast_lt_zero.mpr hz)]
      by_cases hm_le : m ≤ cut + 1
      · have hpt (i : Fin K) :
            (if (i : ℕ) < m then (h i : ℝ) - (res.2.2 i : ℝ) else 0) ≤
              if (i : ℕ) ≤ cut then (arrivalCount (μ i) T : ℝ) - (res.2.2 i : ℝ) else 0 := by
          by_cases hi : (i : ℕ) < m
          · simp only [hi, show (i : ℕ) ≤ cut by omega, ↓reduceIte]
            exact sub_le_sub_right (Nat.cast_le.mpr (hh_arr i)) _
          · by_cases hic : (i : ℕ) ≤ cut <;>
              simp [hi, hic, sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr (hle i))]
        have hcast_le : ((∑ i : Fin K, if (i : ℕ) ≤ cut then
            arrivalCount (μ i) T - res.2.2 i else 0 : ℕ) : ℝ) ≤ ((-res.2.1).toNat : ℝ) :=
          Nat.cast_le.mpr hneg2
        simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] at hcast_le
        have hcast_sub (i : Fin K) : (if (i : ℕ) ≤ cut then
            ((arrivalCount (μ i) T - res.2.2 i : ℕ) : ℝ) else 0) =
            if (i : ℕ) ≤ cut then (arrivalCount (μ i) T : ℝ) - (res.2.2 i : ℝ) else 0 := by
          by_cases hic : (i : ℕ) ≤ cut <;> simp [hic, Nat.cast_sub (hle i)]
        simp_rw [hcast_sub] at hcast_le
        have htoNat : ((-res.2.1).toNat : ℝ) = -(res.2.1 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -res.2.1)
        exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans (hcast_le.trans_eq htoNat)
      · have hle_n : (∑ i : Fin K, if (i : ℕ) < m then (h i : ℝ) else 0) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.sum_le_sum fun i _ ↦ by
            split_ifs <;> [exact le_rfl; exact Nat.zero_le _]).trans hh_cap
        have ha_eq : (∑ i : Fin K, if (i : ℕ) < m then (res.2.2 i : ℝ) else 0) = (n : ℝ) := by
          have hs : (∑ i : Fin K, if (i : ℕ) < m then (res.2.2 i : ℝ) else 0) =
              ∑ i : Fin K, (res.2.2 i : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : (i : ℕ) < m
            · simp [hi]
            · simp [hi, hzero i (by omega)]
          rw [hs]; exact_mod_cast hneg1
        have hite (i : Fin K) : (if (i : ℕ) < m then (h i : ℝ) - (res.2.2 i : ℝ) else 0) =
            (if (i : ℕ) < m then (h i : ℝ) else 0) -
              (if (i : ℕ) < m then (res.2.2 i : ℝ) else 0) := by
          by_cases hi : (i : ℕ) < m <;> simp [hi]
        simp_rw [hite, Finset.sum_sub_distrib]
        have hzR : (res.2.1 : ℝ) < 0 := Int.cast_lt_zero.mpr hz
        linarith
  have habel := abel_sum_antitone_le (by omega : 0 < K) hp_nn hp_anti
    (fun i ↦ (h i : ℝ) - (res.2.2 i : ℝ)) |(res.2.1 : ℝ)| hD
  have hsub : multiHindsightRevenue K p n μ T - multiPolicyRevenue K p β n μ T =
      ∑ i : Fin K, p i * ((h i : ℝ) - (res.2.2 i : ℝ)) := by
    rw [multiHindsightRevenue_def, multiPolicyRevenue_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hsub ▸ habel

/-! ### 2. Two-Class Reductions and Low/High Hindsight Optimality -/

private def projState {K : ℕ} (I : Finset (Fin K)) (c : Fin K)
    (st : ℕ × ℤ × (Fin K → ℕ)) : ℕ × ℤ × ℕ × ℕ :=
  (st.1, st.2.1, ∑ i ∈ I, st.2.2 i, st.2.2 c)

private theorem foldl_multiLtStep_zero_proj {K : ℕ} (T : ℝ≥0) {cut : ℕ} (hcutK : cut + 1 < K)
    (β_cut : ℝ) (L : List (ℝ≥0 × Fin K)) (hL : ∀ ev ∈ L, 0 < ev.1)
    (st : ℕ × ℤ × (Fin K → ℕ)) :
    let I : Finset (Fin K) := Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ cut)
    let c : Fin K := ⟨cut + 1, hcutK⟩
    projState I c (L.foldl (multiLtStep T 0 cut cut β_cut) st) =
      ((L.filter (fun ev ↦ decide (ev.2 ∈ I ∨ ev.2 ∈ ({c} : Finset (Fin K))))).map
        (fun ev ↦ (ev.1, decide (ev.2 ∈ I)))).foldl (ltStep β_cut T) (projState I c st) := by
  intro I c; induction L generalizing st with
  | nil => rfl
  | cons ev rest ih =>
    have h0 : 0 < ev.1 := hL ev List.mem_cons_self
    have hrest : ∀ x ∈ rest, 0 < x.1 := fun x hx ↦ hL x (List.mem_cons_of_mem ev hx)
    have hnot_le0 : ¬ ev.1 ≤ 0 := not_le.mpr h0
    have hc_not_I : c ∉ I := by simp [I, c]
    rcases ev with ⟨v, k⟩; rw [List.foldl_cons, ih hrest (multiLtStep T 0 cut cut β_cut st (v, k))]
    by_cases hkI : k ∈ I
    · have hk_le : (k : ℕ) ≤ cut := (Finset.mem_filter.mp hkI).2
      have hkc : k ≠ c := fun h ↦ hc_not_I (h ▸ hkI)
      have hflt : ((v, k) :: rest).filter
          (fun x ↦ decide (x.2 ∈ I ∨ x.2 ∈ ({c} : Finset (Fin K)))) =
          (v, k) :: rest.filter (fun x ↦ decide (x.2 ∈ I ∨ x.2 ∈ ({c} : Finset (Fin K)))) := by
        simp [hkI]
      rw [hflt, List.map_cons, List.foldl_cons, decide_eq_true hkI, multiLtStep_def, ltStep_def]
      simp only [hnot_le0, hk_le, ↓reduceIte]
      have hproj : projState I c (if 0 < st.1 then
            (st.1 - 1, st.2.1 - 1, Function.update st.2.2 k (st.2.2 k + 1))
            else (0, st.2.1 - 1, st.2.2)) =
          if 0 < st.1 then (st.1 - 1, st.2.1 - 1, (∑ i ∈ I, st.2.2 i) + 1, st.2.2 c)
          else (0, st.2.1 - 1, ∑ i ∈ I, st.2.2 i, st.2.2 c) := by
        split_ifs with hp
        · simp only [projState, Function.update_apply, hkc.symm, ↓reduceIte, Prod.mk.injEq,
            true_and, and_true]
          have hpt (i : Fin K) : (if i = k then st.2.2 k + 1 else st.2.2 i) =
              st.2.2 i + (if i = k then 1 else 0) := by by_cases h : i = k <;> simp [h]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [hkI]
        · rfl
      rw [hproj]; rfl
    · by_cases hkc : k = c
      · subst hkc
        have hflt : ((v, c) :: rest).filter
            (fun x ↦ decide (x.2 ∈ I ∨ x.2 ∈ ({c} : Finset (Fin K)))) =
            (v, c) :: rest.filter (fun x ↦ decide (x.2 ∈ I ∨ x.2 ∈ ({c} : Finset (Fin K)))) := by
          simp
        rw [hflt, List.map_cons, List.foldl_cons, decide_eq_false hkI, multiLtStep_def, ltStep_def]
        simp only [hnot_le0, show (c : ℕ) = cut + 1 from rfl, Nat.not_succ_le_self,
          Bool.false_eq_true, ↓reduceIte]
        have hproj : projState I c
            (if 0 < st.1 ∧ β_cut * ((T : ℝ) - (v : ℝ)) ≤ (st.2.1 : ℝ) then
              (st.1 - 1, st.2.1 - 1, Function.update st.2.2 c (st.2.2 c + 1)) else st) =
            if 0 < st.1 ∧ β_cut * ((T : ℝ) - (v : ℝ)) ≤ (st.2.1 : ℝ) then
              (st.1 - 1, st.2.1 - 1, ∑ i ∈ I, st.2.2 i, st.2.2 c + 1)
            else projState I c st := by
          split_ifs with hcond
          · simp only [projState, Function.update_apply, ↓reduceIte, Prod.mk.injEq, true_and,
              and_true]
            exact Finset.sum_congr rfl fun i hi ↦ by simp [show i ≠ c from fun h ↦ hkI (h ▸ hi)]
          · rfl
        rw [hproj]; rfl
      · have hk_nle : ¬ (k : ℕ) ≤ cut := fun h ↦ hkI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hk_ne : (k : ℕ) ≠ cut + 1 := fun h ↦ hkc (Fin.ext h)
        have hflt : ((v, k) :: rest).filter
            (fun x ↦ decide (x.2 ∈ I ∨ x.2 ∈ ({c} : Finset (Fin K)))) =
            rest.filter (fun x ↦ decide (x.2 ∈ I ∨ x.2 ∈ ({c} : Finset (Fin K)))) := by
          simp [hkI, hkc]
        rw [hflt, multiLtStep_def]; simp only [hnot_le0, hk_nle, hk_ne, ↓reduceIte]

/-- Coupling between zero-switch `multiLtEvalList` and two-class `ltEvalList` on simple
configurations. -/
theorem multiLtEvalList_zero_eq_twoClass {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {cut : ℕ} (hcutK : cut + 1 < K)
    (β_cut : ℝ) (z₀ : ℤ) (T : ℝ≥0) :
    let I : Finset (Fin K) := Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ cut)
    let c : Fin K := ⟨cut + 1, hcutK⟩
    let res := multiLtEvalList T 0 cut cut β_cut z₀ (multiArrivalEvents K μ T)
    (res.1, res.2.1, ∑ i ∈ I, res.2.2 i, res.2.2 c) =
      ltEvalList β_cut T z₀ (arrivalEvents (∑ i ∈ I, μ i) (μ c) T) := by
  intro I c res
  have hL : ∀ ev ∈ multiArrivalEvents K μ T, 0 < ev.1 := fun ev hev ↦
    ((mem_multiArrivalEvents_iff hcfg T ev).mp hev).1.1
  have hfold := foldl_multiLtStep_zero_proj T hcutK β_cut (multiArrivalEvents K μ T) hL
    (z₀.toNat, z₀, fun _ ↦ 0)
  have hc_not_I : c ∉ I := Finset.mem_filter.not.mpr (by dsimp [I, c]; omega)
  have hmap := map_filter_multiArrivalEvents_eq_arrivalEvents hcfg
    (Finset.disjoint_singleton_right.mpr hc_not_I) T
  simp only [Finset.sum_singleton] at hmap
  dsimp only [res]; rw [multiLtEvalList_def, ltEvalList_def]
  have hp0 : projState I c (z₀.toNat, z₀, fun _ ↦ 0) = (z₀.toNat, z₀, 0, 0) := by
    simp [projState]
  have hproj_res : projState I c ((multiArrivalEvents K μ T).foldl
      (multiLtStep T 0 cut cut β_cut) (z₀.toNat, z₀, fun _ ↦ 0)) =
      (((multiArrivalEvents K μ T).foldl (multiLtStep T 0 cut cut β_cut)
        (z₀.toNat, z₀, fun _ ↦ 0)).1,
      ((multiArrivalEvents K μ T).foldl (multiLtStep T 0 cut cut β_cut)
        (z₀.toNat, z₀, fun _ ↦ 0)).2.1,
      ∑ i ∈ I, ((multiArrivalEvents K μ T).foldl (multiLtStep T 0 cut cut β_cut)
        (z₀.toNat, z₀, fun _ ↦ 0)).2.2 i,
      ((multiArrivalEvents K μ T).foldl (multiLtStep T 0 cut cut β_cut)
        (z₀.toNat, z₀, fun _ ↦ 0)).2.2 c) := rfl
  rw [← hproj_res, hfold, hp0, hmap]

/-- When the sample path stays strictly below `β₀ * t` on `(0, T]`, `multiPolicyRevenue` in the
low regime equals `multiHindsightRevenue`. -/
theorem multiPolicyRevenue_low_eq_hindsight {K : ℕ} (hK : 2 < K)
    {μ : Fin K → Measure ℝ≥0} (hcfg : IsSimpleMultiClassConfig K μ)
    (p : Fin K → ℝ) (β : Fin (K - 1) → ℝ) {n : ℕ} {T : ℝ≥0}
    (hlow : (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ))
    (hbelow : ∀ t ∈ Set.Ioc 0 T,
      (n : ℝ) - (arrivalCount (μ ⟨0, by omega⟩) (T - t) : ℝ) < β ⟨0, by omega⟩ * (t : ℝ)) :
    multiPolicyRevenue K p β n μ T = multiHindsightRevenue K p n μ T := by
  have hT_pos : 0 < T := by
    by_contra! hT0; have h0 : T = 0 := le_bot_iff.mp hT0
    subst h0; simp only [NNReal.coe_zero, mul_zero] at hlow
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hβ_pos : 0 < β ⟨0, by omega⟩ := by
    have ht := hbelow T ⟨hT_pos, le_rfl⟩
    rw [tsub_self, arrivalCount_zero, Nat.cast_zero, sub_zero] at ht
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), NNReal.coe_pos.mpr hT_pos]
  have hinv_pos : 0 < 1 / (2 * β ⟨0, by omega⟩) := div_pos zero_lt_one (mul_pos two_pos hβ_pos)
  let t₀ : ℝ≥0 := min T ⟨1 / (2 * β ⟨0, by omega⟩), hinv_pos.le⟩
  have hn_le_N0 : n ≤ arrivalCount (μ ⟨0, by omega⟩) T := by
    have ht := hbelow t₀ ⟨lt_min hT_pos hinv_pos, min_le_left _ _⟩
    have hhalf : β ⟨0, by omega⟩ * (t₀ : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ_pos.le).trans_eq
        (by field_simp [hβ_pos.ne'])
    have hltZ : (n : ℤ) - (arrivalCount (μ ⟨0, by omega⟩) (T - t₀) : ℤ) < 1 := by
      exact_mod_cast (by linarith : (n : ℝ) - (arrivalCount (μ ⟨0, by omega⟩) (T - t₀) : ℝ) < 1)
    have _ := (isSimpleMultiClassConfig_iff.mp hcfg).1 ⟨0, by omega⟩
    have hle_sub : n ≤ arrivalCount (μ ⟨0, by omega⟩) (T - t₀) := by omega
    exact hle_sub.trans (arrivalCount_mono tsub_le_self)
  have hparams : multiRegimeParams K β n μ T = (0, 0, 0, β ⟨0, by omega⟩) := by
    rw [multiRegimeParams_def]; simp [hK, hlow]
  have hcfg2 := isSimpleDisjointConfig_finsetSum hcfg
    (I := ({⟨0, by omega⟩} : Finset (Fin K))) (J := ({⟨1, by omega⟩} : Finset (Fin K)))
    (Finset.disjoint_singleton.mpr (Fin.ne_of_val_ne Nat.zero_ne_one))
  simp only [Finset.sum_singleton] at hcfg2
  have hopt := hindsight_optimal_of_below_line hcfg2 1 0 (β ⟨0, by omega⟩) n T hbelow
  rw [policyRevenue_def, hindsightRevenue_def, hindsightOffline_def, one_mul, zero_mul, add_zero,
    one_mul, zero_mul, add_zero, min_eq_left hn_le_N0] at hopt
  have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : 0 + 1 < K) (β ⟨0, by omega⟩) n T
  have hI_eq : (Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ 0)) = {⟨0, by omega⟩} := by
    ext i; simp [Fin.ext_iff]
  simp only [hI_eq, Finset.sum_singleton] at hcpl
  have hpol_eq : (multiLTPolicy K β n μ T).2.2 ⟨0, by omega⟩ = n := by
    rw [multiLTPolicy_def, hparams]
    have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.2.1) hcpl
    dsimp only at h2
    rw [show (⟨0 + 1, by omega⟩ : Fin K) = ⟨1, by omega⟩ from rfl] at h2
    rw [h2]; exact_mod_cast hopt
  have hsum_le : ∑ i : Fin K, (multiLTPolicy K β n μ T).2.2 i ≤ n := by
    rw [multiLTPolicy_def, hparams]
    exact (multiLtEvalList_invariants T 0 le_rfl (Nat.le_succ 0) _ n _).2.2.1
  have ha_zero : ∀ i : Fin K, i ≠ ⟨0, by omega⟩ → (multiLTPolicy K β n μ T).2.2 i = 0 := by
    intro i hne
    have hle_sum := Finset.add_sum_erase Finset.univ (multiLTPolicy K β n μ T).2.2
      (Finset.mem_univ ⟨0, by omega⟩)
    rw [hpol_eq] at hle_sum
    have hsingle := Finset.single_le_sum (f := (multiLTPolicy K β n μ T).2.2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    omega
  have hh0 : multiHindsightCounts K n μ T ⟨0, by omega⟩ = n := by
    rw [multiHindsightCounts_def]; simp [min_eq_left hn_le_N0]
  have hh_zero : ∀ i : Fin K, i ≠ ⟨0, by omega⟩ → multiHindsightCounts K n μ T i = 0 := by
    intro i hne
    have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    have hge : n ≤ ∑ j : Fin K, if (j : ℕ) < (i : ℕ) then arrivalCount (μ j) T else 0 := by
      refine hn_le_N0.trans (le_trans (le_of_eq (by simp [hi0])) (Finset.single_le_sum
        (f := fun j : Fin K ↦ if (j : ℕ) < (i : ℕ) then arrivalCount (μ j) T else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)))
    rw [multiHindsightCounts_def, Nat.sub_eq_zero_of_le hge, min_eq_left (Nat.zero_le _)]
  rw [multiPolicyRevenue_def, multiHindsightRevenue_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; rw [hpol_eq, hh0]
    · rw [ha_zero i hi, hh_zero i hi]

/-- When the sample path stays at or above `β_{K - 2} * t` on `[0, T]`, `multiPolicyRevenue` in
the high regime equals `multiHindsightRevenue`. -/
theorem multiPolicyRevenue_high_eq_hindsight {K : ℕ} (hK : 2 < K)
    {μ : Fin K → Measure ℝ≥0} (hcfg : IsSimpleMultiClassConfig K μ)
    (p : Fin K → ℝ) (β : Fin (K - 1) → ℝ)
    (hβ_le : β ⟨0, by omega⟩ ≤ β ⟨K - 2, by omega⟩) {n : ℕ} {T : ℝ≥0}
    (hhigh : β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ))
    (habove : ∀ t ≤ T, β ⟨K - 2, by omega⟩ * (t : ℝ) ≤
      (n : ℝ) - (∑ i : Fin K, (arrivalCount (μ i) (T - t) : ℝ))) :
    multiPolicyRevenue K p β n μ T = multiHindsightRevenue K p n μ T := by
  let I : Finset (Fin K) := Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ K - 2)
  let c : Fin K := ⟨K - 2 + 1, by omega⟩
  have hc_not_I : c ∉ I := by simp [I, c]
  have hI_union : I ∪ {c} = Finset.univ := by
    ext i; simp only [I, c, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, iff_true]; omega
  have hsum_all (u : ℝ≥0) : arrivalCount (∑ i ∈ I, μ i) u + arrivalCount (μ c) u =
      ∑ i : Fin K, arrivalCount (μ i) u := by
    rw [arrivalCount_finsetSum hcfg, ← Finset.sum_singleton (fun i ↦ arrivalCount (μ i) u) c,
      ← Finset.sum_union (Finset.disjoint_singleton_right.mpr hc_not_I), hI_union]
  have habove2 : ∀ t ≤ T, β ⟨K - 2, by omega⟩ * (t : ℝ) ≤ (n : ℝ) -
      ((arrivalCount (∑ i ∈ I, μ i) (T - t) : ℝ) + (arrivalCount (μ c) (T - t) : ℝ)) := by
    intro t ht; have h := habove t ht
    have hsumR : (arrivalCount (∑ i ∈ I, μ i) (T - t) : ℝ) + (arrivalCount (μ c) (T - t) : ℝ) =
        ∑ i : Fin K, (arrivalCount (μ i) (T - t) : ℝ) := by exact_mod_cast hsum_all (T - t)
    linarith
  have hcfg2 := isSimpleDisjointConfig_finsetSum hcfg (Finset.disjoint_singleton_right.mpr hc_not_I)
  simp only [Finset.sum_singleton] at hcfg2
  have hopt := hindsight_optimal_of_above_line hcfg2 1 1 (β ⟨K - 2, by omega⟩) n T habove2
  have htot_le_n : ∑ i : Fin K, arrivalCount (μ i) T ≤ n := by
    have h0 := habove 0 bot_le; rw [tsub_zero, NNReal.coe_zero, mul_zero] at h0
    exact_mod_cast (by linarith : (∑ i : Fin K, (arrivalCount (μ i) T : ℝ)) ≤ n)
  rw [policyRevenue_def, hindsightRevenue_def, hindsightOffline_def, hindsightOnline_def,
    one_mul, one_mul, one_mul, one_mul] at hopt
  have hho_eq : min n (arrivalCount (∑ i ∈ I, μ i) T) +
      min (n - min n (arrivalCount (∑ i ∈ I, μ i) T)) (arrivalCount (μ c) T) =
      ∑ i : Fin K, arrivalCount (μ i) T := by
    have hsum_le : arrivalCount (∑ i ∈ I, μ i) T + arrivalCount (μ c) T ≤ n :=
      (hsum_all T).symm ▸ htot_le_n
    rw [← hsum_all T]; omega
  have hnot_low : ¬ (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hβ_le (NNReal.coe_nonneg T)]
  have hparams : multiRegimeParams K β n μ T = (0, K - 2, K - 2, β ⟨K - 2, by omega⟩) := by
    rw [multiRegimeParams_def]; simp only [hK, ↓reduceDIte, hnot_low, ↓reduceIte, hhigh]
  have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : K - 2 + 1 < K)
    (β ⟨K - 2, by omega⟩) n T
  have hpol_sum : ∑ i : Fin K, (multiLTPolicy K β n μ T).2.2 i =
      ∑ i : Fin K, arrivalCount (μ i) T := by
    rw [multiLTPolicy_def, hparams]
    have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.2.1 + q.2.2.2) hcpl
    dsimp only at h2
    have hhoR : ((min n (arrivalCount (∑ i ∈ I, μ i) T) : ℕ) : ℝ) +
        ((min (n - min n (arrivalCount (∑ i ∈ I, μ i) T)) (arrivalCount (μ c) T) : ℕ) : ℝ) =
        ∑ i : Fin K, (arrivalCount (μ i) T : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hho_eq
      simpa only [Nat.cast_add, Nat.cast_sum] using hcast
    have hlt_eq : ((ltEvalList (β ⟨K - 2, by omega⟩) T (n : ℤ)
        (arrivalEvents (∑ i ∈ I, μ i) (μ c) T)).2.2.1 : ℝ) +
        ((ltEvalList (β ⟨K - 2, by omega⟩) T (n : ℤ)
          (arrivalEvents (∑ i ∈ I, μ i) (μ c) T)).2.2.2 : ℝ) =
        ∑ i : Fin K, (arrivalCount (μ i) T : ℝ) := by linarith
    have hsum_pol_Ic : (∑ i ∈ I, (multiLtEvalList T 0 (K - 2) (K - 2) (β ⟨K - 2, by omega⟩) n
          (multiArrivalEvents K μ T)).2.2 i) +
        (multiLtEvalList T 0 (K - 2) (K - 2) (β ⟨K - 2, by omega⟩) n
          (multiArrivalEvents K μ T)).2.2 c = ∑ i : Fin K, arrivalCount (μ i) T :=
      h2.trans (by exact_mod_cast hlt_eq)
    have hz_eq : ∑ i : Fin K, (multiLtEvalList T 0 (K - 2) (K - 2) (β ⟨K - 2, by omega⟩) n
        (multiArrivalEvents K μ T)).2.2 i =
        (∑ i ∈ I, (multiLtEvalList T 0 (K - 2) (K - 2) (β ⟨K - 2, by omega⟩) n
          (multiArrivalEvents K μ T)).2.2 i) +
        (multiLtEvalList T 0 (K - 2) (K - 2) (β ⟨K - 2, by omega⟩) n
          (multiArrivalEvents K μ T)).2.2 c := by
      rw [← Finset.sum_singleton (fun i ↦ (multiLtEvalList T 0 (K - 2) (K - 2)
        (β ⟨K - 2, by omega⟩) n (multiArrivalEvents K μ T)).2.2 i) c,
        ← Finset.sum_union (Finset.disjoint_singleton_right.mpr hc_not_I), hI_union]
    rw [hz_eq, hsum_pol_Ic]
  have hpol_le : ∀ i : Fin K, (multiLTPolicy K β n μ T).2.2 i ≤ arrivalCount (μ i) T := by
    rw [multiLTPolicy_def, hparams]
    have hinv := multiLtEvalList_invariants T 0 le_rfl (Nat.le_succ (K - 2))
      (β ⟨K - 2, by omega⟩) n (multiArrivalEvents K μ T)
    simpa [length_filter_multiArrivalEvents] using hinv.2.1
  have hpol_eq : ∀ i : Fin K, (multiLTPolicy K β n μ T).2.2 i = arrivalCount (μ i) T := fun i ↦ by
    by_contra hne
    exact (Finset.sum_lt_sum (fun j _ ↦ hpol_le j) ⟨i, Finset.mem_univ i,
      lt_of_le_of_ne (hpol_le i) hne⟩).ne hpol_sum
  have hh_eq : ∀ i : Fin K, multiHindsightCounts K n μ T i = arrivalCount (μ i) T := fun i ↦ by
    have hpt (j : Fin K) :
        (if (j : ℕ) < (i : ℕ) then arrivalCount (μ j) T else 0) +
          (if j = i then arrivalCount (μ i) T else 0) ≤ arrivalCount (μ j) T := by
      by_cases hj : (j : ℕ) < (i : ℕ)
      · simp [hj, show j ≠ i from Fin.ne_of_val_ne hj.ne]
      · by_cases hji : j = i
        · subst hji; simp
        · simp [hj, hji]
    have hlt_sum : (∑ j : Fin K, if (j : ℕ) < (i : ℕ) then arrivalCount (μ j) T else 0) +
        arrivalCount (μ i) T ≤ n := by
      have h1 := (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt j).trans htot_le_n
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h1
      simp only [Finset.mem_univ, ↓reduceIte] at h1
      exact h1
    rw [multiHindsightCounts_def]; exact min_eq_right (by omega)
  rw [multiPolicyRevenue_def, multiHindsightRevenue_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hpol_eq i, hh_eq i]

/-! ### 3. Cone Exit Grid, Upper-Exit Pre-Sets, and Cone Coupling Lemmas -/

/-- Remaining-time grid point `m / β` corresponding to inventory height `m : ℕ` on the `β`-line.
-/
noncomputable def hitGridRem (β : ℝ) (m : ℕ) : ℝ≥0 := (m : ℝ≥0) / Real.toNNReal β

/-- Definitional unfolding of `hitGridRem`. -/
theorem hitGridRem_def (β : ℝ) (m : ℕ) :
    hitGridRem β m = (m : ℝ≥0) / Real.toNNReal β := by rfl

/-- Elapsed-time grid point `T - m / β` corresponding to inventory height `m : ℕ`. -/
noncomputable def hitGridElapsed (β : ℝ) (T : ℝ≥0) (m : ℕ) : ℝ≥0 := T - hitGridRem β m

/-- Definitional unfolding of `hitGridElapsed`. -/
theorem hitGridElapsed_def (β : ℝ) (T : ℝ≥0) (m : ℕ) :
    hitGridElapsed β T m = T - hitGridRem β m := by rfl

/-- Basic arithmetic properties of `hitGridRem β m` and `hitGridElapsed β T m`. -/
theorem hitGridRem_props {β : ℝ} (hβ : 0 < β) {n : ℕ} (m : ℕ) {T : ℝ≥0}
    (hn : (n : ℝ) < β * (T : ℝ)) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    0 < hitGridRem β m ∧ hitGridRem β m < T ∧
      β * (hitGridRem β m : ℝ) = (m : ℝ) ∧ T - hitGridElapsed β T m = hitGridRem β m := by
  have hpos : 0 < hitGridRem β m :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Real.toNNReal_pos.mpr hβ)
  have hmul : β * (hitGridRem β m : ℝ) = (m : ℝ) := by
    rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β hβ.le, NNReal.coe_natCast,
      mul_div_cancel₀ _ hβ.ne']
  have hlt : hitGridRem β m < T := NNReal.coe_lt_coe.mp
    (lt_of_mul_lt_mul_left (by linarith [Nat.cast_le (α := ℝ).mpr hmn]) hβ.le)
  exact ⟨hpos, hlt, hmul, tsub_tsub_cancel_of_le hlt.le⟩

/-- Ordering between elapsed grid points for `β_lo < β_hi`. -/
theorem hitGridElapsed_lo_lt_hi {β_lo β_hi : ℝ} (hβ_lo : 0 < β_lo) (hβ_hi : β_lo < β_hi)
    {n : ℕ} {T : ℝ≥0} (hn : (n : ℝ) < β_hi * (T : ℝ)) {m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hmr : m ≤ r) :
    hitGridElapsed β_lo T r < hitGridElapsed β_hi T m := by
  have hpos_hi : 0 < β_hi := lt_trans hβ_lo hβ_hi
  obtain ⟨_, hlt_hi, _, _⟩ := hitGridRem_props hpos_hi m hn hm1 hmn
  have hrem_lt : hitGridRem β_hi m < hitGridRem β_lo r := NNReal.coe_lt_coe.mp (by
    rw [hitGridRem_def, hitGridRem_def, NNReal.coe_div, NNReal.coe_div,
      Real.coe_toNNReal β_lo hβ_lo.le, Real.coe_toNNReal β_hi hpos_hi.le,
      NNReal.coe_natCast, NNReal.coe_natCast, div_lt_div_iff₀ hpos_hi hβ_lo]
    have hmrR : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hmr
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith)
  rcases le_or_gt T (hitGridRem β_lo r) with hle | hlt
  · rw [hitGridElapsed_def, tsub_eq_zero_of_le hle]; exact tsub_pos_of_lt hlt_hi
  · exact NNReal.coe_lt_coe.mp (by
      rw [hitGridElapsed_def, hitGridElapsed_def, NNReal.coe_sub hlt.le,
        NNReal.coe_sub hlt_hi.le]
      linarith [NNReal.coe_lt_coe.mpr hrem_lt])

/-- Measurable two-class pre-set characterizing first cone exit through the upper boundary
`β_hi * S` at remaining time `hitGridRem β_hi m`. -/
def coneUpperPreSet (β_lo β_hi : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    Set (Measure ℝ≥0 × Measure ℝ≥0) :=
  {p | arrivalCount p.1 (hitGridElapsed β_hi T m) ≤ n - m ∧
    (∀ q ∈ Finset.Icc (m + 1) n, n - q < arrivalCount p.1 (hitGridElapsed β_hi T q)) ∧
    (∀ r ∈ Finset.Icc m ⌊β_lo * (T : ℝ)⌋₊,
      arrivalCount p.1 (hitGridElapsed β_lo T r) < n - r)}

/-- Definitional unfolding of `coneUpperPreSet`. -/
theorem coneUpperPreSet_def (β_lo β_hi : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    coneUpperPreSet β_lo β_hi n T m =
      {p | arrivalCount p.1 (hitGridElapsed β_hi T m) ≤ n - m ∧
        (∀ q ∈ Finset.Icc (m + 1) n, n - q < arrivalCount p.1 (hitGridElapsed β_hi T q)) ∧
        (∀ r ∈ Finset.Icc m ⌊β_lo * (T : ℝ)⌋₊,
          arrivalCount p.1 (hitGridElapsed β_lo T r) < n - r)} := by rfl

/-- Measurability of `arrivalCount · u` on `Measure ℝ≥0`. -/
theorem measurable_arrivalCount_at' (u : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ arrivalCount μ u) := by
  have h : (fun μ : Measure ℝ≥0 ↦ arrivalCount μ u) = fun μ ↦ ⌊(μ (Set.Ioc 0 u)).toNNReal⌋₊ := by
    ext μ; rw [arrivalCount_def]
  rw [h]; exact (Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor

/-- Measurability of `coneUpperPreSet β_lo β_hi n T m`. -/
theorem measurableSet_coneUpperPreSet (β_lo β_hi : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    MeasurableSet (coneUpperPreSet β_lo β_hi n T m) := by
  have hset : coneUpperPreSet β_lo β_hi n T m =
      {p : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount p.1 (hitGridElapsed β_hi T m) ≤ n - m} ∩
      (⋂ q ∈ Finset.Icc (m + 1) n,
        {p : Measure ℝ≥0 × Measure ℝ≥0 | n - q < arrivalCount p.1 (hitGridElapsed β_hi T q)}) ∩
      (⋂ r ∈ Finset.Icc m ⌊β_lo * (T : ℝ)⌋₊,
        {p : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount p.1 (hitGridElapsed β_lo T r) < n - r}) := by
    ext p; simp [coneUpperPreSet_def, and_assoc]
  rw [hset]
  exact ((measurableSet_le ((measurable_arrivalCount_at' _).comp measurable_fst)
    measurable_const).inter (Finset.measurableSet_biInter _ fun _ _ ↦
      measurableSet_lt measurable_const
        ((measurable_arrivalCount_at' _).comp measurable_fst))).inter
    (Finset.measurableSet_biInter _ fun _ _ ↦
      measurableSet_lt ((measurable_arrivalCount_at' _).comp measurable_fst) measurable_const)

/-- `coneUpperPreSet β_lo β_hi n T m` depends only on the restriction to `(0, hitGridElapsed]`. -/
theorem preimage_restrict_coneUpperPreSet {β_lo β_hi : ℝ} (hβ_lo : 0 < β_lo)
    (hβ_hi : β_lo < β_hi) {n : ℕ} {T : ℝ≥0} (hn : (n : ℝ) < β_hi * (T : ℝ))
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      (ω.1.restrict (Set.Ioc 0 (hitGridElapsed β_hi T m)),
        ω.2.restrict (Set.Ioc 0 (hitGridElapsed β_hi T m))) ∈ coneUpperPreSet β_lo β_hi n T m} =
    coneUpperPreSet β_lo β_hi n T m := by
  ext ω; simp only [coneUpperPreSet_def, Set.mem_ofPred_eq, arrivalCount_def,
    Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
  refine and_congr_right fun _ ↦ and_congr (forall₂_congr fun q hq ↦ ?_)
    (forall₂_congr fun r hr ↦ ?_)
  · have hel_le : hitGridElapsed β_hi T q ≤ hitGridElapsed β_hi T m := by
      simp only [hitGridElapsed_def, hitGridRem_def]
      exact tsub_le_tsub_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (by rw [Finset.mem_Icc] at hq; omega)) zero_le) T
    rw [Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hel_le)]
  · rw [Finset.mem_Icc] at hr
    rw [Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right
      (hitGridElapsed_lo_lt_hi hβ_lo hβ_hi hn hm1 hmn hr.1).le)]

/-- `coneUpperPreSet β_lo β_hi n T` is pairwise disjoint across `m ∈ [1, n]`. -/
theorem pairwiseDisjoint_coneUpperPreSet (β_lo β_hi : ℝ) (n : ℕ) (T : ℝ≥0) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) (coneUpperPreSet β_lo β_hi n T) := by
  intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
  rw [coneUpperPreSet_def] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h1.2.1 m₂ (Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp hm₂).2⟩)).not_ge h2.1
  · exact (h2.2.1 m₁ (Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp hm₁).2⟩)).not_ge h1.1

private theorem length_filter_offline' (μ₁ μ₂ : Measure ℝ≥0) (u : ℝ≥0) :
    ((arrivalEvents μ₁ μ₂ u).filter (fun ev ↦ ev.2)).length = arrivalCount μ₁ u := by
  have hp := (List.mergeSort_perm (offlineEvents μ₁ u ++ onlineEvents μ₂ u)
    (fun a b : ℝ≥0 × Bool ↦ decide (a.1 ≤ b.1))).filter (·.2)
  rw [arrivalEvents_def, hp.length_eq, List.filter_append]
  have hf1 : (offlineEvents μ₁ u).filter (·.2) = offlineEvents μ₁ u :=
    List.filter_eq_self.mpr fun _ h ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  have hf2 : (onlineEvents μ₂ u).filter (·.2) = [] :=
    List.filter_eq_nil_iff.mpr fun _ h ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp
  rw [hf1, hf2, List.append_nil, offlineEvents_def, List.length_map, List.length_range]

/-- When all online arrivals up to `u` occur strictly below `β * (T - v)`, `ltEvalList` rejects
every online arrival and leaves `extInv = n - arrivalCount μ₁ u`. -/
theorem ltEvalList_no_online_of_below' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) (n : ℕ) (T u : ℝ≥0)
    (hbelow : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ u →
      (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β * ((T : ℝ) - (v : ℝ))) :
    (ltEvalList β T n (arrivalEvents μ₁ μ₂ u)).2.1 = (n : ℤ) - (arrivalCount μ₁ u : ℤ) := by
  have hpref : ∀ pref suf : List (ℝ≥0 × Bool), arrivalEvents μ₁ μ₂ u = pref ++ suf →
      (pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.1 =
        (n : ℤ) - ((pref.filter (fun ev ↦ ev.2)).length : ℤ) := by
    intro pref; induction pref using List.reverseRecOn with
    | nil => intro _ _; simp
    | append_singleton xs ev ih =>
      intro suf heq
      have heq' : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf := by
        simpa [List.append_assoc] using heq
      have ihxs := ih (ev :: suf) heq'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
        List.length_append]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at ihxs ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at ihxs; rcases ev with ⟨v, b⟩
      cases b
      · have hcnt_v : (xs.filter (fun ev ↦ ev.2)).length = arrivalCount μ₁ v := by
          have hvT : v ≤ u := ((mem_arrivalEvents_iff hcfg u (v, false)).mp
            (heq' ▸ List.mem_append_right xs List.mem_cons_self)).1.2
          have hp := pairwise_lt_arrivalEvents hcfg u; rw [heq'] at hp
          have hsub : xs ++ [(v, false)] = arrivalEvents μ₁ μ₂ v := by
            rw [← filter_le_arrivalEvents hcfg hvT, heq', List.filter_append, List.filter_cons,
              List.filter_eq_self.mpr fun x hx ↦ decide_eq_true
                ((List.pairwise_append.mp hp).2.2 x hx (v, false) List.mem_cons_self).le,
              List.filter_eq_nil_iff.mpr fun y hy ↦ by
                simp only [decide_eq_true_eq, not_le]
                exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y hy]
            simp
          simpa [List.filter_append, length_filter_offline'] using
            congrArg (fun L : List (ℝ≥0 × Bool) ↦ (L.filter (fun x ↦ x.2)).length) hsub
        have hlt_v := hbelow v (heq' ▸ List.mem_append_right xs List.mem_cons_self)
        have hncond : ¬ (0 < p ∧ β * ((T : ℝ) - (v : ℝ)) ≤ (z : ℝ)) := by
          rintro ⟨_, hle⟩
          have hzR : (z : ℝ) = (n : ℝ) - (arrivalCount μ₁ v : ℝ) := by
            rw [ihxs, hcnt_v]; push_cast; ring
          linarith
        rw [ltStep_def]; simp only [Bool.false_eq_true, ↓reduceIte, hncond]; simpa using ihxs
      · rw [ltStep_def]; simp only [↓reduceIte, List.filter_cons_of_pos, List.filter_nil,
          List.length_singleton]; split_ifs <;> dsimp only <;> omega
  rw [ltEvalList_def, Int.toNat_natCast, hpref (arrivalEvents μ₁ μ₂ u) [] (List.append_nil _).symm,
    length_filter_offline']

/-- Exact equivalence between upper-boundary cone exit (`β_hi * S ≤ zS`) and membership in
`⋃ m ∈ Icc 1 n, coneUpperPreSet β_lo β_hi n T m`, together with the two-class sample-path value
at `hitGridRem β_hi m`. -/
theorem coneUpperPreSet_characterization {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {k : ℕ} (hkK : k + 1 < K)
    {β_lo β_hi : ℝ} (hβ_lo : 0 < β_lo) (hβ_hi : β_lo < β_hi) {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (hlo : β_lo * (T : ℝ) < (n : ℝ)) (hhi : (n : ℝ) < β_hi * (T : ℝ)) :
    let M_le := prefixMeasure k μ
    let c_k1 : Fin K := ⟨k + 1, hkK⟩
    let S := coneExitTime K k β_lo β_hi n μ T
    let U := T - S
    let zS : ℤ := (n : ℤ) - (arrivalCount M_le U : ℤ)
    (β_hi * (S : ℝ) ≤ (zS : ℝ) ↔
      (M_le, μ c_k1) ∈ ⋃ m ∈ Finset.Icc 1 n, coneUpperPreSet β_lo β_hi n T m) ∧
    (∀ m ∈ Finset.Icc 1 n, (M_le, μ c_k1) ∈ coneUpperPreSet β_lo β_hi n T m →
      U = hitGridElapsed β_hi T m ∧ S = hitGridRem β_hi m ∧
      (μ c_k1 {hitGridElapsed β_hi T m} = 0 →
        samplePath β_hi n M_le (μ c_k1) T (hitGridRem β_hi m) = (m : ℤ))) := by
  intro M_le c_k1 S U zS
  have hpos_hi : 0 < β_hi := lt_trans hβ_lo hβ_hi
  have hcfg' := isSimpleMultiClassConfig_iff.mp hcfg
  have _ : IsLocallyFiniteMeasure M_le := by
    dsimp only [M_le]; rw [prefixMeasure_def]; exact isLocallyFiniteMeasure_finsetSum hcfg'.1 _
  have hcntM (u : ℝ≥0) :
      (∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) u else 0) = arrivalCount M_le u :=
    (arrivalCount_prefixMeasure hcfg k u).symm
  have hI_disj : Disjoint (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ k) {c_k1} :=
    Finset.disjoint_singleton_right.mpr (by simp [c_k1])
  have hcfg2 : IsSimpleDisjointConfig M_le (μ c_k1) := by
    simpa [M_le, prefixMeasure_def, Finset.sum_singleton] using
      isSimpleDisjointConfig_finsetSum hcfg hI_disj
  have hS_lt_T : S < T := coneExitTime_lt_of_mem_Ioo hcfg k hβ_lo hβ_hi hT hlo hhi
  have hU_pos : 0 < U := tsub_pos_of_lt hS_lt_T
  have hspec := coneExitTime_spec hcfg k hβ_lo hβ_hi n hT
  simp only [hcntM] at hspec
  obtain ⟨hS_pos, _, _, _, hcone_Ioc, hU_imp⟩ := hspec
  have hm_props : ∀ m ∈ Finset.Icc 1 n, (M_le, μ c_k1) ∈ coneUpperPreSet β_lo β_hi n T m →
      arrivalCount M_le (hitGridElapsed β_hi T m) = n - m ∧
      (∀ u ≤ hitGridElapsed β_hi T m,
        β_lo * (T - u : ℝ≥0) < (n : ℝ) - (arrivalCount M_le u : ℝ)) ∧
      (∀ u < hitGridElapsed β_hi T m,
        (n : ℝ) - (arrivalCount M_le u : ℝ) < β_hi * (T - u : ℝ≥0)) ∧
      S = hitGridRem β_hi m ∧ U = hitGridElapsed β_hi T m := by
    intro m hm hmem_m; rw [coneUpperPreSet_def] at hmem_m
    rcases hmem_m with ⟨hle_m, hgt_q, hlt_r⟩; dsimp only at hle_m hgt_q hlt_r
    rw [Finset.mem_Icc] at hm
    obtain ⟨_, hrem_lt, _, _⟩ := hitGridRem_props hpos_hi m hhi hm.1 hm.2
    have heq_cnt : arrivalCount M_le (hitGridElapsed β_hi T m) = n - m := by
      rcases eq_or_lt_of_le hm.2 with rfl | hmlt
      · simp only [tsub_self] at hle_m ⊢; exact Nat.eq_zero_of_le_zero hle_m
      · have hgt := hgt_q (m + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hmlt⟩)
        have hel_le : hitGridElapsed β_hi T (m + 1) ≤ hitGridElapsed β_hi T m := by
          simp only [hitGridElapsed_def, hitGridRem_def]
          exact tsub_le_tsub_left
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) T
        have hmono := arrivalCount_mono (μ := M_le) hel_le; omega
    have habove_lo : ∀ u ≤ hitGridElapsed β_hi T m,
        β_lo * (T - u : ℝ≥0) < (n : ℝ) - (arrivalCount M_le u : ℝ) := by
      intro u hu; by_contra! hge
      have hcnt_le : arrivalCount M_le u ≤ n - m := heq_cnt ▸ arrivalCount_mono hu
      set r : ℕ := n - arrivalCount M_le u
      have hrR : (r : ℝ) = (n : ℝ) - (arrivalCount M_le u : ℝ) := by
        dsimp only [r]; rw [Nat.cast_sub (by omega)]
      have hTu : ((T - u : ℝ≥0) : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr tsub_le_self
      have hr_fl : r ≤ ⌊β_lo * (T : ℝ)⌋₊ :=
        Nat.le_floor (by linarith [mul_le_mul_of_nonneg_left hTu hβ_lo.le])
      have hrem_le_T : hitGridRem β_lo r ≤ T := NNReal.coe_le_coe.mp (by
        rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_lo hβ_lo.le, NNReal.coe_natCast,
          div_le_iff₀ hβ_lo]; linarith [mul_le_mul_of_nonneg_left hTu hβ_lo.le])
      have hu_le_r : u ≤ hitGridElapsed β_lo T r := by
        rw [hitGridElapsed_def, ← NNReal.coe_le_coe, NNReal.coe_sub hrem_le_T,
          hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_lo hβ_lo.le, NNReal.coe_natCast]
        have hrem_r : (r : ℝ) / β_lo ≤ ((T - u : ℝ≥0) : ℝ) := (div_le_iff₀ hβ_lo).mpr (by linarith)
        rw [NNReal.coe_sub (hu.trans tsub_le_self)] at hrem_r; linarith
      have := hlt_r r (Finset.mem_Icc.mpr ⟨by omega, hr_fl⟩)
      have := arrivalCount_mono (μ := M_le) hu_le_r; omega
    have hbelow_hi : ∀ u < hitGridElapsed β_hi T m,
        (n : ℝ) - (arrivalCount M_le u : ℝ) < β_hi * (T - u : ℝ≥0) := by
      intro u hu; by_contra! hge
      have hcnt_le : arrivalCount M_le u ≤ n - m := heq_cnt ▸ arrivalCount_mono hu.le
      set q : ℕ := n - arrivalCount M_le u
      have hqR : (q : ℝ) = (n : ℝ) - (arrivalCount M_le u : ℝ) := by
        dsimp only [q]; rw [Nat.cast_sub (by omega)]
      have hq_ne_m : q ≠ m := by
        intro hqm
        have hrem_m : ((T - u : ℝ≥0) : ℝ) ≤ (hitGridRem β_hi m : ℝ) := by
          rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_hi hpos_hi.le, NNReal.coe_natCast]
          exact (le_div_iff₀ hpos_hi).mpr (by rw [← hqm]; linarith)
        rw [NNReal.coe_sub (hu.le.trans tsub_le_self)] at hrem_m
        exact hu.not_ge (NNReal.coe_le_coe.mp
          (by rw [hitGridElapsed_def, NNReal.coe_sub hrem_lt.le]; linarith))
      obtain ⟨_, hq_lt_T, _, _⟩ := hitGridRem_props hpos_hi q hhi (by omega) (by omega)
      have hq_le_u : hitGridElapsed β_hi T q ≤ u := by
        rw [hitGridElapsed_def, ← NNReal.coe_le_coe, NNReal.coe_sub hq_lt_T.le,
          hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_hi hpos_hi.le, NNReal.coe_natCast]
        have hrem_q : ((T - u : ℝ≥0) : ℝ) ≤ (q : ℝ) / β_hi :=
          (le_div_iff₀ hpos_hi).mpr (by linarith)
        rw [NNReal.coe_sub (hu.le.trans tsub_le_self)] at hrem_q; linarith
      have := hgt_q q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have := arrivalCount_mono (μ := M_le) hq_le_u; omega
    have hS_eq : S = hitGridRem β_hi m := by
      refine le_antisymm ?_ ?_
      · dsimp only [S]; rw [coneExitTime_def]
        rcases Set.eq_empty_or_nonempty {t : ℝ≥0 | t ≤ T ∧ _} with hA | hA
        · rw [hA, csSup_empty, bot_eq_zero]; exact bot_le
        · refine csSup_le hA fun t ⟨htT, ht_not⟩ ↦ ?_
          by_contra! ht_gt
          have hTt_lt : T - t < hitGridElapsed β_hi T m := NNReal.coe_lt_coe.mp (by
            rw [hitGridElapsed_def, NNReal.coe_sub htT, NNReal.coe_sub hrem_lt.le]
            linarith [NNReal.coe_lt_coe.mpr ht_gt])
          have hTt_sub : T - (T - t) = t := tsub_tsub_cancel_of_le htT
          exact ht_not ⟨by simpa [← hcntM, hTt_sub] using habove_lo (T - t) hTt_lt.le,
            by simpa [← hcntM, hTt_sub] using hbelow_hi (T - t) hTt_lt⟩
      · dsimp only [S]; rw [coneExitTime_def]
        refine le_csSup ⟨T, fun _ ht ↦ ht.1⟩ ⟨hrem_lt.le, fun ⟨_, hlt⟩ ↦ ?_⟩
        have hsub : T - hitGridRem β_hi m = hitGridElapsed β_hi T m := rfl
        have hmR : (n : ℝ) - (∑ i : Fin K, if (i : ℕ) ≤ k then
            (arrivalCount (μ i) (T - hitGridRem β_hi m) : ℝ) else 0) = (m : ℝ) := by
          have : (∑ i : Fin K, if (i : ℕ) ≤ k then
              (arrivalCount (μ i) (T - hitGridRem β_hi m) : ℝ) else 0) =
              (arrivalCount M_le (hitGridElapsed β_hi T m) : ℝ) := by
            rw [hsub]; exact_mod_cast hcntM (hitGridElapsed β_hi T m)
          rw [this, heq_cnt]; exact_mod_cast (by omega : (n : ℤ) - (n - m : ℕ) = m)
        linarith
    exact ⟨heq_cnt, habove_lo, hbelow_hi, hS_eq, by dsimp only [U]; rw [hS_eq, hitGridElapsed_def]⟩
  refine ⟨⟨fun hhi_S ↦ ?_, fun hmem ↦ ?_⟩, fun m hm hmem_m ↦ ?_⟩
  · obtain ⟨_, hz1, hz_eq⟩ := (hU_imp hU_pos).2 hhi_S
    have hz0 : 0 ≤ zS := by dsimp only [zS, U, S]; omega
    set m := zS.toNat
    have hm1 : 1 ≤ m := by dsimp only [m, zS, U, S]; omega
    have hmn : m ≤ n := by dsimp only [m, zS, U, S]; omega
    have hmR : (m : ℝ) = (zS : ℝ) := by
      dsimp only [m]; exact_mod_cast Int.toNat_of_nonneg hz0
    have hS_eq : S = hitGridRem β_hi m := NNReal.eq (by
      rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_hi hpos_hi.le, NNReal.coe_natCast,
        hmR]; dsimp only [zS]; rw [hz_eq, mul_div_cancel_left₀ _ hpos_hi.ne'])
    have hU_eq : U = hitGridElapsed β_hi T m := by dsimp only [U]; rw [hS_eq, hitGridElapsed_def]
    refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmn⟩, ?_⟩
    rw [coneUpperPreSet_def]
    refine ⟨?_, fun q hq ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← hU_eq]; dsimp only [m, zS]; omega
    · rw [Finset.mem_Icc] at hq
      obtain ⟨_, hq_lt_T, hq_mul, _⟩ := hitGridRem_props hpos_hi q hhi (by omega) hq.2
      have hq_gt_S : S < hitGridRem β_hi q := NNReal.coe_lt_coe.mp (by
        have hltR : (m : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq.1
        have hSm : β_hi * (S : ℝ) = (m : ℝ) := by dsimp only [zS] at hmR; rw [hmR, ← hz_eq]
        nlinarith)
      have hhc := (hcone_Ioc (hitGridRem β_hi q) ⟨hq_gt_S, hq_lt_T.le⟩).2
      rw [hq_mul, ← hitGridElapsed_def] at hhc
      exact (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_sub hq.2]; linarith)
    · rw [Finset.mem_Icc] at hr
      have hr_mul : β_lo * (hitGridRem β_lo r : ℝ) = (r : ℝ) := by
        rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_lo hβ_lo.le, NNReal.coe_natCast,
          mul_div_cancel₀ _ hβ_lo.ne']
      have hr_lt_T : hitGridRem β_lo r ≤ T := NNReal.coe_le_coe.mp (by
        rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_lo hβ_lo.le, NNReal.coe_natCast,
          div_le_iff₀ hβ_lo]
        exact ((Nat.le_floor_iff (mul_nonneg hβ_lo.le (NNReal.coe_nonneg T))).mp hr.2).trans_eq
          (mul_comm _ _))
      have hr_gt_S : S < hitGridRem β_lo r := NNReal.coe_lt_coe.mp (by
        have hrR : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr.1
        have hSm : β_hi * (S : ℝ) = (m : ℝ) := by dsimp only [zS] at hmR; rw [hmR, ← hz_eq]
        nlinarith [NNReal.coe_pos.mpr hS_pos])
      have hhc := (hcone_Ioc (hitGridRem β_lo r) ⟨hr_gt_S, hr_lt_T⟩).1
      rw [← hitGridElapsed_def, hr_mul] at hhc
      have hr_lt_n : r < n := (Nat.cast_lt (α := ℝ)).mp (by
        have hnn : (0 : ℝ) ≤ arrivalCount M_le (hitGridElapsed β_lo T r) := Nat.cast_nonneg _
        linarith)
      exact (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_sub hr_lt_n.le]; linarith)
  · obtain ⟨m, hm, hmem_m⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨heq_cnt, _, _, hS_eq, hU_eq⟩ := hm_props m hm hmem_m
    rw [Finset.mem_Icc] at hm
    obtain ⟨_, _, hmul_m, _⟩ := hitGridRem_props hpos_hi m hhi hm.1 hm.2
    have hzS_m : (zS : ℝ) = (m : ℝ) := by
      dsimp only [zS]; rw [hU_eq, heq_cnt]; exact_mod_cast (by omega : (n : ℤ) - (n - m : ℕ) = m)
    rw [hzS_m, hS_eq, hmul_m]
  · obtain ⟨heq_cnt, _, hbelow_hi, hS_eq, hU_eq⟩ := hm_props m hm hmem_m
    refine ⟨hU_eq, hS_eq, fun hna ↦ ?_⟩
    rw [samplePath_def, ← hitGridElapsed_def]
    have hon : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents M_le (μ c_k1) (hitGridElapsed β_hi T m) →
        (n : ℝ) - (arrivalCount M_le v : ℝ) < β_hi * ((T : ℝ) - (v : ℝ)) := by
      intro v hv
      have hspec_v := (mem_arrivalEvents_iff hcfg2 (hitGridElapsed β_hi T m) (v, false)).mp hv
      have hv_lt : v < hitGridElapsed β_hi T m := lt_of_le_of_ne hspec_v.1.2 fun h ↦ by
        subst h; simp only [Bool.cond_false] at hspec_v; rw [hna] at hspec_v
        exact zero_ne_one hspec_v.2
      have hTv : ((T - v : ℝ≥0) : ℝ) = (T : ℝ) - (v : ℝ) :=
        NNReal.coe_sub (hv_lt.le.trans tsub_le_self)
      simpa [hTv] using hbelow_hi v hv_lt
    have hmn := (Finset.mem_Icc.mp hm).2
    rw [ltEvalList_no_online_of_below' hcfg2 β_hi n T (hitGridElapsed β_hi T m) hon, heq_cnt]; omega

private theorem split_multiArrivalEvents_at {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (U T : ℝ≥0) :
    multiArrivalEvents K μ T =
      (multiArrivalEvents K μ T).filter (fun ev ↦ decide (ev.1 ≤ U)) ++
      (multiArrivalEvents K μ T).filter (fun ev ↦ !decide (ev.1 ≤ U)) := by
  have hpw := pairwise_lt_multiArrivalEvents hcfg T
  generalize multiArrivalEvents K μ T = L at hpw ⊢
  induction L with
  | nil => rfl
  | cons ev rest ih =>
    obtain ⟨hev_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
    have ih' := ih hpw_rest
    by_cases h : ev.1 ≤ U
    · simp only [List.filter_cons, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact congrArg (ev :: ·) ih'
    · have hnil : rest.filter (fun x ↦ decide (x.1 ≤ U)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by
          simp only [decide_eq_true_eq, not_le]; exact lt_trans (not_le.mp h) (hev_rest x hx)
      have hall : rest.filter (fun x ↦ !decide (x.1 ≤ U)) = rest :=
        List.filter_eq_self.mpr fun x hx ↦ by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          exact not_le.mpr (lt_trans (not_le.mp h) (hev_rest x hx))
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte, hnil, List.nil_append, hall]

private theorem length_filter_le_multiArrivalEvents {K : ℕ} (k : ℕ) (μ : Fin K → Measure ℝ≥0)
    (u : ℝ≥0) :
    ((multiArrivalEvents K μ u).filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length =
      ∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) u else 0 := by
  rw [multiArrivalEvents_def, ((List.mergeSort_perm _ _).filter _).length_eq,
    List.filter_flatMap, List.length_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : (c : ℕ) ≤ k
  · rw [List.filter_eq_self.mpr fun ev hev ↦ by
      rw [classEvents_def] at hev; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev; simp [hc]]
    simp [hc, classEvents_def]
  · rw [List.filter_eq_nil_iff.mpr fun ev hev ↦ by
      rw [classEvents_def] at hev; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev; simp [hc]]
    simp [hc]

private theorem prefix_filter_count_eq_of_eq {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (k : ℕ) {U : ℝ≥0} (pref suf : List (ℝ≥0 × Fin K))
    {ev : ℝ≥0 × Fin K} (hev_k : (ev.2 : ℕ) ≤ k)
    (heq : multiArrivalEvents K μ U = pref ++ ev :: suf) :
    (pref.filter (fun x ↦ decide ((x.2 : ℕ) ≤ k))).length + 1 =
      ∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) ev.1 else 0 := by
  have hevU : ev.1 ≤ U := ((mem_multiArrivalEvents_iff hcfg U ev).mp
    (heq ▸ List.mem_append_right pref List.mem_cons_self)).1.2
  have hp := pairwise_lt_multiArrivalEvents hcfg U; rw [heq] at hp
  have hsub : pref ++ [ev] = multiArrivalEvents K μ ev.1 := by
    rw [← filter_le_multiArrivalEvents hcfg hevU, heq, List.filter_append, List.filter_cons,
      List.filter_eq_self.mpr fun x hx ↦ decide_eq_true
        ((List.pairwise_append.mp hp).2.2 x hx ev List.mem_cons_self).le,
      List.filter_eq_nil_iff.mpr fun y hy ↦ by
        simp only [decide_eq_true_eq, not_le]
        exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y hy]
    simp
  have := congrArg (fun L : List (ℝ≥0 × Fin K) ↦
    (L.filter (fun x ↦ decide ((x.2 : ℕ) ≤ k))).length) hsub
  simpa [List.filter_append, hev_k, length_filter_le_multiArrivalEvents] using this

private theorem foldl_multiLtStep_post_eq {K : ℕ} {T U : ℝ≥0} {preCut preCut' cut : ℕ}
    {β_cut : ℝ} {L : List (ℝ≥0 × Fin K)} (hL : ∀ ev ∈ L, U < ev.1)
    (st : ℕ × ℤ × (Fin K → ℕ)) :
    L.foldl (multiLtStep T U preCut cut β_cut) st =
      L.foldl (multiLtStep T 0 preCut' cut β_cut) st := by
  induction L generalizing st with
  | nil => rfl
  | cons ev rest ih =>
    have hgt : U < ev.1 := hL ev List.mem_cons_self
    have hnot_U : ¬ ev.1 ≤ U := not_le.mpr hgt
    have hnot_0 : ¬ ev.1 ≤ 0 := not_le.mpr (lt_of_le_of_lt bot_le hgt)
    rw [List.foldl_cons, List.foldl_cons, multiLtStep_def, multiLtStep_def]
    simp only [hnot_U, hnot_0, ↓reduceIte]
    exact ih (fun x hx ↦ hL x (List.mem_cons_of_mem ev hx)) _

private theorem sum_ite_arrivalCount_cast {K : ℕ} (k : ℕ) (μ : Fin K → Measure ℝ≥0) (u : ℝ≥0) :
    ((∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) u else 0 : ℕ) : ℤ) =
      ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) u : ℤ) else 0 := by
  simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero]

/-- Coupling on the lower exit branch (`zS ≤ β_lo * S`): the multi-class policy with cutoff drop
at `U = T - S` agrees pathwise with the zero-switch `(k - 1, β_lo)` policy. -/
theorem coneLower_coupling {K : ℕ} (hK : 2 < K) {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {β_lo β_hi : ℝ} (hβ_lo : 0 < β_lo)
    (hβ_hi : β_lo < β_hi) (j : Fin (K - 2)) {n : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    let k := j.1 + 1
    let S := coneExitTime K k β_lo β_hi n μ T
    let U := T - S
    let zS : ℤ := (n : ℤ) - ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) U : ℤ) else 0
    (zS : ℝ) ≤ β_lo * (S : ℝ) →
    multiLtEvalList T U k (k - 1) β_lo n (multiArrivalEvents K μ T) =
      multiLtEvalList T 0 (k - 1) (k - 1) β_lo n (multiArrivalEvents K μ T) := by
  intro k S U zS hzS_le
  obtain ⟨hS_pos, hS_le, _, _, hcone_Ioc, hU_imp⟩ := coneExitTime_spec hcfg k hβ_lo hβ_hi n hT
  simp only [sum_ite_arrivalCount_cast] at hcone_Ioc hU_imp
  have hU_le_T : U ≤ T := tsub_le_self
  have hsplit := split_multiArrivalEvents_at hcfg U T
  have hpref_eq : (multiArrivalEvents K μ T).filter (fun ev ↦ decide (ev.1 ≤ U)) =
      multiArrivalEvents K μ U := filter_le_multiArrivalEvents hcfg hU_le_T
  have hpost : ∀ ev ∈ (multiArrivalEvents K μ T).filter (fun ev ↦ !decide (ev.1 ≤ U)),
      U < ev.1 := by
    intro ev hev; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hev
    exact not_le.mp hev.2
  rw [multiLtEvalList_def, multiLtEvalList_def, Int.toNat_natCast, hsplit,
    List.foldl_append, List.foldl_append, hpref_eq]
  suffices h : (multiArrivalEvents K μ U).foldl (multiLtStep T U k (k - 1) β_lo)
      (n, (n : ℤ), fun _ ↦ 0) =
      (multiArrivalEvents K μ U).foldl (multiLtStep T 0 (k - 1) (k - 1) β_lo)
        (n, (n : ℤ), fun _ ↦ 0) by
    rw [h]; exact foldl_multiLtStep_post_eq hpost _
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ U) with hU0 | hU_pos
  · have hnil : multiArrivalEvents K μ 0 = [] := List.eq_nil_of_length_eq_zero
      (by simp [length_multiArrivalEvents, arrivalCount_zero])
    rw [← hU0, hnil]; rfl
  · obtain ⟨_, hzS_nn, hzS_fl⟩ := (hU_imp hU_pos).1 hzS_le
    change 0 ≤ zS at hzS_nn; change zS = ↑⌊β_lo * (S : ℝ)⌋₊ at hzS_fl
    have hprefix : ∀ pref suf : List (ℝ≥0 × Fin K), multiArrivalEvents K μ U = pref ++ suf →
        let stU := pref.foldl (multiLtStep T U k (k - 1) β_lo) (n, (n : ℤ), fun _ ↦ 0)
        let st0 := pref.foldl (multiLtStep T 0 (k - 1) (k - 1) β_lo) (n, (n : ℤ), fun _ ↦ 0)
        stU = st0 ∧ st0.1 = st0.2.1.toNat ∧
          st0.2.1 = (n : ℤ) - ((pref.filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length : ℤ) := by
      intro pref; induction pref using List.reverseRecOn with
      | nil => intro _ _; simp
      | append_singleton xs ev ih =>
        intro suf heq
        have heq' : multiArrivalEvents K μ U = xs ++ ev :: suf := by
          simpa [List.append_assoc] using heq
        obtain ⟨h_eq, hpz, hz_eq⟩ := ih (ev :: suf) heq'
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil, h_eq, List.filter_append, List.length_append]
        generalize xs.foldl (multiLtStep T 0 (k - 1) (k - 1) β_lo)
          (n, (n : ℤ), fun _ ↦ 0) = st at hpz hz_eq ⊢
        rcases st with ⟨p, z, a⟩; rcases ev with ⟨v, c⟩; dsimp only at hpz hz_eq ⊢
        have hv_mem := (mem_multiArrivalEvents_iff hcfg U (v, c)).mp
          (heq' ▸ List.mem_append_right xs List.mem_cons_self)
        have hv_pos : 0 < v := hv_mem.1.1
        have hv_le_U : v ≤ U := hv_mem.1.2
        have hnot0 : ¬ v ≤ 0 := not_le.mpr hv_pos
        rw [multiLtStep_def, multiLtStep_def]
        simp only [hv_le_U, hnot0, ↓reduceIte]
        by_cases hck : (c : ℕ) ≤ k
        · have hcnt_eq := prefix_filter_count_eq_of_eq hcfg k xs suf hck heq'
          dsimp only at hcnt_eq
          have hle_U : (∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) v else 0) ≤
              ∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) U else 0 := by
            have _ (i : Fin K) := (isSimpleMultiClassConfig_iff.mp hcfg).1 i
            exact Finset.sum_le_sum fun i _ ↦ by
              split_ifs <;> [exact arrivalCount_mono hv_le_U; exact le_rfl]
          have hz_ge1 : 1 ≤ z := by
            have hle_UZ : (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) v : ℤ) else 0) ≤
                ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) U : ℤ) else 0 := by
              exact_mod_cast hle_U
            have hcnt_cast := sum_ite_arrivalCount_cast k μ v; dsimp only [zS] at hzS_nn; omega
          have hp_pos : 0 < p := by omega
          have hflt_len : ([(v, c)].filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length = 1 := by
            simp [hck]
          by_cases hck_lt : (c : ℕ) ≤ k - 1
          · refine ⟨by simp only [hck, hck_lt, hp_pos, ↓reduceIte],
              by simp only [hck_lt, hp_pos, ↓reduceIte]; omega,
              by simp only [hck_lt, hp_pos, ↓reduceIte, hflt_len]; omega⟩
          · have hck_eq : (c : ℕ) = (k - 1) + 1 := by omega
            have hz_cond : β_lo * ((T : ℝ) - (v : ℝ)) ≤ (z : ℝ) := by
              have hz_vR : (z : ℝ) = (n : ℝ) -
                  (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) v : ℝ) else 0) + 1 := by
                have h1 : ((xs.filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length : ℝ) + 1 =
                    ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) v : ℝ) else 0 := by
                  have := congrArg (Nat.cast (R := ℝ)) hcnt_eq
                  simpa [Nat.cast_sum, apply_ite Nat.cast] using this
                rw [hz_eq]; push_cast; linarith
              rcases eq_or_lt_of_le hv_le_U with rfl | hv_lt
              · have hfl_lt : β_lo * (S : ℝ) < (zS : ℝ) + 1 := by
                  have hzS_flR : (zS : ℝ) = (⌊β_lo * (S : ℝ)⌋₊ : ℝ) := by exact_mod_cast hzS_fl
                  rw [hzS_flR]; exact_mod_cast Nat.lt_floor_add_one (β_lo * (S : ℝ))
                have hTU : (T : ℝ) - (U : ℝ) = (S : ℝ) := by rw [NNReal.coe_sub hS_le]; ring
                have hzS_eq : (z : ℝ) = (zS : ℝ) + 1 := by rw [hz_vR]; simp [zS]
                rw [hTU, hzS_eq]; exact hfl_lt.le
              · have hTv_gt_S : S < T - v := NNReal.coe_lt_coe.mp (by
                  rw [NNReal.coe_sub (hv_le_U.trans hU_le_T)]
                  linarith [NNReal.coe_lt_coe.mpr hv_lt, NNReal.coe_sub hS_le])
                have hcone := (hcone_Ioc (T - v) ⟨hTv_gt_S, tsub_le_self⟩).1
                rw [tsub_tsub_cancel_of_le (hv_le_U.trans hU_le_T),
                  NNReal.coe_sub (hv_le_U.trans hU_le_T)] at hcone
                push_cast at hcone; linarith
            have hle_k : k - 1 + 1 ≤ k := by omega
            have hnle_k1 : ¬ k - 1 + 1 ≤ k - 1 := by omega
            have hcond : 0 < p ∧ β_lo * ((T : ℝ) - (v : ℝ)) ≤ (z : ℝ) := ⟨hp_pos, hz_cond⟩
            refine ⟨by simp only [hck_eq, hle_k, hnle_k1, hcond, and_self, ↓reduceIte],
              by simp only [hck_eq, hnle_k1, hcond, and_self, ↓reduceIte]; omega,
              by simp only [hck_eq, hnle_k1, hcond, and_self, ↓reduceIte, hflt_len]; omega⟩
        · have hcn : ¬ (c : ℕ) ≤ k - 1 := fun h ↦ hck (h.trans (Nat.sub_le k 1))
          have hcne : (c : ℕ) ≠ (k - 1) + 1 := fun h ↦ hck (by omega)
          have hflt_len : ([(v, c)].filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length = 0 := by
            simp [hck]
          refine ⟨by simp only [hck, hcn, hcne, ↓reduceIte],
            by simp only [hcn, hcne, ↓reduceIte]; exact hpz,
            by simp only [hcn, hcne, ↓reduceIte, hflt_len, add_zero]; exact hz_eq⟩
    exact (hprefix (multiArrivalEvents K μ U) [] (List.append_nil _).symm).1

/-- Coupling on the upper exit branch (`β_hi * S ≤ zS` and no class-`k + 1` arrival at `U`):
the multi-class policy agrees pathwise with the zero-switch `(k, β_hi)` policy. -/
theorem coneUpper_coupling {K : ℕ} (hK : 2 < K) {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {β_lo β_hi : ℝ} (hβ_lo : 0 < β_lo)
    (hβ_hi : β_lo < β_hi) (j : Fin (K - 2)) {n : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    let k := j.1 + 1
    let S := coneExitTime K k β_lo β_hi n μ T
    let U := T - S
    let zS : ℤ := (n : ℤ) - ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) U : ℤ) else 0
    β_hi * (S : ℝ) ≤ (zS : ℝ) → μ ⟨k + 1, by omega⟩ {U} = 0 →
    multiLtEvalList T U k k β_hi n (multiArrivalEvents K μ T) =
      multiLtEvalList T 0 k k β_hi n (multiArrivalEvents K μ T) := by
  intro k S U zS hzS_ge hna
  obtain ⟨hS_pos, hS_le, _, _, hcone_Ioc, hU_imp⟩ := coneExitTime_spec hcfg k hβ_lo hβ_hi n hT
  simp only [sum_ite_arrivalCount_cast] at hcone_Ioc hU_imp
  have hU_le_T : U ≤ T := tsub_le_self
  have hsplit := split_multiArrivalEvents_at hcfg U T
  have hpref_eq : (multiArrivalEvents K μ T).filter (fun ev ↦ decide (ev.1 ≤ U)) =
      multiArrivalEvents K μ U := filter_le_multiArrivalEvents hcfg hU_le_T
  have hpost : ∀ ev ∈ (multiArrivalEvents K μ T).filter (fun ev ↦ !decide (ev.1 ≤ U)),
      U < ev.1 := by
    intro ev hev; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hev
    exact not_le.mp hev.2
  rw [multiLtEvalList_def, multiLtEvalList_def, Int.toNat_natCast, hsplit,
    List.foldl_append, List.foldl_append, hpref_eq]
  suffices h : (multiArrivalEvents K μ U).foldl (multiLtStep T U k k β_hi)
      (n, (n : ℤ), fun _ ↦ 0) =
      (multiArrivalEvents K μ U).foldl (multiLtStep T 0 k k β_hi)
        (n, (n : ℤ), fun _ ↦ 0) by
    rw [h]; exact foldl_multiLtStep_post_eq hpost _
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ U) with hU0 | hU_pos
  · rw [← hU0]
  · obtain ⟨_, hzS_pos, _⟩ := (hU_imp hU_pos).2 hzS_ge; change 1 ≤ zS at hzS_pos
    have hprefix : ∀ pref suf : List (ℝ≥0 × Fin K), multiArrivalEvents K μ U = pref ++ suf →
        let stU := pref.foldl (multiLtStep T U k k β_hi) (n, (n : ℤ), fun _ ↦ 0)
        let st0 := pref.foldl (multiLtStep T 0 k k β_hi) (n, (n : ℤ), fun _ ↦ 0)
        stU = st0 ∧ st0.1 = st0.2.1.toNat ∧
          st0.2.1 = (n : ℤ) - ((pref.filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length : ℤ) := by
      intro pref; induction pref using List.reverseRecOn with
      | nil => intro _ _; simp
      | append_singleton xs ev ih =>
        intro suf heq
        have heq' : multiArrivalEvents K μ U = xs ++ ev :: suf := by
          simpa [List.append_assoc] using heq
        obtain ⟨h_eq, hpz, hz_eq⟩ := ih (ev :: suf) heq'
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil, h_eq, List.filter_append, List.length_append]
        generalize xs.foldl (multiLtStep T 0 k k β_hi) (n, (n : ℤ), fun _ ↦ 0) = st at hpz hz_eq ⊢
        rcases st with ⟨p, z, a⟩; rcases ev with ⟨v, c⟩; dsimp only at hpz hz_eq ⊢
        have hv_mem := (mem_multiArrivalEvents_iff hcfg U (v, c)).mp
          (heq' ▸ List.mem_append_right xs List.mem_cons_self)
        have hv_pos : 0 < v := hv_mem.1.1
        have hv_le_U : v ≤ U := hv_mem.1.2
        have hnot0 : ¬ v ≤ 0 := not_le.mpr hv_pos
        rw [multiLtStep_def, multiLtStep_def]
        simp only [hv_le_U, hnot0, ↓reduceIte]
        by_cases hck : (c : ℕ) ≤ k
        · have hcnt_eq := prefix_filter_count_eq_of_eq hcfg k xs suf hck heq'
          dsimp only at hcnt_eq
          have hle_U : (∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) v else 0) ≤
              ∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) U else 0 := by
            have _ (i : Fin K) := (isSimpleMultiClassConfig_iff.mp hcfg).1 i
            exact Finset.sum_le_sum fun i _ ↦ by
              split_ifs <;> [exact arrivalCount_mono hv_le_U; exact le_rfl]
          have hz_ge1 : 1 ≤ z := by
            have hle_UZ : (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) v : ℤ) else 0) ≤
                ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) U : ℤ) else 0 := by
              exact_mod_cast hle_U
            have hcnt_cast := sum_ite_arrivalCount_cast k μ v; dsimp only [zS] at hzS_pos; omega
          have hp_pos : 0 < p := by omega
          have hflt_len : ([(v, c)].filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length = 1 := by
            simp [hck]
          refine ⟨by simp only [hck, hp_pos, ↓reduceIte],
            by simp only [hck, hp_pos, ↓reduceIte]; omega,
            by simp only [hck, hp_pos, ↓reduceIte, hflt_len]; omega⟩
        · have hflt_len : ([(v, c)].filter (fun ev ↦ decide ((ev.2 : ℕ) ≤ k))).length = 0 := by
            simp [hck]
          by_cases hck1 : (c : ℕ) = k + 1
          · have hc_eq : c = ⟨k + 1, by omega⟩ := Fin.ext hck1
            have hv_ne_U : v ≠ U := fun h ↦ by
              subst h; rw [hc_eq, hna] at hv_mem; exact zero_ne_one hv_mem.2
            have hv_lt_U : v < U := lt_of_le_of_ne hv_le_U hv_ne_U
            have hTv_gt_S : S < T - v := NNReal.coe_lt_coe.mp (by
              rw [NNReal.coe_sub (hv_le_U.trans hU_le_T)]
              linarith [NNReal.coe_lt_coe.mpr hv_lt_U, NNReal.coe_sub hS_le])
            have hcone := (hcone_Ioc (T - v) ⟨hTv_gt_S, tsub_le_self⟩).2
            rw [tsub_tsub_cancel_of_le (hv_le_U.trans hU_le_T),
              NNReal.coe_sub (hv_le_U.trans hU_le_T)] at hcone
            push_cast at hcone
            have hpref_cnt : (xs.filter (fun x ↦ decide ((x.2 : ℕ) ≤ k))).length =
                ∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) v else 0 := by
              have hp := pairwise_lt_multiArrivalEvents hcfg U; rw [heq'] at hp
              have hsub : xs ++ [(v, c)] = multiArrivalEvents K μ v := by
                rw [← filter_le_multiArrivalEvents hcfg hv_le_U, heq', List.filter_append,
                  List.filter_cons, List.filter_eq_self.mpr fun x hx ↦ decide_eq_true
                    ((List.pairwise_append.mp hp).2.2 x hx (v, c) List.mem_cons_self).le,
                  List.filter_eq_nil_iff.mpr fun y hy ↦ by
                    simp only [decide_eq_true_eq, not_le]
                    exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y hy]
                simp
              have := congrArg (fun L : List (ℝ≥0 × Fin K) ↦
                (L.filter (fun x ↦ decide ((x.2 : ℕ) ≤ k))).length) hsub
              simpa [List.filter_append, hck, length_filter_le_multiArrivalEvents] using this
            have hzR : (z : ℝ) = (n : ℝ) -
                ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) v : ℝ) else 0 := by
              rw [hz_eq, hpref_cnt]; simp [Nat.cast_sum, apply_ite Nat.cast]
            have hnot_cond : ¬ (0 < p ∧ β_hi * ((T : ℝ) - (v : ℝ)) ≤ (z : ℝ)) := by
              rintro ⟨_, hle⟩; linarith
            refine ⟨by simp only [hck1, Nat.not_succ_le_self, hnot_cond, ↓reduceIte],
              by simp only [hck1, Nat.not_succ_le_self, hnot_cond, ↓reduceIte]; exact hpz,
              by simp only [hck1, Nat.not_succ_le_self, hnot_cond, ↓reduceIte, hflt_len, add_zero]
                 exact hz_eq⟩
          · refine ⟨by simp only [hck, hck1, ↓reduceIte],
              by simp only [hck, hck1, ↓reduceIte]; exact hpz,
              by simp only [hck, hck1, ↓reduceIte, hflt_len, add_zero]; exact hz_eq⟩
    exact (hprefix (multiArrivalEvents K μ U) [] (List.append_nil _).symm).1

private theorem length_arrivalEvents_eq_add' (μ₁ μ₂ : Measure ℝ≥0) (u : ℝ≥0) :
    (arrivalEvents μ₁ μ₂ u).length = arrivalCount μ₁ u + arrivalCount μ₂ u := by
  rw [arrivalEvents_def, List.length_mergeSort, List.length_append, offlineEvents_def,
    onlineEvents_def, List.length_map, List.length_range, List.length_map, List.length_range]

private theorem prefix_append_singleton_eq_arrivalEvents' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {u : ℝ≥0} (xs suf : List (ℝ≥0 × Bool))
    (ev : ℝ≥0 × Bool) (heq : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf) :
    xs ++ [ev] = arrivalEvents μ₁ μ₂ ev.1 := by
  have hmem : ev ∈ arrivalEvents μ₁ μ₂ u := heq ▸ List.mem_append_right xs List.mem_cons_self
  have hvu : ev.1 ≤ u := ((mem_arrivalEvents_iff hcfg u ev).mp hmem).1.2
  have hp := pairwise_lt_arrivalEvents hcfg u; rw [heq] at hp
  rw [← filter_le_arrivalEvents hcfg hvu, heq, List.filter_append, List.filter_cons]
  have hf_xs : xs.filter (fun x ↦ decide (x.1 ≤ ev.1)) = xs := List.filter_eq_self.mpr fun x hx ↦
    decide_eq_true ((List.pairwise_append.mp hp).2.2 x hx ev List.mem_cons_self).le
  have hf_suf : suf.filter (fun x ↦ decide (x.1 ≤ ev.1)) = [] := List.filter_eq_nil_iff.mpr
    fun y hy ↦ by
      simp only [decide_eq_true_eq, not_le]
      exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y hy
  simp [hf_xs, hf_suf]

private theorem prefix_length_succ_eq_total_arrivalCount' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {u : ℝ≥0} (xs suf : List (ℝ≥0 × Bool))
    (ev : ℝ≥0 × Bool) (heq : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf) :
    xs.length + 1 = arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1 := by
  have hlen := congrArg List.length (prefix_append_singleton_eq_arrivalEvents' hcfg xs suf ev heq)
  simpa [length_arrivalEvents_eq_add'] using hlen

private theorem ltEvalList_all_accept_of_before' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) (n : ℕ) (T u : ℝ≥0)
    (hcond : ∀ ev ∈ arrivalEvents μ₁ μ₂ u, arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1 ≤ n ∧
      β * ((T : ℝ) - (ev.1 : ℝ)) ≤
        (n : ℝ) - (((arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1) - 1 : ℕ) : ℝ)) :
    (ltEvalList β T n (arrivalEvents μ₁ μ₂ u)).2.1 =
      (n : ℤ) - ((arrivalCount μ₁ u : ℤ) + (arrivalCount μ₂ u : ℤ)) := by
  have hpref : ∀ pref suf : List (ℝ≥0 × Bool), arrivalEvents μ₁ μ₂ u = pref ++ suf →
      (pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).1 = n - pref.length ∧
      (pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.1 = (n : ℤ) - (pref.length : ℤ) := by
    intro pref; induction pref using List.reverseRecOn with
    | nil => intro _ _; simp
    | append_singleton xs ev ih =>
      intro suf heq
      have heq' : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf := by
        simpa [List.append_assoc] using heq
      obtain ⟨hp, hz⟩ := ih (ev :: suf) heq'
      have hcnt := prefix_length_succ_eq_total_arrivalCount' hcfg xs suf ev heq'
      obtain ⟨hle_n, hge_β⟩ := hcond ev (heq' ▸ List.mem_append_right xs List.mem_cons_self)
      rw [← hcnt] at hle_n hge_β; rw [Nat.add_sub_cancel] at hge_β
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at hp hz ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at hp hz
      have hp_pos : 0 < p := by omega
      have hz_ge : β * ((T : ℝ) - (ev.1 : ℝ)) ≤ (z : ℝ) := by
        have hzR : (z : ℝ) = (n : ℝ) - (xs.length : ℝ) := by rw [hz]; push_cast; ring
        linarith
      rcases ev with ⟨v, b⟩; rw [ltStep_def]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hp_pos, hz_ge, and_self] <;>
        exact ⟨by omega, by omega⟩
  rw [ltEvalList_def, Int.toNat_natCast,
    (hpref (arrivalEvents μ₁ μ₂ u) [] (List.append_nil _).symm).2,
    length_arrivalEvents_eq_add', Nat.cast_add]

/-- On the lower-exit branch (outside `⋃ m ∈ Icc 1 n, coneUpperPreSet`) and away from the
finite atom set `{hitGridElapsed β_lo T m | m ∈ Icc 1 n}`, the lower two-class process
`(prefixMeasure (k - 1) μ, μ k)` strictly crosses below `β_lo * S` at the cone exit time
`S = coneExitTime K k β_lo β_hi n μ T`. -/
theorem coneLower_samplePath_at_exit {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {k : ℕ} (hk0 : 1 ≤ k) (hkK : k + 1 < K)
    {β_lo β_hi : ℝ} (hβ_lo : 0 < β_lo) (hβ_hi : β_lo < β_hi) {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (hlo : β_lo * (T : ℝ) < (n : ℝ)) (hhi : (n : ℝ) < β_hi * (T : ℝ))
    (hnot_upper : (prefixMeasure k μ, μ ⟨k + 1, hkK⟩) ∉
      ⋃ m ∈ Finset.Icc 1 n, coneUpperPreSet β_lo β_hi n T m)
    (hnoatom : ∀ m ∈ Finset.Icc 1 n, prefixMeasure k μ {hitGridElapsed β_lo T m} = 0) :
    let M_lo := prefixMeasure (k - 1) μ
    let c_k : Fin K := ⟨k, by omega⟩
    let S := coneExitTime K k β_lo β_hi n μ T
    let U := T - S
    let zS : ℤ := (n : ℤ) - (arrivalCount (prefixMeasure k μ) U : ℤ)
    (zS : ℝ) ≤ β_lo * (S : ℝ) ∧ 0 < S ∧ S < T ∧
      samplePath β_lo n M_lo (μ c_k) T S = zS ∧
      (samplePath β_lo n M_lo (μ c_k) T S : ℝ) < β_lo * (S : ℝ) := by
  intro M_lo c_k S U zS
  let M_le := prefixMeasure k μ
  have hcfg' := isSimpleMultiClassConfig_iff.mp hcfg
  have _ : IsLocallyFiniteMeasure M_le := by
    dsimp only [M_le]; rw [prefixMeasure_def]; exact isLocallyFiniteMeasure_finsetSum hcfg'.1 _
  have hint_le : M_le.IsIntegerValued := by
    dsimp only [M_le]; rw [prefixMeasure_def]
    exact Finset.isIntegerValued_sum _ fun i _ ↦ hcfg'.2.1 i
  have hcntM (u : ℝ≥0) :
      (∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) u else 0) = arrivalCount M_le u :=
    (arrivalCount_prefixMeasure hcfg k u).symm
  have hI_disj : Disjoint (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ k - 1) {c_k} :=
    Finset.disjoint_singleton_right.mpr
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, c_k]; omega)
  have hI_eq : Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k - 1) ∪ {c_k} =
      Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, c_k]; omega
  have hcfg_lo : IsSimpleDisjointConfig M_lo (μ c_k) := by
    simpa [M_lo, prefixMeasure_def, Finset.sum_singleton] using
      isSimpleDisjointConfig_finsetSum hcfg hI_disj
  have hcnt_sum (u : ℝ≥0) : arrivalCount M_lo u + arrivalCount (μ c_k) u = arrivalCount M_le u := by
    have h1 := arrivalCount_finsetSum hcfg
      (Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k - 1) ∪ {c_k}) u
    have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k - 1) ∪ {c_k}, μ i = M_le := by
      rw [hI_eq, ← prefixMeasure_def]
    rw [h3, Finset.sum_union hI_disj, Finset.sum_singleton] at h1
    have h2 := arrivalCount_finsetSum hcfg (Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k - 1)) u
    have hI_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k - 1), μ i) = M_lo :=
      (prefixMeasure_def (k - 1) μ).symm
    rw [hI_sum] at h2
    rw [h1, h2]
  have hS_lt_T : S < T := coneExitTime_lt_of_mem_Ioo hcfg k hβ_lo hβ_hi hT hlo hhi
  have hU_pos : 0 < U := tsub_pos_of_lt hS_lt_T
  have hchar := (coneUpperPreSet_characterization hcfg hkK hβ_lo hβ_hi hT hlo hhi).1
  have hzS_lt_hi : (zS : ℝ) < β_hi * (S : ℝ) := not_le.mp (mt hchar.mp hnot_upper)
  have hspec := coneExitTime_spec hcfg k hβ_lo hβ_hi n hT
  simp only [hcntM] at hspec
  obtain ⟨hS_pos, hS_le, hS_cases, _, hcone_Ioc, hU_imp⟩ := hspec
  have hzS_le : (zS : ℝ) ≤ β_lo * (S : ℝ) := hS_cases.resolve_right hzS_lt_hi.not_ge
  obtain ⟨hM_atom, hzS_nn, hzS_fl⟩ := (hU_imp hU_pos).1 hzS_le
  have hM_atom' : M_le {U} = 1 := by
    simpa [M_le, prefixMeasure_def, Finset.sum_filter] using hM_atom
  have hzS_strict : (zS : ℝ) < β_lo * (S : ℝ) := by
    refine lt_of_le_of_ne hzS_le fun heq ↦ ?_
    have hzS_pos : 0 < zS := Int.cast_pos.mp (heq.symm ▸ mul_pos hβ_lo (NNReal.coe_pos.mpr hS_pos))
    set m : ℕ := zS.toNat
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by dsimp only [m, zS]; omega
    have hmR : (m : ℝ) = (zS : ℝ) := by
      have hz0 : 0 ≤ zS := by dsimp only [zS, M_le, U, S]; exact hzS_nn
      dsimp only [m]; exact_mod_cast Int.toNat_of_nonneg hz0
    have hS_eq : S = hitGridRem β_lo m := NNReal.eq (by
      rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_lo hβ_lo.le, NNReal.coe_natCast,
        hmR, heq, mul_div_cancel_left₀ _ hβ_lo.ne'])
    have hU_eq : U = hitGridElapsed β_lo T m := by rw [hitGridElapsed_def, ← hS_eq]
    rw [hU_eq, hnoatom m (Finset.mem_Icc.mpr ⟨hm1, hmn⟩)] at hM_atom'
    exact zero_ne_one hM_atom'
  have hsp_eq : samplePath β_lo n M_lo (μ c_k) T S = zS := by
    rw [samplePath_def, show T - S = U from rfl]
    have hbefore : ∀ ev ∈ arrivalEvents M_lo (μ c_k) U,
        arrivalCount M_lo ev.1 + arrivalCount (μ c_k) ev.1 ≤ n ∧
        β_lo * ((T : ℝ) - (ev.1 : ℝ)) ≤
          (n : ℝ) - (((arrivalCount M_lo ev.1 + arrivalCount (μ c_k) ev.1) - 1 : ℕ) : ℝ) := by
      intro ev hev
      obtain ⟨⟨hev0, hevU⟩, _⟩ := (mem_arrivalEvents_iff hcfg_lo U ev).mp hev
      have hcnt_le_U : arrivalCount M_le ev.1 ≤ arrivalCount M_le U := arrivalCount_mono hevU
      have hle_n : arrivalCount M_lo ev.1 + arrivalCount (μ c_k) ev.1 ≤ n := by
        have hle_U : arrivalCount M_le U ≤ n := by dsimp only [M_le, U, S] at hzS_nn ⊢; omega
        rw [hcnt_sum]; exact hcnt_le_U.trans hle_U
      refine ⟨hle_n, ?_⟩
      rcases eq_or_lt_of_le hevU with hev_eq | hev_lt
      · have hcnt_ge1 : 1 ≤ arrivalCount M_le U := by
          have h1 : (1 : ℝ≥0∞) ≤ M_le (Set.Ioc 0 U) :=
            hM_atom'.symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr ⟨hU_pos, le_rfl⟩))
          rw [← natCast_arrivalCount_eq hint_le U] at h1; exact_mod_cast h1
        rw [hev_eq, hcnt_sum, show (T - S : ℝ≥0) = U from rfl] at *
        dsimp only [zS, M_le] at hzS_fl ⊢
        have hfl_lt : β_lo * (S : ℝ) < (zS : ℝ) + 1 := by
          dsimp only [zS, M_le]; rw [hzS_fl]; exact_mod_cast Nat.lt_floor_add_one (β_lo * (S : ℝ))
        have hTU : (T : ℝ) - (U : ℝ) = (S : ℝ) := by rw [NNReal.coe_sub hS_le]; ring
        have hrhs : (n : ℝ) - ((arrivalCount (prefixMeasure k μ) U - 1 : ℕ) : ℝ) =
            (zS : ℝ) + 1 := by
          dsimp only [zS]; dsimp only [M_le] at hcnt_ge1
          exact_mod_cast (by omega : (n : ℤ) - ((arrivalCount (prefixMeasure k μ) U - 1 : ℕ) : ℤ) =
            (n : ℤ) - (arrivalCount (prefixMeasure k μ) U : ℤ) + 1)
        rw [hTU, hrhs]; exact hfl_lt.le
      · have hev_le_T : ev.1 ≤ T := hevU.trans tsub_le_self
        have hS_lt_Tev : S < T - ev.1 := NNReal.coe_lt_coe.mp (by
          rw [NNReal.coe_sub hev_le_T]
          linarith [NNReal.coe_lt_coe.mpr hev_lt, NNReal.coe_sub hS_le])
        have hcone := (hcone_Ioc (T - ev.1) ⟨hS_lt_Tev, tsub_le_self⟩).1
        rw [tsub_tsub_cancel_of_le hev_le_T, NNReal.coe_sub hev_le_T, ← hcnt_sum] at hcone
        have hsub_le : ((arrivalCount M_lo ev.1 + arrivalCount (μ c_k) ev.1 - 1 : ℕ) : ℝ) ≤
            ((arrivalCount M_lo ev.1 + arrivalCount (μ c_k) ev.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le _ 1)
        linarith
    rw [ltEvalList_all_accept_of_before' hcfg_lo β_lo n T U hbefore, ← Nat.cast_add, hcnt_sum]
  exact ⟨hzS_le, hS_pos, hS_lt_T, hsp_eq, hsp_eq ▸ hzS_strict⟩

end Papers.arxiv_2403_11443
