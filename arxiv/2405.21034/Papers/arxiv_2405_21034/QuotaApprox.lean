module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.QuotaBudget
public import Papers.arxiv_2405_21034.QuotaReduction

import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quota $k$-Watchman Route Approximations in a Simple Polygon (Section 4)

This module assembles the complete Section 4 approximation algorithms for the anchored quota
$k$-watchman route problem (Q$k$-WRP) in an arbitrary simple polygon
(`main.tex:153-217`):

## Main definitions
* `BudgetWatchmanSubroutine`: clean parametric interface for the budgeted single-watchman
  subroutine of **Lemma 4 (`lem:budget_watchman`, `main.tex:167-170`)**.
* `canonicalBudgetWatchmanSubroutine`: unconditional instantiation of `BudgetWatchmanSubroutine`
  backed by `QuotaBudget.budgetWatchmanRoute` under standard Lean axioms.
* `quotaBudgetOracle`: the per-radius Boolean threshold oracle probed by `Cslib.Query.lowerBoundQ`.
* `doublingScheduleCount`, `multiplicativeScheduleCount`: exact outer-loop iteration counts for
  the doubling and $(1 + \varepsilon)$-multiplicative radius schedules.

## Main results
* `singleQuotaOptInDisk_bounds_of_gt_half_opt`: **Lemma 3 (`main.tex:159-164`)** connecting
  `singleQuotaOptInDisk s hs r A` to `quotaOptLength s hs k A` whenever `OPT / 2 < r`.
* `quota_kWRP_three_plus_eps_of_subroutine`, `quota_kWRP_three_plus_eps_approx`:
  **Theorem 2 (`main.tex:204-209`)** — $(3 + 4\varepsilon + \varepsilon^2)$- and
  $(3 + \varepsilon')$-approximation with $O(\log(n/\varepsilon') \log n)$ oracle queries
  (weighted cost $O((n^5 / \varepsilon'^6) \log(n / \varepsilon') \log n)$).
* `quota_kWRP_two_plus_eps_of_subroutine`, `quota_kWRP_two_plus_eps_approx`:
  **Improved $(2 + \varepsilon')$-approximation (`main.tex:211-217`)** —
  $(2 + 4\varepsilon + 2\varepsilon^2)$- and $(2 + \varepsilon')$-approximation with
  $O((1 / \varepsilon') \log(n / \varepsilon') \log n)$ oracle queries
  (weighted cost $O((n^5 / \varepsilon'^7) \log(n / \varepsilon') \log n)$).
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ENNReal Real unitInterval

public section

/-! ### Part 1: Budgeted Watchman Subroutine Interface and Zero-Radius Base Case -/

/-- Specification of the budgeted single-watchman subroutine (**Lemma 4**, `main.tex:167-170`):
given radius `r ≥ 0`, budget `B ≥ 0`, and accuracy `ε > 0`, it returns an anchored tour in
`geodesicDisk s hs (r + ε * r)` of length at most `(1 + ε) * B` seeing at least as much visibility
area as any `B`-length tour within `geodesicDisk s hs r`. -/
structure BudgetWatchmanSubroutine (P : SimplePolygon ℝ ℂ)
    {s : ℂ} (hs : s ∈ polygonRegion P) where
  /-- Computes the budgeted watchman route for `(r, B, ε)`. -/
  run : (r B ε : ℝ) → 0 ≤ r → 0 ≤ B → 0 < ε → AnchoredTour P s hs
  /-- The returned tour has length at most `(1 + ε) * B`. -/
  length_le : ∀ {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε),
    tourLength (run r B ε hr hB hε) ≤ ENNReal.ofReal ((1 + ε) * B)
  /-- The returned tour stays within `geodesicDisk s hs (r + ε * r)`. -/
  image_subset : ∀ {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε),
    tourImage (run r B ε hr hB hε) ⊆ geodesicDisk s hs (r + ε * r)
  /-- The returned tour sees at least as much area as any `B`-length tour in `geodesicDisk s hs r`.
  -/
  vis_ge : ∀ {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε) (γ : AnchoredTour P s hs),
    tourImage γ ⊆ geodesicDisk s hs r →
    tourLength γ ≤ ENNReal.ofReal B →
    volume (visibilityRegion (polygonRegion P) (tourImage γ)) ≤
      volume (visibilityRegion (polygonRegion P) (tourImage (run r B ε hr hB hε)))

/-- Unconditional instantiation of `BudgetWatchmanSubroutine` from `QuotaBudget.budgetWatchmanRoute`
under standard Lean axioms. -/
noncomputable def canonicalBudgetWatchmanSubroutine (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) : BudgetWatchmanSubroutine P hs where
  run := fun r B ε hr hB hε ↦ budgetWatchmanRoute P hs r B ε hr hB hε
  length_le := fun hr hB hε ↦ tourLength_budgetWatchmanRoute_le P hs hr hB hε
  image_subset := fun hr hB hε ↦ tourImage_budgetWatchmanRoute_subset P hs hr hB hε
  vis_ge := fun hr hB hε _ hdisk hlen ↦
    volume_visibilityRegion_le_budgetWatchmanRoute P hs hr hB hε hdisk hlen

/-- The zero-radius geodesic disk consists solely of the anchor `s`. -/
private lemma geodesicDisk_zero_eq_singleton {P : SimplePolygon ℝ ℂ}
    {s : ℂ} (hs : s ∈ polygonRegion P) :
    geodesicDisk s hs 0 = {s} := by
  ext z
  rw [mem_geodesicDisk_iff, mem_singleton_iff, ENNReal.ofReal_zero]
  constructor
  · rintro ⟨hzP, hdist⟩
    have hed : edist s z ≤ 0 :=
      (TauCeti.edist_le_intrinsicEDist (⟨s, hs⟩ : polygonRegion P) ⟨z, hzP⟩).trans hdist
    exact (edist_eq_zero.mp (le_antisymm hed bot_le)).symm
  · rintro rfl
    exact ⟨hs, by simp⟩

/-- When `minQuotaRadius s hs A = 0`, the trivial length-`0` tours anchored at `s` already achieve
visibility quota `A`. -/
private lemma trivial_quota_routes_of_minQuotaRadius_eq_zero (P : SimplePolygon ℝ ℂ)
    [NeZero P.numVertices] {s : ℂ} (hs : s ∈ polygonRegion P) {A : ℝ≥0∞} {k : ℕ} (hk : 0 < k)
    (hA : A ≤ polygonArea P) (hr0 : minQuotaRadius s hs A = 0) :
    ∃ Γ : Fin k → AnchoredTour P s hs,
      IsQuotaWatchmanRoutes A Γ ∧ maxTourLength Γ = 0 := by
  let Γ : Fin k → AnchoredTour P s hs := fun _ ↦ Path.refl (⟨s, hs⟩ : polygonRegion P)
  refine ⟨Γ, ?_, ?_⟩
  · rw [isQuotaWatchmanRoutes_iff, ← visibilityRegion_iUnion]
    have hV0 := volume_visibilityRegion_geodesicDisk_minQuotaRadius P hs hA
    rw [hr0, geodesicDisk_zero_eq_singleton hs] at hV0
    have hsub : ({s} : Set ℂ) ⊆ ⋃ i : Fin k, tourImage (Γ i) := by
      intro z hz
      rw [mem_singleton_iff.mp hz, mem_iUnion]
      exact ⟨⟨0, hk⟩, start_mem_tourImage (Γ ⟨0, hk⟩)⟩
    exact hV0.trans (measure_mono (visibilityRegion_mono hsub))
  · apply le_antisymm _ bot_le
    rw [maxTourLength_le_iff]
    intro i
    dsimp only [Γ]
    rw [tourLength_refl]; exact le_rfl

/-! ### Part 2: Lemma 3 Tight Coupling and Strict Bracketing Schedules -/

/-- **Lemma 3 (Strict-Radius Form, `main.tex:159-164`)**: whenever `0 < k` and `r` strictly exceeds
`quotaOptLength s hs k A / 2` (i.e., `quotaOptLength s hs k A < ENNReal.ofReal (2 * r)`), every
near-optimal `k`-watchman solution lies inside `geodesicDisk s hs r`, giving
`quotaOptLength s hs k A ≤ singleQuotaOptInDisk s hs r A ≤ k * quotaOptLength s hs k A`. -/
theorem singleQuotaOptInDisk_bounds_of_gt_half_opt {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ} (hk : 0 < k) {A : ℝ≥0∞} {r : ℝ}
    (hopt_lt : quotaOptLength s hs k A < ENNReal.ofReal (2 * r)) :
    quotaOptLength s hs k A ≤ singleQuotaOptInDisk s hs r A ∧
    singleQuotaOptInDisk s hs r A ≤ (k : ℝ≥0∞) * quotaOptLength s hs k A := by
  constructor
  · exact quotaOptLength_le_singleQuotaOptInDisk hk r A
  · have hopt_ne_top : quotaOptLength s hs k A ≠ ⊤ :=
      (lt_of_lt_of_le hopt_lt (le_of_lt ENNReal.ofReal_lt_top)).ne
    set OPT := (quotaOptLength s hs k A).toReal
    have hOPT_nn : 0 ≤ OPT := ENNReal.toReal_nonneg
    have hOPT_eq : ENNReal.ofReal OPT = quotaOptLength s hs k A := ENNReal.ofReal_toReal hopt_ne_top
    have hOPT_lt_2r : OPT < 2 * r := by
      rw [← hOPT_eq] at hopt_lt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hOPT_nn).mp hopt_lt
    -- For every `η > 0` with `OPT + η ≤ 2 * r`, there is a feasible `Γ` with `maxTourLength Γ ≤ OPT
    -- + η`.
    have hbound_eps : ∀ η : ℝ, 0 < η → OPT + η ≤ 2 * r →
        singleQuotaOptInDisk s hs r A ≤ ENNReal.ofReal ((k : ℝ) * (OPT + η)) := by
      intro η hη hηr
      have hlt : quotaOptLength s hs k A < ENNReal.ofReal (OPT + η) := by
        rw [← hOPT_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨Γ, hfeas, hmax_lt⟩ := quotaOptLength_lt_iff.mp hlt
      have hmax_le : maxTourLength Γ ≤ ENNReal.ofReal (2 * r) :=
        hmax_lt.le.trans (ENNReal.ofReal_le_ofReal hηr)
      have hsingle := (single_quota_opt_bounds_of_feasible hk hfeas hmax_le).1
      calc singleQuotaOptInDisk s hs r A
          ≤ (k : ℝ≥0∞) * maxTourLength Γ := hsingle
        _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal (OPT + η) :=
            mul_le_mul_of_nonneg_left hmax_lt.le bot_le
        _ = ENNReal.ofReal ((k : ℝ) * (OPT + η)) := by
            rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    -- Take `η → 0+` to conclude `singleQuotaOptInDisk s hs r A ≤ k * OPT`.
    have hfin_single : singleQuotaOptInDisk s hs r A ≠ ⊤ := by
      have hη : 0 < (2 * r - OPT) / 2 := half_pos (by linarith)
      exact (lt_of_le_of_lt (hbound_eps _ hη (by linarith)) ENNReal.ofReal_lt_top).ne
    have hle_real : (singleQuotaOptInDisk s hs r A).toReal ≤ (k : ℝ) * OPT := by
      by_contra hgt
      push Not at hgt
      let L := (singleQuotaOptInDisk s hs r A).toReal
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      let η := min ((2 * r - OPT) / 2) ((L - (k : ℝ) * OPT) / (2 * (k : ℝ)))
      have hη_pos : 0 < η := lt_min (half_pos (by linarith)) (div_pos (by linarith) (by positivity))
      have hη_r : OPT + η ≤ 2 * r := by
        have := min_le_left ((2 * r - OPT) / 2) ((L - (k : ℝ) * OPT) / (2 * (k : ℝ)))
        linarith
      have hle1 := hbound_eps η hη_pos hη_r
      have hle2 : L ≤ (k : ℝ) * (OPT + η) := ENNReal.toReal_le_of_le_ofReal (by positivity) hle1
      have hη_le : η ≤ (L - (k : ℝ) * OPT) / (2 * (k : ℝ)) := min_le_right _ _
      have hmul : (k : ℝ) * η ≤ (L - (k : ℝ) * OPT) / 2 := by
        have := mul_le_mul_of_nonneg_left hη_le hkR.le
        have hsimp : (k : ℝ) * ((L - (k : ℝ) * OPT) / (2 * (k : ℝ))) = (L - (k : ℝ) * OPT) / 2 := by
          field_simp
        linarith
      linarith
    calc singleQuotaOptInDisk s hs r A
        = ENNReal.ofReal (singleQuotaOptInDisk s hs r A).toReal :=
          (ENNReal.ofReal_toReal hfin_single).symm
      _ ≤ ENNReal.ofReal ((k : ℝ) * OPT) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (k : ℝ) * ENNReal.ofReal OPT := ENNReal.ofReal_mul (Nat.cast_nonneg k)
      _ = (k : ℝ≥0∞) * quotaOptLength s hs k A := by rw [ENNReal.ofReal_natCast, hOPT_eq]

/-- `r_min ≤ OPT / 2` and `OPT ≤ 9 * n * r_min` for any simple polygon `P`, `0 < k`, and
`A ≤ polygonArea P`. -/
theorem quotaOptLength_bounds_of_minQuotaRadius (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {k : ℕ} (hk : 0 < k) {A : ℝ≥0∞}
    (hA : A ≤ polygonArea P) :
    ENNReal.ofReal (2 * minQuotaRadius s hs A) ≤ quotaOptLength s hs k A ∧
    quotaOptLength s hs k A ≤ ENNReal.ofReal (9 * (P.numVertices : ℝ) * minQuotaRadius s hs A) := by
  constructor
  · refine le_quotaOptLength fun Γ hfeas ↦ ?_
    by_cases htop : maxTourLength Γ = ⊤
    · rw [htop]; exact le_top
    · have hhalf := minQuotaRadius_le_half_maxTourLength hfeas htop
      calc ENNReal.ofReal (2 * minQuotaRadius s hs A)
          ≤ ENNReal.ofReal (maxTourLength Γ).toReal := ENNReal.ofReal_le_ofReal (by linarith)
        _ = maxTourLength Γ := ENNReal.ofReal_toReal htop
  · exact (quotaOptLength_le_singleQuotaOptInDisk hk (minQuotaRadius s hs A) A).trans
      (bounding_gamma_prime P hs hA le_rfl).2

/-- **Strict Doubling Bracketing**: if `0 < rMin`, `rMin ≤ OPT / 2`, and `OPT ≤ 9 * n * rMin`,
then among `t ≤ Nat.log 2 (9 * n) + 1`, there exists `t` with `OPT / 2 < 2^t * rMin ≤ OPT`. -/
theorem exists_strict_doubling_radius {n : ℕ} {rMin OPT : ℝ}
    (hrMin : 0 < rMin) (hlo : rMin ≤ OPT / 2) (hhi : OPT ≤ 9 * (n : ℝ) * rMin) :
    ∃ t : ℕ, t ≤ Nat.log 2 (9 * n) + 1 ∧
      OPT / 2 < (2 : ℝ) ^ t * rMin ∧
      (2 : ℝ) ^ t * rMin ≤ OPT := by
  let N := Nat.log 2 (9 * n) + 1
  let S := (Finset.range (N + 1)).filter (fun t ↦ OPT / 2 < (2 : ℝ) ^ t * rMin)
  have hS_ne : S.Nonempty := by
    refine ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
    have hpow : (9 * n : ℕ) < 2 ^ N := Nat.lt_pow_succ_log_self (by norm_num) (9 * n)
    have hpowR : (9 * (n : ℝ)) < (2 : ℝ) ^ N := by exact_mod_cast hpow
    nlinarith
  let t := S.min' hS_ne
  have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
  have ht_le : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_gt : OPT / 2 < (2 : ℝ) ^ t * rMin := (Finset.mem_filter.mp ht_mem).2
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, one_mul] at ht_gt
    linarith
  let m := t - 1
  have hm_lt : m < t := by omega
  have hm_not : m ∉ S := fun hm ↦ not_le.mpr hm_lt (Finset.min'_le S m hm)
  have hm_range : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hm_le : (2 : ℝ) ^ m * rMin ≤ OPT / 2 := by
    by_contra hgt
    push Not at hgt
    exact hm_not (Finset.mem_filter.mpr ⟨hm_range, hgt⟩)
  have hpow_eq : (2 : ℝ) ^ t * rMin = 2 * ((2 : ℝ) ^ m * rMin) := by
    rw [show t = m + 1 by omega, pow_succ]; ring
  exact ⟨t, ht_le, ht_gt, by linarith⟩

/-- **Strict Multiplicative $(1 + \varepsilon)$ Bracketing**: if `0 < n`, `0 < rMin`, `0 < ε`,
`rMin ≤ OPT / 2`, and `OPT ≤ 9 * n * rMin`, then among
`t ≤ Nat.ceil (Real.log (9 * n) / Real.log (1 + ε)) + 1`, there exists `t` with
`OPT / 2 < (1 + ε)^t * rMin ≤ (1 + ε) * (OPT / 2)`. -/
theorem exists_strict_multiplicative_radius {n : ℕ} {rMin OPT ε : ℝ}
    (hn : 0 < n) (hrMin : 0 < rMin) (hε : 0 < ε)
    (hlo : rMin ≤ OPT / 2) (hhi : OPT ≤ 9 * (n : ℝ) * rMin) :
    let T := Nat.ceil (Real.log (9 * (n : ℝ)) / Real.log (1 + ε)) + 1
    ∃ t : ℕ, t ≤ T ∧
      OPT / 2 < (1 + ε) ^ t * rMin ∧
      (1 + ε) ^ t * rMin ≤ (1 + ε) * (OPT / 2) := by
  dsimp only
  set T0 := Nat.ceil (Real.log (9 * (n : ℝ)) / Real.log (1 + ε))
  set T := T0 + 1
  have h1ε_gt : (1 : ℝ) < 1 + ε := by linarith
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε_gt
  have h9n_pos : (0 : ℝ) < 9 * (n : ℝ) := by positivity
  have hT0_pow : 9 * (n : ℝ) ≤ (1 + ε) ^ T0 := by
    have hceil : Real.log (9 * (n : ℝ)) / Real.log (1 + ε) ≤ (T0 : ℝ) := Nat.le_ceil _
    have hmul : Real.log (9 * (n : ℝ)) ≤ Real.log (1 + ε) * (T0 : ℝ) := by
      have := (div_le_iff₀ hlog_pos).mp hceil
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log h9n_pos, Real.exp_mul, Real.exp_log h1ε_pos, Real.rpow_natCast] at hexp
    exact hexp
  have hT_pow : 9 * (n : ℝ) < (1 + ε) ^ T := by
    have hlt : (1 + ε) ^ T0 < (1 + ε) ^ T0 * (1 + ε) :=
      lt_mul_of_one_lt_right (by positivity) h1ε_gt
    rw [show T = T0 + 1 from rfl, pow_succ]
    linarith
  let S := (Finset.range (T + 1)).filter (fun t ↦ OPT / 2 < (1 + ε) ^ t * rMin)
  have hS_ne : S.Nonempty := by
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
    nlinarith
  let t := S.min' hS_ne
  have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
  have ht_le : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_gt : OPT / 2 < (1 + ε) ^ t * rMin := (Finset.mem_filter.mp ht_mem).2
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, one_mul] at ht_gt
    linarith
  let m := t - 1
  have hm_lt : m < t := by omega
  have hm_not : m ∉ S := fun hm ↦ not_le.mpr hm_lt (Finset.min'_le S m hm)
  have hm_range : m ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
  have hm_le : (1 + ε) ^ m * rMin ≤ OPT / 2 := by
    by_contra hgt
    push Not at hgt
    exact hm_not (Finset.mem_filter.mpr ⟨hm_range, hgt⟩)
  have hpow_eq : (1 + ε) ^ t * rMin = (1 + ε) * ((1 + ε) ^ m * rMin) := by
    rw [show t = m + 1 by omega, pow_succ]; ring
  exact ⟨t, ht_le, ht_gt, by rw [hpow_eq]; nlinarith⟩

/-! ### Part 3: Per-Radius Binary Search (`Cslib.Query.lowerBoundQ`) and Route Construction -/

/-- The Boolean threshold predicate probed by `Cslib.Query.lowerBoundQ` at radius `r`: returns
`true` if the budgeted watchman route for budget `B_j` sees strictly less area than `A`, and
`false` once quota `A` is met (`main.tex:187`). -/
noncomputable def quotaBudgetTest {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (sub : BudgetWatchmanSubroutine P hs) (A : ℝ≥0∞) (r rMin ε : ℝ)
    (hr : 0 ≤ r) (hrMin : 0 ≤ rMin) (hε : 0 < ε) (j : ℕ) : Bool := by
  classical
  have hB : 0 ≤ quotaBudgetVal P.numVertices rMin ε j := by
    rw [quotaBudgetVal_eq]; positivity
  exact decide (volume (visibilityRegion (polygonRegion P)
    (tourImage (sub.run r (quotaBudgetVal P.numVertices rMin ε j) ε hr hB hε))) < A)

/-- The budget index returned by `Cslib.Query.lowerBoundQ` at radius `r`. -/
noncomputable def quotaBudgetSearchIdx {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (sub : BudgetWatchmanSubroutine P hs) (A : ℝ≥0∞) (r rMin ε : ℝ)
    (hr : 0 ≤ r) (hrMin : 0 ≤ rMin) (hε : 0 < ε) : ℕ :=
  (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).eval
    (Cslib.Query.ProbeQuery.oracleOf (quotaBudgetTest sub A r rMin ε hr hrMin hε))

/-- Query-count bound for a single radius `r`: at most
`Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1` oracle calls (`O(log(n / ε))`). -/
theorem quotaBudgetSearch_query_count {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (sub : BudgetWatchmanSubroutine P hs) (A : ℝ≥0∞) (r rMin ε : ℝ)
    (hr : 0 ≤ r) (hrMin : 0 ≤ rMin) (hε : 0 < ε) :
    (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).countQueries
      (Cslib.Query.ProbeQuery.oracleOf (quotaBudgetTest sub A r rMin ε hr hrMin hε)) ≤
        Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1 :=
  budgetBinarySearch_query_count P.numVertices ε _

/-- Weighted cost bound for a single radius `r` when each call to the budgeted watchman subroutine
has cost at most `W` (e.g., `O(n^5 / ε^6)`): at most
`W * (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1)`. -/
theorem quotaBudgetSearch_weighted_cost {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (sub : BudgetWatchmanSubroutine P hs) (A : ℝ≥0∞) (r rMin ε : ℝ)
    (hr : 0 ≤ r) (hrMin : 0 ≤ rMin) (hε : 0 < ε)
    (weight : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ) {W : ℕ}
    (hW : ∀ m, m < quotaBudgetSteps P.numVertices ε + 1 → weight (.probe m) ≤ W) :
    (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).cost
      (Cslib.Query.ProbeQuery.oracleOf (quotaBudgetTest sub A r rMin ε hr hrMin hε)) weight ≤
        W * (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1) := by
  have h := Cslib.Query.cost_lowerBoundQ_le
    (lo := 0) (hi := quotaBudgetSteps P.numVertices ε + 1)
    (Cslib.Query.ProbeQuery.oracleOf (quotaBudgetTest sub A r rMin ε hr hrMin hε))
    weight (fun m _ hm ↦ hW m hm)
  rwa [Nat.sub_zero] at h

/-- **Step 2 Correctness (`main.tex:187, 194`)**: for any `r ≥ r_min > 0`, running
`Cslib.Query.lowerBoundQ` finds a budget index `j* ≤ quotaBudgetSteps n ε` whose returned tour
`γ'` satisfies `A ≤ volume (V(γ'))`, `tourImage γ' ⊆ geodesicDisk s hs (r + ε * r)`, and
`tourLength γ' ≤ (1 + ε)^2 * singleQuotaOptInDisk s hs r A`. -/
theorem quotaBudgetSearch_spec (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) (sub : BudgetWatchmanSubroutine P hs)
    {A : ℝ≥0∞} {r ε : ℝ} (hA : A ≤ polygonArea P) (hrMin_pos : 0 < minQuotaRadius s hs A)
    (hr_ge : minQuotaRadius s hs A ≤ r) (hε : 0 < ε) :
    let rMin := minQuotaRadius s hs A
    let hr : 0 ≤ r := hrMin_pos.le.trans hr_ge
    let j := quotaBudgetSearchIdx sub A r rMin ε hr hrMin_pos.le hε
    let B := quotaBudgetVal P.numVertices rMin ε j
    let hB : 0 ≤ B := by dsimp only [B]; rw [quotaBudgetVal_eq]; positivity
    let γ' := sub.run r B ε hr hB hε
    j ≤ quotaBudgetSteps P.numVertices ε ∧
    A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ')) ∧
    tourImage γ' ⊆ geodesicDisk s hs (r + ε * r) ∧
    tourLength γ' ≤ ENNReal.ofReal ((1 + ε) ^ 2 * (singleQuotaOptInDisk s hs r A).toReal) := by
  dsimp only
  set rMin := minQuotaRadius s hs A
  have hr : 0 ≤ r := hrMin_pos.le.trans hr_ge
  set n := P.numVertices
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne P.numVertices)
  set M := quotaBudgetSteps n ε
  have hM_ge : (9 * (n : ℝ)) / ε ≤ (M : ℝ) := by
    dsimp only [M]; rw [quotaBudgetSteps_eq]; exact Nat.le_ceil _
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hε) hM_ge
  let Δ : ℝ := 9 * (n : ℝ) * rMin / (M : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (by positivity) hM_pos
  have hΔ_le : Δ ≤ ε * rMin := by
    dsimp only [Δ]
    rw [div_le_iff₀ hM_pos]
    have hmul : 9 * (n : ℝ) ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp hM_ge
    nlinarith
  have hM_val : quotaBudgetVal n rMin ε M = 9 * (n : ℝ) * rMin := by
    rw [quotaBudgetVal_eq]
    change (M : ℝ) * (9 * (n : ℝ) * rMin / (M : ℝ)) = 9 * (n : ℝ) * rMin
    field_simp
  obtain ⟨hlo_opt, hhi_opt⟩ := bounding_gamma_prime P hs hA hr_ge
  have hopt_ne_top : singleQuotaOptInDisk s hs r A ≠ ⊤ :=
    (lt_of_le_of_lt hhi_opt ENNReal.ofReal_lt_top).ne
  set L := (singleQuotaOptInDisk s hs r A).toReal
  have hL_ge : rMin ≤ L := by
    have := ENNReal.toReal_mono hopt_ne_top hlo_opt
    rwa [ENNReal.toReal_ofReal hrMin_pos.le] at this
  have hL_le : L ≤ 9 * (n : ℝ) * rMin := ENNReal.toReal_le_of_le_ofReal (by positivity) hhi_opt
  -- Exhibit a threshold index `jStar ≤ M` with `B_{jStar} ≤ (1 + ε) * L` and a feasible witness
  -- tour `γ_wit` in `geodesicDisk s hs r` of length `≤ B_{jStar}` seeing `≥ A`.
  have hjStar_ex : ∃ jStar : ℕ, jStar ≤ M ∧
      quotaBudgetVal n rMin ε jStar ≤ (1 + ε) * L ∧
      ∃ γ : AnchoredTour P s hs, tourImage γ ⊆ geodesicDisk s hs r ∧
        A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ)) ∧
        tourLength γ ≤ ENNReal.ofReal (quotaBudgetVal n rMin ε jStar) := by
    by_cases hL_eq : L = 9 * (n : ℝ) * rMin
    · obtain ⟨γ0, hγ0_disk, hγ0_fh, hγ0_len⟩ :=
        exists_enclosing_tour_in_geodesicDisk P hs hrMin_pos.le
      have hγ0_vis : A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ0)) := by
        have hV_sub : visibilityRegion (polygonRegion P) (geodesicDisk s hs rMin) ⊆
            visibilityRegion (polygonRegion P) (tourImage γ0) :=
          visibilityRegion_subset_of_filledHull (isCompact_tourImage γ0).isClosed
            (tourImage_subset_polygonRegion γ0) hγ0_fh
        exact (volume_visibilityRegion_geodesicDisk_minQuotaRadius P hs hA).trans
          (measure_mono hV_sub)
      refine ⟨M, le_rfl, ?_, γ0, hγ0_disk.trans (geodesicDisk_mono hr_ge), hγ0_vis, ?_⟩
      · rw [hM_val, hL_eq]; nlinarith [hrMin_pos]
      · rwa [hM_val]
    · have hL_lt : L < 9 * (n : ℝ) * rMin := lt_of_le_of_ne hL_le hL_eq
      let jStar : ℕ := Nat.floor (L / Δ) + 1
      have hLdiv_lt : L / Δ < (M : ℝ) := by
        rw [div_lt_iff₀ hΔ_pos]
        have : (M : ℝ) * Δ = 9 * (n : ℝ) * rMin := by dsimp only [Δ]; field_simp
        linarith
      have hfl_lt_M : Nat.floor (L / Δ) < M := by
        have hle : (Nat.floor (L / Δ) : ℝ) ≤ L / Δ :=
          Nat.floor_le (div_nonneg (by linarith) hΔ_pos.le)
        exact_mod_cast (lt_of_le_of_lt hle hLdiv_lt)
      have hjStar_le_M : jStar ≤ M := hfl_lt_M
      have hL_lt_B : L < quotaBudgetVal n rMin ε jStar := by
        rw [quotaBudgetVal_eq]
        have hlt : L / Δ < (jStar : ℝ) := by
          dsimp only [jStar]; push_cast; exact Nat.lt_floor_add_one (L / Δ)
        exact (div_lt_iff₀ hΔ_pos).mp hlt
      have hB_le : quotaBudgetVal n rMin ε jStar ≤ (1 + ε) * L := by
        rw [quotaBudgetVal_eq]
        have hle : (jStar : ℝ) ≤ L / Δ + 1 := by
          dsimp only [jStar]; push_cast
          have hfl : (Nat.floor (L / Δ) : ℝ) ≤ L / Δ :=
            Nat.floor_le (div_nonneg (by linarith) hΔ_pos.le)
          linarith
        have hmul : (jStar : ℝ) * Δ ≤ L + Δ := by
          have := mul_le_mul_of_nonneg_right hle hΔ_pos.le
          have hsimp : (L / Δ + 1) * Δ = L + Δ := by field_simp
          linarith
        have hΔ_L : Δ ≤ ε * L := hΔ_le.trans (mul_le_mul_of_nonneg_left hL_ge hε.le)
        linarith
      have hopt_lt : singleQuotaOptInDisk s hs r A < ENNReal.ofReal (quotaBudgetVal n rMin ε jStar)
        := by
        rw [← ENNReal.ofReal_toReal hopt_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hL_lt_B
      obtain ⟨γ, hγ_disk, hγ_vis, hγ_lt⟩ := singleQuotaOptInDisk_lt_iff.mp hopt_lt
      exact ⟨jStar, hjStar_le_M, hB_le, γ, hγ_disk, hγ_vis, hγ_lt.le⟩
  obtain ⟨jStar, hjStar_le_M, hBjStar_le, γwit, hγwit_disk, hγwit_vis, hγwit_len⟩ := hjStar_ex
  -- Every budget index `m ∈ [jStar, M + 1)` achieves quota `A`, so `test m = false`.
  let t := quotaBudgetTest sub A r rMin ε hr hrMin_pos.le hε
  have hfalse : ∀ m, jStar ≤ m → m < M + 1 → t m = false := by
    intro m hjm _
    dsimp only [t, quotaBudgetTest]
    rw [decide_eq_false_iff_not, not_lt]
    have hBm_ge : quotaBudgetVal n rMin ε jStar ≤ quotaBudgetVal n rMin ε m := by
      rw [quotaBudgetVal_eq, quotaBudgetVal_eq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) (by positivity)
    have hlen_m : tourLength γwit ≤ ENNReal.ofReal (quotaBudgetVal n rMin ε m) :=
      hγwit_len.trans (ENNReal.ofReal_le_ofReal hBm_ge)
    exact hγwit_vis.trans (sub.vis_ge hr (by rw [quotaBudgetVal_eq]; positivity) hε γwit
      hγwit_disk hlen_m)
  have heval : quotaBudgetSearchIdx sub A r rMin ε hr hrMin_pos.le hε =
      Cslib.Algorithms.Lean.lowerBound t 0 (M + 1) := by
    unfold quotaBudgetSearchIdx
    rw [Cslib.Query.eval_lowerBoundQ]
    rfl
  obtain ⟨_, hj_le_jStar, hj_false⟩ :=
    lowerBound_le_and_false_of_forall_ge_false t 0 (M + 1) jStar (Nat.zero_le _) (by omega) hfalse
  rw [← heval] at hj_le_jStar hj_false
  set j := quotaBudgetSearchIdx sub A r rMin ε hr hrMin_pos.le hε
  have hBj_le_jStar : quotaBudgetVal n rMin ε j ≤ quotaBudgetVal n rMin ε jStar := by
    rw [quotaBudgetVal_eq, quotaBudgetVal_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le_jStar) (by positivity)
  have hvis_j : A ≤ volume (visibilityRegion (polygonRegion P)
      (tourImage (sub.run r (quotaBudgetVal n rMin ε j) ε hr
        (by rw [quotaBudgetVal_eq]; positivity) hε))) := by
    dsimp only [t, quotaBudgetTest] at hj_false
    exact not_lt.mp (decide_eq_false_iff_not.mp hj_false)
  refine ⟨hj_le_jStar.trans hjStar_le_M, hvis_j, sub.image_subset hr _ hε, ?_⟩
  refine (sub.length_le hr _ hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : quotaBudgetVal n rMin ε j ≤ (1 + ε) * L := hBj_le_jStar.trans hBjStar_le
  have h1ε_nn : 0 ≤ 1 + ε := by linarith
  calc (1 + ε) * quotaBudgetVal n rMin ε j
      ≤ (1 + ε) * ((1 + ε) * L) := mul_le_mul_of_nonneg_left h1 h1ε_nn
    _ = (1 + ε) ^ 2 * L := by ring

/-- **Steps 2–4 Combined at a Single Radius `r` (`main.tex:194-196`)**:
returns `k` feasible quota watchman tours `Γ` achieving visibility area `≥ A` with
`maxTourLength Γ ≤ (1 + ε)^2 * (singleQuotaOptInDisk s hs r A).toReal / k + 2 * (r + ε * r)`. -/
theorem exists_quota_routes_at_radius (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) (sub : BudgetWatchmanSubroutine P hs)
    {k : ℕ} (hk : 0 < k) {A : ℝ≥0∞} {r ε : ℝ} (hA : A ≤ polygonArea P)
    (hrMin_pos : 0 < minQuotaRadius s hs A) (hr_ge : minQuotaRadius s hs A ≤ r) (hε : 0 < ε) :
    ∃ Γ : Fin k → AnchoredTour P s hs,
      IsQuotaWatchmanRoutes A Γ ∧
      maxTourLength Γ ≤ ENNReal.ofReal
        ((1 + ε) ^ 2 * (singleQuotaOptInDisk s hs r A).toReal / (k : ℝ) + 2 * (r + ε * r)) := by
  obtain ⟨_, hvis, hdisk, hlen⟩ := quotaBudgetSearch_spec P hs sub hA hrMin_pos hr_ge hε
  set rMin := minQuotaRadius s hs A
  have hr : 0 ≤ r := hrMin_pos.le.trans hr_ge
  set j := quotaBudgetSearchIdx sub A r rMin ε hr hrMin_pos.le hε
  set B := quotaBudgetVal P.numVertices rMin ε j
  have hB : 0 ≤ B := by dsimp only [B]; rw [quotaBudgetVal_eq]; positivity
  set γ' := sub.run r B ε hr hB hε
  have hγ'_fin : tourLength γ' ≠ ⊤ := (lt_of_le_of_lt hlen ENNReal.ofReal_lt_top).ne
  have hgeod : ∀ x : ↥(polygonRegion P),
      ∃ p : Path (⟨s, hs⟩ : ↥(polygonRegion P)) x,
        eVariationOn p univ = TauCeti.intrinsicEDist ⟨s, hs⟩ x := fun x ↦ by
    obtain ⟨p, hp, _⟩ := exists_geodesic_path P hs x.2
    exact ⟨p, hp⟩
  obtain ⟨Γ, hcov, hmax⟩ := exists_k_split_tours_exact γ' hγ'_fin (by positivity) hdisk hgeod hk
  refine ⟨Γ, ?_, ?_⟩
  · rw [isQuotaWatchmanRoutes_iff, ← visibilityRegion_iUnion]
    exact hvis.trans (measure_mono (visibilityRegion_mono hcov))
  · refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
    have hγ'_toReal : (tourLength γ').toReal ≤
        (1 + ε) ^ 2 * (singleQuotaOptInDisk s hs r A).toReal :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hlen
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiv : (tourLength γ').toReal / (k : ℝ) ≤
        (1 + ε) ^ 2 * (singleQuotaOptInDisk s hs r A).toReal / (k : ℝ) :=
      div_le_div_of_nonneg_right hγ'_toReal hkR.le
    linarith

/-! ### Part 4: Theorem 2 — $(3 + \varepsilon')$-Approximation (`main.tex:204-209`) -/

/-- Number of doubling radii tested by the Section 4 algorithm (`O(log n)`):
`r_t = 2^t * r_min` for `0 ≤ t ≤ Nat.log 2 (9 * n) + 1`. -/
def doublingScheduleCount (n : ℕ) : ℕ :=
  Nat.log 2 (9 * n) + 2

/-- Exact positive root `ε = √(4 + ε') - 2` solving `4 * ε + ε^2 = ε'` (`main.tex:208`). -/
noncomputable def threePlusEpsParam (ε' : ℝ) : ℝ :=
  Real.sqrt (4 + ε') - 2

/-- `threePlusEpsParam ε' > 0` and `4 * ε + ε^2 = ε'` for any `ε' > 0`. -/
theorem threePlusEpsParam_spec {ε' : ℝ} (hε' : 0 < ε') :
    0 < threePlusEpsParam ε' ∧
      4 * threePlusEpsParam ε' + (threePlusEpsParam ε') ^ 2 = ε' := by
  have hsq : Real.sqrt (4 + ε') ^ 2 = 4 + ε' := Real.sq_sqrt (by linarith)
  have hgt : 2 < Real.sqrt (4 + ε') := by
    by_contra hle; push Not at hle; nlinarith [Real.sqrt_nonneg (4 + ε')]
  refine ⟨by unfold threePlusEpsParam; linarith, ?_⟩
  unfold threePlusEpsParam
  nlinarith

/-- **Theorem 2 (Parametric Subroutine Form, `main.tex:201-209`)**:
Given any `BudgetWatchmanSubroutine`, the doubling-search algorithm executes at most
`doublingScheduleCount n * (Nat.log 2 (quotaBudgetSteps n ε + 1) + 1)` queries
(`O(log(n / ε) log n)`) — and weighted cost at most
`W * doublingScheduleCount n * (Nat.log 2 (quotaBudgetSteps n ε + 1) + 1)` when each subroutine
call costs at most `W` — and returns `k` anchored watchman routes achieving visibility quota `A`
with `maxTourLength Γ ≤ ENNReal.ofReal (3 + 4 * ε + ε^2) * quotaOptLength s hs k A`. -/
theorem quota_kWRP_three_plus_eps_of_subroutine (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) (sub : BudgetWatchmanSubroutine P hs)
    {k : ℕ} (hk : 0 < k) {A : ℝ≥0∞} (hA : A ≤ polygonArea P) {ε : ℝ} (hε : 0 < ε) :
    (∃ Γ : Fin k → AnchoredTour P s hs,
      IsQuotaWatchmanRoutes A Γ ∧
      maxTourLength Γ ≤ ENNReal.ofReal (3 + 4 * ε + ε ^ 2) * quotaOptLength s hs k A) ∧
    (∀ (rMin : ℝ) (hrMin : 0 ≤ rMin),
      (∑ t ∈ Finset.range (doublingScheduleCount P.numVertices),
        (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf
            (quotaBudgetTest sub A ((2 : ℝ) ^ t * rMin) rMin ε (by positivity) hrMin hε))) ≤
        doublingScheduleCount P.numVertices *
          (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1)) ∧
    (∀ (rMin : ℝ) (hrMin : 0 ≤ rMin)
        (weight : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ) (W : ℕ),
      (∀ m, m < quotaBudgetSteps P.numVertices ε + 1 → weight (.probe m) ≤ W) →
      (∑ t ∈ Finset.range (doublingScheduleCount P.numVertices),
        (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).cost
          (Cslib.Query.ProbeQuery.oracleOf
            (quotaBudgetTest sub A ((2 : ℝ) ^ t * rMin) rMin ε (by positivity) hrMin hε))
          weight) ≤
        W * (doublingScheduleCount P.numVertices *
          (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · set rMin := minQuotaRadius s hs A
    by_cases hr0 : rMin = 0
    · obtain ⟨Γ, hfeas, hlen0⟩ := trivial_quota_routes_of_minQuotaRadius_eq_zero P hs hk hA hr0
      exact ⟨Γ, hfeas, by rw [hlen0]; exact bot_le⟩
    · have hrMin_pos : 0 < rMin := lt_of_le_of_ne (minQuotaRadius_nonneg s hs A) (Ne.symm hr0)
      obtain ⟨hlo_opt, hhi_opt⟩ := quotaOptLength_bounds_of_minQuotaRadius P hs hk hA
      have hopt_ne_top : quotaOptLength s hs k A ≠ ⊤ :=
        (lt_of_le_of_lt hhi_opt ENNReal.ofReal_lt_top).ne
      set OPT := (quotaOptLength s hs k A).toReal
      have hOPT_eq : ENNReal.ofReal OPT = quotaOptLength s hs k A :=
        ENNReal.ofReal_toReal hopt_ne_top
      have hlo_real : rMin ≤ OPT / 2 := by
        have h2 : 2 * rMin ≤ OPT := by
          have := ENNReal.toReal_mono hopt_ne_top hlo_opt
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        linarith
      have hhi_real : OPT ≤ 9 * (P.numVertices : ℝ) * rMin :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hhi_opt
      obtain ⟨t, _, hOPT_lt_rt, hrt_le_OPT⟩ :=
        exists_strict_doubling_radius hrMin_pos hlo_real hhi_real
      set r := (2 : ℝ) ^ t * rMin
      have hr_ge : rMin ≤ r := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        nlinarith
      have hopt_lt_2r : quotaOptLength s hs k A < ENNReal.ofReal (2 * r) := by
        rw [← hOPT_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hsingle_le := (singleQuotaOptInDisk_bounds_of_gt_half_opt hk hopt_lt_2r).2
      have hsingle_toReal : (singleQuotaOptInDisk s hs r A).toReal ≤ (k : ℝ) * OPT := by
        have hmul_eq : (k : ℝ≥0∞) * quotaOptLength s hs k A = ENNReal.ofReal ((k : ℝ) * OPT) := by
          rw [← hOPT_eq, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        rw [hmul_eq] at hsingle_le
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsingle_le
      obtain ⟨Γ, hfeas, hmax⟩ := exists_quota_routes_at_radius P hs sub hk hA hrMin_pos hr_ge hε
      refine ⟨Γ, hfeas, hmax.trans ?_⟩
      have halg := three_plus_eps_algebra hk hε.le hrt_le_OPT hsingle_toReal le_rfl
      calc ENNReal.ofReal ((1 + ε) ^ 2 * (singleQuotaOptInDisk s hs r A).toReal / (k : ℝ) +
              2 * (r + ε * r))
          ≤ ENNReal.ofReal ((3 + 4 * ε + ε ^ 2) * OPT) := ENNReal.ofReal_le_ofReal halg
        _ = ENNReal.ofReal (3 + 4 * ε + ε ^ 2) * ENNReal.ofReal OPT :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (3 + 4 * ε + ε ^ 2) * quotaOptLength s hs k A := by rw [hOPT_eq]
  · intro rMin hrMin
    calc (∑ t ∈ Finset.range (doublingScheduleCount P.numVertices),
          (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).countQueries _)
        ≤ ∑ _ ∈ Finset.range (doublingScheduleCount P.numVertices),
            (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1) :=
          Finset.sum_le_sum fun t _ ↦ quotaBudgetSearch_query_count sub A _ rMin ε _ hrMin hε
      _ = doublingScheduleCount P.numVertices *
            (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1) := by
          simp
  · intro rMin hrMin weight W hW
    calc (∑ t ∈ Finset.range (doublingScheduleCount P.numVertices),
          (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).cost _ weight)
        ≤ ∑ _ ∈ Finset.range (doublingScheduleCount P.numVertices),
            (W * (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1)) :=
          Finset.sum_le_sum fun t _ ↦
            quotaBudgetSearch_weighted_cost sub A _ rMin ε _ hrMin hε weight hW
      _ = W * (doublingScheduleCount P.numVertices *
            (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1)) := by
          simp [mul_left_comm]

/-- **Theorem 2 (Unconditional $(3 + \varepsilon')$-Approximation, `main.tex:204-209`)**:
For every simple polygon `P`, anchor `s ∈ polygonRegion P`, robot count `k > 0`, visibility area
quota `A ≤ polygonArea P`, and accuracy `ε' > 0`, there exist `k` anchored watchman routes
achieving visibility area at least `A` with maximum tour length at most
`(3 + ε') * quotaOptLength s hs k A`, computed using the Section 4 doubling-search framework in
`O(log(n / ε') log n)` oracle queries (`O((n^5 / ε'^6) log(n / ε') log n)` weighted cost). -/
theorem quota_kWRP_three_plus_eps_approx (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {k : ℕ} (hk : 0 < k) {A : ℝ≥0∞}
    (hA : A ≤ polygonArea P) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ Γ : Fin k → AnchoredTour P s hs,
      IsQuotaWatchmanRoutes A Γ ∧
      maxTourLength Γ ≤ ENNReal.ofReal (3 + ε') * quotaOptLength s hs k A := by
  obtain ⟨hε_pos, hε_eq⟩ := threePlusEpsParam_spec hε'
  obtain ⟨⟨Γ, hfeas, hlen⟩, _, _⟩ := quota_kWRP_three_plus_eps_of_subroutine P hs
    (canonicalBudgetWatchmanSubroutine P hs) hk hA hε_pos
  refine ⟨Γ, hfeas, ?_⟩
  rwa [show 3 + 4 * threePlusEpsParam ε' + (threePlusEpsParam ε') ^ 2 = 3 + ε' by linarith] at hlen

/-! ### Part 5: Improved $(2 + \varepsilon')$-Approximation (`main.tex:211-217`) -/

/-- Number of multiplicative $(1 + \varepsilon)$-search radii tested (`O((1 / ε) log n)`):
`r_t = (1 + ε)^t * r_min` for `0 ≤ t ≤ ⌈log(9 n) / log(1 + ε)⌉ + 1`. -/
noncomputable def multiplicativeScheduleCount (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (9 * (n : ℝ)) / Real.log (1 + ε)) + 2

/-- Upper bound `multiplicativeScheduleCount n ε ≤ ⌈((1 + ε) / ε) * log(9 n)⌉ + 2`
(`main.tex:215`). -/
theorem multiplicativeScheduleCount_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    multiplicativeScheduleCount n ε ≤
      Nat.ceil (((1 + ε) / ε) * Real.log (9 * (n : ℝ))) + 2 := by
  unfold multiplicativeScheduleCount
  have h1 : (1 : ℝ) ≤ 9 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact Nat.add_le_add_right (Nat.ceil_mono (log_div_log_one_add_le h1 hε)) 2

/-- Exact positive root `ε = (√(4 + 2 ε') - 2) / 2` solving `4 * ε + 2 * ε^2 = ε'`
(`main.tex:211`). -/
noncomputable def twoPlusEpsParam (ε' : ℝ) : ℝ :=
  (Real.sqrt (4 + 2 * ε') - 2) / 2

/-- `twoPlusEpsParam ε' > 0` and `4 * ε + 2 * ε^2 = ε'` for any `ε' > 0`. -/
theorem twoPlusEpsParam_spec {ε' : ℝ} (hε' : 0 < ε') :
    0 < twoPlusEpsParam ε' ∧
      4 * twoPlusEpsParam ε' + 2 * (twoPlusEpsParam ε') ^ 2 = ε' := by
  have hsq : Real.sqrt (4 + 2 * ε') ^ 2 = 4 + 2 * ε' := Real.sq_sqrt (by linarith)
  have hgt : 2 < Real.sqrt (4 + 2 * ε') := by
    by_contra hle; push Not at hle; nlinarith [Real.sqrt_nonneg (4 + 2 * ε')]
  refine ⟨by unfold twoPlusEpsParam; linarith, ?_⟩
  unfold twoPlusEpsParam
  nlinarith

/-- **Improved $(2 + \varepsilon')$-Approximation (Parametric Subroutine Form,
`main.tex:211-217`)**:
Replacing doubling search with $(1 + \varepsilon)$-multiplicative radius search achieves
approximation ratio `2 + 4 * ε + 2 * ε^2` using at most
`multiplicativeScheduleCount n ε * (Nat.log 2 (quotaBudgetSteps n ε + 1) + 1)` queries
(`O((1 / ε) log(n / ε) log n)`) and weighted cost at most
`W * multiplicativeScheduleCount n ε * (Nat.log 2 (quotaBudgetSteps n ε + 1) + 1)`
(`O((n^5 / ε^7) log(n / ε) log n)` when `W = O(n^5 / ε^6)`). -/
theorem quota_kWRP_two_plus_eps_of_subroutine (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) (sub : BudgetWatchmanSubroutine P hs)
    {k : ℕ} (hk : 0 < k) {A : ℝ≥0∞} (hA : A ≤ polygonArea P) {ε : ℝ} (hε : 0 < ε) :
    (∃ Γ : Fin k → AnchoredTour P s hs,
      IsQuotaWatchmanRoutes A Γ ∧
      maxTourLength Γ ≤ ENNReal.ofReal (2 + 4 * ε + 2 * ε ^ 2) * quotaOptLength s hs k A) ∧
    (∀ (rMin : ℝ) (hrMin : 0 ≤ rMin),
      (∑ t ∈ Finset.range (multiplicativeScheduleCount P.numVertices ε),
        (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf
            (quotaBudgetTest sub A ((1 + ε) ^ t * rMin) rMin ε (by positivity) hrMin hε))) ≤
        multiplicativeScheduleCount P.numVertices ε *
          (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1)) ∧
    (∀ (rMin : ℝ) (hrMin : 0 ≤ rMin)
        (weight : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ) (W : ℕ),
      (∀ m, m < quotaBudgetSteps P.numVertices ε + 1 → weight (.probe m) ≤ W) →
      (∑ t ∈ Finset.range (multiplicativeScheduleCount P.numVertices ε),
        (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).cost
          (Cslib.Query.ProbeQuery.oracleOf
            (quotaBudgetTest sub A ((1 + ε) ^ t * rMin) rMin ε (by positivity) hrMin hε))
          weight) ≤
        W * (multiplicativeScheduleCount P.numVertices ε *
          (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · set rMin := minQuotaRadius s hs A
    by_cases hr0 : rMin = 0
    · obtain ⟨Γ, hfeas, hlen0⟩ := trivial_quota_routes_of_minQuotaRadius_eq_zero P hs hk hA hr0
      exact ⟨Γ, hfeas, by rw [hlen0]; exact bot_le⟩
    · have hrMin_pos : 0 < rMin := lt_of_le_of_ne (minQuotaRadius_nonneg s hs A) (Ne.symm hr0)
      have hn : 0 < P.numVertices := Nat.pos_of_ne_zero (NeZero.ne P.numVertices)
      obtain ⟨hlo_opt, hhi_opt⟩ := quotaOptLength_bounds_of_minQuotaRadius P hs hk hA
      have hopt_ne_top : quotaOptLength s hs k A ≠ ⊤ :=
        (lt_of_le_of_lt hhi_opt ENNReal.ofReal_lt_top).ne
      set OPT := (quotaOptLength s hs k A).toReal
      have hOPT_eq : ENNReal.ofReal OPT = quotaOptLength s hs k A :=
        ENNReal.ofReal_toReal hopt_ne_top
      have hlo_real : rMin ≤ OPT / 2 := by
        have h2 : 2 * rMin ≤ OPT := by
          have := ENNReal.toReal_mono hopt_ne_top hlo_opt
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        linarith
      have hhi_real : OPT ≤ 9 * (P.numVertices : ℝ) * rMin :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hhi_opt
      obtain ⟨t, _, hOPT_lt_rt, hrt_le⟩ :=
        exists_strict_multiplicative_radius hn hrMin_pos hε hlo_real hhi_real
      set r := (1 + ε) ^ t * rMin
      have hr_ge : rMin ≤ r := by
        have h1 : (1 : ℝ) ≤ (1 + ε) ^ t := one_le_pow₀ (by linarith)
        nlinarith
      have hopt_lt_2r : quotaOptLength s hs k A < ENNReal.ofReal (2 * r) := by
        rw [← hOPT_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hsingle_le := (singleQuotaOptInDisk_bounds_of_gt_half_opt hk hopt_lt_2r).2
      have hsingle_toReal : (singleQuotaOptInDisk s hs r A).toReal ≤ (k : ℝ) * OPT := by
        have hmul_eq : (k : ℝ≥0∞) * quotaOptLength s hs k A = ENNReal.ofReal ((k : ℝ) * OPT) := by
          rw [← hOPT_eq, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        rw [hmul_eq] at hsingle_le
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsingle_le
      obtain ⟨Γ, hfeas, hmax⟩ := exists_quota_routes_at_radius P hs sub hk hA hrMin_pos hr_ge hε
      refine ⟨Γ, hfeas, hmax.trans ?_⟩
      have halg := two_plus_eps_algebra hk hε.le hrt_le hsingle_toReal le_rfl
      calc ENNReal.ofReal ((1 + ε) ^ 2 * (singleQuotaOptInDisk s hs r A).toReal / (k : ℝ) +
              2 * (r + ε * r))
          ≤ ENNReal.ofReal ((2 + 4 * ε + 2 * ε ^ 2) * OPT) := ENNReal.ofReal_le_ofReal halg
        _ = ENNReal.ofReal (2 + 4 * ε + 2 * ε ^ 2) * ENNReal.ofReal OPT :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (2 + 4 * ε + 2 * ε ^ 2) * quotaOptLength s hs k A := by rw [hOPT_eq]
  · intro rMin hrMin
    calc (∑ t ∈ Finset.range (multiplicativeScheduleCount P.numVertices ε),
          (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).countQueries _)
        ≤ ∑ _ ∈ Finset.range (multiplicativeScheduleCount P.numVertices ε),
            (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1) :=
          Finset.sum_le_sum fun t _ ↦ quotaBudgetSearch_query_count sub A _ rMin ε _ hrMin hε
      _ = multiplicativeScheduleCount P.numVertices ε *
            (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1) := by
          simp
  · intro rMin hrMin weight W hW
    calc (∑ t ∈ Finset.range (multiplicativeScheduleCount P.numVertices ε),
          (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps P.numVertices ε + 1)).cost _ weight)
        ≤ ∑ _ ∈ Finset.range (multiplicativeScheduleCount P.numVertices ε),
            (W * (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1)) :=
          Finset.sum_le_sum fun t _ ↦
            quotaBudgetSearch_weighted_cost sub A _ rMin ε _ hrMin hε weight hW
      _ = W * (multiplicativeScheduleCount P.numVertices ε *
            (Nat.log 2 (quotaBudgetSteps P.numVertices ε + 1) + 1)) := by
          simp [mul_left_comm]

/-- **Improved $(2 + \varepsilon')$-Approximation (Unconditional Form, `main.tex:211-217`)**:
For every simple polygon `P`, anchor `s ∈ polygonRegion P`, robot count `k > 0`, visibility area
quota `A ≤ polygonArea P`, and accuracy `ε' > 0`, there exist `k` anchored watchman routes
achieving visibility area at least `A` with maximum tour length at most
`(2 + ε') * quotaOptLength s hs k A`, computed in `O((1 / ε') log(n / ε') log n)` oracle queries
(`O((n^5 / ε'^7) log(n / ε') log n)` weighted cost). -/
theorem quota_kWRP_two_plus_eps_approx (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {k : ℕ} (hk : 0 < k) {A : ℝ≥0∞}
    (hA : A ≤ polygonArea P) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ Γ : Fin k → AnchoredTour P s hs,
      IsQuotaWatchmanRoutes A Γ ∧
      maxTourLength Γ ≤ ENNReal.ofReal (2 + ε') * quotaOptLength s hs k A := by
  obtain ⟨hε_pos, hε_eq⟩ := twoPlusEpsParam_spec hε'
  obtain ⟨⟨Γ, hfeas, hlen⟩, _, _⟩ := quota_kWRP_two_plus_eps_of_subroutine P hs
    (canonicalBudgetWatchmanSubroutine P hs) hk hA hε_pos
  refine ⟨Γ, hfeas, ?_⟩
  rwa [show 2 + 4 * twoPlusEpsParam ε' + 2 * (twoPlusEpsParam ε') ^ 2 = 2 + ε' by linarith] at hlen

end

end Papers.arxiv_2405_21034
