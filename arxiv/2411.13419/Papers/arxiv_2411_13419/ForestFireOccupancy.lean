module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Papers.arxiv_2411_13419.ForestFire

/-!
# Forest Fire Occupancy, Reach, Locality, and Joint Measurability

Measure-theoretic and pathwise continuation of `Papers.arxiv-2411.13419.ForestFire`:

1. **Occupancy, fire reach, first infinite fire, and successive record maxima**:
   * `siteOccupancy`: `{0, 1}`-valued occupancy indicator and its
     right-continuity `continuousWithinAt_siteOccupancy_Ici`.
   * `fireReach`: rightmost burnt site in `ℕ∞` (`⊤` when an origin fire reaches
     all sites) and `exists_coe_le_fireReach`.
   * `firstInfFire`: first infinite-fire index in `ℕ∞`.
   * `recordFireIdx` and `recordMax`: strictly increasing
     successive record maxima `m_k` when all origin fires stop finitely.
2. **Sharp finite-support locality and joint measurability**:
   * `originFireTime_congr`, `fireReaches_and_arrival_congr`,
     `siteFireTime_congr`, `siteOccupancy_congr`: dependence
     of step `(x, k)` only on sites `y ≤ x` and indices `i ≤ k`.
   * `measurable_originFireTime`, `measurableSet_fireReaches`,
     `measurable_fireArrivalTime`, `measurable_siteFireCount`,
     `measurable_siteFireTime`, `measurable_siteOccupancy`,
     `measurable_fireReach`, `measurable_firstInfFire`.

## Main declarations

* `siteOccupancy`, `continuousWithinAt_siteOccupancy_Ici`.
* `fireReach`, `exists_coe_le_fireReach`,
  `firstInfFire`, `recordFireIdx`,
  `recordMax`, `strictMono_recordFireIdx_and_recordMax`.
* `fireReaches_and_arrival_congr`,
  `measurableSet_fireReaches`, `measurable_fireArrivalTime`,
  `measurable_siteFireTime`, `measurable_siteOccupancy`,
  `measurable_fireReach`, `measurable_firstInfFire`.

## Source correspondence

`revision1__1_.tex`:
* Section 1 items (1)–(5) and right-continuous occupancy (lines 59–76):
  `siteOccupancy`, `continuousWithinAt_siteOccupancy_Ici`.
* `\label{t:infirexists}` (infinite site-burn theorem, `firstInfFire`, and record maxima `m_k`,
  lines 180–193): `fireReach`, `firstInfFire`,
  `recordFireIdx`, `recordMax`,
  `strictMono_recordFireIdx_and_recordMax`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Occupancy, Fire Reach, First Infinite Fire, and Successive Record Maxima -/

section OccupancyAndRecords

/-- Indicator `0` (vacant or burning) or `1` (occupied by a live unburnt tree) at site `x` and
time `t`: equal to `1` iff for some `j : ℕ` whose preceding `j` fires all reached `x`,
`treeAppearanceTime x j ≤ t` and either the `(j + 1)`-st fire never reaches `x` or
`t < siteFireTime x j`. -/
noncomputable def siteOccupancy (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) : ℝ := by
  classical
  exact if ∃ j : ℕ, (∀ i < j, ∃ k : ℕ, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k) ∧
      treeAppearanceTime ξ θ Δ x j ≤ t ∧
      ((∀ k : ℕ, ¬ (siteFireCount ξ θ Δ x k = j ∧ fireReaches ξ θ Δ x k)) ∨
        t < siteFireTime ξ θ Δ x j) then 1 else 0

/-- Definitional characterization of `siteOccupancy`. -/
theorem siteOccupancy_def (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) :
    siteOccupancy ξ θ Δ x t =
      @ite ℝ (∃ j : ℕ,
        (∀ i < j, ∃ k : ℕ, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k) ∧
        treeAppearanceTime ξ θ Δ x j ≤ t ∧
        ((∀ k : ℕ, ¬ (siteFireCount ξ θ Δ x k = j ∧ fireReaches ξ θ Δ x k)) ∨
          t < siteFireTime ξ θ Δ x j))
        (Classical.propDecidable _) 1 0 := by
  classical
  unfold siteOccupancy; rfl

/-- `siteOccupancy ξ θ Δ x t` takes values in `{0, 1}`. -/
theorem siteOccupancy_eq_zero_or_one (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) :
    siteOccupancy ξ θ Δ x t = 0 ∨ siteOccupancy ξ θ Δ x t = 1 := by
  classical
  unfold siteOccupancy
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `siteOccupancy ξ θ Δ x t` is nonnegative. -/
theorem siteOccupancy_nonneg (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) :
    0 ≤ siteOccupancy ξ θ Δ x t := by
  rcases siteOccupancy_eq_zero_or_one ξ θ Δ x t with h | h
  · rw [h]
  · rw [h]; norm_num

/-- `siteOccupancy ξ θ Δ x t` is at most `1`. -/
theorem siteOccupancy_le_one (ξ θ Δ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) :
    siteOccupancy ξ θ Δ x t ≤ 1 := by
  rcases siteOccupancy_eq_zero_or_one ξ θ Δ x t with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Before the first tree appears (`t < ξ x 0`), under `0 < ξ x` and `0 ≤ θ x`, site `x` is
vacant (`siteOccupancy = 0`). -/
theorem siteOccupancy_eq_zero_of_lt_first {ξ θ Δ : ℕ → ℕ → ℝ} {x : ℕ} {t : ℝ}
    (hξ : ∀ i, 0 < ξ x i) (hθ : ∀ i, 0 ≤ θ x i) (ht : t < ξ x 0) :
    siteOccupancy ξ θ Δ x t = 0 := by
  classical
  unfold siteOccupancy
  refine ite_eq_right_iff.mpr fun ⟨j, hj_prev, hj_le, _⟩ ↦ False.elim ?_
  have hpos : ∀ r : ℕ,
      (∀ i < r, ∃ k : ℕ, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k) →
      ξ x 0 ≤ treeAppearanceTime ξ θ Δ x r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm_prev
      have hm := hm_prev m (Nat.lt_succ_self m)
      have ihm' := ihm fun i hi ↦ hm_prev i (Nat.lt_succ_of_lt hi)
      have h1 := treeAppearanceTime_le_siteFireTime hm
      rw [treeAppearanceTime_succ]
      linarith [ihm', hθ m, hξ (m + 1)]
  linarith [hpos j hj_prev]

/-- Characterization of `siteOccupancy = 1` when site `x` burns infinitely often. -/
theorem siteOccupancy_eq_one_iff_of_forall {ξ θ Δ : ℕ → ℕ → ℝ} {x : ℕ} {t : ℝ}
    (hex : ∀ i, ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k) :
    siteOccupancy ξ θ Δ x t = 1 ↔
      ∃ j : ℕ, treeAppearanceTime ξ θ Δ x j ≤ t ∧ t < siteFireTime ξ θ Δ x j := by
  classical
  unfold siteOccupancy
  split_ifs with h
  · simp only [true_iff]
    rcases h with ⟨j, _, hj1, hnot | hj2⟩
    · obtain ⟨k, hck, hrk⟩ := hex j
      exact False.elim (hnot k ⟨hck, hrk⟩)
    · exact ⟨j, hj1, hj2⟩
  · simp only [zero_ne_one, false_iff]
    rintro ⟨j, hj1, hj2⟩
    exact h ⟨j, fun i _ ↦ hex i, hj1, Or.inr hj2⟩

/-- When site `x` burns infinitely often, `siteOccupancy` is `1` on each half-open interval
`[treeAppearanceTime x j, siteFireTime x j)`. -/
theorem siteOccupancy_eq_one_of_mem_Ico {ξ θ Δ : ℕ → ℕ → ℝ} {x j : ℕ} {t : ℝ}
    (hex : ∀ i, ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k)
    (ht : t ∈ Set.Ico (treeAppearanceTime ξ θ Δ x j) (siteFireTime ξ θ Δ x j)) :
    siteOccupancy ξ θ Δ x t = 1 :=
  (siteOccupancy_eq_one_iff_of_forall hex).mpr ⟨j, ht.1, ht.2⟩

private lemma siteFireTime_mono_of_exists {ξ θ Δ : ℕ → ℕ → ℝ} {x i₁ i₂ : ℕ}
    (hξ : ∀ i, 0 < ξ x i) (hθ : ∀ i, 0 ≤ θ x i)
    (hex : ∀ i, ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k)
    (hle : i₁ ≤ i₂) : siteFireTime ξ θ Δ x i₁ ≤ siteFireTime ξ θ Δ x i₂ := by
  induction i₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hsep := siteFireTime_add_lt_siteFireTime_succ (hξ (m + 1)) (hex (m + 1))
    linarith [ih, hθ m]

/-- When site `x` burns infinitely often under `0 < ξ x` and `0 ≤ θ x`, `siteOccupancy` is `0` on
each `[siteFireTime x j, treeAppearanceTime x (j + 1))`. -/
theorem siteOccupancy_eq_zero_of_mem_Ico_gap {ξ θ Δ : ℕ → ℕ → ℝ} {x j : ℕ} {t : ℝ}
    (hξ : ∀ i, 0 < ξ x i) (hθ : ∀ i, 0 ≤ θ x i)
    (hex : ∀ i, ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k)
    (ht : t ∈ Set.Ico (siteFireTime ξ θ Δ x j) (treeAppearanceTime ξ θ Δ x (j + 1))) :
    siteOccupancy ξ θ Δ x t = 0 := by
  have hnot : ¬ (∃ r : ℕ, treeAppearanceTime ξ θ Δ x r ≤ t ∧ t < siteFireTime ξ θ Δ x r) := by
    rintro ⟨r, hr1, hr2⟩
    rcases le_or_gt r j with hrj | hjr
    · have hle := siteFireTime_mono_of_exists hξ hθ hex hrj
      linarith [ht.1]
    · cases r with
      | zero => omega
      | succ m =>
        have hjm : j ≤ m := Nat.le_of_succ_le_succ hjr
        have hle := siteFireTime_mono_of_exists hξ hθ hex hjm
        rw [treeAppearanceTime_succ] at hr1
        have ht_lt : t < siteFireTime ξ θ Δ x j + θ x j + ξ x (j + 1) := by
          rw [← treeAppearanceTime_succ]; exact ht.2
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · linarith
        · have hle2 := siteFireTime_mono_of_exists hξ hθ hex (Nat.succ_le_of_lt hlt)
          have hτj1 := treeAppearanceTime_le_siteFireTime (hex (j + 1))
          rw [treeAppearanceTime_succ] at hτj1
          linarith [hθ m, hξ (m + 1)]
  rcases siteOccupancy_eq_zero_or_one ξ θ Δ x t with h0 | h1
  · exact h0
  · exact False.elim (hnot ((siteOccupancy_eq_one_iff_of_forall hex).mp h1))

/-- **Right-continuity of `siteOccupancy`**: whenever site `x` burns infinitely often at positive
times diverging to `∞` with `0 < ξ x` and `0 ≤ θ x`, `siteOccupancy ξ θ Δ x` is right-continuous
at every `t : ℝ`. -/
theorem continuousWithinAt_siteOccupancy_Ici {ξ θ Δ : ℕ → ℕ → ℝ} {x : ℕ}
    (hξ : ∀ i, 0 < ξ x i) (hθ : ∀ i, 0 ≤ θ x i)
    (hex : ∀ i, ∃ k, siteFireCount ξ θ Δ x k = i ∧ fireReaches ξ θ Δ x k)
    (htend : Tendsto (siteFireTime ξ θ Δ x) atTop atTop) (t : ℝ) :
    ContinuousWithinAt (siteOccupancy ξ θ Δ x) (Set.Ici t) t := by
  have hev_const : ∀ᶠ s in 𝓝[≥] t, siteOccupancy ξ θ Δ x s = siteOccupancy ξ θ Δ x t := by
    by_cases h1 : siteOccupancy ξ θ Δ x t = 1
    · obtain ⟨j, hj1, hj2⟩ := (siteOccupancy_eq_one_iff_of_forall hex).mp h1
      have hmem : Set.Ico t (siteFireTime ξ θ Δ x j) ∈ 𝓝[≥] t := Ico_mem_nhdsGE hj2
      filter_upwards [hmem] with s hs
      rw [h1]
      exact siteOccupancy_eq_one_of_mem_Ico hex ⟨hj1.trans hs.1, hs.2⟩
    · have h0 : siteOccupancy ξ θ Δ x t = 0 :=
        (siteOccupancy_eq_zero_or_one ξ θ Δ x t).resolve_right h1
      rw [h0]
      by_cases hlt0 : t < ξ x 0
      · filter_upwards [Ico_mem_nhdsGE hlt0] with s hs
        exact siteOccupancy_eq_zero_of_lt_first hξ hθ hs.2
      · have hle0 : ξ x 0 ≤ t := not_lt.mp hlt0
        have hex_gt : ∃ j, t < siteFireTime ξ θ Δ x j :=
          (tendsto_atTop.mp htend (t + 1)).exists.imp fun j hj ↦ by linarith
        classical
        let j := Nat.find hex_gt
        have hj_gt : t < siteFireTime ξ θ Δ x j := Nat.find_spec hex_gt
        have hj_ge1 : 1 ≤ j := by
          by_contra h0j
          have hj0 : j = 0 := by omega
          have hnot : ¬ (∃ r, treeAppearanceTime ξ θ Δ x r ≤ t ∧ t < siteFireTime ξ θ Δ x r) :=
            fun h ↦ h1 ((siteOccupancy_eq_one_iff_of_forall hex).mpr h)
          exact hnot ⟨0, by simpa using hle0, hj0 ▸ hj_gt⟩
        obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hm_le : siteFireTime ξ θ Δ x m ≤ t :=
          not_lt.mp (Nat.find_min hex_gt (by omega : m < j))
        have hj_gt' : t < siteFireTime ξ θ Δ x (m + 1) := by
          change t < siteFireTime ξ θ Δ x (m.succ)
          rw [← hm_eq]; exact hj_gt
        have ht_lt_τ : t < treeAppearanceTime ξ θ Δ x (m + 1) := by
          by_contra hle_τ
          have hτ_le : treeAppearanceTime ξ θ Δ x (m + 1) ≤ t := not_lt.mp hle_τ
          exact h1 ((siteOccupancy_eq_one_iff_of_forall hex).mpr ⟨m + 1, hτ_le, hj_gt'⟩)
        filter_upwards [Ico_mem_nhdsGE ht_lt_τ] with s hs
        exact siteOccupancy_eq_zero_of_mem_Ico_gap hξ hθ hex ⟨hm_le.trans hs.1, hs.2⟩
  exact tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm)

/-- Rightmost site reached by the `(k + 1)`-st origin fire in `ℕ∞`: `⊤` if it reaches every
site, or the supremum `⨆ x : ℕ, (if fireReaches ξ θ Δ x k then (x : ℕ∞) else 0)`. -/
noncomputable def fireReach (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) : ℕ∞ := by
  classical
  exact ⨆ x : ℕ, if fireReaches ξ θ Δ x k then (x : ℕ∞) else 0

/-- Definitional expansion of `fireReach`. -/
theorem fireReach_def (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    fireReach ξ θ Δ k =
      @iSup ℕ∞ ℕ _ (fun x ↦ @ite ℕ∞ (fireReaches ξ θ Δ x k) (Classical.propDecidable _)
        (x : ℕ∞) 0) := by
  classical
  unfold fireReach; rfl

/-- `fireReach ξ θ Δ k = ⊤` iff the `(k + 1)`-st origin fire reaches every site `x : ℕ`. -/
theorem fireReach_eq_top_iff (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    fireReach ξ θ Δ k = ⊤ ↔ ∀ x : ℕ, fireReaches ξ θ Δ x k := by
  classical
  unfold fireReach
  constructor
  · intro htop x
    by_contra hnr
    have hle : (⨆ y : ℕ, if fireReaches ξ θ Δ y k then (y : ℕ∞) else 0) ≤ (x : ℕ∞) := by
      refine iSup_le fun y ↦ ?_
      split_ifs with hy
      · by_cases hyx : y ≤ x
        · exact Nat.cast_le.mpr hyx
        · exact False.elim (hnr (fireReaches_mono_left (le_of_not_ge hyx) hy))
      · exact OrderBot.bot_le _
    rw [htop] at hle
    exact ENat.top_ne_natCast x (top_le_iff.mp hle).symm
  · intro hall
    refine le_antisymm le_top ?_
    have hmem : ∀ n : ℕ, (n : ℕ∞) ≤ ⨆ y : ℕ, if fireReaches ξ θ Δ y k then (y : ℕ∞) else 0 := by
      intro n
      have heq : (n : ℕ∞) = if fireReaches ξ θ Δ n k then (n : ℕ∞) else 0 := by simp [hall n]
      rw [heq]
      exact le_iSup (fun y : ℕ ↦ if fireReaches ξ θ Δ y k then (y : ℕ∞) else 0) n
    by_contra hlt
    have hne : (⨆ y : ℕ, if fireReaches ξ θ Δ y k then (y : ℕ∞) else 0) ≠ ⊤ := by
      intro heq
      exact hlt (le_of_eq heq.symm)
    obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp hne
    have hB1 := hmem (B + 1)
    rw [← hB] at hB1
    have hle : B + 1 ≤ B := Nat.cast_le.mp hB1
    omega

/-- For a finite `N : ℕ`, `fireReach ξ θ Δ k = (N : ℕ∞)` iff origin fire `k` reaches site `N`
and fails to reach `N + 1`. -/
theorem fireReach_eq_coe_iff (ξ θ Δ : ℕ → ℕ → ℝ) (k N : ℕ) :
    fireReach ξ θ Δ k = (N : ℕ∞) ↔
      fireReaches ξ θ Δ N k ∧ ¬ fireReaches ξ θ Δ (N + 1) k := by
  classical
  constructor
  · intro heq
    have hnot_top : fireReach ξ θ Δ k ≠ ⊤ := by
      rw [heq]; exact ENat.natCast_ne_top N
    have hex_fail : ∃ y, ¬ fireReaches ξ θ Δ y k := by
      by_contra! hall
      exact hnot_top ((fireReach_eq_top_iff ξ θ Δ k).mpr hall)
    let M := Nat.find hex_fail
    have hM_not : ¬ fireReaches ξ θ Δ M k := Nat.find_spec hex_fail
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      exact hM_not (hM0 ▸ fireReaches_zero ξ θ Δ k)
    obtain ⟨N', hM_eq⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
    have hN'_reaches : fireReaches ξ θ Δ N' k :=
      not_not.mp (Nat.find_min hex_fail (by omega : N' < M))
    have hN'1_not : ¬ fireReaches ξ θ Δ (N' + 1) k := by
      change ¬ fireReaches ξ θ Δ (N'.succ) k
      rw [← hM_eq]; exact hM_not
    have hval : fireReach ξ θ Δ k = (N' : ℕ∞) := by
      unfold fireReach
      refine le_antisymm (iSup_le fun y ↦ ?_) ?_
      · split_ifs with hy
        · by_cases hyN : y ≤ N'
          · exact Nat.cast_le.mpr hyN
          · exact False.elim (hN'1_not (fireReaches_mono_left (by omega : N' + 1 ≤ y) hy))
        · exact OrderBot.bot_le _
      · have hmem : (N' : ℕ∞) = if fireReaches ξ θ Δ N' k then (N' : ℕ∞) else 0 := by
          simp [hN'_reaches]
        rw [hmem]
        exact le_iSup (fun y : ℕ ↦ if fireReaches ξ θ Δ y k then (y : ℕ∞) else 0) N'
    have hNN' : N' = N := Nat.cast_injective (hval.symm.trans heq)
    exact hNN' ▸ ⟨hN'_reaches, hN'1_not⟩
  · rintro ⟨hN, hN1⟩
    unfold fireReach
    refine le_antisymm (iSup_le fun y ↦ ?_) ?_
    · split_ifs with hy
      · by_cases hyN : y ≤ N
        · exact Nat.cast_le.mpr hyN
        · exact False.elim (hN1 (fireReaches_mono_left (by omega : N + 1 ≤ y) hy))
      · exact OrderBot.bot_le _
    · have hmem : (N : ℕ∞) = if fireReaches ξ θ Δ N k then (N : ℕ∞) else 0 := by simp [hN]
      rw [hmem]
      exact le_iSup (fun y : ℕ ↦ if fireReaches ξ θ Δ y k then (y : ℕ∞) else 0) N

/-- Site `x` is reached by origin fire `k` iff `(x : ℕ∞) ≤ fireReach ξ θ Δ k`. -/
theorem coe_le_fireReach_iff (ξ θ Δ : ℕ → ℕ → ℝ) (x k : ℕ) :
    (x : ℕ∞) ≤ fireReach ξ θ Δ k ↔ fireReaches ξ θ Δ x k := by
  constructor
  · intro hle
    rcases eq_or_ne (fireReach ξ θ Δ k) ⊤ with htop | hne
    · exact (fireReach_eq_top_iff ξ θ Δ k).mp htop x
    · obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hN] at hle
      have hxN : x ≤ N := Nat.cast_le.mp hle
      exact fireReaches_mono_left hxN ((fireReach_eq_coe_iff ξ θ Δ k N).mp hN.symm).1
  · intro hr
    classical
    unfold fireReach
    have hmem : (x : ℕ∞) = if fireReaches ξ θ Δ x k then (x : ℕ∞) else 0 := by simp [hr]
    rw [hmem]
    exact le_iSup (fun y : ℕ ↦ if fireReaches ξ θ Δ y k then (y : ℕ∞) else 0) x

/-- Whenever `0 < ξ x i`, `0 ≤ θ x i`, `0 ≤ Δ x i`, and regrowth sums diverge to `∞` at every
site, the reach `fireReach ξ θ Δ` is unbounded: for every `x : ℕ`, infinitely many origin fires
reach `x`. -/
theorem exists_coe_le_fireReach {ξ θ Δ : ℕ → ℕ → ℝ}
    (hξ : ∀ x i, 0 < ξ x i) (hθ : ∀ x i, 0 ≤ θ x i) (hΔ : ∀ x i, 0 ≤ Δ x i)
    (hdiv : ∀ x, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ξ x i) atTop atTop) (x i : ℕ) :
    ∃ k, i ≤ k ∧ (x : ℕ∞) ≤ fireReach ξ θ Δ k := by
  obtain ⟨hex, _, _, _⟩ :=
    exists_fireReaches_and_strictMono_and_tendsto_siteFireTime hξ hθ hΔ hdiv x
  obtain ⟨k, hck, hrk⟩ := hex i
  have hik : i ≤ k := hck ▸ siteFireCount_le_self ξ θ Δ x k
  exact ⟨k, hik, (coe_le_fireReach_iff ξ θ Δ x k).mpr hrk⟩

/-- Index of the first infinite fire `inf {k | fireReach ξ θ Δ k = ⊤}` in `ℕ∞` (equal to `⊤` if
no origin fire reaches every site). -/
noncomputable def firstInfFire (ξ θ Δ : ℕ → ℕ → ℝ) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | fireReach ξ θ Δ k = ⊤}, (k : ℕ∞)

/-- Definitional expansion of `firstInfFire`. -/
theorem firstInfFire_def (ξ θ Δ : ℕ → ℕ → ℝ) :
    firstInfFire ξ θ Δ = ⨅ k ∈ {k : ℕ | fireReach ξ θ Δ k = ⊤}, (k : ℕ∞) := by
  unfold firstInfFire; rfl

/-- `firstInfFire ξ θ Δ = (k : ℕ∞)` iff `k` is the smallest origin fire index with
`fireReach ξ θ Δ k = ⊤`. -/
theorem firstInfFire_eq_coe_iff (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    firstInfFire ξ θ Δ = (k : ℕ∞) ↔
      fireReach ξ θ Δ k = ⊤ ∧ ∀ r < k, fireReach ξ θ Δ r ≠ ⊤ := by
  unfold firstInfFire
  constructor
  · intro heq
    have hex : ∃ r, fireReach ξ θ Δ r = ⊤ := by
      by_contra! hnone
      have htop : (⨅ r ∈ {r : ℕ | fireReach ξ θ Δ r = ⊤}, (r : ℕ∞)) = ⊤ := by simp [hnone]
      rw [htop] at heq
      exact ENat.top_ne_natCast k heq
    classical
    let k₀ := Nat.find hex
    have hk₀_top : fireReach ξ θ Δ k₀ = ⊤ := Nat.find_spec hex
    have hk₀_min : ∀ r < k₀, fireReach ξ θ Δ r ≠ ⊤ := fun r hr ↦ Nat.find_min hex hr
    have hval : (⨅ r ∈ {r : ℕ | fireReach ξ θ Δ r = ⊤}, (r : ℕ∞)) = (k₀ : ℕ∞) := by
      refine le_antisymm (iInf₂_le k₀ hk₀_top) (le_iInf₂ fun r hr ↦ Nat.cast_le.mpr ?_)
      exact not_lt.mp fun hlt ↦ hk₀_min r hlt hr
    have hkk₀ : k₀ = k := Nat.cast_injective (hval.symm.trans heq)
    exact hkk₀ ▸ ⟨hk₀_top, hk₀_min⟩
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (iInf₂_le k hk) (le_iInf₂ fun r hr ↦ Nat.cast_le.mpr ?_)
    exact not_lt.mp fun hlt ↦ hmin r hlt hr

/-- `firstInfFire ξ θ Δ = ⊤` iff every origin fire stops after finitely many sites. -/
theorem firstInfFire_eq_top_iff (ξ θ Δ : ℕ → ℕ → ℝ) :
    firstInfFire ξ θ Δ = ⊤ ↔ ∀ k : ℕ, fireReach ξ θ Δ k ≠ ⊤ := by
  unfold firstInfFire
  constructor
  · intro htop k hk
    have hle : (⨅ r ∈ {r : ℕ | fireReach ξ θ Δ r = ⊤}, (r : ℕ∞)) ≤ (k : ℕ∞) := iInf₂_le k hk
    rw [htop] at hle
    exact ENat.top_ne_natCast k (top_le_iff.mp hle).symm
  · intro hall
    simp [hall]

/-- Successive record-fire index `n_k` from Theorem `t:infirexists`: `n_0 = 0`, and when a strictly
larger fire reach exists after `n_k`, `n_{k+1}` is the least index `r > n_k` with
`fireReach ξ θ Δ (n_k) < fireReach ξ θ Δ r` (returning `n_k` otherwise). -/
noncomputable def recordFireIdx (ξ θ Δ : ℕ → ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := recordFireIdx ξ θ Δ k
    @dite ℕ (∃ r, prev < r ∧ fireReach ξ θ Δ prev < fireReach ξ θ Δ r) (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ prev)

/-- Successive record maximum reach `m_k = fireReach ξ θ Δ (recordFireIdx ξ θ Δ k)` from Theorem
`t:infirexists`. -/
noncomputable def recordMax (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) : ℕ∞ :=
  fireReach ξ θ Δ (recordFireIdx ξ θ Δ k)

@[simp, grind =]
theorem recordFireIdx_zero (ξ θ Δ : ℕ → ℕ → ℝ) : recordFireIdx ξ θ Δ 0 = 0 := by
  unfold recordFireIdx; rfl

@[simp, grind =]
theorem recordMax_zero (ξ θ Δ : ℕ → ℕ → ℝ) : recordMax ξ θ Δ 0 = fireReach ξ θ Δ 0 := by
  unfold recordMax; rfl

/-- Definitional expansion of `recordMax` in terms of `fireReach` and `recordFireIdx`. -/
theorem recordMax_def (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    recordMax ξ θ Δ k = fireReach ξ θ Δ (recordFireIdx ξ θ Δ k) := by
  unfold recordMax; rfl

/-- Step recurrence for `recordFireIdx` at `k + 1`. -/
theorem recordFireIdx_succ (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    recordFireIdx ξ θ Δ (k + 1) =
      let prev := recordFireIdx ξ θ Δ k
      @dite ℕ (∃ r, prev < r ∧ fireReach ξ θ Δ prev < fireReach ξ θ Δ r)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ prev) := by
  conv_lhs => unfold recordFireIdx

/-- `recordFireIdx` is pathwise nondecreasing. -/
theorem recordFireIdx_le_succ (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    recordFireIdx ξ θ Δ k ≤ recordFireIdx ξ θ Δ (k + 1) := by
  rw [recordFireIdx_succ]
  dsimp only
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).1.le
  · exact le_rfl

/-- `recordMax` is pathwise nondecreasing. -/
theorem recordMax_le_succ (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    recordMax ξ θ Δ k ≤ recordMax ξ θ Δ (k + 1) := by
  rw [recordMax_def, recordMax_def, recordFireIdx_succ]
  dsimp only
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).2.le
  · exact le_rfl

/-- Every origin fire `q ≤ recordFireIdx ξ θ Δ k` has reach at most `recordMax ξ θ Δ k`, and every
origin fire `q < recordFireIdx ξ θ Δ (k + 1)` also has reach at most `recordMax ξ θ Δ k`. -/
theorem fireReach_le_recordMax_of_le_and_lt_succ (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    (∀ q ≤ recordFireIdx ξ θ Δ k, fireReach ξ θ Δ q ≤ recordMax ξ θ Δ k) ∧
      (∀ q < recordFireIdx ξ θ Δ (k + 1), fireReach ξ θ Δ q ≤ recordMax ξ θ Δ k) := by
  induction k with
  | zero =>
    have h0 : ∀ q ≤ recordFireIdx ξ θ Δ 0, fireReach ξ θ Δ q ≤ recordMax ξ θ Δ 0 := by
      intro q hq
      obtain rfl : q = 0 := by simpa using hq
      simp
    refine ⟨h0, fun q hq ↦ ?_⟩
    rw [recordFireIdx_succ] at hq
    dsimp only at hq
    split_ifs at hq with h
    · rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
      · simp
      · have hmin := @Nat.find_min _ (Classical.decPred _) h q hq
        rw [recordFireIdx_zero] at hmin
        have hpos' : 0 < q := hpos
        rw [not_and] at hmin
        exact le_of_not_gt (hmin hpos')
    · simp at hq
  | succ k ih =>
    have hle_succ : ∀ q ≤ recordFireIdx ξ θ Δ (k + 1),
        fireReach ξ θ Δ q ≤ recordMax ξ θ Δ (k + 1) := by
      intro q hq
      rcases lt_or_eq_of_le hq with hlt | rfl
      · exact (ih.2 q hlt).trans (recordMax_le_succ ξ θ Δ k)
      · rw [recordMax_def]
    refine ⟨hle_succ, fun q hq ↦ ?_⟩
    rw [recordFireIdx_succ] at hq
    dsimp only at hq
    split_ifs at hq with h
    · by_cases hqk : q ≤ recordFireIdx ξ θ Δ (k + 1)
      · exact hle_succ q hqk
      · have hgt : recordFireIdx ξ θ Δ (k + 1) < q := Nat.lt_of_not_ge hqk
        have hmin := @Nat.find_min _ (Classical.decPred _) h q hq
        rw [not_and] at hmin
        simpa only [recordMax_def] using le_of_not_gt (hmin hgt)
    · exact hle_succ q hq.le

/-- Every origin fire `q ≤ recordFireIdx ξ θ Δ k` has reach at most `recordMax ξ θ Δ k`. -/
theorem fireReach_le_recordMax_of_le {ξ θ Δ : ℕ → ℕ → ℝ} {k q : ℕ}
    (hq : q ≤ recordFireIdx ξ θ Δ k) :
    fireReach ξ θ Δ q ≤ recordMax ξ θ Δ k :=
  (fireReach_le_recordMax_of_le_and_lt_succ ξ θ Δ k).1 q hq

/-- Every origin fire `q < recordFireIdx ξ θ Δ (k + 1)` has reach at most `recordMax ξ θ Δ k`. -/
theorem fireReach_le_recordMax_of_lt_succ {ξ θ Δ : ℕ → ℕ → ℝ} {k q : ℕ}
    (hq : q < recordFireIdx ξ θ Δ (k + 1)) :
    fireReach ξ θ Δ q ≤ recordMax ξ θ Δ k :=
  (fireReach_le_recordMax_of_le_and_lt_succ ξ θ Δ k).2 q hq

/-- When all origin fires stop finitely (`∀ k, fireReach ξ θ Δ k ≠ ⊤`) and `fireReach` is
unbounded (as guaranteed by `exists_coe_le_fireReach`), the record indices `recordFireIdx` and
record maxima `recordMax` are both strictly monotone and `recordMax` is unbounded. -/
theorem strictMono_recordFireIdx_and_recordMax {ξ θ Δ : ℕ → ℕ → ℝ}
    (hfin : ∀ k, fireReach ξ θ Δ k ≠ ⊤)
    (hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach ξ θ Δ k) :
    StrictMono (recordFireIdx ξ θ Δ) ∧
      StrictMono (recordMax ξ θ Δ) ∧
      ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ recordMax ξ θ Δ k := by
  have hex_next : ∀ p : ℕ, ∃ r, p < r ∧ fireReach ξ θ Δ p < fireReach ξ θ Δ r := by
    intro p
    have hbd : ∀ q : ℕ, ∃ B : ℕ, ∀ r ≤ q, fireReach ξ θ Δ r ≤ (B : ℕ∞) := by
      intro q
      induction q with
      | zero =>
        obtain ⟨B₀, hB₀⟩ := ENat.ne_top_iff_exists.mp (hfin 0)
        refine ⟨B₀, fun r hr ↦ ?_⟩
        obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
        exact hB₀.symm.le
      | succ q ih =>
        obtain ⟨B, hB⟩ := ih
        obtain ⟨Bq, hBq⟩ := ENat.ne_top_iff_exists.mp (hfin (q + 1))
        refine ⟨max B Bq, fun r hr ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hr with hle | rfl
        · exact (hB r hle).trans (Nat.cast_le.mpr (le_max_left _ _))
        · exact hBq.symm.le.trans (Nat.cast_le.mpr (le_max_right _ _))
    obtain ⟨B, hB⟩ := hbd p
    obtain ⟨r, hr⟩ := hunb (B + 1)
    have hlt_B : (B : ℕ∞) < (B + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_self B
    have hpr : p < r := by
      by_contra hle
      have hle' : r ≤ p := Nat.le_of_not_gt hle
      exact absurd hr (not_le_of_gt ((hB r hle').trans_lt hlt_B))
    have hreach_lt : fireReach ξ θ Δ p < fireReach ξ θ Δ r :=
      ((hB p le_rfl).trans_lt hlt_B).trans_le hr
    exact ⟨r, hpr, hreach_lt⟩
  have hstep : ∀ k, recordFireIdx ξ θ Δ k < recordFireIdx ξ θ Δ (k + 1) ∧
      recordMax ξ θ Δ k < recordMax ξ θ Δ (k + 1) := by
    intro k
    classical
    have hex := hex_next (recordFireIdx ξ θ Δ k)
    have hspec : recordFireIdx ξ θ Δ k < recordFireIdx ξ θ Δ (k + 1) ∧
        fireReach ξ θ Δ (recordFireIdx ξ θ Δ k) <
          fireReach ξ θ Δ (recordFireIdx ξ θ Δ (k + 1)) := by
      have h_eq : recordFireIdx ξ θ Δ (k + 1) = @Nat.find _ (Classical.decPred _) hex := by
        conv_lhs => unfold recordFireIdx
        exact dite_eq_left hex
      rw [h_eq]
      exact @Nat.find_spec _ (Classical.decPred _) hex
    exact hspec
  have hmono_idx : StrictMono (recordFireIdx ξ θ Δ) :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep k).1
  have hmono_max : StrictMono (recordMax ξ θ Δ) :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep k).2
  refine ⟨hmono_idx, hmono_max, fun x ↦ ?_⟩
  have hreach_unb : ∀ N : ℕ, ∃ k, (N : ℕ∞) ≤ recordMax ξ θ Δ k := by
    intro N
    induction N with
    | zero => exact ⟨0, OrderBot.bot_le _⟩
    | succ N ih =>
      obtain ⟨k, hk⟩ := ih
      have hlt_k : (N : ℕ∞) < recordMax ξ θ Δ (k + 1) :=
        hk.trans_lt (hmono_max (Nat.lt_succ_self k))
      obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp (hfin (recordFireIdx ξ θ Δ (k + 1)))
      change (N : ℕ∞) < fireReach ξ θ Δ (recordFireIdx ξ θ Δ (k + 1)) at hlt_k
      rw [← hM] at hlt_k
      have hNM : N < M := Nat.cast_lt.mp hlt_k
      refine ⟨k + 1, ?_⟩
      change (N + 1 : ℕ∞) ≤ fireReach ξ θ Δ (recordFireIdx ξ θ Δ (k + 1))
      rw [← hM]
      exact Nat.cast_le.mpr hNM
  exact hreach_unb x

end OccupancyAndRecords

/-! ### 2. Finite-Support Locality and Joint Measurability -/

section LocalityAndMeasurability

/-- **Locality of `originFireTime`**: `originFireTime ξ θ k` depends only on `ξ 0 j` (`j ≤ k`)
and `θ 0 j` (`j < k`). -/
theorem originFireTime_congr {ξ₁ θ₁ ξ₂ θ₂ : ℕ → ℕ → ℝ} {k : ℕ}
    (hξ : ∀ j ≤ k, ξ₁ 0 j = ξ₂ 0 j) (hθ : ∀ j < k, θ₁ 0 j = θ₂ 0 j) :
    originFireTime ξ₁ θ₁ k = originFireTime ξ₂ θ₂ k := by
  simp only [originFireTime_def]
  rw [Finset.sum_congr rfl fun j hj ↦ ?_, hξ k le_rfl]
  have hjk : j < k := Finset.mem_range.mp hj
  rw [hξ j hjk.le, hθ j hjk]

/-- **Sharp locality of propagation**: if `(ξ₁, θ₁, Δ₁)` and `(ξ₂, θ₂, Δ₂)` agree on all sites
`y ≤ x` and indices `i ≤ k`, then `fireReaches`, `fireArrivalTime`, and `siteFireCount` coincide
at all `(y, r)` with `y ≤ x` and `r ≤ k` (and `siteFireTime` coincides at `(y, i)` for `i ≤ k`). -/
theorem fireReaches_and_arrival_congr {ξ₁ θ₁ Δ₁ ξ₂ θ₂ Δ₂ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hξ : ∀ y ≤ x, ∀ i ≤ k, ξ₁ y i = ξ₂ y i)
    (hθ : ∀ y ≤ x, ∀ i ≤ k, θ₁ y i = θ₂ y i)
    (hΔ : ∀ y ≤ x, ∀ i ≤ k, Δ₁ y i = Δ₂ y i) :
    (∀ y ≤ x, ∀ r ≤ k,
      (fireReaches ξ₁ θ₁ Δ₁ y r ↔ fireReaches ξ₂ θ₂ Δ₂ y r) ∧
        fireArrivalTime ξ₁ θ₁ Δ₁ y r = fireArrivalTime ξ₂ θ₂ Δ₂ y r) ∧
      (∀ y ≤ x, ∀ r ≤ k + 1, siteFireCount ξ₁ θ₁ Δ₁ y r = siteFireCount ξ₂ θ₂ Δ₂ y r) := by
  have hmain : ∀ y ≤ x,
      (∀ r ≤ k, (fireReaches ξ₁ θ₁ Δ₁ y r ↔ fireReaches ξ₂ θ₂ Δ₂ y r) ∧
        fireArrivalTime ξ₁ θ₁ Δ₁ y r = fireArrivalTime ξ₂ θ₂ Δ₂ y r) ∧
      (∀ r ≤ k + 1, siteFireCount ξ₁ θ₁ Δ₁ y r = siteFireCount ξ₂ θ₂ Δ₂ y r) := by
    intro y hyx
    induction y with
    | zero =>
      refine ⟨fun r hr ↦ ⟨by simp [fireReaches_zero], ?_⟩, fun r _ ↦ by simp⟩
      simpa [fireArrivalTime_zero] using originFireTime_congr
        (fun j hj ↦ hξ 0 (Nat.zero_le x) j (hj.trans hr))
        (fun j hj ↦ hθ 0 (Nat.zero_le x) j (hj.le.trans hr))
    | succ y ih =>
      obtain ⟨ih_r, ih_c⟩ := ih (Nat.le_of_succ_le hyx)
      have hsft_y : ∀ i < siteFireCount ξ₁ θ₁ Δ₁ y (k + 1),
          siteFireTime ξ₁ θ₁ Δ₁ y i = siteFireTime ξ₂ θ₂ Δ₂ y i := by
        intro i hi
        obtain ⟨m, hmk, hcm, hrm⟩ := exists_lt_siteFireCount_eq hi
        have hmk' : m ≤ k := Nat.lt_succ_iff.mp hmk
        have hrm₂ : fireReaches ξ₂ θ₂ Δ₂ y m := (ih_r m hmk').1.mp hrm
        have hcm₂ : siteFireCount ξ₂ θ₂ Δ₂ y m = i :=
          (ih_c m (hmk'.trans (Nat.le_succ k))).symm.trans hcm
        rw [siteFireTime_eq_fireArrivalTime hcm hrm, siteFireTime_eq_fireArrivalTime hcm₂ hrm₂,
          (ih_r m hmk').2]
      have hstep : ∀ m ≤ k + 1, ∀ r < m,
          (fireReaches ξ₁ θ₁ Δ₁ (y + 1) r ↔ fireReaches ξ₂ θ₂ Δ₂ (y + 1) r) ∧
            fireArrivalTime ξ₁ θ₁ Δ₁ (y + 1) r = fireArrivalTime ξ₂ θ₂ Δ₂ (y + 1) r := by
        intro m hm
        induction m with
        | zero => intro r hr; omega
        | succ m ihm =>
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact ihm (Nat.le_of_succ_le hm) r hlt
          · have hrk : r ≤ k := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Nat.lt_succ_self r) hm)
            have hcnt_dst : siteFireCount ξ₁ θ₁ Δ₁ (y + 1) r =
                siteFireCount ξ₂ θ₂ Δ₂ (y + 1) r := by
              classical
              simp only [siteFireCount_def]
              congr 1
              exact Finset.filter_congr fun q hq ↦
                (ihm (Nat.le_of_succ_le hm) q (Finset.mem_range.mp hq)).1
            have htree_eq : treeAppearanceTime ξ₁ θ₁ Δ₁ (y + 1)
                  (siteFireCount ξ₁ θ₁ Δ₁ (y + 1) r) =
                treeAppearanceTime ξ₂ θ₂ Δ₂ (y + 1)
                  (siteFireCount ξ₂ θ₂ Δ₂ (y + 1) r) := by
              rw [← hcnt_dst]
              cases h_j : siteFireCount ξ₁ θ₁ Δ₁ (y + 1) r with
              | zero => simp [hξ (y + 1) hyx 0 (Nat.zero_le k)]
              | succ j =>
                simp only [treeAppearanceTime_succ]
                have hj_lt : j < siteFireCount ξ₁ θ₁ Δ₁ (y + 1) r := h_j ▸ Nat.lt_succ_self j
                obtain ⟨q, hqr, hcq, hrq⟩ := exists_lt_siteFireCount_eq hj_lt
                have hq_step := ihm (Nat.le_of_succ_le hm) q hqr
                have hrq₂ : fireReaches ξ₂ θ₂ Δ₂ (y + 1) q := hq_step.1.mp hrq
                have hcq₂ : siteFireCount ξ₂ θ₂ Δ₂ (y + 1) q = j := by
                  have hcnt_q : siteFireCount ξ₁ θ₁ Δ₁ (y + 1) q =
                      siteFireCount ξ₂ θ₂ Δ₂ (y + 1) q := by
                    classical
                    simp only [siteFireCount_def]
                    congr 1
                    exact Finset.filter_congr fun p hp ↦
                      (ihm (Nat.le_of_succ_le hm) p ((Finset.mem_range.mp hp).trans hqr)).1
                  exact hcnt_q.symm.trans hcq
                have hj_le_k' : j ≤ k := by
                  have h1 : siteFireCount ξ₁ θ₁ Δ₁ (y + 1) r ≤ r :=
                    siteFireCount_le_self ξ₁ θ₁ Δ₁ (y + 1) r
                  omega
                rw [siteFireTime_eq_fireArrivalTime hcq hrq,
                  siteFireTime_eq_fireArrivalTime hcq₂ hrq₂, hq_step.2,
                  hθ (y + 1) hyx j (hj_le_k'.trans le_rfl),
                  hξ (y + 1) hyx (j + 1) (by
                    have h1 : siteFireCount ξ₁ θ₁ Δ₁ (y + 1) r ≤ r :=
                      siteFireCount_le_self ξ₁ θ₁ Δ₁ (y + 1) r
                    omega)]
            by_cases hrx₁ : fireReaches ξ₁ θ₁ Δ₁ y r
            · have hrx₂ : fireReaches ξ₂ θ₂ Δ₂ y r := (ih_r r hrk).1.mp hrx₁
              have hci : siteFireCount ξ₁ θ₁ Δ₁ y r = siteFireCount ξ₂ θ₂ Δ₂ y r :=
                ih_c r (hrk.trans (Nat.le_succ k))
              have hi_lt : siteFireCount ξ₁ θ₁ Δ₁ y r < siteFireCount ξ₁ θ₁ Δ₁ y (k + 1) :=
                siteFireCount_lt_of_lt (Nat.lt_succ_of_le hrk) hrx₁
              have hi_le_k : siteFireCount ξ₁ θ₁ Δ₁ y r ≤ k :=
                (siteFireCount_le_self ξ₁ θ₁ Δ₁ y r).trans hrk
              have hy_le : y ≤ x := Nat.le_of_succ_le hyx
              have h_iff : fireReaches ξ₁ θ₁ Δ₁ (y + 1) r ↔ fireReaches ξ₂ θ₂ Δ₂ (y + 1) r := by
                have hs1 := fireReaches_succ_iff ξ₁ θ₁ Δ₁ y r
                have hs2 := fireReaches_succ_iff ξ₂ θ₂ Δ₂ y r
                dsimp only at hs1 hs2
                rw [hs1, hs2]
                simp only [hrx₁, hrx₂, true_and]
                rw [← hci, ← hcnt_dst, htree_eq, hsft_y _ hi_lt,
                  hθ y hy_le _ hi_le_k, hΔ y hy_le _ hi_le_k]
                have hbar_congr : ∀ {a : ℝ},
                    (∀ q < siteFireCount ξ₁ θ₁ Δ₁ y r,
                      siteFireTime ξ₁ θ₁ Δ₁ y q + Δ₁ y q + θ₁ y q < a) ↔
                    (∀ q < siteFireCount ξ₁ θ₁ Δ₁ y r,
                      siteFireTime ξ₂ θ₂ Δ₂ y q + Δ₂ y q + θ₂ y q < a) := by
                  intro a
                  refine forall_congr' fun q ↦ imp_congr_right fun hqi ↦ ?_
                  rw [hsft_y q (hqi.trans hi_lt), hΔ y hy_le q (hqi.le.trans hi_le_k),
                    hθ y hy_le q (hqi.le.trans hi_le_k)]
                refine or_congr
                  (and_congr Iff.rfl (and_congr hbar_congr (by rw [← hcnt_dst])))
                  (and_congr Iff.rfl (and_congr hbar_congr (by rw [← hcnt_dst])))
              refine ⟨h_iff, ?_⟩
              by_cases hr1 : fireReaches ξ₁ θ₁ Δ₁ (y + 1) r
              · have hr2 : fireReaches ξ₂ θ₂ Δ₂ (y + 1) r := h_iff.mp hr1
                rw [fireArrivalTime_succ_of_fireReaches hr1,
                  fireArrivalTime_succ_of_fireReaches hr2, ← hcnt_dst, htree_eq, ← hci]
                congr 1
                · rw [← hcnt_dst]
                · rw [effectiveSpreadStart_def, effectiveSpreadStart_def]
                  congr 1
                  congr 1
                  · rw [hsft_y _ hi_lt, hΔ y hy_le _ hi_le_k]
                  · refine Finset.image_congr fun q hq ↦ ?_
                    have hqi : q < siteFireCount ξ₁ θ₁ Δ₁ y r := Finset.mem_range.mp hq
                    rw [hsft_y q (hqi.trans hi_lt), hΔ y hy_le q (hqi.le.trans hi_le_k),
                      hθ y hy_le q (hqi.le.trans hi_le_k)]
              · have hr2 : ¬ fireReaches ξ₂ θ₂ Δ₂ (y + 1) r := fun h ↦ hr1 (h_iff.mpr h)
                rw [fireArrivalTime_eq_zero_of_not_fireReaches hr1,
                  fireArrivalTime_eq_zero_of_not_fireReaches hr2]
            · have hrx₂ : ¬ fireReaches ξ₂ θ₂ Δ₂ y r := fun h ↦ hrx₁ ((ih_r r hrk).1.mpr h)
              have hnr₁ : ¬ fireReaches ξ₁ θ₁ Δ₁ (y + 1) r := fun h ↦ hrx₁ (fireReaches_of_succ h)
              have hnr₂ : ¬ fireReaches ξ₂ θ₂ Δ₂ (y + 1) r := fun h ↦ hrx₂ (fireReaches_of_succ h)
              rw [fireArrivalTime_eq_zero_of_not_fireReaches hnr₁,
                fireArrivalTime_eq_zero_of_not_fireReaches hnr₂]
              exact ⟨⟨fun h ↦ False.elim (hnr₁ h), fun h ↦ False.elim (hnr₂ h)⟩, rfl⟩
      refine ⟨fun r hr ↦ hstep (k + 1) le_rfl r (Nat.lt_succ_of_le hr), fun r hr ↦ ?_⟩
      classical
      simp only [siteFireCount_def]
      congr 1
      exact Finset.filter_congr fun q hq ↦
        (hstep (k + 1) le_rfl q ((Finset.mem_range.mp hq).trans_le hr)).1
  exact ⟨fun y hy ↦ (hmain y hy).1, fun y hy ↦ (hmain y hy).2⟩

private lemma measurable_originFireTime_aux {Ω : Type*} [MeasurableSpace Ω] {ξ θ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i) (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i) (k : ℕ) :
    Measurable fun ω ↦ originFireTime (ξ ω) (θ ω) k := by
  have heq : (fun ω ↦ originFireTime (ξ ω) (θ ω) k) =
      fun ω ↦ (∑ j ∈ Finset.range k, (ξ ω 0 j + θ ω 0 j)) + ξ ω 0 k := by
    ext ω; exact originFireTime_def (ξ ω) (θ ω) k
  rw [heq]
  exact (Finset.measurable_sum _ fun j _ ↦ (hξ 0 j).add (hθ 0 j)).add (hξ 0 k)

private lemma measurable_siteFireCount_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} {x : ℕ} (k : ℕ)
    (hreach : ∀ r < k, MeasurableSet {ω | fireReaches (ξ ω) (θ ω) (Δ ω) x r}) :
    Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun r hr ↦ hreach r (Nat.lt_succ_of_lt hr)
    have hcur := hreach k (Nat.lt_succ_self k)
    have h_eq : (fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x (k + 1)) =
        fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x k +
          @ite ℕ (fireReaches (ξ ω) (θ ω) (Δ ω) x k) (Classical.propDecidable _) 1 0 := by
      ext ω
      by_cases hr : fireReaches (ξ ω) (θ ω) (Δ ω) x k
      · rw [siteFireCount_succ_of_fireReaches hr,
          ite_eq_left (c := fireReaches (ξ ω) (θ ω) (Δ ω) x k) hr]
      · rw [siteFireCount_succ_of_not_fireReaches hr,
          ite_eq_right (c := fireReaches (ξ ω) (θ ω) (Δ ω) x k) hr, add_zero]
    rw [h_eq]
    exact hprev.add (Measurable.ite hcur measurable_const measurable_const)

private lemma measurable_siteFireTime_prefix {Ω : Type*} [MeasurableSpace Ω]
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} {x : ℕ}
    (hreach : ∀ r, MeasurableSet {ω | fireReaches (ξ ω) (θ ω) (Δ ω) x r})
    (harr : ∀ r, Measurable fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) x r) (i : ℕ) :
    Measurable fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x i := by
  classical
  have hcnt : ∀ m, Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x m :=
    fun m ↦ measurable_siteFireCount_of_lt m fun r _ ↦ hreach r
  have hm_set : ∀ m, MeasurableSet
      {ω | siteFireCount (ξ ω) (θ ω) (Δ ω) x m = i ∧ fireReaches (ξ ω) (θ ω) (Δ ω) x m} :=
    fun m ↦ (measurableSet_eq_fun (hcnt m) measurable_const).inter (hreach m)
  let seq : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 0) fun m f ω ↦
    if siteFireCount (ξ ω) (θ ω) (Δ ω) x m = i ∧ fireReaches (ξ ω) (θ ω) (Δ ω) x m then
      fireArrivalTime (ξ ω) (θ ω) (Δ ω) x m
    else f ω
  have hseq_meas : ∀ N, Measurable (seq N) := by
    intro N
    induction N with
    | zero => exact measurable_const
    | succ m ih => exact Measurable.ite (hm_set m) (harr m) ih
  have hlim : ∀ ω, Tendsto (fun N ↦ seq N ω) atTop (𝓝 (siteFireTime (ξ ω) (θ ω) (Δ ω) x i)) := by
    intro ω
    by_cases hex : ∃ m, siteFireCount (ξ ω) (θ ω) (Δ ω) x m = i ∧
        fireReaches (ξ ω) (θ ω) (Δ ω) x m
    · obtain ⟨m₀, hcm₀, hrm₀⟩ := hex
      have huniq : ∀ m, siteFireCount (ξ ω) (θ ω) (Δ ω) x m = i ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) x m → m = m₀ := by
        rintro m ⟨hcm, hrm⟩
        rcases lt_trichotomy m m₀ with hlt | rfl | hgt
        · exact absurd (hcm.trans hcm₀.symm) (siteFireCount_lt_of_lt hlt hrm).ne
        · rfl
        · exact absurd (hcm₀.trans hcm.symm) (siteFireCount_lt_of_lt hgt hrm₀).ne
      have hev : ∀ N ≥ m₀ + 1, seq N ω = siteFireTime (ξ ω) (θ ω) (Δ ω) x i := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base =>
          change (if siteFireCount (ξ ω) (θ ω) (Δ ω) x m₀ = i ∧
              fireReaches (ξ ω) (θ ω) (Δ ω) x m₀ then
            fireArrivalTime (ξ ω) (θ ω) (Δ ω) x m₀ else seq m₀ ω) =
            siteFireTime (ξ ω) (θ ω) (Δ ω) x i
          rw [ite_eq_left ⟨hcm₀, hrm₀⟩, siteFireTime_eq_fireArrivalTime hcm₀ hrm₀]
        | succ n hn ih =>
          change (if siteFireCount (ξ ω) (θ ω) (Δ ω) x n = i ∧
              fireReaches (ξ ω) (θ ω) (Δ ω) x n then
            fireArrivalTime (ξ ω) (θ ω) (Δ ω) x n else seq n ω) =
            siteFireTime (ξ ω) (θ ω) (Δ ω) x i
          have hne : ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x n = i ∧
              fireReaches (ξ ω) (θ ω) (Δ ω) x n) := fun h ↦ by
            have := huniq n h
            omega
          rw [ite_eq_right hne, ih]
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀ + 1, fun N hN ↦ (hev N hN).symm⟩)
    · have h0 : siteFireTime (ξ ω) (θ ω) (Δ ω) x i = 0 := by
        rw [siteFireTime_def]
        exact dite_eq_right hex
      have hseq0 : ∀ N, seq N ω = 0 := by
        intro N
        induction N with
        | zero => rfl
        | succ n ih =>
          change (if siteFireCount (ξ ω) (θ ω) (Δ ω) x n = i ∧
              fireReaches (ξ ω) (θ ω) (Δ ω) x n then
            fireArrivalTime (ξ ω) (θ ω) (Δ ω) x n else seq n ω) = 0
          rw [ite_eq_right (c := siteFireCount (ξ ω) (θ ω) (Δ ω) x n = i ∧
              fireReaches (ξ ω) (θ ω) (Δ ω) x n) (fun h ↦ hex ⟨n, h⟩), ih]
      rw [h0]
      exact tendsto_const_nhds.congr fun N ↦ (hseq0 N).symm
  exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr hlim)

private lemma measurable_siteStream_aux {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (x : ℕ) :
    (∀ k, MeasurableSet {ω | fireReaches (ξ ω) (θ ω) (Δ ω) x k}) ∧
      (∀ k, Measurable fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) x k) := by
  induction x with
  | zero =>
    refine ⟨fun k ↦ by simp [fireReaches_zero], fun k ↦ ?_⟩
    simpa [fireArrivalTime_zero] using measurable_originFireTime_aux hξ hθ k
  | succ x ih =>
    rcases ih with ⟨hreach_x, harr_x⟩
    have hcnt_x : ∀ k, Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x k :=
      fun k ↦ measurable_siteFireCount_of_lt k fun r _ ↦ hreach_x r
    have hsft_x : ∀ i, Measurable fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x i :=
      fun i ↦ measurable_siteFireTime_prefix hreach_x harr_x i
    have hidx : ∀ (f : Ω → ℕ → ℝ) (hf : ∀ i, Measurable fun ω ↦ f ω i)
        (g : Ω → ℕ) (hg : Measurable g), Measurable fun ω ↦ f ω (g ω) := by
      intro f hf g hg
      have heq : (fun ω ↦ f ω (g ω)) = fun ω ↦ ∑' i : ℕ, if g ω = i then f ω i else 0 := by
        ext ω
        rw [tsum_eq_single (g ω) (fun i hi ↦ ite_eq_right (Ne.symm hi)), ite_eq_left rfl]
      rw [heq]
      refine Measurable.tsum fun i ↦ Measurable.ite (measurableSet_eq_fun hg measurable_const)
        (hf i) measurable_const
    have hstep : ∀ m,
        (∀ r < m, MeasurableSet {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) r}) ∧
          (∀ r < m, Measurable fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) r) := by
      intro m
      induction m with
      | zero => exact ⟨fun _ hr ↦ False.elim (Nat.not_lt_zero _ hr),
          fun _ hr ↦ False.elim (Nat.not_lt_zero _ hr)⟩
      | succ m ihm =>
        rcases ihm with ⟨hr_lt, ha_lt⟩
        have hr_le : ∀ r ≤ m, MeasurableSet {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) r} ∧
            Measurable fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) r := by
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hr) with hlt | rfl
          · exact ⟨hr_lt r hlt, ha_lt r hlt⟩
          · classical
            have hcnt_dst : Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r :=
              measurable_siteFireCount_of_lt r hr_lt
            let bndTime : ℕ → Ω → ℝ := fun j ω ↦
              if h : ∃ q < r, siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q = j ∧
                  fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) q then
                fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) (Nat.find h)
              else 0
            have hbnd_meas : ∀ j, Measurable (bndTime j) := by
              intro j
              let seq : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 0) fun q f ω ↦
                if hq : q < r then
                  if siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q = j ∧
                      fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) q then
                    fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) q
                  else f ω
                else f ω
              have hseq_meas : ∀ N, Measurable (seq N) := by
                intro N
                induction N with
                | zero => exact measurable_const
                | succ q ihq =>
                  by_cases hqr : q < r
                  · have hm_cnt : Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q :=
                      measurable_siteFireCount_of_lt q fun p hp ↦ hr_lt p (hp.trans hqr)
                    have hm_set : MeasurableSet {ω | siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q = j ∧
                        fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) q} :=
                      (measurableSet_eq_fun hm_cnt measurable_const).inter (hr_lt q hqr)
                    have hm_seq : seq (q + 1) = fun ω ↦
                        if siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q = j ∧
                            fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) q then
                          fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) q
                        else seq q ω := by
                      ext ω
                      change (if h : q < r then _ else seq q ω) = _
                      rw [dite_eq_left hqr]
                    rw [hm_seq]
                    exact Measurable.ite hm_set (ha_lt q hqr) ihq
                  · have hm_seq : seq (q + 1) = seq q := by
                      ext ω
                      change (if h : q < r then _ else seq q ω) = seq q ω
                      exact dite_eq_right hqr
                    rw [hm_seq]
                    exact ihq
              have hseq_eq : bndTime j = seq r := by
                ext ω
                by_cases h_ex : ∃ q < r, siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q = j ∧
                    fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) q
                · obtain ⟨q₀, hq₀_lt, hcq₀, hrq₀⟩ := h_ex
                  have hval : bndTime j ω = fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) q₀ := by
                    dsimp only [bndTime]
                    have hex' : ∃ q < r, siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q = j ∧
                        fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) q := ⟨q₀, hq₀_lt, hcq₀, hrq₀⟩
                    have hspec' := Nat.find_spec hex'
                    have hq₀_eq' : Nat.find hex' = q₀ := by
                      rcases lt_trichotomy (Nat.find hex') q₀ with h1 | h1 | h1
                      · exact absurd (hspec'.2.1.trans hcq₀.symm)
                          (siteFireCount_lt_of_lt h1 hspec'.2.2).ne
                      · exact h1
                      · exact absurd (hcq₀.trans hspec'.2.1.symm)
                          (siteFireCount_lt_of_lt h1 hrq₀).ne
                    rw [dite_eq_left hex', hq₀_eq']
                  have hseq_val : ∀ N, N ≤ r → seq N ω =
                      if q₀ < N then fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) q₀ else 0 := by
                    intro N hN
                    induction N with
                    | zero => simp [seq]
                    | succ n ihn =>
                      have hnr : n < r := hN
                      have ihn' := ihn (Nat.le_of_lt hnr)
                      change (if h : n < r then
                          if siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) n = j ∧
                              fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) n then
                            fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) n
                          else seq n ω else seq n ω) = _
                      rw [dite_eq_left hnr]
                      rcases lt_trichotomy n q₀ with hlt | rfl | hgt
                      · have hne : ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) n = j ∧
                            fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) n) := fun ⟨hc, hrn⟩ ↦
                          (siteFireCount_lt_of_lt hlt hrn).ne (hc.trans hcq₀.symm)
                        rw [ite_eq_right hne, ihn']
                        have h1 : ¬ q₀ < n := by omega
                        have h2 : ¬ q₀ < n + 1 := by omega
                        simp [h1, h2]
                      · rw [ite_eq_left ⟨hcq₀, hrq₀⟩, ite_eq_left (Nat.lt_succ_self n)]
                      · have hne : ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) n = j ∧
                            fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) n) := fun ⟨hc, hrn⟩ ↦
                          (siteFireCount_lt_of_lt hgt hrq₀).ne (hcq₀.trans hc.symm)
                        rw [ite_eq_right hne, ihn', ite_eq_left hgt,
                          ite_eq_left (Nat.lt_succ_of_lt hgt)]
                  rw [hval, hseq_val r le_rfl, ite_eq_left hq₀_lt]
                · have hval : bndTime j ω = 0 := by
                    dsimp only [bndTime]
                    exact dite_eq_right h_ex
                  have hseq0 : ∀ N ≤ r, seq N ω = 0 := by
                    intro N hN
                    induction N with
                    | zero => rfl
                    | succ n ihn =>
                      have hnr : n < r := hN
                      change (if h : n < r then
                          if siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) n = j ∧
                              fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) n then
                            fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) n
                          else seq n ω else seq n ω) = 0
                      rw [dite_eq_left hnr, ite_eq_right fun h ↦ h_ex ⟨n, hnr, h⟩,
                        ihn (Nat.le_of_lt hnr)]
                  rw [hval, hseq0 r le_rfl]
              rw [hseq_eq]
              exact hseq_meas r
            let treeApp : Ω → ℝ := fun ω ↦
              let j := siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r
              if j = 0 then ξ ω (x + 1) 0
              else bndTime (j - 1) ω + θ ω (x + 1) (j - 1) + ξ ω (x + 1) j
            have htree_eq : ∀ ω, treeApp ω =
                treeAppearanceTime (ξ ω) (θ ω) (Δ ω) (x + 1)
                  (siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r) := by
              intro ω
              dsimp only [treeApp]
              cases hj : siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r with
              | zero => simp [treeAppearanceTime_zero]
              | succ j =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel, treeAppearanceTime_succ]
                have hj_lt : j < siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r :=
                  hj ▸ Nat.lt_succ_self j
                obtain ⟨q, hqr, hcq, hrq⟩ := exists_lt_siteFireCount_eq hj_lt
                have hex : ∃ q < r, siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) q = j ∧
                    fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) q := ⟨q, hqr, hcq, hrq⟩
                have hbnd_eq : bndTime j ω = siteFireTime (ξ ω) (θ ω) (Δ ω) (x + 1) j := by
                  dsimp only [bndTime]
                  rw [dite_eq_left hex]
                  have hspec := Nat.find_spec hex
                  exact (siteFireTime_eq_fireArrivalTime hspec.2.1 hspec.2.2).symm
                rw [hbnd_eq]
            have htree_meas : Measurable treeApp := by
              have h0 : MeasurableSet {ω | siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r = 0} :=
                measurableSet_eq_fun hcnt_dst measurable_const
              have h1 : Measurable fun ω ↦ bndTime
                  (siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r - 1) ω :=
                hidx (fun ω j ↦ bndTime j ω) (fun j ↦ hbnd_meas j)
                  (fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r - 1)
                  (hcnt_dst.sub measurable_const)
              have h2 : Measurable fun ω ↦
                  θ ω (x + 1) (siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r - 1) :=
                hidx (fun ω j ↦ θ ω (x + 1) j) (fun j ↦ hθ (x + 1) j)
                  (fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r - 1)
                  (hcnt_dst.sub measurable_const)
              have h3 : Measurable fun ω ↦
                  ξ ω (x + 1) (siteFireCount (ξ ω) (θ ω) (Δ ω) (x + 1) r) :=
                hidx (fun ω j ↦ ξ ω (x + 1) j) (fun j ↦ hξ (x + 1) j) _ hcnt_dst
              exact Measurable.ite h0 (hξ (x + 1) 0) ((h1.add h2).add h3)
            have hi_meas : Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x r := hcnt_x r
            have h_ti : Measurable fun ω ↦
                siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) :=
              hidx (fun ω i ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x i) hsft_x _ hi_meas
            have h_Δi : Measurable fun ω ↦
                Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) :=
              hidx (fun ω i ↦ Δ ω x i) (fun i ↦ hΔ x i) _ hi_meas
            have h_θi : Measurable fun ω ↦
                θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) :=
              hidx (fun ω i ↦ θ ω x i) (fun i ↦ hθ x i) _ hi_meas
            have h_rhs1 : Measurable fun ω ↦
                siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                  Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) := h_ti.add h_Δi
            have h_rhs2 : Measurable fun ω ↦
                siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                  Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                  θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) := h_rhs1.add h_θi
            have h_bar1 : MeasurableSet {ω | ∀ q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r,
                siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                  siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                    Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} := by
              have hset_eq : {ω | ∀ q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r,
                  siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                    siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                      Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} =
                  ⋂ q : ℕ, {ω | q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r}ᶜ ∪
                    {ω | siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                      siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                        Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} := by
                ext ω
                simp [or_iff_not_imp_left]
              rw [hset_eq]
              refine MeasurableSet.iInter fun q ↦ ?_
              refine (measurableSet_lt measurable_const hi_meas).compl.union ?_
              exact measurableSet_lt (((hsft_x q).add (hΔ x q)).add (hθ x q)) h_rhs1
            have h_bar2 : MeasurableSet {ω | ∀ q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r,
                siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                  siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                    Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                    θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} := by
              have hset_eq : {ω | ∀ q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r,
                  siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                    siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                      Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                      θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} =
                  ⋂ q : ℕ, {ω | q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r}ᶜ ∪
                    {ω | siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                      siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                        Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                        θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} := by
                ext ω
                simp [or_iff_not_imp_left]
              rw [hset_eq]
              refine MeasurableSet.iInter fun q ↦ ?_
              refine (measurableSet_lt measurable_const hi_meas).compl.union ?_
              exact measurableSet_lt (((hsft_x q).add (hΔ x q)).add (hθ x q)) h_rhs2
            have hreach_succ : MeasurableSet {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) r} := by
              have heq_set : {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) r} =
                  {ω | fireReaches (ξ ω) (θ ω) (Δ ω) x r} ∩
                    (({ω | θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) = 0} ∩
                      {ω | ∀ q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r,
                        siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                          siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                            Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} ∩
                      {ω | treeApp ω ≤
                        siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                          Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)}) ∪
                     ({ω | 0 < θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} ∩
                      {ω | ∀ q < siteFireCount (ξ ω) (θ ω) (Δ ω) x r,
                        siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q <
                          siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                            Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                            θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)} ∩
                      {ω | treeApp ω <
                        siteFireTime (ξ ω) (θ ω) (Δ ω) x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                          Δ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) +
                          θ ω x (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)})) := by
                ext ω
                simp only [Set.mem_ofPred_eq, mem_inter_iff, Set.mem_union]
                have hs := fireReaches_succ_iff (ξ ω) (θ ω) (Δ ω) x r
                dsimp only at hs
                rw [← htree_eq ω] at hs
                rw [hs]
                simp only [and_assoc]
              rw [heq_set]
              refine (hreach_x r).inter (((measurableSet_eq_fun h_θi measurable_const).inter
                h_bar1 |>.inter (measurableSet_le htree_meas h_rhs1)).union
                ((measurableSet_lt measurable_const h_θi).inter h_bar2 |>.inter
                  (measurableSet_lt htree_meas h_rhs2)))
            have harr_succ : Measurable fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) r := by
              have h_eff : Measurable fun ω ↦ effectiveSpreadStart (ξ ω) (θ ω) (Δ ω) x
                  (siteFireCount (ξ ω) (θ ω) (Δ ω) x r) := by
                have heff_meas : ∀ i, Measurable fun ω ↦
                    effectiveSpreadStart (ξ ω) (θ ω) (Δ ω) x i := by
                  intro i
                  induction i with
                  | zero =>
                    have heq0 : (fun ω ↦ effectiveSpreadStart (ξ ω) (θ ω) (Δ ω) x 0) =
                        fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x 0 + Δ ω x 0 := by
                      ext ω; exact effectiveSpreadStart_zero (ξ ω) (θ ω) (Δ ω) x
                    rw [heq0]
                    exact (hsft_x 0).add (hΔ x 0)
                  | succ i _ =>
                    have hmax_meas : ∀ (k : ℕ), Measurable fun ω ↦
                        ((Finset.range (k + 1)).image fun q ↦
                          siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q).max'
                          (Finset.Nonempty.image Finset.nonempty_range_add_one _) := by
                      intro k
                      induction k with
                      | zero =>
                        have h0 : (fun ω ↦ ((Finset.range 1).image fun q ↦
                            siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q).max'
                            (Finset.Nonempty.image Finset.nonempty_range_add_one _)) =
                            fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x 0 + Δ ω x 0 + θ ω x 0 := by
                          ext ω; simp
                        rw [h0]; exact ((hsft_x 0).add (hΔ x 0)).add (hθ x 0)
                      | succ m ihm =>
                        have hm1 : (fun ω ↦ ((Finset.range (m + 2)).image fun q ↦
                            siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q).max'
                            (Finset.Nonempty.image Finset.nonempty_range_add_one _)) =
                            fun ω ↦ max
                              (siteFireTime (ξ ω) (θ ω) (Δ ω) x (m + 1) +
                                Δ ω x (m + 1) + θ ω x (m + 1))
                              (((Finset.range (m + 1)).image fun q ↦
                                siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q).max'
                                (Finset.Nonempty.image Finset.nonempty_range_add_one _)) := by
                          ext ω
                          simp only [Finset.range_add_one, Finset.image_insert]
                          exact Finset.max'_insert _ _ _
                        rw [hm1]
                        exact (((hsft_x (m + 1)).add (hΔ x (m + 1))).add (hθ x (m + 1))).max ihm
                    have heq_eff : (fun ω ↦ effectiveSpreadStart (ξ ω) (θ ω) (Δ ω) x (i + 1)) =
                        fun ω ↦ max (siteFireTime (ξ ω) (θ ω) (Δ ω) x (i + 1) + Δ ω x (i + 1))
                          (((Finset.range (i + 1)).image fun q ↦
                            siteFireTime (ξ ω) (θ ω) (Δ ω) x q + Δ ω x q + θ ω x q).max'
                            (Finset.Nonempty.image Finset.nonempty_range_add_one _)) := by
                      ext ω
                      simp only [effectiveSpreadStart_def]
                      exact Finset.max'_insert _ _ _
                    rw [heq_eff]
                    exact ((hsft_x (i + 1)).add (hΔ x (i + 1))).max (hmax_meas i)
                have h_eq : (fun ω ↦ effectiveSpreadStart (ξ ω) (θ ω) (Δ ω) x
                      (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)) =
                    fun ω ↦ ∑' i : ℕ, if siteFireCount (ξ ω) (θ ω) (Δ ω) x r = i then
                      effectiveSpreadStart (ξ ω) (θ ω) (Δ ω) x i else 0 := by
                  ext ω
                  rw [tsum_eq_single (siteFireCount (ξ ω) (θ ω) (Δ ω) x r)
                    (fun i hi ↦ ite_eq_right (Ne.symm hi)), ite_eq_left rfl]
                rw [h_eq]
                exact Measurable.tsum fun i ↦
                  Measurable.ite (measurableSet_eq_fun hi_meas measurable_const)
                    (heff_meas i) measurable_const
              have heq_arr : (fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) (x + 1) r) = fun ω ↦
                  if fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) r then
                    max (treeApp ω) (effectiveSpreadStart (ξ ω) (θ ω) (Δ ω) x
                      (siteFireCount (ξ ω) (θ ω) (Δ ω) x r))
                  else 0 := by
                ext ω
                by_cases hr1 : fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) r
                · simp [hr1, fireArrivalTime_succ_of_fireReaches hr1, htree_eq ω]
                · simp [hr1, fireArrivalTime_eq_zero_of_not_fireReaches hr1]
              rw [heq_arr]
              exact Measurable.ite hreach_succ (htree_meas.max h_eff) measurable_const
            exact ⟨hreach_succ, harr_succ⟩
        exact ⟨fun r hr ↦ (hr_le r (Nat.lt_succ_iff.mp hr)).1,
          fun r hr ↦ (hr_le r (Nat.lt_succ_iff.mp hr)).2⟩
    exact ⟨fun k ↦ (hstep (k + 1)).1 k (Nat.lt_succ_self k),
      fun k ↦ (hstep (k + 1)).2 k (Nat.lt_succ_self k)⟩

/-- Measurability of `originFireTime (ξ ·) (θ ·) k` on an arbitrary measurable space `Ω`. -/
theorem measurable_originFireTime {Ω : Type*} [MeasurableSpace Ω] {ξ θ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i) (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i) (k : ℕ) :
    Measurable fun ω ↦ originFireTime (ξ ω) (θ ω) k :=
  measurable_originFireTime_aux hξ hθ k

/-- Measurability of the event `{ω | fireReaches (ξ ω) (θ ω) (Δ ω) x k}`. -/
theorem measurableSet_fireReaches {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (x k : ℕ) :
    MeasurableSet {ω | fireReaches (ξ ω) (θ ω) (Δ ω) x k} :=
  (measurable_siteStream_aux hξ hθ hΔ x).1 k

/-- Measurability of `ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) x k`. -/
theorem measurable_fireArrivalTime {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (x k : ℕ) :
    Measurable fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) x k :=
  (measurable_siteStream_aux hξ hθ hΔ x).2 k

/-- Measurability of `ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x k`. -/
theorem measurable_siteFireCount {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (x k : ℕ) :
    Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x k :=
  measurable_siteFireCount_of_lt k fun r _ ↦ measurableSet_fireReaches hξ hθ hΔ x r

/-- Measurability of `ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x i`. -/
theorem measurable_siteFireTime {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (x i : ℕ) :
    Measurable fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x i :=
  measurable_siteFireTime_prefix (measurableSet_fireReaches hξ hθ hΔ x)
    (measurable_fireArrivalTime hξ hθ hΔ x) i

/-- Measurability of `ω ↦ treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x j`. -/
theorem measurable_treeAppearanceTime {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (x j : ℕ) :
    Measurable fun ω ↦ treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x j := by
  cases j with
  | zero =>
    have heq : (fun ω ↦ treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x 0) = fun ω ↦ ξ ω x 0 := by
      ext ω; exact treeAppearanceTime_zero (ξ ω) (θ ω) (Δ ω) x
    rw [heq]; exact hξ x 0
  | succ j =>
    have heq : (fun ω ↦ treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x (j + 1)) =
        fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) x j + θ ω x j + ξ ω x (j + 1) := by
      ext ω; exact treeAppearanceTime_succ (ξ ω) (θ ω) (Δ ω) x j
    rw [heq]
    exact ((measurable_siteFireTime hξ hθ hΔ x j).add (hθ x j)).add (hξ x (j + 1))

/-- Measurability of `ω ↦ siteOccupancy (ξ ω) (θ ω) (Δ ω) x t`. -/
theorem measurable_siteOccupancy {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (x : ℕ) (t : ℝ) :
    Measurable fun ω ↦ siteOccupancy (ξ ω) (θ ω) (Δ ω) x t := by
  classical
  have hset : MeasurableSet {ω | ∃ j : ℕ,
      (∀ i < j, ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
        fireReaches (ξ ω) (θ ω) (Δ ω) x k) ∧
      treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x j ≤ t ∧
      ((∀ k : ℕ, ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x k = j ∧
        fireReaches (ξ ω) (θ ω) (Δ ω) x k)) ∨
        t < siteFireTime (ξ ω) (θ ω) (Δ ω) x j)} := by
    have hset_eq : {ω | ∃ j : ℕ,
        (∀ i < j, ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) x k) ∧
        treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x j ≤ t ∧
        ((∀ k : ℕ, ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x k = j ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) x k)) ∨
          t < siteFireTime (ξ ω) (θ ω) (Δ ω) x j)} =
        ⋃ j : ℕ, {ω |
          (∀ i < j, ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k) ∧
          treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x j ≤ t ∧
          ((∀ k : ℕ, ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x k = j ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k)) ∨
            t < siteFireTime (ξ ω) (θ ω) (Δ ω) x j)} := by
      ext ω; simp
    rw [hset_eq]
    refine MeasurableSet.iUnion fun j : ℕ ↦ ?_
    have hprev : MeasurableSet
        {ω | ∀ i < j, ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) x k} := by
      have h_eq : {ω | ∀ i < j, ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k} =
          ⋂ i : ℕ, {ω | i < j → ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k} := by
        ext ω; simp
      rw [h_eq]
      refine MeasurableSet.iInter fun i : ℕ ↦ ?_
      by_cases hi : i < j
      · have heq_set : {ω | i < j → ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k} =
            ⋃ k : ℕ, {ω | siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i} ∩
              {ω | fireReaches (ξ ω) (θ ω) (Δ ω) x k} := by
          ext ω; simp [hi]
        rw [heq_set]
        refine MeasurableSet.iUnion fun k : ℕ ↦ ?_
        exact (measurableSet_eq_fun (measurable_siteFireCount hξ hθ hΔ x k) measurable_const).inter
          (measurableSet_fireReaches hξ hθ hΔ x k)
      · have huniv : {ω | i < j → ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k} = Set.univ := by
          ext ω; simp [hi]
        rw [huniv]; exact MeasurableSet.univ
    have hτ : MeasurableSet {ω | treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x j ≤ t} :=
      measurableSet_le (measurable_treeAppearanceTime hξ hθ hΔ x j) measurable_const
    have hnot : MeasurableSet
        {ω | ∀ k : ℕ, ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x k = j ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) x k)} := by
      have h_eq : {ω | ∀ k : ℕ, ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x k = j ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k)} =
          ⋂ k : ℕ, {ω | ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x k = j ∧
            fireReaches (ξ ω) (θ ω) (Δ ω) x k)} := by
        ext ω; simp
      rw [h_eq]
      refine MeasurableSet.iInter fun k : ℕ ↦ ?_
      have hcntk : Measurable fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) x k :=
        measurable_siteFireCount hξ hθ hΔ x k
      exact ((measurableSet_eq_fun hcntk measurable_const).inter
        (measurableSet_fireReaches hξ hθ hΔ x k)).compl
    have hlt : MeasurableSet {ω | t < siteFireTime (ξ ω) (θ ω) (Δ ω) x j} :=
      measurableSet_lt measurable_const (measurable_siteFireTime hξ hθ hΔ x j)
    exact hprev.inter (hτ.inter (hnot.union hlt))
  have heq : (fun ω ↦ siteOccupancy (ξ ω) (θ ω) (Δ ω) x t) =
      fun ω ↦ if (∃ j : ℕ,
        (∀ i < j, ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) x k) ∧
        treeAppearanceTime (ξ ω) (θ ω) (Δ ω) x j ≤ t ∧
        ((∀ k : ℕ, ¬ (siteFireCount (ξ ω) (θ ω) (Δ ω) x k = j ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) x k)) ∨
          t < siteFireTime (ξ ω) (θ ω) (Δ ω) x j)) then (1 : ℝ) else 0 := by
    ext ω; exact siteOccupancy_def (ξ ω) (θ ω) (Δ ω) x t
  rw [heq]; exact Measurable.ite hset measurable_const measurable_const

/-- Measurability of `ω ↦ fireReach (ξ ω) (θ ω) (Δ ω) k` into `ℕ∞`. -/
theorem measurable_fireReach {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (k : ℕ) :
    Measurable fun ω ↦ fireReach (ξ ω) (θ ω) (Δ ω) k := by
  refine measurable_to_countable' fun m ↦ ?_
  rcases eq_or_ne m ⊤ with rfl | hne
  · have hpre : (fun ω ↦ fireReach (ξ ω) (θ ω) (Δ ω) k) ⁻¹' {⊤} =
        ⋂ x : ℕ, {ω | fireReaches (ξ ω) (θ ω) (Δ ω) x k} := by
      ext ω; simp [fireReach_eq_top_iff]
    rw [hpre]; exact MeasurableSet.iInter fun x ↦ measurableSet_fireReaches hξ hθ hΔ x k
  · obtain ⟨N, rfl⟩ := ENat.ne_top_iff_exists.mp hne
    have hpre : (fun ω ↦ fireReach (ξ ω) (θ ω) (Δ ω) k) ⁻¹' {(N : ℕ∞)} =
        {ω | fireReaches (ξ ω) (θ ω) (Δ ω) N k} ∩
          {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (N + 1) k}ᶜ := by
      ext ω; simp [fireReach_eq_coe_iff]
    rw [hpre]
    exact (measurableSet_fireReaches hξ hθ hΔ N k).inter
      (measurableSet_fireReaches hξ hθ hΔ (N + 1) k).compl

/-- Measurability of `ω ↦ firstInfFire (ξ ω) (θ ω) (Δ ω)` into `ℕ∞`. -/
theorem measurable_firstInfFire {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) :
    Measurable fun ω ↦ firstInfFire (ξ ω) (θ ω) (Δ ω) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hreach := measurable_fireReach hξ hθ hΔ
  rcases eq_or_ne m ⊤ with rfl | hne
  · have hpre : (fun ω ↦ firstInfFire (ξ ω) (θ ω) (Δ ω)) ⁻¹' {⊤} =
        ⋂ k : ℕ, {ω | fireReach (ξ ω) (θ ω) (Δ ω) k = ⊤}ᶜ := by
      ext ω; simp [firstInfFire_eq_top_iff]
    rw [hpre]
    exact MeasurableSet.iInter fun k ↦ (measurableSet_eq_fun (hreach k) measurable_const).compl
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hne
    have hpre : (fun ω ↦ firstInfFire (ξ ω) (θ ω) (Δ ω)) ⁻¹' {(k : ℕ∞)} =
        {ω | fireReach (ξ ω) (θ ω) (Δ ω) k = ⊤} ∩
          ⋂ r : ℕ, {ω | r < k → fireReach (ξ ω) (θ ω) (Δ ω) r ≠ ⊤} := by
      ext ω; simp [firstInfFire_eq_coe_iff]
    rw [hpre]
    refine (measurableSet_eq_fun (hreach k) measurable_const).inter
      (MeasurableSet.iInter fun r ↦ ?_)
    by_cases hr : r < k
    · have hne_set : {ω | r < k → fireReach (ξ ω) (θ ω) (Δ ω) r ≠ ⊤} =
          {ω | fireReach (ξ ω) (θ ω) (Δ ω) r = ⊤}ᶜ := by ext ω; simp [hr]
      rw [hne_set]; exact (measurableSet_eq_fun (hreach r) measurable_const).compl
    · have huniv : {ω | r < k → fireReach (ξ ω) (θ ω) (Δ ω) r ≠ ⊤} = Set.univ := by
        ext ω; simp [hr]
      rw [huniv]; exact MeasurableSet.univ

end LocalityAndMeasurability

end Papers.arxiv_2411_13419


