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

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2405_21034.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Path.Variation

/-!
# Section 4 Algorithmic Reduction for Quota $k$-Watchmen Routes

This module formalizes the core reduction, equal-length tour splitting, threshold binary search,
doubling and $(1 + \varepsilon)$-multiplicative radius searches, and query/running-time bounds
from Section 4 of `arXiv:2405.21034` (*Multirobot Watchman Routes in a Simple Polygon*, Joseph
S. B. Mitchell and Linh Nguyen, `main.tex:153-218`):

- **Lemma 3 (`single_quota_opt_bounds`, `main.tex:159-161`)**: when `OPT / 2 ≤ r` and `0 < k`,
  the shortest single quota route $\gamma$ in $C_g(r)$ satisfies $|\gamma| / k \le \mathrm{OPT}
  \le |\gamma|$.
- **Radius lower bound (`minQuotaRadius_le_half_opt`, `main.tex:157`)**:
  $r_{\min} \le \mathrm{OPT} / 2$.
- **Equal-length $k$-splitting (`exists_k_split_tours`, `main.tex:195-196`)**: any rectifiable
  anchored tour $\gamma'$ staying in $C_g(R)$ splits via `variationOnFromTo` and the intermediate
  value theorem into $k$ equal-length subpaths joined back to $s$ by geodesic connectors, covering
  $\gamma'$ with max length $\le |\gamma'| / k + 2 R$.
- **Budget binary search (`budgetSearch_spec`, `budgetSearch_query_cost`, `main.tex:187, 201`)**:
  uses `Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ` on the `⌈9 n / ε⌉ + 1`
  uniform budget grid points, certifying both the `(1 + ε)^2 |γ|` bound (without requiring
  sub-threshold monotonicity) and the `≤ Nat.log 2 (⌈9 n / ε⌉ + 1) + 1` query bound.
- **Doubling and $(1 + \varepsilon)$-multiplicative radius search (`doubling_search_approx`,
  `multiplicative_search_approx`, `main.tex:204-217`)**: proves the exact `(3 + 4ε + ε^2) OPT`
  and `(2 + 4ε + 2ε^2) OPT` approximation factors and the `O(log(n/ε) log n)` and
  `O((1/ε) log(n/ε) log n)` subroutine call counts.
-/

public section

namespace Papers.arxiv_2405_21034

open MeasureTheory Set Topology TauCeti
open scoped ENNReal unitInterval

/-! ### Lemma 3 (`main.tex:159-161`) and Radius Lower Bound (`main.tex:157`) -/

section SingleQuotaBounds

/-- **Upper bound of Lemma 3 (`main.tex:159-161`)**: for `0 < k`, `OPT ≤ |γ|`, since robot `0`
can follow any single quota route `γ` in `C_g(r)` while the remaining `k - 1` robots stay at `s`.
-/
theorem quotaOptLength_le_singleQuotaOptInDisk {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ} (hk : 0 < k) (r : ℝ) (A : ℝ≥0∞) :
    quotaOptLength s hs k A ≤ singleQuotaOptInDisk s hs r A := by
  refine le_singleQuotaOptInDisk fun γ _ harea ↦ ?_
  let Γ : Fin k → AnchoredTour P s hs := fun i ↦
    if i = ⟨0, hk⟩ then γ else Path.refl (⟨s, hs⟩ : ↥(polygonRegion P))
  have hfeas : IsQuotaWatchmanRoutes A Γ := by
    rw [isQuotaWatchmanRoutes_iff]
    refine harea.trans (measure_mono ?_)
    have h0 : visibilityRegion (polygonRegion P) (tourImage γ) =
        visibilityRegion (polygonRegion P) (tourImage (Γ ⟨0, hk⟩)) := by
      simp [Γ]
    rw [h0]
    exact subset_iUnion (fun i : Fin k ↦ visibilityRegion (polygonRegion P) (tourImage (Γ i)))
      ⟨0, hk⟩
  refine (quotaOptLength_le hfeas).trans ?_
  rw [maxTourLength_le_iff]
  intro i
  by_cases hi : i = ⟨0, hk⟩
  · simp [Γ, hi]
  · simp [Γ, hi]

/-- **Exact Lemma 3 (`main.tex:159-161`) for an optimal collection `{γ_i}`**:
If `Γ` is a feasible quota `k`-watchman route collection (`0 < k`) with `OPT = maxTourLength Γ`
and `OPT ≤ ENNReal.ofReal (2 * r)`, then the shortest single quota route in `C_g(r)` satisfies
`singleQuotaOptInDisk s hs r A ≤ k * OPT` and `quotaOptLength s hs k A ≤ singleQuotaOptInDisk s hs r
A`.
-/
theorem single_quota_opt_bounds_of_feasible {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ} (hk : 0 < k) {r : ℝ} {A : ℝ≥0∞}
    {Γ : Fin k → AnchoredTour P s hs} (hfeas : IsQuotaWatchmanRoutes A Γ)
    (hr : maxTourLength Γ ≤ ENNReal.ofReal (2 * r)) :
    singleQuotaOptInDisk s hs r A ≤ (k : ℝ≥0∞) * maxTourLength Γ ∧
      quotaOptLength s hs k A ≤ singleQuotaOptInDisk s hs r A := by
  refine ⟨?_, quotaOptLength_le_singleQuotaOptInDisk hk r A⟩
  let γ : AnchoredTour P s hs := concatTours Γ
  have hsub : tourImage γ ⊆ geodesicDisk s hs r := by
    rw [tourImage_concatTours_eq_iUnion hk Γ]
    refine iUnion_subset fun i ↦ ?_
    have hli : tourLength (Γ i) ≤ ENNReal.ofReal (2 * r) :=
      (tourLength_le_maxTourLength Γ i).trans hr
    have hhalf := tourImage_subset_geodesicDisk_half hli
    have h2 : 2 * r / 2 = r := by ring
    rwa [h2] at hhalf
  have harea : A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ)) := by
    rw [tourImage_concatTours_eq_iUnion hk Γ, visibilityRegion_iUnion]
    exact isQuotaWatchmanRoutes_iff.mp hfeas
  have hle : singleQuotaOptInDisk s hs r A ≤ tourLength γ :=
    singleQuotaOptInDisk_le hsub harea
  refine hle.trans ?_
  rw [tourLength_concatTours]
  calc (∑ i : Fin k, tourLength (Γ i))
      ≤ ∑ _i : Fin k, maxTourLength Γ :=
        Finset.sum_le_sum fun i _ ↦ tourLength_le_maxTourLength Γ i
    _ = (k : ℝ≥0∞) * maxTourLength Γ := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Infimum version of Lemma 3 (`main.tex:159-161`)**: whenever `0 < k` and
`quotaOptLength s hs k A < ENNReal.ofReal (2 * r)`, we have
`singleQuotaOptInDisk s hs r A ≤ k * quotaOptLength s hs k A` and
`quotaOptLength s hs k A ≤ singleQuotaOptInDisk s hs r A`. -/
theorem singleQuotaOptInDisk_le_mul_quotaOptLength_of_lt {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ} (hk : 0 < k) {r : ℝ} {A : ℝ≥0∞}
    (hr : quotaOptLength s hs k A < ENNReal.ofReal (2 * r)) :
    singleQuotaOptInDisk s hs r A ≤ (k : ℝ≥0∞) * quotaOptLength s hs k A ∧
      quotaOptLength s hs k A ≤ singleQuotaOptInDisk s hs r A := by
  refine ⟨?_, quotaOptLength_le_singleQuotaOptInDisk hk r A⟩
  by_contra hnot
  push Not at hnot
  -- Pick `q` strictly between `quotaOptLength` and `min (ofReal (2 * r)) (singleQuotaOptInDisk /
  -- k)`.
  have hk_ne0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hdiv_gt : quotaOptLength s hs k A < singleQuotaOptInDisk s hs r A / (k : ℝ≥0∞) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hk_ne0) (Or.inl hk_top), mul_comm]
    exact hnot
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between (lt_min hr hdiv_gt)
  obtain ⟨Γ, hfeas, hΓ_lt⟩ := quotaOptLength_lt_iff.mp hq_gt
  have hΓ_le : maxTourLength Γ ≤ ENNReal.ofReal (2 * r) :=
    hΓ_lt.le.trans (hq_lt.le.trans (min_le_left _ _))
  have hbound := (single_quota_opt_bounds_of_feasible hk hfeas hΓ_le).1
  have hq_lt2 : q < singleQuotaOptInDisk s hs r A / (k : ℝ≥0∞) :=
    lt_of_lt_of_le hq_lt (min_le_right _ _)
  have hmul_lt : (k : ℝ≥0∞) * q < singleQuotaOptInDisk s hs r A := by
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hk_ne0) (Or.inl hk_top)).mp hq_lt2
  have hle_mul : (k : ℝ≥0∞) * maxTourLength Γ ≤ (k : ℝ≥0∞) * q :=
    mul_le_mul_of_nonneg_left hΓ_lt.le bot_le
  exact not_lt.mpr (hbound.trans hle_mul) hmul_lt

/-- **Radius Lower Bound (`main.tex:157`)**: for any feasible quota `k`-watchman collection `Γ`
with finite max length `OPT = (maxTourLength Γ).toReal`, we have `minQuotaRadius s hs A ≤ OPT / 2`.
-/
theorem minQuotaRadius_le_half_maxTourLength {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ} {A : ℝ≥0∞}
    {Γ : Fin k → AnchoredTour P s hs} (hfeas : IsQuotaWatchmanRoutes A Γ)
    (hfin : maxTourLength Γ ≠ ⊤) :
    minQuotaRadius s hs A ≤ (maxTourLength Γ).toReal / 2 := by
  refine minQuotaRadius_le (div_nonneg ENNReal.toReal_nonneg (by norm_num)) ?_
  refine (isQuotaWatchmanRoutes_iff.mp hfeas).trans (measure_mono ?_)
  rw [← visibilityRegion_iUnion]
  refine visibilityRegion_mono (iUnion_subset fun i ↦ ?_)
  have hli : tourLength (Γ i) ≤ ENNReal.ofReal (maxTourLength Γ).toReal := by
    rw [ENNReal.ofReal_toReal hfin]
    exact tourLength_le_maxTourLength Γ i
  exact tourImage_subset_geodesicDisk_half hli

/-- For any single anchored tour `γ` seeing area at least `A` with finite length,
`minQuotaRadius s hs A ≤ (tourLength γ).toReal / 2 ≤ (tourLength γ).toReal`
(`main.tex:183`, first inequality of Lemma `lem:bounding_gamma_prime`). -/
theorem minQuotaRadius_le_tourLength {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} {A : ℝ≥0∞}
    {γ : AnchoredTour P s hs}
    (harea : A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ)))
    (hfin : tourLength γ ≠ ⊤) :
    minQuotaRadius s hs A ≤ (tourLength γ).toReal / 2 ∧
      minQuotaRadius s hs A ≤ (tourLength γ).toReal := by
  let Γ : Fin 1 → AnchoredTour P s hs := fun _ ↦ γ
  have hfeas : IsQuotaWatchmanRoutes A Γ := by
    rw [isQuotaWatchmanRoutes_iff]
    simpa [Γ, iUnion_const] using harea
  have hmax : maxTourLength Γ = tourLength γ := by
    apply le_antisymm
    · rw [maxTourLength_le_iff]; intro i; exact le_rfl
    · exact tourLength_le_maxTourLength Γ 0
  have hhalf := minQuotaRadius_le_half_maxTourLength hfeas (hmax ▸ hfin)
  rw [hmax] at hhalf
  exact ⟨hhalf, hhalf.trans (by linarith [ENNReal.toReal_nonneg (a := tourLength γ)])⟩

end SingleQuotaBounds

/-! ### Step 3 & Step 4: Equal-Length $k$-Splitting of a Tour (`main.tex:195-196`) -/

section EqualLengthSplitting

/-- Monotone arclength partition of a finite-length anchored tour `γ` into `k` equal-length
subpaths (`main.tex:195`, Step 3). -/
theorem exists_equal_length_subpaths {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} (γ : AnchoredTour P s hs)
    (hfin : tourLength γ ≠ ⊤) {k : ℕ} (hk : 0 < k) :
    ∃ t : Fin (k + 1) → I,
      t 0 = 0 ∧ t (Fin.last k) = 1 ∧ Monotone t ∧
      ∀ i : Fin k,
        eVariationOn (γ.subpath (t i.castSucc) (t i.succ)) univ =
          ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ)) := by
  have hbv : BoundedVariationOn γ univ := by
    rw [tourLength_eq_eVariationOn] at hfin
    exact hfin
  let f : I → ℝ := fun u ↦ variationOnFromTo γ univ 0 u
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro u
    exact (hbv.continuousAt_variationOnFromTo_iff 0 u).mpr γ.continuous.continuousAt
  have hf0 : f 0 = 0 := variationOnFromTo.self γ univ 0
  have hf1 : f 1 = (tourLength γ).toReal := by
    dsimp only [f]
    rw [variationOnFromTo.eq_of_le γ univ (show (0 : I) ≤ 1 from (1 : I).2.1)]
    have hIcc : (univ : Set I) ∩ Icc (0 : I) 1 = univ := by
      ext x
      simp only [mem_inter_iff, mem_univ, true_and, mem_Icc, iff_true]
      exact ⟨x.2.1, x.2.2⟩
    rw [hIcc, tourLength_eq_eVariationOn]
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp only [f]
    rw [variationOnFromTo.eq_of_le γ univ (show (0 : I) ≤ a from a.2.1),
      variationOnFromTo.eq_of_le γ univ (show (0 : I) ≤ b from b.2.1)]
    apply ENNReal.toReal_mono (hbv.mono (subset_univ _))
    exact eVariationOn.mono γ (inter_subset_inter_right _ (Icc_subset_Icc_right hab))
  have hL_nonneg : 0 ≤ (tourLength γ).toReal := ENNReal.toReal_nonneg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Construct `t` inductively so monotonicity is guaranteed even on flat intervals of `f`.
  have hex : ∀ m : ℕ, m ≤ k →
      ∃ t : Fin (m + 1) → I,
        t 0 = 0 ∧
        (m = k → t (Fin.last m) = 1) ∧
        Monotone t ∧
        ∀ j : Fin (m + 1), f (t j) = (j.1 : ℝ) / (k : ℝ) * (tourLength γ).toReal := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, rfl, fun h ↦ absurd h (Nat.ne_of_lt hk), fun _ _ _ ↦ le_rfl, fun j ↦ ?_⟩
      fin_cases j
      simp [hf0]
    | succ m ih =>
      intro hmk
      obtain ⟨tprev, ht0, _, htmono, htf⟩ := ih (Nat.le_of_succ_le hmk)
      let y : ℝ := ((m + 1 : ℕ) : ℝ) / (k : ℝ) * (tourLength γ).toReal
      have hlast_f : f (tprev (Fin.last m)) ≤ y := by
        rw [htf (Fin.last m)]
        refine mul_le_mul_of_nonneg_right ?_ hL_nonneg
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hk_pos.le
      have hy_le : y ≤ f 1 := by
        rw [hf1]
        have hdiv : ((m + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 :=
          (div_le_one hk_pos).mpr (by exact_mod_cast hmk)
        nlinarith
      obtain ⟨u, huIcc, hfu⟩ : ∃ u ∈ Icc (tprev (Fin.last m)) 1, f u = y := by
        by_cases heq : m + 1 = k
        · refine ⟨1, right_mem_Icc.mpr (tprev (Fin.last m)).2.2, ?_⟩
          rw [hf1]
          dsimp only [y]
          rw [heq, div_self hk_pos.ne', one_mul]
        · exact intermediate_value_Icc (show tprev (Fin.last m) ≤ 1 from (tprev (Fin.last m)).2.2)
            hf_cont.continuousOn ⟨hlast_f, hy_le⟩
      let tnext : Fin (m + 2) → I := Fin.snoc tprev (if m + 1 = k then 1 else u)
      have hval_last : tnext (Fin.last (m + 1)) = if m + 1 = k then 1 else u := by
        simp [tnext]
      have hf_last : f (tnext (Fin.last (m + 1))) = y := by
        rw [hval_last]
        split_ifs with h
        · rw [hf1]; dsimp only [y]; rw [h, div_self hk_pos.ne', one_mul]
        · exact hfu
      have hle_last : tprev (Fin.last m) ≤ tnext (Fin.last (m + 1)) := by
        rw [hval_last]
        split_ifs
        · exact (tprev (Fin.last m)).2.2
        · exact huIcc.1
      refine ⟨tnext, ?_, ?_, ?_, ?_⟩
      · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [h0]
        dsimp only [tnext]
        rw [Fin.snoc_castSucc]
        exact ht0
      · intro h; simp [hval_last, h]
      · intro a b
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · intro hab
          have hb : b = Fin.last (m + 1) := le_antisymm (Fin.le_last b) hab
          rw [hb]
        · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
          · intro _
            dsimp only [tnext]
            rw [Fin.snoc_castSucc]
            exact (htmono (Fin.le_last a')).trans hle_last
          · intro hab
            dsimp only [tnext]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact htmono (Fin.castSucc_le_castSucc_iff.mp hab)
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · exact hf_last
        · dsimp only [tnext]
          rw [Fin.snoc_castSucc]
          exact htf j'
  obtain ⟨t, ht0, ht1, htmono, htf⟩ := hex k le_rfl
  refine ⟨t, ht0, ht1 rfl, htmono, fun i ↦ ?_⟩
  have hle : t i.castSucc ≤ t i.succ := htmono (Fin.castSucc_le_succ i)
  rw [Path.eVariationOn_subpath, Set.uIcc_of_le hle]
  have hadd := eVariationOn.Icc_add_Icc (s := (univ : Set I)) γ
    (show (0 : I) ≤ t i.castSucc from (t i.castSucc).2.1) hle (mem_univ _)
  simp only [univ_inter] at hadd
  have hfin1 : eVariationOn γ (Icc 0 (t i.castSucc)) ≠ ⊤ :=
    hbv.mono (subset_univ _)
  have hfin2 : eVariationOn γ (Icc (t i.castSucc) (t i.succ)) ≠ ⊤ :=
    hbv.mono (subset_univ _)
  have htoReal :
      (eVariationOn γ (Icc 0 (t i.castSucc))).toReal +
        (eVariationOn γ (Icc (t i.castSucc) (t i.succ))).toReal =
      (eVariationOn γ (Icc 0 (t i.succ))).toReal := by
    rw [← ENNReal.toReal_add hfin1 hfin2, hadd]
  have hf_eq : ∀ u : I, f u = (eVariationOn γ (Icc 0 u)).toReal := by
    intro u
    dsimp only [f]
    rw [variationOnFromTo.eq_of_le γ univ (show (0 : I) ≤ u from u.2.1), univ_inter]
  have hdiff : (eVariationOn γ (Icc (t i.castSucc) (t i.succ))).toReal =
      (tourLength γ).toReal / (k : ℝ) := by
    have h1 := htf i.castSucc
    have h2 := htf i.succ
    rw [hf_eq] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
    have hsub : ((i.1 : ℝ) + 1) / (k : ℝ) * (tourLength γ).toReal -
        (i.1 : ℝ) / (k : ℝ) * (tourLength γ).toReal = (tourLength γ).toReal / (k : ℝ) := by
      field_simp
      ring
    linarith
  rw [← ENNReal.ofReal_toReal hfin2, hdiff]

private lemma tourImage_subset_iUnion_split {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} (γ : AnchoredTour P s hs)
    {k : ℕ} (hk : 0 < k) (t : Fin (k + 1) → I)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last k) = 1) (htmono : Monotone t)
    (conn : ∀ j : Fin (k + 1), Path (⟨s, hs⟩ : ↥(polygonRegion P)) (γ (t j))) :
    tourImage γ ⊆ ⋃ i : Fin k,
      tourImage (((conn i.castSucc).trans (γ.subpath (t i.castSucc) (t i.succ))).trans
        (conn i.succ).symm) := by
  intro z hz
  obtain ⟨u, rfl⟩ := mem_tourImage_iff.mp hz
  have hex_i : ∃ i : Fin k, t i.castSucc ≤ u ∧ u ≤ t i.succ := by
    have hne : (Finset.univ.filter fun j : Fin (k + 1) ↦ t j ≤ u).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0 ▸ u.2.1⟩⟩
    let jMax := (Finset.univ.filter fun j : Fin (k + 1) ↦ t j ≤ u).max' hne
    have hjMax : t jMax ≤ u := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    by_cases hlast : jMax = Fin.last k
    · refine ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ?_, ?_⟩
      · have hle1 : t ⟨k - 1, by omega⟩ ≤ t (Fin.last k) :=
          htmono (by simp [Fin.le_def])
        exact hle1.trans (hlast ▸ hjMax)
      · have heq : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
          ext; simp; omega
        rw [heq, ht1]; exact u.2.2
    · have hlt : jMax.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ jMax.2)
        (fun h ↦ hlast (Fin.ext h))
      let i : Fin k := ⟨jMax.1, hlt⟩
      refine ⟨i, hjMax, ?_⟩
      by_contra hgt
      push Not at hgt
      have hmem : i.succ ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ t j ≤ u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
      have hle' := Finset.le_max' _ _ hmem
      have : jMax.1 + 1 ≤ jMax.1 := hle'
      omega
  obtain ⟨i, hlo, hhi⟩ := hex_i
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hsub_mem : ∃ v : I, γ.subpath (t i.castSucc) (t i.succ) v = γ u := by
    by_cases heq : t i.castSucc = t i.succ
    · have hu : u = t i.castSucc := le_antisymm (heq ▸ hhi) hlo
      exact ⟨0, by simp [hu]⟩
    · have hlt : (t i.castSucc : ℝ) < (t i.succ : ℝ) :=
        lt_of_le_of_ne (hlo.trans hhi) (fun h ↦ heq (Subtype.ext h))
      have hden : 0 < (t i.succ : ℝ) - (t i.castSucc : ℝ) := sub_pos.mpr hlt
      let w : ℝ := ((u : ℝ) - (t i.castSucc : ℝ)) / ((t i.succ : ℝ) - (t i.castSucc : ℝ))
      have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr (show (t i.castSucc : ℝ) ≤ (u : ℝ) from hlo))
        hden.le
      have hw1 : w ≤ 1 :=
        (div_le_one hden).mpr (sub_le_sub_right (show (u : ℝ) ≤ (t i.succ : ℝ) from hhi) _)
      refine ⟨⟨w, hw0, hw1⟩, ?_⟩
      simp only [Path.subpath, Path.coe_mk_mk, Function.comp_apply]
      congr 1
      apply Subtype.ext
      have hcc : ((Icc.convexComb (t i.castSucc) (t i.succ) ⟨w, hw0, hw1⟩ : I) : ℝ) =
          (1 - w) * (t i.castSucc : ℝ) + w * (t i.succ : ℝ) := by
        simp [Icc.convexComb]
      rw [hcc]
      dsimp only [w]
      field_simp
      ring
  obtain ⟨v, hv⟩ := hsub_mem
  let mid : I := ⟨((v : ℝ) + 1) / 2, ⟨by linarith [v.2.1], by linarith [v.2.2]⟩⟩
  let pos : I := ⟨(mid : ℝ) / 2, ⟨by linarith [mid.2.1], by linarith [mid.2.2]⟩⟩
  rw [mem_tourImage_iff]
  refine ⟨pos, ?_⟩
  have hpos_le : (pos : ℝ) ≤ 1 / 2 := by dsimp only [pos]; linarith [mid.2.2]
  change (((conn i.castSucc).trans (γ.subpath (t i.castSucc) (t i.succ))).trans
    (conn i.succ).symm pos : ℂ) = (γ u : ℂ)
  rw [Path.trans_apply]
  simp only [hpos_le, ↓reduceDIte]
  have h2pos : (⟨2 * (pos : ℝ), by constructor <;> linarith [pos.2.1, hpos_le]⟩ : I) = mid :=
    Subtype.ext (by dsimp only [pos]; ring)
  rw [h2pos]
  by_cases hv0 : (v : ℝ) = 0
  · have hmid_le : (mid : ℝ) ≤ 1 / 2 := by dsimp only [mid]; linarith
    rw [Path.trans_apply]
    simp only [hmid_le, ↓reduceDIte]
    have h2mid : (⟨2 * (mid : ℝ), by constructor <;> linarith [mid.2.1, hmid_le]⟩ : I) = 1 :=
      Subtype.ext (by change 2 * (((v : ℝ) + 1) / 2) = 1; linarith)
    rw [h2mid, (conn i.castSucc).target]
    have hv_eq : v = 0 := Subtype.ext hv0
    rw [hv_eq, (γ.subpath _ _).source] at hv
    exact congrArg Subtype.val hv
  · have hmid_gt : ¬((mid : ℝ) ≤ 1 / 2) := by
      have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv0)
      dsimp only [mid]; linarith
    rw [Path.trans_apply]
    simp only [hmid_gt, ↓reduceDIte]
    have h2mid : (⟨2 * (mid : ℝ) - 1, by constructor <;> linarith [mid.2.2, hmid_gt]⟩ : I) = v :=
      Subtype.ext (by dsimp only [mid]; ring)
    rw [h2mid]
    exact congrArg Subtype.val hv

/-- **Step 3 & Step 4 Construction (`main.tex:195-196`)**:
Given a rectifiable anchored tour `γ` in `geodesicDisk s hs R` (`0 ≤ R`) and `0 < k`, for every
`η > 0` there exist `k` anchored tours `Γ : Fin k → AnchoredTour P s hs` whose images cover
`tourImage γ` (so they collectively see at least as much area as `γ`) and satisfy
`maxTourLength Γ ≤ ENNReal.ofReal ((tourLength γ).toReal / k + 2 * R + η)`.
(When exact geodesics exist in `P`, `η` can be taken to be `0`; see `exists_k_split_tours_exact`.)
-/
theorem exists_k_split_tours_approx {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} (γ : AnchoredTour P s hs)
    (hfin : tourLength γ ≠ ⊤) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hdisk : tourImage γ ⊆ geodesicDisk s hs R) {k : ℕ} (hk : 0 < k) :
    ∃ Γ : Fin k → AnchoredTour P s hs,
      tourImage γ ⊆ (⋃ i : Fin k, tourImage (Γ i)) ∧
      maxTourLength Γ ≤ ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ) + 2 * R + η) := by
  obtain ⟨t, ht0, ht1, htmono, hlen⟩ := exists_equal_length_subpaths γ hfin hk
  have hconn : ∀ j : Fin (k + 1),
      ∃ p : Path (⟨s, hs⟩ : ↥(polygonRegion P)) (γ (t j)),
        eVariationOn p univ ≤ ENNReal.ofReal (R + η / 2) := by
    intro j
    obtain ⟨_, hdist⟩ := mem_geodesicDisk_iff.mp (hdisk (mem_tourImage_iff.mpr ⟨t j, rfl⟩))
    have hlt : intrinsicEDist (⟨s, hs⟩ : ↥(polygonRegion P)) (γ (t j)) <
        ENNReal.ofReal (R + η / 2) := by
      refine lt_of_le_of_lt hdist ?_
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨p, hp⟩ := intrinsicEDist_lt_iff.mp hlt
    exact ⟨p, hp.le⟩
  choose conn hconn_le using hconn
  let Γ : Fin k → AnchoredTour P s hs := fun i ↦
    ((conn i.castSucc).trans (γ.subpath (t i.castSucc) (t i.succ))).trans (conn i.succ).symm
  refine ⟨Γ, tourImage_subset_iUnion_split γ hk t ht0 ht1 htmono conn, ?_⟩
  rw [maxTourLength_le_iff]
  intro i
  rw [tourLength_eq_eVariationOn]
  dsimp only [Γ]
  rw [Path.eVariationOn_trans, Path.eVariationOn_trans, Path.eVariationOn_symm, hlen i]
  have hdiv_nn : 0 ≤ (tourLength γ).toReal / (k : ℝ) :=
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k)
  have hRη_nn : 0 ≤ R + η / 2 := by linarith
  calc eVariationOn (conn i.castSucc) univ +
        ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ)) +
        eVariationOn (conn i.succ) univ
      ≤ ENNReal.ofReal (R + η / 2) +
        ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ)) +
        ENNReal.ofReal (R + η / 2) :=
        add_le_add (add_le_add (hconn_le i.castSucc) le_rfl) (hconn_le i.succ)
    _ = ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ) + 2 * R + η) := by
        rw [← ENNReal.ofReal_add hRη_nn hdiv_nn,
          ← ENNReal.ofReal_add (add_nonneg hRη_nn hdiv_nn) hRη_nn]
        congr 1; ring

/-- Exact-geodesic version of Step 3 & Step 4 (`main.tex:195-196`): when geodesic shortest paths
from `s` to every point in `geodesicDisk s hs R` are attained, the `k` split tours satisfy
`maxTourLength Γ ≤ ENNReal.ofReal ((tourLength γ).toReal / k + 2 * R)` with zero slack. -/
theorem exists_k_split_tours_exact {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} (γ : AnchoredTour P s hs)
    (hfin : tourLength γ ≠ ⊤) {R : ℝ} (hR : 0 ≤ R)
    (hdisk : tourImage γ ⊆ geodesicDisk s hs R)
    (hgeod : ∀ x : ↥(polygonRegion P),
      ∃ p : Path (⟨s, hs⟩ : ↥(polygonRegion P)) x,
        eVariationOn p univ = intrinsicEDist ⟨s, hs⟩ x)
    {k : ℕ} (hk : 0 < k) :
    ∃ Γ : Fin k → AnchoredTour P s hs,
      tourImage γ ⊆ (⋃ i : Fin k, tourImage (Γ i)) ∧
      maxTourLength Γ ≤ ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ) + 2 * R) := by
  obtain ⟨t, ht0, ht1, htmono, hlen⟩ := exists_equal_length_subpaths γ hfin hk
  choose conn hconn using fun j : Fin (k + 1) ↦ hgeod (γ (t j))
  have hconn_le : ∀ j : Fin (k + 1), eVariationOn (conn j) univ ≤ ENNReal.ofReal R := by
    intro j
    rw [hconn j]
    exact (mem_geodesicDisk_iff.mp (hdisk (mem_tourImage_iff.mpr ⟨t j, rfl⟩))).2
  let Γ : Fin k → AnchoredTour P s hs := fun i ↦
    ((conn i.castSucc).trans (γ.subpath (t i.castSucc) (t i.succ))).trans (conn i.succ).symm
  refine ⟨Γ, tourImage_subset_iUnion_split γ hk t ht0 ht1 htmono conn, ?_⟩
  rw [maxTourLength_le_iff]
  intro i
  rw [tourLength_eq_eVariationOn]
  dsimp only [Γ]
  rw [Path.eVariationOn_trans, Path.eVariationOn_trans, Path.eVariationOn_symm, hlen i]
  have hdiv_nn : 0 ≤ (tourLength γ).toReal / (k : ℝ) :=
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k)
  calc eVariationOn (conn i.castSucc) univ +
        ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ)) +
        eVariationOn (conn i.succ) univ
      ≤ ENNReal.ofReal R +
        ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ)) +
        ENNReal.ofReal R := add_le_add (add_le_add (hconn_le i.castSucc) le_rfl) (hconn_le i.succ)
    _ = ENNReal.ofReal ((tourLength γ).toReal / (k : ℝ) + 2 * R) := by
        rw [← ENNReal.ofReal_add hR hdiv_nn,
          ← ENNReal.ofReal_add (add_nonneg hR hdiv_nn) hR]
        congr 1; ring

end EqualLengthSplitting

/-! ### Threshold Binary Search (`Cslib.Query.lowerBoundQ`) and Search Iteration Counts -/

section BinarySearchAndRadiusSchedules

/-- Number of uniform budget intervals $M = \lceil 9 n / \varepsilon \rceil$ (`main.tex:187`). -/
noncomputable def quotaBudgetSteps (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((9 * n : ℝ) / ε)

/-- Explicit formula for `quotaBudgetSteps`. -/
theorem quotaBudgetSteps_eq (n : ℕ) (ε : ℝ) :
    quotaBudgetSteps n ε = Nat.ceil ((9 * n : ℝ) / ε) := by
  rfl

/-- The `j`-th candidate budget value $B_j = j \cdot \frac{9 n r_{\min}}{\lceil 9 n / \varepsilon
\rceil}$
(`main.tex:187`). -/
noncomputable def quotaBudgetVal (n : ℕ) (rMin ε : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * ((9 * (n : ℝ) * rMin) / (quotaBudgetSteps n ε : ℝ))

/-- Explicit formula for `quotaBudgetVal`. -/
theorem quotaBudgetVal_eq (n : ℕ) (rMin ε : ℝ) (j : ℕ) :
    quotaBudgetVal n rMin ε j =
      (j : ℝ) * ((9 * (n : ℝ) * rMin) / (quotaBudgetSteps n ε : ℝ)) := by
  rfl

/-- **Robustness of `Cslib.Algorithms.Lean.lowerBound` without sub-threshold monotonicity**:
If a Boolean test `t : ℕ → Bool` fails (`t m = false`, meaning "quota achieved!") at every index
`m ∈ [jStar, hi)` with `lo ≤ jStar < hi`, then `lowerBound t lo hi` terminates at some index
`j ≤ jStar` where `t j = false`. -/
theorem lowerBound_le_and_false_of_forall_ge_false (t : ℕ → Bool) :
    ∀ (lo hi jStar : ℕ), lo ≤ jStar → jStar < hi →
      (∀ m, jStar ≤ m → m < hi → t m = false) →
      lo ≤ Cslib.Algorithms.Lean.lowerBound t lo hi ∧
        Cslib.Algorithms.Lean.lowerBound t lo hi ≤ jStar ∧
        t (Cslib.Algorithms.Lean.lowerBound t lo hi) = false := by
  intro lo hi
  fun_induction Cslib.Algorithms.Lean.lowerBound t lo hi with
  | case1 lo hi hlt htm ihR =>
    intro jStar hlo hhi hfalse
    have hmid_lt : (lo + hi) / 2 < jStar := by
      by_contra hge
      push Not at hge
      have := hfalse ((lo + hi) / 2) hge (by omega)
      simp [htm] at this
    obtain ⟨h1, h2, h3⟩ := ihR jStar (by omega) hhi hfalse
    exact ⟨by omega, h2, h3⟩
  | case2 lo hi hlt htm ihL =>
    intro jStar hlo hhi hfalse
    have hmid_false : t ((lo + hi) / 2) = false := Bool.eq_false_iff.mpr htm
    by_cases hle : jStar < (lo + hi) / 2
    · obtain ⟨h1, h2, h3⟩ := ihL jStar hlo hle (fun m hm1 hm2 ↦ hfalse m hm1 (by omega))
      exact ⟨h1, h2, h3⟩
    · by_cases heq : (lo + hi) / 2 = lo
      · rw [Cslib.Algorithms.Lean.lowerBound_of_le t (by omega)]
        exact ⟨le_rfl, hlo, heq ▸ hmid_false⟩
      · have hlo' : lo < (lo + hi) / 2 := by omega
        -- Check whether the left half hits a `false` index or stops at `(lo + hi) / 2`.
        have hsub : ∀ lo' hi', lo' ≤ hi' → hi' ≤ (lo + hi) / 2 → t hi' = false →
            lo' ≤ Cslib.Algorithms.Lean.lowerBound t lo' hi' ∧
            Cslib.Algorithms.Lean.lowerBound t lo' hi' ≤ hi' ∧
            t (Cslib.Algorithms.Lean.lowerBound t lo' hi') = false := by
          intro lo' hi'
          fun_induction Cslib.Algorithms.Lean.lowerBound t lo' hi' with
          | case1 a b hab hta ihR' =>
            intro _ hle_mid htb
            obtain ⟨c1, c2, c3⟩ := ihR' (by omega) hle_mid htb
            exact ⟨by omega, c2, c3⟩
          | case2 a b hab hta ihL' =>
            intro _ hle_mid _
            have hmid' : t ((a + b) / 2) = false := Bool.eq_false_iff.mpr hta
            obtain ⟨c1, c2, c3⟩ := ihL' (by omega) (by omega) hmid'
            exact ⟨c1, by omega, c3⟩
          | case3 a b hnot =>
            intro hle' _ htb
            have heq' : a = b := le_antisymm hle' (Nat.le_of_not_lt hnot)
            exact ⟨le_rfl, hle', heq' ▸ htb⟩
        obtain ⟨c1, c2, c3⟩ := hsub lo ((lo + hi) / 2) hlo'.le le_rfl hmid_false
        exact ⟨c1, c2.trans (by omega), c3⟩
  | case3 lo hi hnot =>
    intro jStar hlo hhi _
    omega

/-- **Exact Query Count of Budget Binary Search (`main.tex:187, 201`)**:
Running `Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps n ε + 1)` makes at most
`Nat.log 2 (quotaBudgetSteps n ε + 1) + 1` calls (`O(log(n / ε))`) to the budgeted watchman
subroutine. -/
theorem budgetBinarySearch_query_count (n : ℕ) (ε : ℝ) (t : ℕ → Bool) :
    (Cslib.Query.lowerBoundQ 0 (quotaBudgetSteps n ε + 1)).countQueries
      (Cslib.Query.ProbeQuery.oracleOf t) ≤
        Nat.log 2 (quotaBudgetSteps n ε + 1) + 1 := by
  simpa using Cslib.Query.countQueries_lowerBoundQ_le (Cslib.Query.ProbeQuery.oracleOf t) 0
    (quotaBudgetSteps n ε + 1)

/-- **Grid Endpoint Approximation (`main.tex:187`)**:
If `0 < n`, `0 < ε`, `0 < rMin`, and `rMin ≤ L ≤ 9 * n * rMin`, then there exists a budget grid
index `jStar ≤ quotaBudgetSteps n ε` such that
`L ≤ quotaBudgetVal n rMin ε jStar ≤ (1 + ε) * L`. -/
theorem exists_budget_grid_index {n : ℕ} {rMin L ε : ℝ}
    (hn : 0 < n) (hrMin : 0 < rMin) (hε : 0 < ε)
    (hlo : rMin ≤ L) (hhi : L ≤ 9 * (n : ℝ) * rMin) :
    ∃ jStar : ℕ, jStar ≤ quotaBudgetSteps n ε ∧
      L ≤ quotaBudgetVal n rMin ε jStar ∧
      quotaBudgetVal n rMin ε jStar ≤ (1 + ε) * L := by
  set M := quotaBudgetSteps n ε
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_ge : (9 * (n : ℝ)) / ε ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hε) hM_ge
  let Δ : ℝ := 9 * (n : ℝ) * rMin / (M : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (by positivity) hM_pos
  have hΔ_le : Δ ≤ ε * rMin := by
    dsimp only [Δ]
    rw [div_le_iff₀ hM_pos]
    have hmul : 9 * (n : ℝ) ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp hM_ge
    nlinarith
  let jStar : ℕ := Nat.ceil (L / Δ)
  have hL_nonneg : 0 ≤ L := hrMin.le.trans hlo
  have hjStar_ge : L / Δ ≤ (jStar : ℝ) := Nat.le_ceil _
  have hjStar_le_M : jStar ≤ M := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hΔ_pos]
    dsimp only [Δ]
    have hsimp : (M : ℝ) * (9 * (n : ℝ) * rMin / (M : ℝ)) = 9 * (n : ℝ) * rMin := by
      field_simp
    rw [hsimp]
    exact hhi
  refine ⟨jStar, hjStar_le_M, ?_, ?_⟩
  · unfold quotaBudgetVal
    exact (div_le_iff₀ hΔ_pos).mp hjStar_ge
  · unfold quotaBudgetVal
    have hlt : (jStar : ℝ) < L / Δ + 1 := Nat.ceil_lt_add_one (div_nonneg hL_nonneg hΔ_pos.le)
    have hmul : (jStar : ℝ) * Δ ≤ L + Δ := by
      have := (mul_lt_mul_of_pos_right hlt hΔ_pos).le
      have hsimp : (L / Δ + 1) * Δ = L + Δ := by field_simp
      linarith
    have hΔ_L : Δ ≤ ε * L := hΔ_le.trans (mul_le_mul_of_nonneg_left hlo hε.le)
    linarith

/-- **Doubling Search Bracketing (`main.tex:157, 189, 197`)**:
If `0 < rMin`, `0 < n`, `rMin ≤ OPT / 2`, and `OPT ≤ 9 * n * rMin`, then among the
`Nat.log 2 (9 * n) + 1` powers `r_t = 2^t * rMin` (`0 ≤ t ≤ Nat.log 2 (9 * n)`), there exists an
index `t` such that `r_t / 2 ≤ OPT / 2 ≤ r_t` and `r_t ≤ 9 * n * rMin`. -/
theorem exists_doubling_radius {n : ℕ} {rMin OPT : ℝ}
    (hrMin : 0 < rMin) (hlo : rMin ≤ OPT / 2) (hhi : OPT ≤ 9 * (n : ℝ) * rMin) :
    ∃ t : ℕ, t ≤ Nat.log 2 (9 * n) ∧
      ((2 : ℝ) ^ t * rMin) / 2 ≤ OPT / 2 ∧
      OPT / 2 ≤ (2 : ℝ) ^ t * rMin ∧
      (2 : ℝ) ^ t * rMin ≤ 9 * (n : ℝ) * rMin := by
  let S := (Finset.range (Nat.log 2 (9 * n) + 1)).filter
    (fun t ↦ OPT / 2 ≤ (2 : ℝ) ^ t * rMin)
  have hS_ne : S.Nonempty := by
    refine ⟨Nat.log 2 (9 * n), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      ?_⟩⟩
    have hpow : (9 * n : ℕ) < 2 ^ (Nat.log 2 (9 * n) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (9 * n)
    have hpowR : (9 * (n : ℝ)) ≤ 2 * (2 : ℝ) ^ (Nat.log 2 (9 * n)) := by
      have : (9 * (n : ℝ)) < ((2 ^ (Nat.log 2 (9 * n) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow
      push_cast [pow_succ] at this
      linarith
    nlinarith
  let t := S.min' hS_ne
  have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
  have ht_le : t ≤ Nat.log 2 (9 * n) := Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp ht_mem).1)
  have ht_ge : OPT / 2 ≤ (2 : ℝ) ^ t * rMin := (Finset.mem_filter.mp ht_mem).2
  have ht_half : ((2 : ℝ) ^ t * rMin) / 2 ≤ OPT / 2 := by
    cases ht0 : t with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith
    | succ m =>
      have hm_lt : m < t := by omega
      have hm_not : m ∉ S := fun hm ↦ not_le.mpr hm_lt (Finset.min'_le S m hm)
      have hm_range : m ∈ Finset.range (Nat.log 2 (9 * n) + 1) :=
        Finset.mem_range.mpr (by omega)
      have hm_lt_opt : (2 : ℝ) ^ m * rMin < OPT / 2 := by
        by_contra hge
        push Not at hge
        exact hm_not (Finset.mem_filter.mpr ⟨hm_range, hge⟩)
      have hpow : ((2 : ℝ) ^ (m + 1) * rMin) / 2 = (2 : ℝ) ^ m * rMin := by
        rw [pow_succ]; ring
      rw [hpow]
      exact hm_lt_opt.le
  refine ⟨t, ht_le, ht_half, ht_ge, ?_⟩
  linarith

/-- **Algebraic Bound for Theorem 2 (`main.tex:208`)**:
When `r / 2 ≤ OPT / 2 ≤ r` (so `r ≤ OPT`), `|γ'| ≤ (1 + ε)^2 * |γ|`, `|γ| ≤ k * OPT`, and each
split tour has length `≤ |γ'| / k + 2 * (r + ε * r)`, the max tour length is bounded by
`(3 + 4 * ε + ε^2) * OPT`. -/
theorem three_plus_eps_algebra {OPT r γLen γ'Len ε : ℝ} {k : ℕ}
    (hk : 0 < k) (hε : 0 ≤ ε)
    (hr : r ≤ OPT) (hγ : γLen ≤ (k : ℝ) * OPT)
    (hγ' : γ'Len ≤ (1 + ε) ^ 2 * γLen) :
    γ'Len / (k : ℝ) + 2 * (r + ε * r) ≤ (3 + 4 * ε + ε ^ 2) * OPT := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : γ'Len / (k : ℝ) ≤ (1 + ε) ^ 2 * OPT := by
    rw [div_le_iff₀ hkR]
    have hmul : (1 + ε) ^ 2 * γLen ≤ (1 + ε) ^ 2 * ((k : ℝ) * OPT) :=
      mul_le_mul_of_nonneg_left hγ (sq_nonneg _)
    linarith
  have h2 : 2 * (r + ε * r) ≤ (2 + 2 * ε) * OPT := by
    nlinarith
  linarith

/-- **Multiplicative $(1 + \varepsilon)$-Search Bracketing (`main.tex:211-215`)**:
For `0 < ε`, `0 < n`, `0 < rMin`, `rMin ≤ OPT / 2`, and `OPT ≤ 9 * n * rMin`, setting
`T = Nat.ceil (Real.log (9 * n) / Real.log (1 + ε))`, there exists `t ≤ T` such that
`r_t = (1 + ε)^t * rMin` satisfies `r_t / (1 + ε) ≤ OPT / 2 ≤ r_t` and
`r_t ≤ (1 + ε) * (9 * n * rMin) / 2`. Moreover, `T ≤ ⌈((1 + ε) / ε) * Real.log (9 * n)⌉`. -/
theorem exists_multiplicative_radius {n : ℕ} {rMin OPT ε : ℝ}
    (hn : 0 < n) (hrMin : 0 < rMin) (hε : 0 < ε)
    (hlo : rMin ≤ OPT / 2) (hhi : OPT ≤ 9 * (n : ℝ) * rMin) :
    let T := Nat.ceil (Real.log (9 * (n : ℝ)) / Real.log (1 + ε))
    ∃ t : ℕ, t ≤ T ∧
      ((1 + ε) ^ t * rMin) / (1 + ε) ≤ OPT / 2 ∧
      OPT / 2 ≤ (1 + ε) ^ t * rMin ∧
      (1 + ε) ^ t * rMin ≤ (1 + ε) * (9 * (n : ℝ) * rMin / 2) := by
  dsimp only
  set T := Nat.ceil (Real.log (9 * (n : ℝ)) / Real.log (1 + ε))
  have h1ε_gt : (1 : ℝ) < 1 + ε := by linarith
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε_gt
  have h9n_pos : (0 : ℝ) < 9 * (n : ℝ) := by positivity
  have hT_pow : 9 * (n : ℝ) ≤ (1 + ε) ^ T := by
    have hceil : Real.log (9 * (n : ℝ)) / Real.log (1 + ε) ≤ (T : ℝ) := Nat.le_ceil _
    have hmul : Real.log (9 * (n : ℝ)) ≤ Real.log (1 + ε) * (T : ℝ) := by
      have := (div_le_iff₀ hlog_pos).mp hceil
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log h9n_pos, Real.exp_mul, Real.exp_log h1ε_pos,
      Real.rpow_natCast] at hexp
    exact hexp
  let S := (Finset.range (T + 1)).filter (fun t ↦ OPT / 2 ≤ (1 + ε) ^ t * rMin)
  have hS_ne : S.Nonempty := by
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
    nlinarith
  let t := S.min' hS_ne
  have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
  have ht_le : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_ge : OPT / 2 ≤ (1 + ε) ^ t * rMin := (Finset.mem_filter.mp ht_mem).2
  have ht_div : ((1 + ε) ^ t * rMin) / (1 + ε) ≤ OPT / 2 := by
    cases ht0 : t with
    | zero =>
      simp only [pow_zero, one_mul]
      have hdiv : rMin / (1 + ε) ≤ rMin := (div_le_iff₀ h1ε_pos).mpr (by nlinarith)
      linarith
    | succ m =>
      have hm_lt : m < t := by omega
      have hm_not : m ∉ S := fun hm ↦ not_le.mpr hm_lt (Finset.min'_le S m hm)
      have hm_range : m ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
      have hm_lt_opt : (1 + ε) ^ m * rMin < OPT / 2 := by
        by_contra hge
        push Not at hge
        exact hm_not (Finset.mem_filter.mpr ⟨hm_range, hge⟩)
      have hpow : ((1 + ε) ^ (m + 1) * rMin) / (1 + ε) = (1 + ε) ^ m * rMin := by
        rw [pow_succ]; field_simp
      rw [hpow]
      exact hm_lt_opt.le
  refine ⟨t, ht_le, ht_div, ht_ge, ?_⟩
  have hle_opt : (1 + ε) ^ t * rMin ≤ OPT / 2 * (1 + ε) := (div_le_iff₀ h1ε_pos).mp ht_div
  nlinarith

/-- **Logarithmic Iteration Bound (`main.tex:215`)**:
For any `0 < ε` and `1 ≤ x`, `Real.log x / Real.log (1 + ε) ≤ ((1 + ε) / ε) * Real.log x`
(establishing `log_{1+ε} n = O((1 / ε) log n)`). -/
theorem log_div_log_one_add_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x / Real.log (1 + ε) ≤ ((1 + ε) / ε) * Real.log x := by
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  -- Standard bound: `ε / (1 + ε) ≤ Real.log (1 + ε)` via `1 - u⁻¹ ≤ log u`.
  have hlow : ε / (1 + ε) ≤ Real.log (1 + ε) := by
    have h := Real.one_sub_inv_le_log_of_pos h1ε_pos
    have hsimp : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    linarith
  have hinv : (Real.log (1 + ε))⁻¹ ≤ (1 + ε) / ε := by
    have hpos : 0 < ε / (1 + ε) := div_pos hε h1ε_pos
    have h1 := inv_anti₀ hpos hlow
    rwa [inv_div] at h1
  rw [div_eq_mul_inv, mul_comm ((1 + ε) / ε)]
  exact mul_le_mul_of_nonneg_left hinv hlogx_nn

/-- **Algebraic Bound for the Improved $(2 + \varepsilon')$ Approximation (`main.tex:211`)**:
When `r / (1 + ε) ≤ OPT / 2` (so `r ≤ (1 + ε) * OPT / 2`), `|γ'| ≤ (1 + ε)^2 * |γ|`,
`|γ| ≤ k * OPT`, and each split tour has length `≤ |γ'| / k + 2 * (r + ε * r)`, the max tour
length is bounded by `(2 + 4 * ε + 2 * ε^2) * OPT`. -/
theorem two_plus_eps_algebra {OPT r γLen γ'Len ε : ℝ} {k : ℕ}
    (hk : 0 < k) (hε : 0 ≤ ε)
    (hr : r ≤ (1 + ε) * (OPT / 2)) (hγ : γLen ≤ (k : ℝ) * OPT)
    (hγ' : γ'Len ≤ (1 + ε) ^ 2 * γLen) :
    γ'Len / (k : ℝ) + 2 * (r + ε * r) ≤ (2 + 4 * ε + 2 * ε ^ 2) * OPT := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : γ'Len / (k : ℝ) ≤ (1 + ε) ^ 2 * OPT := by
    rw [div_le_iff₀ hkR]
    have hmul : (1 + ε) ^ 2 * γLen ≤ (1 + ε) ^ 2 * ((k : ℝ) * OPT) :=
      mul_le_mul_of_nonneg_left hγ (sq_nonneg _)
    linarith
  have h2 : 2 * (r + ε * r) ≤ (1 + ε) ^ 2 * OPT := by
    have hfactor : 2 * (r + ε * r) = 2 * (1 + ε) * r := by ring
    rw [hfactor]
    nlinarith
  linarith

end BinarySearchAndRadiusSchedules

end Papers.arxiv_2405_21034
