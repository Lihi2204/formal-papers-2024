module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.QuantizedBounds

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Existence of `bfDist` for Uniformly Generic Points (Theorem 4.2)

This module proves Theorem 4.2 of Yang and Huang, *A note on weak Banach mean equicontinuity*
(`arXiv:2401.09744`, v1), Section 4, together with its general-filter formulation and the
Cesàro generic-point analog (`hasF_of_isGenericPt`, Zheng and Zheng [14]) used in Section 6:

- **General filter convergence (`limsup_eq_liminf_orbitMatchAvg_of_tendsto_empirical`)**: Along any
  nontrivial filter `F` on `ℕ × ℕ` with window length `p.2 - p.1 → +∞`, if the empirical measures
  of `x` and `y` converge along `F` to `μx` and `μy`, then the `limsup` and `liminf` of
  `orbitMatchAvg T p.1 p.2 x y` along `F` coincide.
- **Theorem 4.2 (`hasBF_of_isUniformlyGenericPt`)**: If `x, y ∈ X` are uniformly generic points of
  a topological dynamical system `(X, T)` on a compact metric space, then `BF(x, y)` exists
  (`HasBF T x y`, i.e., `upperBF T x y = lowerBF T x y`).
- **Generic-point analog (`hasF_of_isGenericPt`)**: If `x, y ∈ X` are generic points on a compact
  metric space, then `F(x, y)` exists (`HasF T x y`).

## Main declarations

- `Papers.arxiv_2401_09744.limsup_eq_liminf_orbitMatchAvg_of_tendsto_empirical`.
- `Papers.arxiv_2401_09744.hasBF_of_isUniformlyGenericPt` (Theorem 4.2).
- `Papers.arxiv_2401_09744.hasF_of_isGenericPt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 4:
- Theorem 4.2 (`main.tex:566-930`): `hasBF_of_isUniformlyGenericPt` (consuming Lemma 4.3, Claim 1,
  Lemma 4.4, and Lemma 4.5 from `QuantizedBounds.lean`).
- Introduction (`main.tex:189`, citing Zheng and Zheng [14]): `hasF_of_isGenericPt`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2401_09744

section Theorem42

/-- Portmanteau open-set lower bound along any filter `F` with `p.1 < p.2` eventually. -/
private lemma eventually_portmanteau_open {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} {F : Filter (ℕ × ℕ)}
    (hF_lt : ∀ᶠ p : ℕ × ℕ in F, p.1 < p.2)
    {z : X} {μ : ProbabilityMeasure X}
    (hz : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 z) F (𝓝 μ))
    {U : Set X} (hU : IsOpen U) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ p : ℕ × ℕ in F, ((μ : Measure X) U).toReal - β <
      banachTimeAvg T (U.indicator 1) p.1 p.2 z := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hz hU
  by_cases hneg : ((μ : Measure X) U).toReal - β < 0
  · exact Eventually.of_forall fun p ↦
      hneg.trans_le (banachTimeAvg_indicator_mem_Icc T U p.1 p.2 z).1
  · push Not at hneg
    have hμ_pos : 0 < ((μ : Measure X) U).toReal := by linarith
    have hlt_real : ((μ : Measure X) U).toReal - β < ((μ : Measure X) U).toReal := by linarith
    have hlt_enn : ENNReal.ofReal (((μ : Measure X) U).toReal - β) < (μ : Measure X) U := by
      have h1 : ENNReal.ofReal (((μ : Measure X) U).toReal - β) <
          ENNReal.ofReal ((μ : Measure X) U).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mpr hlt_real
      rwa [ENNReal.ofReal_toReal (measure_ne_top (μ : Measure X) U)] at h1
    have hev_enn : ∀ᶠ p : ℕ × ℕ in F,
        ENNReal.ofReal (((μ : Measure X) U).toReal - β) <
          (banachEmpiricalMeasure T p.1 p.2 z : Measure X) U :=
      eventually_lt_of_lt_liminf (hlt_enn.trans_le hport)
    filter_upwards [hev_enn, hF_lt] with p hp hplt
    rw [← banachEmpiricalMeasure_apply_real T hplt z hU.measurableSet]
    have hne_top : (banachEmpiricalMeasure T p.1 p.2 z : Measure X) U ≠ ⊤ := measure_ne_top _ _
    have hp' : ENNReal.ofReal (((μ : Measure X) U).toReal - β) <
        ENNReal.ofReal ((banachEmpiricalMeasure T p.1 p.2 z : Measure X) U).toReal := by
      rwa [ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hneg).mp hp'

/-- General filter version of Theorem 4.2: along any nontrivial filter `F` on `ℕ × ℕ` with window
length `p.2 - p.1 → +∞`, if the window empirical measures of `x` and `y` converge along `F` to
`μx` and `μy`, then the `limsup` and `liminf` of `orbitMatchAvg T p.1 p.2 x y` along `F` agree. -/
theorem limsup_eq_liminf_orbitMatchAvg_of_tendsto_empirical {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    {F : Filter (ℕ × ℕ)} [NeBot F]
    (hF_len : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) F atTop)
    {x y : X} {μx μy : ProbabilityMeasure X}
    (hμx : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) F (𝓝 μx))
    (hμy : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 y) F (𝓝 μy)) :
    limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F =
      liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F := by
  classical
  have hF_le : F ≤ banachIntervalFilter := by
    rw [banachIntervalFilter_def]
    exact tendsto_iff_comap.mp hF_len
  have hF_lt : ∀ᶠ p : ℕ × ℕ in F, p.1 < p.2 :=
    hF_le eventually_fst_lt_snd_banachIntervalFilter
  have hbd_match := isBoundedUnder_orbitMatchAvg_filter F T x y
  by_contra hne
  set α : ℝ := limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F -
    liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F
  have hα : 0 < α :=
    sub_pos.mpr (lt_of_le_of_ne (liminf_le_limsup hbd_match.1 hbd_match.2.1) (Ne.symm hne))
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  set ε : ℝ := α / (8 + 16 * M)
  have hε : 0 < ε := by positivity
  obtain ⟨r₀', Λ', hΛ'_open, hΛ'_disj, hΛ'_diam, hΛ'_meas⟩ :=
    exists_disjoint_open_diam_le μx hε
  obtain ⟨s₀', V', hV'_open, hV'_disj, hV'_diam, hV'_meas⟩ :=
    exists_disjoint_open_diam_le μy hε
  let posR : Finset (Fin r₀') := Finset.univ.filter fun r ↦ 0 < ((μx : Measure X) (Λ' r)).toReal
  let posS : Finset (Fin s₀') := Finset.univ.filter fun s ↦ 0 < ((μy : Measure X) (V' s)).toReal
  let r₀ : ℕ := posR.card
  let s₀ : ℕ := posS.card
  let eR : Fin r₀ ≃ posR := (Fintype.equivFinOfCardEq (Fintype.card_coe posR)).symm
  let eS : Fin s₀ ≃ posS := (Fintype.equivFinOfCardEq (Fintype.card_coe posS)).symm
  let Λ : Fin r₀ → Set X := fun r ↦ Λ' (eR r).1
  let V : Fin s₀ → Set X := fun s ↦ V' (eS s).1
  have hΛ_open : ∀ r, IsOpen (Λ r) := fun r ↦ hΛ'_open (eR r).1
  have hV_open : ∀ s, IsOpen (V s) := fun s ↦ hV'_open (eS s).1
  have hΛ_disj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j) := fun i j hij ↦
    hΛ'_disj (fun h ↦ hij (eR.injective (Subtype.ext h)))
  have hV_disj : Pairwise fun i j ↦ Disjoint (V i) (V j) := fun i j hij ↦
    hV'_disj (fun h ↦ hij (eS.injective (Subtype.ext h)))
  have hΛ_diam : ∀ r, Metric.diam (Λ r) ≤ ε := fun r ↦ hΛ'_diam (eR r).1
  have hV_diam : ∀ s, Metric.diam (V s) ≤ ε := fun s ↦ hV'_diam (eS s).1
  have hΛ_pos : ∀ r, 0 < ((μx : Measure X) (Λ r)).toReal := fun r ↦
    (Finset.mem_filter.mp (eR r).2).2
  have hV_pos : ∀ s, 0 < ((μy : Measure X) (V s)).toReal := fun s ↦
    (Finset.mem_filter.mp (eS s).2).2
  have hΛ_sum : 1 - ε ≤ ∑ r : Fin r₀, ((μx : Measure X) (Λ r)).toReal := by
    have hsum' : ((μx : Measure X) (⋃ r, Λ' r)).toReal =
        ∑ r : Fin r₀', ((μx : Measure X) (Λ' r)).toReal := by
      rw [measure_iUnion hΛ'_disj (fun r ↦ (hΛ'_open r).measurableSet), tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hfilt : ∑ r : Fin r₀', ((μx : Measure X) (Λ' r)).toReal =
        ∑ r ∈ posR, ((μx : Measure X) (Λ' r)).toReal := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_).symm
      have hle : ((μx : Measure X) (Λ' r)).toReal ≤ 0 := by simpa [posR] using hr
      exact le_antisymm hle ENNReal.toReal_nonneg
    have hbi : ∑ r : Fin r₀, ((μx : Measure X) (Λ r)).toReal =
        ∑ r ∈ posR, ((μx : Measure X) (Λ' r)).toReal := by
      rw [← Finset.sum_coe_sort posR (fun r ↦ ((μx : Measure X) (Λ' r)).toReal)]
      exact Fintype.sum_equiv eR _ _ fun _ ↦ rfl
    linarith [hΛ'_meas]
  have hV_sum : 1 - ε ≤ ∑ s : Fin s₀, ((μy : Measure X) (V s)).toReal := by
    have hsum' : ((μy : Measure X) (⋃ s, V' s)).toReal =
        ∑ s : Fin s₀', ((μy : Measure X) (V' s)).toReal := by
      rw [measure_iUnion hV'_disj (fun s ↦ (hV'_open s).measurableSet), tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hfilt : ∑ s : Fin s₀', ((μy : Measure X) (V' s)).toReal =
        ∑ s ∈ posS, ((μy : Measure X) (V' s)).toReal := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_).symm
      have hle : ((μy : Measure X) (V' s)).toReal ≤ 0 := by simpa [posS] using hs
      exact le_antisymm hle ENNReal.toReal_nonneg
    have hbi : ∑ s : Fin s₀, ((μy : Measure X) (V s)).toReal =
        ∑ s ∈ posS, ((μy : Measure X) (V' s)).toReal := by
      rw [← Finset.sum_coe_sort posS (fun s ↦ ((μy : Measure X) (V' s)).toReal)]
      exact Fintype.sum_equiv eS _ _ fun _ ↦ rfl
    linarith [hV'_meas]
  have hΛ_ne : ∀ r, (Λ r).Nonempty := fun r ↦ by
    by_contra h
    have hemp : Λ r = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hpos := hΛ_pos r
    rw [hemp] at hpos; simp at hpos
  have hV_ne : ∀ s, (V s).Nonempty := fun s ↦ by
    by_contra h
    have hemp : V s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hpos := hV_pos s
    rw [hemp] at hpos; simp at hpos
  choose xrep hxrep using hΛ_ne
  choose yrep hyrep using hV_ne
  have hα_le_M : α ≤ M := by
    have h1 : limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F ≤ M :=
      limsup_le_of_le hbd_match.2.2.1
        (Eventually.of_forall fun p ↦ orbitMatchAvg_le_diam T p.1 p.2 x y)
    have h2 : 0 ≤ liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F :=
      le_liminf_of_le hbd_match.2.2.2
        (Eventually.of_forall fun p ↦ orbitMatchAvg_nonneg T p.1 p.2 x y)
    linarith
  have hε_lt_half : ε < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hr₀_pos : 0 < r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    have hsum0 : ∑ r : Fin r₀, ((μx : Measure X) (Λ r)).toReal = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Fin.elim0 (hr0 ▸ r)
    linarith
  have hs₀_pos : 0 < s₀ := by
    by_contra h0
    have hs0 : s₀ = 0 := by omega
    have hsum0 : ∑ s : Fin s₀, ((μy : Measure X) (V s)).toReal = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Fin.elim0 (hs0 ▸ s)
    linarith
  have hfinR : (Finset.univ : Finset (Fin r₀)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr₀_pos)
  have hfinS : (Finset.univ : Finset (Fin s₀)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hs₀_pos)
  set a₁ : ℝ := Finset.univ.inf' hfinR fun r ↦ ((μx : Measure X) (Λ r)).toReal
  set a₂ : ℝ := Finset.univ.inf' hfinS fun s ↦ ((μy : Measure X) (V s)).toReal
  set a : ℝ := min (ε / ((r₀ + s₀ : ℕ) : ℝ)) (min a₁ a₂)
  have ha₁_pos : 0 < a₁ := (Finset.lt_inf'_iff hfinR).mpr fun r _ ↦ hΛ_pos r
  have ha₂_pos : 0 < a₂ := (Finset.lt_inf'_iff hfinS).mpr fun s _ ↦ hV_pos s
  have ha_pos : 0 < a :=
    lt_min (div_pos hε (Nat.cast_pos.mpr (by omega))) (lt_min ha₁_pos ha₂_pos)
  have ha_le_eps : a ≤ ε / ((r₀ + s₀ : ℕ) : ℝ) := min_le_left _ _
  have ha_le_Λ : ∀ r, a ≤ ((μx : Measure X) (Λ r)).toReal := fun r ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ r)))
  have ha_le_V : ∀ s, a ≤ ((μy : Measure X) (V s)).toReal := fun s ↦
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ s)))
  let nr : Fin r₀ → ℕ := fun r ↦ Nat.floor (((μx : Measure X) (Λ r)).toReal / a)
  let ms : Fin s₀ → ℕ := fun s ↦ Nat.floor (((μy : Measure X) (V s)).toReal / a)
  have hnr_pos : ∀ r, 1 ≤ nr r := fun r ↦
    Nat.le_floor (by simpa using (one_le_div ha_pos).mpr (ha_le_Λ r))
  have hms_pos : ∀ s, 1 ≤ ms s := fun s ↦
    Nat.le_floor (by simpa using (one_le_div ha_pos).mpr (ha_le_V s))
  have hnr_lo : ∀ r, a * (nr r : ℝ) ≤ ((μx : Measure X) (Λ r)).toReal := fun r ↦ by
    have h : (nr r : ℝ) ≤ ((μx : Measure X) (Λ r)).toReal / a :=
      Nat.floor_le (div_nonneg ENNReal.toReal_nonneg ha_pos.le)
    rwa [le_div_iff₀' ha_pos] at h
  have hnr_hi : ∀ r, ((μx : Measure X) (Λ r)).toReal < a * ((nr r : ℝ) + 1) := fun r ↦ by
    have h := Nat.lt_floor_add_one (((μx : Measure X) (Λ r)).toReal / a)
    rwa [div_lt_iff₀' ha_pos] at h
  have hms_lo : ∀ s, a * (ms s : ℝ) ≤ ((μy : Measure X) (V s)).toReal := fun s ↦ by
    have h : (ms s : ℝ) ≤ ((μy : Measure X) (V s)).toReal / a :=
      Nat.floor_le (div_nonneg ENNReal.toReal_nonneg ha_pos.le)
    rwa [le_div_iff₀' ha_pos] at h
  have hms_hi : ∀ s, ((μy : Measure X) (V s)).toReal < a * ((ms s : ℝ) + 1) := fun s ↦ by
    have h := Nat.lt_floor_add_one (((μy : Measure X) (V s)).toReal / a)
    rwa [div_lt_iff₀' ha_pos] at h
  set K : ℕ := min (∑ r : Fin r₀, nr r) (∑ s : Fin s₀, ms s)
  obtain ⟨nr', hnr'_le, hnr'_sum⟩ := exists_truncation_sum_eq nr (min_le_left _ _)
  obtain ⟨ms', hms'_le, hms'_sum⟩ := exists_truncation_sum_eq ms (min_le_right _ _)
  have hKa_ge : 1 - 2 * ε ≤ (K : ℝ) * a := by
    have hbound : ∀ (n₀ : ℕ) (W : Fin n₀ → Set X) (μ : ProbabilityMeasure X) (c : Fin n₀ → ℕ),
        1 - ε ≤ ∑ i : Fin n₀, ((μ : Measure X) (W i)).toReal →
        (∀ i, ((μ : Measure X) (W i)).toReal < a * ((c i : ℝ) + 1)) →
        (n₀ : ℝ) * a ≤ ε →
        1 - 2 * ε ≤ ((∑ i : Fin n₀, c i : ℕ) : ℝ) * a := by
      intro n₀ W μ c hWsum hchi hna
      have h1 : ∑ i : Fin n₀, ((μ : Measure X) (W i)).toReal ≤
          ∑ i : Fin n₀, a * ((c i : ℝ) + 1) :=
        Finset.sum_le_sum fun i _ ↦ (hchi i).le
      have h2 : ∑ i : Fin n₀, a * ((c i : ℝ) + 1) =
          ((∑ i : Fin n₀, c i : ℕ) : ℝ) * a + (n₀ : ℝ) * a := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      linarith
    have hr0a : (r₀ : ℝ) * a ≤ ε := by
      have h1 : (r₀ : ℝ) * a ≤ ((r₀ + s₀ : ℕ) : ℝ) * a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right r₀ s₀) ha_pos.le
      have h2 : ((r₀ + s₀ : ℕ) : ℝ) * a ≤ ε := by
        rwa [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm] at ha_le_eps
      exact h1.trans h2
    have hs0a : (s₀ : ℝ) * a ≤ ε := by
      have h1 : (s₀ : ℝ) * a ≤ ((r₀ + s₀ : ℕ) : ℝ) * a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left s₀ r₀) ha_pos.le
      have h2 : ((r₀ + s₀ : ℕ) : ℝ) * a ≤ ε := by
        rwa [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm] at ha_le_eps
      exact h1.trans h2
    rcases le_total (∑ r : Fin r₀, nr r) (∑ s : Fin s₀, ms s) with h | h
    · rw [show K = ∑ r : Fin r₀, nr r from min_eq_left h]
      exact hbound r₀ Λ μx nr hΛ_sum hnr_hi hr0a
    · rw [show K = ∑ s : Fin s₀, ms s from min_eq_right h]
      exact hbound s₀ V μy ms hV_sum hms_hi hs0a
  obtain ⟨fX, hfX⟩ := exists_template_of_sum_eq nr' hnr'_sum
  obtain ⟨fY, hfY⟩ := exists_template_of_sum_eq ms' hms'_sum
  let xbar : Fin K → X := fun i ↦ xrep (fX i)
  let ybar : Fin K → X := fun i ↦ yrep (fY i)
  set D_template : ℝ := ⨅ τ : Equiv.Perm (Fin K), ∑ i : Fin K, dist (xbar i) (ybar (τ i))
  let xhat : ℕ → X := fun k ↦ quantizePt Λ xrep x (T^[k] x)
  let yhat : ℕ → X := fun k ↦ quantizePt V yrep y (T^[k] y)
  have hbeta_bound : ∀ β : ℝ, 0 < β → β < a →
      limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F -
        liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F ≤
        8 * M * ε + 4 * ε + 2 * M * (K : ℝ) * β + 2 * M * ((r₀ + s₀ : ℕ) : ℝ) * β := by
    intro β hβ hβ_lt_a
    have hab_pos : 0 < a - β := sub_pos.mpr hβ_lt_a
    have hev_x : ∀ r : Fin r₀, ∀ᶠ p : ℕ × ℕ in F,
        ((μx : Measure X) (Λ r)).toReal - β <
          banachTimeAvg T ((Λ r).indicator 1) p.1 p.2 x := fun r ↦
      eventually_portmanteau_open hF_lt hμx (hΛ_open r) hβ
    have hev_y : ∀ s : Fin s₀, ∀ᶠ p : ℕ × ℕ in F,
        ((μy : Measure X) (V s)).toReal - β <
          banachTimeAvg T ((V s).indicator 1) p.1 p.2 y := fun s ↦
      eventually_portmanteau_open hF_lt hμy (hV_open s) hβ
    set Nmax : ℕ := (Finset.univ.sup nr) + (Finset.univ.sup ms) + 1
    have hev_large : ∀ᶠ p : ℕ × ℕ in F,
        p.1 < p.2 ∧
        (Nmax : ℝ) < β * ((p.2 - p.1 : ℕ) : ℝ) ∧
        (1 : ℝ) ≤ (a - β) * ((p.2 - p.1 : ℕ) : ℝ) ∧
        (∀ r : Fin r₀, ((μx : Measure X) (Λ r)).toReal - β <
          banachTimeAvg T ((Λ r).indicator 1) p.1 p.2 x) ∧
        (∀ s : Fin s₀, ((μy : Measure X) (V s)).toReal - β <
          banachTimeAvg T ((V s).indicator 1) p.1 p.2 y) := by
      have h1 : ∀ᶠ p : ℕ × ℕ in F, (Nmax : ℝ) < β * ((p.2 - p.1 : ℕ) : ℝ) :=
        (Tendsto.const_mul_atTop hβ (tendsto_natCast_atTop_atTop.comp hF_len)).eventually
          (eventually_gt_atTop (Nmax : ℝ))
      have h2 : ∀ᶠ p : ℕ × ℕ in F, (1 : ℝ) ≤ (a - β) * ((p.2 - p.1 : ℕ) : ℝ) :=
        (Tendsto.const_mul_atTop hab_pos (tendsto_natCast_atTop_atTop.comp hF_len)).eventually
          (eventually_ge_atTop (1 : ℝ))
      exact hF_lt.and (h1.and (h2.and ((eventually_all.mpr hev_x).and (eventually_all.mpr hev_y))))
    have hwindow : ∀ᶠ p : ℕ × ℕ in F,
        (a - β) * D_template -
            (M * (K : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) + 4 * M * ε + 2 * ε +
              M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β) ≤
          orbitMatchAvg T p.1 p.2 x y ∧
        orbitMatchAvg T p.1 p.2 x y ≤
          (a - β) * D_template +
            (M * (K : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) + 4 * M * ε + 2 * ε +
              M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β) := by
      filter_upwards [hev_large] with p ⟨hmn, hNmax, hL_ab, hfx, hfy⟩
      set m : ℕ := p.1
      set n : ℕ := p.2
      set L : ℕ := n - m
      have h43_x : permMatchAvg m n xhat (fun k ↦ T^[k] x) ≤
          ε + M * ε + M * (r₀ : ℝ) * β :=
        permMatchAvg_quantized_approx T hΛ_disj xrep hxrep hε hΛ_diam μx hΛ_sum hmn x x hfx
      have h43_y : permMatchAvg m n yhat (fun k ↦ T^[k] y) ≤
          ε + M * ε + M * (s₀ : ℝ) * β :=
        permMatchAvg_quantized_approx T hV_disj yrep hyrep hε hV_diam μy hV_sum hmn y y hfy
      set l : ℕ := Nat.ceil ((a - β) * (L : ℝ))
      have hl_pos : 0 < l := Nat.ceil_pos.mpr (by linarith)
      have hl_ge : (a - β) * (L : ℝ) ≤ (l : ℝ) := Nat.le_ceil _
      have hl_lt : (l : ℝ) < (a - β) * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
      have hclaim1_x := card_visits_ge_mul_truncated T μx nr nr' hnr_pos
        hnr_lo hnr'_le hmn x (fun r ↦ (Finset.le_sup (Finset.mem_univ r)).trans (by omega))
        hNmax hL_ab hfx
      have hclaim1_y := card_visits_ge_mul_truncated T μy ms ms' hms_pos
        hms_lo hms'_le hmn y (fun s ↦ (Finset.le_sup (Finset.mem_univ s)).trans (by omega))
        hNmax hL_ab hfy
      have hAx_ex : ∀ r : Fin r₀,
          ∃ S ⊆ Finset.univ.filter (fun k : Finset.Ico m n ↦ T^[k.1] x ∈ Λ r),
            S.card = l * nr' r := fun r ↦ Finset.exists_subset_card_eq (hclaim1_x r)
      have hBy_ex : ∀ s : Fin s₀,
          ∃ S ⊆ Finset.univ.filter (fun k : Finset.Ico m n ↦ T^[k.1] y ∈ V s),
            S.card = l * ms' s := fun s ↦ Finset.exists_subset_card_eq (hclaim1_y s)
      choose Ax hAx_sub hAx_card using hAx_ex
      choose By hBy_sub hBy_card using hBy_ex
      have hAx_disj : Pairwise fun i j ↦ Disjoint (Ax i) (Ax j) := fun i j hij ↦
        Finset.disjoint_left.mpr fun k hki hkj ↦
          Set.disjoint_left.mp (hΛ_disj hij)
            (Finset.mem_filter.mp (hAx_sub i hki)).2
            (Finset.mem_filter.mp (hAx_sub j hkj)).2
      have hBy_disj : Pairwise fun i j ↦ Disjoint (By i) (By j) := fun i j hij ↦
        Finset.disjoint_left.mpr fun k hki hkj ↦
          Set.disjoint_left.mp (hV_disj hij)
            (Finset.mem_filter.mp (hBy_sub i hki)).2
            (Finset.mem_filter.mp (hBy_sub j hkj)).2
      let A : Finset (Finset.Ico m n) := Finset.univ.biUnion Ax
      have hA_card : A.card = K * l := by
        rw [Finset.card_biUnion (fun i _ j _ hij ↦ hAx_disj hij)]
        simp_rw [hAx_card]
        rw [← Finset.mul_sum, hnr'_sum, mul_comm]
      have h415 : ((L : ℝ) - (K : ℝ) * (l : ℝ)) ≤ (2 * ε + (K : ℝ) * β) * (L : ℝ) := by
        have h1 : (K : ℝ) * (a - β) * (L : ℝ) ≤ (K : ℝ) * (l : ℝ) := by
          have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
        nlinarith
      obtain ⟨φA, hφA_val0, hφA_card⟩ := exists_fiber_map_of_biUnion_card_eq
        hΛ_disj xrep x (fun k : Finset.Ico m n ↦ T^[k.1] x) Ax
        (fun r k hk ↦ (Finset.mem_filter.mp (hAx_sub r hk)).2)
        hAx_disj nr' hAx_card fX hfX
      have h45 : permMatchAvg m n xhat yhat ≤
          (a - β) * D_template + M * (K : ℝ) / (L : ℝ) + 2 * M * ε + M * (K : ℝ) * β :=
        permMatchAvg_quantized_upper_bound hmn hl_pos hV_disj yrep y T xhat yhat
          (fun _ ↦ rfl) xbar ybar A hA_card φA hφA_val0 hφA_card By
          (fun s k hk ↦ (Finset.mem_filter.mp (hBy_sub s hk)).2)
          hBy_disj ms' hms'_sum hBy_card fY (fun _ ↦ rfl) hfY hab_pos.le hl_lt h415
      have h44 : (a - β) * D_template - M * (K : ℝ) / (L : ℝ) - 2 * M * ε - M * (K : ℝ) * β ≤
          permMatchAvg m n xhat yhat :=
        permMatchAvg_quantized_lower_bound hmn hl_pos hV_disj yrep y T μy xhat yhat
          (fun _ ↦ rfl) xbar ybar A hA_card φA hφA_val0 hφA_card ms ms' hms_lo hms'_le hms'_sum
          hfy hclaim1_y fY (fun _ ↦ rfl) hfY hβ hl_ge hl_lt h415
      have htri_up : orbitMatchAvg T m n x y ≤
          permMatchAvg m n xhat (fun k ↦ T^[k] x) +
          permMatchAvg m n xhat yhat +
          permMatchAvg m n yhat (fun k ↦ T^[k] y) := by
        rw [orbitMatchAvg_def, permMatchAvg_def, permMatchAvg_def, permMatchAvg_def,
          permMatchAvg_def, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h1 := permMatchSum_triangle m n (fun k ↦ T^[k] x) xhat (fun k ↦ T^[k] y)
        have h2 := permMatchSum_triangle m n xhat yhat (fun k ↦ T^[k] y)
        rw [permMatchSum_comm m n (fun k ↦ T^[k] x) xhat] at h1
        linarith
      have htri_lo : permMatchAvg m n xhat yhat ≤
          permMatchAvg m n xhat (fun k ↦ T^[k] x) +
          orbitMatchAvg T m n x y +
          permMatchAvg m n yhat (fun k ↦ T^[k] y) := by
        rw [orbitMatchAvg_def, permMatchAvg_def, permMatchAvg_def, permMatchAvg_def,
          permMatchAvg_def, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h1 := permMatchSum_triangle m n xhat (fun k ↦ T^[k] x) yhat
        have h2 := permMatchSum_triangle m n (fun k ↦ T^[k] x) (fun k ↦ T^[k] y) yhat
        rw [permMatchSum_comm m n (fun k ↦ T^[k] y) yhat] at h2
        linarith
      have hr0s0M : M * ((r₀ + s₀ : ℕ) : ℝ) * β = M * (r₀ : ℝ) * β + M * (s₀ : ℝ) * β := by
        push_cast; ring
      constructor <;> linarith
    have htend_inv : Tendsto (fun p : ℕ × ℕ ↦ M * (K : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
        F (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hF_len)
    have htend_up : Tendsto
        (fun p : ℕ × ℕ ↦ (a - β) * D_template +
          (M * (K : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) + 4 * M * ε + 2 * ε +
            M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β))
        F
        (𝓝 ((a - β) * D_template +
          (0 + 4 * M * ε + 2 * ε + M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β))) :=
      tendsto_const_nhds.add
        ((((htend_inv.add tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds).add
          tendsto_const_nhds)
    have htend_lo : Tendsto
        (fun p : ℕ × ℕ ↦ (a - β) * D_template -
          (M * (K : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) + 4 * M * ε + 2 * ε +
            M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β))
        F
        (𝓝 ((a - β) * D_template -
          (0 + 4 * M * ε + 2 * ε + M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β))) :=
      tendsto_const_nhds.sub
        ((((htend_inv.add tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds).add
          tendsto_const_nhds)
    have hup_le : limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F ≤
        (a - β) * D_template +
          (4 * M * ε + 2 * ε + M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β) := by
      have h := limsup_le_limsup (hwindow.mono fun _ h ↦ h.2)
        hbd_match.2.2.1 htend_up.isBoundedUnder_le
      rw [htend_up.limsup_eq] at h
      linarith
    have hlo_ge : (a - β) * D_template -
          (4 * M * ε + 2 * ε + M * (K : ℝ) * β + M * ((r₀ + s₀ : ℕ) : ℝ) * β) ≤
        liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F := by
      have h := liminf_le_liminf (hwindow.mono fun _ h ↦ h.1)
        htend_lo.isBoundedUnder_ge hbd_match.2.2.2
      rw [htend_lo.liminf_eq] at h
      linarith
    linarith
  have hfinal : α ≤ 8 * M * ε + 4 * ε := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set C : ℝ := 2 * M * (K : ℝ) + 2 * M * ((r₀ + s₀ : ℕ) : ℝ) + 1
    have hC : 0 < C := by positivity
    set β : ℝ := min (a / 2) (δ / C)
    have hβ_pos : 0 < β := lt_min (half_pos ha_pos) (div_pos hδ hC)
    have hβ_lt_a : β < a := (min_le_left _ _).trans_lt (half_lt_self ha_pos)
    have hβ_le : β ≤ δ / C := min_le_right _ _
    have hstep := hbeta_bound β hβ_pos hβ_lt_a
    have hCβ : 2 * M * (K : ℝ) * β + 2 * M * ((r₀ + s₀ : ℕ) : ℝ) * β ≤ δ := by
      have h1 : 2 * M * (K : ℝ) * β + 2 * M * ((r₀ + s₀ : ℕ) : ℝ) * β ≤ C * β := by
        simp only [C]; nlinarith
      have h2 : C * β ≤ δ := by rwa [le_div_iff₀' hC] at hβ_le
      exact h1.trans h2
    linarith
  have hhalf : 8 * M * ε + 4 * ε = α / 2 := by
    simp only [ε]
    field_simp [show (8 + 16 * M : ℝ) ≠ 0 by positivity]
    ring
  linarith

/-- **Theorem 4.2**: Let `(X, T)` be a topological dynamical system on a compact metric space.
If `x, y ∈ X` are uniformly generic points, then `BF(x, y)` exists (`HasBF T x y`, i.e.,
`upperBF T x y = lowerBF T x y`). -/
theorem hasBF_of_isUniformlyGenericPt {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} {x y : X}
    (hx : IsUniformlyGenericPt T x) (hy : IsUniformlyGenericPt T y) :
    HasBF T x y := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μx, hμx⟩ := isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure.mp hx
  obtain ⟨μy, hμy⟩ := isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure.mp hy
  rw [hasBF_iff, upperBF_def, lowerBF_def]
  exact limsup_eq_liminf_orbitMatchAvg_of_tendsto_empirical tendsto_sub_banachIntervalFilter hμx hμy

/-- Cesàro generic-point analog (Zheng and Zheng [14]): if `x, y ∈ X` are generic points on a
compact metric space, then `F(x, y)` exists (`HasF T x y`, i.e., `upperF T x y = lowerF T x y`). -/
theorem hasF_of_isGenericPt {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} {x y : X}
    (hx : IsGenericPt T x) (hy : IsGenericPt T y) :
    HasF T x y := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μx, hμx⟩ := isGenericPt_iff_exists_tendsto_banachEmpiricalMeasure.mp hx
  obtain ⟨μy, hμy⟩ := isGenericPt_iff_exists_tendsto_banachEmpiricalMeasure.mp hy
  let F : Filter (ℕ × ℕ) := Filter.map (fun n : ℕ ↦ (1, n + 1)) atTop
  have hF_len : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) F atTop := by
    rw [tendsto_map'_iff]
    exact tendsto_id.congr fun n ↦ (Nat.add_sub_cancel n 1).symm
  have hμx' : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) F (𝓝 μx) := by
    rwa [tendsto_map'_iff]
  have hμy' : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 y) F (𝓝 μy) := by
    rwa [tendsto_map'_iff]
  have heq := limsup_eq_liminf_orbitMatchAvg_of_tendsto_empirical hF_len hμx' hμy'
  rw [hasF_iff, upperF_def, lowerF_def]
  simpa only [F, Filter.limsup_eq, Filter.liminf_eq, Filter.eventually_map] using heq
end Theorem42

end Papers.arxiv_2401_09744
