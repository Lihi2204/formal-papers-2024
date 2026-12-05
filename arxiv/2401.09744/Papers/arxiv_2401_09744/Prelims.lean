module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.Defs

import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Measure-Theoretic Preliminaries for Weak Banach Mean Equicontinuity

This module proves the Section 2 measure-theoretic results of Yang and Huang, *A note on weak
Banach mean equicontinuity* (`arXiv:2401.09744v1`):

1. **Generated measure sets (`banachMeasureSet`)**: nonemptiness (`banachMeasureSet_nonempty`),
   `T`-invariance (`measurePreserving_of_mem_banachMeasureSet`), sequential cluster-point
   characterization (`mem_banachMeasureSet_iff_exists_seq`), and equivalence between uniform
   genericity and singleton generated measure set
   (`tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton`,
   `isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure`,
   `isUniformlyGenericPt_iff_exists_banachMeasureSet_eq_singleton`).
2. **Lemma 2.2**: Portmanteau inequalities for uniformly generic points
   (`le_liminf_banachTimeAvg_indicator_of_isOpen`,
   `limsup_banachTimeAvg_indicator_le_of_isClosed`).
3. **Lemma 2.3**: Finite pairwise disjoint small-diameter closed and open approximations of
   Borel probability measures on compact metric spaces
   (`exists_disjoint_closed_diam_le`, `exists_disjoint_open_diam_le`).

## Main declarations

- `Papers.arxiv_2401_09744.banachMeasureSet_nonempty`,
  `Papers.arxiv_2401_09744.measurePreserving_of_mem_banachMeasureSet`,
  `Papers.arxiv_2401_09744.mem_banachMeasureSet_iff_exists_seq`,
  `Papers.arxiv_2401_09744.tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton`,
  `Papers.arxiv_2401_09744.isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure`,
  `Papers.arxiv_2401_09744.isUniformlyGenericPt_iff_exists_banachMeasureSet_eq_singleton`.
- `Papers.arxiv_2401_09744.le_liminf_banachTimeAvg_indicator_of_isOpen`,
  `Papers.arxiv_2401_09744.limsup_banachTimeAvg_indicator_le_of_isClosed` (Lemma 2.2).
- `Papers.arxiv_2401_09744.exists_disjoint_closed_diam_le`,
  `Papers.arxiv_2401_09744.exists_disjoint_open_diam_le` (Lemma 2.3).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 2:
- Section 2.2 (`main.tex:240-252`): `banachMeasureSet_nonempty`,
  `measurePreserving_of_mem_banachMeasureSet`, `mem_banachMeasureSet_iff_exists_seq`,
  `isUniformlyGenericPt_iff_exists_banachMeasureSet_eq_singleton`.
- Lemma 2.2 (`main.tex:272-276`): `le_liminf_banachTimeAvg_indicator_of_isOpen`,
  `limsup_banachTimeAvg_indicator_le_of_isClosed`.
- Lemma 2.3 (`main.tex:280-288`): `exists_disjoint_closed_diam_le`,
  `exists_disjoint_open_diam_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2401_09744

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### 1. Properties of `banachMeasureSet` and uniform genericity -/

section MeasureSet

/-- On a compact metric space, `banachMeasureSet T x` is nonempty. -/
theorem banachMeasureSet_nonempty (T : X → X) (x : X) :
    (banachMeasureSet T x).Nonempty := by
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) (f := banachIntervalFilter)
    (by simp)
  exact ⟨μ, mem_banachMeasureSet_iff.mpr hμ⟩

/-- On a compact metric space, every measure `μ ∈ banachMeasureSet T x` is `T`-invariant. -/
theorem measurePreserving_of_mem_banachMeasureSet {T : X → X} (hT : Continuous T) {x : X}
    {μ : ProbabilityMeasure X} (hμ : μ ∈ banachMeasureSet T x) :
    MeasurePreserving T (μ : Measure X) (μ : Measure X) := by
  rw [mem_banachMeasureSet_iff] at hμ
  have hint : ∀ g : X →ᵇ ℝ, ∫ y, (g ∘ T) y ∂(μ : Measure X) = ∫ y, g y ∂(μ : Measure X) := by
    intro g
    refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hμ ?_
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    have hbd : ∀ᶠ p : ℕ × ℕ in banachIntervalFilter,
        ‖(∫ y, (g ∘ T) y ∂(banachEmpiricalMeasure T p.1 p.2 x : Measure X)) -
          ∫ y, g y ∂(banachEmpiricalMeasure T p.1 p.2 x : Measure X)‖ ≤
          (2 * C) / ((p.2 - p.1 : ℕ) : ℝ) := by
      filter_upwards [eventually_fst_lt_snd_banachIntervalFilter] with p hp
      rw [integral_banachEmpiricalMeasure T hp x (g ∘ T),
        integral_banachEmpiricalMeasure T hp x g, banachTimeAvg_def, banachTimeAvg_def, ← sub_div]
      have htel : ∑ k ∈ Finset.Ico p.1 p.2, g (T (T^[k] x)) -
          ∑ k ∈ Finset.Ico p.1 p.2, g (T^[k] x) = g (T^[p.2] x) - g (T^[p.1] x) := by
        have h1 : ∀ k, g (T (T^[k] x)) = g (T^[k + 1] x) := fun k ↦
          congrArg g (Function.iterate_succ_apply' T k x).symm
        simp_rw [h1]
        have hshift : ∑ k ∈ Finset.Ico p.1 p.2, g (T^[k + 1] x) =
            ∑ k ∈ Finset.Ico (p.1 + 1) (p.2 + 1), g (T^[k] x) := by
          refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro a _ b _ h; dsimp at h; omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_Ico] at hk
            exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
          · intro _ _; rfl
        rw [hshift]
        have hp1 : p.1 + 1 ≤ p.2 := hp
        rw [show Finset.Ico (p.1 + 1) (p.2 + 1) =
            insert p.2 (Finset.Ico (p.1 + 1) p.2) by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        rw [show Finset.Ico p.1 p.2 = insert p.1 (Finset.Ico (p.1 + 1) p.2) by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      have hpos : (0 : ℝ) < (p.2 - p.1 : ℕ) := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply, htel, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      calc
        |g (T^[p.2] x) - g (T^[p.1] x)| ≤ |g (T^[p.2] x)| + |g (T^[p.1] x)| := abs_sub _ _
        _ ≤ C + C := add_le_add
            (by simpa [Real.norm_eq_abs] using hC (T^[p.2] x) (mem_univ _))
            (by simpa [Real.norm_eq_abs] using hC (T^[p.1] x) (mem_univ _))
        _ = 2 * C := by ring
    exact squeeze_zero_norm' hbd
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp tendsto_sub_banachIntervalFilter))
  refine ⟨hT.measurable, ?_⟩
  have : ((μ : Measure X).map T).Regular := by
    have : ((μ : Measure X).map T).InnerRegularCompactLTTop :=
      Measure.InnerRegularCompactLTTop.map_of_continuous hT
    infer_instance
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  rw [integral_map hT.aemeasurable (f := (g : X → ℝ)) g.continuous.aestronglyMeasurable]
  exact hint g.toBoundedContinuousFunction

/-- On a compact metric space, `μ ∈ banachMeasureSet T x` if and only if there exist sequences
`m_r, n_r : ℕ → ℕ` with `n_r - m_r → +∞` such that `banachEmpiricalMeasure T (m_r) (n_r) x → μ`. -/
lemma mem_banachMeasureSet_iff_exists_seq {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    μ ∈ banachMeasureSet T x ↔
      ∃ m n : ℕ → ℕ, Tendsto (fun r ↦ n r - m r) atTop atTop ∧
        Tendsto (fun r ↦ banachEmpiricalMeasure T (m r) (n r) x) atTop (𝓝 μ) := by
  rw [mem_banachMeasureSet_iff]
  constructor
  · intro hμ
    obtain ⟨U, hU⟩ := (𝓝 μ).exists_antitone_basis
    have hex : ∀ r : ℕ, ∃ p : ℕ × ℕ, r ≤ p.2 - p.1 ∧ banachEmpiricalMeasure T p.1 p.2 x ∈ U r := by
      intro r
      have hfreq : ∃ᶠ p : ℕ × ℕ in banachIntervalFilter,
          banachEmpiricalMeasure T p.1 p.2 x ∈ U r :=
        mapClusterPt_iff_frequently.mp hμ (U r) (hU.mem r)
      obtain ⟨m, n, hlen, hmem⟩ := frequently_banachIntervalFilter.mp hfreq r
      exact ⟨(m, n), hlen, hmem⟩
    choose p hp_len hp_mem using hex
    refine ⟨fun r ↦ (p r).1, fun r ↦ (p r).2, tendsto_atTop_mono hp_len tendsto_id, ?_⟩
    exact hU.tendsto hp_mem
  · rintro ⟨m, n, hmn, htend⟩
    exact MapClusterPt.of_comp (tendsto_pair_banachIntervalFilter hmn) htend.mapClusterPt

/-- On a compact metric space, `banachEmpiricalMeasure T p.1 p.2 x` converges to `μ` along
`banachIntervalFilter` if and only if `banachMeasureSet T x = {μ}`. -/
theorem tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton {T : X → X} {x : X}
    {μ : ProbabilityMeasure X} :
    Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) banachIntervalFilter (𝓝 μ) ↔
      banachMeasureSet T x = {μ} := by
  constructor
  · intro htend
    ext ν
    rw [mem_banachMeasureSet_iff, mem_singleton_iff]
    constructor
    · intro hcl
      rw [mapClusterPt_iff_ultrafilter] at hcl
      obtain ⟨U, hUle, hUν⟩ := hcl
      exact tendsto_nhds_unique hUν (htend.mono_left hUle)
    · rintro rfl
      exact htend.mapClusterPt
  · intro hsing
    refine tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ ?_
    have hmem : ν ∈ ({μ} : Set (ProbabilityMeasure X)) :=
      hsing ▸ (mem_banachMeasureSet_iff.mpr hν)
    exact mem_singleton_iff.mp hmem

/-- General filter equivalence: along any nontrivial filter `F ≤ banachIntervalFilter`, every
continuous observable has convergent window time averages at `x` if and only if
`banachEmpiricalMeasure T p.1 p.2 x` converges along `F` to some `μ : ProbabilityMeasure X`. -/
theorem forall_tendsto_banachTimeAvg_iff_exists_tendsto_banachEmpiricalMeasure
    {F : Filter (ℕ × ℕ)} [NeBot F] (hF : F ≤ banachIntervalFilter) {T : X → X} {x : X} :
    (∀ f : C(X, ℝ), ∃ c : ℝ,
      Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) F (𝓝 c)) ↔
      ∃ μ : ProbabilityMeasure X,
        Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) F (𝓝 μ) := by
  constructor
  · intro hx
    obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_mapClusterPt
      (u := fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) (f := F) (by simp)
    refine ⟨μ, tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ ?_⟩
    refine ProbabilityMeasure.eq_of_forall_integral_eq fun g ↦ ?_
    obtain ⟨c, hc⟩ := hx g.toContinuousMap
    have hg_int : ∀ ρ : ProbabilityMeasure X,
        MapClusterPt ρ F (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) →
        ∫ y, g y ∂(ρ : Measure X) = c := by
      intro ρ hρ
      rw [mapClusterPt_iff_ultrafilter] at hρ
      obtain ⟨U, hUle, hUρ⟩ := hρ
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUρ) g
      have h1' : Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T g.toContinuousMap p.1 p.2 x)
          U (𝓝 (∫ y, g y ∂(ρ : Measure X))) := by
        refine h1.congr' ?_
        filter_upwards [hUle (hF eventually_fst_lt_snd_banachIntervalFilter)] with p hp
        exact integral_banachEmpiricalMeasure T hp x g
      exact tendsto_nhds_unique h1' (hc.mono_left hUle)
    exact (hg_int ν hν).trans (hg_int μ hμ).symm
  · rintro ⟨μ, hμ⟩ f
    refine ⟨∫ y, f y ∂(μ : Measure X), ?_⟩
    let fb : X →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact X ℝ f
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) fb
    refine h1.congr' ?_
    filter_upwards [hF eventually_fst_lt_snd_banachIntervalFilter] with p hp
    exact integral_banachEmpiricalMeasure T hp x f

/-- On a compact metric space, `x` is uniformly generic if and only if
`banachEmpiricalMeasure T p.1 p.2 x` converges along `banachIntervalFilter` to some `μ`. -/
theorem isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure {T : X → X} {x : X} :
    IsUniformlyGenericPt T x ↔
      ∃ μ : ProbabilityMeasure X,
        Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x)
          banachIntervalFilter (𝓝 μ) := by
  rw [isUniformlyGenericPt_iff]
  exact forall_tendsto_banachTimeAvg_iff_exists_tendsto_banachEmpiricalMeasure le_rfl

/-- On a compact metric space, `x` is a generic point if and only if
`banachEmpiricalMeasure T 1 (n + 1) x` converges as `n → ∞` to some `μ`. -/
theorem isGenericPt_iff_exists_tendsto_banachEmpiricalMeasure {T : X → X} {x : X} :
    IsGenericPt T x ↔
      ∃ μ : ProbabilityMeasure X,
        Tendsto (fun n : ℕ ↦ banachEmpiricalMeasure T 1 (n + 1) x) atTop (𝓝 μ) := by
  have hF : Filter.map (fun n : ℕ ↦ (1, n + 1)) atTop ≤ banachIntervalFilter :=
    tendsto_one_pair_banachIntervalFilter
  have heq := forall_tendsto_banachTimeAvg_iff_exists_tendsto_banachEmpiricalMeasure
    (T := T) (x := x) hF
  simp only [tendsto_map'_iff, Function.comp_def] at heq
  simpa only [isGenericPt_iff, cesaroTimeAvg_def] using heq

/-- On a compact metric space, `x` is uniformly generic if and only if `banachMeasureSet T x` is a
singleton. -/
theorem isUniformlyGenericPt_iff_exists_banachMeasureSet_eq_singleton {T : X → X} {x : X} :
    IsUniformlyGenericPt T x ↔ ∃ μ : ProbabilityMeasure X, banachMeasureSet T x = {μ} := by
  rw [isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure]
  exact exists_congr fun _ ↦ tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton

end MeasureSet

/-! ### 2. Lemma 2.2: Portmanteau inequalities for uniformly generic points -/

section Lemma22

omit [CompactSpace X] in
/-- **Lemma 2.2 (open-set part)**: If `x` is uniformly generic and generates `μ`, then for every
open set `U ⊆ X`,
$\liminf_{n - m \to +\infty} \frac{1}{n - m} \sum_{k=m}^{n-1} \chi_U(T^k x) \ge \mu(U)$. -/
theorem le_liminf_banachTimeAvg_indicator_of_isOpen {T : X → X} {x : X} {μ : ProbabilityMeasure X}
    (hx : x ∈ uniformBasin T μ) {U : Set X} (hU : IsOpen U) :
    ((μ : Measure X) U).toReal ≤
      liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x) banachIntervalFilter := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (mem_uniformBasin_iff.mp hx) hU
  have heq : liminf (fun p : ℕ × ℕ ↦ (banachEmpiricalMeasure T p.1 p.2 x : Measure X) U)
        banachIntervalFilter =
      liminf (fun p : ℕ × ℕ ↦
        ENNReal.ofReal (banachTimeAvg T (U.indicator 1) p.1 p.2 x)) banachIntervalFilter := by
    refine liminf_congr ?_
    filter_upwards [eventually_fst_lt_snd_banachIntervalFilter] with p hp
    have hreal := banachEmpiricalMeasure_apply_real T hp x hU.measurableSet
    rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hnn : ∀ p : ℕ × ℕ, 0 ≤ banachTimeAvg T (U.indicator 1) p.1 p.2 x :=
    fun p ↦ (banachTimeAvg_indicator_mem_Icc T U p.1 p.2 x).1
  have hliminf_nn : 0 ≤ liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x)
      banachIntervalFilter :=
    le_liminf_of_le (isBoundedUnder_banachTimeAvg_indicator T U x).2.2.2 (Eventually.of_forall hnn)
  have hcomp : ENNReal.ofReal
      (liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x) banachIntervalFilter) =
      liminf (fun p : ℕ × ℕ ↦ ENNReal.ofReal (banachTimeAvg T (U.indicator 1) p.1 p.2 x))
        banachIntervalFilter :=
    Monotone.map_liminf_of_continuousAt (f := ENNReal.ofReal)
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x)
      ENNReal.continuous_ofReal.continuousAt
      (isBoundedUnder_banachTimeAvg_indicator T U x).2.2.2
      (isBoundedUnder_banachTimeAvg_indicator T U x).2.1
  rw [← ENNReal.ofReal_le_ofReal_iff hliminf_nn, ENNReal.ofReal_toReal (measure_ne_top _ _),
    hcomp, ← heq]
  exact hport

omit [CompactSpace X] in
/-- **Lemma 2.2 (closed-set part)**: If `x` is uniformly generic and generates `μ`, then for every
closed set `V ⊆ X`,
$\limsup_{n - m \to +\infty} \frac{1}{n - m} \sum_{k=m}^{n-1} \chi_V(T^k x) \le \mu(V)$. -/
theorem limsup_banachTimeAvg_indicator_le_of_isClosed {T : X → X} {x : X}
    {μ : ProbabilityMeasure X} (hx : x ∈ uniformBasin T μ) {V : Set X} (hV : IsClosed V) :
    limsup (fun p : ℕ × ℕ ↦ banachTimeAvg T (V.indicator 1) p.1 p.2 x) banachIntervalFilter ≤
      ((μ : Measure X) V).toReal := by
  have hport :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (mem_uniformBasin_iff.mp hx) hV
  have heq : limsup (fun p : ℕ × ℕ ↦ (banachEmpiricalMeasure T p.1 p.2 x : Measure X) V)
        banachIntervalFilter =
      limsup (fun p : ℕ × ℕ ↦
        ENNReal.ofReal (banachTimeAvg T (V.indicator 1) p.1 p.2 x)) banachIntervalFilter := by
    refine limsup_congr ?_
    filter_upwards [eventually_fst_lt_snd_banachIntervalFilter] with p hp
    have hreal := banachEmpiricalMeasure_apply_real T hp x hV.measurableSet
    rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcomp : ENNReal.ofReal
      (limsup (fun p : ℕ × ℕ ↦ banachTimeAvg T (V.indicator 1) p.1 p.2 x) banachIntervalFilter) =
      limsup (fun p : ℕ × ℕ ↦ ENNReal.ofReal (banachTimeAvg T (V.indicator 1) p.1 p.2 x))
        banachIntervalFilter :=
    Monotone.map_limsup_of_continuousAt (f := ENNReal.ofReal)
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (V.indicator 1) p.1 p.2 x)
      ENNReal.continuous_ofReal.continuousAt
      (isBoundedUnder_banachTimeAvg_indicator T V x).1
      (isBoundedUnder_banachTimeAvg_indicator T V x).2.2.1
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), hcomp, ← heq]
  exact hport

end Lemma22

/-! ### 3. Lemma 2.3: Disjoint small-diameter closed and open approximations -/

section Lemma23

/-- **Lemma 2.3 (closed sets)**: For every Borel probability measure `μ` on a compact metric space
`X` and every `ε > 0`, there exist finitely many pairwise disjoint closed sets `Λ_1, ..., Λ_{k₀}`
with `μ(⋃_k Λ_k) ≥ 1 - ε` and `diam(Λ_k) ≤ ε` for all `k`. -/
theorem exists_disjoint_closed_diam_le (μ : ProbabilityMeasure X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k₀ : ℕ) (Λ : Fin k₀ → Set X),
      (∀ k, IsClosed (Λ k)) ∧
      (Pairwise fun i j ↦ Disjoint (Λ i) (Λ j)) ∧
      (∀ k, Metric.diam (Λ k) ≤ ε) ∧
      1 - ε ≤ ((μ : Measure X) (⋃ k, Λ k)).toReal := by
  classical
  rcases isEmpty_or_nonempty X with hE | hNE
  · exfalso
    have h1 : (μ : Measure X) Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (ε / 2))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩)
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let B : Fin s.card → Set X := fun i ↦ Metric.ball (e i).1 (ε / 2)
  let P : Fin s.card → Set X := fun i ↦ B i \ ⋃ (j : Fin s.card) (_ : j < i), B j
  have hP_meas : ∀ i, MeasurableSet (P i) := fun i ↦
    Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦ by
    change Disjoint (P i) (P j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzj.2 (mem_iUnion₂.mpr ⟨i, hlt, hzi.1⟩)
    · exact hzi.2 (mem_iUnion₂.mpr ⟨j, hgt, hzj.1⟩)
  have hP_union : ⋃ i, P i = Set.univ := by
    refine eq_univ_iff_forall.mpr fun z ↦ ?_
    let S : Finset (Fin s.card) := Finset.univ.filter fun i ↦ z ∈ B i
    have hSne : S.Nonempty := by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hs (mem_univ z))
      exact ⟨e.symm ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [B] using hzy⟩⟩
    let i₀ := S.min' hSne
    refine mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun hlt ↦ ?_⟩
    obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.mp hlt
    exact (not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩))) hji
  have hP_diam : ∀ i, Metric.diam (P i) ≤ ε := fun i ↦ by
    refine (Metric.diam_mono Set.sdiff_subset Metric.isBounded_ball).trans ?_
    exact (Metric.diam_ball (half_pos hε).le).trans_eq (by ring)
  have hcard_pos : 0 < s.card := by
    obtain ⟨x₀⟩ := hNE
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hs (mem_univ x₀))
    exact Finset.card_pos.mpr ⟨y, hy⟩
  have hδ : 0 < ε / (s.card : ℝ) := div_pos hε (Nat.cast_pos.mpr hcard_pos)
  have hK : ∀ i : Fin s.card, ∃ K : Set X, K ⊆ P i ∧ IsClosed K ∧
      ((μ : Measure X) (P i)).toReal - ε / (s.card : ℝ) ≤ ((μ : Measure X) K).toReal := by
    intro i
    have hinner : (μ : Measure X) (P i) =
        ⨆ (K : Set X) (_ : K ⊆ P i) (_ : IsCompact K), (μ : Measure X) K :=
      (hP_meas i).measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)
    by_cases hzero : ((μ : Measure X) (P i)).toReal ≤ ε / (s.card : ℝ)
    · exact ⟨∅, empty_subset _, isClosed_empty, by simp; linarith⟩
    · push Not at hzero
      set t : ℝ := ((μ : Measure X) (P i)).toReal - ε / (s.card : ℝ)
      have ht_pos : 0 < t := by linarith
      have ht_lt : t < ((μ : Measure X) (P i)).toReal := by linarith
      have hlt : ENNReal.ofReal t < (μ : Measure X) (P i) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure X) (P i))]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht_pos ht_lt)).mpr ht_lt
      have hlt' : ENNReal.ofReal t <
          ⨆ (K : Set X) (_ : K ⊆ P i) (_ : IsCompact K), (μ : Measure X) K := by
        rwa [← hinner]
      obtain ⟨K, hKP, hKc, hKlt⟩ := by
        simpa only [lt_iSup_iff] using hlt'
      refine ⟨K, hKP, hKc.isClosed, ?_⟩
      have hle := ENNReal.toReal_mono (measure_ne_top _ _) hKlt.le
      rwa [ENNReal.toReal_ofReal ht_pos.le] at hle
  choose Λ hΛ_sub hΛ_cl hΛ_meas using hK
  refine ⟨s.card, Λ, hΛ_cl, fun i j hij ↦ (hP_disj hij).mono (hΛ_sub i) (hΛ_sub j),
    fun i ↦ (Metric.diam_mono (hΛ_sub i) (isCompact_univ.isBounded.subset (subset_univ _))).trans
      (hP_diam i), ?_⟩
  have hsum_P : ∑ i : Fin s.card, ((μ : Measure X) (P i)).toReal = 1 := by
    have h1 : (μ : Measure X) (⋃ i, P i) = ∑ i : Fin s.card, (μ : Measure X) (P i) := by
      rw [measure_iUnion hP_disj hP_meas, tsum_fintype]
    rw [hP_union, measure_univ] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)] at h2
    exact h2.symm
  have hsum_Λ : ((μ : Measure X) (⋃ i, Λ i)).toReal =
      ∑ i : Fin s.card, ((μ : Measure X) (Λ i)).toReal := by
    rw [measure_iUnion (fun i j hij ↦ (hP_disj hij).mono (hΛ_sub i) (hΛ_sub j))
      (fun i ↦ (hΛ_cl i).measurableSet), tsum_fintype,
      ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
  rw [hsum_Λ]
  calc
    1 - ε = ∑ i : Fin s.card, (((μ : Measure X) (P i)).toReal - ε / (s.card : ℝ)) := by
      rw [Finset.sum_sub_distrib, hsum_P, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcard_pos.ne')]
    _ ≤ ∑ i : Fin s.card, ((μ : Measure X) (Λ i)).toReal :=
      Finset.sum_le_sum fun i _ ↦ hΛ_meas i

/-- **Lemma 2.3 (open sets)**: For every Borel probability measure `μ` on a compact metric space
`X` and every `ε > 0`, there exist finitely many pairwise disjoint open sets `V_1, ..., V_{s₀}`
with `μ(⋃_s V_s) ≥ 1 - ε` and `diam(V_s) ≤ ε` for all `s`. -/
theorem exists_disjoint_open_diam_le (μ : ProbabilityMeasure X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s₀ : ℕ) (V : Fin s₀ → Set X),
      (∀ s, IsOpen (V s)) ∧
      (Pairwise fun i j ↦ Disjoint (V i) (V j)) ∧
      (∀ s, Metric.diam (V s) ≤ ε) ∧
      1 - ε ≤ ((μ : Measure X) (⋃ s, V s)).toReal := by
  classical
  obtain ⟨k₀, Λ, hΛ_cl, hΛ_disj, hΛ_diam, hΛ_meas⟩ :=
    exists_disjoint_closed_diam_le μ (half_pos hε)
  have hsep : ∀ i j : Fin k₀, i ≠ j →
      ∃ r > 0, Disjoint (Metric.thickening r (Λ i)) (Metric.thickening r (Λ j)) := by
    intro i j hij
    rcases (Λ i).eq_empty_or_nonempty with hi | hi
    · exact ⟨1, one_pos, by simp [hi]⟩
    rcases (Λ j).eq_empty_or_nonempty with hj | hj
    · exact ⟨1, one_pos, by simp [hj]⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ :=
      ((hΛ_cl i).isCompact.prod (hΛ_cl j).isCompact).exists_isMinOn (hi.prod hj)
        continuous_dist.continuousOn
    have hab : 0 < dist a b := dist_pos.mpr fun h ↦
      Set.disjoint_left.mp (hΛ_disj hij) ha (h ▸ hb)
    refine ⟨dist a b / 2, half_pos hab, Set.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
    rw [Metric.mem_thickening_iff] at hxi hxj
    obtain ⟨u, hu, hxu⟩ := hxi
    obtain ⟨v, hv, hxv⟩ := hxj
    have huv : dist a b ≤ dist u v := hmin (Set.mk_mem_prod hu hv)
    linarith [dist_triangle_left u v x]
  let pairs : Finset (Fin k₀ × Fin k₀) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hrad_pair : ∀ p ∈ pairs,
      ∃ r > 0, Disjoint (Metric.thickening r (Λ p.1)) (Metric.thickening r (Λ p.2)) :=
    fun p hp ↦ hsep p.1 p.2 (Finset.mem_filter.mp hp).2
  choose rpair hrpair_pos hrpair_disj using hrad_pair
  let fpair : Fin k₀ × Fin k₀ → ℝ := fun p ↦ if hp : p ∈ pairs then rpair p hp else 1
  let r₀ : ℝ :=
    if hne : pairs.Nonempty then min (ε / 4) (pairs.inf' hne fpair) else ε / 4
  have hr₀_pos : 0 < r₀ := by
    by_cases hne : pairs.Nonempty
    · rw [show r₀ = min (ε / 4) (pairs.inf' hne fpair) from dite_eq_left hne, lt_min_iff]
      refine ⟨by linarith, (Finset.lt_inf'_iff hne).mpr fun p hp ↦ ?_⟩
      simpa [fpair, dite_eq_left hp] using hrpair_pos p hp
    · rw [show r₀ = ε / 4 from dite_eq_right hne]
      linarith
  have hr₀_le_eps : r₀ ≤ ε / 4 := by
    by_cases hne : pairs.Nonempty
    · rw [show r₀ = min (ε / 4) (pairs.inf' hne fpair) from dite_eq_left hne]
      exact min_le_left _ _
    · rw [show r₀ = ε / 4 from dite_eq_right hne]
  refine ⟨k₀, fun i ↦ Metric.thickening r₀ (Λ i), fun i ↦ Metric.isOpen_thickening,
    fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hne : pairs.Nonempty := ⟨(i, j), hmem⟩
    have hle : r₀ ≤ rpair (i, j) hmem := by
      rw [show r₀ = min (ε / 4) (pairs.inf' hne fpair) from dite_eq_left hne]
      refine (min_le_right _ _).trans ?_
      have hinf : pairs.inf' hne fpair ≤ fpair (i, j) := Finset.inf'_le fpair hmem
      rwa [show fpair (i, j) = rpair (i, j) hmem from dite_eq_left hmem] at hinf
    exact (hrpair_disj (i, j) hmem).mono (Metric.thickening_mono hle _)
      (Metric.thickening_mono hle _)
  · refine Metric.diam_le_of_forall_dist_le hε.le fun x hx y hy ↦ ?_
    rw [Metric.mem_thickening_iff] at hx hy
    obtain ⟨u, hu, hxu⟩ := hx
    obtain ⟨v, hv, hyv⟩ := hy
    have huv : dist u v ≤ ε / 2 :=
      (Metric.dist_le_diam_of_mem (hΛ_cl i).isCompact.isBounded hu hv).trans (hΛ_diam i)
    have htri : dist x y ≤ dist x u + dist u v + dist v y := by
      linarith [dist_triangle x u y, dist_triangle u v y]
    rw [dist_comm v y] at htri
    linarith
  · have hsub : (⋃ i, Λ i) ⊆ (⋃ i, Metric.thickening r₀ (Λ i)) :=
      iUnion_mono fun i ↦ Metric.self_subset_thickening hr₀_pos (Λ i)
    have hmono : ((μ : Measure X) (⋃ i, Λ i)).toReal ≤
        ((μ : Measure X) (⋃ i, Metric.thickening r₀ (Λ i))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    linarith

end Lemma23

end Papers.arxiv_2401_09744
