module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2401_09744.Pseudometrics

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Densities, Time Averages, Empirical Measures, and Uniformly Generic Points

This module formalizes the Section 2 objects and canonical subset-density characterizations of Yang
and Huang, *A note on weak Banach mean equicontinuity* (`arXiv:2401.09744v1`), building on
`Pseudometrics.lean`:

1. **Subset densities on canonical `PaperLib` carriers (Section 2.1)**:
   - Reuses `Dynamics.upperNaturalDensity`, `ProbabilityTheory.lowerAsymptoticDensity`,
     `ProbabilityTheory.HasAsymptoticDensity`, and `Dynamics.upperBanachDensityNat`, proving the
     Section 2.1 `banachIntervalFilter` `limsup` characterization
     `upperBanachDensityNat_eq_limsup_banachIntervalFilter` (and its `Finset.filter` form
     `upperBanachDensityNat_eq_limsup_card_filter_banachIntervalFilter`) together with
     `exists_hasAsymptoticDensity_iff_upperNaturalDensity_eq_lowerAsymptoticDensity` and
     `lowerAsymptoticDensity_le_upperNaturalDensity_le_upperBanachDensityNat`.
2. **Time averages and empirical measures (Section 2.2)**:
   - `banachTimeAvg`, `cesaroTimeAvg`, `banachEmpiricalMeasure`, `banachMeasureSet` ($M_{B,x}$).
   - `IsGenericPt`, `IsUniformlyGenericPt`, `uniformlyGenericSet` ($Q$).
   - `uniformTimeAvg` ($f_B^*$), `timeAvg` ($f^*$), and convergence-guarded continuity predicates
     `HasContinuousUniformTimeAvg`, `HasContinuousTimeAvg` (guarding `limUnder` against
     non-convergent orbits).
3. **Uniform basins and uniformly physical measures (Definition 2.1)**:
   - `uniformBasin` ($B(\mu)$), `IsUniformlyPhysicalMeasure`.

The measure-theoretic preliminary lemmas (Lemma 2.2 and Lemma 2.3) live in `Prelims.lean`.

## Main declarations

- `exists_hasAsymptoticDensity_iff_upperNaturalDensity_eq_lowerAsymptoticDensity`,
  `lowerAsymptoticDensity_le_upperNaturalDensity_le_upperBanachDensityNat`,
  `Papers.arxiv_2401_09744.upperBanachDensityNat_eq_limsup_banachIntervalFilter`,
  `Papers.arxiv_2401_09744.upperBanachDensityNat_eq_limsup_card_filter_banachIntervalFilter`.
- `Papers.arxiv_2401_09744.banachTimeAvg`, `Papers.arxiv_2401_09744.cesaroTimeAvg`,
  `Papers.arxiv_2401_09744.banachEmpiricalMeasure`, `Papers.arxiv_2401_09744.banachMeasureSet`,
  `Papers.arxiv_2401_09744.IsGenericPt`, `Papers.arxiv_2401_09744.IsUniformlyGenericPt`,
  `Papers.arxiv_2401_09744.uniformlyGenericSet`, `Papers.arxiv_2401_09744.uniformTimeAvg`,
  `Papers.arxiv_2401_09744.timeAvg`, `Papers.arxiv_2401_09744.HasContinuousUniformTimeAvg`,
  `Papers.arxiv_2401_09744.HasContinuousTimeAvg`, `Papers.arxiv_2401_09744.uniformBasin`,
  `Papers.arxiv_2401_09744.IsUniformlyPhysicalMeasure`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 2:
- Section 2.1 (`main.tex:216-230`): `Dynamics.upperNaturalDensity`,
  `ProbabilityTheory.lowerAsymptoticDensity`, `ProbabilityTheory.HasAsymptoticDensity`,
  `Dynamics.upperBanachDensityNat`,
  `exists_hasAsymptoticDensity_iff_upperNaturalDensity_eq_lowerAsymptoticDensity`,
  `lowerAsymptoticDensity_le_upperNaturalDensity_le_upperBanachDensityNat`,
  `upperBanachDensityNat_eq_limsup_banachIntervalFilter`,
  `upperBanachDensityNat_eq_limsup_card_filter_banachIntervalFilter`.
- Section 2.2 (`main.tex:232-254`): `banachEmpiricalMeasure`, `banachMeasureSet`, `IsGenericPt`,
  `IsUniformlyGenericPt`, `uniformlyGenericSet`, `uniformTimeAvg`, `timeAvg`,
  `HasContinuousUniformTimeAvg`, `HasContinuousTimeAvg`.
- Definition 2.1 (`main.tex:259-262`): `uniformBasin`, `IsUniformlyPhysicalMeasure`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2401_09744

section DensitiesAndMeasures

/-- Section 2.1 (`main.tex:223`): natural density $D(F)$ exists
(`ProbabilityTheory.HasAsymptoticDensity`) if and only if upper natural density equals lower
natural density: $\overline{D}(F) = \underline{D}(F)$. -/
theorem exists_hasAsymptoticDensity_iff_upperNaturalDensity_eq_lowerAsymptoticDensity
    (F : Set ℕ) :
    (∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity F d) ↔
      Dynamics.upperNaturalDensity F = ProbabilityTheory.lowerAsymptoticDensity F :=
  (ProbabilityTheory.exists_hasAsymptoticDensity_iff_lower_eq_upper F).trans eq_comm

/-- Section 2.1 (`main.tex:220-230`): $\underline{D}(F) \le \overline{D}(F) \le \overline{BD}(F)$
on canonical `PaperLib` subset-density carriers. -/
theorem lowerAsymptoticDensity_le_upperNaturalDensity_le_upperBanachDensityNat (F : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity F ≤ Dynamics.upperNaturalDensity F ∧
      Dynamics.upperNaturalDensity F ≤ Dynamics.upperBanachDensityNat F :=
  ⟨ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity F,
    Dynamics.upperNaturalDensity_le_upperBanachDensityNat F⟩

/-- Section 2.1 (`main.tex:228-230`): upper Banach density $\overline{BD}(F)$
(`Dynamics.upperBanachDensityNat`) equals the `limsup` along `banachIntervalFilter` of
$\#(F \cap [m, n-1]) / (n - m)$. -/
theorem upperBanachDensityNat_eq_limsup_banachIntervalFilter (F : Set ℕ) :
    Dynamics.upperBanachDensityNat F =
      limsup (fun p : ℕ × ℕ ↦ ((F ∩ Set.Ico p.1 p.2).ncard : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
        banachIntervalFilter := by
  let g : ℕ × ℕ → ℝ := fun p ↦ ((F ∩ Set.Ico p.1 p.2).ncard : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
  have hg_eq : ∀ p : ℕ × ℕ, 1 ≤ p.2 - p.1 →
      (F ∩ Set.Ico p.1 p.2).ncard = Dynamics.natIntervalCount F p.1 (p.2 - p.1) := by
    intro p hp
    rw [Dynamics.natIntervalCount_eq_ncard, show p.1 + (p.2 - p.1) = p.2 by omega]
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hg_le_one : ∀ p : ℕ × ℕ, g p ≤ 1 := by
    intro p
    rcases Nat.eq_zero_or_pos (p.2 - p.1) with h0 | hpos
    · simp [g, h0]
    · have hle : (F ∩ Set.Ico p.1 p.2).ncard ≤ p.2 - p.1 := by
        rw [hg_eq p hpos]
        exact Dynamics.natIntervalCount_le F p.1 (p.2 - p.1)
      have hden : (0 : ℝ) < (p.2 - p.1 : ℕ) := Nat.cast_pos.mpr hpos
      exact (div_le_one hden).mpr (Nat.cast_le.mpr hle)
  have hb_up : IsBoundedUnder (· ≤ ·) banachIntervalFilter g :=
    ⟨1, eventually_map.mpr (Eventually.of_forall hg_le_one)⟩
  have hb_lo : IsCoboundedUnder (· ≤ ·) banachIntervalFilter g :=
    ⟨0, fun a ha ↦ by
      rw [eventually_map] at ha
      obtain ⟨p, hp⟩ := ha.exists
      exact (hg_nonneg p).trans hp⟩
  refine le_antisymm ?_ ?_
  · have hchoose : ∀ n : ℕ, ∃ k : ℕ,
        Dynamics.upperBanachDensityNat F * ((n + 1 : ℕ) : ℝ) ≤
          (Dynamics.natIntervalCount F k (n + 1) : ℝ) := fun n ↦
      Dynamics.exists_natIntervalCount_ge_mul_upperBanachDensityNat (Nat.succ_pos n)
    choose k hk using hchoose
    let pair : ℕ → ℕ × ℕ := fun n ↦ (k n, k n + (n + 1))
    have hmap : Tendsto pair atTop banachIntervalFilter :=
      tendsto_pair_banachIntervalFilter
        ((tendsto_add_atTop_nat 1).congr fun n ↦ (Nat.add_sub_cancel_left (k n) (n + 1)).symm)
    have hpair_ge : ∀ n : ℕ, Dynamics.upperBanachDensityNat F ≤ g (pair n) := by
      intro n
      have hsub : (pair n).2 - (pair n).1 = n + 1 := Nat.add_sub_cancel_left (k n) (n + 1)
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hncard : (F ∩ Set.Ico (pair n).1 (pair n).2).ncard =
          Dynamics.natIntervalCount F (k n) (n + 1) := by
        simpa [pair, hsub] using hg_eq (pair n) (by omega)
      simp only [g, hncard, hsub]
      exact (le_div_iff₀ hpos).mpr (hk n)
    refine le_limsup_of_frequently_le ?_ hb_up
    rw [Filter.Frequently]
    intro hev
    obtain ⟨n, hn⟩ := (hmap.eventually hev).exists
    exact hn (hpair_ge n)
  · let h : ℕ × ℕ → ℝ := fun p ↦
      (Dynamics.maxNatIntervalCount F (p.2 - p.1) : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
    have htend : Tendsto h banachIntervalFilter (𝓝 (Dynamics.upperBanachDensityNat F)) :=
      (Dynamics.tendsto_maxNatIntervalCount_div F).comp tendsto_sub_banachIntervalFilter
    have hev_le : ∀ᶠ p : ℕ × ℕ in banachIntervalFilter, g p ≤ h p := by
      filter_upwards [tendsto_sub_banachIntervalFilter.eventually (eventually_ge_atTop 1)]
        with p hp
      simp only [g, h, hg_eq p hp]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Dynamics.natIntervalCount_le_maxNatIntervalCount F p.1 (p.2 - p.1)))
        (Nat.cast_nonneg _)
    exact (limsup_le_limsup hev_le hb_lo htend.isBoundedUnder_le).trans_eq htend.limsup_eq

/-- `Finset.filter` form of `upperBanachDensityNat_eq_limsup_banachIntervalFilter`
(`main.tex:228-230`). -/
theorem upperBanachDensityNat_eq_limsup_card_filter_banachIntervalFilter (F : Set ℕ)
    [DecidablePred (· ∈ F)] :
    Dynamics.upperBanachDensityNat F =
      limsup (fun p : ℕ × ℕ ↦
        (((Finset.Ico p.1 p.2).filter (· ∈ F)).card : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
        banachIntervalFilter := by
  rw [upperBanachDensityNat_eq_limsup_banachIntervalFilter]
  congr 1 with p
  have hcoe : (((Finset.Ico p.1 p.2).filter (· ∈ F) : Finset ℕ) : Set ℕ) =
      F ∩ Set.Ico p.1 p.2 := by
    ext j
    simp [and_comm]
  rw [← hcoe, Set.ncard_coe_finset]

/-- Window Birkhoff average $\frac{1}{n - m} \sum_{k=m}^{n-1} f(T^k x)$. -/
noncomputable def banachTimeAvg {X : Type*} (T : X → X) (f : X → ℝ) (m n : ℕ) (x : X) : ℝ :=
  (∑ k ∈ Finset.Ico m n, f (T^[k] x)) / (n - m : ℕ)

/-- Definitional equality for `banachTimeAvg`. -/
lemma banachTimeAvg_def {X : Type*} (T : X → X) (f : X → ℝ) (m n : ℕ) (x : X) :
    banachTimeAvg T f m n x = (∑ k ∈ Finset.Ico m n, f (T^[k] x)) / (n - m : ℕ) := by
  rfl

/-- Standard Birkhoff average $\frac{1}{n} \sum_{k=1}^{n} f(T^k x)$ used in Section 2.2. -/
noncomputable def cesaroTimeAvg {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  banachTimeAvg T f 1 (n + 1) x

/-- Definitional equality for `cesaroTimeAvg`. -/
lemma cesaroTimeAvg_def {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    cesaroTimeAvg T f n x = banachTimeAvg T f 1 (n + 1) x := by
  rfl

/-- On a compact space, `cesaroTimeAvg T f n x` and `birkhoffAverage ℝ T f n x` differ by
`O(1/n)`, so their difference tends to `0`. -/
lemma tendsto_cesaroTimeAvg_sub_birkhoffAverage {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x : X) :
    Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x - birkhoffAverage ℝ T f n x) atTop (𝓝 0) := by
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.Ico 1 (n + 1), f (T^[k] x) - birkhoffSum T f n x =
        f (T^[n] x) - f x := by
    intro n
    induction n with
    | zero => simp [birkhoffSum]
    | succ k ih =>
      rw [show Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), birkhoffSum_succ_apply]
      linarith
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hbd : ∀ᶠ n : ℕ in atTop,
      ‖cesaroTimeAvg T f n x - birkhoffAverage ℝ T f n x‖ ≤ (2 * C) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : cesaroTimeAvg T f n x - birkhoffAverage ℝ T f n x =
        (f (T^[n] x) - f x) / (n : ℝ) := by
      rw [cesaroTimeAvg_def, banachTimeAvg_def, birkhoffAverage, smul_eq_mul, inv_mul_eq_div,
        Nat.add_sub_cancel, ← sub_div, hsum n]
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hn']
    refine div_le_div_of_nonneg_right ?_ hn'.le
    calc
      |f (T^[n] x) - f x| ≤ |f (T^[n] x)| + |f x| := abs_sub _ _
      _ ≤ C + C := add_le_add
          (by simpa [Real.norm_eq_abs] using hC (T^[n] x) (mem_univ _))
          (by simpa [Real.norm_eq_abs] using hC x (mem_univ _))
      _ = 2 * C := by ring
  exact squeeze_zero_norm' hbd (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Window empirical measure $\frac{1}{n - m} \sum_{k=m}^{n-1} \delta_{T^k x}$ as a `Measure X`. -/
noncomputable def banachEmpiricalRaw {X : Type*} [MeasurableSpace X]
    (T : X → X) (m n : ℕ) (x : X) : Measure X :=
  ((n - m : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.Ico m n, Measure.dirac (T^[k] x)

/-- Evaluation of `banachEmpiricalRaw` on a measurable set `A`. -/
lemma banachEmpiricalRaw_apply {X : Type*} [MeasurableSpace X]
    (T : X → X) (m n : ℕ) (x : X) {A : Set X} (hA : MeasurableSet A) :
    banachEmpiricalRaw T m n x A =
      ((n - m : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico m n, A.indicator 1 (T^[k] x) := by
  simp [banachEmpiricalRaw, Measure.dirac_apply' _ hA]

/-- For `m < n`, `banachEmpiricalRaw T m n x` is a probability measure. -/
lemma isProbabilityMeasure_banachEmpiricalRaw {X : Type*} [MeasurableSpace X]
    (T : X → X) {m n : ℕ} (hmn : m < n) (x : X) :
    IsProbabilityMeasure (banachEmpiricalRaw T m n x) := by
  refine ⟨?_⟩
  rw [banachEmpiricalRaw_apply T m n x MeasurableSet.univ]
  have hpos : (n - m : ℕ) ≠ 0 := by omega
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)

/-- Window empirical measure $\frac{1}{n - m} \sum_{k=m}^{n-1} \delta_{T^k x}$ for `m < n`,
packaged as a `ProbabilityMeasure X` (defaulting to `Measure.dirac x` if `n ≤ m`). -/
noncomputable def banachEmpiricalMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) (m n : ℕ) (x : X) : ProbabilityMeasure X :=
  if h : m < n then
    ⟨banachEmpiricalRaw T m n x, isProbabilityMeasure_banachEmpiricalRaw T h x⟩
  else
    ⟨Measure.dirac x, inferInstance⟩

/-- Integration against `banachEmpiricalMeasure T m n x` equals `banachTimeAvg T f m n x`
whenever `m < n`. -/
lemma integral_banachEmpiricalMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : X → X) {m n : ℕ} (hmn : m < n) (x : X) (f : X → ℝ) :
    ∫ y, f y ∂(banachEmpiricalMeasure T m n x : Measure X) = banachTimeAvg T f m n x := by
  have hcoe : (banachEmpiricalMeasure T m n x : Measure X) = banachEmpiricalRaw T m n x := by
    simp [banachEmpiricalMeasure, hmn]
  rw [hcoe, banachEmpiricalRaw, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    banachTimeAvg_def, div_eq_inv_mul]

/-- Measure of a measurable set under `banachEmpiricalMeasure` equals the indicator window average
whenever `m < n`. -/
lemma banachEmpiricalMeasure_apply_real {X : Type*} [MeasurableSpace X]
    (T : X → X) {m n : ℕ} (hmn : m < n) (x : X) {A : Set X} (hA : MeasurableSet A) :
    ((banachEmpiricalMeasure T m n x : Measure X) A).toReal =
      banachTimeAvg T (A.indicator 1) m n x := by
  have hcoe : (banachEmpiricalMeasure T m n x : Measure X) = banachEmpiricalRaw T m n x := by
    simp [banachEmpiricalMeasure, hmn]
  rw [hcoe, banachEmpiricalRaw_apply T m n x hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, banachTimeAvg_def, div_eq_inv_mul]
  congr 1
  rw [ENNReal.toReal_sum (fun k _ ↦ by
    by_cases hk : T^[k] x ∈ A <;> simp [Set.indicator, hk])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : T^[k] x ∈ A <;> simp [Set.indicator, hk]

/-- The generated measure set $M_{B,x} \subseteq M(X)$: the set of weak-$*$ cluster points of
`banachEmpiricalMeasure T m n x` along `banachIntervalFilter`. -/
def banachMeasureSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (T : X → X) (x : X) : Set (ProbabilityMeasure X) :=
  {μ | MapClusterPt μ banachIntervalFilter (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x)}

/-- Definitional equality for `banachMeasureSet`. -/
lemma banachMeasureSet_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    banachMeasureSet T x =
      {μ | MapClusterPt μ banachIntervalFilter
        (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x)} := by
  rfl

/-- Membership in `banachMeasureSet`. -/
@[simp, grind =]
lemma mem_banachMeasureSet_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    μ ∈ banachMeasureSet T x ↔
      MapClusterPt μ banachIntervalFilter
        (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) := by
  rfl

/-- Section 2.2: `x ∈ X` is a generic point if for every `f ∈ C(X, ℝ)` the time average
`cesaroTimeAvg T f n x` converges as `n → ∞`. -/
def IsGenericPt {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∀ f : C(X, ℝ), ∃ c : ℝ, Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 c)

/-- Definitional equality for `IsGenericPt`. -/
lemma isGenericPt_def {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :
    IsGenericPt T x =
      (∀ f : C(X, ℝ), ∃ c : ℝ, Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 c)) := by
  rfl

/-- Logical characterization of `IsGenericPt`. -/
@[simp, grind =]
lemma isGenericPt_iff {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :
    IsGenericPt T x ↔
      ∀ f : C(X, ℝ), ∃ c : ℝ, Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 c) := by
  rfl

/-- Section 2.2: `x ∈ X` is a uniformly generic point if for every `f ∈ C(X, ℝ)` the uniform time
average `banachTimeAvg T f m n x` converges along `banachIntervalFilter` (`n - m → +∞`). -/
def IsUniformlyGenericPt {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∀ f : C(X, ℝ), ∃ c : ℝ,
    Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter (𝓝 c)

/-- Definitional equality for `IsUniformlyGenericPt`. -/
lemma isUniformlyGenericPt_def {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :
    IsUniformlyGenericPt T x =
      (∀ f : C(X, ℝ), ∃ c : ℝ,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter (𝓝 c)) := by
  rfl

/-- Logical characterization of `IsUniformlyGenericPt`. -/
@[simp, grind =]
lemma isUniformlyGenericPt_iff {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :
    IsUniformlyGenericPt T x ↔
      ∀ f : C(X, ℝ), ∃ c : ℝ,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter (𝓝 c) := by
  rfl

/-- Every uniformly generic point is a generic point. -/
lemma IsUniformlyGenericPt.isGenericPt {X : Type*} [TopologicalSpace X] {T : X → X} {x : X}
    (hx : IsUniformlyGenericPt T x) : IsGenericPt T x := by
  intro f
  obtain ⟨c, hc⟩ := hx f
  exact ⟨c, hc.comp tendsto_one_pair_banachIntervalFilter⟩

/-- The set $Q$ of all uniformly generic points of `(X, T)`. -/
def uniformlyGenericSet {X : Type*} [TopologicalSpace X] (T : X → X) : Set X :=
  {x | IsUniformlyGenericPt T x}

/-- Definitional equality for `uniformlyGenericSet`. -/
lemma uniformlyGenericSet_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    uniformlyGenericSet T = {x | IsUniformlyGenericPt T x} := by
  rfl

/-- Membership in `uniformlyGenericSet`. -/
@[simp, grind =]
lemma mem_uniformlyGenericSet_iff {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} :
    x ∈ uniformlyGenericSet T ↔ IsUniformlyGenericPt T x := by
  rfl

/-- The uniform time average $f_B^*(x) = \lim_{n - m \to +\infty} \frac{1}{n-m} \sum_{k=m}^{n-1}
f(T^k x)$, defined via `limUnder banachIntervalFilter`. -/
noncomputable def uniformTimeAvg {X : Type*} (T : X → X) (f : X → ℝ) (x : X) : ℝ :=
  limUnder banachIntervalFilter (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x)

/-- Definitional equality for `uniformTimeAvg`. -/
lemma uniformTimeAvg_def {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    uniformTimeAvg T f x =
      limUnder banachIntervalFilter (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) := by
  rfl

/-- The standard time average $f^*(x) = \lim_{n \to +\infty} \frac{1}{n} \sum_{k=1}^{n} f(T^k x)$,
defined via `limUnder atTop`. -/
noncomputable def timeAvg {X : Type*} (T : X → X) (f : X → ℝ) (x : X) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ cesaroTimeAvg T f n x)

/-- Definitional equality for `timeAvg`. -/
lemma timeAvg_def {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    timeAvg T f x = limUnder atTop (fun n : ℕ ↦ cesaroTimeAvg T f n x) := by
  rfl

/-- If `banachTimeAvg T f p.1 p.2 x` converges to `c`, then `uniformTimeAvg T f x = c`. -/
lemma uniformTimeAvg_eq_of_tendsto {X : Type*} {T : X → X} {f : X → ℝ} {x : X} {c : ℝ}
    (h : Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter (𝓝 c)) :
    uniformTimeAvg T f x = c := by
  exact h.limUnder_eq

/-- If `x` is uniformly generic, then `banachTimeAvg T f p.1 p.2 x` converges to
`uniformTimeAvg T f x`. -/
lemma IsUniformlyGenericPt.tendsto_uniformTimeAvg {X : Type*} [TopologicalSpace X] {T : X → X}
    {x : X} (hx : IsUniformlyGenericPt T x) (f : C(X, ℝ)) :
    Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter
      (𝓝 (uniformTimeAvg T f x)) := by
  obtain ⟨c, hc⟩ := hx f
  rwa [uniformTimeAvg_eq_of_tendsto hc]

/-- If `cesaroTimeAvg T f n x` converges to `c`, then `timeAvg T f x = c`. -/
lemma timeAvg_eq_of_tendsto {X : Type*} {T : X → X} {f : X → ℝ} {x : X} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 c)) :
    timeAvg T f x = c := by
  exact h.limUnder_eq

/-- If `x` is generic, then `cesaroTimeAvg T f n x` converges to `timeAvg T f x`. -/
lemma IsGenericPt.tendsto_timeAvg {X : Type*} [TopologicalSpace X] {T : X → X}
    {x : X} (hx : IsGenericPt T x) (f : C(X, ℝ)) :
    Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 (timeAvg T f x)) := by
  obtain ⟨c, hc⟩ := hx f
  rwa [timeAvg_eq_of_tendsto hc]

/-- If `x` is uniformly generic, then `timeAvg T f x = uniformTimeAvg T f x` for `f ∈ C(X, ℝ)`. -/
lemma IsUniformlyGenericPt.timeAvg_eq_uniformTimeAvg {X : Type*} [TopologicalSpace X] {T : X → X}
    {x : X} (hx : IsUniformlyGenericPt T x) (f : C(X, ℝ)) :
    timeAvg T f x = uniformTimeAvg T f x := by
  exact timeAvg_eq_of_tendsto
    ((hx.tendsto_uniformTimeAvg f).comp tendsto_one_pair_banachIntervalFilter)

/-- For an observable `f : X → ℝ`, `HasContinuousUniformTimeAvg T f` states that the uniform time
average $\lim_{n - m \to +\infty} \frac{1}{n - m} \sum_{k=m}^{n-1} f(T^k x)$ exists at every
`x ∈ X` and defines a continuous function on `X` (guarding `uniformTimeAvg` against `limUnder`
totalization on non-convergent orbits). -/
def HasContinuousUniformTimeAvg {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) : Prop :=
  ∃ g : C(X, ℝ), ∀ x : X,
    Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter (𝓝 (g x))

/-- Definitional equality for `HasContinuousUniformTimeAvg`. -/
lemma hasContinuousUniformTimeAvg_def {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) :
    HasContinuousUniformTimeAvg T f =
      (∃ g : C(X, ℝ), ∀ x : X,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter (𝓝 (g x))) := by
  rfl

/-- Logical characterization of `HasContinuousUniformTimeAvg`. -/
@[simp, grind =]
lemma hasContinuousUniformTimeAvg_iff {X : Type*} [TopologicalSpace X] {T : X → X} {f : X → ℝ} :
    HasContinuousUniformTimeAvg T f ↔
      ∃ g : C(X, ℝ), ∀ x : X,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter (𝓝 (g x)) := by
  rfl

/-- Equivalence between `∀ f : C(X, ℝ), HasContinuousUniformTimeAvg T f` and simultaneous uniform
genericity of all points together with continuity of `uniformTimeAvg T f`. -/
lemma forall_hasContinuousUniformTimeAvg_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    (∀ f : C(X, ℝ), HasContinuousUniformTimeAvg T f) ↔
      (∀ x : X, IsUniformlyGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (uniformTimeAvg T f) := by
  constructor
  · intro h
    refine ⟨fun x f ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨g, hg⟩ := h f
      exact ⟨g x, hg x⟩
    · obtain ⟨g, hg⟩ := h f
      have heq : uniformTimeAvg T f = g := funext fun x ↦ uniformTimeAvg_eq_of_tendsto (hg x)
      rw [heq]
      exact g.continuous
  · rintro ⟨hgen, hcont⟩ f
    exact ⟨⟨uniformTimeAvg T f, hcont f⟩, fun x ↦ (hgen x).tendsto_uniformTimeAvg f⟩

/-- For an observable `f : X → ℝ`, `HasContinuousTimeAvg T f` states that the Cesàro time average
$\lim_{n \to +\infty} \frac{1}{n} \sum_{k=1}^{n} f(T^k x)$ exists at every `x ∈ X` and defines a
continuous function on `X` (guarding `timeAvg` against `limUnder` totalization). -/
def HasContinuousTimeAvg {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) : Prop :=
  ∃ g : C(X, ℝ), ∀ x : X, Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 (g x))

/-- Definitional equality for `HasContinuousTimeAvg`. -/
lemma hasContinuousTimeAvg_def {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) :
    HasContinuousTimeAvg T f =
      (∃ g : C(X, ℝ), ∀ x : X, Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 (g x))) := by
  rfl

/-- Logical characterization of `HasContinuousTimeAvg`. -/
@[simp, grind =]
lemma hasContinuousTimeAvg_iff {X : Type*} [TopologicalSpace X] {T : X → X} {f : X → ℝ} :
    HasContinuousTimeAvg T f ↔
      ∃ g : C(X, ℝ), ∀ x : X, Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 (g x)) := by
  rfl

/-- Equivalence between `∀ f : C(X, ℝ), HasContinuousTimeAvg T f` and simultaneous genericity of
all points together with continuity of `timeAvg T f`. -/
lemma forall_hasContinuousTimeAvg_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    (∀ f : C(X, ℝ), HasContinuousTimeAvg T f) ↔
      (∀ x : X, IsGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (timeAvg T f) := by
  constructor
  · intro h
    refine ⟨fun x f ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨g, hg⟩ := h f
      exact ⟨g x, hg x⟩
    · obtain ⟨g, hg⟩ := h f
      have heq : timeAvg T f = g := funext fun x ↦ timeAvg_eq_of_tendsto (hg x)
      rw [heq]
      exact g.continuous
  · rintro ⟨hgen, hcont⟩ f
    exact ⟨⟨timeAvg T f, hcont f⟩, fun x ↦ (hgen x).tendsto_timeAvg f⟩

/-- Definition 2.1: the uniform basin $B(\mu) = \{x \in X \mid \lim_{n - m \to +\infty}
\frac{1}{n-m} \sum_{k=m}^{n-1} \delta_{T^k x} = \mu\}$. -/
def uniformBasin {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (T : X → X) (μ : ProbabilityMeasure X) : Set X :=
  {x | Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) banachIntervalFilter (𝓝 μ)}

/-- Definitional equality for `uniformBasin`. -/
lemma uniformBasin_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (μ : ProbabilityMeasure X) :
    uniformBasin T μ =
      {x | Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x)
        banachIntervalFilter (𝓝 μ)} := by
  rfl

/-- Membership in `uniformBasin`. -/
@[simp, grind =]
lemma mem_uniformBasin_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {μ : ProbabilityMeasure X} {x : X} :
    x ∈ uniformBasin T μ ↔
      Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x)
        banachIntervalFilter (𝓝 μ) := by
  rfl

/-- Definition 2.1: `μ` is a uniformly physical measure with respect to `m` if `μ` is `T`-invariant
and `m (B(μ)) > 0`. -/
def IsUniformlyPhysicalMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (m μ : ProbabilityMeasure X) : Prop :=
  MeasurePreserving T (μ : Measure X) (μ : Measure X) ∧ 0 < (m : Measure X) (uniformBasin T μ)

/-- Definitional equality for `IsUniformlyPhysicalMeasure`. -/
lemma isUniformlyPhysicalMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (m μ : ProbabilityMeasure X) :
    IsUniformlyPhysicalMeasure T m μ =
      (MeasurePreserving T (μ : Measure X) (μ : Measure X) ∧
        0 < (m : Measure X) (uniformBasin T μ)) := by
  rfl

/-- Logical characterization of `IsUniformlyPhysicalMeasure`. -/
@[simp, grind =]
lemma isUniformlyPhysicalMeasure_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {m μ : ProbabilityMeasure X} :
    IsUniformlyPhysicalMeasure T m μ ↔
      MeasurePreserving T (μ : Measure X) (μ : Measure X) ∧
        0 < (m : Measure X) (uniformBasin T μ) := by
  rfl

/-- Indicator averages `banachTimeAvg T (A.indicator 1) m n x` lie in `[0, 1]`. -/
lemma banachTimeAvg_indicator_mem_Icc {X : Type*} (T : X → X) (A : Set X) (m n : ℕ) (x : X) :
    0 ≤ banachTimeAvg T (A.indicator 1) m n x ∧ banachTimeAvg T (A.indicator 1) m n x ≤ 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun k _ ↦ by
      by_cases h : T^[k] x ∈ A <;> simp [Set.indicator, h]) (Nat.cast_nonneg _)
  · by_cases hnm : n - m = 0
    · simp [banachTimeAvg, hnm]
    · rw [banachTimeAvg, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnm))]
      calc
        ∑ k ∈ Finset.Ico m n, A.indicator (1 : X → ℝ) (T^[k] x)
          ≤ ∑ _k ∈ Finset.Ico m n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by
              by_cases h : T^[k] x ∈ A <;> simp [Set.indicator, h]
        _ = (n - m : ℕ) := by simp [Nat.card_Ico]

/-- Indicator averages are bounded and cobounded along any nontrivial filter
`F : Filter (ℕ × ℕ)`. -/
lemma isBoundedUnder_banachTimeAvg_indicator_filter {X : Type*} (F : Filter (ℕ × ℕ)) [NeBot F]
    (T : X → X) (A : Set X) (x : X) :
    IsBoundedUnder (· ≤ ·) F
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) ∧
    IsBoundedUnder (· ≥ ·) F
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) ∧
    IsCoboundedUnder (· ≤ ·) F
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) ∧
    IsCoboundedUnder (· ≥ ·) F
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) := by
  have hle : IsBoundedUnder (· ≤ ·) F
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) :=
    isBoundedUnder_of ⟨1, fun p ↦ (banachTimeAvg_indicator_mem_Icc T A p.1 p.2 x).2⟩
  have hge : IsBoundedUnder (· ≥ ·) F
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) :=
    isBoundedUnder_of ⟨0, fun p ↦ (banachTimeAvg_indicator_mem_Icc T A p.1 p.2 x).1⟩
  exact ⟨hle, hge, hge.isCoboundedUnder_le, hle.isCoboundedUnder_ge⟩

/-- Indicator averages are bounded and cobounded under `banachIntervalFilter`. -/
lemma isBoundedUnder_banachTimeAvg_indicator {X : Type*} (T : X → X) (A : Set X) (x : X) :
    IsBoundedUnder (· ≤ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) ∧
    IsBoundedUnder (· ≥ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) ∧
    IsCoboundedUnder (· ≤ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) ∧
    IsCoboundedUnder (· ≥ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (A.indicator 1) p.1 p.2 x) :=
  isBoundedUnder_banachTimeAvg_indicator_filter banachIntervalFilter T A x

end DensitiesAndMeasures

end Papers.arxiv_2401_09744
