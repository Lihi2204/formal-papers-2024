module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.InvariantMeasures

import PaperLib.Dynamics.Circle.ExpandingMap
import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UrysohnsLemma

/-!
# Weak Mean Equicontinuity and General-Filter Continuous Time Averages (Section 6, Part I)

This module formalizes the pseudometric properties of `upperF` and `lowerF`, Lemmas 6.1, 6.2, 6.3,
6.9, and 6.13 of Yang and Huang, *A note on weak Banach mean equicontinuity* (`arXiv:2401.09744`,
v1), Section 6, together with the general-filter equivalence between permutation-matching
equicontinuity and continuity of window time averages (including Claim 2):

- **Weak-mean pseudometric API**: `upperF_comm`, `lowerF_comm`, `upperF_triangle`,
  `upperF_iterate_self`, `upperF_iterate_iterate`, `orbitMatchAvg_restrict`,
  `banachTimeAvg_restrict`, `isUniquelyErgodic_of_forall_upperF_eq_zero`.
- **Lemmas 6.1, 6.2, 6.3, and 6.9**: `isGenericPt_of_isUpperFContinuous` (Lemma 6.3),
  `isUpperFContinuous_iff_isFContinuous` (Lemma 6.1), `isUniformlyGenericPt_of_isUniquelyErgodic`
  and `timeAvg_eq_uniformTimeAvg_of_isUniquelyErgodic` (Lemma 6.2), and
  `isUniquelyErgodic_of_isPointTransitive_isUpperFContinuous` /
  `isUniquelyErgodic_of_isTopologicallyTransitive_isUpperFContinuous` (Lemma 6.9).
- **General-filter engine, Claim 2, and Lemma 6.13**: `exists_disjoint_thickening_diam_le`,
  `exists_liminf_gap_of_limsup_orbitMatchAvg_ge` (general-filter Claim 2),
  `hasContinuousFilterTimeAvg_of_limsup_orbitMatchAvg_lt`,
  `limsup_orbitMatchAvg_lt_of_forall_continuous_limit`, and
  `isUpperFContinuous_iff_forall_hasContinuousTimeAvg` /
  `isUpperFContinuous_iff_isGenericPt_and_continuous_timeAvg` (Lemma 6.13).

## Main declarations

- `Papers.arxiv_2401_09744.upperF_comm`, `Papers.arxiv_2401_09744.lowerF_comm`,
  `Papers.arxiv_2401_09744.upperF_triangle`, `Papers.arxiv_2401_09744.upperF_iterate_iterate`,
  `Papers.arxiv_2401_09744.isUniquelyErgodic_of_forall_upperF_eq_zero`.
- `Papers.arxiv_2401_09744.isUpperFContinuous_iff_isFContinuous` (Lemma 6.1).
- `Papers.arxiv_2401_09744.isUniformlyGenericPt_of_isUniquelyErgodic`,
  `Papers.arxiv_2401_09744.timeAvg_eq_uniformTimeAvg_of_isUniquelyErgodic` (Lemma 6.2).
- `Papers.arxiv_2401_09744.isGenericPt_of_isUpperFContinuous` (Lemma 6.3).
- `Papers.arxiv_2401_09744.isUniquelyErgodic_of_isPointTransitive_isUpperFContinuous`,
  `Papers.arxiv_2401_09744.isUniquelyErgodic_of_isTopologicallyTransitive_isUpperFContinuous`
  (Lemma 6.9).
- `Papers.arxiv_2401_09744.exists_liminf_gap_of_limsup_orbitMatchAvg_ge`,
  `Papers.arxiv_2401_09744.hasContinuousFilterTimeAvg_of_limsup_orbitMatchAvg_lt`,
  `Papers.arxiv_2401_09744.limsup_orbitMatchAvg_lt_of_forall_continuous_limit`.
- `Papers.arxiv_2401_09744.isUpperFContinuous_iff_forall_hasContinuousTimeAvg`,
  `Papers.arxiv_2401_09744.isUpperFContinuous_iff_isGenericPt_and_continuous_timeAvg`
  (Lemma 6.13).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 6:
Lemmas 6.1 (`main.tex:1086`), 6.2 (`main.tex:1088-1091`), 6.3 (`main.tex:1093`), 6.9
(`main.tex:1127`), Claim 2 (`main.tex:1196-1227`), and Lemma 6.13 (`main.tex:1252`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2401_09744

/-! ### 1. Pseudometric properties of `upperF` and `lowerF`, and subsystem restrictions -/

section PseudometricProps

variable {X : Type*} [PseudoMetricSpace X]

/-- Symmetry of the upper weak-mean pseudometric: $\overline{F}(x, y) = \overline{F}(y, x)$. -/
theorem upperF_comm (T : X → X) (x y : X) :
    upperF T x y = upperF T y x := by
  simp only [upperF_def, orbitMatchAvg_comm]

/-- Symmetry of the lower weak-mean pseudometric: $\underline{F}(x, y) = \underline{F}(y, x)$. -/
theorem lowerF_comm (T : X → X) (x y : X) :
    lowerF T x y = lowerF T y x := by
  simp only [lowerF_def, orbitMatchAvg_comm]

/-- On a compact space, `lowerF T x y` is nonnegative. -/
lemma lowerF_nonneg [CompactSpace X] (T : X → X) (x y : X) : 0 ≤ lowerF T x y :=
  (lowerBF_nonneg T x y).trans (lowerBF_le_lowerF T x y)

/-- On a compact space, `upperF T x y = 0` implies `HasF T x y`. -/
lemma hasF_of_upperF_eq_zero [CompactSpace X] {T : X → X} {x y : X}
    (h : upperF T x y = 0) : HasF T x y := by
  have hlo : lowerF T x y = 0 :=
    le_antisymm ((lowerF_le_upperF T x y).trans_eq h) (lowerF_nonneg T x y)
  exact (hasF_iff T x y).mpr (h.trans hlo.symm)

/-- On a compact space, `HasF T x y` holds if and only if `orbitMatchAvg T 1 (n + 1) x y` converges
as `n → ∞` to `fDist T x y`. -/
lemma hasF_iff_tendsto [CompactSpace X] (T : X → X) (x y : X) :
    HasF T x y ↔
      Tendsto (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) atTop (𝓝 (fDist T x y)) := by
  have hb := isBoundedUnder_orbitMatchAvg_one T x y
  constructor
  · intro h
    rw [fDist_def]
    have hlo : upperF T x y ≤ liminf (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) atTop := by
      rw [← lowerF_def, (hasF_iff T x y).mp h]
    exact tendsto_of_le_liminf_of_limsup_le hlo (by rw [← upperF_def]) hb.1 hb.2.1
  · intro h
    rw [hasF_iff, upperF_def, lowerF_def, h.limsup_eq, h.liminf_eq]

/-- Triangle inequality for the upper weak-mean pseudometric:
$\overline{F}(x, z) \le \overline{F}(x, y) + \overline{F}(y, z)$. -/
theorem upperF_triangle [CompactSpace X] (T : X → X) (x y z : X) :
    upperF T x z ≤ upperF T x y + upperF T y z := by
  have hxy := isBoundedUnder_orbitMatchAvg_one T x y
  have hyz := isBoundedUnder_orbitMatchAvg_one T y z
  have hxz := isBoundedUnder_orbitMatchAvg_one T x z
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev1 : ∀ᶠ n : ℕ in atTop, orbitMatchAvg T 1 (n + 1) x y < upperF T x y + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperF_def]; linarith) hxy.1
  have hev2 : ∀ᶠ n : ℕ in atTop, orbitMatchAvg T 1 (n + 1) y z < upperF T y z + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperF_def]; linarith) hyz.1
  rw [upperF_def]
  refine limsup_le_of_le hxz.2.2.1 ?_
  filter_upwards [hev1, hev2] with n h1 h2
  linarith [orbitMatchAvg_triangle T 1 (n + 1) x y z]

/-- Orbit shift by `r` steps has zero `upperF`-distance: $\overline{F}(T^r x, x) = 0$. -/
theorem upperF_iterate_self [CompactSpace X] (T : X → X) (x : X) (r : ℕ) :
    upperF T (T^[r] x) x = 0 :=
  le_antisymm
    ((upperF_le_upperBF T (T^[r] x) x).trans_eq (upperBF_iterate_self T x r))
    (upperF_nonneg T (T^[r] x) x)

/-- Orbit shift invariance of `upperF`: $\overline{F}(T^r x, T^s y) = \overline{F}(x, y)$. -/
theorem upperF_iterate_iterate [CompactSpace X] (T : X → X) (x y : X) (r s : ℕ) :
    upperF T (T^[r] x) (T^[s] y) = upperF T x y := by
  have hleft : ∀ u v : X, ∀ k : ℕ, upperF T (T^[k] u) v = upperF T u v := fun u v k ↦ by
    have h1 : upperF T (T^[k] u) v ≤ upperF T u v := by
      have h := upperF_triangle T (T^[k] u) u v
      rwa [upperF_iterate_self, zero_add] at h
    have h2 : upperF T u v ≤ upperF T (T^[k] u) v := by
      have h := upperF_triangle T u (T^[k] u) v
      rwa [upperF_comm T u (T^[k] u), upperF_iterate_self, zero_add] at h
    exact le_antisymm h1 h2
  calc
    upperF T (T^[r] x) (T^[s] y) = upperF T (T^[s] y) (T^[r] x) := upperF_comm _ _ _
    _ = upperF T y (T^[r] x) := hleft y (T^[r] x) s
    _ = upperF T (T^[r] x) y := upperF_comm _ _ _
    _ = upperF T x y := hleft x y r

private lemma coe_restrict_iterate {α : Type*} {T : α → α} {Y : Set α} (hY : MapsTo T Y Y)
    (k : ℕ) (u : Y) : ((hY.restrict T Y Y)^[k] u).1 = T^[k] u.1 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

/-- Restricting `T` to a forward-invariant subset `Y ⊆ X` preserves `orbitMatchAvg`. -/
lemma orbitMatchAvg_restrict {T : X → X} {Y : Set X} (hY : MapsTo T Y Y)
    (m n : ℕ) (u v : Y) :
    orbitMatchAvg (hY.restrict T Y Y) m n u v = orbitMatchAvg T m n u.1 v.1 := by
  simp only [orbitMatchAvg_def, permMatchAvg_def, permMatchSum_def, Subtype.dist_eq,
    coe_restrict_iterate]

/-- Restricting `T` to a forward-invariant subset `Y ⊆ X` preserves `banachTimeAvg`. -/
lemma banachTimeAvg_restrict {α : Type*} {T : α → α} {Y : Set α} (hY : MapsTo T Y Y)
    (f : α → ℝ) (m n : ℕ) (u : Y) :
    banachTimeAvg (hY.restrict T Y Y) (fun z : Y ↦ f z.1) m n u =
      banachTimeAvg T f m n u.1 := by
  simp only [banachTimeAvg_def, coe_restrict_iterate]

/-- Restricting `T` to a forward-invariant subset `Y ⊆ X` preserves `upperF`. -/
lemma upperF_restrict {T : X → X} {Y : Set X} (hY : MapsTo T Y Y) (u v : Y) :
    upperF (hY.restrict T Y Y) u v = upperF T u.1 v.1 := by
  simp only [upperF_def, orbitMatchAvg_restrict]

private lemma exists_bound_and_uc [CompactSpace X] (f : C(X, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ L ≥ 0, ∃ δ > 0, (∀ z : X, |f z| ≤ L) ∧
      ∀ z₁ z₂ : X, dist z₁ z₂ < δ → |f z₁ - f z₂| ≤ η := by
  obtain ⟨L₀, hL₀⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn) η hη
  refine ⟨max L₀ 0, le_max_right _ _, δ, hδ, fun z ↦ ?_, fun z₁ z₂ h ↦ ?_⟩
  · exact le_trans (by simpa [Real.norm_eq_abs] using hL₀ z (mem_univ z)) (le_max_left _ _)
  · simpa [Real.dist_eq] using (hδ_uc z₁ (mem_univ _) z₂ (mem_univ _) h).le

end PseudometricProps

/-! ### 2. Lemmas 6.1, 6.2, 6.3, and 6.9 -/

section ErgodicWeakMean

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If `upperF T x y = 0` for all `x, y ∈ X` on a nonempty compact metric space, then `(X, T)` is
uniquely ergodic (Zheng and Zheng [14]). -/
theorem isUniquelyErgodic_of_forall_upperF_eq_zero [Nonempty X] {T : X → X} (hT : Continuous T)
    (hF : ∀ x y : X, upperF T x y = 0) :
    IsUniquelyErgodic T := by
  refine isUniquelyErgodic_of_forall_ergodic_eq hT fun μ₁ μ₂ herg₁ herg₂ ↦ ?_
  obtain ⟨x, hx⟩ := exists_tendsto_cesaroTimeAvg_of_ergodic herg₁
  obtain ⟨y, hy⟩ := exists_tendsto_cesaroTimeAvg_of_ergodic herg₂
  refine ProbabilityMeasure.eq_of_forall_integral_eq fun g ↦ ?_
  let f : C(X, ℝ) := g.toContinuousMap
  have hmatch : Tendsto (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) atTop (𝓝 0) := by
    have ht := (hasF_iff_tendsto T x y).mp (hasF_of_upperF_eq_zero (hF x y))
    rwa [fDist_def, hF x y] at ht
  have hdiff_zero : Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x - cesaroTimeAvg T f n y)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L, hL, δ, hδ, hf_bd, hf_uc⟩ := exists_bound_and_uc f (half_pos hε)
    have hmatch_ev : ∀ᶠ n : ℕ in atTop, (2 * L / δ) * orbitMatchAvg T 1 (n + 1) x y < ε / 2 := by
      have ht : Tendsto (fun n ↦ (2 * L / δ) * orbitMatchAvg T 1 (n + 1) x y) atTop (𝓝 0) := by
        simpa using hmatch.const_mul (2 * L / δ)
      exact ht.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and hmatch_ev)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn1, hmn⟩ := hN n hn
    have hle := abs_banachTimeAvg_sub_le_of_orbitMatchAvg T f hδ hL hf_bd hf_uc
      (by omega : 1 < n + 1) x y
    rw [Real.dist_eq, sub_zero, cesaroTimeAvg_def, cesaroTimeAvg_def]
    linarith
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hx f).sub (hy f)) hdiff_zero)

/-- In a uniquely ergodic system `(X, T)` on a compact metric space, for every `f ∈ C(X, ℝ)` and
`x ∈ X`, `banachTimeAvg T f m n x` converges along `banachIntervalFilter` to
`∫ y, f y ∂hue.uniqueErgodicMeasure`. -/
theorem tendsto_banachTimeAvg_of_isUniquelyErgodic {T : X → X} (hT : Continuous T)
    (hue : IsUniquelyErgodic T) (f : C(X, ℝ)) (x : X) :
    Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) banachIntervalFilter
      (𝓝 (∫ y, f y ∂hue.uniqueErgodicMeasure)) := by
  let μ₀ : ProbabilityMeasure X :=
    ⟨hue.uniqueErgodicMeasure, hue.isProbabilityMeasure_uniqueErgodicMeasure⟩
  have htend : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x)
      banachIntervalFilter (𝓝 μ₀) :=
    tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton.mpr
      (banachMeasureSet_eq_singleton_of_isUniquelyErgodic hT hue x)
  let fb : X →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact X ℝ f
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) fb).congr' ?_
  filter_upwards [eventually_fst_lt_snd_banachIntervalFilter] with p hp
  exact integral_banachEmpiricalMeasure T hp x f

/-- In a uniquely ergodic system `(X, T)` on a compact metric space, for every `f ∈ C(X, ℝ)` and
`x ∈ X`, `cesaroTimeAvg T f n x` converges as `n → ∞` to `∫ y, f y ∂hue.uniqueErgodicMeasure`. -/
theorem tendsto_cesaroTimeAvg_of_isUniquelyErgodic {T : X → X} (hT : Continuous T)
    (hue : IsUniquelyErgodic T) (f : C(X, ℝ)) (x : X) :
    Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop
      (𝓝 (∫ y, f y ∂hue.uniqueErgodicMeasure)) := by
  simpa only [Function.comp_def, ← cesaroTimeAvg_def] using
    (tendsto_banachTimeAvg_of_isUniquelyErgodic hT hue f x).comp
      tendsto_one_pair_banachIntervalFilter

/-- **Lemma 6.2 (uniform genericity)**: In a uniquely ergodic topological dynamical system `(X, T)`
on a compact metric space, every point `x ∈ X` is uniformly generic. -/
theorem isUniformlyGenericPt_of_isUniquelyErgodic {T : X → X} (hT : Continuous T)
    (hue : IsUniquelyErgodic T) (x : X) :
    IsUniformlyGenericPt T x :=
  (isUniformlyGenericPt_iff T x).mpr fun f ↦
    ⟨∫ y, f y ∂hue.uniqueErgodicMeasure, tendsto_banachTimeAvg_of_isUniquelyErgodic hT hue f x⟩

/-- **Lemma 6.2 (equality of limits)**: If `(X, T)` is uniquely ergodic on a compact metric space,
then for every `f ∈ C(X, ℝ)` and `x ∈ X`, `timeAvg T f x = uniformTimeAvg T f x` (with both limits
existing and equal to `∫ y, f y ∂hue.uniqueErgodicMeasure`). -/
theorem timeAvg_eq_uniformTimeAvg_of_isUniquelyErgodic {T : X → X} (hT : Continuous T)
    (hue : IsUniquelyErgodic T) (f : C(X, ℝ)) (x : X) :
    timeAvg T f x = uniformTimeAvg T f x :=
  (isUniformlyGenericPt_of_isUniquelyErgodic hT hue x).timeAvg_eq_uniformTimeAvg f

/-- **Lemma 6.9 (point-transitive form)** (Zheng and Zheng [14]): Every point-transitive weak mean
equicontinuous topological dynamical system on a compact metric space is uniquely ergodic. -/
theorem isUniquelyErgodic_of_isPointTransitive_isUpperFContinuous {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsPointTransitive T) (hF : IsUpperFContinuous T) :
    IsUniquelyErgodic T := by
  obtain ⟨x, hx⟩ := htrans
  have : Nonempty X := ⟨x⟩
  have hx_zero : ∀ y : X, upperF T x y = 0 := fun y ↦ by
    refine le_antisymm ?_ (upperF_nonneg T x y)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨δ, hδ, hδ'⟩ :=
      (isUpperFContinuousAt_iff T y).mp ((isUpperFContinuous_iff T).mp hF y) ε hε
    obtain ⟨z, hz_ball, hz_orb⟩ :=
      hx.inter_open_nonempty (Metric.ball y δ) Metric.isOpen_ball ⟨y, Metric.mem_ball_self hδ⟩
    obtain ⟨r, rfl⟩ := hz_orb
    have h1 : upperF T y (T^[r] x) < ε := hδ' (T^[r] x) (by simpa [dist_comm] using hz_ball)
    have hiter : upperF T (T^[r] x) y = upperF T x y := by
      simpa using upperF_iterate_iterate T x y r 0
    rw [upperF_comm, hiter] at h1
    exact h1.le
  refine isUniquelyErgodic_of_forall_upperF_eq_zero hT fun u v ↦ ?_
  refine le_antisymm ?_ (upperF_nonneg T u v)
  calc
    upperF T u v ≤ upperF T u x + upperF T x v := upperF_triangle T u x v
    _ = upperF T x u + upperF T x v := by rw [upperF_comm T u x]
    _ = 0 + 0 := by rw [hx_zero u, hx_zero v]
    _ = 0 := add_zero 0

/-- **Lemma 6.9 (topologically transitive form)** (Zheng and Zheng [14]): Every topologically
transitive weak mean equicontinuous topological dynamical system on a nonempty compact metric space
is uniquely ergodic. -/
theorem isUniquelyErgodic_of_isTopologicallyTransitive_isUpperFContinuous [Nonempty X]
    {T : X → X} (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T)
    (hF : IsUpperFContinuous T) :
    IsUniquelyErgodic T :=
  isUniquelyErgodic_of_isPointTransitive_isUpperFContinuous hT (htrans.isPointTransitive hT) hF

end ErgodicWeakMean

section Lemmas61And63

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Lemma 6.3** (Zheng and Zheng [14]): Let `(X, T)` be an $\overline{F}$-continuous (weak mean
equicontinuous) topological dynamical system on a compact metric space. Then every point `x ∈ X` is
a generic point. -/
theorem isGenericPt_of_isUpperFContinuous {T : X → X} (hT : Continuous T)
    (hF : IsUpperFContinuous T) (x : X) :
    IsGenericPt T x := by
  let Y : Set X := {y : X | upperF T x y = 0}
  have hxY : x ∈ Y := upperF_self T x
  have hY_cl : IsClosed Y := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro y hy
    have hpos : 0 < upperF T x y := lt_of_le_of_ne (upperF_nonneg T x y) (Ne.symm hy)
    obtain ⟨δ, hδ, hδ'⟩ :=
      (isUpperFContinuousAt_iff T y).mp ((isUpperFContinuous_iff T).mp hF y) _ hpos
    refine ⟨δ, hδ, fun z hz hzY ↦ ?_⟩
    have hlt : upperF T y z < upperF T x y := hδ' z (by simpa [dist_comm] using hz)
    have htri := upperF_triangle T x z y
    have hxz : upperF T x z = 0 := hzY
    rw [hxz, zero_add, upperF_comm T z y] at htri
    exact (lt_irrefl _ (htri.trans_lt hlt)).elim
  have hY_inv : MapsTo T Y Y := fun y hy ↦ by
    change upperF T x (T y) = 0
    simpa using (upperF_iterate_iterate T x y 0 1).trans hy
  let TY : Y → Y := hY_inv.restrict T Y Y
  have hTY_cont : Continuous TY := hT.restrict hY_inv
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cl.isCompact
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Nonempty Y := ⟨⟨x, hxY⟩⟩
  have hTY_zero : ∀ u v : Y, upperF TY u v = 0 := fun u v ↦ by
    rw [upperF_restrict]
    refine le_antisymm ?_ (upperF_nonneg T u.1 v.1)
    have htri := upperF_triangle T u.1 x v.1
    have hu : upperF T x u.1 = 0 := u.2
    have hv : upperF T x v.1 = 0 := v.2
    rw [upperF_comm T u.1 x, hu, hv, add_zero] at htri
    exact htri
  have hue : IsUniquelyErgodic TY := isUniquelyErgodic_of_forall_upperF_eq_zero hTY_cont hTY_zero
  rw [isGenericPt_iff]
  intro f
  let fY : C(Y, ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  let xY : Y := ⟨x, hxY⟩
  have hces := tendsto_cesaroTimeAvg_of_isUniquelyErgodic hTY_cont hue fY xY
  refine ⟨∫ z, fY z ∂hue.uniqueErgodicMeasure, hces.congr fun n ↦ ?_⟩
  rw [cesaroTimeAvg_def, cesaroTimeAvg_def]
  exact banachTimeAvg_restrict hY_inv f 1 (n + 1) xY

/-- **Lemma 6.1** (Zheng and Zheng [14]): Let `(X, T)` be a topological dynamical system on a
compact metric space. Then `(X, T)` is $\overline{F}$-continuous if and only if `(X, T)` is
$F$-continuous. -/
theorem isUpperFContinuous_iff_isFContinuous {T : X → X} (hT : Continuous T) :
    IsUpperFContinuous T ↔ IsFContinuous T := by
  refine ⟨fun h ↦ ?_, IsFContinuous.isUpperFContinuous⟩
  rw [isFContinuous_iff]
  intro x
  rw [isFContinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := (isUpperFContinuousAt_iff T x).mp ((isUpperFContinuous_iff T).mp h x) ε hε
  refine ⟨δ, hδ, fun y hy ↦ ⟨?_, by simpa [fDist_def] using hδ' y hy⟩⟩
  exact hasF_of_isGenericPt (isGenericPt_of_isUpperFContinuous hT h x)
    (isGenericPt_of_isUpperFContinuous hT h y)

end Lemmas61And63

/-! ### 3. General-filter continuous time average engine, Claim 2, and Lemma 6.13 -/

section GeneralFilterEngine

private lemma banachTimeAvg_mono {α : Type*} (T : α → α) {g₁ g₂ : α → ℝ}
    (hle : ∀ z : α, g₁ z ≤ g₂ z) (m n : ℕ) (x : α) :
    banachTimeAvg T g₁ m n x ≤ banachTimeAvg T g₂ m n x := by
  rw [banachTimeAvg_def, banachTimeAvg_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hle _) (Nat.cast_nonneg _)

private lemma le_liminf_banachTimeAvg_indicator_of_isOpen_filter {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Filter (ℕ × ℕ)} [NeBot F]
    (hF_lt : ∀ᶠ p : ℕ × ℕ in F, p.1 < p.2) {T : X → X} {x : X} {μ : ProbabilityMeasure X}
    (hx : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) F (𝓝 μ))
    {U : Set X} (hU : IsOpen U) :
    ((μ : Measure X) U).toReal ≤
      liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x) F := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx hU
  have heq : liminf (fun p : ℕ × ℕ ↦ (banachEmpiricalMeasure T p.1 p.2 x : Measure X) U) F =
      liminf (fun p : ℕ × ℕ ↦
        ENNReal.ofReal (banachTimeAvg T (U.indicator 1) p.1 p.2 x)) F := by
    refine liminf_congr ?_
    filter_upwards [hF_lt] with p hp
    rw [← banachEmpiricalMeasure_apply_real T hp x hU.measurableSet,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hbd := isBoundedUnder_banachTimeAvg_indicator_filter F T U x
  have hliminf_nn : 0 ≤ liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x) F :=
    le_liminf_of_le hbd.2.2.2
      (Eventually.of_forall fun p ↦ (banachTimeAvg_indicator_mem_Icc T U p.1 p.2 x).1)
  have hcomp : ENNReal.ofReal
      (liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x) F) =
      liminf (fun p : ℕ × ℕ ↦ ENNReal.ofReal (banachTimeAvg T (U.indicator 1) p.1 p.2 x)) F :=
    Monotone.map_liminf_of_continuousAt (f := ENNReal.ofReal)
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
      (fun p : ℕ × ℕ ↦ banachTimeAvg T (U.indicator 1) p.1 p.2 x)
      ENNReal.continuous_ofReal.continuousAt hbd.2.2.2 hbd.2.1
  rw [← ENNReal.ofReal_le_ofReal_iff hliminf_nn, ENNReal.ofReal_toReal (measure_ne_top _ _),
    hcomp, ← heq]
  exact hport

/-- Separation construction of `main.tex:1190-1194`: for any Borel probability measure `μ` on a
compact metric space `X` and any `η > 0`, there exist finitely many pairwise disjoint closed sets
`Λ : Fin s₀ → Set X` with `μ(⋃ s, Λ s) ≥ 1 - η` and a radius `0 < r ≤ η` such that the `2r`-open
thickenings `Metric.thickening (2 * r) (Λ s)` are pairwise disjoint and have diameter `≤ 5 * η`. -/
theorem exists_disjoint_thickening_diam_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) {η : ℝ} (hη : 0 < η) :
    ∃ (s₀ : ℕ) (Λ : Fin s₀ → Set X) (r : ℝ),
      (∀ s, IsClosed (Λ s)) ∧
      1 - η ≤ ((μ : Measure X) (⋃ s, Λ s)).toReal ∧
      0 < r ∧ r ≤ η ∧
      (Pairwise fun i j ↦
        Disjoint (Metric.thickening (2 * r) (Λ i)) (Metric.thickening (2 * r) (Λ j))) ∧
      ∀ s, Metric.diam (Metric.thickening (2 * r) (Λ s)) ≤ 5 * η := by
  obtain ⟨s₀, Λ, hΛ_cl, hΛ_disj, hΛ_diam, hΛ_meas⟩ := exists_disjoint_closed_diam_le μ hη
  have hev_disj : ∀ p : Fin s₀ × Fin s₀, ∀ᶠ r : ℝ in 𝓝[>] 0,
      p.1 ≠ p.2 →
        Disjoint (Metric.thickening (2 * r) (Λ p.1)) (Metric.thickening (2 * r) (Λ p.2)) := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ (hne hij).elim
    · obtain ⟨δ, hδ, hdisj⟩ := (hΛ_disj hij).exists_thickenings (hΛ_cl i).isCompact (hΛ_cl j)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (half_pos hδ))]
        with r hr _
      exact hdisj.mono (Metric.thickening_mono (by linarith) _)
        (Metric.thickening_mono (by linarith) _)
  have hev_all : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r ≤ η ∧ ∀ p : Fin s₀ × Fin s₀, p.1 ≠ p.2 →
        Disjoint (Metric.thickening (2 * r) (Λ p.1)) (Metric.thickening (2 * r) (Λ p.2)) :=
    eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds hη)).and
        (eventually_all.mpr hev_disj))
  obtain ⟨r, hr_pos, hr_le, hr_disj⟩ := hev_all.exists
  refine ⟨s₀, Λ, r, hΛ_cl, hΛ_meas, hr_pos, hr_le, fun i j hij ↦ hr_disj (i, j) hij, fun s ↦ ?_⟩
  linarith [Metric.diam_thickening_le (Λ s) (by positivity : 0 ≤ 2 * r), hΛ_diam s]

/-- **Claim 2 (general filter form)** (`main.tex:1196-1227`): Along any nontrivial filter `F` on
`ℕ × ℕ` with `p.2 - p.1 → +∞`, if `banachEmpiricalMeasure T p.1 p.2 x` converges along `F` to `μ`,
`Λ : Fin s₀ → Set X` captures at least `1 - η` of `μ` (`η = ε / (2 * (diam X + 5))`), the `2r`-open
thickenings `V_s` are pairwise disjoint of diameter `≤ 5 * η`, and
`limsup_F (orbitMatchAvg T p.1 p.2 x xm) ≥ ε`, then there exists `s : Fin s₀` such that the `liminf`
visit frequency of `x` in `U_s = thickening r (Λ s)` exceeds that of `xm` in `V_s` by strictly more
than `α = ε / (4 * diam(X) * s₀ + 1)`. -/
theorem exists_liminf_gap_of_limsup_orbitMatchAvg_ge {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Filter (ℕ × ℕ)} [NeBot F]
    (hF_len : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) F atTop)
    {T : X → X} {x xm : X} {μ : ProbabilityMeasure X}
    (hx : Tendsto (fun p : ℕ × ℕ ↦ banachEmpiricalMeasure T p.1 p.2 x) F (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) {s₀ : ℕ} {Λ : Fin s₀ → Set X}
    (hΛ_meas : 1 - ε / (2 * (Metric.diam (Set.univ : Set X) + 5)) ≤
      ((μ : Measure X) (⋃ s, Λ s)).toReal)
    {r : ℝ} (hr_pos : 0 < r)
    (hV_disj : Pairwise fun i j ↦
      Disjoint (Metric.thickening (2 * r) (Λ i)) (Metric.thickening (2 * r) (Λ j)))
    (hV_diam : ∀ s, Metric.diam (Metric.thickening (2 * r) (Λ s)) ≤
      5 * (ε / (2 * (Metric.diam (Set.univ : Set X) + 5))))
    (hmatch : ε ≤ limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x xm) F) :
    ∃ s : Fin s₀,
      liminf (fun p : ℕ × ℕ ↦
          banachTimeAvg T ((Metric.thickening (2 * r) (Λ s)).indicator 1) p.1 p.2 xm) F +
        ε / (4 * Metric.diam (Set.univ : Set X) * (s₀ : ℝ) + 1) <
      liminf (fun p : ℕ × ℕ ↦
          banachTimeAvg T ((Metric.thickening r (Λ s)).indicator 1) p.1 p.2 x) F := by
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  set η : ℝ := ε / (2 * (M + 5))
  set α : ℝ := ε / (4 * M * (s₀ : ℝ) + 1)
  have hα : 0 < α := by positivity
  let U : Fin s₀ → Set X := fun s ↦ Metric.thickening r (Λ s)
  let V : Fin s₀ → Set X := fun s ↦ Metric.thickening (2 * r) (Λ s)
  have hUV : ∀ s, U s ⊆ V s := fun s ↦ Metric.thickening_mono (by linarith) (Λ s)
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) :=
    fun i j hij ↦ (hV_disj hij).mono (hUV i) (hUV j)
  have hF_lt : ∀ᶠ p : ℕ × ℕ in F, p.1 < p.2 := by
    filter_upwards [hF_len.eventually (eventually_ge_atTop 1)] with p hp; omega
  by_contra hno; push Not at hno
  let a : Fin s₀ → ℝ := fun s ↦ max (((μ : Measure X) (U s)).toReal - α) 0
  have ha_nn : ∀ s, 0 ≤ a s := fun _ ↦ le_max_right _ _
  have hport_U : ∀ s, ((μ : Measure X) (U s)).toReal ≤
      liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((U s).indicator 1) p.1 p.2 x) F :=
    fun s ↦ le_liminf_banachTimeAvg_indicator_of_isOpen_filter hF_lt hx Metric.isOpen_thickening
  have hax : ∀ s, a s ≤
      liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((V s).indicator 1) p.1 p.2 x) F := fun s ↦
    ((max_le (by linarith) ENNReal.toReal_nonneg).trans (hport_U s)).trans <|
      liminf_le_liminf
        (Eventually.of_forall fun p ↦ banachTimeAvg_mono T
          (fun z ↦ Set.indicator_le_indicator_of_subset (hUV s) (fun _ ↦ zero_le_one) z)
          p.1 p.2 x)
        (isBoundedUnder_banachTimeAvg_indicator_filter F T (U s) x).2.1
        (isBoundedUnder_banachTimeAvg_indicator_filter F T (V s) x).2.2.2
  have hay : ∀ s, a s ≤
      liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((V s).indicator 1) p.1 p.2 xm) F := fun s ↦
    max_le (by linarith [hport_U s, hno s]) <|
      le_liminf_of_le (isBoundedUnder_banachTimeAvg_indicator_filter F T (V s) xm).2.2.2
        (Eventually.of_forall fun p ↦ (banachTimeAvg_indicator_mem_Icc T (V s) p.1 p.2 xm).1)
  have hstep := limsup_orbitMatchAvg_le_of_disjoint_sets hF_len T hV_disj
    (by positivity : 0 < 5 * η) hV_diam x xm ha_nn hax hay
  have hsum_U_eq : ∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal =
      ((μ : Measure X) (⋃ s, U s)).toReal := by
    rw [measure_iUnion hU_disj (fun _ ↦ Metric.isOpen_thickening.measurableSet), tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hsum_a_le_one : ∑ s : Fin s₀, a s ≤ 1 := by
    have hle1 : ∑ s : Fin s₀, a s ≤ ∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal :=
      Finset.sum_le_sum fun s _ ↦ max_le (by linarith) ENNReal.toReal_nonneg
    have hle2 : ((μ : Measure X) (⋃ s, U s)).toReal ≤ 1 :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans_eq (by simp)
    linarith
  have hsum_U_ge : 1 - η ≤ ∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal := by
    rw [hsum_U_eq]
    exact hΛ_meas.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (iUnion_mono fun s ↦ Metric.self_subset_thickening hr_pos (Λ s))))
  have hsum_a_ge : 1 - η - (s₀ : ℝ) * α ≤ ∑ s : Fin s₀, a s := by
    have h1 : ∑ s : Fin s₀, (((μ : Measure X) (U s)).toReal - α) ≤ ∑ s : Fin s₀, a s :=
      Finset.sum_le_sum fun s _ ↦ le_max_left _ _
    have h2 : ∑ s : Fin s₀, (((μ : Measure X) (U s)).toReal - α) =
        (∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal) - (s₀ : ℝ) * α := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  have hterm1 : (5 * η) * (∑ s : Fin s₀, a s) ≤ 5 * η :=
    mul_le_of_le_one_right (by positivity) hsum_a_le_one
  have hterm2 : M * (1 - ∑ s : Fin s₀, a s) ≤ M * η + M * (s₀ : ℝ) * α := by
    have hle1 : 1 - ∑ s : Fin s₀, a s ≤ η + (s₀ : ℝ) * α := by linarith
    linarith [mul_le_mul_of_nonneg_left hle1 hM, mul_add M η ((s₀ : ℝ) * α)]
  have hη_eq : 5 * η + M * η = ε / 2 := by
    simp only [η]; field_simp [show (2 * (M + 5) : ℝ) ≠ 0 by positivity]; ring
  have hα_le : M * (s₀ : ℝ) * α ≤ ε / 4 := by
    have hden : 0 < 4 * M * (s₀ : ℝ) + 1 := by positivity
    have hs0_nn : (0 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_nonneg _
    have hdiv : (4 * M * (s₀ : ℝ)) / (4 * M * (s₀ : ℝ) + 1) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    calc
      M * (s₀ : ℝ) * α = (4 * M * (s₀ : ℝ)) / (4 * M * (s₀ : ℝ) + 1) * (ε / 4) := by
        simp only [α]; ring
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = ε / 4 := one_mul _
  linarith

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- General-filter forward implication (`main.tex:1140-1185`): along any nontrivial filter `F` on
`ℕ × ℕ` with `p.1 < p.2` eventually, if every continuous observable `f` has pointwise convergent
window averages along `F` and `orbitMatchAvg` is `F`-equicontinuous at every `x ∈ X`, then the
limiting time average of `f` is continuous on `X`. -/
theorem hasContinuousFilterTimeAvg_of_limsup_orbitMatchAvg_lt {F : Filter (ℕ × ℕ)} [NeBot F]
    (hF_lt : ∀ᶠ p : ℕ × ℕ in F, p.1 < p.2) {T : X → X}
    (hgen : ∀ x : X, ∀ f : C(X, ℝ), ∃ c : ℝ,
      Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) F (𝓝 c))
    (heq : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X,
      dist x y < δ → limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F < ε)
    (f : C(X, ℝ)) :
    ∃ g : C(X, ℝ), ∀ x : X,
      Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) F (𝓝 (g x)) := by
  choose g hg using fun x ↦ hgen x f
  refine ⟨⟨g, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩, hg⟩
  rw [Metric.continuousAt_iff]
  intro v hv
  obtain ⟨L₀, hL₀⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  set L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  have hf_bd : ∀ z : X, |f z| ≤ L := fun z ↦
    le_trans (by simpa [Real.norm_eq_abs] using hL₀ z (mem_univ z)) (le_max_left _ _)
  set η : ℝ := v / (2 * (2 * L + 1))
  have hη : 0 < η := by positivity
  obtain ⟨_, _, ε₁, hε₁, _, hf_uc⟩ := exists_bound_and_uc f hη
  obtain ⟨δ, hδ, hδ'⟩ := heq x (ε₁ * η) (mul_pos hε₁ hη)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hlim_lt : limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F < ε₁ * η :=
    hδ' y (by simpa [dist_comm] using hy)
  have hev_match : ∀ᶠ p : ℕ × ℕ in F, orbitMatchAvg T p.1 p.2 x y < ε₁ * η :=
    eventually_lt_of_limsup_lt hlim_lt (isBoundedUnder_orbitMatchAvg_filter F T x y).1
  have hev_diff : ∀ᶠ p : ℕ × ℕ in F,
      |banachTimeAvg T f p.1 p.2 y - banachTimeAvg T f p.1 p.2 x| ≤ v / 2 := by
    filter_upwards [hF_lt, hev_match] with p hplt hp_match
    rw [abs_sub_comm]
    have h1 := abs_banachTimeAvg_sub_le_of_orbitMatchAvg T f hε₁ hL hf_bd hf_uc hplt x y
    have h2 : (2 * L / ε₁) * orbitMatchAvg T p.1 p.2 x y ≤ (2 * L) * η := by
      have hmul := mul_le_mul_of_nonneg_left hp_match.le (by positivity : 0 ≤ 2 * L / ε₁)
      have hcancel : (2 * L / ε₁) * (ε₁ * η) = (2 * L) * η := by field_simp [hε₁.ne']
      linarith
    have h3 : η + (2 * L) * η = v / 2 := by
      simp only [η]; field_simp [show (2 * L + 1 : ℝ) ≠ 0 by positivity]; ring
    linarith
  have hle : |g y - g x| ≤ v / 2 := le_of_tendsto (((hg y).sub (hg x)).abs) hev_diff
  rw [Real.dist_eq]
  linarith

/-- General-filter converse (`main.tex:1186-1250`): along any nontrivial filter `F` on `ℕ × ℕ` with
`p.2 - p.1 → +∞`, if every `f ∈ C(X, ℝ)` admits a continuous pointwise `F`-limit of
`banachTimeAvg T f`, then `orbitMatchAvg` is `F`-equicontinuous at every `x ∈ X`. -/
theorem limsup_orbitMatchAvg_lt_of_forall_continuous_limit {F : Filter (ℕ × ℕ)} [NeBot F]
    (hF_len : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) F atTop) {T : X → X}
    (hcont : ∀ f : C(X, ℝ), ∃ g : C(X, ℝ), ∀ z : X,
      Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 z) F (𝓝 (g z)))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : X, dist x y < δ →
      limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F < ε := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hF_le : F ≤ banachIntervalFilter := by
    rw [banachIntervalFilter_def]; exact tendsto_iff_comap.mp hF_len
  obtain ⟨μ, hμ⟩ :=
    (forall_tendsto_banachTimeAvg_iff_exists_tendsto_banachEmpiricalMeasure hF_le).mp
      fun f ↦ let ⟨g, hg⟩ := hcont f; ⟨g x, hg x⟩
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  set η : ℝ := ε / (2 * (M + 5))
  have hη : 0 < η := by positivity
  obtain ⟨s₀, Λ, r, _, hΛ_meas, hr_pos, _, hV_disj, hV_diam⟩ :=
    exists_disjoint_thickening_diam_le μ hη
  set α : ℝ := ε / (4 * M * (s₀ : ℝ) + 1)
  have hα : 0 < α := by positivity
  by_contra hno
  push Not at hno
  have hex : ∀ m : ℕ, ∃ y : X, dist x y < 1 / (m + 1 : ℝ) ∧
      ε ≤ limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F :=
    fun m ↦ hno (1 / (m + 1 : ℝ)) (by positivity)
  choose xm hxm_dist hxm_ge using hex
  have hxm_tend : Tendsto xm atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ρ hρ
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hρ)] with m hm
    rw [dist_comm]; exact (hxm_dist m).trans hm
  have hgap : ∀ m : ℕ, ∃ s : Fin s₀,
      liminf (fun p : ℕ × ℕ ↦
          banachTimeAvg T ((Metric.thickening (2 * r) (Λ s)).indicator 1) p.1 p.2 (xm m)) F + α <
      liminf (fun p : ℕ × ℕ ↦
          banachTimeAvg T ((Metric.thickening r (Λ s)).indicator 1) p.1 p.2 x) F :=
    fun m ↦ exists_liminf_gap_of_limsup_orbitMatchAvg_ge hF_len hμ hε hΛ_meas hr_pos hV_disj
      hV_diam (hxm_ge m)
  choose sm hsm using hgap
  have hpig : ∃ s : Fin s₀, ∃ᶠ m : ℕ in atTop, sm m = s := by
    by_contra hall
    push Not at hall
    obtain ⟨m, hm⟩ := (eventually_all.mpr hall).exists
    exact hm (sm m) rfl
  obtain ⟨s, hs_freq⟩ := hpig
  let Us : Set X := Metric.thickening r (Λ s)
  let Vs : Set X := Metric.thickening (2 * r) (Λ s)
  have hcl_sub : closure Us ⊆ Vs :=
    (Metric.closure_thickening_subset_cthickening r (Λ s)).trans
      (Metric.cthickening_subset_thickening' (by positivity) (by linarith) (Λ s))
  obtain ⟨f, hf0, hf1, hfIcc⟩ := exists_continuous_zero_one_of_isClosed
    Metric.isOpen_thickening.isClosed_compl isClosed_closure
    (disjoint_compl_left_iff_subset.mpr hcl_sub)
  have hUf : ∀ z : X, Us.indicator (1 : X → ℝ) z ≤ f z := fun z ↦ by
    by_cases hz : z ∈ Us
    · simp [Set.indicator_of_mem hz, hf1 (subset_closure hz)]
    · simpa [Set.indicator_of_notMem hz] using (hfIcc z).1
  have hfV : ∀ z : X, f z ≤ Vs.indicator (1 : X → ℝ) z := fun z ↦ by
    by_cases hz : z ∈ Vs
    · simpa [Set.indicator_of_mem hz] using (hfIcc z).2
    · have hzc : z ∈ Vsᶜ := hz
      simp [Set.indicator_of_notMem hz, hf0 hzc]
  obtain ⟨g, hg⟩ := hcont f
  have hlim_x : liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (Us.indicator 1) p.1 p.2 x) F ≤ g x := by
    rw [← (hg x).liminf_eq]
    exact liminf_le_liminf
      (Eventually.of_forall fun p ↦ banachTimeAvg_mono T hUf p.1 p.2 x)
      (isBoundedUnder_banachTimeAvg_indicator_filter F T Us x).2.1
      (hg x).isCoboundedUnder_ge
  have hlim_xm : ∀ m : ℕ,
      g (xm m) ≤ liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T (Vs.indicator 1) p.1 p.2 (xm m)) F :=
    fun m ↦ by
      rw [← (hg (xm m)).liminf_eq]
      exact liminf_le_liminf
        (Eventually.of_forall fun p ↦ banachTimeAvg_mono T hfV p.1 p.2 (xm m))
        (hg (xm m)).isBoundedUnder_ge
        (isBoundedUnder_banachTimeAvg_indicator_filter F T Vs (xm m)).2.2.2
  have hg_tend : Tendsto (fun m ↦ g (xm m)) atTop (𝓝 (g x)) :=
    (g.continuous.continuousAt).tendsto.comp hxm_tend
  have hev_close : ∀ᶠ m : ℕ in atTop, g x - α / 2 < g (xm m) :=
    hg_tend.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨m, rfl, hclose⟩ := (hs_freq.and_eventually hev_close).exists
  linarith [hsm m, hlim_x, hlim_xm m]

/-- **Lemma 6.13** (Zheng and Zheng [14]): Let `(X, T)` be a topological dynamical system on a
compact metric space. Then `(X, T)` is weak mean equicontinuous (`IsUpperFContinuous T`) if and only
if for every `f ∈ C(X, ℝ)` the Cesàro time average converges everywhere to a continuous function
(`HasContinuousTimeAvg T f`). -/
theorem isUpperFContinuous_iff_forall_hasContinuousTimeAvg {T : X → X} (hT : Continuous T) :
    IsUpperFContinuous T ↔ ∀ f : C(X, ℝ), HasContinuousTimeAvg T f := by
  let F₁ : Filter (ℕ × ℕ) := Filter.map (fun n : ℕ ↦ (1, n + 1)) atTop
  have hF₁_len : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) F₁ atTop := by
    rw [tendsto_map'_iff]
    exact tendsto_id.congr fun n ↦ (Nat.add_sub_cancel n 1).symm
  have hF₁_lt : ∀ᶠ p : ℕ × ℕ in F₁, p.1 < p.2 :=
    eventually_map.mpr ((eventually_ge_atTop 1).mono fun n hn ↦ by dsimp; omega)
  have hlimsup_eq : ∀ x y : X,
      limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F₁ = upperF T x y := fun x y ↦ by
    simp only [F₁, upperF_def, Filter.limsup_eq, Filter.eventually_map]
  constructor
  · intro hF f
    have hgen : ∀ x : X, ∀ h : C(X, ℝ), ∃ c : ℝ,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T h p.1 p.2 x) F₁ (𝓝 c) := fun x h ↦ by
      obtain ⟨c, hc⟩ := (isGenericPt_iff T x).mp (isGenericPt_of_isUpperFContinuous hT hF x) h
      exact ⟨c, tendsto_map'_iff.mpr (by simpa only [Function.comp_def, ← cesaroTimeAvg_def]
        using hc)⟩
    have heq : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X,
        dist x y < δ → limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F₁ < ε :=
      fun x ε hε ↦ by
        obtain ⟨δ, hδ, hδ'⟩ :=
          (isUpperFContinuousAt_iff T x).mp ((isUpperFContinuous_iff T).mp hF x) ε hε
        exact ⟨δ, hδ, fun y hy ↦ (hlimsup_eq x y).trans_lt (hδ' y hy)⟩
    obtain ⟨g, hg⟩ := hasContinuousFilterTimeAvg_of_limsup_orbitMatchAvg_lt hF₁_lt hgen heq f
    exact hasContinuousTimeAvg_iff.mpr ⟨g, fun x ↦ by
      simpa only [Function.comp_def, ← cesaroTimeAvg_def] using tendsto_map'_iff.mp (hg x)⟩
  · intro hcont
    rw [isUpperFContinuous_iff]
    intro x
    rw [isUpperFContinuousAt_iff]
    intro ε hε
    have hcont' : ∀ f : C(X, ℝ), ∃ g : C(X, ℝ), ∀ z : X,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 z) F₁ (𝓝 (g z)) := fun f ↦ by
      obtain ⟨g, hg⟩ := hasContinuousTimeAvg_iff.mp (hcont f)
      exact ⟨g, fun z ↦ tendsto_map'_iff.mpr
        (by simpa only [Function.comp_def, ← cesaroTimeAvg_def] using hg z)⟩
    obtain ⟨δ, hδ, hδ'⟩ := limsup_orbitMatchAvg_lt_of_forall_continuous_limit hF₁_len hcont' x hε
    exact ⟨δ, hδ, fun y hy ↦ (hlimsup_eq x y).symm.trans_lt (hδ' y hy)⟩

/-- **Lemma 6.13 (generic-point and `timeAvg` form)**: `(X, T)` is weak mean equicontinuous if and
only if every point `x ∈ X` is generic and `timeAvg T f` is continuous for every `f ∈ C(X, ℝ)`. -/
theorem isUpperFContinuous_iff_isGenericPt_and_continuous_timeAvg {T : X → X} (hT : Continuous T) :
    IsUpperFContinuous T ↔
      (∀ x : X, IsGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (timeAvg T f) :=
  (isUpperFContinuous_iff_forall_hasContinuousTimeAvg hT).trans forall_hasContinuousTimeAvg_iff

end GeneralFilterEngine

end Papers.arxiv_2401_09744
