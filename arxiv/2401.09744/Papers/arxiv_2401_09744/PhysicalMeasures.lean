module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2401_09744.InvariantMeasures

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Uniformly Physical Measures and Zero-Distance Loci (Theorem 5.7)

This module formalizes Theorem 5.7 of Yang and Huang, *A note on weak Banach mean equicontinuity*
(`arXiv:2401.09744`, v1), Section 5, characterizing the existence of uniformly physical measures on
a topological dynamical system `(X, T)` with respect to a Borel probability measure `m` via the
product measure `m × m` of the zero-distance loci `zeroBFLocus` ($N(BF)$) and `zeroLowerBFLocus`
($N(\underline{BF})$) intersected with `uniformlyGenericSet ×ˢ uniformlyGenericSet` ($Q \times Q$):

1. **Continuity and Borel measurability**:
   - Continuity of finite-window averages `continuous_banachTimeAvg` and `continuous_orbitMatchAvg`.
   - Borel measurability of the upper and lower weak Banach mean pseudometrics `measurable_upperBF`
     and `measurable_lowerBF`, their zero loci `measurableSet_zeroUpperBFLocus`,
     `measurableSet_zeroBFLocus`, `measurableSet_zeroLowerBFLocus`, their fibers
     `measurableSet_zeroBFFiber`, `measurableSet_zeroLowerBFFiber`, the uniformly generic set
     `measurableSet_uniformlyGenericSet`, and uniform basins `measurableSet_uniformBasin`.
2. **Fiber, basin, and locus identities**:
   - `uniformBasin_subset_uniformlyGenericSet`,
     `zeroBFFiber_subset_uniformlyGenericSet_of_isUniformlyGenericPt`, and
     `uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin` ($B(\mu_{x_0}) = N(BF, x_0)$).
   - `zeroBFLocus_inter_uniformlyGenericSet_prod_eq` ($N(BF) \cap (Q \times Q) = N(\underline{BF})
     \cap (Q \times Q)$) and `uniformBasin_prod_subset_zeroBFLocus_inter`
     ($B(\mu) \times B(\mu) \subseteq N(BF) \cap (Q \times Q)$).
   - `prod_zeroBFLocus_inter_uniformlyGenericSet_prod_eq_setLIntegral`: Tonelli disintegration
     $(m \times m)(N(BF) \cap (Q \times Q)) = \int_Q m(N(BF, x)) \, \mathrm{d}m(x)$.
3. **Characterization of uniformly physical measures (`exists_isUniformlyPhysicalMeasure_tfae`)**:
   Equivalence of `(1)` `∃ μ, IsUniformlyPhysicalMeasure T m μ`,
   `(2)` `0 < (m × m)(zeroBFLocus T ∩ (Q ×ˢ Q))`, and
   `(3)` `0 < (m × m)(zeroLowerBFLocus T ∩ (Q ×ˢ Q))`, together with explicit pairwise `↔` forms
   `exists_isUniformlyPhysicalMeasure_iff_prod_zeroBFLocus_pos` and
   `exists_isUniformlyPhysicalMeasure_iff_prod_zeroLowerBFLocus_pos`.

## Main declarations

- `Papers.arxiv_2401_09744.continuous_banachTimeAvg`
- `Papers.arxiv_2401_09744.continuous_orbitMatchAvg`
- `Papers.arxiv_2401_09744.measurable_upperBF`, `Papers.arxiv_2401_09744.measurable_lowerBF`
- `Papers.arxiv_2401_09744.measurableSet_zeroUpperBFLocus`,
  `Papers.arxiv_2401_09744.measurableSet_zeroBFLocus`,
  `Papers.arxiv_2401_09744.measurableSet_zeroLowerBFLocus`
- `Papers.arxiv_2401_09744.measurableSet_zeroBFFiber`,
  `Papers.arxiv_2401_09744.measurableSet_zeroLowerBFFiber`
- `Papers.arxiv_2401_09744.measurableSet_uniformlyGenericSet`
- `Papers.arxiv_2401_09744.uniformBasin_subset_uniformlyGenericSet`,
  `Papers.arxiv_2401_09744.uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin`,
  `Papers.arxiv_2401_09744.zeroBFFiber_subset_uniformlyGenericSet_of_isUniformlyGenericPt`
- `Papers.arxiv_2401_09744.measurableSet_uniformBasin`
- `Papers.arxiv_2401_09744.zeroBFLocus_inter_uniformlyGenericSet_prod_eq`
- `Papers.arxiv_2401_09744.uniformBasin_prod_subset_zeroBFLocus_inter`
- `Papers.arxiv_2401_09744.prod_zeroBFLocus_inter_uniformlyGenericSet_prod_eq_setLIntegral`
- `Papers.arxiv_2401_09744.exists_isUniformlyPhysicalMeasure_tfae`
- `Papers.arxiv_2401_09744.exists_isUniformlyPhysicalMeasure_iff_prod_zeroBFLocus_pos`
- `Papers.arxiv_2401_09744.exists_isUniformlyPhysicalMeasure_iff_prod_zeroLowerBFLocus_pos`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 5:
- Theorem 5.7 (`main.tex:1051-1081`): `exists_isUniformlyPhysicalMeasure_tfae`,
  `exists_isUniformlyPhysicalMeasure_iff_prod_zeroBFLocus_pos`,
  `exists_isUniformlyPhysicalMeasure_iff_prod_zeroLowerBFLocus_pos`,
  `zeroBFLocus_inter_uniformlyGenericSet_prod_eq` (`main.tex:1061`),
  `uniformBasin_prod_subset_zeroBFLocus_inter` (`main.tex:1066`),
  `prod_zeroBFLocus_inter_uniformlyGenericSet_prod_eq_setLIntegral` (`main.tex:1074`),
  `uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin` (`main.tex:1077`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_09744

/-! ### 1. Continuity of finite-window time and matching averages -/

section Continuity

/-- For a continuous transformation `T : X → X` and a continuous observable `f ∈ C(X, ℝ)`, the
window time average `x ↦ banachTimeAvg T f m n x` is continuous for every `m n : ℕ`. -/
theorem continuous_banachTimeAvg {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (f : C(X, ℝ)) (m n : ℕ) :
    Continuous fun x : X ↦ banachTimeAvg T f m n x := by
  simp only [banachTimeAvg_def]
  fun_prop

/-- For a continuous transformation `T : X → X` on a pseudometric space, the finite-window
permutation matching average `(x, y) ↦ orbitMatchAvg T m n x y` is continuous on `X × X` for every
`m n : ℕ`. -/
theorem continuous_orbitMatchAvg {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (m n : ℕ) :
    Continuous fun p : X × X ↦ orbitMatchAvg T m n p.1 p.2 := by
  classical
  let s : Finset (Equiv.Perm (Finset.Ico m n)) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let F : Equiv.Perm (Finset.Ico m n) → X × X → ℝ := fun σ p ↦
    (∑ k : Finset.Ico m n, dist (T^[k.1] p.1) (T^[(σ k).1] p.2)) / (n - m : ℕ)
  have heq : (fun p : X × X ↦ orbitMatchAvg T m n p.1 p.2) =
      fun p : X × X ↦ s.inf' hs (F · p) := by
    ext p
    rw [orbitMatchAvg_def, permMatchAvg_eq_ciInf]
    refine le_antisymm ?_ ?_
    · exact (Finset.le_inf'_iff hs (F · p)).mpr fun σ _ ↦
        ciInf_le (Set.finite_range _).bddBelow σ
    · exact le_ciInf fun σ ↦ Finset.inf'_le (F · p) (Finset.mem_univ σ)
  rw [heq]
  refine Continuous.finset_inf'_apply hs fun σ _ ↦ ?_
  dsimp [F]
  fun_prop

end Continuity

/-! ### 2. Borel measurability of `upperBF`, `lowerBF`, zero loci, and `uniformlyGenericSet` -/

section Measurability

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Countable filter basis for `banachIntervalFilter` indexed by minimum window length `L : ℕ`. -/
private lemma hasBasis_banachIntervalFilter :
    banachIntervalFilter.HasBasis (fun _ : ℕ ↦ True)
      (fun L : ℕ ↦ {q : ℕ × ℕ | L ≤ q.2 - q.1}) := by
  rw [banachIntervalFilter_def]
  exact atTop_basis.comap (fun q : ℕ × ℕ ↦ q.2 - q.1)

/-- Representation of `limsup` along `banachIntervalFilter` in `ℝ≥0∞` as a countable inf-sup. -/
private lemma limsup_banachIntervalFilter_ennreal_eq (u : ℕ × ℕ → ℝ≥0∞) :
    limsup u banachIntervalFilter =
      ⨅ L : ℕ, ⨆ q : {q : ℕ × ℕ // L ≤ q.2 - q.1}, u q.1 := by
  rw [hasBasis_banachIntervalFilter.limsup_eq_iInf_iSup]
  simp only [iInf_true, iSup_subtype']
  rfl

/-- Representation of `liminf` along `banachIntervalFilter` in `ℝ≥0∞` as a countable sup-inf. -/
private lemma liminf_banachIntervalFilter_ennreal_eq (u : ℕ × ℕ → ℝ≥0∞) :
    liminf u banachIntervalFilter =
      ⨆ L : ℕ, ⨅ q : {q : ℕ × ℕ // L ≤ q.2 - q.1}, u q.1 := by
  rw [hasBasis_banachIntervalFilter.liminf_eq_iSup_iInf]
  simp only [iSup_true, iInf_subtype']
  rfl

/-- On a compact metric space with the Borel `σ`-algebra, `(x, y) ↦ upperBF T x y` is Borel
measurable on `X × X` whenever `T` is continuous. -/
theorem measurable_upperBF {T : X → X} (hT : Continuous T) :
    Measurable fun p : X × X ↦ upperBF T p.1 p.2 := by
  have heq : (fun p : X × X ↦ upperBF T p.1 p.2) = fun p : X × X ↦
      (⨅ L : ℕ, ⨆ q : {q : ℕ × ℕ // L ≤ q.2 - q.1},
        ENNReal.ofReal (orbitMatchAvg T q.1.1 q.1.2 p.1 p.2)).toReal := by
    ext p
    rw [← limsup_banachIntervalFilter_ennreal_eq
      (fun q : ℕ × ℕ ↦ ENNReal.ofReal (orbitMatchAvg T q.1 q.2 p.1 p.2))]
    have hmap : ENNReal.ofReal (upperBF T p.1 p.2) =
        limsup (fun q : ℕ × ℕ ↦ ENNReal.ofReal (orbitMatchAvg T q.1 q.2 p.1 p.2))
          banachIntervalFilter := by
      rw [upperBF_def]
      exact Monotone.map_limsup_of_continuousAt (f := ENNReal.ofReal)
        (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
        (fun q : ℕ × ℕ ↦ orbitMatchAvg T q.1 q.2 p.1 p.2)
        ENNReal.continuous_ofReal.continuousAt
        (isBoundedUnder_orbitMatchAvg T p.1 p.2).1
        (isBoundedUnder_orbitMatchAvg T p.1 p.2).2.2.1
    rw [← hmap, ENNReal.toReal_ofReal (upperBF_nonneg T p.1 p.2)]
  rw [heq]
  refine (Measurable.iInf fun L ↦ Measurable.iSup fun q ↦ ?_).ennreal_toReal
  exact (ENNReal.continuous_ofReal.comp (continuous_orbitMatchAvg hT q.1.1 q.1.2)).measurable

/-- On a compact metric space with the Borel `σ`-algebra, `(x, y) ↦ lowerBF T x y` is Borel
measurable on `X × X` whenever `T` is continuous. -/
theorem measurable_lowerBF {T : X → X} (hT : Continuous T) :
    Measurable fun p : X × X ↦ lowerBF T p.1 p.2 := by
  have heq : (fun p : X × X ↦ lowerBF T p.1 p.2) = fun p : X × X ↦
      (⨆ L : ℕ, ⨅ q : {q : ℕ × ℕ // L ≤ q.2 - q.1},
        ENNReal.ofReal (orbitMatchAvg T q.1.1 q.1.2 p.1 p.2)).toReal := by
    ext p
    rw [← liminf_banachIntervalFilter_ennreal_eq
      (fun q : ℕ × ℕ ↦ ENNReal.ofReal (orbitMatchAvg T q.1 q.2 p.1 p.2))]
    have hmap : ENNReal.ofReal (lowerBF T p.1 p.2) =
        liminf (fun q : ℕ × ℕ ↦ ENNReal.ofReal (orbitMatchAvg T q.1 q.2 p.1 p.2))
          banachIntervalFilter := by
      rw [lowerBF_def]
      exact Monotone.map_liminf_of_continuousAt (f := ENNReal.ofReal)
        (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
        (fun q : ℕ × ℕ ↦ orbitMatchAvg T q.1 q.2 p.1 p.2)
        ENNReal.continuous_ofReal.continuousAt
        (isBoundedUnder_orbitMatchAvg T p.1 p.2).2.2.2
        (isBoundedUnder_orbitMatchAvg T p.1 p.2).2.1
    rw [← hmap, ENNReal.toReal_ofReal (lowerBF_nonneg T p.1 p.2)]
  rw [heq]
  refine (Measurable.iSup fun L ↦ Measurable.iInf fun q ↦ ?_).ennreal_toReal
  exact (ENNReal.continuous_ofReal.comp (continuous_orbitMatchAvg hT q.1.1 q.1.2)).measurable

/-- The zero locus `zeroUpperBFLocus T` ($N(\overline{BF})$) is Borel measurable in `X × X` whenever
`T` is continuous. -/
theorem measurableSet_zeroUpperBFLocus {T : X → X} (hT : Continuous T) :
    MeasurableSet (zeroUpperBFLocus T) := by
  rw [zeroUpperBFLocus_def]
  exact (measurable_upperBF hT) (measurableSet_singleton 0)

/-- The zero locus `zeroBFLocus T` ($N(BF)$) is Borel measurable in `X × X` whenever `T` is
continuous. -/
theorem measurableSet_zeroBFLocus {T : X → X} (hT : Continuous T) :
    MeasurableSet (zeroBFLocus T) := by
  rw [← zeroUpperBFLocus_eq_zeroBFLocus]
  exact measurableSet_zeroUpperBFLocus hT

/-- The lower zero locus `zeroLowerBFLocus T` ($N(\underline{BF})$) is Borel measurable in `X × X`
whenever `T` is continuous. -/
theorem measurableSet_zeroLowerBFLocus {T : X → X} (hT : Continuous T) :
    MeasurableSet (zeroLowerBFLocus T) := by
  rw [zeroLowerBFLocus_def]
  exact (measurable_lowerBF hT) (measurableSet_singleton 0)

/-- Every fiber `zeroBFFiber T x` ($N(BF, x)$) is Borel measurable in `X` whenever `T` is
continuous. -/
theorem measurableSet_zeroBFFiber {T : X → X} (hT : Continuous T) (x : X) :
    MeasurableSet (zeroBFFiber T x) := by
  rw [zeroBFFiber_def]
  exact measurable_prodMk_left (measurableSet_zeroBFLocus hT)

/-- Every lower fiber `zeroLowerBFFiber T x` ($N(\underline{BF}, x)$) is Borel measurable in `X`
whenever `T` is continuous. -/
theorem measurableSet_zeroLowerBFFiber {T : X → X} (hT : Continuous T) (x : X) :
    MeasurableSet (zeroLowerBFFiber T x) := by
  rw [zeroLowerBFFiber_def]
  exact measurable_prodMk_left (measurableSet_zeroLowerBFLocus hT)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Uniform norm comparison for `banachTimeAvg` on nonempty windows `m < n`. -/
private lemma abs_banachTimeAvg_sub_le_dist (T : X → X) (f g : C(X, ℝ))
    {m n : ℕ} (hmn : m < n) (x : X) :
    |banachTimeAvg T f m n x - banachTimeAvg T g m n x| ≤ dist f g := by
  have hpos : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [banachTimeAvg_def, banachTimeAvg_def, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |∑ k ∈ Finset.Ico m n, (f (T^[k] x) - g (T^[k] x))|
      ≤ ∑ k ∈ Finset.Ico m n, |f (T^[k] x) - g (T^[k] x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Ico m n, dist f g :=
        Finset.sum_le_sum fun k _ ↦ by
          simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) (T^[k] x)
    _ = dist f g * (n - m : ℕ) := by simp [Nat.card_Ico, mul_comm]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Countable Cauchy characterization of `IsUniformlyGenericPt T x` along a dense sequence
`φ : ℕ → C(X, ℝ)`. -/
private lemma isUniformlyGenericPt_iff_forall_dense_seq {T : X → X}
    {φ : ℕ → C(X, ℝ)} (hφ : DenseRange φ) (x : X) :
    IsUniformlyGenericPt T x ↔
      ∀ k j : ℕ, ∃ L : ℕ, ∀ q₁ q₂ : {q : ℕ × ℕ // L ≤ q.2 - q.1},
        |banachTimeAvg T (φ k) q₁.1.1 q₁.1.2 x -
          banachTimeAvg T (φ k) q₂.1.1 q₂.1.2 x| ≤ 1 / (j + 1 : ℝ) := by
  constructor
  · intro hx k j
    obtain ⟨c, hc⟩ := (isUniformlyGenericPt_iff T x).mp hx (φ k)
    have hε : (0 : ℝ) < 1 / (2 * (j + 1 : ℝ)) := by positivity
    have hev : ∀ᶠ p : ℕ × ℕ in banachIntervalFilter,
        dist (banachTimeAvg T (φ k) p.1 p.2 x) c < 1 / (2 * (j + 1 : ℝ)) :=
      Metric.tendsto_nhds.mp hc _ hε
    obtain ⟨L, hL⟩ := eventually_banachIntervalFilter.mp hev
    refine ⟨L, fun q₁ q₂ ↦ ?_⟩
    have h1 := hL q₁.1.1 q₁.1.2 q₁.2
    have h2 := hL q₂.1.1 q₂.1.2 q₂.2
    rw [Real.dist_eq] at h1 h2
    have htri := abs_sub_le (banachTimeAvg T (φ k) q₁.1.1 q₁.1.2 x) c
      (banachTimeAvg T (φ k) q₂.1.1 q₂.1.2 x)
    rw [abs_sub_comm c] at htri
    have hsum : 1 / (2 * (j + 1 : ℝ)) + 1 / (2 * (j + 1 : ℝ)) = 1 / (j + 1 : ℝ) := by
      field_simp [show (j + 1 : ℝ) ≠ 0 by positivity]
      ring
    linarith
  · intro h
    rw [isUniformlyGenericPt_iff]
    intro f
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hφ f (ε / 3) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 3)
    obtain ⟨L, hL⟩ := h k j
    let S : Set (ℕ × ℕ) := {q : ℕ × ℕ | max L 1 ≤ q.2 - q.1}
    have hS_mem : S ∈ banachIntervalFilter :=
      eventually_banachIntervalFilter.mpr ⟨max L 1, fun _ _ hle ↦ hle⟩
    refine ⟨(fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 x) '' S,
      Filter.image_mem_map hS_mem, ?_⟩
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    have hp₁_lt : p₁.1 < p₁.2 := by
      have : 1 ≤ p₁.2 - p₁.1 := (le_max_right L 1).trans hp₁
      omega
    have hp₂_lt : p₂.1 < p₂.2 := by
      have : 1 ≤ p₂.2 - p₂.1 := (le_max_right L 1).trans hp₂
      omega
    have hd₁ := (abs_banachTimeAvg_sub_le_dist T f (φ k) hp₁_lt x).trans_lt hk
    have hd₂ := (abs_banachTimeAvg_sub_le_dist T f (φ k) hp₂_lt x).trans_lt hk
    have hmid :=
      (hL ⟨p₁, (le_max_left L 1).trans hp₁⟩ ⟨p₂, (le_max_left L 1).trans hp₂⟩).trans_lt hj
    rw [Real.dist_eq]
    have htri₁ := abs_sub_le (banachTimeAvg T f p₁.1 p₁.2 x)
      (banachTimeAvg T (φ k) p₁.1 p₁.2 x) (banachTimeAvg T f p₂.1 p₂.2 x)
    have htri₂ := abs_sub_le (banachTimeAvg T (φ k) p₁.1 p₁.2 x)
      (banachTimeAvg T (φ k) p₂.1 p₂.2 x) (banachTimeAvg T f p₂.1 p₂.2 x)
    rw [abs_sub_comm (banachTimeAvg T (φ k) p₂.1 p₂.2 x)] at htri₂
    linarith

/-- The set `uniformlyGenericSet T` ($Q$) of uniformly generic points is Borel measurable in `X`
whenever `T` is continuous. -/
theorem measurableSet_uniformlyGenericSet {T : X → X} (hT : Continuous T) :
    MeasurableSet (uniformlyGenericSet T) := by
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  have heq : uniformlyGenericSet T =
      ⋂ k : ℕ, ⋂ j : ℕ, ⋃ L : ℕ,
        ⋂ q₁ : {q : ℕ × ℕ // L ≤ q.2 - q.1},
        ⋂ q₂ : {q : ℕ × ℕ // L ≤ q.2 - q.1},
          {x : X | |banachTimeAvg T (φ k) q₁.1.1 q₁.1.2 x -
            banachTimeAvg T (φ k) q₂.1.1 q₂.1.2 x| ≤ 1 / (j + 1 : ℝ)} := by
    ext x
    simp only [mem_uniformlyGenericSet_iff, isUniformlyGenericPt_iff_forall_dense_seq hφ,
      mem_iInter, mem_iUnion, mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iUnion fun L ↦ MeasurableSet.iInter fun q₁ ↦
      MeasurableSet.iInter fun q₂ ↦ IsClosed.measurableSet ?_
  exact isClosed_le
    (((continuous_banachTimeAvg hT (φ k) q₁.1.1 q₁.1.2).sub
      (continuous_banachTimeAvg hT (φ k) q₂.1.1 q₂.1.2)).abs)
    continuous_const

end Measurability

/-! ### 3. Uniform basins, zero-distance fibers, and uniformly physical measures (Theorem 5.7) -/

section PhysicalMeasures

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma mem_zeroBFFiber_iff_mem_zeroBFLocus {T : X → X} {x y : X} :
    y ∈ zeroBFFiber T x ↔ (x, y) ∈ zeroBFLocus T := by
  rw [zeroBFFiber_def, mem_ofPred_eq]

/-- Every uniform basin `uniformBasin T μ` is contained in `uniformlyGenericSet T`
($B(\mu) \subseteq Q$). -/
theorem uniformBasin_subset_uniformlyGenericSet (T : X → X) (μ : ProbabilityMeasure X) :
    uniformBasin T μ ⊆ uniformlyGenericSet T := fun _ hx ↦
  mem_uniformlyGenericSet_iff.mpr
    (isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure.mpr
      ⟨μ, mem_uniformBasin_iff.mp hx⟩)

/-- If `x₀ ∈ uniformBasin T μ₀`, then the uniform basin of `μ₀` coincides with the zero-distance
fiber of `x₀`: `uniformBasin T μ₀ = zeroBFFiber T x₀` ($B(\mu_0) = N(BF, x_0)$). -/
theorem uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin {T : X → X} {μ₀ : ProbabilityMeasure X}
    {x₀ : X} (hx₀ : x₀ ∈ uniformBasin T μ₀) :
    uniformBasin T μ₀ = zeroBFFiber T x₀ := by
  have hx₀_set : banachMeasureSet T x₀ = {μ₀} :=
    tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton.mp
      (mem_uniformBasin_iff.mp hx₀)
  have hx₀_gen : IsUniformlyGenericPt T x₀ :=
    isUniformlyGenericPt_iff_exists_banachMeasureSet_eq_singleton.mpr ⟨μ₀, hx₀_set⟩
  ext y
  rw [mem_uniformBasin_iff, tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton,
    mem_zeroBFFiber_iff_mem_zeroBFLocus,
    bfDist_eq_zero_iff_banachMeasureSet_eq_of_isUniformlyGenericPt hx₀_gen, hx₀_set, eq_comm]

omit [MeasurableSpace X] [BorelSpace X] in
/-- If `x` is uniformly generic, then `zeroBFFiber T x ⊆ uniformlyGenericSet T`. -/
theorem zeroBFFiber_subset_uniformlyGenericSet_of_isUniformlyGenericPt {T : X → X} {x : X}
    (hx : IsUniformlyGenericPt T x) :
    zeroBFFiber T x ⊆ uniformlyGenericSet T := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure.mp hx
  have hx_bas : x ∈ uniformBasin T μ := mem_uniformBasin_iff.mpr hμ
  rw [← uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin hx_bas]
  exact uniformBasin_subset_uniformlyGenericSet T μ

/-- Every uniform basin `uniformBasin T μ` ($B(\mu)$) is Borel measurable in `X` whenever `T` is
continuous. -/
theorem measurableSet_uniformBasin {T : X → X} (hT : Continuous T) (μ : ProbabilityMeasure X) :
    MeasurableSet (uniformBasin T μ) := by
  rcases (uniformBasin T μ).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]
    exact MeasurableSet.empty
  · rw [uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin hx₀]
    exact measurableSet_zeroBFFiber hT x₀

omit [MeasurableSpace X] [BorelSpace X] in
/-- On `uniformlyGenericSet T ×ˢ uniformlyGenericSet T` ($Q \times Q$), the zero loci `zeroBFLocus`
and `zeroLowerBFLocus` agree: $N(BF) \cap (Q \times Q) = N(\underline{BF}) \cap (Q \times Q)$. -/
theorem zeroBFLocus_inter_uniformlyGenericSet_prod_eq (T : X → X) :
    zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T) =
      zeroLowerBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T) := by
  refine Subset.antisymm (inter_subset_inter_left _ (zeroBFLocus_subset_zeroLowerBFLocus T)) ?_
  rintro ⟨x, y⟩ ⟨hlo, hx, hy⟩
  have hbf : HasBF T x y :=
    hasBF_of_isUniformlyGenericPt (mem_uniformlyGenericSet_iff.mp hx)
      (mem_uniformlyGenericSet_iff.mp hy)
  have heq : upperBF T x y = lowerBF T x y := (hasBF_iff T x y).mp hbf
  have hlo' : lowerBF T x y = 0 := mem_zeroLowerBFLocus_iff.mp hlo
  exact ⟨mem_zeroBFLocus_iff.mpr ⟨hbf, by dsimp; rw [bfDist_def, heq, hlo']⟩, hx, hy⟩

/-- For every Borel probability measure `μ`, the Cartesian square of its uniform basin is contained
in `zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T)`:
$B(\mu) \times B(\mu) \subseteq N(BF) \cap (Q \times Q)$. -/
theorem uniformBasin_prod_subset_zeroBFLocus_inter (T : X → X) (μ : ProbabilityMeasure X) :
    uniformBasin T μ ×ˢ uniformBasin T μ ⊆
      zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hfib : y ∈ zeroBFFiber T x := by
    rwa [← uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin hx]
  exact ⟨mem_zeroBFFiber_iff_mem_zeroBFLocus.mp hfib,
    uniformBasin_subset_uniformlyGenericSet T μ hx,
    uniformBasin_subset_uniformlyGenericSet T μ hy⟩

/-- Tonelli disintegration of the product measure of `zeroBFLocus T ∩ (Q ×ˢ Q)`:
$(m \times m)(N(BF) \cap (Q \times Q)) = \int_Q m(N(BF, x)) \, \mathrm{d}m(x)$. -/
theorem prod_zeroBFLocus_inter_uniformlyGenericSet_prod_eq_setLIntegral {T : X → X}
    (hT : Continuous T) (m : ProbabilityMeasure X) :
    ((m : Measure X).prod (m : Measure X))
        (zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T)) =
      ∫⁻ x in uniformlyGenericSet T, (m : Measure X) (zeroBFFiber T x) ∂(m : Measure X) := by
  have hS : MeasurableSet (zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T)) :=
    (measurableSet_zeroBFLocus hT).inter
      ((measurableSet_uniformlyGenericSet hT).prod (measurableSet_uniformlyGenericSet hT))
  rw [Measure.prod_apply hS, ← lintegral_indicator (measurableSet_uniformlyGenericSet hT)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ uniformlyGenericSet T
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_prod, ← mem_zeroBFFiber_iff_mem_zeroBFLocus]
    exact ⟨fun h ↦ h.1, fun h ↦
      ⟨h, hx, zeroBFFiber_subset_uniformlyGenericSet_of_isUniformlyGenericPt
        (mem_uniformlyGenericSet_iff.mp hx) h⟩⟩
  · rw [indicator_of_notMem hx]
    have hemp : Prod.mk x ⁻¹'
        (zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T)) = ∅ := by
      ext y
      simp [hx]
    simp [hemp]

/-- Characterization of the existence of uniformly physical measures on a compact metric Borel
dynamical system `(X, T)` with respect to a Borel probability measure `m`: the existence of a
uniformly physical measure `μ` is equivalent both to
`0 < (m × m)(zeroBFLocus T ∩ (Q ×ˢ Q))` and to `0 < (m × m)(zeroLowerBFLocus T ∩ (Q ×ˢ Q))`,
where `Q = uniformlyGenericSet T`. -/
theorem exists_isUniformlyPhysicalMeasure_tfae {T : X → X} (hT : Continuous T)
    (m : ProbabilityMeasure X) :
    List.TFAE
      [∃ μ : ProbabilityMeasure X, IsUniformlyPhysicalMeasure T m μ,
       0 < ((m : Measure X).prod (m : Measure X))
         (zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T)),
       0 < ((m : Measure X).prod (m : Measure X))
         (zeroLowerBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T))] := by
  tfae_have 2 ↔ 3 := by
    rw [zeroBFLocus_inter_uniformlyGenericSet_prod_eq]
  tfae_have 1 → 2 := by
    rintro ⟨μ, hμ⟩
    have hμ_pos : 0 < (m : Measure X) (uniformBasin T μ) := (isUniformlyPhysicalMeasure_iff.mp hμ).2
    have hprod_pos : 0 < ((m : Measure X).prod (m : Measure X))
        (uniformBasin T μ ×ˢ uniformBasin T μ) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hμ_pos.ne' hμ_pos.ne'
    exact hprod_pos.trans_le (measure_mono (uniformBasin_prod_subset_zeroBFLocus_inter T μ))
  tfae_have 2 → 1 := by
    intro hpos
    have hex : ∃ x₀ ∈ uniformlyGenericSet T, 0 < (m : Measure X) (zeroBFFiber T x₀) := by
      by_contra! hzero
      rw [prod_zeroBFLocus_inter_uniformlyGenericSet_prod_eq_setLIntegral hT m,
        ← lintegral_indicator (measurableSet_uniformlyGenericSet hT)] at hpos
      have hind_zero : (uniformlyGenericSet T).indicator
          (fun x ↦ (m : Measure X) (zeroBFFiber T x)) = 0 := by
        ext x
        by_cases hx : x ∈ uniformlyGenericSet T
        · simp [indicator_of_mem hx, nonpos_iff_eq_zero.mp (hzero x hx)]
        · simp [indicator_of_notMem hx]
      rw [hind_zero] at hpos
      simp at hpos
    obtain ⟨x₀, hx₀_Q, hx₀_pos⟩ := hex
    obtain ⟨μ₀, hμ₀_tend⟩ :=
      isUniformlyGenericPt_iff_exists_tendsto_banachEmpiricalMeasure.mp
        (mem_uniformlyGenericSet_iff.mp hx₀_Q)
    have hx₀_bas : x₀ ∈ uniformBasin T μ₀ := mem_uniformBasin_iff.mpr hμ₀_tend
    have hμ₀_mem : μ₀ ∈ banachMeasureSet T x₀ := by
      rw [tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton.mp hμ₀_tend]
      exact mem_singleton μ₀
    refine ⟨μ₀, isUniformlyPhysicalMeasure_iff.mpr
      ⟨measurePreserving_of_mem_banachMeasureSet hT hμ₀_mem, ?_⟩⟩
    rwa [uniformBasin_eq_zeroBFFiber_of_mem_uniformBasin hx₀_bas]
  tfae_finish

/-- Equivalence `(1) ↔ (2)`: `(X, T)` admits a uniformly physical measure with respect to `m` if and
only if `(m × m)(zeroBFLocus T ∩ (Q ×ˢ Q)) > 0`. -/
theorem exists_isUniformlyPhysicalMeasure_iff_prod_zeroBFLocus_pos {T : X → X}
    (hT : Continuous T) (m : ProbabilityMeasure X) :
    (∃ μ : ProbabilityMeasure X, IsUniformlyPhysicalMeasure T m μ) ↔
      0 < ((m : Measure X).prod (m : Measure X))
        (zeroBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T)) :=
  (exists_isUniformlyPhysicalMeasure_tfae hT m).out 1 2

/-- Equivalence `(1) ↔ (3)`: `(X, T)` admits a uniformly physical measure with respect to `m` if and
only if `(m × m)(zeroLowerBFLocus T ∩ (Q ×ˢ Q)) > 0`. -/
theorem exists_isUniformlyPhysicalMeasure_iff_prod_zeroLowerBFLocus_pos {T : X → X}
    (hT : Continuous T) (m : ProbabilityMeasure X) :
    (∃ μ : ProbabilityMeasure X, IsUniformlyPhysicalMeasure T m μ) ↔
      0 < ((m : Measure X).prod (m : Measure X))
        (zeroLowerBFLocus T ∩ (uniformlyGenericSet T ×ˢ uniformlyGenericSet T)) :=
  (exists_isUniformlyPhysicalMeasure_tfae hT m).out 1 3

end PhysicalMeasures

end Papers.arxiv_2401_09744
