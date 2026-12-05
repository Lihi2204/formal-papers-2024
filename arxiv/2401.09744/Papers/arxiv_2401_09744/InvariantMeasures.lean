module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.UniformlyGeneric

import PaperLib.Analysis.ErgodicDualityPrinciple.ErgodicOptimization
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Circle.ExpandingMap
import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Invariant Measures and Unique Ergodicity (Propositions 5.1–5.3, Theorems 5.4 & 5.6, Corollary 5.5)

This module formalizes Propositions 5.1–5.3, Theorem 5.4, Corollary 5.5, and Theorem 5.6 of Yang
and Huang, *A note on weak Banach mean equicontinuity* (`arXiv:2401.09744`, v1), Section 5 (Theorem
5.7 on uniformly physical measures is proved in `PhysicalMeasures.lean`):

1. **Proposition 5.1 (`banachMeasureSet_eq_of_bfDist_eq_zero`)**: If `(x, y) ∈ zeroBFLocus T`, then
   `banachMeasureSet T x = banachMeasureSet T y` ($M_{B,x} = M_{B,y}$).
2. **Proposition 5.2 (`banachMeasureSet_inter_nonempty_of_lowerBF_eq_zero`)**: If
   `lowerBF T x y = 0`, then `(banachMeasureSet T x ∩ banachMeasureSet T y).Nonempty`.
3. **Proposition 5.3 (`bfDist_eq_zero_iff_banachMeasureSet_eq_of_isUniformlyGenericPt`)**: If `x`
   is a uniformly generic point, then `(x, y) ∈ zeroBFLocus T` if and only if
   `banachMeasureSet T x = banachMeasureSet T y`.
4. **Theorem 5.4 (`isUniquelyErgodic_iff_zeroBFLocus_eq_univ`,
   `isUniquelyErgodic_iff_zeroUpperBFLocus_eq_univ`)**: `(X, T)` is uniquely ergodic if and only if
   $N(BF) = X \times X$ if and only if $N(\overline{BF}) = X \times X$.
5. **Corollary 5.5 (`isUniquelyErgodic_of_isPointTransitive_isUpperBFContinuous`,
   `isUniquelyErgodic_of_isTopologicallyTransitive_isUpperBFContinuous`)**: Every transitive weak
   Banach mean equicontinuous system is uniquely ergodic.
6. **Theorem 5.6 (`zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic`,
   `isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_ergodic_uniformBasin_nonempty`,
   `isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_uniformlyGenericSet_eq_univ`)**: Unconditional
   forward direction (`IsUniquelyErgodic T → zeroLowerBFLocus T = Set.univ`) and two sharp repaired
   equivalences.

## Main declarations

- `Papers.arxiv_2401_09744.abs_banachTimeAvg_sub_le_of_orbitMatchAvg`
- `Papers.arxiv_2401_09744.banachMeasureSet_eq_of_bfDist_eq_zero` (Proposition 5.1)
- `Papers.arxiv_2401_09744.banachMeasureSet_inter_nonempty_of_lowerBF_eq_zero` (Proposition 5.2)
- `Papers.arxiv_2401_09744.bfDist_eq_zero_iff_banachMeasureSet_eq_of_isUniformlyGenericPt`
  (Proposition 5.3)
- `Papers.arxiv_2401_09744.isUniquelyErgodic_iff_zeroBFLocus_eq_univ`,
  `Papers.arxiv_2401_09744.isUniquelyErgodic_iff_zeroUpperBFLocus_eq_univ` (Theorem 5.4)
- `Papers.arxiv_2401_09744.isUniquelyErgodic_of_isPointTransitive_isUpperBFContinuous`,
  `Papers.arxiv_2401_09744.isUniquelyErgodic_of_isTopologicallyTransitive_isUpperBFContinuous`
  (Corollary 5.5)
- `Papers.arxiv_2401_09744.zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic` (Theorem 5.6, forward)
- `isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_ergodic_uniformBasin_nonempty` (Theorem 5.6)
- `isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_uniformlyGenericSet_eq_univ` (Theorem 5.6)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 5:
- Proposition 5.1 (`main.tex:935-986`): `banachMeasureSet_eq_of_bfDist_eq_zero`.
- Proposition 5.2 (`main.tex:990-1001`): `banachMeasureSet_inter_nonempty_of_lowerBF_eq_zero`.
- Proposition 5.3 (`main.tex:1005-1017`):
  `bfDist_eq_zero_iff_banachMeasureSet_eq_of_isUniformlyGenericPt`.
- Theorem 5.4 (`main.tex:1021-1025`): `isUniquelyErgodic_iff_zeroBFLocus_eq_univ`,
  `isUniquelyErgodic_iff_zeroUpperBFLocus_eq_univ`.
- Corollary 5.5 (`main.tex:1031-1039`):
  `isUniquelyErgodic_of_isPointTransitive_isUpperBFContinuous`.
- Theorem 5.6 (`main.tex:1043-1047`): `zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic`,
  `isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_ergodic_uniformBasin_nonempty`,
  `isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_uniformlyGenericSet_eq_univ`.

## Formalization Notes

In `main.tex:1025` (Theorem 5.4) and `main.tex:1047` (Theorem 5.6), the source cites Kerr and Li
([4], Theorem 4.28, p. 90) to claim that every ergodic measure $\mu$ admits a *uniformly* generic
point ($M_{B,x} = \{\mu\}$), whereas Birkhoff's pointwise ergodic theorem yields standard generic
points (`cesaroTimeAvg` convergence). Theorem 5.4 remains true unconditionally (proved here via
dominated convergence on $\mu \times \mu_0$). In Theorem 5.6 (`arXiv:2401.09744v1`,
`main.tex:1043-1047`), the forward implication holds unconditionally, whereas the unguarded
converse fails on a compact difference-basis subshift `X ⊆ (ℕ → Bool)` constructed in
`Theorem56Counterexample.lean`; we prove both sharp repaired equivalences (under nonemptiness of
ergodic uniform basins and under `uniformlyGenericSet T = Set.univ`). See
`README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2401_09744

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### 1. Continuous-observable comparison via `orbitMatchAvg` -/

section ObservableComparison

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Fundamental comparison inequality (used in Proposition 5.1, Proposition 5.2, and Theorem 6.12):
if `|f(x₁) - f(x₂)| ≤ ε` whenever `dist x₁ x₂ < δ` (`δ > 0`) and `|f z| ≤ L` for all `z`, then
for any `m < n`, `|banachTimeAvg T f m n x - banachTimeAvg T f m n y| ≤`
`ε + (2 * L / δ) * orbitMatchAvg T m n x y`. -/
lemma abs_banachTimeAvg_sub_le_of_orbitMatchAvg (T : X → X) (f : C(X, ℝ))
    {ε δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hf_bd : ∀ z : X, |f z| ≤ L)
    (hf_uc : ∀ z₁ z₂ : X, dist z₁ z₂ < δ → |f z₁ - f z₂| ≤ ε)
    {m n : ℕ} (hmn : m < n) (x y : X) :
    |banachTimeAvg T f m n x - banachTimeAvg T f m n y| ≤
      ε + (2 * L / δ) * orbitMatchAvg T m n x y := by
  classical
  set N : ℕ := n - m
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨σ, hσ⟩ := exists_perm_eq_permMatchSum m n (fun k ↦ T^[k] x) (fun k ↦ T^[k] y)
  have hperm_sum : ∑ k ∈ Finset.Ico m n, f (T^[k] y) =
      ∑ k : Finset.Ico m n, f (T^[(σ k).1] y) := by
    rw [← Finset.sum_coe_sort (Finset.Ico m n)]
    exact (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
  have hdiff : banachTimeAvg T f m n x - banachTimeAvg T f m n y =
      (∑ k : Finset.Ico m n, (f (T^[k.1] x) - f (T^[(σ k).1] y))) / (N : ℝ) := by
    rw [banachTimeAvg_def, banachTimeAvg_def, ← sub_div, hperm_sum,
      ← Finset.sum_coe_sort (Finset.Ico m n), Finset.sum_sub_distrib]
  rw [hdiff, abs_div, abs_of_pos hN]
  let near : Finset (Finset.Ico m n) :=
    Finset.univ.filter fun k : Finset.Ico m n ↦ dist (T^[k.1] x) (T^[(σ k).1] y) < δ
  let far : Finset (Finset.Ico m n) :=
    Finset.univ.filter fun k : Finset.Ico m n ↦ ¬ dist (T^[k.1] x) (T^[(σ k).1] y) < δ
  have hsplit : ∑ k : Finset.Ico m n, |f (T^[k.1] x) - f (T^[(σ k).1] y)| =
      ∑ k ∈ near, |f (T^[k.1] x) - f (T^[(σ k).1] y)| +
      ∑ k ∈ far, |f (T^[k.1] x) - f (T^[(σ k).1] y)| :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Finset.Ico m n ↦ dist (T^[k.1] x) (T^[(σ k).1] y) < δ) _).symm
  have hnear_le : ∑ k ∈ near, |f (T^[k.1] x) - f (T^[(σ k).1] y)| ≤ (near.card : ℝ) * ε := by
    calc
      ∑ k ∈ near, |f (T^[k.1] x) - f (T^[(σ k).1] y)| ≤ ∑ _k ∈ near, ε :=
        Finset.sum_le_sum fun k hk ↦ hf_uc _ _ (Finset.mem_filter.mp hk).2
      _ = (near.card : ℝ) * ε := by simp
  have hfar_le : ∑ k ∈ far, |f (T^[k.1] x) - f (T^[(σ k).1] y)| ≤ (far.card : ℝ) * (2 * L) := by
    calc
      ∑ k ∈ far, |f (T^[k.1] x) - f (T^[(σ k).1] y)| ≤ ∑ _k ∈ far, (2 * L) :=
        Finset.sum_le_sum fun k _ ↦ by
          have h1 := hf_bd (T^[k.1] x)
          have h2 := hf_bd (T^[(σ k).1] y)
          linarith [abs_sub (f (T^[k.1] x)) (f (T^[(σ k).1] y))]
      _ = (far.card : ℝ) * (2 * L) := by simp
  have hmarkov : (far.card : ℝ) * δ ≤ ∑ k : Finset.Ico m n, dist (T^[k.1] x) (T^[(σ k).1] y) := by
    calc
      (far.card : ℝ) * δ = ∑ _k ∈ far, δ := by simp
      _ ≤ ∑ k ∈ far, dist (T^[k.1] x) (T^[(σ k).1] y) :=
          Finset.sum_le_sum fun k hk ↦ not_lt.mp (Finset.mem_filter.mp hk).2
      _ ≤ ∑ k : Finset.Ico m n, dist (T^[k.1] x) (T^[(σ k).1] y) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg
  have hnear_card : (near.card : ℝ) ≤ (N : ℝ) := by
    have : near.card ≤ (Finset.univ : Finset (Finset.Ico m n)).card := Finset.card_le_univ near
    simpa [N, Fintype.card_coe, Nat.card_Ico] using (Nat.cast_le (α := ℝ)).mpr this
  have hε_nn : 0 ≤ ε := by
    simpa using hf_uc x x (by simpa using hδ)
  have hsum_le : |∑ k : Finset.Ico m n, (f (T^[k.1] x) - f (T^[(σ k).1] y))| ≤
      (N : ℝ) * ε + (2 * L / δ) * permMatchSum m n (fun k ↦ T^[k] x) (fun k ↦ T^[k] y) := by
    have habs := Finset.abs_sum_le_sum_abs
      (fun k : Finset.Ico m n ↦ f (T^[k.1] x) - f (T^[(σ k).1] y)) Finset.univ
    have hfar_bd : (far.card : ℝ) * (2 * L) ≤
        (2 * L / δ) * ∑ k : Finset.Ico m n, dist (T^[k.1] x) (T^[(σ k).1] y) := by
      have h1 : (far.card : ℝ) ≤
          (∑ k : Finset.Ico m n, dist (T^[k.1] x) (T^[(σ k).1] y)) / δ :=
        (le_div_iff₀ hδ).mpr hmarkov
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * L)
      linarith [show (∑ k : Finset.Ico m n, dist (T^[k.1] x) (T^[(σ k).1] y)) / δ * (2 * L) =
        (2 * L / δ) * ∑ k : Finset.Ico m n, dist (T^[k.1] x) (T^[(σ k).1] y) by ring]
    rw [← hσ]
    have hnear_bd : (near.card : ℝ) * ε ≤ (N : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hnear_card hε_nn
    linarith [habs, hsplit, hnear_le, hfar_le, hfar_bd, hnear_bd]
  rw [orbitMatchAvg_def, permMatchAvg_def, div_le_iff₀ hN]
  calc
    |∑ k : Finset.Ico m n, (f (T^[k.1] x) - f (T^[(σ k).1] y))|
      ≤ (N : ℝ) * ε + (2 * L / δ) * permMatchSum m n (fun k ↦ T^[k] x) (fun k ↦ T^[k] y) :=
        hsum_le
    _ = (ε + 2 * L / δ * (permMatchSum m n (fun k ↦ T^[k] x) (fun k ↦ T^[k] y) / (N : ℝ))) *
          (N : ℝ) := by
        field_simp [hN.ne']

/-- If along a sequence of windows `[m_r, n_r)` with `n_r - m_r → +∞`, `orbitMatchAvg T (m_r) (n_r)
x y → 0` and `banachEmpiricalMeasure T (m_r) (n_r) x → μ`, then `banachEmpiricalMeasure T (m_r)
(n_r) y → μ`. -/
private lemma tendsto_banachEmpiricalMeasure_of_tendsto_orbitMatchAvg_zero {T : X → X}
    {x y : X} {m n : ℕ → ℕ} {μ : ProbabilityMeasure X}
    (hmn : Tendsto (fun r ↦ n r - m r) atTop atTop)
    (hmatch : Tendsto (fun r ↦ orbitMatchAvg T (m r) (n r) x y) atTop (𝓝 0))
    (hx : Tendsto (fun r ↦ banachEmpiricalMeasure T (m r) (n r) x) atTop (𝓝 μ)) :
    Tendsto (fun r ↦ banachEmpiricalMeasure T (m r) (n r) y) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hx ⊢
  intro g
  let f : C(X, ℝ) := g.toContinuousMap
  have hfx : Tendsto (fun r ↦ banachTimeAvg T f (m r) (n r) x) atTop
      (𝓝 (∫ z, g z ∂(μ : Measure X))) := by
    refine (hx g).congr' ?_
    filter_upwards [hmn.eventually (eventually_ge_atTop 1)] with r hr
    exact integral_banachEmpiricalMeasure T (by omega) x g
  have hdiff : Tendsto (fun r ↦ banachTimeAvg T f (m r) (n r) y - banachTimeAvg T f (m r) (n r) x)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L, hL_bd⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    set L' : ℝ := max L 0
    have hL' : 0 ≤ L' := le_max_right _ _
    have hf_bd : ∀ z : X, |f z| ≤ L' := fun z ↦ by
      have h1 : |f z| ≤ L := by simpa [Real.norm_eq_abs] using hL_bd z (mem_univ z)
      exact h1.trans (le_max_left _ _)
    have huc := isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
    have hf_uc : ∀ z₁ z₂ : X, dist z₁ z₂ < δ → |f z₁ - f z₂| ≤ ε / 2 := fun z₁ z₂ h ↦ by
      have := hδ_uc z₁ (mem_univ _) z₂ (mem_univ _) h
      rw [Real.dist_eq] at this
      exact this.le
    have hmatch_ev : ∀ᶠ r in atTop,
        (2 * L' / δ) * orbitMatchAvg T (m r) (n r) x y < ε / 2 := by
      have ht : Tendsto (fun r ↦ (2 * L' / δ) * orbitMatchAvg T (m r) (n r) x y) atTop (𝓝 0) := by
        simpa using hmatch.const_mul (2 * L' / δ)
      exact ht.eventually (Iio_mem_nhds (half_pos hε))
    have hev := (hmn.eventually (eventually_ge_atTop 1)).and hmatch_ev
    rw [eventually_atTop] at hev
    obtain ⟨R, hR⟩ := hev
    refine ⟨R, fun r hr ↦ ?_⟩
    obtain ⟨hmn_r, hmatch_r⟩ := hR r hr
    have hmn_lt : m r < n r := by
      have : 1 ≤ n r - m r := hmn_r
      omega
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    have hle := abs_banachTimeAvg_sub_le_of_orbitMatchAvg T f hδ hL' hf_bd hf_uc hmn_lt x y
    linarith
  have hfy : Tendsto (fun r ↦ banachTimeAvg T f (m r) (n r) y) atTop
      (𝓝 (∫ z, g z ∂(μ : Measure X))) := by
    simpa using hfx.add hdiff
  refine hfy.congr' ?_
  filter_upwards [hmn.eventually (eventually_ge_atTop 1)] with r hr
  have hmn_lt : m r < n r := by
    have : 1 ≤ n r - m r := hr
    omega
  exact (integral_banachEmpiricalMeasure T hmn_lt y g).symm

end ObservableComparison

/-! ### 2. Propositions 5.1, 5.2, and 5.3 -/

section Propositions51To53

/-- **Proposition 5.1**: If `BF(x, y) = 0` (i.e., `(x, y) ∈ zeroBFLocus T`), then
`banachMeasureSet T x = banachMeasureSet T y` ($M_{B,x} = M_{B,y}$). -/
theorem banachMeasureSet_eq_of_bfDist_eq_zero {T : X → X} {x y : X}
    (h : (x, y) ∈ zeroBFLocus T) :
    banachMeasureSet T x = banachMeasureSet T y := by
  have hsub : ∀ u v : X, (u, v) ∈ zeroBFLocus T → banachMeasureSet T u ⊆ banachMeasureSet T v := by
    intro u v huv μ hμ
    obtain ⟨huv1, huv2⟩ := mem_zeroBFLocus_iff.mp huv
    rw [mem_banachMeasureSet_iff_exists_seq] at hμ ⊢
    obtain ⟨m, n, hmn, htend⟩ := hμ
    have hmatch_all : Tendsto (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 u v)
        banachIntervalFilter (𝓝 0) := by
      have h1 := (hasBF_iff_tendsto T u v).mp huv1
      rwa [huv2] at h1
    have hmatch_seq : Tendsto (fun r ↦ orbitMatchAvg T (m r) (n r) u v) atTop (𝓝 0) :=
      hmatch_all.comp (tendsto_pair_banachIntervalFilter hmn)
    exact ⟨m, n, hmn,
      tendsto_banachEmpiricalMeasure_of_tendsto_orbitMatchAvg_zero hmn hmatch_seq htend⟩
  have hsymm : (y, x) ∈ zeroBFLocus T := by
    rw [← zeroUpperBFLocus_eq_zeroBFLocus] at h ⊢
    rw [mem_zeroUpperBFLocus_iff] at h ⊢
    dsimp at h ⊢
    rwa [upperBF_comm]
  exact Subset.antisymm (hsub x y h) (hsub y x hsymm)

/-- **Proposition 5.2**: If `lowerBF T x y = 0`, then
`(banachMeasureSet T x ∩ banachMeasureSet T y).Nonempty` ($M_{B,x} \cap M_{B,y} \neq \emptyset$). -/
theorem banachMeasureSet_inter_nonempty_of_lowerBF_eq_zero {T : X → X} {x y : X}
    (h : lowerBF T x y = 0) :
    (banachMeasureSet T x ∩ banachMeasureSet T y).Nonempty := by
  have hex : ∀ r : ℕ, ∃ p : ℕ × ℕ,
      r ≤ p.2 - p.1 ∧ orbitMatchAvg T p.1 p.2 x y < 1 / (r + 1 : ℝ) := by
    intro r
    have hfreq : ∃ᶠ p : ℕ × ℕ in banachIntervalFilter,
        orbitMatchAvg T p.1 p.2 x y < 1 / (r + 1 : ℝ) := by
      refine frequently_lt_of_liminf_lt (isBoundedUnder_orbitMatchAvg T x y).2.2.2 ?_
      rw [← lowerBF_def, h]
      positivity
    obtain ⟨m, n, hlen, hlt⟩ := frequently_banachIntervalFilter.mp hfreq r
    exact ⟨(m, n), hlen, hlt⟩
  choose p hp_len hp_lt using hex
  have hmn : Tendsto (fun r ↦ (p r).2 - (p r).1) atTop atTop :=
    tendsto_atTop_mono hp_len tendsto_id
  have hmatch : Tendsto (fun r ↦ orbitMatchAvg T (p r).1 (p r).2 x y) atTop (𝓝 0) :=
    squeeze_zero (fun r ↦ orbitMatchAvg_nonneg T (p r).1 (p r).2 x y)
      (fun r ↦ (hp_lt r).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨μ, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun r ↦ mem_univ (banachEmpiricalMeasure T (p r).1 (p r).2 x))
  have hmn' : Tendsto (fun k ↦ (p (φ k)).2 - (p (φ k)).1) atTop atTop :=
    hmn.comp hφ_mono.tendsto_atTop
  have hmatch' : Tendsto (fun k ↦ orbitMatchAvg T (p (φ k)).1 (p (φ k)).2 x y) atTop (𝓝 0) :=
    hmatch.comp hφ_mono.tendsto_atTop
  have hy_tend :
      Tendsto (fun k ↦ banachEmpiricalMeasure T (p (φ k)).1 (p (φ k)).2 y) atTop (𝓝 μ) :=
    tendsto_banachEmpiricalMeasure_of_tendsto_orbitMatchAvg_zero hmn' hmatch' hφ_tend
  refine ⟨μ, ?_, ?_⟩
  · exact mem_banachMeasureSet_iff_exists_seq.mpr
      ⟨fun k ↦ (p (φ k)).1, fun k ↦ (p (φ k)).2, hmn', hφ_tend⟩
  · exact mem_banachMeasureSet_iff_exists_seq.mpr
      ⟨fun k ↦ (p (φ k)).1, fun k ↦ (p (φ k)).2, hmn', hy_tend⟩

/-- **Proposition 5.3**: If `x` is a uniformly generic point of `(X, T)`, then
`(x, y) ∈ zeroBFLocus T` (i.e., `BF(x, y) = 0`) if and only if
`banachMeasureSet T x = banachMeasureSet T y`. -/
theorem bfDist_eq_zero_iff_banachMeasureSet_eq_of_isUniformlyGenericPt {T : X → X} {x y : X}
    (hx : IsUniformlyGenericPt T x) :
    (x, y) ∈ zeroBFLocus T ↔ banachMeasureSet T x = banachMeasureSet T y := by
  constructor
  · exact banachMeasureSet_eq_of_bfDist_eq_zero
  · intro heq
    obtain ⟨μ, hμx⟩ := isUniformlyGenericPt_iff_exists_banachMeasureSet_eq_singleton.mp hx
    have hμy : banachMeasureSet T y = {μ} := heq.symm.trans hμx
    have hx_basin : x ∈ uniformBasin T μ :=
      mem_uniformBasin_iff.mpr (tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton.mpr
        hμx)
    have hy_basin : y ∈ uniformBasin T μ :=
      mem_uniformBasin_iff.mpr (tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton.mpr
        hμy)
    rw [← zeroUpperBFLocus_eq_zeroBFLocus, mem_zeroUpperBFLocus_iff]
    dsimp
    refine le_antisymm ?_ (upperBF_nonneg T x y)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set M : ℝ := Metric.diam (Set.univ : Set X)
    have hM : 0 ≤ M := Metric.diam_nonneg
    set η : ℝ := ε / (1 + M)
    have hη : 0 < η := by positivity
    obtain ⟨s₀, U, hU_open, hU_disj, hU_diam, hU_meas⟩ := exists_disjoint_open_diam_le μ hη
    have hsum_U : ∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal =
        ((μ : Measure X) (⋃ s, U s)).toReal := by
      rw [measure_iUnion hU_disj (fun s ↦ (hU_open s).measurableSet), tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hsum_le_one : ∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal ≤ 1 := by
      rw [hsum_U]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans_eq
        (by simp)
    have hstep := upperBF_le_of_disjoint_sets T hU_disj hη hU_diam x y
      (a := fun s ↦ ((μ : Measure X) (U s)).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg)
      (fun s ↦ le_liminf_banachTimeAvg_indicator_of_isOpen hx_basin (hU_open s))
      (fun s ↦ le_liminf_banachTimeAvg_indicator_of_isOpen hy_basin (hU_open s))
    have h1 : η * ∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal ≤ η := by
      nlinarith
    have h2 : M * (1 - ∑ s : Fin s₀, ((μ : Measure X) (U s)).toReal) ≤ M * η := by
      rw [hsum_U]
      exact mul_le_mul_of_nonneg_left (by linarith) hM
    have h3 : η + M * η = ε := by
      simp only [η]
      field_simp [show (1 + M : ℝ) ≠ 0 by positivity]
    linarith

end Propositions51To53

/-! ### 3. Unique ergodicity characterizations (Theorems 5.4, 5.6 and Corollary 5.5) -/

section UniqueErgodicity

/-- Every ergodic Borel probability measure `μ` on a compact metric space admits a generic point
`x ∈ X` whose Cesàro time averages `cesaroTimeAvg T f n x` converge to `∫ z, f z ∂μ` for every
`f ∈ C(X, ℝ)`. -/
theorem exists_tendsto_cesaroTimeAvg_of_ergodic {T : X → X}
    {μ : ProbabilityMeasure X} (hμ : Ergodic T (μ : Measure X)) :
    ∃ x : X, ∀ f : C(X, ℝ),
      Tendsto (fun n : ℕ ↦ cesaroTimeAvg T f n x) atTop (𝓝 (∫ z, f z ∂(μ : Measure X))) := by
  obtain ⟨φ, hφ_dense⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  have hae_each : ∀ k : ℕ, ∀ᵐ x ∂(μ : Measure X),
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (φ k) n x) atTop
        (𝓝 (∫ z, φ k z ∂(μ : Measure X))) := fun k ↦
    hμ.ae_tendsto_birkhoffAverage_integral
      ((φ k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hae_all : ∀ᵐ x ∂(μ : Measure X), ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (φ k) n x) atTop
        (𝓝 (∫ z, φ k z ∂(μ : Measure X))) :=
    ae_all_iff.mpr hae_each
  have hne : {x : X | ∀ k : ℕ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (φ k) n x) atTop
      (𝓝 (∫ z, φ k z ∂(μ : Measure X)))}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmeas0 : (μ : Measure X) Set.univ = 0 := by
      have h1 : (μ : Measure X) {x : X | ∀ k : ℕ,
          Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (φ k) n x) atTop
            (𝓝 (∫ z, φ k z ∂(μ : Measure X)))}ᶜ = 0 :=
        ae_iff.mp hae_all
      rwa [hemp, compl_empty] at h1
    exact zero_ne_one (hmeas0.symm.trans measure_univ)
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, fun f ↦ ?_⟩
  have hf_birk : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (∫ z, f z ∂(μ : Measure X))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hφ_dense f (ε / 3) (by positivity)
    have hdist_pt : ∀ z : X, |f z - φ k z| < ε / 3 := fun z ↦ by
      have h1 : |f z - φ k z| ≤ dist f (φ k) := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := φ k) z
      exact h1.trans_lt hk
    have hint_diff : |∫ z, f z ∂(μ : Measure X) - ∫ z, φ k z ∂(μ : Measure X)| ≤ ε / 3 := by
      have hf_int : Integrable f (μ : Measure X) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hφ_int : Integrable (φ k) (μ : Measure X) :=
        (φ k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hf_int hφ_int]
      calc
        |∫ z, (f z - φ k z) ∂(μ : Measure X)|
          ≤ ∫ z, |f z - φ k z| ∂(μ : Measure X) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, (ε / 3) ∂(μ : Measure X) :=
            integral_mono (hf_int.sub hφ_int).abs (integrable_const _) fun z ↦ (hdist_pt z).le
        _ = ε / 3 := by simp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hx k) (ε / 3) (by positivity)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have havg_diff : |birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (φ k) n x| ≤ ε / 3 := by
      rw [birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum, smul_eq_mul, smul_eq_mul,
        ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hn_pos, inv_mul_eq_div,
        div_le_iff₀ hn_pos]
      calc
        |∑ j ∈ Finset.range n, (f (T^[j] x) - φ k (T^[j] x))|
          ≤ ∑ j ∈ Finset.range n, |f (T^[j] x) - φ k (T^[j] x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range n, (ε / 3) :=
            Finset.sum_le_sum fun j _ ↦ (hdist_pt (T^[j] x)).le
        _ = ε / 3 * (n : ℝ) := by simp [mul_comm]
    have hφ_n := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq] at hφ_n ⊢
    have htri := abs_sub_le (birkhoffAverage ℝ T f n x) (birkhoffAverage ℝ T (φ k) n x)
      (∫ z, f z ∂(μ : Measure X))
    have htri2 := abs_sub_le (birkhoffAverage ℝ T (φ k) n x) (∫ z, φ k z ∂(μ : Measure X))
      (∫ z, f z ∂(μ : Measure X))
    rw [abs_sub_comm (∫ z, φ k z ∂(μ : Measure X)) (∫ z, f z ∂(μ : Measure X))] at htri2
    linarith
  have hdiff := tendsto_cesaroTimeAvg_sub_birkhoffAverage T f x
  simpa using hf_birk.add hdiff

/-- On a nonempty compact metric space, `Continuous T` is uniquely ergodic whenever any two ergodic
Borel probability measures coincide. -/
theorem isUniquelyErgodic_of_forall_ergodic_eq [Nonempty X] {T : X → X} (hT : Continuous T)
    (herg : ∀ μ₁ μ₂ : ProbabilityMeasure X,
      Ergodic T (μ₁ : Measure X) → Ergodic T (μ₂ : Measure X) → μ₁ = μ₂) :
    IsUniquelyErgodic T := by
  let τ : C(X, X) := ⟨T, hT⟩
  obtain ⟨μ₀, _, hμ₀_erg, _, hμ₀_prob, _, _⟩ :=
    MeasureTheory.exists_ergodic_measure_and_orbit_eq_sSup τ 0
  rw [MeasureTheory.isUniquelyErgodic_iff_forall_tendstoUniformly_birkhoffAverage hT]
  intro f
  refine ⟨∫ z, f z ∂μ₀,
    (MeasureTheory.tendstoUniformly_birkhoffAverage_iff_forall_ergodic_integral_eq τ f _).mpr ?_⟩
  intro μ hμ_erg hμ_prob
  have heq : (⟨μ, hμ_prob⟩ : ProbabilityMeasure X) = ⟨μ₀, hμ₀_prob⟩ :=
    herg ⟨μ, hμ_prob⟩ ⟨μ₀, hμ₀_prob⟩ hμ_erg hμ₀_erg
  exact congrArg (fun ν : ProbabilityMeasure X ↦ ∫ z, f z ∂(ν : Measure X)) heq

/-- If `T` is uniquely ergodic on a compact metric space with unique invariant measure `μ`, then
every point `x ∈ X` is uniformly generic with `banachMeasureSet T x = {μ}`. -/
theorem banachMeasureSet_eq_singleton_of_isUniquelyErgodic {T : X → X} (hT : Continuous T)
    (hue : IsUniquelyErgodic T) (x : X) :
    banachMeasureSet T x =
      {⟨hue.uniqueErgodicMeasure, hue.isProbabilityMeasure_uniqueErgodicMeasure⟩} := by
  let μ₀ : ProbabilityMeasure X :=
    ⟨hue.uniqueErgodicMeasure, hue.isProbabilityMeasure_uniqueErgodicMeasure⟩
  change banachMeasureSet T x = {μ₀}
  ext ν
  rw [Set.mem_singleton_iff]
  constructor
  · intro hν
    exact Subtype.ext (hue.eq_uniqueErgodicMeasure
      (measurePreserving_of_mem_banachMeasureSet hT hν) ν.prop)
  · rintro rfl
    obtain ⟨ρ, hρ⟩ := banachMeasureSet_nonempty T x
    have hρ_eq : ρ = μ₀ :=
      Subtype.ext (hue.eq_uniqueErgodicMeasure
        (measurePreserving_of_mem_banachMeasureSet hT hρ) ρ.prop)
    exact hρ_eq ▸ hρ

/-- **Theorem 5.4**: Let `(X, T)` be a topological dynamical system on a nonempty compact metric
space. Then `(X, T)` is uniquely ergodic if and only if $N(BF) = X \times X$. -/
theorem isUniquelyErgodic_iff_zeroBFLocus_eq_univ [Nonempty X] {T : X → X} (hT : Continuous T) :
    IsUniquelyErgodic T ↔ zeroBFLocus T = Set.univ := by
  constructor
  · intro hue
    refine eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_
    have hx := banachMeasureSet_eq_singleton_of_isUniquelyErgodic hT hue x
    have hy := banachMeasureSet_eq_singleton_of_isUniquelyErgodic hT hue y
    have hxg : IsUniformlyGenericPt T x :=
      isUniformlyGenericPt_iff_exists_banachMeasureSet_eq_singleton.mpr ⟨_, hx⟩
    exact (bfDist_eq_zero_iff_banachMeasureSet_eq_of_isUniformlyGenericPt hxg).mpr
      (hx.trans hy.symm)
  · intro hN
    obtain ⟨μ₀, _, hμ₀_erg, _, hμ₀_prob, _, _⟩ :=
      MeasureTheory.exists_ergodic_measure_and_orbit_eq_sSup ⟨T, hT⟩ 0
    have hμ₀_mp : MeasurePreserving T μ₀ μ₀ := hμ₀_erg.toMeasurePreserving
    refine ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, ?_⟩
    rintro μ ⟨hμ_mp, hμ_prob⟩
    have : IsProbabilityMeasure μ₀ := hμ₀_prob
    have : IsProbabilityMeasure μ := hμ_prob
    have : μ.Regular := inferInstance
    have : μ₀.Regular := inferInstance
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    let f : C(X, ℝ) := g.toContinuousMap
    have hpt : ∀ p : X × X,
        Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n p.1 - birkhoffAverage ℝ T f n p.2)
          atTop (𝓝 0) := by
      intro ⟨x, y⟩
      obtain ⟨hxy1, hxy2⟩ := mem_zeroBFLocus_iff.mp (hN ▸ mem_univ (x, y))
      have hmatch : Tendsto (fun n : ℕ ↦ orbitMatchAvg T 0 n x y) atTop (𝓝 0) := by
        have h1 := (hasBF_iff_tendsto T x y).mp hxy1
        rw [hxy2] at h1
        exact h1.comp tendsto_zero_pair_banachIntervalFilter
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨L, hL_bd⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
      set L' : ℝ := max L 0
      have hL' : 0 ≤ L' := le_max_right _ _
      have hf_bd : ∀ z : X, |f z| ≤ L' := fun z ↦ by
        have h1 : |f z| ≤ L := by simpa [Real.norm_eq_abs] using hL_bd z (mem_univ z)
        exact h1.trans (le_max_left _ _)
      have huc := isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
      have hf_uc : ∀ z₁ z₂ : X, dist z₁ z₂ < δ → |f z₁ - f z₂| ≤ ε / 2 := fun z₁ z₂ h ↦ by
        have := hδ_uc z₁ (mem_univ _) z₂ (mem_univ _) h
        rw [Real.dist_eq] at this
        exact this.le
      have hmatch_ev : ∀ᶠ n in atTop,
          (2 * L' / δ) * orbitMatchAvg T 0 n x y < ε / 2 := by
        have ht : Tendsto (fun n ↦ (2 * L' / δ) * orbitMatchAvg T 0 n x y) atTop (𝓝 0) := by
          simpa using hmatch.const_mul (2 * L' / δ)
        exact ht.eventually (Iio_mem_nhds (half_pos hε))
      have hev := (eventually_ge_atTop 1).and hmatch_ev
      rw [eventually_atTop] at hev
      obtain ⟨N, hN_ev⟩ := hev
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hn1, hmn_r⟩ := hN_ev n hn
      have hle := abs_banachTimeAvg_sub_le_of_orbitMatchAvg T f hδ hL' hf_bd hf_uc hn1 x y
      have hba : ∀ z : X, banachTimeAvg T f 0 n z = birkhoffAverage ℝ T f n z := fun z ↦ by
        rw [banachTimeAvg_def, birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div,
          Nat.sub_zero, Nat.Ico_zero_eq_range]
      rw [hba x, hba y] at hle
      rw [Real.dist_eq, sub_zero]
      linarith
    have hint_zero : Tendsto
        (fun n : ℕ ↦ ∫ p : X × X,
          (birkhoffAverage ℝ T f n p.1 - birkhoffAverage ℝ T f n p.2) ∂(μ.prod μ₀))
        atTop (𝓝 0) := by
      have h0 : ∫ _p : X × X, (0 : ℝ) ∂(μ.prod μ₀) = 0 := by simp
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖f‖) ?_ ?_ ?_ ?_
      · intro n
        have hcont : Continuous fun p : X × X ↦
            birkhoffAverage ℝ T f n p.1 - birkhoffAverage ℝ T f n p.2 := by
          have hc : Continuous fun z : X ↦ birkhoffAverage ℝ T f n z := by
            simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
            fun_prop
          exact (hc.comp continuous_fst).sub (hc.comp continuous_snd)
        exact hcont.aestronglyMeasurable
      · exact integrable_const _
      · intro n
        refine Eventually.of_forall fun ⟨x, y⟩ ↦ ?_
        have hbd_ba : ∀ z : X, |birkhoffAverage ℝ T f n z| ≤ ‖f‖ := fun z ↦ by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [birkhoffAverage]
          · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
            rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos,
              inv_mul_eq_div, div_le_iff₀ hn_pos]
            calc
              |∑ k ∈ Finset.range n, f (T^[k] z)|
                ≤ ∑ k ∈ Finset.range n, |f (T^[k] z)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k ∈ Finset.range n, ‖f‖ :=
                  Finset.sum_le_sum fun k _ ↦ by
                    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (T^[k] z)
              _ = ‖f‖ * (n : ℝ) := by simp [mul_comm]
        rw [Real.norm_eq_abs]
        linarith [abs_sub (birkhoffAverage ℝ T f n x) (birkhoffAverage ℝ T f n y),
          hbd_ba x, hbd_ba y]
      · exact Eventually.of_forall hpt
    have hconst : ∀ n ≥ 1,
        ∫ p : X × X, (birkhoffAverage ℝ T f n p.1 - birkhoffAverage ℝ T f n p.2) ∂(μ.prod μ₀) =
          ∫ z, f z ∂μ - ∫ z, f z ∂μ₀ := by
      intro n hn
      have hc : Continuous fun z : X ↦ birkhoffAverage ℝ T f n z := by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        fun_prop
      have h1 : Integrable (fun p : X × X ↦ birkhoffAverage ℝ T f n p.1) (μ.prod μ₀) :=
        (hc.comp continuous_fst).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun p : X × X ↦ birkhoffAverage ℝ T f n p.2) (μ.prod μ₀) :=
        (hc.comp continuous_snd).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub h1 h2]
      have hprod1 : ∫ p : X × X, birkhoffAverage ℝ T f n p.1 ∂(μ.prod μ₀) =
          ∫ z, birkhoffAverage ℝ T f n z ∂μ := by
        rw [integral_prod _ h1]
        simp
      have hprod2 : ∫ p : X × X, birkhoffAverage ℝ T f n p.2 ∂(μ.prod μ₀) =
          ∫ z, birkhoffAverage ℝ T f n z ∂μ₀ := by
        rw [integral_prod _ h2]
        simp
      have hinv : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
          MeasurePreserving T ρ ρ → ∫ z, birkhoffAverage ℝ T f n z ∂ρ = ∫ z, f z ∂ρ := by
        intro ρ _ hρ
        have hterm : ∀ k : ℕ, ∫ z, f (T^[k] z) ∂ρ = ∫ z, f z ∂ρ := fun k ↦ by
          have hk := hρ.iterate k
          have hmap := (integral_map (μ := ρ) hk.measurable.aemeasurable
            f.continuous.aestronglyMeasurable).symm
          rwa [hk.map_eq] at hmap
        have hsum : ∀ m : ℕ, ∫ z, (∑ k ∈ Finset.range m, f (T^[k] z)) ∂ρ =
            (m : ℝ) * ∫ z, f z ∂ρ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            simp only [Finset.sum_range_succ]
            have hi1 : Integrable (fun z ↦ ∑ k ∈ Finset.range m, f (T^[k] z)) ρ := by
              refine Continuous.integrable_of_hasCompactSupport ?_
                (HasCompactSupport.of_compactSpace _)
              fun_prop
            have hi2 : Integrable (fun z ↦ f (T^[m] z)) ρ :=
              (f.continuous.comp (hT.iterate m)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            rw [integral_add hi1 hi2, ih, hterm m]
            push_cast
            ring
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, integral_const_mul, hsum n]
        exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)) _
      rw [hprod1, hprod2, hinv μ hμ_mp, hinv μ₀ hμ₀_mp]
    have hconst_tend : Tendsto
        (fun n : ℕ ↦ ∫ p : X × X,
          (birkhoffAverage ℝ T f n p.1 - birkhoffAverage ℝ T f n p.2) ∂(μ.prod μ₀))
        atTop (𝓝 (∫ z, f z ∂μ - ∫ z, f z ∂μ₀)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hconst n hn).symm⟩)
    exact sub_eq_zero.mp (tendsto_nhds_unique hconst_tend hint_zero)

/-- **Theorem 5.4 (upper locus form)**: `(X, T)` is uniquely ergodic if and only if
$N(\overline{BF}) = X \times X$. -/
theorem isUniquelyErgodic_iff_zeroUpperBFLocus_eq_univ [Nonempty X] {T : X → X}
    (hT : Continuous T) :
    IsUniquelyErgodic T ↔ zeroUpperBFLocus T = Set.univ := by
  rw [zeroUpperBFLocus_eq_zeroBFLocus]
  exact isUniquelyErgodic_iff_zeroBFLocus_eq_univ hT

/-- **Corollary 5.5 (point-transitive form)**: Every point-transitive weak Banach mean
equicontinuous topological dynamical system on a compact metric space is uniquely ergodic. -/
theorem isUniquelyErgodic_of_isPointTransitive_isUpperBFContinuous {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsPointTransitive T) (hbf : IsUpperBFContinuous T) :
    IsUniquelyErgodic T := by
  obtain ⟨x, hx⟩ := htrans
  have : Nonempty X := ⟨x⟩
  rw [isUniquelyErgodic_iff_zeroUpperBFLocus_eq_univ hT, eq_univ_iff_forall]
  have hx_zero : ∀ y : X, upperBF T x y = 0 := by
    intro y
    refine le_antisymm ?_ (upperBF_nonneg T x y)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨δ, hδ, hδ'⟩ :=
      (isUpperBFContinuousAt_iff T y).mp ((isUpperBFContinuous_iff T).mp hbf y) ε hε
    obtain ⟨z, hz_ball, hz_orb⟩ :=
      hx.inter_open_nonempty (Metric.ball y δ) Metric.isOpen_ball ⟨y, Metric.mem_ball_self hδ⟩
    obtain ⟨r, rfl⟩ := hz_orb
    have h1 : upperBF T y (T^[r] x) < ε := hδ' (T^[r] x) (by simpa [dist_comm] using hz_ball)
    have hiter : upperBF T (T^[r] x) y = upperBF T x y := by
      simpa using upperBF_iterate_iterate T x y r 0
    rw [upperBF_comm, hiter] at h1
    exact h1.le
  rintro ⟨u, v⟩
  rw [mem_zeroUpperBFLocus_iff]
  dsimp
  refine le_antisymm ?_ (upperBF_nonneg T u v)
  calc
    upperBF T u v ≤ upperBF T u x + upperBF T x v := upperBF_triangle T u x v
    _ = upperBF T x u + upperBF T x v := by rw [upperBF_comm T u x]
    _ = 0 + 0 := by rw [hx_zero u, hx_zero v]
    _ = 0 := add_zero 0

/-- **Corollary 5.5 (topologically transitive form)**: Every topologically transitive weak Banach
mean equicontinuous topological dynamical system on a nonempty compact metric space is uniquely
ergodic. -/
theorem isUniquelyErgodic_of_isTopologicallyTransitive_isUpperBFContinuous [Nonempty X] {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T)
    (hbf : IsUpperBFContinuous T) :
    IsUniquelyErgodic T :=
  isUniquelyErgodic_of_isPointTransitive_isUpperBFContinuous hT (htrans.isPointTransitive hT) hbf

/-- **Theorem 5.6 (forward direction, unconditional)**: If `(X, T)` is uniquely ergodic on a
nonempty compact metric space, then $N(\underline{BF}) = X \times X$. -/
theorem zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic [Nonempty X] {T : X → X}
    (hT : Continuous T) (hue : IsUniquelyErgodic T) :
    zeroLowerBFLocus T = Set.univ := by
  have hBF : zeroBFLocus T = Set.univ :=
    (isUniquelyErgodic_iff_zeroBFLocus_eq_univ hT).mp hue
  exact Subset.antisymm (subset_univ _) (hBF ▸ zeroBFLocus_subset_zeroLowerBFLocus T)

/-- **Theorem 5.6 (repaired equivalence via ergodic uniform basins)**: Under the hypothesis
implicitly invoked in `main.tex:1047` (every ergodic Borel probability measure `μ` admits a
uniformly generic point `x ∈ uniformBasin T μ`), `(X, T)` is uniquely ergodic if and only if
$N(\underline{BF}) = X \times X$. (See `Theorem56Counterexample.lean` for a counterexample to the
unguarded converse.) -/
theorem isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_ergodic_uniformBasin_nonempty
    [Nonempty X] {T : X → X} (hT : Continuous T)
    (hbas : ∀ μ : ProbabilityMeasure X, Ergodic T (μ : Measure X) → (uniformBasin T μ).Nonempty) :
    IsUniquelyErgodic T ↔ zeroLowerBFLocus T = Set.univ := by
  constructor
  · exact zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic hT
  · intro hN
    refine isUniquelyErgodic_of_forall_ergodic_eq hT fun μ₁ μ₂ herg₁ herg₂ ↦ ?_
    obtain ⟨x, hx⟩ := hbas μ₁ herg₁
    obtain ⟨y, hy⟩ := hbas μ₂ herg₂
    have hx_set : banachMeasureSet T x = {μ₁} :=
      tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton.mp
        (mem_uniformBasin_iff.mp hx)
    have hy_set : banachMeasureSet T y = {μ₂} :=
      tendsto_banachEmpiricalMeasure_iff_banachMeasureSet_eq_singleton.mp
        (mem_uniformBasin_iff.mp hy)
    have hxy : lowerBF T x y = 0 := mem_zeroLowerBFLocus_iff.mp (hN ▸ mem_univ (x, y))
    obtain ⟨ν, hνx, hνy⟩ := banachMeasureSet_inter_nonempty_of_lowerBF_eq_zero hxy
    rw [hx_set, Set.mem_singleton_iff] at hνx
    rw [hy_set, Set.mem_singleton_iff] at hνy
    exact hνx.symm.trans hνy

/-- **Theorem 5.6 (repaired equivalence on uniformly generic systems)**: If every point of `X` is
uniformly generic (`uniformlyGenericSet T = Set.univ`), then `(X, T)` is uniquely ergodic if and
only if $N(\underline{BF}) = X \times X$. -/
theorem isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_uniformlyGenericSet_eq_univ
    [Nonempty X] {T : X → X} (hT : Continuous T) (hQ : uniformlyGenericSet T = Set.univ) :
    IsUniquelyErgodic T ↔ zeroLowerBFLocus T = Set.univ := by
  constructor
  · exact zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic hT
  · intro hN
    rw [isUniquelyErgodic_iff_zeroBFLocus_eq_univ hT, eq_univ_iff_forall]
    rintro ⟨x, y⟩
    have hxg : IsUniformlyGenericPt T x := mem_uniformlyGenericSet_iff.mp (hQ ▸ mem_univ x)
    have hyg : IsUniformlyGenericPt T y := mem_uniformlyGenericSet_iff.mp (hQ ▸ mem_univ y)
    have hbf : HasBF T x y := hasBF_of_isUniformlyGenericPt hxg hyg
    have heq : upperBF T x y = lowerBF T x y := (hasBF_iff T x y).mp hbf
    have hlo : lowerBF T x y = 0 := mem_zeroLowerBFLocus_iff.mp (hN ▸ mem_univ (x, y))
    exact mem_zeroBFLocus_iff.mpr ⟨hbf, by dsimp; rw [bfDist_def, heq, hlo]⟩

end UniqueErgodicity

end Papers.arxiv_2401_09744
