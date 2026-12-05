module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián H. Zanette, Inés Samengo, "The
   Emergence of the Normal Distribution in Deterministic Chaotic Maps", arXiv:2404.03808 (v1),
   https://arxiv.org/abs/2404.03808v1, DOI: https://doi.org/10.3390/e26010051. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.Density

/-!
# Core Definitions and General Identities for Deterministic Chaotic Sums

Formalizes Section 2 of Zanette and Samengo, *The Emergence of the Normal
Distribution in Deterministic Chaotic Maps* (`arXiv:2404.03808v1`).

## Main declarations

- `densityMeasure`, `IsInvariantDensity`: probability measure associated with an invariant density
  and Frobenius–Perron pushforward invariance (`\ref{rho}`).
- `densityMean`, `densityVariance`: first moment and variance with respect to a density
  (`\ref{valmed}`).
- `normalizedSum`, `skewProductMap`, `skewProductMap_iterate_normalizedSum`: centered,
  `N^{-1/2}`-normalized partial sums (`\ref{sN}`), the two-dimensional skew-product map
  (`\ref{2dimmap}`), and its exact orbit relation.
- `autocovariance`, `sumVariance`, `greenKubo_finite`, `tendsto_sumVariance_asymptotic`:
  lag-`k` autocovariances (`\ref{appA1}`), the finite-`N` Green–Kubo variance identity
  (`\ref{GK1}`), and its asymptotic limit (`\ref{GK2}`).
- `klDivBase2`, `gaussianDensity`, `gaussianCenterMeasure`, `klDivBase2_gaussianCenterMeasure`,
  `klDivBase2_twoStage_gaussian`: base-2 Kullback–Leibler divergence (`\ref{KL}`), centered
  Gaussian density (`\ref{normal}`), exact Gaussian-to-Gaussian KLD, and the two-stage variance
  decomposition (`\ref{eq:dklgauss}`).

## Source correspondence

- Equations `(\ref{rho})`–`(\ref{valmed})`: `densityMeasure`, `IsInvariantDensity`, `densityMean`,
  `densityVariance`.
- Equations `(\ref{sN})`–`(\ref{2dimmap})`: `normalizedSum`, `skewProductMap`,
  `skewProductMap_iterate_normalizedSum`.
- Equations `(\ref{GK1})`–`(\ref{GK2})` and `(\ref{appA1})`: `autocovariance`, `sumVariance`,
  `greenKubo_finite`, `tendsto_sumVariance_asymptotic`.
- Equations `(\ref{normal})`, `(\ref{KL})`, and `(\ref{eq:dklgauss})`: `gaussianDensity`,
  `gaussianCenterMeasure`, `klDivBase2`, `klDivBase2_gaussianCenterMeasure`,
  `klDivBase2_twoStage_gaussian`.

## Formalization Notes

- In Equation `(\ref{eq:dklgauss})` (`main.tex`, Section 2), the paper writes
  `\log_2(\sigma_{s_N}/\sigma_s) + (2\ln 2)^{-1}(\sigma_s^2 - \sigma_{s_N}^2)/\sigma_{s_N}^2`,
  which swaps `\sigma_{s_N}` and `\sigma_s` (evaluating `D(G_{\sigma_s} \Vert G_{\sigma_{s_N}})`
  rather than `D(G_{\sigma_{s_N}} \Vert G_{\sigma_s})`). Both the corrected formula
  (`klDivBase2_gaussianCenterMeasure`) and a concrete counterexample
  (`errata_dklgauss_swap_counterexample`) are provided here.
-/

public section

namespace Papers.arxiv_2404_03808

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal BigOperators

section InvariantDensity

/-- Borel measure on `ℝ` with Lebesgue density `fun x ↦ ENNReal.ofReal (ρ x)`. -/
@[expose] noncomputable def densityMeasure (ρ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))

theorem densityMeasure_def (ρ : ℝ → ℝ) :
    densityMeasure ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  rfl

/-- A function `ρ : ℝ → ℝ` is an invariant probability density for `f : ℝ → ℝ` (`\ref{rho}`) if
it is nonnegative, integrates to `1`, and its induced measure `densityMeasure ρ` is preserved
under pushforward by `f`. -/
@[expose] def IsInvariantDensity (f ρ : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ (∫ x, ρ x = 1) ∧ Measurable f ∧
    (densityMeasure ρ).map f = densityMeasure ρ

@[simp]
theorem isInvariantDensity_iff {f ρ : ℝ → ℝ} :
    IsInvariantDensity f ρ ↔
      (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ (∫ x, ρ x = 1) ∧ Measurable f ∧
        (densityMeasure ρ).map f = densityMeasure ρ :=
  Iff.rfl

/-- An invariant probability density induces a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_densityMeasure {f ρ : ℝ → ℝ} (h : IsInvariantDensity f ρ) :
    IsProbabilityMeasure (densityMeasure ρ) := by
  rcases h with ⟨hnonneg, hint, hone, _, _⟩
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg), hone,
    ENNReal.ofReal_one]

/-- An invariant probability density yields a `MeasurePreserving` dynamical system. -/
theorem measurePreserving_of_isInvariantDensity {f ρ : ℝ → ℝ} (h : IsInvariantDensity f ρ) :
    MeasurePreserving f (densityMeasure ρ) (densityMeasure ρ) :=
  ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Mean value `\bar x = \int x \rho_x(x)\,dx` of a density `ρ` on `ℝ` (`\ref{valmed}`). -/
@[expose] noncomputable def densityMean (ρ : ℝ → ℝ) : ℝ :=
  ∫ x, x * ρ x

theorem densityMean_def (ρ : ℝ → ℝ) : densityMean ρ = ∫ x, x * ρ x :=
  rfl

/-- Variance `\sigma_x^2 = \int (x - \bar x)^2 \rho_x(x)\,dx` of a density `ρ` on `ℝ`
(`\ref{valmed}`). -/
@[expose] noncomputable def densityVariance (ρ : ℝ → ℝ) : ℝ :=
  ∫ x, (x - densityMean ρ) ^ 2 * ρ x

theorem densityVariance_def (ρ : ℝ → ℝ) :
    densityVariance ρ = ∫ x, (x - densityMean ρ) ^ 2 * ρ x :=
  rfl

/-- `densityMean ρ` coincides with the expectation `∫ x, x ∂(densityMeasure ρ)`. -/
theorem integral_id_densityMeasure {ρ : ℝ → ℝ} (hnonneg : ∀ x, 0 ≤ ρ x) (hmeas : Measurable ρ) :
    ∫ x, x ∂(densityMeasure ρ) = densityMean ρ := by
  rw [densityMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hmeas.aemeasurable
      (Filter.Eventually.of_forall hnonneg)]
  simp only [smul_eq_mul, mul_comm, densityMean_def]

/-- `densityVariance ρ` coincides with the variance `Var[id; densityMeasure ρ]` when `ρ` is a
probability density with finite second moment. -/
theorem variance_id_densityMeasure {ρ : ℝ → ℝ} (hnonneg : ∀ x, 0 ≤ ρ x) (hmeas : Measurable ρ)
    (hint : Integrable ρ) (hone : ∫ x, ρ x = 1) (hmem : MemLp id 2 (densityMeasure ρ)) :
    Var[id; densityMeasure ρ] = densityVariance ρ := by
  have : IsProbabilityMeasure (densityMeasure ρ) := by
    refine ⟨?_⟩
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg), hone,
      ENNReal.ofReal_one]
  rw [variance_eq_integral hmem.aemeasurable]
  have hid : ∫ x, id x ∂(densityMeasure ρ) = densityMean ρ :=
    integral_id_densityMeasure hnonneg hmeas
  rw [hid, densityMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hmeas.aemeasurable
      (Filter.Eventually.of_forall hnonneg)]
  simp only [smul_eq_mul, id_eq, mul_comm (ρ _), densityVariance_def]

end InvariantDensity

section NormalizedSumsAndSkewProduct

/-- Centered, `N^{-1/2}`-normalized partial sum of `N` consecutive iterates of `f` starting at `x`
(`\ref{sN}`):
`s_N(x) = N^{-1/2} \sum_{k=0}^{N-1} (f^{[k]}(x) - \bar x)`. -/
@[expose] noncomputable def normalizedSum (f : ℝ → ℝ) (xbar : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt N)⁻¹ * ∑ k ∈ Finset.range N, ((f^[k]) x - xbar)

theorem normalizedSum_def (f : ℝ → ℝ) (xbar : ℝ) (N : ℕ) :
    normalizedSum f xbar N = fun x ↦ (Real.sqrt N)⁻¹ * ∑ k ∈ Finset.range N, ((f^[k]) x - xbar) :=
  rfl

@[simp]
theorem normalizedSum_apply (f : ℝ → ℝ) (xbar : ℝ) (N : ℕ) (x : ℝ) :
    normalizedSum f xbar N x = (Real.sqrt N)⁻¹ * ∑ k ∈ Finset.range N, ((f^[k]) x - xbar) :=
  rfl

theorem normalizedSum_zero (f : ℝ → ℝ) (xbar : ℝ) (x : ℝ) :
    normalizedSum f xbar 0 x = 0 := by
  simp

theorem normalizedSum_one (f : ℝ → ℝ) (xbar : ℝ) (x : ℝ) :
    normalizedSum f xbar 1 x = x - xbar := by
  simp

/-- Telescoping one-step recurrence for `normalizedSum` along an orbit of `f`. -/
theorem normalizedSum_succ_iterate (f : ℝ → ℝ) (xbar : ℝ) (N : ℕ) (x : ℝ) :
    normalizedSum f xbar N (f x) =
      normalizedSum f xbar N x - (Real.sqrt N)⁻¹ * x + (Real.sqrt N)⁻¹ * (f^[N]) x := by
  simp only [normalizedSum_apply]
  have hshift :
      ∑ k ∈ Finset.range N, ((f^[k]) (f x) - xbar) =
        ∑ k ∈ Finset.range N, ((f^[k + 1]) x - xbar) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Function.iterate_succ_apply]
  rw [hshift]
  have htel :
      (∑ k ∈ Finset.range N, ((f^[k + 1]) x - xbar)) + (x - xbar) =
        (∑ k ∈ Finset.range N, ((f^[k]) x - xbar)) + ((f^[N]) x - xbar) := by
    have h1 := Finset.sum_range_succ (fun k ↦ (f^[k]) x - xbar) N
    have h2 := Finset.sum_range_succ' (fun k ↦ (f^[k]) x - xbar) N
    simp only [Function.iterate_zero_apply] at h2
    linarith
  have hsum :
      ∑ k ∈ Finset.range N, ((f^[k + 1]) x - xbar) =
        (∑ k ∈ Finset.range N, ((f^[k]) x - xbar)) - x + (f^[N]) x := by
    linarith
  rw [hsum]
  ring

/-- Two-dimensional skew-product map integrating the state `x(t)` and the `N`-term sum `s_N(t)`
(`\ref{2dimmap}`). -/
@[expose] noncomputable def skewProductMap (f : ℝ → ℝ) (N : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  fun p ↦ (f p.1, p.2 - (Real.sqrt N)⁻¹ * p.1 + (Real.sqrt N)⁻¹ * (f^[N]) p.1)

theorem skewProductMap_def (f : ℝ → ℝ) (N : ℕ) :
    skewProductMap f N =
      fun p ↦ (f p.1, p.2 - (Real.sqrt N)⁻¹ * p.1 + (Real.sqrt N)⁻¹ * (f^[N]) p.1) :=
  rfl

@[simp]
theorem skewProductMap_apply (f : ℝ → ℝ) (N : ℕ) (p : ℝ × ℝ) :
    skewProductMap f N p =
      (f p.1, p.2 - (Real.sqrt N)⁻¹ * p.1 + (Real.sqrt N)⁻¹ * (f^[N]) p.1) :=
  rfl

/-- Iterating `skewProductMap f N` from `(x, normalizedSum f xbar N x)` tracks `(f^[t] x, s_N(t))`
at every step `t : ℕ` (`\ref{2dimmap}`). -/
theorem skewProductMap_iterate_normalizedSum (f : ℝ → ℝ) (xbar : ℝ) (N t : ℕ) (x : ℝ) :
    (skewProductMap f N)^[t] (x, normalizedSum f xbar N x) =
      ((f^[t]) x, normalizedSum f xbar N ((f^[t]) x)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, skewProductMap_apply, Function.iterate_succ_apply',
      normalizedSum_succ_iterate]

end NormalizedSumsAndSkewProduct

section GreenKubo

/-- Lag-`k` autocovariance `c_k = \int (x - \bar x)(f^{[k]}(x) - \bar x)\,d\mu(x)`
(`\ref{appA1}`). -/
@[expose] noncomputable def autocovariance (f : ℝ → ℝ) (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ x, (x - ∫ y, y ∂μ) * ((f^[k]) x - ∫ y, y ∂μ) ∂μ

theorem autocovariance_def (f : ℝ → ℝ) (μ : Measure ℝ) (k : ℕ) :
    autocovariance f μ k = ∫ x, (x - ∫ y, y ∂μ) * ((f^[k]) x - ∫ y, y ∂μ) ∂μ :=
  rfl

/-- At lag `0`, `autocovariance f μ 0` equals the variance `Var[id; μ]`. -/
theorem autocovariance_zero_eq_variance (f : ℝ → ℝ) (μ : Measure ℝ) (hmem : MemLp id 2 μ) :
    autocovariance f μ 0 = Var[id; μ] := by
  rw [autocovariance_def, variance_eq_integral hmem.aemeasurable]
  simp only [Function.iterate_zero_apply, id_eq, sq]

/-- Variance `\sigma_{s_N}^2 = \mathrm{Var}_\mu(s_N)` of the normalized `N`-term sum. -/
@[expose] noncomputable def sumVariance (f : ℝ → ℝ) (μ : Measure ℝ) (N : ℕ) : ℝ :=
  Var[normalizedSum f (∫ y, y ∂μ) N; μ]

theorem sumVariance_def (f : ℝ → ℝ) (μ : Measure ℝ) (N : ℕ) :
    sumVariance f μ N = Var[normalizedSum f (∫ y, y ∂μ) N; μ] :=
  rfl

private lemma memLp_centered_iterate {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) (hmem : MemLp id 2 μ) (k : ℕ) :
    MemLp (fun x ↦ (f^[k]) x - ∫ y, y ∂μ) 2 μ := by
  have hfk : MeasurePreserving (f^[k]) μ μ := hf.iterate k
  have h1 : MemLp (fun x ↦ (f^[k]) x) 2 μ := hmem.comp_measurePreserving hfk
  exact h1.sub (memLp_const _)

private lemma memLp_finset_range_sum {μ : Measure ℝ} (Y : ℕ → ℝ → ℝ)
    (hY : ∀ k, MemLp (Y k) 2 μ) (N : ℕ) :
    MemLp (fun x ↦ ∑ k ∈ Finset.range N, Y k x) 2 μ := by
  induction N with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using
      (MemLp.zero' : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2 μ)
  | succ N ih =>
    have hadd :
        (fun x ↦ ∑ k ∈ Finset.range (N + 1), Y k x) =
          (fun x ↦ ∑ k ∈ Finset.range N, Y k x) + Y N := by
      ext x
      exact Finset.sum_range_succ (fun k ↦ Y k x) N
    rw [hadd]
    exact ih.add (hY N)

private lemma integral_centered_prod_shift {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) (hmem : MemLp id 2 μ) {j k : ℕ} (hjk : j ≤ k) :
    ∫ x, ((f^[j]) x - ∫ y, y ∂μ) * ((f^[k]) x - ∫ y, y ∂μ) ∂μ =
      autocovariance f μ (k - j) := by
  have hfj : MeasurePreserving (f^[j]) μ μ := hf.iterate j
  have hkj : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
  have hrew :
      (fun x ↦ ((f^[j]) x - ∫ y, y ∂μ) * ((f^[k]) x - ∫ y, y ∂μ)) =
        fun x ↦ ((f^[j]) x - ∫ y, y ∂μ) * ((f^[k - j]) ((f^[j]) x) - ∫ y, y ∂μ) := by
    ext x
    congr 2
    conv_lhs => rw [hkj, Function.iterate_add_apply]
  rw [hrew]
  have hint :
      Integrable (fun z ↦ (z - ∫ y, y ∂μ) * ((f^[k - j]) z - ∫ y, y ∂μ)) μ :=
    (memLp_centered_iterate hf hmem 0).integrable_mul (memLp_centered_iterate hf hmem (k - j))
  have himap := MeasureTheory.integral_map (μ := μ) (φ := f^[j])
    hfj.measurable.aemeasurable
    (by simpa [hfj.map_eq] using hint.aestronglyMeasurable)
  rw [hfj.map_eq] at himap
  simpa only [autocovariance_def] using himap.symm

private lemma sum_upper_triangle_eq (N : ℕ) (c : ℕ → ℝ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico (j + 1) N, c (k - j) =
      ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * c d := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit :
        ∀ j ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.Ico (j + 1) (N + 1), c (k - j) =
            (∑ k ∈ Finset.Ico (j + 1) N, c (k - j)) +
              if j < N then c (N - j) else 0 := by
      intro j _
      by_cases hj : j < N
      · have h1 : j + 1 ≤ N := hj
        rw [Finset.sum_Ico_succ_top h1]
        simp [hj]
      · have h1 : N + 1 ≤ j + 1 := Nat.succ_le_succ (Nat.not_lt.mp hj)
        rw [Finset.Ico_eq_empty_of_le h1, Finset.Ico_eq_empty_of_le (Nat.le_of_succ_le h1)]
        simp [hj]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ]
    have hlast : ∑ k ∈ Finset.Ico (N + 1) N, c (k - N) = 0 := by
      rw [Finset.Ico_eq_empty_of_le (Nat.le_succ N), Finset.sum_empty]
    rw [hlast, add_zero, ih]
    have hdiag :
        ∑ j ∈ Finset.range (N + 1), (if j < N then c (N - j) else 0) =
          ∑ d ∈ Finset.Ico 1 (N + 1), c d := by
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      have hite :
          ∑ j ∈ Finset.range N, (if j < N then c (N - j) else 0) =
            ∑ j ∈ Finset.range N, c (N - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Finset.mem_range.mp hj]
      rw [hite]
      refine Finset.sum_bij (fun j _ ↦ N - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_range] at hj₁ hj₂
        omega
      · intro d hd
        rw [Finset.mem_Ico] at hd
        refine ⟨N - d, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hdiag]
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      rw [Finset.sum_Ico_succ_top hN1, Finset.sum_Ico_succ_top hN1]
      have hN1N : ((N + 1 - N : ℕ) : ℝ) * c N = c N := by simp
      rw [hN1N]
      have hmain :
          ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * c d + ∑ k ∈ Finset.Ico 1 N, c k =
            ∑ k ∈ Finset.Ico 1 N, ((N + 1 - k : ℕ) : ℝ) * c k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Ico] at hd
        have hdN : d ≤ N := Nat.le_of_lt hd.2
        rw [Nat.succ_sub hdN, Nat.cast_succ]
        ring
      linarith

/-- **Finite-`N` Green–Kubo variance identity** (`\ref{GK1}`): for a measure-preserving map `f`
with respect to a Borel probability measure `μ` of finite second moment and `1 ≤ N`,
`\mathrm{Var}_\mu(s_N) = \mathrm{Var}_\mu(x) + 2 \sum_{k=1}^{N-1} (1 - k/N) c_k`. -/
theorem greenKubo_finite {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) (hmem : MemLp id 2 μ) {N : ℕ} (hN : 1 ≤ N) :
    sumVariance f μ N =
      Var[id; μ] + 2 * ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * autocovariance f μ k := by
  let xbar := ∫ y, y ∂μ
  let Y : ℕ → ℝ → ℝ := fun k x ↦ (f^[k]) x - xbar
  have hYmem : ∀ k, MemLp (Y k) 2 μ := fun k ↦ memLp_centered_iterate hf hmem k
  have hSmem : MemLp (fun x ↦ ∑ k ∈ Finset.range N, Y k x) 2 μ :=
    memLp_finset_range_sum Y hYmem N
  have hS_int_zero : ∫ x, ∑ k ∈ Finset.range N, Y k x ∂μ = 0 := by
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hYmem k).integrable one_le_two]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hfk : MeasurePreserving (f^[k]) μ μ := hf.iterate k
    have hid_int : Integrable id μ := hmem.integrable one_le_two
    have hint_fk : Integrable (fun x ↦ (f^[k]) x) μ :=
      (hmem.comp_measurePreserving hfk).integrable one_le_two
    have himap := MeasureTheory.integral_map (μ := μ) (φ := f^[k])
      hfk.measurable.aemeasurable
      (by simpa [hfk.map_eq] using hid_int.aestronglyMeasurable)
    rw [hfk.map_eq] at himap
    rw [integral_sub hint_fk (integrable_const xbar)]
    change ∫ x, id ((f^[k]) x) ∂μ - ∫ _, xbar ∂μ = 0
    rw [← himap, integral_const, probReal_univ, one_smul]
    exact sub_self xbar
  have hnorm_eq : normalizedSum f xbar N = fun x ↦ (Real.sqrt N)⁻¹ * ∑ k ∈ Finset.range N, Y k x :=
    rfl
  rw [sumVariance_def, hnorm_eq, variance_const_mul]
  have hvarS : Var[fun x ↦ ∑ k ∈ Finset.range N, Y k x; μ] =
      ∫ x, (∑ k ∈ Finset.range N, Y k x) ^ 2 ∂μ := by
    rw [variance_eq_integral hSmem.aemeasurable, hS_int_zero]
    simp
  rw [hvarS]
  have hsq_exp :
      (fun x ↦ (∑ k ∈ Finset.range N, Y k x) ^ 2) =
        fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Y j x * Y k x := by
    ext x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hprod_int : ∀ j k : ℕ, Integrable (fun x ↦ Y j x * Y k x) μ := fun j k ↦
    (hYmem j).integrable_mul (hYmem k)
  have hrow_int : ∀ j : ℕ, Integrable (fun x ↦ ∑ k ∈ Finset.range N, Y j x * Y k x) μ :=
    fun j ↦ MeasureTheory.integrable_finsetSum _ fun k _ ↦ hprod_int j k
  have hsum_int :
      ∫ x, (∑ k ∈ Finset.range N, Y k x) ^ 2 ∂μ =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∫ x, Y j x * Y k x ∂μ := by
    rw [hsq_exp]
    have h1 :
        ∫ x, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Y j x * Y k x ∂μ =
          ∑ j ∈ Finset.range N, ∫ x, ∑ k ∈ Finset.range N, Y j x * Y k x ∂μ :=
      MeasureTheory.integral_finsetSum _ fun j _ ↦ hrow_int j
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact MeasureTheory.integral_finsetSum _ fun k _ ↦ hprod_int j k
  rw [hsum_int]
  have hcov :
      ∀ j k : ℕ, ∫ x, Y j x * Y k x ∂μ =
        if j ≤ k then autocovariance f μ (k - j) else autocovariance f μ (j - k) := by
    intro j k
    split_ifs with hjk
    · exact integral_centered_prod_shift hf hmem hjk
    · have hkj : k ≤ j := Nat.le_of_not_ge hjk
      have hcomm : (fun x ↦ Y j x * Y k x) = (fun x ↦ Y k x * Y j x) := by ext x; ring
      rw [hcomm]
      exact integral_centered_prod_shift hf hmem hkj
  simp_rw [hcov]
  have hdecomp :
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (if j ≤ k then autocovariance f μ (k - j) else autocovariance f μ (j - k)) =
      (N : ℝ) * Var[id; μ] +
        2 * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico (j + 1) N, autocovariance f μ (k - j) := by
    have hsplit_k :
        ∀ j ∈ Finset.range N,
          ∑ k ∈ Finset.range N,
            (if j ≤ k then autocovariance f μ (k - j) else autocovariance f μ (j - k)) =
          (∑ k ∈ Finset.range j, autocovariance f μ (j - k)) +
            autocovariance f μ 0 +
            ∑ k ∈ Finset.Ico (j + 1) N, autocovariance f μ (k - j) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have h1 : Finset.range N = Finset.range (j + 1) ∪ Finset.Ico (j + 1) N := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hjN]
      rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega)]
      rw [Finset.sum_range_succ]
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      have hlt :
          ∑ k ∈ Finset.range j,
            (if j ≤ k then autocovariance f μ (k - j) else autocovariance f μ (j - k)) =
          ∑ k ∈ Finset.range j, autocovariance f μ (j - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Nat.not_le.mpr (Finset.mem_range.mp hk)]
      have hgt :
          ∑ k ∈ Finset.Ico (j + 1) N,
            (if j ≤ k then autocovariance f μ (k - j) else autocovariance f μ (j - k)) =
          ∑ k ∈ Finset.Ico (j + 1) N, autocovariance f μ (k - j) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Nat.le_of_lt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1)]
      rw [hlt, hgt]
    rw [Finset.sum_congr rfl hsplit_k]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      autocovariance_zero_eq_variance f μ hmem]
    have hsymm :
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, autocovariance f μ (j - k) =
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico (k + 1) N, autocovariance f μ (j - k) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
        exact ⟨lt_trans hp.2 hp.1, ⟨Nat.succ_le_of_lt hp.2, hp.1⟩⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro q hq
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        exact ⟨hq.2.2, hq.2.1⟩
      · intro _ _; rfl
    rw [hsymm]
    ring
  rw [hdecomp, sum_upper_triangle_eq]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hterm :
      (N : ℝ)⁻¹ * (2 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * autocovariance f μ d) =
        2 * ∑ d ∈ Finset.Ico 1 N, (1 - (d : ℝ) / N) * autocovariance f μ d := by
    rw [← mul_assoc, mul_comm ((N : ℝ)⁻¹) 2, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdN : d ≤ N := Nat.le_of_lt (Finset.mem_Ico.mp hd).2
    rw [Nat.cast_sub hdN]
    field_simp [hNpos.ne']
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, hterm]

/-- **Asymptotic Green–Kubo variance limit** (`\ref{GK2}`): when the lag-`k` autocovariances are
summable, `\lim_{N \to \infty} \mathrm{Var}_\mu(s_N) = \mathrm{Var}_\mu(x) + 2 \sum c_k`. -/
theorem tendsto_sumVariance_asymptotic {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) (hmem : MemLp id 2 μ)
    (hsumm : Summable (fun k ↦ autocovariance f μ (k + 1))) :
    Tendsto (sumVariance f μ) atTop
      (nhds (Var[id; μ] + 2 * ∑' k, autocovariance f μ (k + 1))) := by
  let c : ℕ → ℝ := fun k ↦ autocovariance f μ (k + 1)
  have hnorm : Summable (fun k ↦ ‖c k‖) := hsumm.norm
  let g : ℕ → ℕ → ℝ := fun N k ↦
    if k + 1 < N then (1 - ((k + 1 : ℕ) : ℝ) / N) * c k else 0
  have hbound : ∀ (N : ℕ) (k : ℕ), ‖g N k‖ ≤ ‖c k‖ := by
    intro N k
    dsimp only [g]
    split_ifs with hk
    · rw [norm_mul, Real.norm_of_nonneg]
      · refine mul_le_of_le_one_left (norm_nonneg _) ?_
        have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := by positivity
        linarith
      · have hle : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt hk)
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
        rw [sub_nonneg, div_le_one hNpos]
        exact hle
    · simp
  have hlim_k : ∀ k : ℕ, Tendsto (fun N ↦ g N k) atTop (nhds (c k)) := by
    intro k
    have hev : ∀ᶠ N in atTop, g N k = (1 - ((k + 1 : ℕ) : ℝ) / N) * c k := by
      filter_upwards [eventually_gt_atTop (k + 1)] with N hN
      dsimp only [g]
      simp [hN]
    rw [tendsto_congr' hev]
    have hdiv : Tendsto (fun N : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / N) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    simpa using hsub.mul_const (c k)
  have htsum : Tendsto (fun N ↦ ∑' k, g N k) atTop (nhds (∑' k, c k)) :=
    tendsto_tsum_of_dominated_convergence hnorm hlim_k (Filter.Eventually.of_forall hbound)
  have heq_sum : ∀ᶠ N in atTop, sumVariance f μ N = Var[id; μ] + 2 * ∑' k, g N k := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [greenKubo_finite hf hmem hN]
    congr 2
    have hsupp : ∀ k ∉ Finset.range (N - 1), g N k = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [g]
      simp [show ¬(k + 1 < N) by omega]
    rw [tsum_eq_sum hsupp]
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ _ k₂ _ h; omega
    · intro d hd
      rw [Finset.mem_Ico] at hd
      refine ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [g]
      have hlt : k + 1 < N := by omega
      simp only [hlt, ↓reduceIte, Nat.cast_add, Nat.cast_one, c]
  rw [tendsto_congr' heq_sum]
  exact tendsto_const_nhds.add (htsum.const_mul 2)

end GreenKubo

section KullbackLeiblerAndGaussian

/-- Base-2 Kullback–Leibler divergence `D(\mu \Vert \nu) = \int \rho_1 \log_2(\rho_1/\rho_2)\,ds`
(`\ref{KL}`), defined as `(InformationTheory.klDiv μ ν).toReal / Real.log 2`. -/
@[expose] noncomputable def klDivBase2 {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (InformationTheory.klDiv μ ν).toReal / Real.log 2

theorem klDivBase2_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    klDivBase2 μ ν = (InformationTheory.klDiv μ ν).toReal / Real.log 2 :=
  rfl

/-- Centered Gaussian density `G_\sigma(s) = (2\pi\sigma^2)^{-1/2} \exp(-s^2/(2\sigma^2))`
with standard deviation `σ` (`\ref{normal}`). -/
@[expose] noncomputable def gaussianDensity (σ s : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) s

theorem gaussianDensity_def (σ : ℝ) :
    gaussianDensity σ = ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) :=
  rfl

@[simp]
theorem gaussianDensity_apply (σ s : ℝ) :
    gaussianDensity σ s = (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianDensity, ProbabilityTheory.gaussianPDFReal_def]
  simp [Real.coe_toNNReal _ (sq_nonneg σ)]

/-- Centered univariate Gaussian measure `\mathcal{N}(0, \sigma^2)` on `ℝ` (`\ref{normal}`). -/
@[expose] noncomputable def gaussianCenterMeasure (σ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))

theorem gaussianCenterMeasure_def (σ : ℝ) :
    gaussianCenterMeasure σ = ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)) :=
  rfl

/-- Exact base-2 Kullback–Leibler divergence between two nondegenerate centered Gaussian
distributions `G_{\sigma_1}` and `G_{\sigma_2}` (`\ref{eq:dklgauss}`):
`D_2(G_{\sigma_1} \Vert G_{\sigma_2}) =
  \log_2(\sigma_2/\sigma_1) + (2\ln 2)^{-1}(\sigma_1^2 - \sigma_2^2)/\sigma_2^2`. -/
theorem klDivBase2_gaussianCenterMeasure {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    klDivBase2 (gaussianCenterMeasure σ₁) (gaussianCenterMeasure σ₂) =
      Real.logb 2 (σ₂ / σ₁) + (2 * Real.log 2)⁻¹ * ((σ₁ ^ 2 - σ₂ ^ 2) / σ₂ ^ 2) := by
  have hv₁ : Real.toNNReal (σ₁ ^ 2) ≠ 0 := by simp [Real.toNNReal_eq_zero, h₁.ne']
  have hv₂ : Real.toNNReal (σ₂ ^ 2) ≠ 0 := by simp [Real.toNNReal_eq_zero, h₂.ne']
  rw [klDivBase2_def, gaussianCenterMeasure_def, gaussianCenterMeasure_def,
    InformationTheory.toReal_klDiv_gaussianReal 0 0 hv₁ hv₂]
  simp only [Real.coe_toNNReal _ (sq_nonneg _), sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  have hsq : σ₂ ^ 2 / σ₁ ^ 2 = (σ₂ / σ₁) ^ 2 := by ring
  rw [hsq, Real.log_pow, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [hlog2, h₂.ne']
  ring

/-- **Two-stage Gaussian convergence identity** (`\ref{eq:dklgauss}`): for any Borel probability
measure `P` on `ℝ` with `MemLp id 2 P`, mean `0`, variance `\sigma_N^2 > 0`, and finite KLD
to `G_{\sigma_N}`,
`D_2(P \Vert G_{\sigma_s}) = D_2(P \Vert G_{\sigma_N}) +
  \log_2(\sigma_s/\sigma_N) + (2\ln 2)^{-1}(\sigma_N^2 - \sigma_s^2)/\sigma_s^2`. -/
theorem klDivBase2_twoStage_gaussian {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hm : ∫ x, x ∂P = 0) {σN σs : ℝ} (hσN : 0 < σN) (hσs : 0 < σs)
    (hvar : Var[id; P] = σN ^ 2)
    (hfin : InformationTheory.klDiv P (gaussianCenterMeasure σN) ≠ ∞) :
    klDivBase2 P (gaussianCenterMeasure σs) =
      klDivBase2 P (gaussianCenterMeasure σN) +
        Real.logb 2 (σs / σN) + (2 * Real.log 2)⁻¹ * ((σN ^ 2 - σs ^ 2) / σs ^ 2) := by
  have hvN : Real.toNNReal (σN ^ 2) ≠ 0 := by simp [Real.toNNReal_eq_zero, hσN.ne']
  have hvs : Real.toNNReal (σs ^ 2) ≠ 0 := by simp [Real.toNNReal_eq_zero, hσs.ne']
  have hadd := InformationTheory.klDiv_eq_klDiv_gaussianReal_add hP hvN hm
    (by simp [hvar, Real.coe_toNNReal _ (sq_nonneg σN)]) 0 hvs
  have hfin2 :
      InformationTheory.klDiv (gaussianCenterMeasure σN) (gaussianCenterMeasure σs) ≠ ∞ :=
    InformationTheory.klDiv_gaussianReal_ne_top hvN hvs
  rw [klDivBase2_def, gaussianCenterMeasure_def, hadd,
    ← gaussianCenterMeasure_def σN, ← gaussianCenterMeasure_def σs,
    ENNReal.toReal_add hfin hfin2, add_div, ← klDivBase2_def, ← klDivBase2_def,
    klDivBase2_gaussianCenterMeasure hσN hσs]
  ring

/-- Counterexample witnessing that the swapped variance expression
`\log_2(\sigma_{s_N}/\sigma_s) + (2\ln 2)^{-1}(\sigma_s^2 - \sigma_{s_N}^2)/\sigma_{s_N}^2`
written in Equation `(\ref{eq:dklgauss})` of `arXiv:2404.03808v1` does not equal
`D_2(G_{\sigma_{s_N}} \Vert G_{\sigma_s})` (evaluated at `\sigma_{s_N} = 1`, `\sigma_s = 2`). -/
theorem errata_dklgauss_swap_counterexample :
    klDivBase2 (gaussianCenterMeasure 1) (gaussianCenterMeasure 2) ≠
      Real.logb 2 (1 / 2) + (2 * Real.log 2)⁻¹ * ((2 ^ 2 - 1 ^ 2) / 1 ^ 2) := by
  rw [klDivBase2_gaussianCenterMeasure zero_lt_one zero_lt_two]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb : Real.logb 2 (1 / 2) = -Real.logb 2 (2 / 1) := by
    rw [Real.logb, Real.logb]
    have hinv : (1 : ℝ) / 2 = (2 / 1)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
    ring
  rw [hlogb]
  intro heq
  have hdiff :
      2 * Real.logb 2 (2 / 1) =
        (2 * Real.log 2)⁻¹ * ((2 ^ 2 - 1 ^ 2) / 1 ^ 2) -
          (2 * Real.log 2)⁻¹ * ((1 ^ 2 - 2 ^ 2) / 2 ^ 2) := by
    linarith
  have hrhs :
      (2 * Real.log 2)⁻¹ * ((2 ^ 2 - 1 ^ 2) / 1 ^ 2) -
        (2 * Real.log 2)⁻¹ * ((1 ^ 2 - 2 ^ 2) / 2 ^ 2) =
      15 / (8 * Real.log 2) := by
    field_simp [hlog2_pos.ne']
    ring
  rw [hrhs, div_one, Real.logb_self_eq_one one_lt_two] at hdiff
  have h16 : 16 * Real.log 2 = 15 := by
    field_simp [hlog2_pos.ne'] at hdiff
    linarith
  have hub : Real.log 2 < 15 / 16 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have hexp_pow : Real.exp (15 / 16) = (Real.exp (5 / 16)) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hstep : (21 : ℝ) / 16 ≤ Real.exp (5 / 16) := by
      have h1 := Real.add_one_le_exp ((5 : ℝ) / 16)
      linarith
    rw [hexp_pow]
    have hpow3 : ((21 : ℝ) / 16) ^ 3 ≤ (Real.exp (5 / 16)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hstep 3
    norm_num at hpow3
    linarith
  linarith

end KullbackLeiblerAndGaussian

end Papers.arxiv_2404_03808
