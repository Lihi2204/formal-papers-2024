module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli,
   Christopher S. A. Lauria, Berk Tan Perçin, "Non trivial optimal sampling rate for estimating
   a Lipschitz-continuous function in presence of mean-reverting Ornstein-Uhlenbeck noise",
   arXiv:2405.10795 (v1), https://arxiv.org/abs/2405.10795. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10795.Model
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Mean Square Error Bounds, Sharpness, and Asymptotics for Exponential Smoothing

Formalizes the main mean square error analysis of the recursive exponential smoothing estimator
`\hat{m}_N` under stationary mean-reverting Ornstein-Uhlenbeck noise:

- `sharpUpperBound`: exact closed-form upper bound on `\mathbb{E}[|\hat{m}_N - m^\star(1)|^2]`
  derived in Section 4.1 of `mean_reverting_OU.tex`.
- `printedUpperBound`: displayed upper bound from Section 1 (`\eqref{upper bound}`), differing
  from `sharpUpperBound` by the sign of the third term.
- `mse_recursiveEstimator_one`: base identity
  `\mathbb{E}[|\hat{m}_1 - m^\star_1|^2] = \sigma^2 / (2\theta)`.
- `mse_recursiveEstimator_rec`: exact recursive MSE identity (`\eqref{1}`).
- `mse_recursiveEstimator_le` and `mse_recursiveEstimator_eq_of_linear`: sharp MSE upper bound
  for `K`-Lipschitz drifts and exact attainment for linear drifts (`\pm K t + m_0`).
- `mse_recursiveEstimator_le_printed` and `printedUpperBound_not_sharp_counterexample`:
  validity of the displayed bound `\eqref{upper bound}` and strict gap witness showing it is
  not sharp when `K > 0`.
- `beta_mul_exp_sub_one_ne_zero_iff`, `tendsto_sharpUpperBound_atTop`,
  `taylorApproxUpperBound_lt_stationaryVar`, and `eventually_sharpUpperBound_lt_stationaryVar`:
  Remark 1.2 denominator criterion, convergence to `\sigma^2 / (2\theta)` as `N \to \infty`,
  first-order Taylor approximation below `\sigma^2 / (2\theta)`, and asymptotic approach from
  below.

## Source correspondence

- `mean_reverting_OU.tex` (`arXiv:2405.10795v1`), Section 1:
  Theorem `\ref{main theorem}` (`\eqref{upper bound}`, lines 154–161) and Remark 1.2
  (lines 162–173); Section 4.1: equations `\eqref{2}`–`\eqref{C}` and lines 310–403.
-/

namespace Papers.arxiv_2405_10795

open MeasureTheory ProbabilityTheory Filter Topology

public section

/-- Exact closed-form MSE upper bound from Section 4.1 of `mean_reverting_OU.tex` (with
`β = 1 - α`), attained with equality when the drift `mStar` is linear with slope `±K`. -/
@[expose] noncomputable def sharpUpperBound (K θ σ α : ℝ) (N : ℕ) : ℝ :=
  let β := 1 - α
  β ^ (2 * (N - 1)) * (σ ^ 2 / (2 * θ)) +
    (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
      α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) *
      ((1 - β ^ (2 * (N - 1))) / (1 - β ^ 2)) -
    (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * ((β ^ (2 * N) - β ^ (N + 1)) / (β - 1)) +
    α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
      ((β ^ (2 * N - 1) * Real.exp (-(θ / N)) - β ^ N * Real.exp (-θ)) /
        (β * Real.exp (θ / N) - 1))

lemma sharpUpperBound_def (K θ σ α : ℝ) (N : ℕ) :
    sharpUpperBound K θ σ α N =
      let β := 1 - α
      β ^ (2 * (N - 1)) * (σ ^ 2 / (2 * θ)) +
        (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
          α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) *
          ((1 - β ^ (2 * (N - 1))) / (1 - β ^ 2)) -
        (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * ((β ^ (2 * N) - β ^ (N + 1)) / (β - 1)) +
        α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
          ((β ^ (2 * N - 1) * Real.exp (-(θ / N)) - β ^ N * Real.exp (-θ)) /
            (β * Real.exp (θ / N) - 1)) :=
  rfl

/-- Displayed MSE upper bound from Section 1 (`\eqref{upper bound}`) of `mean_reverting_OU.tex`,
which has a minus sign before the third term `2 (K^2 / N^2) ((β^{2N} - β^{N+1}) / α^2)`. -/
@[expose] noncomputable def printedUpperBound (K θ σ α : ℝ) (N : ℕ) : ℝ :=
  let β := 1 - α
  β ^ (2 * (N - 1)) * (σ ^ 2 / (2 * θ)) +
    (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
      α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) *
      ((1 - β ^ (2 * (N - 1))) / (1 - β ^ 2)) -
    2 * (K ^ 2 / (N : ℝ) ^ 2) * ((β ^ (2 * N) - β ^ (N + 1)) / α ^ 2) +
    α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
      ((β ^ (2 * N - 1) * Real.exp (-(θ / N)) - β ^ N * Real.exp (-θ)) /
        (β * Real.exp (θ / N) - 1))

lemma printedUpperBound_def (K θ σ α : ℝ) (N : ℕ) :
    printedUpperBound K θ σ α N =
      let β := 1 - α
      β ^ (2 * (N - 1)) * (σ ^ 2 / (2 * θ)) +
        (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
          α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) *
          ((1 - β ^ (2 * (N - 1))) / (1 - β ^ 2)) -
        2 * (K ^ 2 / (N : ℝ) ^ 2) * ((β ^ (2 * N) - β ^ (N + 1)) / α ^ 2) +
        α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
          ((β ^ (2 * N - 1) * Real.exp (-(θ / N)) - β ^ N * Real.exp (-θ)) /
            (β * Real.exp (θ / N) - 1)) :=
  rfl

/-- First-order Taylor approximation factor multiplying `\sigma^2 / (2\theta)` in Remark 1.2 of
`mean_reverting_OU.tex`. -/
@[expose] noncomputable def taylorApproxUpperBound (θ σ α : ℝ) (N : ℕ) : ℝ :=
  let β := 1 - α
  ((1 + θ / ((N : ℝ) * (1 + β))) / (1 + θ / ((N : ℝ) * (1 - β)))) * (σ ^ 2 / (2 * θ))

lemma taylorApproxUpperBound_def (θ σ α : ℝ) (N : ℕ) :
    taylorApproxUpperBound θ σ α N =
      let β := 1 - α
      ((1 + θ / ((N : ℝ) * (1 + β))) / (1 + θ / ((N : ℝ) * (1 - β)))) * (σ ^ 2 / (2 * θ)) :=
  rfl

private lemma isProbabilityMeasure_of_isOrnsteinUhlenbeckSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ σ : ℝ} {N : ℕ} (hN : 1 ≤ N) {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) :
    IsProbabilityMeasure P := by
  rw [isOrnsteinUhlenbeckSample_iff] at hOU
  have h1 := hOU.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  refine ⟨?_⟩
  have hmap := Measure.map_apply_of_aemeasurable h1.aemeasurable MeasurableSet.univ
  rw [h1.map_eq, Set.preimage_univ] at hmap
  simpa using hmap.symm

private lemma integral_sq_sub_mean_of_isOrnsteinUhlenbeckSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ σ : ℝ} (hθ : 0 < θ) {N : ℕ} {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    ∫ ω, (X t ω - mStar ((t : ℝ) / N)) ^ 2 ∂P = σ ^ 2 / (2 * θ) := by
  have hVar := variance_of_isOrnsteinUhlenbeckSample hθ hOU ht
  have hMean : P[X t] = mStar ((t : ℝ) / N) := integral_of_isOrnsteinUhlenbeckSample hOU ht
  rw [isOrnsteinUhlenbeckSample_iff] at hOU
  have h1 := hOU.1 t ht
  rw [variance_eq_integral h1.aemeasurable] at hVar
  simpa [hMean] using hVar

private lemma integral_centered_mul_of_isOrnsteinUhlenbeckSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ σ : ℝ} {N : ℕ} (hN : 1 ≤ N) {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X)
    {s t : ℕ} (hs : s ∈ Finset.Icc 1 N) (ht : t ∈ Finset.Icc 1 N) :
    ∫ ω, (X s ω - mStar ((s : ℝ) / N)) * (X t ω - mStar ((t : ℝ) / N)) ∂P =
      (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(s : ℝ) - (t : ℝ)|) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isOrnsteinUhlenbeckSample hN hOU
  have hMemS := memLp_two_of_isOrnsteinUhlenbeckSample hOU hs
  have hMemT := memLp_two_of_isOrnsteinUhlenbeckSample hOU ht
  have hMeanS : P[X s] = mStar ((s : ℝ) / N) := integral_of_isOrnsteinUhlenbeckSample hOU hs
  have hMeanT : P[X t] = mStar ((t : ℝ) / N) := integral_of_isOrnsteinUhlenbeckSample hOU ht
  rw [isOrnsteinUhlenbeckSample_iff] at hOU
  have hCov := hOU.2 s hs t ht
  change ∫ ω, (X s ω - P[X s]) * (X t ω - P[X t]) ∂P = _ at hCov
  rw [hMeanS, hMeanT] at hCov
  exact hCov

private lemma integrable_finset_sum_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have h3 : Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) P := h1.add h2
      simpa [Finset.sum_insert ha] using h3

private lemma integral_finset_sum_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hInt2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
        integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add h1 hInt2, h2]

/-- Base case `N = 1` of Theorem 1.1:
`\mathbb{E}[|\hat{m}_1 - m^\star(1/N)|^2] = \sigma^2 / (2\theta)`. -/
theorem mse_recursiveEstimator_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} (hθ : 0 < θ) {N : ℕ} (hN : 1 ≤ N) {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) (α : ℝ) :
    ∫ ω, (recursiveEstimator α X 1 ω - mStar ((1 : ℝ) / N)) ^ 2 ∂P = σ ^ 2 / (2 * θ) := by
  have h := integral_sq_sub_mean_of_isOrnsteinUhlenbeckSample hθ hOU
    (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  simpa [recursiveEstimator_one] using h

/-- Exact recursive MSE identity (`\eqref{1}` in Section 4.1 of `mean_reverting_OU.tex`). -/
theorem mse_recursiveEstimator_rec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} (hθ : 0 < θ) {N : ℕ} {t : ℕ} (ht1 : 1 ≤ t) (htN : t + 1 ≤ N)
    {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) (α : ℝ) :
    let β := 1 - α
    let D : ℕ → ℝ := fun s ↦
      ∫ ω, (recursiveEstimator α X s ω - mStar ((s : ℝ) / N)) ^ 2 ∂P
    let d : ℕ → ℝ := fun j ↦
      mStar ((j : ℝ) / N) - mStar (((j - 1 : ℕ) : ℝ) / N)
    let γ : ℕ → ℝ := fun k ↦
      (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * (k : ℝ))
    D (t + 1) = β ^ 2 * (D t + d (t + 1) ^ 2 +
      2 * d (t + 1) * ∑ j ∈ Finset.Icc 2 t, β ^ (t + 1 - j) * d j) +
      α ^ 2 * (σ ^ 2 / (2 * θ)) + 2 * α * β ^ (t + 1) * γ t +
      2 * α ^ 2 * ∑ k ∈ Finset.Icc 1 t, β ^ k * γ k := by
  have hN : 1 ≤ N := by omega
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isOrnsteinUhlenbeckSample hN hOU
  dsimp only
  set β : ℝ := 1 - α
  set m : ℕ → ℝ := fun s ↦ mStar ((s : ℝ) / N)
  set mHat : ℕ → Ω → ℝ := fun s ω ↦ recursiveEstimator α X s ω
  set d : ℕ → ℝ := fun j ↦ m j - m (j - 1)
  set γ : ℕ → ℝ := fun k ↦ (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * (k : ℝ))
  have ht_eq : t + 1 = (t - 1) + 2 := by omega
  have hMemT : MemLp (mHat t) 2 P := memLp_two_recursiveEstimator hOU α ht1 (by omega)
  have hMemNext : MemLp (X (t + 1)) 2 P :=
    memLp_two_of_isOrnsteinUhlenbeckSample hOU (Finset.mem_Icc.mpr ⟨by omega, htN⟩)
  have hMemDiffPrev : MemLp (fun ω ↦ mHat t ω - m (t + 1)) 2 P := hMemT.sub (memLp_const _)
  have hMemDiffCurr : MemLp (fun ω ↦ X (t + 1) ω - m (t + 1)) 2 P := hMemNext.sub (memLp_const _)
  have hPointSq :
      (fun ω ↦ (mHat (t + 1) ω - m (t + 1)) ^ 2) =
        (fun ω ↦ (β ^ 2 * (mHat t ω - m (t + 1)) ^ 2 +
          α ^ 2 * (X (t + 1) ω - m (t + 1)) ^ 2) +
          2 * α * β * ((mHat t ω - m (t + 1)) * (X (t + 1) ω - m (t + 1)))) := by
    ext ω
    have hrec : mHat (t + 1) ω = β * mHat t ω + α * X (t + 1) ω := by
      dsimp only [mHat, β]
      rw [ht_eq, recursiveEstimator_succ_succ]
      have hsub : (t - 1) + 1 = t := by omega
      rw [hsub]
    rw [hrec]
    ring
  have hInt1 : Integrable (fun ω ↦ β ^ 2 * (mHat t ω - m (t + 1)) ^ 2) P :=
    hMemDiffPrev.integrable_sq.const_mul (β ^ 2)
  have hInt2 : Integrable (fun ω ↦ α ^ 2 * (X (t + 1) ω - m (t + 1)) ^ 2) P :=
    hMemDiffCurr.integrable_sq.const_mul (α ^ 2)
  have hInt3 :
      Integrable (fun ω ↦ 2 * α * β * ((mHat t ω - m (t + 1)) * (X (t + 1) ω - m (t + 1)))) P :=
    (hMemDiffPrev.integrable_mul hMemDiffCurr).const_mul (2 * α * β)
  rw [hPointSq,
    integral_add (f := fun ω ↦ β ^ 2 * (mHat t ω - m (t + 1)) ^ 2 +
      α ^ 2 * (X (t + 1) ω - m (t + 1)) ^ 2)
      (g := fun ω ↦ 2 * α * β * ((mHat t ω - m (t + 1)) * (X (t + 1) ω - m (t + 1))))
      (hInt1.add hInt2) hInt3,
    integral_add hInt1 hInt2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  -- Evaluate term 2: E[(X_{t+1} - m_{t+1})^2] = σ^2 / (2θ)
  have hTerm2 : ∫ ω, (X (t + 1) ω - m (t + 1)) ^ 2 ∂P = σ ^ 2 / (2 * θ) :=
    integral_sq_sub_mean_of_isOrnsteinUhlenbeckSample hθ hOU (Finset.mem_Icc.mpr ⟨by omega, htN⟩)
  -- Evaluate term 1: E[(mHat_t - m_{t+1})^2]
  have hMemDiffT : MemLp (fun ω ↦ mHat t ω - m t) 2 P := hMemT.sub (memLp_const _)
  have hPointPrev :
      (fun ω ↦ (mHat t ω - m (t + 1)) ^ 2) =
        (fun ω ↦ ((mHat t ω - m t) ^ 2 + d (t + 1) ^ 2) -
          2 * d (t + 1) * (mHat t ω - m t)) := by
    ext ω
    have hd : d (t + 1) = m (t + 1) - m t := by simp [d]
    rw [hd]
    ring
  have hBias := integral_recursiveEstimator_sub_drift hOU α ht1 (by omega)
  have hTerm1 :
      ∫ ω, (mHat t ω - m (t + 1)) ^ 2 ∂P =
        (∫ ω, (mHat t ω - m t) ^ 2 ∂P) + d (t + 1) ^ 2 +
          2 * d (t + 1) * ∑ j ∈ Finset.Icc 2 t, β ^ (t + 1 - j) * d j := by
    rw [hPointPrev,
      integral_sub (f := fun ω ↦ (mHat t ω - m t) ^ 2 + d (t + 1) ^ 2)
        (g := fun ω ↦ 2 * d (t + 1) * (mHat t ω - m t))
        (hMemDiffT.integrable_sq.add (integrable_const _))
        ((hMemDiffT.integrable one_le_two).const_mul _),
      integral_add hMemDiffT.integrable_sq (integrable_const _),
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul]
    change (∫ ω, (mHat t ω - m t) ^ 2 ∂P) + d (t + 1) ^ 2 -
      2 * d (t + 1) * (∫ ω, (recursiveEstimator α X t ω - mStar ((t : ℝ) / N)) ∂P) = _
    rw [hBias]
    have hSumShift :
        β * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * d j =
          ∑ j ∈ Finset.Icc 2 t, β ^ (t + 1 - j) * d j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hexp : t + 1 - j = (t - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    calc
      (∫ ω, (mHat t ω - m t) ^ 2 ∂P) + d (t + 1) ^ 2 -
          2 * d (t + 1) * (-β * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * d j)
          = (∫ ω, (mHat t ω - m t) ^ 2 ∂P) + d (t + 1) ^ 2 +
              2 * d (t + 1) * (β * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * d j) := by ring
      _ = (∫ ω, (mHat t ω - m t) ^ 2 ∂P) + d (t + 1) ^ 2 +
            2 * d (t + 1) * ∑ j ∈ Finset.Icc 2 t, β ^ (t + 1 - j) * d j := by rw [hSumShift]
  -- Evaluate term 3: E[(mHat_t - m_{t+1}) * (X_{t+1} - m_{t+1})]
  have hZeroNext : ∫ ω, (X (t + 1) ω - m (t + 1)) ∂P = 0 := by
    rw [integral_sub (hMemNext.integrable one_le_two) (integrable_const _),
      integral_of_isOrnsteinUhlenbeckSample hOU (Finset.mem_Icc.mpr ⟨by omega, htN⟩)]
    simp [m]
  have hCovElem : ∀ s ∈ Finset.Icc 1 t,
      ∫ ω, (X s ω - m s) * (X (t + 1) ω - m (t + 1)) ∂P = γ (t + 1 - s) := by
    intro s hs
    simp only [Finset.mem_Icc] at hs
    rw [integral_centered_mul_of_isOrnsteinUhlenbeckSample hN hOU
      (Finset.mem_Icc.mpr ⟨hs.1, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, htN⟩)]
    have habs : |(s : ℝ) - ((t + 1 : ℕ) : ℝ)| = ((t + 1 - s : ℕ) : ℝ) := by
      have hle : (s : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), Nat.cast_sub (by omega)]
      ring
    rw [habs]
  have hPointCross :
      (fun ω ↦ (mHat t ω - m (t + 1)) * (X (t + 1) ω - m (t + 1))) =
        (fun ω ↦ (β ^ (t - 1) * ((X 1 ω - m 1) * (X (t + 1) ω - m (t + 1))) +
          (∑ j ∈ Finset.Icc 2 t,
            α * β ^ (t - j) * ((X j ω - m j) * (X (t + 1) ω - m (t + 1))))) +
          (β ^ (t - 1) * m 1 + (∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * m j) - m (t + 1)) *
            (X (t + 1) ω - m (t + 1))) := by
    ext ω
    have hsum := recursiveEstimator_eq_sum α X ht1 ω
    have hsum_split :
        α * ∑ j ∈ Finset.Icc 2 t, (1 - α) ^ (t - j) * X j ω =
          (∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * (X j ω - m j)) +
            ∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * m j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [β]
      ring
    have h1 :
        mHat t ω =
          (β ^ (t - 1) * (X 1 ω - m 1) +
            ∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * (X j ω - m j)) +
          (β ^ (t - 1) * m 1 + ∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * m j) := by
      change recursiveEstimator α X t ω = _
      rw [hsum, hsum_split]
      dsimp only [β]
      ring
    rw [h1, add_sub_assoc, add_mul]
    congr 1
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hIntCross1 :
      Integrable (fun ω ↦ β ^ (t - 1) * ((X 1 ω - m 1) * (X (t + 1) ω - m (t + 1)))) P := by
    have hMem1 : MemLp (X 1) 2 P :=
      memLp_two_of_isOrnsteinUhlenbeckSample hOU (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    exact ((hMem1.sub (memLp_const (m 1))).integrable_mul hMemDiffCurr).const_mul (β ^ (t - 1))
  have hIntCrossSum :
      ∀ j ∈ Finset.Icc 2 t,
        Integrable (fun ω ↦ α * β ^ (t - j) * ((X j ω - m j) * (X (t + 1) ω - m (t + 1)))) P := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hMemJ : MemLp (X j) 2 P := memLp_two_of_isOrnsteinUhlenbeckSample hOU
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact ((hMemJ.sub (memLp_const (m j))).integrable_mul hMemDiffCurr).const_mul
      (α * β ^ (t - j))
  have hIntCrossConst :
      Integrable (fun ω ↦ (β ^ (t - 1) * m 1 +
        (∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * m j) - m (t + 1)) *
        (X (t + 1) ω - m (t + 1))) P :=
    (hMemDiffCurr.integrable one_le_two).const_mul _
  have hCrossVal :
      ∫ ω, (mHat t ω - m (t + 1)) * (X (t + 1) ω - m (t + 1)) ∂P =
        β ^ (t - 1) * γ t + α * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * γ (t + 1 - j) := by
    rw [hPointCross,
      integral_add
        (f := fun ω ↦ β ^ (t - 1) * ((X 1 ω - m 1) * (X (t + 1) ω - m (t + 1))) +
          ∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * ((X j ω - m j) * (X (t + 1) ω - m (t + 1))))
        (g := fun ω ↦ (β ^ (t - 1) * m 1 +
          (∑ j ∈ Finset.Icc 2 t, α * β ^ (t - j) * m j) - m (t + 1)) *
          (X (t + 1) ω - m (t + 1)))
        (hIntCross1.add (integrable_finset_sum_aux _ _ hIntCrossSum)) hIntCrossConst,
      integral_add hIntCross1 (integrable_finset_sum_aux _ _ hIntCrossSum),
      integral_const_mul, integral_finset_sum_aux _ _ hIntCrossSum, integral_const_mul,
      hZeroNext, mul_zero, add_zero,
      hCovElem 1 (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩), Nat.add_sub_cancel]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j ∈ Finset.Icc 1 t := by
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    rw [integral_const_mul, hCovElem j hj1, mul_assoc]
  -- Combine and reindex the covariance sum
  have hSumReindex :
      2 * α * β * (β ^ (t - 1) * γ t + α * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * γ (t + 1 - j)) =
        2 * α * β ^ (t + 1) * γ t + 2 * α ^ 2 * ∑ k ∈ Finset.Icc 1 t, β ^ k * γ k := by
    have hSplit1 : β ^ (t - 1) * γ t = β ^ t * γ t + α * β ^ (t - 1) * γ t := by
      have hba : (1 : ℝ) = β + α := by dsimp only [β]; ring
      have hpow : β ^ t = β * β ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
      calc
        β ^ (t - 1) * γ t = (β + α) * (β ^ (t - 1) * γ t) := by rw [← hba, one_mul]
        _ = (β * β ^ (t - 1)) * γ t + α * β ^ (t - 1) * γ t := by ring
        _ = β ^ t * γ t + α * β ^ (t - 1) * γ t := by rw [← hpow]
    have hIcc1 : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hNotMem1 : (1 : ℕ) ∉ Finset.Icc 2 t := by simp
    have hJoin :
        α * β ^ (t - 1) * γ t + α * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * γ (t + 1 - j) =
          α * ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * γ (t + 1 - j) := by
      rw [hIcc1, Finset.sum_insert hNotMem1, Nat.add_sub_cancel]
      ring
    have hRefl :
        ∑ j ∈ Finset.Icc 1 t, β ^ (t + 1 - j) * γ (t + 1 - j) =
          ∑ k ∈ Finset.Icc 1 t, β ^ k * γ k := by
      refine Finset.sum_bij (fun j _ ↦ t + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨t + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        rfl
    have hDist :
        β * ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * γ (t + 1 - j) =
          ∑ j ∈ Finset.Icc 1 t, β ^ (t + 1 - j) * γ (t + 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hexp : t + 1 - j = (t - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    calc
      2 * α * β * (β ^ (t - 1) * γ t + α * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * γ (t + 1 - j))
          = 2 * α * β * (β ^ t * γ t +
              (α * β ^ (t - 1) * γ t + α * ∑ j ∈ Finset.Icc 2 t, β ^ (t - j) * γ (t + 1 - j))) := by
            rw [hSplit1]
            ring
      _ = 2 * α * β * (β ^ t * γ t + α * ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * γ (t + 1 - j)) := by
            rw [hJoin]
      _ = 2 * α * (β * β ^ t) * γ t +
            2 * α ^ 2 * (β * ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * γ (t + 1 - j)) := by ring
      _ = 2 * α * β ^ (t + 1) * γ t + 2 * α ^ 2 * ∑ k ∈ Finset.Icc 1 t, β ^ k * γ k := by
            rw [← pow_succ', hDist, hRefl]
  rw [hTerm1, hTerm2, hCrossVal, hSumReindex]
  ring

private lemma geom_sum_Icc_one (r : ℝ) (hr : r ≠ 1) :
    ∀ t : ℕ, ∑ k ∈ Finset.Icc 1 t, r ^ k = (r - r ^ (t + 1)) / (1 - r)
  | 0 => by
      have h1 : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr hr.symm
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp only [zero_add, pow_one]
      field_simp; ring
  | t + 1 => by
      have ih := geom_sum_Icc_one r hr t
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1 : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr hr.symm
      rw [hIcc, Finset.sum_insert (by simp), ih]
      field_simp; ring

private lemma geom_sum_Icc_two (β : ℝ) (hβ : β ≠ 1) {t : ℕ} (ht : 1 ≤ t) :
    1 + 2 * ∑ j ∈ Finset.Icc 2 t, β ^ (t + 1 - j) = (1 + β - 2 * β ^ t) / (1 - β) := by
  have hbij :
      ∑ j ∈ Finset.Icc 2 t, β ^ (t + 1 - j) = ∑ k ∈ Finset.Icc 1 (t - 1), β ^ k := by
    refine Finset.sum_bij (fun j _ ↦ t + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨t + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have h1 : (1 : ℝ) - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hsub : t - 1 + 1 = t := Nat.sub_add_cancel ht
  rw [hbij, geom_sum_Icc_one β hβ (t - 1), hsub]
  field_simp; ring

private lemma noise_rec_algebra (θ σ α : ℝ) (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) (t : ℕ) :
    let β := 1 - α
    let γ : ℕ → ℝ := fun k ↦ (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * (k : ℝ))
    α ^ 2 * (σ ^ 2 / (2 * θ)) + 2 * α * β ^ (t + 1) * γ t +
      2 * α ^ 2 * ∑ k ∈ Finset.Icc 1 t, β ^ k * γ k =
      α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β)) +
        (α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N))))) *
          (β * Real.exp (-(θ / N))) ^ (t + 1) := by
  dsimp only
  set β : ℝ := 1 - α
  set e : ℝ := Real.exp (θ / N)
  set r : ℝ := β * Real.exp (-(θ / N))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hθN : 0 < θ / N := div_pos hθ hN_pos
  have he_gt1 : 1 < e := Real.one_lt_exp_iff.mpr hθN
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  have he_neg_lt1 : Real.exp (-(θ / N)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    nlinarith [Real.exp_pos (-(θ / N))]
  have hSum :
      ∑ k ∈ Finset.Icc 1 t, β ^ k * ((σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * (k : ℝ))) =
        (σ ^ 2 / (2 * θ)) * ((r - r ^ (t + 1)) / (1 - r)) := by
    have hterm :
        ∑ k ∈ Finset.Icc 1 t, β ^ k * ((σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * (k : ℝ))) =
          (σ ^ 2 / (2 * θ)) * ∑ k ∈ Finset.Icc 1 t, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Real.exp (-(θ / N) * (k : ℝ)) = Real.exp (-(θ / N)) ^ k := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rw [hexp, mul_pow]
      ring
    rw [hterm, geom_sum_Icc_one r hr_lt1.ne t]
  have hLead :
      β ^ (t + 1) * ((σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * (t : ℝ))) =
        (σ ^ 2 / (2 * θ)) * e * r ^ (t + 1) := by
    have hexp : Real.exp (-(θ / N) * (t : ℝ)) = e * Real.exp (-(θ / N)) ^ (t + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, mul_pow]
    ring
  rw [hSum, mul_assoc (2 * α), hLead]
  have he_inv : Real.exp (-(θ / N)) = e⁻¹ := Real.exp_neg (θ / N)
  have he_ne : e ≠ 0 := Real.exp_ne_zero _
  have heb_ne : e - β ≠ 0 := sub_ne_zero.mpr (by linarith)
  have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt1.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  change α ^ 2 * (σ ^ 2 / (2 * θ)) + 2 * α * ((σ ^ 2 / (2 * θ)) * e * r ^ (t + 1)) +
      2 * α ^ 2 * ((σ ^ 2 / (2 * θ)) * ((r - r ^ (t + 1)) / (1 - r))) =
    α ^ 2 * (σ ^ 2 / (2 * θ)) * ((e + β) / (e - β)) +
      (α * (σ ^ 2 / θ) * ((e - 1) / (1 - r))) * r ^ (t + 1)
  have hr_eq : r = β * e⁻¹ := by dsimp only [r]; rw [he_inv]
  rw [hr_eq] at h1r_ne ⊢
  have hβ_eq : β = 1 - α := rfl
  rw [hβ_eq] at heb_ne h1r_ne ⊢
  field_simp
  ring

private noncomputable def upperSeq (K θ σ α : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => σ ^ 2 / (2 * θ)
  | t + 2 =>
      let β := 1 - α
      let C₁ := β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
        α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))
      let C₂ := (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)
      let C₃ := α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N))))
      β ^ 2 * upperSeq K θ σ α N (t + 1) + C₁ - C₂ * β ^ (t + 3) +
        C₃ * (β * Real.exp (-(θ / N))) ^ (t + 2)

private lemma beta_unit_props {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < 1 - α ∧ 1 - α < 1 ∧ 1 - (1 - α) ≠ 0 ∧ (1 - α) - 1 ≠ 0 ∧ 1 - (1 - α) ^ 2 ≠ 0 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  nlinarith

private lemma upperSeq_closed_form (K θ σ α : ℝ) (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) (hDenom : 1 - α ≠ Real.exp (-(θ / N))) :
    ∀ {n : ℕ}, 2 ≤ n →
      upperSeq K θ σ α N n =
        let β := 1 - α
        β ^ (2 * (n - 1)) * (σ ^ 2 / (2 * θ)) +
          (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
            α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) *
            ((1 - β ^ (2 * (n - 1))) / (1 - β ^ 2)) -
          (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * ((β ^ (2 * n) - β ^ (n + 1)) / (β - 1)) +
          α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
            ((β ^ (2 * n - 1) * Real.exp (-(θ / N)) - β ^ n * Real.exp (-(θ / N) * (n : ℝ))) /
              (β * Real.exp (θ / N) - 1))
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by
      dsimp only
      set β : ℝ := 1 - α
      set e : ℝ := Real.exp (θ / N)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have he_gt1 : 1 < e := Real.one_lt_exp_iff.mpr (div_pos hθ hN_pos)
      obtain ⟨hβ_pos, hβ_lt1, h1β, hβ1, h1β2⟩ :
          0 < β ∧ β < 1 ∧ 1 - β ≠ 0 ∧ β - 1 ≠ 0 ∧ 1 - β ^ 2 ≠ 0 := beta_unit_props hα0 hα1
      have heb : e - β ≠ 0 := sub_ne_zero.mpr (by linarith)
      have hbe_ne : β * e - 1 ≠ 0 := by
        intro h
        apply hDenom
        have h1 : β * e = 1 := sub_eq_zero.mp h
        have h2 : β = e⁻¹ := eq_inv_of_mul_eq_one_left h1
        simpa [β, e, Real.exp_neg] using h2
      have he_inv : Real.exp (-(θ / N)) = e⁻¹ := Real.exp_neg (θ / N)
      have he_ne : e ≠ 0 := Real.exp_ne_zero _
      have hexp2 : Real.exp (-(θ / N) * ((2 : ℕ) : ℝ)) = e⁻¹ ^ 2 := by
        have h2 : -(θ / (N : ℝ)) * ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * -(θ / (N : ℝ)) := by ring
        rw [h2, Real.exp_nat_mul, Real.exp_neg]
      have h1r : 1 - β * e⁻¹ ≠ 0 := by
        intro h
        have : β * e⁻¹ = 1 := by linarith
        nlinarith [inv_pos.mpr (zero_lt_one.trans he_gt1), mul_inv_cancel₀ he_ne]
      change β ^ 2 * (σ ^ 2 / (2 * θ)) +
          (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
            α ^ 2 * (σ ^ 2 / (2 * θ)) * ((e + β) / (e - β))) -
          (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ 3 +
          α * (σ ^ 2 / θ) * ((e - 1) / (1 - β * Real.exp (-(θ / N)))) *
            (β * Real.exp (-(θ / N))) ^ 2 =
        β ^ 2 * (σ ^ 2 / (2 * θ)) +
          (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
            α ^ 2 * (σ ^ 2 / (2 * θ)) * ((e + β) / (e - β))) *
            ((1 - β ^ 2) / (1 - β ^ 2)) -
          (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * ((β ^ 4 - β ^ 3) / (β - 1)) +
          α * (σ ^ 2 / θ) * ((e - 1) / (1 - β * Real.exp (-(θ / N)))) *
            ((β ^ 3 * Real.exp (-(θ / N)) - β ^ 2 * Real.exp (-(θ / N) * ((2 : ℕ) : ℝ))) /
              (β * e - 1))
      rw [hexp2, he_inv]
      field_simp
  | n + 3, _ => by
      have ih := upperSeq_closed_form K θ σ α hθ hα0 hα1 hN hDenom (n := n + 2) (by omega)
      dsimp only at ih ⊢
      set β : ℝ := 1 - α
      set e : ℝ := Real.exp (θ / N)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have he_gt1 : 1 < e := Real.one_lt_exp_iff.mpr (div_pos hθ hN_pos)
      have hβ_pos : 0 < β := by dsimp only [β]; linarith
      have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
      have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ_lt1.ne'
      have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ_lt1.ne
      have h1β2 : 1 - β ^ 2 ≠ 0 := sub_ne_zero.mpr (by nlinarith)
      have heb : e - β ≠ 0 := sub_ne_zero.mpr (by linarith)
      have hbe_ne : β * e - 1 ≠ 0 := by
        intro h
        apply hDenom
        have h1 : β * e = 1 := sub_eq_zero.mp h
        have h2 : β = e⁻¹ := eq_inv_of_mul_eq_one_left h1
        simpa [β, e, Real.exp_neg] using h2
      have he_inv : Real.exp (-(θ / N)) = e⁻¹ := Real.exp_neg (θ / N)
      have he_ne : e ≠ 0 := Real.exp_ne_zero _
      have h1r : 1 - β * e⁻¹ ≠ 0 := by
        intro h
        have : β * e⁻¹ = 1 := by linarith
        nlinarith [inv_pos.mpr (zero_lt_one.trans he_gt1), mul_inv_cancel₀ he_ne]
      have hUnfold :
          upperSeq K θ σ α N (n + 3) =
            β ^ 2 * upperSeq K θ σ α N (n + 2) +
              (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
                α ^ 2 * (σ ^ 2 / (2 * θ)) * ((e + β) / (e - β))) -
              (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ (n + 4) +
              α * (σ ^ 2 / θ) * ((e - 1) / (1 - β * Real.exp (-(θ / N)))) *
                (β * Real.exp (-(θ / N))) ^ (n + 3) :=
        rfl
      rw [hUnfold, ih]
      have hs1 : n + 2 - 1 = n + 1 := by omega
      have hs2 : n + 3 - 1 = n + 2 := by omega
      have hs3 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
      have hs4 : 2 * (n + 3) - 1 = 2 * n + 5 := by omega
      rw [hs1, hs2, hs3, hs4]
      have hexpN2 : Real.exp (-(θ / N) * ((n + 2 : ℕ) : ℝ)) = e⁻¹ ^ (n + 2) := by
        have hcomm : -(θ / (N : ℝ)) * ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * -(θ / (N : ℝ)) := by
          ring
        rw [hcomm, Real.exp_nat_mul, he_inv]
      have hexpN3 : Real.exp (-(θ / N) * ((n + 3 : ℕ) : ℝ)) = e⁻¹ ^ (n + 3) := by
        have hcomm : -(θ / (N : ℝ)) * ((n + 3 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) * -(θ / (N : ℝ)) := by
          ring
        rw [hcomm, Real.exp_nat_mul, he_inv]
      rw [hexpN2, hexpN3, he_inv]
      have hp1 : β ^ (2 * (n + 2)) = β ^ 2 * β ^ (2 * (n + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have hp2 : β ^ (2 * (n + 3)) = β ^ 2 * β ^ (2 * (n + 2)) := by
        rw [← pow_add]
        congr 1
        omega
      have hp3 : β ^ (n + 3 + 1) = β ^ (n + 4) := rfl
      have hp4 : β ^ (n + 2 + 1) = β ^ (n + 3) := rfl
      have hp5 : β ^ (2 * n + 5) = β ^ 2 * β ^ (2 * n + 3) := by
        rw [← pow_add]
        congr 1
        omega
      have hp6 : β ^ (n + 3) = β * β ^ (n + 2) := pow_succ' β (n + 2)
      have hp7 : β ^ (n + 4) = β ^ 2 * β ^ (n + 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hp8 : e⁻¹ ^ (n + 3) = e⁻¹ * e⁻¹ ^ (n + 2) := pow_succ' e⁻¹ (n + 2)
      have he_mul : e * e⁻¹ = 1 := mul_inv_cancel₀ he_ne
      set C₁ : ℝ := β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
        α ^ 2 * (σ ^ 2 / (2 * θ)) * ((e + β) / (e - β))
      set C₂ : ℝ := (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)
      set C₃ : ℝ := α * (σ ^ 2 / θ) * ((e - 1) / (1 - β * e⁻¹))
      have hT1 :
          β ^ 2 * (β ^ (2 * (n + 1)) * (σ ^ 2 / (2 * θ))) =
            β ^ (2 * (n + 2)) * (σ ^ 2 / (2 * θ)) := by
        rw [hp1]
        ring
      have hT2 :
          β ^ 2 * (C₁ * ((1 - β ^ (2 * (n + 1))) / (1 - β ^ 2))) + C₁ =
            C₁ * ((1 - β ^ (2 * (n + 2))) / (1 - β ^ 2)) := by
        rw [hp1]
        field_simp
        ring
      have hT3 :
          β ^ 2 * (C₂ * ((β ^ (2 * (n + 2)) - β ^ (n + 2 + 1)) / (β - 1))) + C₂ * β ^ (n + 4) =
            C₂ * ((β ^ (2 * (n + 3)) - β ^ (n + 3 + 1)) / (β - 1)) := by
        rw [hp2, hp3, hp4, hp6, hp7]
        field_simp
        ring
      have hT4 :
          β ^ 2 * (C₃ * ((β ^ (2 * n + 3) * e⁻¹ - β ^ (n + 2) * e⁻¹ ^ (n + 2)) / (β * e - 1))) +
              C₃ * (β * e⁻¹) ^ (n + 3) =
            C₃ * ((β ^ (2 * n + 5) * e⁻¹ - β ^ (n + 3) * e⁻¹ ^ (n + 3)) / (β * e - 1)) := by
        have hinner :
            β ^ 2 * ((β ^ (2 * n + 3) * e⁻¹ - β ^ (n + 2) * e⁻¹ ^ (n + 2)) / (β * e - 1)) +
                (β * e⁻¹) ^ (n + 3) =
              (β ^ (2 * n + 5) * e⁻¹ - β ^ (n + 3) * e⁻¹ ^ (n + 3)) / (β * e - 1) := by
          have hnum :
              β ^ 2 * (β ^ (2 * n + 3) * e⁻¹ - β ^ (n + 2) * e⁻¹ ^ (n + 2)) +
                  (β * e⁻¹) ^ (n + 3) * (β * e - 1) =
                β ^ (2 * n + 5) * e⁻¹ - β ^ (n + 3) * e⁻¹ ^ (n + 3) := by
            rw [hp5, hp8, mul_pow, hp6]
            linear_combination β ^ 2 * β ^ (n + 2) * e⁻¹ ^ (n + 2) * he_mul
          conv_lhs =>
            rw [mul_div_assoc', ← mul_div_cancel_right₀ ((β * e⁻¹) ^ (n + 3)) hbe_ne, ← add_div,
              hnum]
        linear_combination C₃ * hinner
      calc
        β ^ 2 * (β ^ (2 * (n + 1)) * (σ ^ 2 / (2 * θ)) +
            C₁ * ((1 - β ^ (2 * (n + 1))) / (1 - β ^ 2)) -
            C₂ * ((β ^ (2 * (n + 2)) - β ^ (n + 2 + 1)) / (β - 1)) +
            C₃ * ((β ^ (2 * n + 3) * e⁻¹ - β ^ (n + 2) * e⁻¹ ^ (n + 2)) / (β * e - 1))) +
            C₁ - C₂ * β ^ (n + 4) + C₃ * (β * e⁻¹) ^ (n + 3)
            = (β ^ 2 * (β ^ (2 * (n + 1)) * (σ ^ 2 / (2 * θ)))) +
                (β ^ 2 * (C₁ * ((1 - β ^ (2 * (n + 1))) / (1 - β ^ 2))) + C₁) -
                (β ^ 2 * (C₂ * ((β ^ (2 * (n + 2)) - β ^ (n + 2 + 1)) / (β - 1))) +
                  C₂ * β ^ (n + 4)) +
                (β ^ 2 * (C₃ * ((β ^ (2 * n + 3) * e⁻¹ - β ^ (n + 2) * e⁻¹ ^ (n + 2)) /
                  (β * e - 1))) + C₃ * (β * e⁻¹) ^ (n + 3)) := by ring
        _ = β ^ (2 * (n + 2)) * (σ ^ 2 / (2 * θ)) +
              C₁ * ((1 - β ^ (2 * (n + 2))) / (1 - β ^ 2)) -
              C₂ * ((β ^ (2 * (n + 3)) - β ^ (n + 3 + 1)) / (β - 1)) +
              C₃ * ((β ^ (2 * n + 5) * e⁻¹ - β ^ (n + 3) * e⁻¹ ^ (n + 3)) / (β * e - 1)) := by
            rw [hT1, hT2, hT3, hT4]

private lemma upperSeq_eq_sharpUpperBound {K θ σ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) (hDenom : 1 - α ≠ Real.exp (-(θ / N))) :
    upperSeq K θ σ α N N = sharpUpperBound K θ σ α N := by
  rw [upperSeq_closed_form K θ σ α hθ hα0 hα1 (by omega) hDenom hN, sharpUpperBound_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexpN : -(θ / (N : ℝ)) * (N : ℝ) = -θ := by
    field_simp
  rw [hexpN]

private lemma mse_recursiveEstimator_le_upperSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ K α : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) {mStar : ℝ → ℝ} (hm : IsLipschitzOnUnitInterval K mStar)
    {X : ℕ → Ω → ℝ} (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) :
    ∀ {t : ℕ}, 1 ≤ t → t ≤ N →
      ∫ ω, (recursiveEstimator α X t ω - mStar ((t : ℝ) / N)) ^ 2 ∂P ≤ upperSeq K θ σ α N t
  | 0, ht1, _ => by omega
  | 1, _, _ => by
      have h := mse_recursiveEstimator_one hθ hN hOU α
      simpa [upperSeq] using h.le
  | t + 2, _, htN => by
      have ih := mse_recursiveEstimator_le_upperSeq hθ hK hα0 hα1 hN hm hOU
        (t := t + 1) (by omega) (by omega)
      have hrec := mse_recursiveEstimator_rec hθ (t := t + 1) (by omega) htN hOU α
      have hnoise := noise_rec_algebra θ σ α hθ hα0 hα1 hN (t + 1)
      dsimp only at hrec hnoise
      set β : ℝ := 1 - α
      set d : ℕ → ℝ := fun j ↦
        mStar ((j : ℝ) / N) - mStar (((j - 1 : ℕ) : ℝ) / N)
      have hβ_pos : 0 < β := by dsimp only [β]; linarith
      have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
      have hKN_nonneg : 0 ≤ K / (N : ℝ) := div_nonneg hK (Nat.cast_nonneg N)
      have hd_abs : ∀ j ∈ Finset.Icc 2 (t + 2), |d j| ≤ K / (N : ℝ) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have hlip := abs_drift_sub_le hm hN (t := j) (s := j - 1)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hdiff : |(j : ℝ) - ((j - 1 : ℕ) : ℝ)| = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          norm_num
        rw [hdiff, mul_one] at hlip
        exact hlip
      have hd_sq : d (t + 2) ^ 2 ≤ K ^ 2 / (N : ℝ) ^ 2 := by
        have h1 := hd_abs (t + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have h2 : d (t + 2) ^ 2 ≤ (K / (N : ℝ)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [div_pow] using h2
      have hd_cross :
          2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j ≤
            (K ^ 2 / (N : ℝ) ^ 2) *
              (2 * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j)) := by
        have h1 :
            d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j ≤
              |d (t + 2)| *
                ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * |d j| := by
          calc
            d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j
                ≤ |d (t + 2) *
                    ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j| := le_abs_self _
            _ = |d (t + 2)| *
                  |∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j| := abs_mul _ _
            _ ≤ |d (t + 2)| *
                  ∑ j ∈ Finset.Icc 2 (t + 1), |β ^ (t + 1 + 1 - j) * d j| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
            _ = |d (t + 2)| *
                  ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * |d j| := by
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [abs_mul, abs_of_pos (pow_pos hβ_pos _)]
        have h2 :
            |d (t + 2)| * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * |d j| ≤
              (K / (N : ℝ)) *
                ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * (K / (N : ℝ)) := by
          refine mul_le_mul (hd_abs (t + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
            (Finset.sum_le_sum fun j hj ↦ ?_)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hβ_pos.le _) (abs_nonneg _))
            hKN_nonneg
          simp only [Finset.mem_Icc] at hj
          exact mul_le_mul_of_nonneg_left
            (hd_abs j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)) (pow_nonneg hβ_pos.le _)
        have h3 :
            (K / (N : ℝ)) *
                ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * (K / (N : ℝ)) =
              (K ^ 2 / (N : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        linarith
      have hDriftPart :
          d (t + 2) ^ 2 +
              2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j ≤
            ((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) := by
        have hcomb :
            d (t + 2) ^ 2 +
                2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j ≤
              (K ^ 2 / (N : ℝ) ^ 2) *
                (1 + 2 * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j)) := by
          linarith
        rw [geom_sum_Icc_two β hβ_lt1.ne (by omega)] at hcomb
        linarith
      have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ_lt1.ne'
      have hDriftSplit :
          β ^ 2 * (((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)) =
            β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) -
              (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ (t + 3) := by
        have hp : β ^ (t + 3) = β ^ 2 * β ^ (t + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hp]
        field_simp
      have hUnfold :
          upperSeq K θ σ α N (t + 2) =
            β ^ 2 * upperSeq K θ σ α N (t + 1) +
              (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
                α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) -
              (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ (t + 3) +
              α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
                (β * Real.exp (-(θ / N))) ^ (t + 2) :=
        rfl
      rw [hrec, hUnfold]
      have hQuad :
          β ^ 2 * ((∫ ω, (recursiveEstimator α X (t + 1) ω -
              mStar (((t + 1 : ℕ) : ℝ) / N)) ^ 2 ∂P) +
              d (t + 2) ^ 2 +
              2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j) ≤
            β ^ 2 * upperSeq K θ σ α N (t + 1) +
              β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) -
              (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ (t + 3) := by
        have hstep1 :
            β ^ 2 * ((∫ ω, (recursiveEstimator α X (t + 1) ω -
                mStar (((t + 1 : ℕ) : ℝ) / N)) ^ 2 ∂P) +
                d (t + 2) ^ 2 +
                2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j) ≤
              β ^ 2 * (upperSeq K θ σ α N (t + 1) +
                ((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
        calc
          β ^ 2 * ((∫ ω, (recursiveEstimator α X (t + 1) ω -
              mStar (((t + 1 : ℕ) : ℝ) / N)) ^ 2 ∂P) +
              d (t + 2) ^ 2 +
              2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j)
              ≤ β ^ 2 * (upperSeq K θ σ α N (t + 1) +
                  ((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)) := hstep1
          _ = β ^ 2 * upperSeq K θ σ α N (t + 1) +
                β ^ 2 * (((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)) := by
              ring
          _ = β ^ 2 * upperSeq K θ σ α N (t + 1) +
                β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) -
                (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ (t + 3) := by
              rw [hDriftSplit]
              ring
      linarith [hnoise]

/-- Main theorem (Theorem `\ref{main theorem}`, sharp upper bound): for `2 ≤ N`, `0 < θ`,
`0 < σ`, `0 ≤ K`, `0 < α < 1` with `1 - α ≠ exp(-θ/N)`, and any `K`-Lipschitz drift `mStar`
on `[0, 1]`, `\mathbb{E}[|\hat{m}_N - m^\star(1)|^2]` is bounded above by
`\mathrm{sharpUpperBound}(K,\theta,\sigma,\alpha,N)`. -/
theorem mse_recursiveEstimator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ K α : ℝ} (hθ : 0 < θ) (_hσ : 0 < σ) (hK : 0 ≤ K) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) (hDenom : 1 - α ≠ Real.exp (-(θ / N)))
    {mStar : ℝ → ℝ} (hm : IsLipschitzOnUnitInterval K mStar) {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) :
    ∫ ω, (recursiveEstimator α X N ω - mStar ((N : ℝ) / N)) ^ 2 ∂P ≤
      sharpUpperBound K θ σ α N := by
  have h := mse_recursiveEstimator_le_upperSeq hθ hK hα0 hα1 (by omega) hm hOU (by omega) le_rfl
  rwa [upperSeq_eq_sharpUpperBound hθ hα0 hα1 hN hDenom] at h

private lemma mse_recursiveEstimator_eq_upperSeq_of_linear {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ σ K α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) {mStar : ℝ → ℝ}
    (hlin : (∃ m₀ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, mStar t = m₀ + K * t) ∨
      (∃ m₀ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, mStar t = m₀ - K * t))
    {X : ℕ → Ω → ℝ} (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) :
    ∀ {t : ℕ}, 1 ≤ t → t ≤ N →
      ∫ ω, (recursiveEstimator α X t ω - mStar ((t : ℝ) / N)) ^ 2 ∂P = upperSeq K θ σ α N t
  | 0, ht1, _ => by omega
  | 1, _, _ => by
      simpa [upperSeq] using mse_recursiveEstimator_one hθ hN hOU α
  | t + 2, _, htN => by
      have ih := mse_recursiveEstimator_eq_upperSeq_of_linear hθ hα0 hα1 hN hlin hOU
        (t := t + 1) (by omega) (by omega)
      have hrec := mse_recursiveEstimator_rec hθ (t := t + 1) (by omega) htN hOU α
      have hnoise := noise_rec_algebra θ σ α hθ hα0 hα1 hN (t + 1)
      dsimp only at hrec hnoise
      set β : ℝ := 1 - α
      set d : ℕ → ℝ := fun j ↦
        mStar ((j : ℝ) / N) - mStar (((j - 1 : ℕ) : ℝ) / N)
      have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hd_sgn : ∃ sgn : ℝ, sgn ^ 2 = 1 ∧ ∀ j ∈ Finset.Icc 2 N, d j = sgn * (K / (N : ℝ)) := by
        have hmem : ∀ j ∈ Finset.Icc 2 N,
            (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 ∧ (((j - 1 : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
          intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
              (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj.2)⟩,
            ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
              (div_le_one hN_pos).mpr (Nat.cast_le.mpr (by omega))⟩⟩
        rcases hlin with ⟨m₀, hm₀⟩ | ⟨m₀, hm₀⟩
        · refine ⟨1, one_pow 2, fun j hj ↦ ?_⟩
          have hj1 : 1 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
          dsimp only [d]
          rw [hm₀ _ (hmem j hj).1, hm₀ _ (hmem j hj).2, Nat.cast_sub hj1]
          field_simp; ring
        · refine ⟨-1, by norm_num, fun j hj ↦ ?_⟩
          have hj1 : 1 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
          dsimp only [d]
          rw [hm₀ _ (hmem j hj).1, hm₀ _ (hmem j hj).2, Nat.cast_sub hj1]
          field_simp; ring
      obtain ⟨sgn, hsgn, hd_eq⟩ := hd_sgn
      have hDriftPart :
          d (t + 2) ^ 2 +
              2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j =
            ((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) := by
        have hdt2 := hd_eq (t + 2) (Finset.mem_Icc.mpr ⟨by omega, htN⟩)
        have hsum :
            ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j =
              sgn * (K / (N : ℝ)) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Icc] at hj
          rw [hd_eq j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)]
          ring
        have hcomb :
            d (t + 2) ^ 2 +
                2 * d (t + 2) * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j) * d j =
              (K ^ 2 / (N : ℝ) ^ 2) *
                (1 + 2 * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j)) := by
          rw [hdt2, hsum]
          linear_combination (K ^ 2 / (N : ℝ) ^ 2) *
            (1 + 2 * ∑ j ∈ Finset.Icc 2 (t + 1), β ^ (t + 1 + 1 - j)) * hsgn
        rw [hcomb, geom_sum_Icc_two β hβ_lt1.ne (by omega)]
        ring
      have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ_lt1.ne'
      have hDriftSplit :
          β ^ 2 * (((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)) =
            β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) -
              (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ (t + 3) := by
        have hp : β ^ (t + 3) = β ^ 2 * β ^ (t + 1) := by rw [← pow_add]; congr 1; omega
        rw [hp]; field_simp
      have hUnfold :
          upperSeq K θ σ α N (t + 2) =
            β ^ 2 * upperSeq K θ σ α N (t + 1) +
              (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
                α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) -
              (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * β ^ (t + 3) +
              α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
                (β * Real.exp (-(θ / N))) ^ (t + 2) :=
        rfl
      have h11 : t + 1 + 1 = t + 2 := rfl
      simp only [h11] at hrec hDriftPart hnoise
      dsimp only [d] at hDriftPart
      have hstep :
          β ^ 2 * ((∫ ω, (recursiveEstimator α X (t + 1) ω -
              mStar (((t + 1 : ℕ) : ℝ) / N)) ^ 2 ∂P) +
              (mStar (((t + 2 : ℕ) : ℝ) / N) - mStar (((t + 2 - 1 : ℕ) : ℝ) / N)) ^ 2 +
              2 * (mStar (((t + 2 : ℕ) : ℝ) / N) - mStar (((t + 2 - 1 : ℕ) : ℝ) / N)) *
                ∑ x ∈ Finset.Icc 2 (t + 1), β ^ (t + 2 - x) *
                  (mStar ((x : ℝ) / N) - mStar (((x - 1 : ℕ) : ℝ) / N))) =
            β ^ 2 * upperSeq K θ σ α N (t + 1) +
              β ^ 2 * (((1 + β - 2 * β ^ (t + 1)) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2)) := by
        rw [ih, add_assoc]
        linear_combination β ^ 2 * hDriftPart
      linarith [hrec, hstep, hnoise, hUnfold, hDriftSplit]

/-- Sharpness of Theorem `\ref{main theorem}`: if `mStar` is linear on `[0, 1]` with slope `±K`,
then `\mathbb{E}[|\hat{m}_N - m^\star(1)|^2]` equals
`\mathrm{sharpUpperBound}(K,\theta,\sigma,\alpha,N)`. -/
theorem mse_recursiveEstimator_eq_of_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ K α : ℝ} (hθ : 0 < θ) (_hσ : 0 < σ) (_hK : 0 ≤ K) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) (hDenom : 1 - α ≠ Real.exp (-(θ / N)))
    {mStar : ℝ → ℝ}
    (hlin : (∃ m₀ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, mStar t = m₀ + K * t) ∨
      (∃ m₀ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, mStar t = m₀ - K * t))
    {X : ℕ → Ω → ℝ} (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) :
    ∫ ω, (recursiveEstimator α X N ω - mStar ((N : ℝ) / N)) ^ 2 ∂P =
      sharpUpperBound K θ σ α N := by
  have h := mse_recursiveEstimator_eq_upperSeq_of_linear hθ hα0 hα1 (by omega) hlin hOU
    (by omega) le_rfl
  rwa [upperSeq_eq_sharpUpperBound hθ hα0 hα1 hN hDenom] at h

private lemma printedUpperBound_sub_sharpUpperBound {K θ σ α : ℝ} (hα0 : 0 < α) (N : ℕ) :
    printedUpperBound K θ σ α N - sharpUpperBound K θ σ α N =
      -4 * (K ^ 2 / (N : ℝ) ^ 2) * (((1 - α) ^ (2 * N) - (1 - α) ^ (N + 1)) / α ^ 2) := by
  rw [printedUpperBound_def, sharpUpperBound_def]
  dsimp only
  have hα_ne : α ≠ 0 := hα0.ne'
  have h1 : 1 - (1 - α) ≠ 0 := by linarith
  have h2 : (1 - α) - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma sharpUpperBound_le_printedUpperBound {K θ σ α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {N : ℕ} (hN : 2 ≤ N) :
    sharpUpperBound K θ σ α N ≤ printedUpperBound K θ σ α N := by
  have hdiff := printedUpperBound_sub_sharpUpperBound (K := K) (θ := θ) (σ := σ) hα0 N
  have hβ_pos : 0 < 1 - α := by linarith
  have hβ_lt1 : 1 - α < 1 := by linarith
  have hpow : (1 - α) ^ (2 * N) < (1 - α) ^ (N + 1) :=
    pow_lt_pow_right_of_lt_one₀ hβ_pos hβ_lt1 (by omega)
  have hnum : (1 - α) ^ (2 * N) - (1 - α) ^ (N + 1) < 0 := sub_neg.mpr hpow
  have hquot : ((1 - α) ^ (2 * N) - (1 - α) ^ (N + 1)) / α ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum.le (sq_nonneg α)
  have hcoeff : 0 ≤ K ^ 2 / (N : ℝ) ^ 2 := div_nonneg (sq_nonneg K) (sq_nonneg _)
  have hnonneg :
      0 ≤ -4 * (K ^ 2 / (N : ℝ) ^ 2) * (((1 - α) ^ (2 * N) - (1 - α) ^ (N + 1)) / α ^ 2) := by
    nlinarith
  linarith

/-- Validity of the displayed bound `\eqref{upper bound}` from Section 1 of
`mean_reverting_OU.tex`. -/
theorem mse_recursiveEstimator_le_printed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ K α : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hK : 0 ≤ K) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) (hDenom : 1 - α ≠ Real.exp (-(θ / N)))
    {mStar : ℝ → ℝ} (hm : IsLipschitzOnUnitInterval K mStar) {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) :
    ∫ ω, (recursiveEstimator α X N ω - mStar ((N : ℝ) / N)) ^ 2 ∂P ≤
      printedUpperBound K θ σ α N :=
  le_trans (mse_recursiveEstimator_le hθ hσ hK hα0 hα1 hN hDenom hm hOU)
    (sharpUpperBound_le_printedUpperBound hα0 hα1 hN)

/-- Exact gap `1 / 4` between the displayed bound `\eqref{upper bound}` and `sharpUpperBound` at
`K = 1, θ = 1, σ = 1, α = 1 / 2, N = 2`. -/
theorem printedUpperBound_sub_sharpUpperBound_example :
    printedUpperBound 1 1 1 (1 / 2) 2 - sharpUpperBound 1 1 1 (1 / 2) 2 = 1 / 4 := by
  rw [printedUpperBound_sub_sharpUpperBound (by norm_num)]
  norm_num

/-- Counterexample to sharpness of the displayed formula `\eqref{upper bound}` in Theorem 1.1:
for linear drift `mStar(t) = t` (`K = 1`), `θ = 1`, `σ = 1`, `α = 1 / 2`, `N = 2`, the true MSE
equals `sharpUpperBound 1 1 1 (1 / 2) 2`, which is strictly smaller than
`printedUpperBound 1 1 1 (1 / 2) 2` by `1 / 4`. -/
theorem printedUpperBound_not_sharp_counterexample :
    ∫ ω, (recursiveEstimator (1 / 2) (canonicalOUProcess 1 1 2 (fun t ↦ t)) 2 ω -
      (fun t : ℝ ↦ t) ((2 : ℝ) / 2)) ^ 2 ∂canonicalOUMeasure <
      printedUpperBound 1 1 1 (1 / 2) 2 := by
  have hDenom : 1 - (1 / 2 : ℝ) ≠ Real.exp (-((1 : ℝ) / (2 : ℕ))) := by
    have hexp : (1 : ℝ) / 2 < Real.exp (-((1 : ℝ) / (2 : ℕ))) := by
      have h1 := Real.add_one_lt_exp (x := -((1 : ℝ) / (2 : ℕ))) (by norm_num)
      norm_num at h1 ⊢
      linarith
    linarith
  have hEq := mse_recursiveEstimator_eq_of_linear
    (θ := 1) (σ := 1) (K := 1) (α := 1 / 2) (N := 2)
    zero_lt_one zero_lt_one zero_le_one (by norm_num) (by norm_num) le_rfl hDenom
    (Or.inl ⟨0, fun t _ ↦ by ring⟩)
    (isOrnsteinUhlenbeckSample_canonicalOUProcess zero_lt_one (by decide) (fun t ↦ t))
  have hGap := printedUpperBound_sub_sharpUpperBound_example
  linarith

/-- Remark 1.2 (item 1): the denominator `β * exp(θ / N) - 1` is nonzero if and only if
`β ≠ exp(-(θ / N))`. -/
theorem beta_mul_exp_sub_one_ne_zero_iff (β θ : ℝ) (N : ℕ) :
    β * Real.exp (θ / N) - 1 ≠ 0 ↔ β ≠ Real.exp (-(θ / N)) := by
  rw [ne_eq, ne_eq, sub_eq_zero, Real.exp_neg, not_iff_not]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_left h
  · intro h
    rw [h, inv_mul_cancel₀ (Real.exp_ne_zero _)]

private lemma tendsto_div_natCast_atTop (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / (N : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_exp_div_natCast_atTop (c : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.exp (c / (N : ℝ))) atTop (nhds 1) := by
  have h := (Real.continuous_exp.tendsto 0).comp (tendsto_div_natCast_atTop c)
  rw [Real.exp_zero] at h
  exact h

private lemma tendsto_pow_monotone_atTop {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {f : ℕ → ℕ}
    (hf_mono : Monotone f) (hf_unbdd : ∀ b : ℕ, ∃ n : ℕ, b ≤ f n) :
    Tendsto (fun N : ℕ ↦ r ^ f N) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
    (tendsto_atTop_atTop_of_monotone hf_mono hf_unbdd)

/-- Remark 1.2 (item 2): as `N → ∞`, `sharpUpperBound K θ σ α N` converges to the stationary
noise variance `σ^2 / (2θ)`. -/
theorem tendsto_sharpUpperBound_atTop {θ σ K α : ℝ} (hθ : 0 < θ) (_hσ : 0 < σ) (_hK : 0 ≤ K)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun N : ℕ ↦ sharpUpperBound K θ σ α N) atTop (nhds (σ ^ 2 / (2 * θ))) := by
  set β : ℝ := 1 - α
  obtain ⟨hβ_pos, hβ_lt1, h1β, hβ1, h1β2⟩ :
      0 < β ∧ β < 1 ∧ 1 - β ≠ 0 ∧ β - 1 ≠ 0 ∧ 1 - β ^ 2 ≠ 0 := beta_unit_props hα0 hα1
  have hExpPos : Tendsto (fun N : ℕ ↦ Real.exp (θ / (N : ℝ))) atTop (nhds 1) :=
    tendsto_exp_div_natCast_atTop θ
  have hExpNeg : Tendsto (fun N : ℕ ↦ Real.exp (-(θ / (N : ℝ)))) atTop (nhds 1) := by
    simpa [neg_div] using tendsto_exp_div_natCast_atTop (-θ)
  have hPowSub1 : Tendsto (fun N : ℕ ↦ β ^ (2 * (N - 1))) atTop (nhds 0) :=
    tendsto_pow_monotone_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega) (fun b ↦ ⟨b + 1, by omega⟩)
  have hPow2N : Tendsto (fun N : ℕ ↦ β ^ (2 * N)) atTop (nhds 0) :=
    tendsto_pow_monotone_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hPowN1 : Tendsto (fun N : ℕ ↦ β ^ (N + 1)) atTop (nhds 0) :=
    tendsto_pow_monotone_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hPowOdd : Tendsto (fun N : ℕ ↦ β ^ (2 * N - 1)) atTop (nhds 0) :=
    tendsto_pow_monotone_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega) (fun b ↦ ⟨b + 1, by omega⟩)
  have hKsq : Tendsto (fun N : ℕ ↦ K ^ 2 / (N : ℝ) ^ 2) atTop (nhds 0) := by
    have h1 := tendsto_div_natCast_atTop K
    have h0 : (0 : ℝ) * 0 = 0 := zero_mul 0
    rw [← h0]
    refine (h1.mul h1).congr' ?_
    filter_upwards with N
    ring
  have hTerm1 :
      Tendsto (fun N : ℕ ↦ β ^ (2 * (N - 1)) * (σ ^ 2 / (2 * θ))) atTop (nhds 0) := by
    simpa using hPowSub1.mul_const (σ ^ 2 / (2 * θ))
  have hRatio1 :
      Tendsto (fun N : ℕ ↦ (Real.exp (θ / (N : ℝ)) + β) / (Real.exp (θ / (N : ℝ)) - β))
        atTop (nhds ((1 + β) / (1 - β))) :=
    (hExpPos.add_const β).div (hExpPos.sub_const β) h1β
  have hFactor2 :
      Tendsto (fun N : ℕ ↦ (1 - β ^ (2 * (N - 1))) / (1 - β ^ 2))
        atTop (nhds (1 / (1 - β ^ 2))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hPowSub1).div_const (1 - β ^ 2)
  have hTerm2 :
      Tendsto (fun N : ℕ ↦
        (β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
          α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) *
          ((1 - β ^ (2 * (N - 1))) / (1 - β ^ 2)))
        atTop (nhds (σ ^ 2 / (2 * θ))) := by
    have hA :
        Tendsto (fun N : ℕ ↦ β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2))
          atTop (nhds 0) := by
      simpa using hKsq.const_mul (β ^ 2 * ((1 + β) / (1 - β)))
    have hB :
        Tendsto (fun N : ℕ ↦
          α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β)))
          atTop (nhds (α ^ 2 * (σ ^ 2 / (2 * θ)) * ((1 + β) / (1 - β)))) :=
      hRatio1.const_mul (α ^ 2 * (σ ^ 2 / (2 * θ)))
    have hlim :
        (0 + α ^ 2 * (σ ^ 2 / (2 * θ)) * ((1 + β) / (1 - β))) * (1 / (1 - β ^ 2)) =
          σ ^ 2 / (2 * θ) := by
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hβ_eq : β = 1 - α := rfl
      rw [hβ_eq] at h1β h1β2 ⊢
      field_simp
      ring
    convert (hA.add hB).mul hFactor2 using 1
    rw [hlim]
  have hTerm3 :
      Tendsto (fun N : ℕ ↦
        (2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) * ((β ^ (2 * N) - β ^ (N + 1)) / (β - 1)))
        atTop (nhds 0) := by
    have hquot : Tendsto (fun N : ℕ ↦ (β ^ (2 * N) - β ^ (N + 1)) / (β - 1)) atTop (nhds 0) := by
      simpa using (hPow2N.sub hPowN1).div_const (β - 1)
    simpa using (hKsq.const_mul (2 / (1 - β))).mul hquot
  have hTerm4 :
      Tendsto (fun N : ℕ ↦
        α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
          ((β ^ (2 * N - 1) * Real.exp (-(θ / N)) - β ^ N * Real.exp (-θ)) /
            (β * Real.exp (θ / N) - 1)))
        atTop (nhds 0) := by
    have h4a :
        Tendsto (fun N : ℕ ↦ (Real.exp (θ / (N : ℝ)) - 1) / (1 - β * Real.exp (-(θ / (N : ℝ)))))
          atTop (nhds 0) := by
      have hnum : Tendsto (fun N : ℕ ↦ Real.exp (θ / (N : ℝ)) - 1) atTop (nhds 0) := by
        simpa using hExpPos.sub_const 1
      have hden :
          Tendsto (fun N : ℕ ↦ 1 - β * Real.exp (-(θ / (N : ℝ)))) atTop (nhds (1 - β)) := by
        simpa using tendsto_const_nhds.sub (hExpNeg.const_mul β)
      convert hnum.div hden h1β using 1
      simp
    have h4b :
        Tendsto (fun N : ℕ ↦
          (β ^ (2 * N - 1) * Real.exp (-(θ / (N : ℝ))) - β ^ N * Real.exp (-θ)) /
            (β * Real.exp (θ / (N : ℝ)) - 1))
          atTop (nhds 0) := by
      have hnum :
          Tendsto (fun N : ℕ ↦
            β ^ (2 * N - 1) * Real.exp (-(θ / (N : ℝ))) - β ^ N * Real.exp (-θ))
            atTop (nhds 0) := by
        have hp1 := hPowOdd.mul hExpNeg
        have hp2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt1).mul_const
          (Real.exp (-θ))
        simpa using hp1.sub hp2
      have hden : Tendsto (fun N : ℕ ↦ β * Real.exp (θ / (N : ℝ)) - 1) atTop (nhds (β - 1)) := by
        simpa using (hExpPos.const_mul β).sub_const 1
      convert hnum.div hden hβ1 using 1
      simp
    simpa using ((h4a.const_mul (α * (σ ^ 2 / θ))).mul h4b)
  have hTotal := ((hTerm1.add hTerm2).sub hTerm3).add hTerm4
  have hZeroSimp : 0 + σ ^ 2 / (2 * θ) - 0 + 0 = σ ^ 2 / (2 * θ) := by ring
  rw [hZeroSimp] at hTotal
  exact hTotal

/-- Remark 1.2 (item 3a): the first-order Taylor approximation bound is strictly less than the
stationary variance `σ^2 / (2θ)` for every `N ≥ 1`. -/
theorem taylorApproxUpperBound_lt_stationaryVar {θ σ α : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    taylorApproxUpperBound θ σ α N < σ ^ 2 / (2 * θ) := by
  rw [taylorApproxUpperBound_def]
  dsimp only
  set β : ℝ := 1 - α
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  have hden1 : 0 < (N : ℝ) * (1 + β) := by positivity
  have hden2 : 0 < (N : ℝ) * (1 - β) := mul_pos hN_pos (by linarith)
  have hden_lt : (N : ℝ) * (1 - β) < (N : ℝ) * (1 + β) := by nlinarith
  have hfrac_lt : θ / ((N : ℝ) * (1 + β)) < θ / ((N : ℝ) * (1 - β)) :=
    div_lt_div_of_pos_left hθ hden2 hden_lt
  have hratio_lt1 : (1 + θ / ((N : ℝ) * (1 + β))) / (1 + θ / ((N : ℝ) * (1 - β))) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hv_pos : 0 < σ ^ 2 / (2 * θ) := div_pos (sq_pos_of_pos hσ) (by positivity)
  nlinarith

private lemma tendsto_natCast_mul_exp_sub_one (θ : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (Real.exp (θ / (N : ℝ)) - 1)) atTop (nhds θ) := by
  by_cases hθ : θ = 0
  · subst hθ
    simp
  · have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.exp (0 + t) - Real.exp 0))
        (nhdsWithin 0 ({0}ᶜ)) (nhds (Real.exp 0)) :=
      (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [zero_add, Real.exp_zero, smul_eq_mul] at hslope
    have hdiv : Tendsto (fun N : ℕ ↦ θ / (N : ℝ)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_div_natCast_atTop θ) ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero hθ (Nat.cast_ne_zero.mpr (by omega))
    have hcomp := hslope.comp hdiv
    have hmul : Tendsto (fun N : ℕ ↦ θ * ((θ / (N : ℝ))⁻¹ * (Real.exp (θ / (N : ℝ)) - 1)))
        atTop (nhds (θ * 1)) :=
      hcomp.const_mul θ
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

private lemma tendsto_natCast_mul_pow_ge_atTop {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {f : ℕ → ℕ}
    (hf_mono : Monotone f) (hf_unbdd : ∀ b : ℕ, ∃ n : ℕ, b ≤ f n)
    (hf_ge : ∀ᶠ N : ℕ in atTop, N ≤ f N) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * r ^ f N) atTop (nhds 0) := by
  have hcomp := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp
    (tendsto_atTop_atTop_of_monotone hf_mono hf_unbdd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
  · filter_upwards with N
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  · filter_upwards [hf_ge] with N hN
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (pow_nonneg hr0 _)

/-- Remark 1.2 (item 3b): `sharpUpperBound K θ σ α N` approaches `σ^2 / (2θ)` from below as
`N → ∞`, so `sharpUpperBound K θ σ α N < σ^2 / (2θ)` for all sufficiently large `N`. -/
theorem eventually_sharpUpperBound_lt_stationaryVar {θ σ K α : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (_hK : 0 ≤ K) (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᶠ N : ℕ in atTop, sharpUpperBound K θ σ α N < σ ^ 2 / (2 * θ) := by
  set β : ℝ := 1 - α
  obtain ⟨hβ_pos, hβ_lt1, h1β, hβ1, h1β2⟩ :
      0 < β ∧ β < 1 ∧ 1 - β ≠ 0 ∧ β - 1 ≠ 0 ∧ 1 - β ^ 2 ≠ 0 := beta_unit_props hα0 hα1
  have hExpPos : Tendsto (fun N : ℕ ↦ Real.exp (θ / (N : ℝ))) atTop (nhds 1) :=
    tendsto_exp_div_natCast_atTop θ
  have hExpNeg : Tendsto (fun N : ℕ ↦ Real.exp (-(θ / (N : ℝ)))) atTop (nhds 1) := by
    simpa [neg_div] using tendsto_exp_div_natCast_atTop (-θ)
  have hPowSub1 : Tendsto (fun N : ℕ ↦ β ^ (2 * (N - 1))) atTop (nhds 0) :=
    tendsto_pow_monotone_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega) (fun b ↦ ⟨b + 1, by omega⟩)
  have hPow2N : Tendsto (fun N : ℕ ↦ β ^ (2 * N)) atTop (nhds 0) :=
    tendsto_pow_monotone_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hPowN1 : Tendsto (fun N : ℕ ↦ β ^ (N + 1)) atTop (nhds 0) :=
    tendsto_pow_monotone_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hN_pow1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * β ^ (2 * (N - 1))) atTop (nhds 0) :=
    tendsto_natCast_mul_pow_ge_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega)
      (fun b ↦ ⟨b + 1, by omega⟩) (by filter_upwards [eventually_ge_atTop 2] with N hN; omega)
  have hN_pow2 := tendsto_self_mul_const_pow_of_lt_one hβ_pos.le hβ_lt1
  have hN_pow3 : Tendsto (fun N : ℕ ↦ (N : ℝ) * β ^ (2 * N - 1)) atTop (nhds 0) :=
    tendsto_natCast_mul_pow_ge_atTop hβ_pos.le hβ_lt1 (fun _ _ h ↦ by omega)
      (fun b ↦ ⟨b + 1, by omega⟩) (by filter_upwards [eventually_ge_atTop 1] with N hN; omega)
  have hTerm1 :
      Tendsto (fun N : ℕ ↦ (N : ℝ) * (β ^ (2 * (N - 1)) * (σ ^ 2 / (2 * θ)))) atTop (nhds 0) := by
    have h := hN_pow1.mul_const (σ ^ 2 / (2 * θ))
    simpa [mul_assoc] using h
  have hTerm3 :
      Tendsto (fun N : ℕ ↦
        (N : ℝ) * ((2 / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) *
          ((β ^ (2 * N) - β ^ (N + 1)) / (β - 1))))
        atTop (nhds 0) := by
    have hquot : Tendsto (fun N : ℕ ↦ (β ^ (2 * N) - β ^ (N + 1)) / (β - 1)) atTop (nhds 0) := by
      simpa using (hPow2N.sub hPowN1).div_const (β - 1)
    have hKN : Tendsto (fun N : ℕ ↦ (2 / (1 - β)) * (K ^ 2 / (N : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_div_natCast_atTop (K ^ 2)).const_mul (2 / (1 - β))
    have h0 : (0 : ℝ) * 0 = 0 := zero_mul 0
    rw [← h0]
    refine (hKN.mul hquot).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hTerm4 :
      Tendsto (fun N : ℕ ↦
        (N : ℝ) * (α * (σ ^ 2 / θ) * ((Real.exp (θ / N) - 1) / (1 - β * Real.exp (-(θ / N)))) *
          ((β ^ (2 * N - 1) * Real.exp (-(θ / N)) - β ^ N * Real.exp (-θ)) /
            (β * Real.exp (θ / N) - 1))))
        atTop (nhds 0) := by
    have h4a :
        Tendsto (fun N : ℕ ↦ (Real.exp (θ / (N : ℝ)) - 1) / (1 - β * Real.exp (-(θ / (N : ℝ)))))
          atTop (nhds 0) := by
      have hnum : Tendsto (fun N : ℕ ↦ Real.exp (θ / (N : ℝ)) - 1) atTop (nhds 0) := by
        simpa using hExpPos.sub_const 1
      have hden :
          Tendsto (fun N : ℕ ↦ 1 - β * Real.exp (-(θ / (N : ℝ)))) atTop (nhds (1 - β)) := by
        simpa using tendsto_const_nhds.sub (hExpNeg.const_mul β)
      convert hnum.div hden h1β using 1
      simp
    have h4b :
        Tendsto (fun N : ℕ ↦
          ((N : ℝ) * β ^ (2 * N - 1) * Real.exp (-(θ / (N : ℝ))) -
            (N : ℝ) * β ^ N * Real.exp (-θ)) /
            (β * Real.exp (θ / (N : ℝ)) - 1))
          atTop (nhds 0) := by
      have hnum :
          Tendsto (fun N : ℕ ↦
            (N : ℝ) * β ^ (2 * N - 1) * Real.exp (-(θ / (N : ℝ))) -
              (N : ℝ) * β ^ N * Real.exp (-θ))
            atTop (nhds 0) := by
        have hp1 := hN_pow3.mul hExpNeg
        have hp2 := hN_pow2.mul_const (Real.exp (-θ))
        simpa using hp1.sub hp2
      have hden : Tendsto (fun N : ℕ ↦ β * Real.exp (θ / (N : ℝ)) - 1) atTop (nhds (β - 1)) := by
        simpa using (hExpPos.const_mul β).sub_const 1
      convert hnum.div hden hβ1 using 1
      simp
    have h0 : α * (σ ^ 2 / θ) * 0 * 0 = 0 := by ring
    rw [← h0]
    refine ((h4a.const_mul (α * (σ ^ 2 / θ))).mul h4b).congr' ?_
    filter_upwards with N
    ring
  set L : ℝ := -(σ ^ 2 * β) / (1 - β ^ 2)
  have hTerm2Sub :
      Tendsto (fun N : ℕ ↦
        (N : ℝ) * ((β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ) ^ 2) +
          α ^ 2 * (σ ^ 2 / (2 * θ)) * ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β))) *
          ((1 - β ^ (2 * (N - 1))) / (1 - β ^ 2)) - σ ^ 2 / (2 * θ)))
        atTop (nhds L) := by
    have hPartK :
        Tendsto (fun N : ℕ ↦
          β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ)) *
            ((1 - β ^ (2 * (N - 1))) / (1 - β ^ 2)))
          atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ β ^ 2 * ((1 + β) / (1 - β)) * (K ^ 2 / (N : ℝ)))
          atTop (nhds 0) := by
        simpa using (tendsto_div_natCast_atTop (K ^ 2)).const_mul (β ^ 2 * ((1 + β) / (1 - β)))
      have h2 :
          Tendsto (fun N : ℕ ↦ (1 - β ^ (2 * (N - 1))) / (1 - β ^ 2))
            atTop (nhds (1 / (1 - β ^ 2))) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hPowSub1).div_const (1 - β ^ 2)
      simpa using h1.mul h2
    have hPartPow :
        Tendsto (fun N : ℕ ↦
          -(α ^ 2 * (σ ^ 2 / (2 * θ)) *
            ((Real.exp (θ / N) + β) / (Real.exp (θ / N) - β)) *
            ((N : ℝ) * β ^ (2 * (N - 1))) / (1 - β ^ 2)))
          atTop (nhds 0) := by
      have hRatio1 :
          Tendsto (fun N : ℕ ↦ (Real.exp (θ / (N : ℝ)) + β) / (Real.exp (θ / (N : ℝ)) - β))
            atTop (nhds ((1 + β) / (1 - β))) :=
        (hExpPos.add_const β).div (hExpPos.sub_const β) h1β
      have hnum := (hRatio1.const_mul (α ^ 2 * (σ ^ 2 / (2 * θ)))).mul hN_pow1
      simpa using (hnum.div_const (1 - β ^ 2)).neg
    have hPartMain :
        Tendsto (fun N : ℕ ↦
          (σ ^ 2 / (2 * θ)) *
            ((-2 * β * ((N : ℝ) * (Real.exp (θ / (N : ℝ)) - 1))) /
              ((1 + β) * (Real.exp (θ / (N : ℝ)) - β))))
          atTop (nhds L) := by
      have h1pb : 1 + β ≠ 0 := by linarith
      have hden :
          Tendsto (fun N : ℕ ↦ (1 + β) * (Real.exp (θ / (N : ℝ)) - β))
            atTop (nhds ((1 + β) * (1 - β))) :=
        (hExpPos.sub_const β).const_mul (1 + β)
      have hnum :
          Tendsto (fun N : ℕ ↦ -2 * β * ((N : ℝ) * (Real.exp (θ / (N : ℝ)) - 1)))
            atTop (nhds (-2 * β * θ)) :=
        (tendsto_natCast_mul_exp_sub_one θ).const_mul (-2 * β)
      have hquot := (hnum.div hden (mul_ne_zero h1pb h1β)).const_mul (σ ^ 2 / (2 * θ))
      have hlim : (σ ^ 2 / (2 * θ)) * ((-2 * β * θ) / ((1 + β) * (1 - β))) = L := by
        have hθ_ne : θ ≠ 0 := hθ.ne'
        dsimp only [L]
        field_simp
        ring
      convert hquot using 1
      rw [hlim]
    have h0L : 0 + 0 + L = L := by ring
    rw [← h0L]
    refine ((hPartK.add hPartPow).add hPartMain).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have h1pb : 1 + β ≠ 0 := by linarith
    have heb : Real.exp (θ / (N : ℝ)) - β ≠ 0 := by
      have he_gt1 : 1 < Real.exp (θ / (N : ℝ)) :=
        Real.one_lt_exp_iff.mpr (div_pos hθ (Nat.cast_pos.mpr (by omega)))
      linarith
    have hα_eq : α = 1 - β := by dsimp only [β]; ring
    rw [hα_eq]
    field_simp
    ring
  have hFull :
      Tendsto (fun N : ℕ ↦ (N : ℝ) * (sharpUpperBound K θ σ α N - σ ^ 2 / (2 * θ)))
        atTop (nhds L) := by
    have hsum := ((hTerm1.add hTerm2Sub).sub hTerm3).add hTerm4
    have hlim : 0 + L - 0 + 0 = L := by ring
    rw [hlim] at hsum
    refine hsum.congr' ?_
    filter_upwards with N
    rw [sharpUpperBound_def]
    dsimp only [β]
    ring
  have hL_neg : L < 0 := by
    dsimp only [L]
    apply div_neg_of_neg_of_pos
    · have : 0 < σ ^ 2 * β := mul_pos (sq_pos_of_pos hσ) hβ_pos
      linarith
    · nlinarith
  have hev_neg :
      ∀ᶠ N : ℕ in atTop, (N : ℝ) * (sharpUpperBound K θ σ α N - σ ^ 2 / (2 * θ)) < 0 :=
    hFull.eventually (gt_mem_nhds hL_neg)
  filter_upwards [hev_neg, eventually_gt_atTop 0] with N hN_neg hN_pos
  have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsub_neg : sharpUpperBound K θ σ α N - σ ^ 2 / (2 * θ) < 0 := by nlinarith
  linarith

end

end Papers.arxiv_2405_10795
