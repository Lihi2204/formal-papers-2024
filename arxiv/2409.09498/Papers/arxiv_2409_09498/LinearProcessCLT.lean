module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2409_09498.CausalLinearProcess
public import Papers.arxiv_2409_09498.RenewalWeightNegligibility
public import Papers.arxiv_2409_09498.SpectralPositivity
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.HasLaw

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.WeakConvergence.MultivariateCdf
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Conditional Lindeberg Central Limit Theorem for Renewal-Sampled Linear Processes

This module formalizes Proposition 2 (`\label{propo_clt}`, `\label{conditional1}`) of Ould-Haye and
Philippe, *Asymptotics for irregularly observed long memory processes* (`arXiv:2409.09498`),
building on `Papers.arxiv-2409.09498.CausalLinearProcess`,
`Papers.arxiv-2409.09498.SpectralPositivity`, and
`Papers.arxiv-2409.09498.RenewalWeightNegligibility`:

1. **Deterministic renewal-weight decomposition** (`detRenewalWeight`, `detRenewalWeightSqSum`):
   * Expresses `detRenewalSum a n (t, e)` as the $L^2$ limit of finite weighted sums of
     standardized innovations along the reversed index map $m \mapsto T_n(t) - m$ and verifies
     Parseval's identity $\sum_{m = 0}^\infty d_{n, T_n(t) - m}(t)^2 = d_n^2(t)$.
2. **Proposition 2** (`ae_tendsto_condCharFun_sampledNormalizedSum`,
   `ae_tendsto_condCdf_sampledNormalizedSum`, `tendstoInMeasure_condCdf_sampledNormalizedSum`,
   `tendstoInDistribution_sampledNormalizedSum`):
   * Conditional Lindeberg–Feller CLT given $T$ (using only $L^2$ innovations), conditional
     characteristic function and conditional CDF convergence almost surely and in probability,
     unconditional convergence $S'_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$, and a
     reusable joint convergence helper `tendstoInDistribution_prod_of_renewalSigma_measurable`.
3. **Witness** (`longMemoryRademacherRenewalWitness`): concrete non-Gaussian Rademacher +
   long-memory renewal witness verifying joint satisfiability of all assumptions.

## Main declarations

* `Papers.«arxiv-2409.09498».ae_tendsto_condCharFun_sampledNormalizedSum`,
  `Papers.«arxiv-2409.09498».ae_tendsto_condCdf_sampledNormalizedSum`,
  `Papers.«arxiv-2409.09498».tendstoInMeasure_condCdf_sampledNormalizedSum`,
  `Papers.«arxiv-2409.09498».tendstoInDistribution_sampledNormalizedSum`,
  `Papers.«arxiv-2409.09498».tendstoInDistribution_prod_of_renewalSigma_measurable`
* `Papers.«arxiv-2409.09498».longMemoryRademacherRenewalWitness`

## Source correspondence

Corresponds to `subsampling.tex` (up to `\end{document}`):

* Proposition 2 (`\label{propo_clt}`, `\label{conditional1}`):
  `ae_tendsto_condCharFun_sampledNormalizedSum`, `ae_tendsto_condCdf_sampledNormalizedSum`,
  `tendstoInMeasure_condCdf_sampledNormalizedSum`,
  `tendstoInDistribution_sampledNormalizedSum`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

section Proposition2

/-- Deterministic conditional filter weight $d_{n, j}(t) = \sum_{k = 1}^n a_{T_k(t) - j}$ for a
fixed interarrival trajectory $t : \mathbb{N} \to \mathbb{N}$. -/
def detRenewalWeight (a : ℕ → ℝ) (t : ℕ → ℕ) (n : ℕ) (j : ℤ) : ℝ :=
  ∑ k ∈ Finset.range n, coeffAt a ((∑ r ∈ Finset.range (k + 1), t r : ℕ) - j)

/-- Deterministic sum of squared weights $d_n^2(t) = \sum_{j \in \mathbb{Z}} d_{n, j}(t)^2$. -/
noncomputable def detRenewalWeightSqSum (a : ℕ → ℝ) (t : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' j : ℤ, (detRenewalWeight a t n j) ^ 2

private lemma measurable_detRenewalWeightSqSum (a : ℕ → ℝ) (n : ℕ) :
    Measurable (fun t : ℕ → ℕ ↦ detRenewalWeightSqSum a t n) := by
  let g : (Fin n → ℕ) → ℝ := fun s ↦
    detRenewalWeightSqSum a (fun r ↦ if h : r < n then s ⟨r, h⟩ else 0) n
  have heq : (fun t : ℕ → ℕ ↦ detRenewalWeightSqSum a t n) =
      g ∘ (fun (t : ℕ → ℕ) (i : Fin n) ↦ t i) := by
    ext t; dsimp only [g, Function.comp_def, detRenewalWeightSqSum, detRenewalWeight]
    congr 1; funext j; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    refine congrArg (fun m : ℕ ↦ coeffAt a ((m : ℤ) - j)) (Finset.sum_congr rfl fun r hr ↦ ?_)
    rw [Finset.mem_range] at hr
    split_ifs <;> [rfl; omega]
  rw [heq]
  exact (Measurable.of_discrete (f := g)).comp
    (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply (i : ℕ))

private lemma detRenewalWeight_eq_zero_of_gt (a : ℕ → ℝ) (t : ℕ → ℕ) (n : ℕ) {j : ℤ}
    (hj : ((∑ r ∈ Finset.range n, t r : ℕ) : ℤ) < j) :
    detRenewalWeight a t n j = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : ∑ r ∈ Finset.range (k + 1), t r ≤ ∑ r ∈ Finset.range n, t r :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  exact coeffAt_of_neg a (by omega)

private lemma tsum_detRenewalWeight_sq_rev (a : ℕ → ℝ) (t : ℕ → ℕ) (n : ℕ) :
    ∑' m : ℕ, (detRenewalWeight a t n (((∑ r ∈ Finset.range n, t r : ℕ) : ℤ) - m)) ^ 2 =
      detRenewalWeightSqSum a t n := by
  let M : ℕ := ∑ r ∈ Finset.range n, t r
  let ι : ℕ → ℤ := fun m ↦ (M : ℤ) - m
  have hinj : Function.Injective ι := fun _ _ h ↦ Int.ofNat.inj (sub_right_injective h)
  refine hinj.tsum_eq (f := fun j : ℤ ↦ (detRenewalWeight a t n j) ^ 2) fun j hj ↦ ?_
  simp only [Function.mem_support, ne_eq] at hj
  have hj_le : j ≤ (M : ℤ) := by
    by_contra hgt
    exact hj (by simp [detRenewalWeight_eq_zero_of_gt a t n (lt_of_not_ge hgt)])
  exact ⟨((M : ℤ) - j).toNat, by dsimp only [ι]; omega⟩

private lemma detRenewalWeight_finsetSum_eq_partialSum (a : ℕ → ℝ) (t : ℕ → ℕ) (e : ℤ → ℝ)
    {n N : ℕ} (hN : ∑ r ∈ Finset.range n, t r ≤ N) :
    ∑ m ∈ Finset.range N,
      detRenewalWeight a t n (((∑ r ∈ Finset.range n, t r : ℕ) : ℤ) - m) *
        e (((∑ r ∈ Finset.range n, t r : ℕ) : ℤ) - m) =
    ∑ k ∈ Finset.range n,
      linearPartialSum a (fun j (y : ℤ → ℝ) ↦ y j) ((∑ r ∈ Finset.range (k + 1), t r : ℕ) : ℤ)
        (N - (∑ r ∈ Finset.range n, t r - ∑ r ∈ Finset.range (k + 1), t r)) e := by
  let M : ℕ := ∑ r ∈ Finset.range n, t r
  simp_rw [detRenewalWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  let sk : ℕ := ∑ r ∈ Finset.range (k + 1), t r
  have hsk_le : sk ≤ M := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  let δ : ℕ := M - sk
  have hsplit : ∑ m ∈ Finset.range N,
      coeffAt a ((sk : ℤ) - ((M : ℤ) - m)) * e (((M : ℤ) - m)) =
      ∑ m ∈ Finset.Ico δ N, coeffAt a ((sk : ℤ) - ((M : ℤ) - m)) * e (((M : ℤ) - m)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_trans (Nat.sub_le M sk) hN),
      Finset.sum_eq_zero (fun m hm ↦ by
        rw [Finset.mem_range] at hm
        simp [coeffAt_of_neg a (by omega : (sk : ℤ) - ((M : ℤ) - m) < 0)]),
      zero_add]
  rw [hsplit, linearPartialSum_apply]
  refine Finset.sum_bij (fun m _ ↦ m - δ)
    (fun m hm ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Ico] at hm₁ hm₂; omega)
    (fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact ⟨i + δ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have h1 : (sk : ℤ) - ((M : ℤ) - m) = ((m - δ : ℕ) : ℤ) := by omega
      have h2 : (M : ℤ) - m = (sk : ℤ) - ((m - δ : ℕ) : ℤ) := by omega
      rw [h1, h2, coeffAt_natCast]

private lemma tendsto_eLpNorm_detRenewalWeight_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) {ε : ℤ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℕ → ℕ) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun e : ℤ → ℝ ↦
      (∑ m ∈ Finset.range N,
        detRenewalWeight a t n (((∑ r ∈ Finset.range n, t r : ℕ) : ℤ) - m) *
          e (((∑ r ∈ Finset.range n, t r : ℕ) : ℤ) - m)) -
      detRenewalSum a n (t, e)) 2 (P.map fun ω i ↦ ε i ω)) atTop (𝓝 0) := by
  let μY := P.map fun ω (i : ℤ) ↦ ε i ω
  have : IsProbabilityMeasure μY := isProb_map_pi (measurable_pi_iff.mpr hε_meas)
  let M : ℕ := ∑ r ∈ Finset.range n, t r
  let sk : ℕ → ℕ := fun k ↦ ∑ r ∈ Finset.range (k + 1), t r
  have hterm_lim : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ eLpNorm
      (linearPartialSum a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ) (N - (M - sk k)) -
        linearProcess a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ)) 2 μY) atTop (𝓝 0) := fun k ↦
    (tendsto_eLpNorm_linearPartialSum ha (pi_innov_iIndepFun hε_indep hε_meas)
      (pi_innov_identDistrib hε_indep hε_ident hε_meas) (pi_innov_memLp_zero hε_meas hε_mem)
      (pi_innov_integral_zero hε_meas hε_mean) (sk k : ℤ)).comp
        (tendsto_sub_atTop_nat (M - sk k))
  have hsum_lim : ∀ K : ℕ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range K, eLpNorm
      (linearPartialSum a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ) (N - (M - sk k)) -
        linearProcess a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ)) 2 μY) atTop (𝓝 0) := by
    intro K
    induction K with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add (hterm_lim m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum_lim n)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop M] with N hN
  have hdiff_eq : (fun e : ℤ → ℝ ↦
      (∑ m ∈ Finset.range N, detRenewalWeight a t n ((M : ℤ) - m) * e ((M : ℤ) - m)) -
        detRenewalSum a n (t, e)) =
      ∑ k ∈ Finset.range n,
        (linearPartialSum a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ) (N - (M - sk k)) -
          linearProcess a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ)) := by
    ext e
    simp only [Pi.sub_apply, Finset.sum_apply]
    dsimp only [sk]
    rw [Finset.sum_sub_distrib,
      show detRenewalSum a n (t, e) = ∑ k ∈ Finset.range n, linearProcess a
        (fun j (y : ℤ → ℝ) ↦ y j) ((∑ r ∈ Finset.range (k + 1), t r : ℕ) : ℤ) e from rfl]
    exact congrArg (· - ∑ k ∈ Finset.range n,
      linearProcess a (fun j (y : ℤ → ℝ) ↦ y j) ((∑ r ∈ Finset.range (k + 1), t r : ℕ) : ℤ) e)
      (detRenewalWeight_finsetSum_eq_partialSum a t e hN)
  rw [hdiff_eq]
  clear hdiff_eq hterm_lim hsum_lim hN
  have htri : ∀ K : ℕ, eLpNorm (∑ k ∈ Finset.range K,
      (linearPartialSum a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ) (N - (M - sk k)) -
        linearProcess a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ))) 2 μY ≤
      ∑ k ∈ Finset.range K, eLpNorm
        (linearPartialSum a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ) (N - (M - sk k)) -
          linearProcess a (fun j (y : ℤ → ℝ) ↦ y j) (sk k : ℤ)) 2 μY := by
    intro K
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add ih le_rfl)
  exact htri n

private lemma detRenewalNormalized_tendsto_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) {ε : ℤ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {t : ℕ → ℕ}
    (hv_pos : ∀ᶠ n in atTop, 0 < detRenewalWeightSqSum a t n)
    (hmax : Tendsto (fun n : ℕ ↦ ⨆ j : ℤ,
      (detRenewalWeight a t n j) ^ 2 / detRenewalWeightSqSum a t n) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun ((P.map fun ω i ↦ ε i ω).map fun e : ℤ → ℝ ↦
      (√(σSq * detRenewalWeightSqSum a t n))⁻¹ * detRenewalSum a n (t, e)) u) atTop
      (𝓝 (Complex.exp (-u ^ 2 / 2))) := by
  let μY := P.map fun ω (i : ℤ) ↦ ε i ω
  have : IsProbabilityMeasure μY := isProb_map_pi (measurable_pi_iff.mpr hε_meas)
  let ν₀ : Measure ℝ := (P.map (ε 0)).map (fun x : ℝ ↦ x / √σSq)
  have hdiv_meas : Measurable (fun x : ℝ ↦ x / √σSq) := measurable_id.div_const _
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    dsimp only [ν₀]
    rw [Measure.map_apply hdiv_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.map_apply (hε_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let μ₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν₀)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun m y ↦ y m
  have hX0_mem : MemLp (X 0) 2 μ₀ := by
    have hmap0 : μ₀.map (X 0) = ν₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) 0
    have hdiv_mem : MemLp (fun ω ↦ ε 0 ω / √σSq) 2 P := by
      have heq : (fun ω ↦ ε 0 ω / √σSq) = (√σSq)⁻¹ • ε 0 := by ext ω; simp [div_eq_inv_mul]
      rw [heq]; exact hε_mem.const_smul (√σSq)⁻¹
    have h1 : MemLp (id : ℝ → ℝ) 2 ν₀ := by
      dsimp only [ν₀]
      rw [Measure.map_map hdiv_meas (hε_meas 0)]
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        (hdiv_meas.comp (hε_meas 0)).aemeasurable).mpr hdiv_mem
    rw [← hmap0] at h1
    exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).mp h1
  have hX_ident : ∀ m : ℕ, IdentDistrib (X m) (X 0) μ₀ μ₀ := fun m ↦
    Measure.identDistrib_eval_infinitePi ν₀ m 0
  have hX_indep : iIndepFun X μ₀ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν₀)
  have hX_mean : ∀ m : ℕ, ∫ y, X m y ∂μ₀ = 0 := fun m ↦ by
    have hmap : μ₀.map (X m) = ν₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) m
    have h1 := integral_map (μ := μ₀) (φ := X m) (f := id)
      (measurable_pi_apply m).aemeasurable aestronglyMeasurable_id
    rw [hmap] at h1
    change ∫ y, id (X m y) ∂μ₀ = 0
    rw [← h1]
    dsimp only [ν₀]
    have h2 := integral_map (μ := P.map (ε 0)) (φ := fun x : ℝ ↦ x / √σSq) (f := id)
      hdiv_meas.aemeasurable aestronglyMeasurable_id
    rw [h2]
    have h3 := integral_map (μ := P) (φ := ε 0) (f := fun x : ℝ ↦ x / √σSq)
      (hε_meas 0).aemeasurable hdiv_meas.aestronglyMeasurable
    simpa [integral_div, hε_mean] using h3
  have hX_sq : ∀ m : ℕ, ∫ y, X m y ^ 2 ∂μ₀ = 1 := fun m ↦ by
    have hmap : μ₀.map (X m) = ν₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) m
    have h1 := integral_map (μ := μ₀) (φ := X m) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_pi_apply m).aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [hmap] at h1
    rw [← h1]
    dsimp only [ν₀]
    have h2 := integral_map (μ := P.map (ε 0)) (φ := fun x : ℝ ↦ x / √σSq)
      (f := fun y : ℝ ↦ y ^ 2) hdiv_meas.aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [h2]
    have hvar_eq : ∫ x, x ^ 2 ∂(P.map (ε 0)) = σSq := by
      have h3 := integral_map (μ := P) (φ := ε 0) (f := fun x : ℝ ↦ x ^ 2)
        (hε_meas 0).aemeasurable (continuous_pow 2).aestronglyMeasurable
      rw [h3]
      have hv := variance_eq_sub hε_mem
      rw [hε_var, hε_mean, zero_pow two_ne_zero, sub_zero] at hv
      exact hv.symm
    simp_rw [div_pow, Real.sq_sqrt hσ.le, div_eq_mul_inv, integral_mul_const, hvar_eq,
      mul_inv_cancel₀ hσ.ne']
  let M : ℕ → ℕ := fun n ↦ ∑ r ∈ Finset.range n, t r
  let c : ℕ → ℕ → ℝ := fun n m ↦
    detRenewalWeight a t n ((M n : ℤ) - m) / √(detRenewalWeightSqSum a t n)
  have hc_tsum : ∀ᶠ n in atTop, ∑' m : ℕ, (c n m) ^ 2 = 1 :=
    hv_pos.mono fun n hn ↦ by
      have hterm : ∀ m : ℕ, (c n m) ^ 2 =
          (detRenewalWeight a t n ((M n : ℤ) - m)) ^ 2 * (detRenewalWeightSqSum a t n)⁻¹ :=
        fun m ↦ by dsimp only [c]; rw [div_pow, Real.sq_sqrt hn.le, div_eq_mul_inv]
      rw [tsum_congr hterm, tsum_mul_right]
      dsimp only [M]
      rw [tsum_detRenewalWeight_sq_rev a t n, mul_inv_cancel₀ hn.ne']
  have hpush_eq : ∀ (n N : ℕ),
      μY.map (fun e : ℤ → ℝ ↦ ∑ m ∈ Finset.range N,
        c n m * (e ((M n : ℤ) - m) / √σSq)) =
      μ₀.map (fun y : ℕ → ℝ ↦ ∑ m ∈ Finset.range N, c n m * X m y) := fun n N ↦ by
    let Φ : (ℤ → ℝ) → (ℕ → ℝ) := fun e m ↦ e ((M n : ℤ) - m) / √σSq
    have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun m ↦
      (measurable_pi_apply ((M n : ℤ) - m)).div_const _
    have hΦ_map : μY.map Φ = μ₀ := by
      have hinj : Function.Injective (fun m : ℕ ↦ (M n : ℤ) - m) := fun _ _ h ↦
        Int.ofNat.inj (sub_right_injective h)
      have h_ind : iIndepFun (fun (m : ℕ) (e : ℤ → ℝ) ↦ e ((M n : ℤ) - m) / √σSq) μY :=
        ((pi_innov_iIndepFun hε_indep hε_meas).precomp hinj).comp
          (fun _ x ↦ x / √σSq) (fun _ ↦ hdiv_meas)
      have h_law : ∀ m : ℕ,
          μY.map (fun e : ℤ → ℝ ↦ e ((M n : ℤ) - m) / √σSq) = ν₀ := fun m ↦ by
        have hid := pi_innov_identDistrib hε_indep hε_ident hε_meas ((M n : ℤ) - m)
        have h0 : μY.map (fun e : ℤ → ℝ ↦ e 0) = P.map (ε 0) :=
          Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.mpr hε_meas)
        have hcomp_eq := Measure.map_map (μ := μY) (g := fun x : ℝ ↦ x / √σSq)
          (f := fun e : ℤ → ℝ ↦ e ((M n : ℤ) - m)) hdiv_meas
          (measurable_pi_apply _)
        dsimp only [Function.comp_def] at hcomp_eq
        rw [← hcomp_eq, hid.map_eq, h0]
      have h1 := h_ind.map_fun_eq_infinitePi_map fun (m : ℕ) ↦ (measurable_pi_apply _).div_const _
      change μY.map Φ = Measure.infinitePi fun (m : ℕ) ↦
        μY.map (fun e : ℤ → ℝ ↦ e ((M n : ℤ) - m) / √σSq) at h1
      rw [h1]; dsimp only [μ₀]; congr 1; funext m; exact h_law m
    have hs_meas : Measurable (fun y : ℕ → ℝ ↦ ∑ m ∈ Finset.range N, c n m * X m y) :=
      Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)
    rw [← hΦ_map, Measure.map_map hs_meas hΦ_meas]; rfl
  have hsumm_c : ∀ n : ℕ, Summable (fun m : ℕ ↦ (c n m) ^ 2) := fun n ↦ by
    have h1 : Summable (fun j : ℤ ↦ (detRenewalWeight a t n j) ^ 2) :=
      summable_detWeight_sq ha (fun k ↦ (∑ r ∈ Finset.range (k + 1), t r : ℕ)) n
    have hinj : Function.Injective (fun m : ℕ ↦ (M n : ℤ) - m) := fun _ _ h ↦
      Int.ofNat.inj (sub_right_injective h)
    have h2 : Summable (fun m : ℕ ↦ (detRenewalWeight a t n ((M n : ℤ) - m)) ^ 2) :=
      (hinj.summable_iff fun j hj ↦ by
        have hgt : ((∑ r ∈ Finset.range n, t r : ℕ) : ℤ) < j := by
          by_contra hle
          exact hj ⟨((M n : ℤ) - j).toNat, by dsimp only [M] at hle ⊢; omega⟩
        rw [detRenewalWeight_eq_zero_of_gt a t n hgt, zero_pow two_ne_zero]).mpr h1
    have hsq_nn : 0 ≤ detRenewalWeightSqSum a t n := tsum_nonneg fun _ ↦ sq_nonneg _
    exact (h2.div_const (detRenewalWeightSqSum a t n)).congr fun m ↦ by
      dsimp only [c]; rw [div_pow, Real.sq_sqrt hsq_nn]
  have hex_N : ∀ n : ℕ, ∃ N : ℕ,
      (0 < detRenewalWeightSqSum a t n →
        1 - 1 / ((n : ℝ) + 1) ≤ ∑ m ∈ Finset.range N, (c n m) ^ 2) ∧
      ‖charFun (μY.map fun e : ℤ → ℝ ↦ (√(σSq * detRenewalWeightSqSum a t n))⁻¹ *
          detRenewalSum a n (t, e)) u -
        charFun (μ₀.map fun y : ℕ → ℝ ↦ ∑ m ∈ Finset.range N, c n m * X m y) u‖ ≤
          1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlim_sum : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, (c n m) ^ 2) atTop
        (𝓝 (∑' m : ℕ, (c n m) ^ 2)) := (hsumm_c n).hasSum.tendsto_sum_nat
    have hlim_cf : Tendsto (fun N ↦ charFun (μY.map fun e : ℤ → ℝ ↦
        ∑ m ∈ Finset.range N, c n m * (e ((M n : ℤ) - m) / √σSq)) u) atTop
        (𝓝 (charFun (μY.map fun e : ℤ → ℝ ↦ (√(σSq * detRenewalWeightSqSum a t n))⁻¹ *
          detRenewalSum a n (t, e)) u)) := by
      have h_lp := tendsto_eLpNorm_detRenewalWeight_sum ha hε_indep hε_ident hε_meas hε_mem
        hε_mean t n
      have h_inm_raw := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) h_lp
      let scale : ℝ := (√(σSq * detRenewalWeightSqSum a t n))⁻¹
      let f_seq : ℕ → (ℤ → ℝ) → ℝ := fun N e ↦
        scale * ∑ m ∈ Finset.range N, detRenewalWeight a t n ((M n : ℤ) - m) * e ((M n : ℤ) - m)
      let f_lim : (ℤ → ℝ) → ℝ := fun e ↦ scale * detRenewalSum a n (t, e)
      have hf_seq_meas : ∀ N, Measurable (f_seq N) := fun N ↦
        measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
          measurable_const.mul (measurable_pi_apply _))
      have hf_lim_meas : Measurable f_lim :=
        measurable_const.mul ((measurable_detRenewalSum a n).comp
          (measurable_const.prodMk measurable_id))
      have h_inm : TendstoInMeasure μY f_seq atTop f_lim := by
        rw [tendstoInMeasure_iff_norm]
        intro ε' hε'
        by_cases hsc : scale = 0
        · refine tendsto_const_nhds.congr fun N ↦ ?_
          have hempty : {e : ℤ → ℝ | ε' ≤ ‖f_seq N e - f_lim e‖} = ∅ := by
            ext e; simp [f_seq, f_lim, hsc, hε'.not_ge]
          rw [hempty, measure_empty]
        · have habs : 0 < |scale| := abs_pos.mpr hsc
          have h1 := (tendstoInMeasure_iff_norm.mp h_inm_raw) (ε' / |scale|) (div_pos hε' habs)
          refine h1.congr fun N ↦ ?_
          congr 1; ext e
          simp only [Set.mem_ofPred_eq, f_seq, f_lim, M, ← mul_sub, Real.norm_eq_abs,
            abs_mul, div_le_iff₀ habs, mul_comm |scale|]
      have h_dist := h_inm.tendstoInDistribution (fun N ↦ (hf_seq_meas N).aemeasurable)
      have h_cf := ((ProbabilityMeasure.tendsto_iff_tendsto_charFun).mp h_dist.tendsto) u
      refine h_cf.congr fun N ↦ ?_
      change charFun (μY.map (f_seq N)) u = _
      congr 2; ext e; dsimp only [f_seq, c, scale]
      rw [Real.sqrt_mul hσ.le, mul_inv, mul_comm (√σSq)⁻¹, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hev1 : ∀ᶠ N in atTop,
        (∑' m : ℕ, (c n m) ^ 2) - 1 / ((n : ℝ) + 1) ≤ ∑ m ∈ Finset.range N, (c n m) ^ 2 :=
      (tendsto_order.mp hlim_sum).1 _ (sub_lt_self _ (by positivity)) |>.mono fun _ h ↦ h.le
    have hev2 : ∀ᶠ N in atTop,
        ‖charFun (μY.map fun e : ℤ → ℝ ↦ (√(σSq * detRenewalWeightSqSum a t n))⁻¹ *
            detRenewalSum a n (t, e)) u -
          charFun (μ₀.map fun y : ℕ → ℝ ↦ ∑ m ∈ Finset.range N, c n m * X m y) u‖ ≤
            1 / ((n : ℝ) + 1) := by
      filter_upwards [(Metric.tendsto_nhds.mp hlim_cf) (1 / ((n : ℝ) + 1)) (by positivity)]
        with N hN
      rw [hpush_eq n N, dist_comm, dist_eq_norm] at hN; exact hN.le
    obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
    refine ⟨N, fun hv0 ↦ ?_, hN2⟩
    have hterm : ∀ m : ℕ, (c n m) ^ 2 =
        (detRenewalWeight a t n ((M n : ℤ) - m)) ^ 2 * (detRenewalWeightSqSum a t n)⁻¹ :=
      fun m ↦ by dsimp only [c]; rw [div_pow, Real.sq_sqrt hv0.le, div_eq_mul_inv]
    have hts : ∑' m : ℕ, (c n m) ^ 2 = 1 := by
      rw [tsum_congr hterm, tsum_mul_right]
      dsimp only [M]
      rw [tsum_detRenewalWeight_sq_rev a t n, mul_inv_cancel₀ hv0.ne']
    rwa [hts] at hN1
  choose N hN_lb hN_cf using hex_N
  have hN_sq_lim : Tendsto (fun n ↦ ∑ m ∈ Finset.range (N n), (c n m) ^ 2) atTop (𝓝 1) := by
    have hlow_lim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      (hv_pos.mono fun n hn ↦ hN_lb n hn)
      (hc_tsum.mono fun n hts ↦ hts ▸ (hsumm_c n).sum_le_tsum (Finset.range (N n))
        (fun _ _ ↦ sq_nonneg _))
  have hc_max : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ m < N n, |c n m| ≤ δ := by
    intro δ hδ
    have hbnd : BddAbove (Set.range fun j : ℤ ↦
        (detRenewalWeight a t 0 j) ^ 2 / detRenewalWeightSqSum a t 0) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; by_cases hv : 0 < detRenewalWeightSqSum a t 0
             · exact (div_le_one hv).mpr (Summable.le_tsum
                 (summable_detWeight_sq ha _ 0) j fun _ _ ↦ sq_nonneg _)
             · have : detRenewalWeightSqSum a t 0 = 0 :=
                 le_antisymm (not_lt.mp hv) (tsum_nonneg fun _ ↦ sq_nonneg _)
               simp [this]⟩
    have hsup_lt := (tendsto_order.mp hmax).2 (δ ^ 2) (sq_pos_of_pos hδ)
    filter_upwards [hsup_lt, hv_pos] with n hsup hn m _
    have hbnd_n : BddAbove (Set.range fun j : ℤ ↦
        (detRenewalWeight a t n j) ^ 2 / detRenewalWeightSqSum a t n) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact (div_le_one hn).mpr (Summable.le_tsum
        (summable_detWeight_sq ha _ n) j fun _ _ ↦ sq_nonneg _)⟩
    have hle_sup : (c n m) ^ 2 ≤ ⨆ j : ℤ,
        (detRenewalWeight a t n j) ^ 2 / detRenewalWeightSqSum a t n := by
      have hsq_eq : (c n m) ^ 2 = (detRenewalWeight a t n ((M n : ℤ) - m)) ^ 2 /
          detRenewalWeightSqSum a t n := by
        dsimp only [c]; rw [div_pow, Real.sq_sqrt hn.le]
      rw [hsq_eq]
      exact le_ciSup hbnd_n ((M n : ℤ) - m)
    have hsq_lt : |c n m| ^ 2 < δ ^ 2 := by rw [sq_abs]; exact hle_sup.trans_lt hsup
    nlinarith [abs_nonneg (c n m)]
  have hlind := isLindebergArray_mul_of_identDistrib (X := X) (k := N) (c := c) (v := 1)
    hX0_mem hX_ident hN_sq_lim hc_max
  have hcf_lind := hlind.tendsto_charFun_sum_exp (v := 1)
    (fun n ↦ (hX_indep.comp (fun m x ↦ c n m * x)
      (fun m ↦ measurable_const.mul measurable_id)).restrict _)
    (fun n m _ ↦ by
      rw [integral_const_mul, hX_mean m, mul_zero])
    (hN_sq_lim.congr fun n ↦ Finset.sum_congr rfl fun m _ ↦ by
      simp_rw [mul_pow, integral_const_mul, hX_sq m, mul_one]) u
  have hcf_diff : Tendsto (fun n ↦
      charFun (μY.map fun e : ℤ → ℝ ↦ (√(σSq * detRenewalWeightSqSum a t n))⁻¹ *
        detRenewalSum a n (t, e)) u -
      charFun (μ₀.map fun y : ℕ → ℝ ↦ ∑ m ∈ Finset.range (N n), c n m * X m y) u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hN_cf tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using hcf_diff.add hcf_lind

/-- **Proposition 2 (Conditional characteristic function convergence)** (`\label{propo_clt}`):
for almost every realization of the renewal sequence $\tau$, the conditional characteristic function
$\mathbb{E}[e^{i u S'_n(X, T)} \mid T]$ converges to $e^{-u^2 / 2}$ as $n \to \infty$. -/
theorem ae_tendsto_condCharFun_sampledNormalizedSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (u : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      P[fun ω' ↦ Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω') |
        renewalSigma τ] ω) atTop (𝓝 (Complex.exp (-u ^ 2 / 2))) := by
  let μY := P.map fun ω (j : ℤ) ↦ ε j ω
  have : IsProbabilityMeasure μY := isProb_map_pi (measurable_pi_iff.mpr hε_meas)
  have hcond_n : ∀ n : ℕ,
      P[fun ω' ↦ Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω') |
        renewalSigma τ] =ᵐ[P] fun ω ↦
      charFun (μY.map fun e : ℤ → ℝ ↦
        (√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω) n))⁻¹ *
          detRenewalSum a n (fun i ↦ τ i ω, e)) u := by
    intro n
    have hcv := condVariance_sampledLinearSum_ae_eq_mul_weightSqSum ha.summable_sq
      hε_indep hε_ident hε_meas hε_mem hε_mean hτ_meas hτε n
    have hae_eq : (fun ω' ↦ Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω'))
        =ᵐ[P] fun ω' ↦ Complex.exp (Complex.I * u *
          ((√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω') n))⁻¹ *
            detRenewalSum a n ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω'))) := by
      filter_upwards [hcv] with ω' hω'
      rw [sampledLinearNormalizedSum_apply, hω', hε_var]
      simp only [detRenewalSum_comp_eq, Complex.ofReal_mul]
      rfl
    let f : (ℕ → ℕ) × (ℤ → ℝ) → ℂ := fun p ↦
      Complex.exp (Complex.I * u * ((√(σSq * detRenewalWeightSqSum a p.1 n))⁻¹ *
        detRenewalSum a n p))
    have hf_meas : Measurable f :=
      Complex.continuous_exp.measurable.comp ((measurable_const (a := Complex.I * u)).mul
        ((Complex.measurable_ofReal.comp
          ((((measurable_const (a := σSq)).mul
            (measurable_detRenewalWeightSqSum a n)).comp measurable_fst).sqrt.inv)).mul
          (Complex.measurable_ofReal.comp (measurable_detRenewalSum a n))))
    have hint : Integrable (fun ω' ↦ f ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω')) P :=
      Integrable.of_bound (hf_meas.comp ((measurable_pi_iff.mpr hτ_meas).prodMk
        (measurable_pi_iff.mpr hε_meas))).aestronglyMeasurable 1
        (ae_of_all _ fun ω' ↦ by
          dsimp only [f]
          rw [← Complex.ofReal_mul,
            show Complex.I * (u : ℂ) *
              (((√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω') n))⁻¹ *
                detRenewalSum a n ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω') : ℝ) : ℂ) =
              ((u * ((√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω') n))⁻¹ *
                detRenewalSum a n ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω')) : ℝ) : ℂ) *
                Complex.I by push_cast; ring]
          exact (Complex.norm_exp_ofReal_mul_I _).le)
    refine (condExp_congr_ae hae_eq).trans ?_
    refine (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (renewalSigma_le hτ_meas) (Measurable.of_comap_le le_rfl) (measurable_pi_iff.mpr hε_meas)
      (indep_comap_innov_renewal hτε) hf_meas.stronglyMeasurable hint).trans ?_
    filter_upwards with ω
    let evalFn : (ℤ → ℝ) → ℝ := fun e ↦
      (√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω) n))⁻¹ *
        detRenewalSum a n (fun i ↦ τ i ω, e)
    have hm_eval : Measurable evalFn :=
      measurable_const.mul ((measurable_detRenewalSum a n).comp
        (measurable_const.prodMk measurable_id))
    rw [charFun_apply_real]
    change ∫ y : ℤ → ℝ, f (fun i ↦ τ i ω, y) ∂μY =
      ∫ x : ℝ, (Complex.exp ∘ fun x : ℝ ↦ (u : ℂ) * (x : ℂ) * Complex.I) x ∂(μY.map evalFn)
    have hm_exp : Measurable (Complex.exp ∘ fun x : ℝ ↦ (u : ℂ) * (x : ℂ) * Complex.I) :=
      Complex.continuous_exp.measurable.comp (by fun_prop)
    rw [integral_map hm_eval.aemeasurable hm_exp.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
    dsimp only [f, evalFn, Function.comp_def]; congr 1; push_cast; ring
  filter_upwards [ae_all_iff.mpr hcond_n,
    ae_eventually_le_sampledLinearWeightSqSum ha hτ_pos hτ_indep hτ_ident hτ_meas,
    lemma2_part_ii_ae ha hτ_pos hτ_indep hτ_ident hτ_meas] with ω hcf_eq ⟨δ, hδ, hlow⟩ hmax
  simp_rw [hcf_eq]
  have hv_pos : ∀ᶠ n in atTop, 0 < detRenewalWeightSqSum a (fun i ↦ τ i ω) n := by
    filter_upwards [hlow, eventually_ge_atTop 1] with n hle hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    exact lt_of_lt_of_le (mul_pos hδ hn_pos) hle
  exact detRenewalNormalized_tendsto_charFun ha.summable_sq hε_indep hε_ident hε_meas hε_mem
    hε_mean hσ hε_var hv_pos hmax u

/-- **Proposition 2 (Conditional CDF convergence)** (`\label{propo_clt}`):
for every $x \in \mathbb{R}$ and almost every realization of $\tau$, the conditional CDF
$\mathbb{P}(S'_n(X, T) \le x \mid T)$ converges to $\Phi(x)$ as $n \to \infty$. -/
theorem ae_tendsto_condCdf_sampledNormalizedSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      P[(Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ∘ sampledLinearNormalizedSum a ε τ P n |
        renewalSigma τ] ω) atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  let μY := P.map fun ω (j : ℤ) ↦ ε j ω
  have : IsProbabilityMeasure μY := isProb_map_pi (measurable_pi_iff.mpr hε_meas)
  have hcond_n : ∀ n : ℕ,
      P[(Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ∘ sampledLinearNormalizedSum a ε τ P n |
        renewalSigma τ] =ᵐ[P] fun ω ↦
      cdf (μY.map fun e : ℤ → ℝ ↦
        (√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω) n))⁻¹ *
          detRenewalSum a n (fun i ↦ τ i ω, e)) x := by
    intro n
    have hcv := condVariance_sampledLinearSum_ae_eq_mul_weightSqSum ha.summable_sq
      hε_indep hε_ident hε_meas hε_mem hε_mean hτ_meas hτε n
    have hae_eq : ((Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ∘
        sampledLinearNormalizedSum a ε τ P n) =ᵐ[P]
        fun ω' ↦ (Set.Iic x).indicator (fun _ ↦ (1 : ℝ))
          ((√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω') n))⁻¹ *
            detRenewalSum a n ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω')) := by
      filter_upwards [hcv] with ω' hω'
      simp only [Function.comp_def]
      rw [sampledLinearNormalizedSum_apply, hω', hε_var]
      rfl
    let f : (ℕ → ℕ) × (ℤ → ℝ) → ℝ := fun p ↦
      (Set.Iic x).indicator (fun _ ↦ (1 : ℝ))
        ((√(σSq * detRenewalWeightSqSum a p.1 n))⁻¹ * detRenewalSum a n p)
    have hf_meas : Measurable f :=
      (measurable_const.indicator measurableSet_Iic).comp
        (((((measurable_const.mul (measurable_detRenewalWeightSqSum a n)).comp
          measurable_fst).sqrt).inv).mul (measurable_detRenewalSum a n))
    have hint : Integrable (fun ω' ↦ f ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω')) P :=
      Integrable.of_bound (hf_meas.comp ((measurable_pi_iff.mpr hτ_meas).prodMk
        (measurable_pi_iff.mpr hε_meas))).aestronglyMeasurable 1
        (ae_of_all _ fun ω' ↦ by
          dsimp only [f]; rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)
    refine (condExp_congr_ae hae_eq).trans ?_
    refine (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (renewalSigma_le hτ_meas) (Measurable.of_comap_le le_rfl) (measurable_pi_iff.mpr hε_meas)
      (indep_comap_innov_renewal hτε) hf_meas.stronglyMeasurable hint).trans ?_
    filter_upwards with ω
    let evalFn : (ℤ → ℝ) → ℝ := fun e ↦
      (√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω) n))⁻¹ *
        detRenewalSum a n (fun i ↦ τ i ω, e)
    have hm_eval : Measurable evalFn :=
      measurable_const.mul ((measurable_detRenewalSum a n).comp
        (measurable_const.prodMk measurable_id))
    change ∫ y : ℤ → ℝ, (evalFn ⁻¹' Set.Iic x).indicator 1 y ∂μY = cdf (μY.map evalFn) x
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hm_eval measurableSet_Iic,
      integral_indicator_one (hm_eval measurableSet_Iic)]
    rfl
  filter_upwards [ae_all_iff.mpr hcond_n,
    ae_eventually_le_sampledLinearWeightSqSum ha hτ_pos hτ_indep hτ_ident hτ_meas,
    lemma2_part_ii_ae ha hτ_pos hτ_indep hτ_ident hτ_meas] with ω hcdf_eq ⟨δ, hδ, hlow⟩ hmax
  simp_rw [hcdf_eq]
  have hv_pos : ∀ᶠ n in atTop, 0 < detRenewalWeightSqSum a (fun i ↦ τ i ω) n := by
    filter_upwards [hlow, eventually_ge_atTop 1] with n hle hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    exact lt_of_lt_of_le (mul_pos hδ hn_pos) hle
  let Z_n : ℕ → (ℤ → ℝ) → ℝ := fun n e ↦
    (√(σSq * detRenewalWeightSqSum a (fun i ↦ τ i ω) n))⁻¹ *
      detRenewalSum a n (fun i ↦ τ i ω, e)
  have hZ_meas : ∀ n, Measurable (Z_n n) := fun n ↦
    measurable_const.mul ((measurable_detRenewalSum a n).comp
      (measurable_const.prodMk measurable_id))
  have hdist_std :
      TendstoInDistribution Z_n atTop (id : ℝ → ℝ) (fun _ ↦ μY) (gaussianReal 0 1) :=
    TendstoInDistribution.of_tendsto_charFun (fun n ↦ (hZ_meas n).aemeasurable)
      aemeasurable_id fun u ↦ by
      rw [Measure.map_id, charFun_gaussianReal]
      simpa [neg_div] using detRenewalNormalized_tendsto_charFun ha.summable_sq hε_indep hε_ident
        hε_meas hε_mem hε_mean hσ hε_var hv_pos hmax u
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero (fun n ↦ (hZ_meas n).aemeasurable)
    (HasLaw.id (μ := gaussianReal 0 1))).mp hdist_std
  have hpt_lim : Tendsto (fun n ↦ |cdf (μY.map (Z_n n)) x - cdf (gaussianReal 0 1) x|)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hpolya
    rw [cdf_eq_real, measureReal_def, Measure.map_apply (hZ_meas n) measurableSet_Iic,
      ← measureReal_def]
    refine le_csSup ?_ ⟨x, rfl⟩
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    have htri := abs_sub_le (μY.real {ω | Z_n n ω ≤ y}) 0 (cdf (gaussianReal 0 1) y)
    have h0a : 0 ≤ μY.real {ω | Z_n n ω ≤ y} := measureReal_nonneg
    have h1a : μY.real {ω | Z_n n ω ≤ y} ≤ 1 := measureReal_le_one
    have h0b : 0 ≤ (cdf (gaussianReal 0 1) y : ℝ) := cdf_nonneg _ y
    have h1b : (cdf (gaussianReal 0 1) y : ℝ) ≤ 1 := cdf_le_one _ y
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg h0a, abs_of_nonneg h0b] at htri
    linarith
  rw [← cdf_eq_real]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hpt_lim)

/-- **Proposition 2 (Conditional CDF convergence in probability)**:
for every $x \in \mathbb{R}$, $\mathbb{P}(S'_n(X, T) \le x \mid T) \xrightarrow{P} \Phi(x)$. -/
theorem tendstoInMeasure_condCdf_sampledNormalizedSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (x : ℝ) :
    TendstoInMeasure P (fun n : ℕ ↦
      P[(Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ∘ sampledLinearNormalizedSum a ε τ P n |
        renewalSigma τ]) atTop (fun _ ↦ (gaussianReal 0 1).real (Set.Iic x)) :=
  tendstoInMeasure_of_tendsto_ae
    (fun _ ↦ (stronglyMeasurable_condExp.mono (renewalSigma_le hτ_meas)).aestronglyMeasurable)
    (ae_tendsto_condCdf_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ
      hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε x)

/-- **Proposition 2** (`\label{propo_clt}`, `\label{conditional1}`):
$S'_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$ as $n \to \infty$ for any causal
long-memory linear process with i.i.d. centered $L^2$ innovations sampled at i.i.d. positive
integer renewal times. -/
theorem tendstoInDistribution_sampledNormalizedSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearNormalizedSum a ε τ P) atTop Z (fun _ ↦ P) P' := by
  have hS_meas : ∀ n : ℕ, Measurable (sampledLinearNormalizedSum a ε τ P n) := fun n ↦ by
    have h_eq : sampledLinearNormalizedSum a ε τ P n = fun ω ↦
        (√((Var[fun ω' ↦ detRenewalSum a n ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω');
            P | renewalSigma τ]) ω))⁻¹ *
          detRenewalSum a n ((fun ω i ↦ τ i ω) ω, (fun ω j ↦ ε j ω) ω) := by
      ext ω; rfl
    rw [h_eq]
    exact ((stronglyMeasurable_condVar.mono (renewalSigma_le hτ_meas)).measurable.sqrt.inv).mul
      ((measurable_detRenewalSum a n).comp ((measurable_pi_iff.mpr hτ_meas).prodMk
        (measurable_pi_iff.mpr hε_meas)))
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ (hS_meas n).aemeasurable)
    hZ.aemeasurable fun u ↦ ?_
  rw [hZ.map_eq, charFun_gaussianReal]
  have hcf_n : ∀ n : ℕ, charFun (P.map (sampledLinearNormalizedSum a ε τ P n)) u =
      ∫ ω, P[fun ω' ↦ Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω') |
        renewalSigma τ] ω ∂P := fun n ↦ by
    rw [charFun_apply_real]
    change ∫ x : ℝ, (Complex.exp ∘ fun x : ℝ ↦ (u : ℂ) * (x : ℂ) * Complex.I) x
        ∂(P.map (sampledLinearNormalizedSum a ε τ P n)) =
      ∫ ω, P[fun ω' ↦ Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω') |
        renewalSigma τ] ω ∂P
    have hm_exp : Measurable (Complex.exp ∘ fun x : ℝ ↦ (u : ℂ) * (x : ℂ) * Complex.I) :=
      Complex.continuous_exp.measurable.comp (by fun_prop)
    rw [integral_map (hS_meas n).aemeasurable hm_exp.aestronglyMeasurable,
      ← integral_condExp (renewalSigma_le hτ_meas)]
    refine integral_congr_ae (condExp_congr_ae (ae_of_all _ fun ω ↦ ?_))
    dsimp only [Function.comp_def]; congr 1; ring
  simp_rw [hcf_n]
  have hae_lim := ae_tendsto_condCharFun_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem
    hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε u
  have hlim_int : Tendsto (fun n : ℕ ↦
      ∫ ω, P[fun ω' ↦ Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω') |
        renewalSigma τ] ω ∂P) atTop (𝓝 (∫ _ : Ω, Complex.exp (-u ^ 2 / 2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (fun _ ↦ (stronglyMeasurable_condExp.mono (renewalSigma_le hτ_meas)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) hae_lim
    have h_ce_le :
        P[fun ω' ↦ ‖Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω')‖ |
          renewalSigma τ] ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
      (condExp_mono (Integrable.of_bound
          ((Complex.continuous_exp.measurable.comp (by fun_prop)).norm).aestronglyMeasurable 1
          (ae_of_all _ fun ω' ↦ by
            simp only [Function.comp_def]
            rw [Real.norm_of_nonneg (norm_nonneg _),
              show Complex.I * (u : ℂ) * (sampledLinearNormalizedSum a ε τ P n ω' : ℂ) =
                ((u * sampledLinearNormalizedSum a ε τ P n ω' : ℝ) : ℂ) * Complex.I by
                  push_cast; ring]
            exact (Complex.norm_exp_ofReal_mul_I _).le))
        (integrable_const (1 : ℝ))
        (ae_of_all _ fun ω' ↦ by
          simp only [Function.comp_def]
          rw [show Complex.I * (u : ℂ) * (sampledLinearNormalizedSum a ε τ P n ω' : ℂ) =
            ((u * sampledLinearNormalizedSum a ε τ P n ω' : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact (Complex.norm_exp_ofReal_mul_I _).le)).trans_eq
        (EventuallyEq.of_eq (condExp_const (renewalSigma_le hτ_meas) (1 : ℝ)))
    filter_upwards [norm_condExp_le
      (fun ω' ↦ Complex.exp (Complex.I * u * sampledLinearNormalizedSum a ε τ P n ω')),
      h_ce_le] with ω hle h1
    exact hle.trans h1
  simpa [neg_div] using hlim_int

/-- **Proposition 2 (Joint convergence with renewal functionals)** (`\label{propo_clt}`,
`\label{conditional1}`): if $W_n$ is $\sigma(T)$-measurable for every $n$ and
$W_n \xrightarrow{\mathcal{D}} W_{\lim}$, then $(W_n, S'_n(X, T)) \xrightarrow{\mathcal{D}}
(W_{\lim}, Z)$ where $Z \sim \mathcal{N}(0, 1)$ is independent of $W_{\lim}$. -/
theorem tendstoInDistribution_prod_of_renewalSigma_measurable {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ n, Measurable[renewalSigma τ] (W n))
    {W_lim : Ω' → ℝ} (hW_lim_meas : Measurable W_lim)
    (hW : TendstoInDistribution W atTop W_lim (fun _ ↦ P) P')
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') (hIndep : IndepFun W_lim Z P') :
    TendstoInDistribution (fun n ω ↦ (W n ω, sampledLinearNormalizedSum a ε τ P n ω))
      atTop (fun ω' ↦ (W_lim ω', Z ω')) (fun _ ↦ P) P' := by
  have hS_meas : ∀ n : ℕ, Measurable (sampledLinearNormalizedSum a ε τ P n) := fun n ↦ by
    have h_eq : sampledLinearNormalizedSum a ε τ P n = fun ω ↦
        (√((Var[fun ω' ↦ detRenewalSum a n ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω');
            P | renewalSigma τ]) ω))⁻¹ *
          detRenewalSum a n ((fun ω i ↦ τ i ω) ω, (fun ω j ↦ ε j ω) ω) := by
      ext ω; rfl
    rw [h_eq]
    exact ((stronglyMeasurable_condVar.mono (renewalSigma_le hτ_meas)).measurable.sqrt.inv).mul
      ((measurable_detRenewalSum a n).comp ((measurable_pi_iff.mpr hτ_meas).prodMk
        (measurable_pi_iff.mpr hε_meas)))
  let toVec : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  let fromVec : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (x 0, x 1)
  have htoVec_cont : Continuous toVec :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.continuous_of_finiteDimensional.comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hfromVec_cont : Continuous fromVec :=
    (continuous_apply 0 |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional).prodMk
      (continuous_apply 1 |>.comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional)
  have hvec_dist : TendstoInDistribution
      (fun n ω ↦ toVec (W n ω, sampledLinearNormalizedSum a ε τ P n ω)) atTop
      (fun ω' ↦ toVec (W_lim ω', Z ω')) (fun _ ↦ P) P' := by
    have hcnt : {w : ℝ | ¬ ContinuousAt (cdf (P'.map W_lim)) w}.Countable :=
      (cdf (P'.map W_lim)).mono.countable_not_continuousAt
    have hdense0 : Dense ({w : ℝ | ContinuousAt (cdf (P'.map W_lim)) w}) := by
      simpa only [Set.compl_ofPred, not_not] using hcnt.dense_compl ℝ
    refine TendstoInDistribution.of_tendsto_multivariateCdf_of_forall_dense
      (D := ![{w : ℝ | ContinuousAt (cdf (P'.map W_lim)) w}, Set.univ])
      (fun n ↦ (htoVec_cont.measurable.comp
        (((hW_meas n).mono (renewalSigma_le hτ_meas) le_rfl).prodMk (hS_meas n))).aemeasurable)
      (htoVec_cont.measurable.comp_aemeasurable (hW_lim_meas.aemeasurable.prodMk hZ.aemeasurable))
      (fun i ↦ by fin_cases i <;> [exact hdense0; exact dense_univ])
      fun x hx ↦ ?_
    have hw : ContinuousAt (cdf (P'.map W_lim)) (x 0) := hx 0
    have hW_n_meas : ∀ n, Measurable (W n) := fun n ↦
      (hW_meas n).mono (renewalSigma_le hτ_meas) le_rfl
    have hX_vec_meas : ∀ n, Measurable
        (fun ω ↦ toVec (W n ω, sampledLinearNormalizedSum a ε τ P n ω)) := fun n ↦
      htoVec_cont.measurable.comp ((hW_n_meas n).prodMk (hS_meas n))
    have hZ_vec_aemeas : AEMeasurable (fun ω' ↦ toVec (W_lim ω', Z ω')) P' :=
      htoVec_cont.measurable.comp_aemeasurable (hW_lim_meas.aemeasurable.prodMk hZ.aemeasurable)
    have h_lhs_eq : ∀ n, multivariateCdf
        (P.map (fun ω ↦ toVec (W n ω, sampledLinearNormalizedSum a ε τ P n ω))) x =
        ∫ ω in {ω | W n ω ≤ x 0},
          P[(Set.Iic (x 1)).indicator (fun _ ↦ (1 : ℝ)) ∘ sampledLinearNormalizedSum a ε τ P n |
            renewalSigma τ] ω ∂P := fun n ↦ by
      rw [multivariateCdf_map (hX_vec_meas n).aemeasurable]
      have hset : {ω | ∀ i : Fin 2, toVec (W n ω, sampledLinearNormalizedSum a ε τ P n ω) i ≤ x i} =
          W n ⁻¹' Set.Iic (x 0) ∩ sampledLinearNormalizedSum a ε τ P n ⁻¹' Set.Iic (x 1) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          Fin.forall_fin_two, toVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      have hind_inter : (W n ⁻¹' Set.Iic (x 0) ∩
          sampledLinearNormalizedSum a ε τ P n ⁻¹' Set.Iic (x 1)).indicator (1 : Ω → ℝ) =
          (W n ⁻¹' Set.Iic (x 0)).indicator
            ((Set.Iic (x 1)).indicator (fun _ ↦ (1 : ℝ)) ∘
              sampledLinearNormalizedSum a ε τ P n) := by
        ext ω
        by_cases h0 : W n ω ≤ x 0 <;> by_cases h1 : sampledLinearNormalizedSum a ε τ P n ω ≤ x 1 <;>
          simp [h0, h1]
      rw [hset,
        ← integral_indicator_one ((hW_n_meas n measurableSet_Iic).inter
          (hS_meas n measurableSet_Iic)),
        hind_inter, integral_indicator (hW_n_meas n measurableSet_Iic)]
      exact (setIntegral_condExp (renewalSigma_le hτ_meas)
        (Integrable.of_bound ((measurable_const.indicator measurableSet_Iic).comp
          (hS_meas n)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            simp only [Function.comp_def, Real.norm_eq_abs, Set.indicator_apply]
            split_ifs <;> norm_num))
        ((hW_meas n) measurableSet_Iic)).symm
    have h_rhs_eq : multivariateCdf (P'.map (fun ω' ↦ toVec (W_lim ω', Z ω'))) x =
        cdf (P'.map W_lim) (x 0) * (gaussianReal 0 1).real (Set.Iic (x 1)) := by
      rw [multivariateCdf_map hZ_vec_aemeas]
      have hset : {ω' | ∀ i : Fin 2, toVec (W_lim ω', Z ω') i ≤ x i} =
          W_lim ⁻¹' Set.Iic (x 0) ∩ Z ⁻¹' Set.Iic (x 1) := by
        ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          Fin.forall_fin_two, toVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      rw [hset, measureReal_def,
        hIndep.measure_inter_preimage_eq_mul (s := Set.Iic (x 0)) (t := Set.Iic (x 1))
          measurableSet_Iic measurableSet_Iic,
        ENNReal.toReal_mul, cdf_eq_real, measureReal_def,
        Measure.map_apply hW_lim_meas measurableSet_Iic, ← hZ.map_eq, measureReal_def]
      congr 2
      exact (Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic).symm
    simp_rw [h_lhs_eq, h_rhs_eq]
    let Φz : ℝ := (gaussianReal 0 1).real (Set.Iic (x 1))
    let g_n : ℕ → Ω → ℝ := fun n ↦
      P[(Set.Iic (x 1)).indicator (fun _ ↦ (1 : ℝ)) ∘ sampledLinearNormalizedSum a ε τ P n |
        renewalSigma τ]
    have hg_meas : ∀ n, Measurable (g_n n) := fun n ↦
      (stronglyMeasurable_condExp.mono (renewalSigma_le hτ_meas)).measurable
    have hg_ae_bnd : ∀ n, ∀ᵐ ω ∂P, ‖g_n n ω - Φz‖ ≤ 2 := fun n ↦ by
      have h0 : ∀ᵐ ω ∂P, (0 : ℝ) ≤ g_n n ω :=
        condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have h1 : g_n n ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
        (condExp_mono (Integrable.of_bound ((measurable_const.indicator measurableSet_Iic).comp
            (hS_meas n)).aestronglyMeasurable 1
            (ae_of_all _ fun ω ↦ by
              simp only [Function.comp_def, Real.norm_eq_abs, Set.indicator_apply]
              split_ifs <;> norm_num))
          (integrable_const _)
          (ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)).trans_eq
          (EventuallyEq.of_eq (condExp_const (renewalSigma_le hτ_meas) (1 : ℝ)))
      filter_upwards [h0, h1] with ω hω0 hω1
      have hΦ0 : 0 ≤ Φz := measureReal_nonneg
      have hΦ1 : Φz ≤ 1 := measureReal_le_one
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have hL1_lim : Tendsto (fun n ↦ ∫ ω, ‖g_n n ω - Φz‖ ∂P) atTop (𝓝 0) := by
      have hae := ae_tendsto_condCdf_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem
        hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε (x 1)
      have hlim := tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (2 : ℝ))
        (fun n ↦ ((hg_meas n).sub measurable_const).norm.aestronglyMeasurable)
        (integrable_const _) (fun n ↦ by
          filter_upwards [hg_ae_bnd n] with ω hω
          simpa [Real.norm_eq_abs, abs_norm] using hω)
        (hae.mono fun ω hω ↦ by simpa [g_n, Φz, Real.dist_eq] using (hω.sub_const Φz).norm)
      simpa using hlim
    have hW_lim_cdf : Tendsto (fun n ↦ P.real {ω | W n ω ≤ x 0}) atTop
        (𝓝 (cdf (P'.map W_lim) (x 0))) := by
      have h1 := hW.tendsto_cdf_of_continuousAt hw
      refine h1.congr fun n ↦ ?_
      rw [cdf_eq_real, measureReal_def, Measure.map_apply (hW_n_meas n) measurableSet_Iic]
      rfl
    have hdiff_lim : Tendsto (fun n ↦
        (∫ ω in {ω | W n ω ≤ x 0}, g_n n ω ∂P) - Φz * P.real {ω | W n ω ≤ x 0}) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1_lim
      have hg_int_n : Integrable (g_n n) P := by
        refine Integrable.of_bound (hg_meas n).aestronglyMeasurable 1 ?_
        have h0 : ∀ᵐ ω ∂P, (0 : ℝ) ≤ g_n n ω :=
          condExp_nonneg (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        have h1 : g_n n ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
          (condExp_mono (Integrable.of_bound ((measurable_const.indicator measurableSet_Iic).comp
              (hS_meas n)).aestronglyMeasurable 1
              (ae_of_all _ fun ω ↦ by
                simp only [Function.comp_def, Real.norm_eq_abs, Set.indicator_apply]
                split_ifs <;> norm_num))
            (integrable_const _)
            (ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)).trans_eq
            (EventuallyEq.of_eq (condExp_const (renewalSigma_le hτ_meas) (1 : ℝ)))
        filter_upwards [h0, h1] with ω hω0 hω1
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have heq_sub : (∫ ω in {ω | W n ω ≤ x 0}, g_n n ω ∂P) - Φz * P.real {ω | W n ω ≤ x 0} =
          ∫ ω in {ω | W n ω ≤ x 0}, (g_n n ω - Φz) ∂P := by
        rw [integral_sub hg_int_n.integrableOn (integrableOn_const (hs := measure_ne_top P _)),
          setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
      rw [heq_sub]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_le_integral
        (Integrable.of_bound ((hg_meas n).sub measurable_const).norm.aestronglyMeasurable 2
          (by filter_upwards [hg_ae_bnd n] with ω hω; simpa [Real.norm_eq_abs, abs_norm] using hω))
        (ae_of_all _ fun _ ↦ norm_nonneg _)
    have hprod_lim : Tendsto (fun n ↦
        (∫ ω in {ω | W n ω ≤ x 0}, g_n n ω ∂P) - Φz * P.real {ω | W n ω ≤ x 0} +
          Φz * P.real {ω | W n ω ≤ x 0}) atTop (𝓝 (0 + Φz * cdf (P'.map W_lim) (x 0))) :=
      hdiff_lim.add (hW_lim_cdf.const_mul Φz)
    simpa only [sub_add_cancel, zero_add, mul_comm Φz] using hprod_lim
  have hcomp := hvec_dist.continuous_comp hfromVec_cont
  refine hcomp.congr ?_ ?_
  · exact fun _ ↦ Eventually.of_forall fun ω ↦ by
      simp [fromVec, toVec]
  · exact Eventually.of_forall fun ω' ↦ by
      simp [fromVec, toVec]

/-- **Joint Non-Vacuity Witness (Proposition 2)**: on the product space
$(\mathbb{N} \to \mathbb{R}) \times (\mathbb{Z} \to \mathbb{R})$ equipped with i.i.d. Rademacher
coordinates, the long-memory filter $a_i = i^{-3/4}$ ($d = 1/4$, $C_d = 1$), Rademacher
innovations $\varepsilon_j(\omega) = \omega_2(j)$ ($\sigma^2 = 1$), and non-degenerate
$\{1, 2\}$-valued renewal interarrivals
$\tau_i(\omega) = \mathbf{1}_{\{\omega_1(i) = 1\}} + 2 \mathbf{1}_{\{\omega_1(i) \ne 1\}}$
jointly satisfy every hypothesis of `tendstoInDistribution_sampledNormalizedSum`. -/
theorem longMemoryRademacherRenewalWitness :
    let Ω := (ℕ → ℝ) × (ℤ → ℝ)
    let P : Measure Ω :=
      (Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure)).prod
        (Measure.infinitePi (fun _ : ℤ ↦ rademacherMeasure))
    let a : ℕ → ℝ := fun i ↦ (i : ℝ) ^ (-(3 : ℝ) / 4)
    let ε : ℤ → Ω → ℝ := fun j ω ↦ ω.2 j
    let τ : ℕ → Ω → ℕ := fun i ω ↦ if ω.1 i = 1 then 1 else 2
    ∃ (_ : IsProbabilityMeasure P),
      IsLongMemoryFilter a (1 / 4) 1 ∧
      iIndepFun ε P ∧
      (∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) ∧
      (∀ j : ℤ, Measurable (ε j)) ∧
      MemLp (ε 0) 2 P ∧
      (∫ ω, ε 0 ω ∂P = 0) ∧
      Var[ε 0; P] = 1 ∧
      (∀ i ω, 1 ≤ τ i ω) ∧
      iIndepFun τ P ∧
      (∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) ∧
      (∀ i, Measurable (τ i)) ∧
      IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P ∧
      (∀ Z : ℝ → ℝ, HasLaw Z (gaussianReal 0 1) (gaussianReal 0 1) →
        TendstoInDistribution (sampledLinearNormalizedSum a ε τ P) atTop Z (fun _ ↦ P)
          (gaussianReal 0 1)) := by
  intro Ω P a ε τ
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have ha : IsLongMemoryFilter a (1 / 4) 1 := by
    refine ⟨by norm_num, by norm_num, zero_lt_one, ?_⟩
    refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun i hi ↦ ?_)
    have hi0 : ((i : ℝ) ^ (-(3 : ℝ) / 4)) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _).ne'
    dsimp only [a]
    rw [one_mul, show (1 / 4 : ℝ) - 1 = -(3 : ℝ) / 4 by norm_num, div_self hi0]
  have hε_meas : ∀ j : ℤ, Measurable (ε j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hε_law : ∀ j : ℤ, HasLaw (ε j) rademacherMeasure P := fun j ↦ by
    dsimp only [P, ε]
    exact ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ rademacherMeasure) j).comp
      measurePreserving_snd).hasLaw
  have hε_indep : iIndepFun ε P := by
    dsimp only [P, ε]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s E hE
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ rademacherMeasure))) s hE
    have hpre : (⋂ j ∈ s, (fun ω : Ω ↦ ω.2 j) ⁻¹' E j) =
        Prod.snd ⁻¹' (⋂ j ∈ s, (fun f : ℤ → ℝ ↦ f j) ⁻¹' E j) := by ext ω; simp
    have hms : MeasurableSet (⋂ j ∈ s, (fun f : ℤ → ℝ ↦ f j) ⁻¹' E j) :=
      Finset.measurableSet_biInter s fun j hj ↦ (hE j hj).preimage (measurable_pi_apply j)
    rw [hpre, ← Measure.map_apply measurable_snd hms, Measure.map_snd_prod,
      measure_univ, one_smul, h1]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    change (Measure.infinitePi fun _ : ℤ ↦ rademacherMeasure) ((fun f : ℤ → ℝ ↦ f j) ⁻¹' E j) =
      ((Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure).prod
        (Measure.infinitePi fun _ : ℤ ↦ rademacherMeasure))
        (Prod.snd ⁻¹' ((fun f : ℤ → ℝ ↦ f j) ⁻¹' E j))
    rw [← Measure.map_apply measurable_snd ((hE j hj).preimage (measurable_pi_apply j)),
      Measure.map_snd_prod, measure_univ, one_smul]
  have hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P := fun j ↦
    ⟨(hε_meas j).aemeasurable, (hε_meas 0).aemeasurable,
      (hε_law j).map_eq.trans (hε_law 0).map_eq.symm⟩
  have hε_mem : MemLp (ε 0) 2 P :=
    (memLp_two_iff_integrable_sq (hε_meas 0).aestronglyMeasurable).mpr
      ((hε_law 0).integrable_comp (f := fun x : ℝ ↦ x ^ 2)
        (integrable_pow_rademacherMeasure 2))
  have hε_mean : ∫ ω, ε 0 ω ∂P = 0 := by
    rw [(hε_law 0).integral_eq]; exact integral_id_rademacherMeasure
  have hε_var : Var[ε 0; P] = 1 := by
    rw [variance_eq_integral (hε_meas 0).aemeasurable, hε_mean]
    change ∫ ω, ((fun x : ℝ ↦ (x - 0) ^ 2) ∘ ε 0) ω ∂P = 1
    rw [(hε_law 0).integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 2) (by fun_prop)]
    simp
  let φ : ℝ → ℕ := fun x ↦ if x = 1 then 1 else 2
  have hφ_meas : Measurable φ := measurable_const.ite (measurableSet_singleton 1) measurable_const
  have hτ_pos : ∀ i ω, 1 ≤ τ i ω := fun i ω ↦ by
    dsimp only [τ]; split_ifs <;> omega
  have hτ_meas : ∀ i, Measurable (τ i) := fun i ↦
    hφ_meas.comp ((measurable_pi_apply i).comp measurable_fst)
  have hτ_indep : iIndepFun τ P := by
    dsimp only [P, τ]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s E hE
    have hE' : ∀ i ∈ s, MeasurableSet (φ ⁻¹' E i) := fun i hi ↦ (hE i hi).preimage hφ_meas
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure))) s hE'
    have hpre : (⋂ i ∈ s, (fun ω : Ω ↦ φ (ω.1 i)) ⁻¹' E i) =
        Prod.fst ⁻¹' (⋂ i ∈ s, (fun f : ℕ → ℝ ↦ f i) ⁻¹' (φ ⁻¹' E i)) := by ext ω; simp
    have hms : MeasurableSet (⋂ i ∈ s, (fun f : ℕ → ℝ ↦ f i) ⁻¹' (φ ⁻¹' E i)) :=
      Finset.measurableSet_biInter s fun i hi ↦ (hE' i hi).preimage (measurable_pi_apply i)
    rw [hpre, ← Measure.map_apply measurable_fst hms, Measure.map_fst_prod,
      measure_univ, one_smul, h1]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    change (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure)
        ((fun f : ℕ → ℝ ↦ f i) ⁻¹' (φ ⁻¹' E i)) =
      ((Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure).prod
        (Measure.infinitePi fun _ : ℤ ↦ rademacherMeasure))
        (Prod.fst ⁻¹' ((fun f : ℕ → ℝ ↦ f i) ⁻¹' (φ ⁻¹' E i)))
    rw [← Measure.map_apply measurable_fst ((hE' i hi).preimage (measurable_pi_apply i)),
      Measure.map_fst_prod, measure_univ, one_smul]
  have hτ_law : ∀ i : ℕ, HasLaw (τ i) (rademacherMeasure.map φ) P := fun i ↦ by
    refine ⟨(hτ_meas i).aemeasurable, ?_⟩
    dsimp only [P, τ]
    have heq : (fun ω : Ω ↦ φ (ω.1 i)) = φ ∘ (fun f : ℕ → ℝ ↦ f i) ∘ Prod.fst := rfl
    rw [heq, ← Measure.map_map hφ_meas ((measurable_pi_apply i).comp measurable_fst),
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P := fun i ↦
    ⟨(hτ_meas i).aemeasurable, (hτ_meas 0).aemeasurable,
      (hτ_law i).map_eq.trans (hτ_law 0).map_eq.symm⟩
  have hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P := by
    dsimp only [P, τ, ε]
    have h_fst_snd : IndepFun (Prod.fst : Ω → ℕ → ℝ) (Prod.snd : Ω → ℤ → ℝ)
        ((Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure)).prod
          (Measure.infinitePi (fun _ : ℤ ↦ rademacherMeasure))) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro A B hA hB
      have hAB : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := by ext ω; simp
      rw [hAB, Measure.prod_prod, ← Measure.map_apply measurable_fst hA,
        ← Measure.map_apply measurable_snd hB]
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
    exact h_fst_snd.comp
      (measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j)
  refine ⟨hP, ha, hε_indep, hε_ident, hε_meas, hε_mem, hε_mean, hε_var, hτ_pos, hτ_indep,
    hτ_ident, hτ_meas, hτε, fun Z hZ ↦ ?_⟩
  exact tendstoInDistribution_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem
    hε_mean zero_lt_one hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hZ

end Proposition2

end Papers.arxiv_2409_09498
