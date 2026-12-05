module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Bell, Avinash Mudireddy, Ivan
   Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, "Slaves to the Law of Large Numbers: An
   Asymptotic Equipartition Property for Perplexity in Generative Language Models",
   arXiv:2405.13798 (v1), https://arxiv.org/abs/2405.13798. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2405_13798.Defs
public import Papers.arxiv_2405_13798.GenWLLN
public import Papers.arxiv_2405_13798.ToyAndCrossAEP

import Mathlib.Basic.Real.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Un-Equipartition Property for Perplexity and Auxiliary Independent Model (`arXiv:2405.13798v1`)

Formalization of Section 2 (`sec:aep`, `theory.tex:103-199`, `fig:prob_tree`) and the $3\lambda$
detection threshold bound from Section 5 (`sec:app`, `llm_experiment.tex:119`) of *Slaves to the
Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in Generative Language
Models* (`arXiv:2405.13798v1`), verified under standard Lean axioms.

## Main declarations

- `SequentialModel.stringLogDev_sq_le_uniform`, `SequentialModel.stringLogDev_tendsto_zero`:
  uniform $O(N^{-1})$ vanishing of squared string log-deviation $\lambda_M(\mathbf{Y}_N)^2$.
- `surprisalPrefixFn`, `surprisalProcess`, `surprisalProcess_eq_neg_logb`,
  `partialSum_surprisalPrefixFn_eq`, `condMean_surprisalPrefixFn_eq`,
  `condMeanSum_surprisalPrefixFn_eq`, `condVarSeq_surprisalPrefixFn_eq`,
  `abs_surprisalPrefixFn_le_of_pos_lower_bound`: identification of the conditional log-likelihood
  process $l_n = -\log_2 p_n(Y_n)$ with `GenWLLN` partial sums, conditional means, and squared
  log-deviations.
- `prob_abs_logPerplexity_sub_empiricalEntropy_gt_le`, `prop_newaep`,
  `prop_newaep_tendstoInMeasure`, `prop_newaep_prefixPMF`,
  `SequentialModel.ae_forall_perplexity_pos`, `prop_newaep_logb_perplexity`,
  `tendsto_prob_mem_typicalSet`, `tendsto_prefixPMF_typicalSet`,
  `tendsto_prob_surprisal_sub_entropy_of_pos_lower_bound`, `prop_newaep_of_pos_lower_bound`:
  unconditional and bounded-surprisal proofs of the Un-Equipartition Property for Perplexity and
  asymptotic measure-one typicality.
- `auxIndependent_eq_indep`, `auxIndependent_condDistAt_eq`,
  `auxIndependent_empiricalEntropy_eq`, `auxIndependent_stringLogDev_eq`,
  `auxIndependent_logPerplexity_eval_self`, `auxIndependent_chebyshev`,
  `auxIndependent_chebyshev_seqMeasure`, `auxIndependent_chebyshev_three`,
  `auxIndependent_chebyshev_three_seqMeasure`, `auxIndependent_aep`: properties of the auxiliary
  independent subtree model $M'_{\mathbf{s}}$, Chebyshev concentration at $\alpha \lambda_M$ and
  $\alpha = 3$, and deduction of the auxiliary AEP from `prop_classical_aep2`.

## Source correspondence

- `theory.tex`:
  - Log-deviation vanishing (`theory.tex:138`): `SequentialModel.stringLogDev_sq_le_uniform`,
    `SequentialModel.stringLogDev_tendsto_zero`.
  - Conditional surprisal process (`\label{eq:defln}`, lines 156–160): `surprisalPrefixFn`,
    `surprisalProcess`, `partialSum_surprisalPrefixFn_eq`, `condMean_surprisalPrefixFn_eq`,
    `condMeanSum_surprisalPrefixFn_eq`, `condVarSeq_surprisalPrefixFn_eq`,
    `abs_surprisalPrefixFn_le_of_pos_lower_bound`.
  - Un-Equipartition Property:
    `prob_abs_logPerplexity_sub_empiricalEntropy_gt_le`, `prop_newaep`,
    `prop_newaep_tendstoInMeasure`, `prop_newaep_prefixPMF`, `tendsto_prob_mem_typicalSet`,
    `tendsto_prefixPMF_typicalSet`, `prop_newaep_logb_perplexity`,
    `prop_newaep_of_pos_lower_bound`.
  - Auxiliary independent model and Chebyshev inequality (`\label{sec:informal}`,
    `fig:prob_tree`, lines 178–186): `auxIndependent_condDistAt_eq`,
    `auxIndependent_empiricalEntropy_eq`, `auxIndependent_stringLogDev_eq`,
    `auxIndependent_logPerplexity_eval_self`, `auxIndependent_chebyshev`,
    `auxIndependent_chebyshev_seqMeasure`, `auxIndependent_aep`.
- `llm_experiment.tex`:
  - Three-deviation threshold guarantee (`\label{sec:app}`, line 119):
    `auxIndependent_chebyshev_three`, `auxIndependent_chebyshev_three_seqMeasure`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_13798

/-! ### 1. Uniform Vanishing of String Log-Deviation -/

section StringLogDevVanishing

/-- Uniform finite-alphabet bound on squared string log-deviation:
$\lambda_M(\mathbf{y}_N)^2 \le \frac{|\mathcal{Y}| \cdot 4 / (e \ln 2)^2}{N}$ for $N > 0$. -/
theorem SequentialModel.stringLogDev_sq_le_uniform {𝒴 : Type*} [Fintype 𝒴]
    (M : SequentialModel 𝒴) {N : ℕ} (hN : 0 < N) (y : Fin N → 𝒴) :
    (M.stringLogDev y) ^ 2 ≤
      ((Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2)) / (N : ℝ) := by
  let C : ℝ := (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  rw [M.stringLogDev_sq y]
  have hsum : ∑ k : Fin N, (logDev (M.condDistAt y k)) ^ 2 ≤ (N : ℝ) * C :=
    (Finset.sum_le_sum fun k _ ↦ logDev_sq_le_uniform (M.condDistAt y k)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hC : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * C) = C / (N : ℝ) := by field_simp [hN_pos.ne']
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (sq_nonneg _))).trans_eq hC

/-- String log-deviation $\lambda_M(\mathbf{Y}_N)$ vanishes uniformly as $N \to \infty$ over a
finite dictionary. -/
theorem SequentialModel.stringLogDev_tendsto_zero {𝒴 : Type*} [Fintype 𝒴]
    (M : SequentialModel 𝒴) (ω : ℕ → 𝒴) :
    Tendsto (fun N : ℕ ↦ M.stringLogDev (takePrefix N ω)) atTop (𝓝 0) := by
  let C : ℝ := (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2)
  have hdiv : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 (C * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    simpa [div_eq_mul_inv] using h1
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (C / (N : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (Filter.Eventually.of_forall fun N ↦ M.stringLogDev_nonneg (takePrefix N ω)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact Real.le_sqrt_of_sq_le (M.stringLogDev_sq_le_uniform hN (takePrefix N ω))

end StringLogDevVanishing

/-! ### 2. Conditional Surprisal Process -/

section SurprisalProcess

private lemma init_takePrefix {𝒴 : Type*} (n : ℕ) (ω : ℕ → 𝒴) :
    Fin.init (takePrefix (n + 1) ω) = takePrefix n ω := by
  ext k
  simp [Fin.init, takePrefix_apply]

private lemma takePrefix_last {𝒴 : Type*} (n : ℕ) (ω : ℕ → 𝒴) :
    takePrefix (n + 1) ω (Fin.last n) = ω n := by
  simp [takePrefix_apply]

private lemma condDistAt_takePrefix {𝒴 : Type*} (M : SequentialModel 𝒴) {N : ℕ}
    (ω : ℕ → 𝒴) (k : Fin N) :
    M.condDistAt (takePrefix N ω) k = M.nextDist k.val (takePrefix k.val ω) := by
  rw [SequentialModel.condDistAt_def]
  congr 1
  ext j
  simp [Fin.take_apply, takePrefix_apply]

private lemma sum_fin_eq_sum_range' {N : ℕ} (f : Fin N → ℝ) (g : ℕ → ℝ)
    (hfg : ∀ k : Fin N, f k = g k.val) :
    ∑ k : Fin N, f k = ∑ m ∈ Finset.range N, g m := by
  rw [← Fin.sum_univ_eq_sum_range g N]
  exact Finset.sum_congr rfl fun k _ ↦ hfg k

/-- Prefix surprisal step function
$g_n(\mathbf{y}_{n+1}) = -\log_2 p_{n+1}(y_{n+1} \mid \mathbf{y}_n)$. -/
def surprisalPrefixFn {𝒴 : Type*} (M : SequentialModel 𝒴) (n : ℕ)
    (y : Fin (n + 1) → 𝒴) : ℝ :=
  -Real.logb 2 (M.nextDist n (Fin.init y) (y (Fin.last n))).toReal

/-- Definitional unfolding of `surprisalPrefixFn`. -/
lemma surprisalPrefixFn_def {𝒴 : Type*} (M : SequentialModel 𝒴) :
    surprisalPrefixFn M = fun n y ↦
      -Real.logb 2 (M.nextDist n (Fin.init y) (y (Fin.last n))).toReal := by rfl

/-- Pointwise evaluation of `surprisalPrefixFn`. -/
@[simp] lemma surprisalPrefixFn_apply {𝒴 : Type*} (M : SequentialModel 𝒴) (n : ℕ)
    (y : Fin (n + 1) → 𝒴) :
    surprisalPrefixFn M n y =
      -Real.logb 2 (M.nextDist n (Fin.init y) (y (Fin.last n))).toReal := by rfl

/-- `surprisalPrefixFn` is everywhere nonnegative. -/
theorem surprisalPrefixFn_nonneg {𝒴 : Type*} (M : SequentialModel 𝒴) (n : ℕ)
    (y : Fin (n + 1) → 𝒴) : 0 ≤ surprisalPrefixFn M n y := by
  rw [surprisalPrefixFn_apply, neg_nonneg]
  by_cases h0 : (M.nextDist n (Fin.init y) (y (Fin.last n))).toReal = 0
  · rw [h0, Real.logb_zero]
  · have hpos : 0 < (M.nextDist n (Fin.init y) (y (Fin.last n))).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have hle1 : (M.nextDist n (Fin.init y) (y (Fin.last n))).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    exact Real.logb_nonpos (by norm_num) hpos.le hle1

/-- Conditional surprisal stochastic process
$l_{n+1}(\omega) = -\log_2 p_{n+1}(\omega_n \mid \omega_{<n})$. -/
def surprisalProcess {𝒴 : Type*} (M : SequentialModel 𝒴) : ℕ → (ℕ → 𝒴) → ℝ :=
  seqProcess (surprisalPrefixFn M)

/-- Definitional unfolding of `surprisalProcess`. -/
lemma surprisalProcess_def {𝒴 : Type*} (M : SequentialModel 𝒴) :
    surprisalProcess M = seqProcess (surprisalPrefixFn M) := by rfl

/-- Pointwise evaluation of `surprisalProcess`. -/
@[simp] lemma surprisalProcess_apply {𝒴 : Type*} (M : SequentialModel 𝒴) (n : ℕ) (ω : ℕ → 𝒴) :
    surprisalProcess M n ω = seqProcess (surprisalPrefixFn M) n ω := by rfl

/-- Trajectory evaluation $l_{n+1}(\omega) = -\log_2 p_{n+1}(\omega_n \mid \omega_{<n})$. -/
theorem surprisalProcess_eq_neg_logb {𝒴 : Type*} (M : SequentialModel 𝒴) (n : ℕ)
    (ω : ℕ → 𝒴) :
    surprisalProcess M n ω = -Real.logb 2 (M.nextDist n (takePrefix n ω) (ω n)).toReal := by
  rw [surprisalProcess_apply, seqProcess_apply, surprisalPrefixFn_apply, init_takePrefix,
    takePrefix_last]

/-- Normalized partial sum of `surprisalPrefixFn M` equals `M.logPerplexity (takePrefix N ω)`. -/
theorem partialSum_surprisalPrefixFn_eq {𝒴 : Type*} (M : SequentialModel 𝒴) (N : ℕ)
    (ω : ℕ → 𝒴) :
    (N : ℝ)⁻¹ * partialSum (surprisalPrefixFn M) N ω = M.logPerplexity (takePrefix N ω) := by
  rw [partialSum_apply, SequentialModel.logPerplexity_def, neg_mul, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  symm
  refine (sum_fin_eq_sum_range' _
    (fun m ↦ -Real.logb 2 (M.nextDist m (takePrefix m ω) (ω m)).toReal) fun k ↦ ?_).trans ?_
  · rw [condDistAt_takePrefix, takePrefix_apply]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [seqProcess_apply, surprisalPrefixFn_apply, init_takePrefix, takePrefix_last]

/-- Conditional mean of `surprisalPrefixFn M` at step `n` equals the base-$2$ Shannon entropy
$H_2(p_{n+1}(\cdot \mid \mathbf{Y}_n))$. -/
theorem condMean_surprisalPrefixFn_eq {𝒴 : Type*} [Fintype 𝒴] (M : SequentialModel 𝒴) (n : ℕ)
    (ω : ℕ → 𝒴) :
    condMean M (surprisalPrefixFn M) n ω =
      InformationTheory.pmfEntropyBase 2 (M.nextDist n (takePrefix n ω)) := by
  rw [condMean_apply, ← crossEntropyBase2_self (M.nextDist n (takePrefix n ω)),
    crossEntropyBase2_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [surprisalPrefixFn_apply, Fin.init_snoc, Fin.snoc_last]
  ring

/-- Normalized cumulative conditional mean of `surprisalPrefixFn M` equals
`M.empiricalEntropy (takePrefix N ω)`. -/
theorem condMeanSum_surprisalPrefixFn_eq {𝒴 : Type*} [Fintype 𝒴] (M : SequentialModel 𝒴)
    (N : ℕ) (ω : ℕ → 𝒴) :
    (N : ℝ)⁻¹ * condMeanSum M (surprisalPrefixFn M) N ω =
      M.empiricalEntropy (takePrefix N ω) := by
  rw [condMeanSum_apply, SequentialModel.empiricalEntropy_def]
  congr 1
  simp_rw [condMean_surprisalPrefixFn_eq]
  symm
  exact sum_fin_eq_sum_range' _ _ fun k ↦ by rw [condDistAt_takePrefix]

/-- Conditional variance of `surprisalPrefixFn M` at step `n` equals squared log-deviation
$\lambda(p_{n+1}(\cdot \mid \mathbf{Y}_n))^2$. -/
theorem condVarSeq_surprisalPrefixFn_eq {𝒴 : Type*} [Fintype 𝒴] (M : SequentialModel 𝒴) (n : ℕ)
    (ω : ℕ → 𝒴) :
    condVarSeq M (surprisalPrefixFn M) n ω = (logDev (M.nextDist n (takePrefix n ω))) ^ 2 := by
  rw [condVarSeq_apply, condMean_surprisalPrefixFn_eq, logDev_sq_eq_sum_sub_sq]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [surprisalPrefixFn_apply, Fin.init_snoc, Fin.snoc_last]

/-- Bounded-surprisal estimate: if every nonzero conditional token probability is at least
`c ∈ (0, 1]`, then `|surprisalPrefixFn M n y| ≤ -log_2 c` everywhere. -/
theorem abs_surprisalPrefixFn_le_of_pos_lower_bound {𝒴 : Type*} (M : SequentialModel 𝒴)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hmin : ∀ n (pref : Fin n → 𝒴) (a : 𝒴),
      M.nextDist n pref a ≠ 0 → c ≤ (M.nextDist n pref a).toReal)
    (n : ℕ) (y : Fin (n + 1) → 𝒴) :
    |surprisalPrefixFn M n y| ≤ -Real.logb 2 c := by
  rw [abs_of_nonneg (surprisalPrefixFn_nonneg M n y), surprisalPrefixFn_apply]
  by_cases hp : M.nextDist n (Fin.init y) (y (Fin.last n)) = 0
  · rw [hp, ENNReal.toReal_zero, Real.logb_zero, neg_zero, neg_nonneg]
    exact Real.logb_nonpos (by norm_num) hc0.le hc1
  · have hle := hmin n (Fin.init y) (y (Fin.last n)) hp
    exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hc0 hle)

end SurprisalProcess

/-! ### 3. Un-Equipartition Property for Perplexity -/

section UnEquipartitionProperty

private lemma set_abs_logPerplexity_sub_empiricalEntropy_eq {𝒴 : Type*} [Fintype 𝒴]
    (M : SequentialModel 𝒴) (N : ℕ) (ε : ℝ) :
    {ω : ℕ → 𝒴 | ε < |M.logPerplexity (takePrefix N ω) - M.empiricalEntropy (takePrefix N ω)|} =
      {ω : ℕ → 𝒴 | ε < (N : ℝ)⁻¹ *
        |partialSum (surprisalPrefixFn M) N ω - condMeanSum M (surprisalPrefixFn M) N ω|} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [← partialSum_surprisalPrefixFn_eq M N ω, ← condMeanSum_surprisalPrefixFn_eq M N ω,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]

private lemma condVarSeq_surprisal_le_uniform {𝒴 : Type*} [Fintype 𝒴]
    (M : SequentialModel 𝒴) (n : ℕ) (ω : ℕ → 𝒴) :
    condVarSeq M (surprisalPrefixFn M) n ω ≤
      (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2) := by
  rw [condVarSeq_surprisalPrefixFn_eq]
  exact logDev_sq_le_uniform (M.nextDist n (takePrefix n ω))

/-- Almost every trajectory `ω` has positive prefix probability and therefore strictly positive
perplexity `0 < M.perplexity (takePrefix N ω)` at every horizon `N`. -/
theorem SequentialModel.ae_forall_perplexity_pos {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) :
    ∀ᵐ ω ∂M.seqMeasure, ∀ N : ℕ, 0 < M.perplexity (takePrefix N ω) := by
  filter_upwards [M.ae_forall_prefixPMF_ne_zero] with ω hω N
  rw [M.perplexity_eq_rpow_prefixPMF]
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (hω N) (PMF.apply_ne_top _ _)) _

variable {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Non-asymptotic concentration rate for the Un-Equipartition Property: for any sequential model
`M` over a finite alphabet `𝒴`, $N > 0$, and $\varepsilon > 0$,
$\Pr(|l_M(\mathbf{Y}_N) - h_M(\mathbf{Y}_N)| > \varepsilon) \le \frac{|\mathcal{Y}| \cdot 4 /
(e \ln 2)^2}{N \varepsilon^2}$. -/
theorem prob_abs_logPerplexity_sub_empiricalEntropy_gt_le (M : SequentialModel 𝒴)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    M.seqMeasure {ω | ε < |M.logPerplexity (takePrefix N ω) -
        M.empiricalEntropy (takePrefix N ω)|} ≤
      ENNReal.ofReal
        (((Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2) / (N : ℝ)) / ε ^ 2) := by
  let C : ℝ := (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  rw [set_abs_logPerplexity_sub_empiricalEntropy_eq M N ε]
  refine (meas_gt_partialSum_sub_condMeanSum_le M (surprisalPrefixFn M) N hε).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsum : (∑ m ∈ Finset.range N,
      ∫ ω, condVarSeq M (surprisalPrefixFn M) m ω ∂M.seqMeasure) ≤ (N : ℝ) * C := by
    calc
      (∑ m ∈ Finset.range N, ∫ ω, condVarSeq M (surprisalPrefixFn M) m ω ∂M.seqMeasure)
          ≤ ∑ _m ∈ Finset.range N, C := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hint := integral_mono (integrable_condVarSeq M (surprisalPrefixFn M) m)
              (integrable_const C) (condVarSeq_surprisal_le_uniform M m)
            simpa using hint
      _ = (N : ℝ) * C := by simp
  have hdiv : ((N : ℝ) * C) / ((N : ℝ) ^ 2 * ε ^ 2) = (C / (N : ℝ)) / ε ^ 2 := by
    field_simp [hN_pos.ne', hε.ne']
  exact (div_le_div_of_nonneg_right hsum (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq hdiv

/-- **Un-Equipartition Property for Perplexity**: unconditionally over any finite alphabet `𝒴`,
$\lim_{N \to \infty} \Pr(|l_M(\mathbf{Y}_N) - h_M(\mathbf{Y}_N)| > \varepsilon) = 0$ for every
$\varepsilon > 0$. -/
theorem prop_newaep (M : SequentialModel 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure
      {ω | ε < |M.logPerplexity (takePrefix N ω) - M.empiricalEntropy (takePrefix N ω)|})
      atTop (𝓝 0) := by
  simp_rw [set_abs_logPerplexity_sub_empiricalEntropy_eq]
  exact tendsto_prob_partialSum_sub_condMeanSum_of_condVar_bdd M
    (condVarSeq_surprisal_le_uniform M) hε

/-- **Un-Equipartition Property** (`TendstoInMeasure` form):
$l_M(\mathbf{Y}_N) - h_M(\mathbf{Y}_N) \to 0$ in `M.seqMeasure`-measure. -/
theorem prop_newaep_tendstoInMeasure (M : SequentialModel 𝒴) :
    TendstoInMeasure M.seqMeasure
      (fun (N : ℕ) ω ↦ M.logPerplexity (takePrefix N ω) - M.empiricalEntropy (takePrefix N ω))
      atTop 0 := by
  have hfun : (fun (N : ℕ) ω ↦
      M.logPerplexity (takePrefix N ω) - M.empiricalEntropy (takePrefix N ω)) =
      fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ *
        (partialSum (surprisalPrefixFn M) N ω - condMeanSum M (surprisalPrefixFn M) N ω) := by
    ext N ω
    rw [← partialSum_surprisalPrefixFn_eq M N ω, ← condMeanSum_surprisalPrefixFn_eq M N ω]
    ring
  rw [hfun]
  exact tendstoInMeasure_partialSum_sub_condMeanSum_of_condVar_bdd M
    (condVarSeq_surprisal_le_uniform M)

/-- Finite-prefix `M.prefixPMF N` formulation of the Un-Equipartition Property. -/
theorem prop_newaep_prefixPMF (M : SequentialModel 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (M.prefixPMF N).toMeasure
      {y : Fin N → 𝒴 | ε < |M.logPerplexity y - M.empiricalEntropy y|})
      atTop (𝓝 0) := by
  refine (prop_newaep M hε).congr fun N ↦ ?_
  have hpre : {ω : ℕ → 𝒴 |
      ε < |M.logPerplexity (takePrefix N ω) - M.empiricalEntropy (takePrefix N ω)|} =
      takePrefix N ⁻¹' {y : Fin N → 𝒴 | ε < |M.logPerplexity y - M.empiricalEntropy y|} := rfl
  rw [hpre, ← Measure.map_apply (measurable_takePrefix N) MeasurableSet.of_discrete,
    M.seqMeasure_map_takePrefix N]

/-- Trajectory convergence of the Un-Equipartition Property stated with genuine
$\log_2 \mathrm{perp}_M(\mathbf{Y}_N)$, matching `M.logPerplexity` almost everywhere via
`ae_forall_prefixPMF_ne_zero`. -/
theorem prop_newaep_logb_perplexity (M : SequentialModel 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure
      {ω : ℕ → 𝒴 |
        ε < |Real.logb 2 (M.perplexity (takePrefix N ω)) - M.empiricalEntropy (takePrefix N ω)|})
      atTop (𝓝 0) := by
  refine (prop_newaep M hε).congr fun N ↦ ?_
  have hN : ∀ᵐ ω ∂M.seqMeasure, M.prefixPMF N (takePrefix N ω) ≠ 0 := by
    filter_upwards [M.ae_forall_prefixPMF_ne_zero] with ω hω
    exact hω N
  refine measure_congr ?_
  filter_upwards [hN] with ω hpos
  simp [M.logb_perplexity (takePrefix N ω) hpos]

/-- Asymptotic typicality under `M.seqMeasure`:
$\Pr(\mathbf{Y}_N \in \mathcal{T}_M^N(\varepsilon)) \to 1$ as $N \to \infty$. -/
theorem tendsto_prob_mem_typicalSet (M : SequentialModel 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      M.seqMeasure {ω : ℕ → 𝒴 | takePrefix N ω ∈ M.typicalSet N ε}) atTop (𝓝 1) := by
  have hcompl_zero : Tendsto (fun N : ℕ ↦
      M.seqMeasure {ω : ℕ → 𝒴 | takePrefix N ω ∈ M.typicalSet N ε}ᶜ) atTop (𝓝 0) := by
    have htail := prop_newaep M (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun N ↦ ?_)
    have hzero : M.seqMeasure {ω : ℕ → 𝒴 | M.prefixPMF N (takePrefix N ω) = 0} = 0 := by
      have hae : M.seqMeasure {ω : ℕ → 𝒴 | ¬M.prefixPMF N (takePrefix N ω) ≠ 0} = 0 :=
        ae_iff.1 (by filter_upwards [M.ae_forall_prefixPMF_ne_zero] with ω hω; exact hω N)
      simpa only [not_ne_iff] using hae
    have hsub : {ω : ℕ → 𝒴 | takePrefix N ω ∈ M.typicalSet N ε}ᶜ ⊆
        {ω : ℕ → 𝒴 | M.prefixPMF N (takePrefix N ω) = 0} ∪
          {ω : ℕ → 𝒴 | ε / 2 < |M.logPerplexity (takePrefix N ω) -
            M.empiricalEntropy (takePrefix N ω)|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, SequentialModel.mem_typicalSet_iff,
        not_and, not_lt] at hω
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_cases hpos : M.prefixPMF N (takePrefix N ω) = 0
      · exact Or.inl hpos
      · exact Or.inr (lt_of_lt_of_le (half_lt_self hε) (hω hpos))
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hzero, zero_add]))
  have hcomp_eq : (fun N : ℕ ↦ M.seqMeasure {ω : ℕ → 𝒴 | takePrefix N ω ∈ M.typicalSet N ε}) =
      fun N : ℕ ↦ 1 - M.seqMeasure {ω : ℕ → 𝒴 | takePrefix N ω ∈ M.typicalSet N ε}ᶜ := by
    ext N
    have hm : MeasurableSet {ω : ℕ → 𝒴 | takePrefix N ω ∈ M.typicalSet N ε}ᶜ :=
      ((measurable_takePrefix N) MeasurableSet.of_discrete).compl
    have hcompl := measure_compl hm (measure_ne_top M.seqMeasure _)
    rwa [compl_compl, measure_univ] at hcompl
  rw [hcomp_eq]
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds hcompl_zero (Or.inl ENNReal.one_ne_top)

/-- Asymptotic typical-set probability under `(M.prefixPMF N).toMeasure`:
$\Pr_{\mathbf{Y}_N}(\mathcal{T}_M^N(\varepsilon)) \to 1$ as $N \to \infty$. -/
theorem tendsto_prefixPMF_typicalSet (M : SequentialModel 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (M.prefixPMF N).toMeasure (M.typicalSet N ε : Set (Fin N → 𝒴)))
      atTop (𝓝 1) := by
  refine (tendsto_prob_mem_typicalSet M hε).congr fun N ↦ ?_
  have hpre : {ω : ℕ → 𝒴 | takePrefix N ω ∈ M.typicalSet N ε} =
      takePrefix N ⁻¹' (M.typicalSet N ε : Set (Fin N → 𝒴)) := rfl
  rw [hpre, ← Measure.map_apply (measurable_takePrefix N) MeasurableSet.of_discrete,
    M.seqMeasure_map_takePrefix N]

/-- Convergence in probability of the centered surprisal average
$\frac{1}{N} \sum_{n=0}^{N-1} (l_{n+1} - H_2(p_{n+1}))$ to $0$ under a uniform positive lower
bound on nonzero token probabilities, via `tendsto_prob_partialSum_sub_condMeanSum_of_bdd`. -/
theorem tendsto_prob_surprisal_sub_entropy_of_pos_lower_bound (M : SequentialModel 𝒴)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hmin : ∀ n (pref : Fin n → 𝒴) (a : 𝒴),
      M.nextDist n pref a ≠ 0 → c ≤ (M.nextDist n pref a).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure
      {ω : ℕ → 𝒴 | ε < |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (surprisalProcess M n ω -
          InformationTheory.pmfEntropyBase 2 (M.nextDist n (takePrefix n ω)))|})
      atTop (𝓝 0) := by
  have hbound := tendsto_prob_partialSum_sub_condMeanSum_of_bdd M
    (abs_surprisalPrefixFn_le_of_pos_lower_bound M hc0 hc1 hmin) hε
  refine hbound.congr fun N ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, partialSum_apply, condMeanSum_apply, Finset.sum_sub_distrib,
    surprisalProcess_apply, condMean_surprisalPrefixFn_eq]
  rw [abs_mul, abs_of_nonneg (a := (N : ℝ)⁻¹) (inv_nonneg.2 (Nat.cast_nonneg N))]

/-- Bounded-surprisal proof pathway for the Un-Equipartition Property: assuming every nonzero
conditional token probability is bounded below by `c ∈ (0, 1]`, `|l_M(Y_N) - h_M(Y_N)|` converges
to `0` in probability. -/
theorem prop_newaep_of_pos_lower_bound (M : SequentialModel 𝒴)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hmin : ∀ n (pref : Fin n → 𝒴) (a : 𝒴),
      M.nextDist n pref a ≠ 0 → c ≤ (M.nextDist n pref a).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure
      {ω | ε < |M.logPerplexity (takePrefix N ω) - M.empiricalEntropy (takePrefix N ω)|})
      atTop (𝓝 0) := by
  refine (tendsto_prob_surprisal_sub_entropy_of_pos_lower_bound M hc0 hc1 hmin hε).congr
    fun N ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, mul_sub]
  have h1 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, surprisalProcess M n ω =
      M.logPerplexity (takePrefix N ω) := by
    simpa [partialSum_apply, surprisalProcess_apply] using partialSum_surprisalPrefixFn_eq M N ω
  have h2 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      InformationTheory.pmfEntropyBase 2 (M.nextDist n (takePrefix n ω)) =
      M.empiricalEntropy (takePrefix N ω) := by
    have hcm := condMeanSum_surprisalPrefixFn_eq M N ω
    rw [condMeanSum_apply] at hcm
    simp_rw [condMean_surprisalPrefixFn_eq] at hcm
    exact hcm
  rw [h1, h2]

end UnEquipartitionProperty

/-! ### 4. Auxiliary Independent Model and Chebyshev Deviation Bound -/

section AuxiliaryIndependentModel

/-- `M.auxIndependent s` coincides with `SequentialModel.indep` along the step distributions
`q_n = M.nextDist n (takePrefix n s)`. -/
theorem auxIndependent_eq_indep {𝒴 : Type*} (M : SequentialModel 𝒴) (s : ℕ → 𝒴) :
    M.auxIndependent s = SequentialModel.indep (fun n ↦ M.nextDist n (takePrefix n s)) := by
  ext n pref y
  simp [SequentialModel.auxIndependent_nextDist, takePrefix_def]

/-- Along any prefix `y' : Fin N → 𝒴`, the conditional token distributions of `M.auxIndependent s`
coincide with those of `M` along `takePrefix N s`. -/
@[simp] theorem auxIndependent_condDistAt_eq {𝒴 : Type*} (M : SequentialModel 𝒴) (s : ℕ → 𝒴)
    {N : ℕ} (y' : Fin N → 𝒴) (k : Fin N) :
    (M.auxIndependent s).condDistAt y' k = M.condDistAt (takePrefix N s) k := by
  rw [SequentialModel.condDistAt_def, SequentialModel.auxIndependent_nextDist,
    condDistAt_takePrefix, takePrefix_def]

/-- Empirical entropy under `M.auxIndependent s` is constant across strings `y' : Fin N → 𝒴` and
equals `M.empiricalEntropy (takePrefix N s)`. -/
@[simp] theorem auxIndependent_empiricalEntropy_eq {𝒴 : Type*} [Fintype 𝒴]
    (M : SequentialModel 𝒴) (s : ℕ → 𝒴) {N : ℕ} (y' : Fin N → 𝒴) :
    (M.auxIndependent s).empiricalEntropy y' = M.empiricalEntropy (takePrefix N s) := by
  rw [SequentialModel.empiricalEntropy_def, SequentialModel.empiricalEntropy_def]
  simp_rw [auxIndependent_condDistAt_eq]

/-- String log-deviation under `M.auxIndependent s` is constant across strings `y' : Fin N → 𝒴`
and equals `M.stringLogDev (takePrefix N s)`. -/
@[simp] theorem auxIndependent_stringLogDev_eq {𝒴 : Type*} [Fintype 𝒴]
    (M : SequentialModel 𝒴) (s : ℕ → 𝒴) {N : ℕ} (y' : Fin N → 𝒴) :
    (M.auxIndependent s).stringLogDev y' = M.stringLogDev (takePrefix N s) := by
  rw [SequentialModel.stringLogDev_def, SequentialModel.stringLogDev_def]
  simp_rw [auxIndependent_condDistAt_eq]

/-- Evaluated at the defining string `takePrefix N s`, the log-perplexity under
`M.auxIndependent s` matches `M.logPerplexity (takePrefix N s)`. -/
@[simp] theorem auxIndependent_logPerplexity_eval_self {𝒴 : Type*} (M : SequentialModel 𝒴)
    (s : ℕ → 𝒴) (N : ℕ) :
    (M.auxIndependent s).logPerplexity (takePrefix N s) = M.logPerplexity (takePrefix N s) := by
  rw [SequentialModel.logPerplexity_def, SequentialModel.logPerplexity_def]
  simp_rw [auxIndependent_condDistAt_eq]

private lemma indepAvgEntropy_aux_eq {𝒴 : Type*} [Fintype 𝒴] (M : SequentialModel 𝒴)
    (s : ℕ → 𝒴) (N : ℕ) :
    indepAvgEntropy (fun n ↦ M.nextDist n (takePrefix n s)) N =
      M.empiricalEntropy (takePrefix N s) := by
  rw [indepAvgEntropy_def, SequentialModel.empiricalEntropy_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condDistAt_takePrefix]

section Concentration

variable {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

private lemma integral_sq_auxIndependent (M : SequentialModel 𝒴) (s : ℕ → 𝒴) (N : ℕ) :
    ∫ y, ((M.auxIndependent s).logPerplexity y - M.empiricalEntropy (takePrefix N s)) ^ 2
      ∂((M.auxIndependent s).prefixPMF N).toMeasure =
      (M.stringLogDev (takePrefix N s)) ^ 2 := by
  rw [auxIndependent_eq_indep, ← indepAvgEntropy_aux_eq M s N,
    integral_sq_logPerplexity_sub_indepAvgEntropy, M.stringLogDev_sq (takePrefix N s)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condDistAt_takePrefix]

/-- Chebyshev inequality for the auxiliary independent model $M'_{\mathbf{s}}$: for every
$\alpha > 0$,
$\Pr_{M'_{\mathbf{s}}}(|l_{M'_{\mathbf{s}}}(\mathbf{Y}'_N) - h_M(\mathbf{s}_N)| > \alpha
\lambda_M(\mathbf{s}_N)) \le 1 / \alpha^2$. -/
theorem auxIndependent_chebyshev (M : SequentialModel 𝒴) (s : ℕ → 𝒴) (N : ℕ)
    {α : ℝ} (hα : 0 < α) :
    ((M.auxIndependent s).prefixPMF N).toMeasure
      {y : Fin N → 𝒴 | α * M.stringLogDev (takePrefix N s) <
        |(M.auxIndependent s).logPerplexity y - M.empiricalEntropy (takePrefix N s)|} ≤
      ENNReal.ofReal (1 / α ^ 2) := by
  let μN : Measure (Fin N → 𝒴) := ((M.auxIndependent s).prefixPMF N).toMeasure
  let pN : PMF (Fin N → 𝒴) := (M.auxIndependent s).prefixPMF N
  let lam : ℝ := M.stringLogDev (takePrefix N s)
  let Y : (Fin N → 𝒴) → ℝ :=
    fun y ↦ |(M.auxIndependent s).logPerplexity y - M.empiricalEntropy (takePrefix N s)|
  have hsq : ∫ y, (Y y) ^ 2 ∂μN = lam ^ 2 := by
    have hYsq : (fun y ↦ (Y y) ^ 2) = fun y ↦
        ((M.auxIndependent s).logPerplexity y - M.empiricalEntropy (takePrefix N s)) ^ 2 :=
      funext fun _ ↦ sq_abs _
    rw [hYsq]
    exact integral_sq_auxIndependent M s N
  rcases eq_or_lt_of_le (M.stringLogDev_nonneg (takePrefix N s)) with h0 | hpos
  · have hlam0 : lam = 0 := h0.symm
    have hsum0 : ∑ y : Fin N → 𝒴, (pN y).toReal * (Y y) ^ 2 = 0 := by
      have h0' : ∫ y, (Y y) ^ 2 ∂μN = 0 := by rw [hsq, hlam0, sq, mul_zero]
      rwa [PMF.integral_eq_sum] at h0'
    have hmeas0 : μN {y : Fin N → 𝒴 | α * lam < Y y} = 0 := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
      intro y
      by_cases hy : α * lam < Y y
      · have hposY : 0 < Y y := by linarith [show α * lam = 0 by simp [hlam0]]
        have hterm0 : (pN y).toReal * (Y y) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).1 hsum0 y (Finset.mem_univ y)
        have hp_toReal0 : (pN y).toReal = 0 :=
          (mul_eq_zero.1 hterm0).resolve_right (pow_ne_zero 2 hposY.ne')
        rw [ENNReal.toReal_eq_zero_iff] at hp_toReal0
        have hp0 : pN y = 0 := hp_toReal0.resolve_right (pN.apply_ne_top y)
        dsimp only [pN] at hp0
        simp [hy, hp0]
      · simp [hy]
    rw [show M.stringLogDev (takePrefix N s) = lam from rfl, hmeas0]
    exact zero_le
  · have hlam_pos : 0 < lam := hpos
    have hη : 0 < α * lam := mul_pos hα hlam_pos
    have hcheb := TauCeti.meas_gt_le_div_sq_of_integral_sq_le Integrable.of_finite hsq.le hη
    refine hcheb.trans_eq ?_
    congr 1
    field_simp [hlam_pos.ne', hα.ne']

/-- Trajectory-measure Chebyshev inequality for `M.auxIndependent s`. -/
theorem auxIndependent_chebyshev_seqMeasure (M : SequentialModel 𝒴) (s : ℕ → 𝒴) (N : ℕ)
    {α : ℝ} (hα : 0 < α) :
    (M.auxIndependent s).seqMeasure
      {ω : ℕ → 𝒴 | α * M.stringLogDev (takePrefix N s) <
        |(M.auxIndependent s).logPerplexity (takePrefix N ω) -
          M.empiricalEntropy (takePrefix N s)|} ≤
      ENNReal.ofReal (1 / α ^ 2) := by
  have hpre : {ω : ℕ → 𝒴 | α * M.stringLogDev (takePrefix N s) <
      |(M.auxIndependent s).logPerplexity (takePrefix N ω) -
        M.empiricalEntropy (takePrefix N s)|} =
      takePrefix N ⁻¹' {y : Fin N → 𝒴 | α * M.stringLogDev (takePrefix N s) <
        |(M.auxIndependent s).logPerplexity y - M.empiricalEntropy (takePrefix N s)|} := rfl
  rw [hpre, ← Measure.map_apply (measurable_takePrefix N) MeasurableSet.of_discrete,
    (M.auxIndependent s).seqMeasure_map_takePrefix N]
  exact auxIndependent_chebyshev M s N hα

/-- Three-deviation upper-tail threshold bound for the auxiliary independent model:
$\Pr_{M'_{\mathbf{s}}}(l_{M'_{\mathbf{s}}}(\mathbf{Y}'_N) > h_M(\mathbf{s}_N) +
3 \lambda_M(\mathbf{s}_N)) \le \frac{1}{9}$. -/
theorem auxIndependent_chebyshev_three (M : SequentialModel 𝒴) (s : ℕ → 𝒴) (N : ℕ) :
    ((M.auxIndependent s).prefixPMF N).toMeasure
      {y : Fin N → 𝒴 |
        M.empiricalEntropy (takePrefix N s) + 3 * M.stringLogDev (takePrefix N s) <
          (M.auxIndependent s).logPerplexity y} ≤
      ENNReal.ofReal (1 / 9) := by
  have hsub : {y : Fin N → 𝒴 |
      M.empiricalEntropy (takePrefix N s) + 3 * M.stringLogDev (takePrefix N s) <
        (M.auxIndependent s).logPerplexity y} ⊆
      {y : Fin N → 𝒴 | 3 * M.stringLogDev (takePrefix N s) <
        |(M.auxIndependent s).logPerplexity y - M.empiricalEntropy (takePrefix N s)|} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  refine (measure_mono hsub).trans ?_
  simpa [show (1 : ℝ) / (3 : ℝ) ^ 2 = 1 / 9 by norm_num] using
    auxIndependent_chebyshev M s N (by norm_num : (0 : ℝ) < 3)

/-- Trajectory-measure $3\lambda$ upper-tail threshold bound for `M.auxIndependent s`. -/
theorem auxIndependent_chebyshev_three_seqMeasure (M : SequentialModel 𝒴) (s : ℕ → 𝒴) (N : ℕ) :
    (M.auxIndependent s).seqMeasure
      {ω : ℕ → 𝒴 |
        M.empiricalEntropy (takePrefix N s) + 3 * M.stringLogDev (takePrefix N s) <
          (M.auxIndependent s).logPerplexity (takePrefix N ω)} ≤
      ENNReal.ofReal (1 / 9) := by
  have hpre : {ω : ℕ → 𝒴 |
      M.empiricalEntropy (takePrefix N s) + 3 * M.stringLogDev (takePrefix N s) <
        (M.auxIndependent s).logPerplexity (takePrefix N ω)} =
      takePrefix N ⁻¹' {y : Fin N → 𝒴 |
        M.empiricalEntropy (takePrefix N s) + 3 * M.stringLogDev (takePrefix N s) <
          (M.auxIndependent s).logPerplexity y} := rfl
  rw [hpre, ← Measure.map_apply (measurable_takePrefix N) MeasurableSet.of_discrete,
    (M.auxIndependent s).seqMeasure_map_takePrefix N]
  exact auxIndependent_chebyshev_three M s N

/-- Asymptotic Equipartition Property for the auxiliary independent model $M'_{\mathbf{s}}$,
deduced directly from `prop_classical_aep2`. -/
theorem auxIndependent_aep (M : SequentialModel 𝒴) (s : ℕ → 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (M.auxIndependent s).seqMeasure
      {ω : ℕ → 𝒴 |
        ε < |(M.auxIndependent s).logPerplexity (takePrefix N ω) -
          M.empiricalEntropy (takePrefix N s)|})
      atTop (𝓝 0) := by
  have h := prop_classical_aep2 (fun n ↦ M.nextDist n (takePrefix n s)) hε
  simpa [auxIndependent_eq_indep, indepAvgEntropy_aux_eq] using h

end Concentration

end AuxiliaryIndependentModel

end Papers.arxiv_2405_13798

end
