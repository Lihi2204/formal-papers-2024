module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2402_05300.Formulation

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Online Setting and Sub-Gaussian Concentration for Multi-Player Fair Resource-Sharing Games

Formalization of the online game primitives, Section II Lemma 1
sub-Gaussian random-sample concentration bounds, empirical means, and fixed-horizon UCB
primitives for Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games
with Fair Reward Allocation* (`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.measureReal_subgaussian_avg_ge_sqrt_le`,
  `Papers.arxiv_2402_05300.measureReal_subgaussian_avg_le_neg_sqrt_le`,
  `Papers.arxiv_2402_05300.measureReal_subgaussian_randomAvg_ge_sqrt_le_of_indepSet`,
  `Papers.arxiv_2402_05300.measureReal_subgaussian_randomAvg_ge_sqrt_le_of_indepFun`,
  `Papers.arxiv_2402_05300.measureReal_subgaussian_randomAvg_ge_sqrt_self_le`,
  `Papers.arxiv_2402_05300.measureReal_subgaussian_randomAvg_le_neg_sqrt_self_le`:
  sub-Gaussian concentration bounds for fixed and random sample sizes (Lemma 1).
- `Papers.arxiv_2402_05300.worstCaseRegret`, `Papers.arxiv_2402_05300.pullCount`,
  `Papers.arxiv_2402_05300.empiricalMean`, `Papers.arxiv_2402_05300.empiricalMeanFromTable`,
  `Papers.arxiv_2402_05300.ucbBonus`, `Papers.arxiv_2402_05300.ucbEstimate`,
  `Papers.arxiv_2402_05300.ucbUtility`, `Papers.arxiv_2402_05300.goodEvent`,
  `Papers.arxiv_2402_05300.strictGoodEvent`,
  `Papers.arxiv_2402_05300.measureReal_goodEvent_compl_le`,
  `Papers.arxiv_2402_05300.measureReal_strictGoodEvent_compl_le`:
  worst-case regret $R[T]$, pull counts $n_k[t]$, empirical means $\bar{E}_k[t]$, UCB estimates
  $\tilde{E}_k[t]$, UCB surrogate utility $f_t(\vec{p}, \vec{x})$, good event $A$, and union bound
  $P(A^c) \le 2 T n \delta$.

## Source correspondence

- Section II (`main.tex:145-210`), Lemma 1 (`\label{lemma:chernoff}`, `main.tex:166-178`),
  eqs.–, plus fixed-horizon UCB primitives:
  `sum_integral_onlineUtility_eq`, `worstCaseRegret`, `pullCount`, `empiricalMean`,
  `empiricalMeanFromTable`, `ucbBonus`, `ucbEstimate`, `ucbUtility`,
  `measureReal_subgaussian_avg_ge_sqrt_le`,
  `measureReal_subgaussian_randomAvg_ge_sqrt_le_of_indepFun`,
  `measureReal_subgaussian_randomAvg_ge_sqrt_self_le`,
  `measureReal_subgaussian_randomAvg_le_neg_sqrt_self_le`,
  `measureReal_ucbEstimate_le_le_delta`,
  `measureReal_le_ucbEstimate_sub_two_bonus_le_delta`, `goodEvent`, `strictGoodEvent`,
  `measureReal_goodEvent_compl_le`, `measureReal_strictGoodEvent_compl_le`.

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_05300

/-! ### Section II, Lemma 1: Sub-Gaussian Concentration for Fixed and Random Sample Sizes -/

/-- **Lemma 1, fixed-$g$ helper (Upper tail)**: For a sequence $X_0, X_1, \dots$ of independent
$1$-sub-Gaussian random variables, any $\delta \in (0, 1)$, and any positive sample size
$g \in \mathbb{N}$ ($g \ge 1$),
$P\left(\frac{1}{g} \sum_{i=0}^{g-1} X_i \ge \sqrt{\frac{2 \log(1/\delta)}{g}}\right) \le \delta$.
-/
theorem measureReal_subgaussian_avg_ge_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {g : ℕ} (hg : 0 < g) :
    μ.real {ω | √(2 * Real.log (1 / δ) / (g : ℝ)) ≤
      (1 / (g : ℝ)) * ∑ i ∈ Finset.range g, X i ω} ≤ δ := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_div hδ.1 |>.mpr hδ.2)
  let r : ℝ := √(2 * Real.log (1 / δ) / (g : ℝ))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hε_nonneg : 0 ≤ (g : ℝ) * r := mul_nonneg hg_pos.le hr_nonneg
  have hset : {ω | r ≤ (1 / (g : ℝ)) * ∑ i ∈ Finset.range g, X i ω} =
      {ω | (g : ℝ) * r ≤ ∑ i ∈ Finset.range g, X i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, one_div]
    rw [← div_eq_inv_mul, le_div_iff₀ hg_pos, mul_comm]
  rw [hset]
  have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun h_indep
    (c := 1) (n := g) (fun i _ ↦ h_subG i) hε_nonneg
  refine hhoeff.trans_eq ?_
  have hsq : ((g : ℝ) * r) ^ 2 = 2 * (g : ℝ) * Real.log (1 / δ) := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := hg_pos.ne'; field_simp
  have hexp : -((g : ℝ) * r) ^ 2 / (2 * (g : ℝ) * ((1 : ℝ≥0) : ℝ)) = Real.log δ := by
    rw [hsq, NNReal.coe_one, mul_one, one_div, Real.log_inv]
    have := hg_pos.ne'; field_simp
  rw [hexp, Real.exp_log hδ.1]

/-- **Lemma 1, fixed-$g$ helper (Lower tail)**: For a sequence $X_0, X_1, \dots$ of independent
$1$-sub-Gaussian random variables, any $\delta \in (0, 1)$, and any $g \ge 1$,
$P\left(\frac{1}{g} \sum_{i=0}^{g-1} X_i \le -\sqrt{\frac{2 \log(1/\delta)}{g}}\right) \le \delta$.
-/
theorem measureReal_subgaussian_avg_le_neg_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {g : ℕ} (hg : 0 < g) :
    μ.real {ω | (1 / (g : ℝ)) * ∑ i ∈ Finset.range g, X i ω ≤
      -√(2 * Real.log (1 / δ) / (g : ℝ))} ≤ δ := by
  have h_indep_neg : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_subG_neg : ∀ i, HasSubgaussianMGF (fun ω ↦ -X i ω) 1 μ := fun i ↦ (h_subG i).neg
  have hset : {ω | (1 / (g : ℝ)) * ∑ i ∈ Finset.range g, X i ω ≤
      -√(2 * Real.log (1 / δ) / (g : ℝ))} =
      {ω | √(2 * Real.log (1 / δ) / (g : ℝ)) ≤
        (1 / (g : ℝ)) * ∑ i ∈ Finset.range g, -X i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_subgaussian_avg_ge_sqrt_le h_indep_neg h_subG_neg hδ hg

/-- **Lemma 1, slice-independence helper**: If $G : \Omega \to \mathbb{N}$ is a positive
integer-valued random variable such that each level set $\{G = g\}$ ($g \ge 1$) is measurable and
independent of the threshold event $\{\frac{1}{g} \sum_{i=0}^{g-1} X_i \ge
\sqrt{\frac{2\log(1/\delta)}{g}}\}$, then
$P\left(\frac{1}{G} \sum_{i=0}^{G-1} X_i \ge \sqrt{\frac{2\log(1/\delta)}{G}}\right) \le \delta$.
-/
theorem measureReal_subgaussian_randomAvg_ge_sqrt_le_of_indepSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : Ω → ℕ} (hG_pos : ∀ ω, 0 < G ω)
    (hG_meas : ∀ g : ℕ, 0 < g → MeasurableSet {ω | G ω = g})
    (hG_indep : ∀ g : ℕ, 0 < g → IndepSet {ω | G ω = g}
      {ω | √(2 * Real.log (1 / δ) / (g : ℝ)) ≤
        (1 / (g : ℝ)) * ∑ i ∈ Finset.range g, X i ω} μ) :
    μ.real {ω | √(2 * Real.log (1 / δ) / (G ω : ℝ)) ≤
      (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω} ≤ δ := by
  let A : ℕ → Set Ω := fun g ↦ {ω | G ω = g + 1}
  let B : ℕ → Set Ω := fun g ↦
    {ω | √(2 * Real.log (1 / δ) / ((g + 1 : ℕ) : ℝ)) ≤
      (1 / ((g + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (g + 1), X i ω}
  have hdecomp : {ω | √(2 * Real.log (1 / δ) / (G ω : ℝ)) ≤
      (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω} = ⋃ g : ℕ, (A g ∩ B g) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, A, B]
    constructor
    · intro hω
      refine ⟨G ω - 1, ?_, ?_⟩
      · have := hG_pos ω; omega
      · have hGeq : G ω - 1 + 1 = G ω := Nat.sub_add_cancel (hG_pos ω)
        simpa [hGeq] using hω
    · rintro ⟨g, hg, hB⟩; simpa [hg] using hB
  have hB_le : ∀ g : ℕ, μ (B g) ≤ ENNReal.ofReal δ := fun g ↦ by
    have hreal := measureReal_subgaussian_avg_ge_sqrt_le h_indep h_subG hδ (Nat.succ_pos g)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B g))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hAB_le : ∀ g : ℕ, μ (A g ∩ B g) ≤ μ (A g) * ENNReal.ofReal δ := fun g ↦ by
    rw [(hG_indep (g + 1) (Nat.succ_pos g)).measure_inter_eq_mul]
    gcongr
    exact hB_le g
  have hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_iff]
    rintro ω ⟨h1, h2⟩
    simp only [A, Set.mem_ofPred_eq] at h1 h2
    omega
  have htsum_A : ∑' g : ℕ, μ (A g) ≤ 1 := by
    rw [← measure_iUnion hdisj (fun g ↦ hG_meas (g + 1) (Nat.succ_pos g))]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  have hμ_le : μ {ω | √(2 * Real.log (1 / δ) / (G ω : ℝ)) ≤
      (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω} ≤ ENNReal.ofReal δ := by
    rw [hdecomp]
    calc μ (⋃ g : ℕ, A g ∩ B g)
        ≤ ∑' g : ℕ, μ (A g ∩ B g) := measure_iUnion_le _
      _ ≤ ∑' g : ℕ, (μ (A g) * ENNReal.ofReal δ) := tsum_le_tsum hAB_le
      _ = (∑' g : ℕ, μ (A g)) * ENNReal.ofReal δ := ENNReal.tsum_mul_right
      _ ≤ 1 * ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal δ := one_mul _
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hδ.1.le hμ_le

/-- **Lemma 1, independent-$G$ helper (Upper tail)**: If $G : \Omega \to
\mathbb{N}$ is a measurable positive random variable independent of the process
$\omega \mapsto (X_i(\omega))_{i \in \mathbb{N}}$, then
$P\left(\frac{1}{G} \sum_{i=0}^{G-1} X_i \ge \sqrt{\frac{2\log(1/\delta)}{G}}\right) \le \delta$.
-/
theorem measureReal_subgaussian_randomAvg_ge_sqrt_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : Ω → ℕ} (hG_pos : ∀ ω, 0 < G ω) (hG_meas : Measurable G)
    (hGX_indep : IndepFun G (fun ω (i : ℕ) ↦ X i ω) μ) :
    μ.real {ω | √(2 * Real.log (1 / δ) / (G ω : ℝ)) ≤
      (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω} ≤ δ := by
  refine measureReal_subgaussian_randomAvg_ge_sqrt_le_of_indepSet h_indep h_subG hδ hG_pos
    (fun g _ ↦ hG_meas (measurableSet_singleton g)) (fun g _ ↦ ?_)
  let S : Set (ℕ → ℝ) :=
    {f | √(2 * Real.log (1 / δ) / (g : ℝ)) ≤ (1 / (g : ℝ)) * ∑ i ∈ Finset.range g, f i}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
  exact Indep.indepSet_of_measurableSet hGX_indep
    ⟨{g}, measurableSet_singleton g, rfl⟩ ⟨S, hS_meas, rfl⟩

/-- **Lemma 1, independent-$G$ helper (Lower tail)**: If $G : \Omega \to
\mathbb{N}$ is a measurable positive random variable independent of the process
$\omega \mapsto (X_i(\omega))_{i \in \mathbb{N}}$, then
$P\left(\frac{1}{G} \sum_{i=0}^{G-1} X_i \le -\sqrt{\frac{2\log(1/\delta)}{G}}\right) \le \delta$.
-/
theorem measureReal_subgaussian_randomAvg_le_neg_sqrt_le_of_indepFun {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_subG : ∀ i, HasSubgaussianMGF (X i) 1 μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {G : Ω → ℕ} (hG_pos : ∀ ω, 0 < G ω)
    (hG_meas : Measurable G) (hGX_indep : IndepFun G (fun ω (i : ℕ) ↦ X i ω) μ) :
    μ.real {ω | (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω ≤
      -√(2 * Real.log (1 / δ) / (G ω : ℝ))} ≤ δ := by
  have h_indep_neg : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_subG_neg : ∀ i, HasSubgaussianMGF (fun ω ↦ -X i ω) 1 μ := fun i ↦ (h_subG i).neg
  have hGX_neg : IndepFun G (fun ω (i : ℕ) ↦ -X i ω) μ :=
    hGX_indep.comp measurable_id (Measurable.of_eval fun i ↦ (measurable_pi_apply i).neg)
  have hset : {ω | (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω ≤
      -√(2 * Real.log (1 / δ) / (G ω : ℝ))} =
      {ω | √(2 * Real.log (1 / δ) / (G ω : ℝ)) ≤
        (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), -X i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_subgaussian_randomAvg_ge_sqrt_le_of_indepFun h_indep_neg h_subG_neg hδ hG_pos
    hG_meas hGX_neg

/-- Telescoping partial sum identity $\sum_{g=0}^{N-1} \frac{1}{(g+1)(g+2)} = 1 - \frac{1}{N+1}$
used in the proof of Lemma 1. -/
private theorem sum_range_inv_succ_mul_succ_add_one (N : ℕ) :
    ∑ g ∈ Finset.range N, (1 / (((g + 1 : ℕ) : ℝ) * (((g + 1 : ℕ) : ℝ) + 1))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (((N + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **Lemma 1 (Upper tail for arbitrary dependent $G$)**: For any positive integer-valued
random variable $G : \Omega \to \mathbb{N}$ (possibly dependent on $X$) and $\delta \in (0, 1)$,
$P\left(\frac{1}{G} \sum_{i=0}^{G-1} X_i \ge \sqrt{\frac{2\log(G(G+1)/\delta)}{G}}\right) \le
\delta$. -/
theorem measureReal_subgaussian_randomAvg_ge_sqrt_self_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : Ω → ℕ} (hG_pos : ∀ ω, 0 < G ω) :
    μ.real {ω | √(2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) ≤
      (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω} ≤ δ := by
  have hδ_pos : 0 < δ := hδ.1
  let δg : ℕ → ℝ := fun g ↦ δ / (((g + 1 : ℕ) : ℝ) * (((g + 1 : ℕ) : ℝ) + 1))
  let C : ℕ → Set Ω := fun g ↦
    {ω | √(2 * Real.log (1 / δg g) / ((g + 1 : ℕ) : ℝ)) ≤
      (1 / ((g + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (g + 1), X i ω}
  have hsub : {ω | √(2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) ≤
      (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω} ⊆ ⋃ g : ℕ, C g := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, C, δg] at hω ⊢
    refine ⟨G ω - 1, ?_⟩
    have hGeq : G ω - 1 + 1 = G ω := Nat.sub_add_cancel (hG_pos ω)
    rw [hGeq, one_div_div]
    exact hω
  have hδg_mem : ∀ g : ℕ, δg g ∈ Set.Ioo (0 : ℝ) 1 := fun g ↦ by
    have hden_gt_one : (1 : ℝ) < ((g + 1 : ℕ) : ℝ) * (((g + 1 : ℕ) : ℝ) + 1) := by
      have : (1 : ℝ) ≤ ((g + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos g)
      nlinarith
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by linarith)]
    exact hδ.2.trans hden_gt_one
  have hC_le : ∀ g : ℕ, μ (C g) ≤ ENNReal.ofReal (δg g) := fun g ↦ by
    have hreal :=
      measureReal_subgaussian_avg_ge_sqrt_le h_indep h_subG (hδg_mem g) (Nat.succ_pos g)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (C g))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum_δg : ∀ N : ℕ, ∑ g ∈ Finset.range N, δg g ≤ δ := fun N ↦ by
    have heq : ∑ g ∈ Finset.range N, δg g =
        δ * ∑ g ∈ Finset.range N, (1 / (((g + 1 : ℕ) : ℝ) * (((g + 1 : ℕ) : ℝ) + 1))) := by
      simp only [δg, div_eq_mul_inv, one_mul, Finset.mul_sum]
    rw [heq, sum_range_inv_succ_mul_succ_add_one N]
    have hinv_nonneg : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    nlinarith [hδ.1]
  have htsum_δg : ∑' g : ℕ, ENNReal.ofReal (δg g) ≤ ENNReal.ofReal δ := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ (hδg_mem g).1.le)]
    exact ENNReal.ofReal_le_ofReal (hsum_δg N)
  have hμ_le : μ {ω | √(2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) ≤
      (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω} ≤ ENNReal.ofReal δ :=
    ((measure_mono hsub).trans (measure_iUnion_le C)).trans
      ((tsum_le_tsum hC_le).trans htsum_δg)
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hδ.1.le hμ_le

/-- **Lemma 1 (Lower tail for arbitrary dependent $G$)**: For any positive integer-valued
random variable $G : \Omega \to \mathbb{N}$ (possibly dependent on $X$) and $\delta \in (0, 1)$,
$P\left(\frac{1}{G} \sum_{i=0}^{G-1} X_i \le -\sqrt{\frac{2\log(G(G+1)/\delta)}{G}}\right) \le
\delta$. -/
theorem measureReal_subgaussian_randomAvg_le_neg_sqrt_self_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : Ω → ℕ} (hG_pos : ∀ ω, 0 < G ω) :
    μ.real {ω | (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω ≤
      -√(2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ))} ≤ δ := by
  have h_indep_neg : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_subG_neg : ∀ i, HasSubgaussianMGF (fun ω ↦ -X i ω) 1 μ := fun i ↦ (h_subG i).neg
  have hset : {ω | (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), X i ω ≤
      -√(2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ))} =
      {ω | √(2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) ≤
        (1 / (G ω : ℝ)) * ∑ i ∈ Finset.range (G ω), -X i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_subgaussian_randomAvg_ge_sqrt_self_le h_indep_neg h_subG_neg hδ hG_pos

/-! ### Section II: Online Game Setup, Pull Counts, Empirical Means, UCB Estimates, and Good
Event $A$ -/

/-- Cumulative expected utility identity (11) across a horizon of $T$ time slots: when at each slot
$t < T$ the single-slot expected utility equals $\mathbb{E}[f(\vec{p}[t], \vec{X}[t])]$, the
cumulative expected utility across $t \in \{0, \dots, T-1\}$ equals
$\sum_{t=0}^{T-1} \mathbb{E}[f(\vec{p}[t], \vec{X}[t])]$. -/
theorem sum_integral_onlineUtility_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n T : ℕ} {W : ℕ → Ω → Fin n → ℝ} {α X : ℕ → Ω → Fin n → ℕ}
    {E : Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hslot : ∀ t < T,
      (∫ ω, realizedUtility (W t ω) (α t ω) (X t ω) ∂μ) =
        ∫ ω, expectedUtility E (p t ω) (X t ω) ∂μ) :
    (∑ t ∈ Finset.range T, ∫ ω, realizedUtility (W t ω) (α t ω) (X t ω) ∂μ) =
      ∑ t ∈ Finset.range T, ∫ ω, expectedUtility E (p t ω) (X t ω) ∂μ :=
  Finset.sum_congr rfl fun t ht ↦ hslot t (Finset.mem_range.mp ht)

/-- Worst-case regret $R[T] = \sum_{t=0}^{T-1} \left(f^{\mathrm{maximin}} -
\mathbb{E}[f^{\mathrm{worst}}(\vec{p}[t])]\right)$ over a horizon of $T$ time slots. -/
noncomputable def worstCaseRegret {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m r T : ℕ) (E : Fin n → ℝ) (p : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ t ∈ Finset.range T, (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ)

theorem worstCaseRegret_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m r T : ℕ) (E : Fin n → ℝ) (p : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    worstCaseRegret μ m r T E p =
      ∑ t ∈ Finset.range T, (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ) := rfl

theorem worstCaseRegret_eq_mul_sub_sum {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m r T : ℕ) (E : Fin n → ℝ) (p : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    worstCaseRegret μ m r T E p =
      (T : ℝ) * maximinUtility m r E -
        ∑ t ∈ Finset.range T, ∫ ω, worstCaseUtility m r E (p t ω) ∂μ := by
  simp [worstCaseRegret, Finset.sum_sub_distrib]

/-- Pull count $n_k[t] = \sum_{\tau=0}^{t-1} \alpha_k[\tau]$ recording the number of times player
$A_1$ selects resource $k$ prior to time slot $t$. -/
def pullCount {n : ℕ} (α : ℕ → Fin n → ℕ) (t : ℕ) (k : Fin n) : ℕ :=
  ∑ τ ∈ Finset.range t, α τ k

theorem pullCount_def {n : ℕ} (α : ℕ → Fin n → ℕ) (t : ℕ) (k : Fin n) :
    pullCount α t k = ∑ τ ∈ Finset.range t, α τ k := rfl

@[simp, grind =] theorem pullCount_zero {n : ℕ} (α : ℕ → Fin n → ℕ) (k : Fin n) :
    pullCount α 0 k = 0 := by simp [pullCount]

@[simp, grind =] theorem pullCount_succ {n : ℕ} (α : ℕ → Fin n → ℕ) (t : ℕ) (k : Fin n) :
    pullCount α (t + 1) k = pullCount α t k + α t k :=
  Finset.sum_range_succ (fun τ ↦ α τ k) t

theorem pullCount_mono {n : ℕ} (α : ℕ → Fin n → ℕ) (k : Fin n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pullCount α t₁ k ≤ pullCount α t₂ k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem pullCount_le_of_mem_actionSet {n r : ℕ} {α : ℕ → Fin n → ℕ} {t : ℕ}
    (hα : ∀ τ < t, α τ ∈ actionSet n 1 r) (k : Fin n) :
    pullCount α t k ≤ t := by
  calc pullCount α t k = ∑ τ ∈ Finset.range t, α τ k := rfl
    _ ≤ ∑ _τ ∈ Finset.range t, 1 :=
        Finset.sum_le_sum fun τ hτ ↦ (hα τ (Finset.mem_range.mp hτ)).1 k
    _ = t := by simp

theorem sum_pullCount_eq_of_mem_actionSet {n r : ℕ} {α : ℕ → Fin n → ℕ} {T : ℕ}
    (hα : ∀ τ < T, α τ ∈ actionSet n 1 r) :
    ∑ k : Fin n, pullCount α T k = T * r := by
  unfold pullCount
  rw [Finset.sum_comm]
  calc ∑ τ ∈ Finset.range T, ∑ k : Fin n, α τ k
      = ∑ _τ ∈ Finset.range T, 1 * r :=
        Finset.sum_congr rfl fun τ hτ ↦ (hα τ (Finset.mem_range.mp hτ)).2
    _ = T * r := by simp

/-- Empirical mean reward $\bar{E}_k[t] = \frac{1}{\max(1, n_k[t])} \sum_{\tau=0}^{t-1}
\alpha_k[\tau] W_k[\tau]$ of resource $k$ before time slot $t$. -/
noncomputable def empiricalMean {n : ℕ} (α : ℕ → Fin n → ℕ) (W : ℕ → Fin n → ℝ)
    (t : ℕ) (k : Fin n) : ℝ :=
  (1 / ((max 1 (pullCount α t k) : ℕ) : ℝ)) *
    ∑ τ ∈ Finset.range t, (α τ k : ℝ) * W τ k

theorem empiricalMean_def {n : ℕ} (α : ℕ → Fin n → ℕ) (W : ℕ → Fin n → ℝ)
    (t : ℕ) (k : Fin n) :
    empiricalMean α W t k =
      (1 / ((max 1 (pullCount α t k) : ℕ) : ℝ)) *
        ∑ τ ∈ Finset.range t, (α τ k : ℝ) * W τ k := rfl

@[simp] theorem empiricalMean_zero {n : ℕ} (α : ℕ → Fin n → ℕ) (W : ℕ → Fin n → ℝ)
    (k : Fin n) : empiricalMean α W 0 k = 0 := by simp [empiricalMean]

/-- Reward-table representation $\bar{E}_k[t] = \frac{1}{\max(1, N)} \sum_{\tau=0}^{N-1}
\tilde{W}_k[\tau]$ when resource $k$ has been pulled $N = n_k[t]$ times. -/
noncomputable def empiricalMeanFromTable (N : ℕ) (Wtilde : ℕ → ℝ) : ℝ :=
  (1 / ((max 1 N : ℕ) : ℝ)) * ∑ τ ∈ Finset.range N, Wtilde τ

theorem empiricalMeanFromTable_def (N : ℕ) (Wtilde : ℕ → ℝ) :
    empiricalMeanFromTable N Wtilde =
      (1 / ((max 1 N : ℕ) : ℝ)) * ∑ τ ∈ Finset.range N, Wtilde τ := rfl

@[simp] theorem empiricalMeanFromTable_zero (Wtilde : ℕ → ℝ) :
    empiricalMeanFromTable 0 Wtilde = 0 := by simp [empiricalMeanFromTable]

theorem empiricalMeanFromTable_add_const {N : ℕ} (hN : 0 < N) (E : ℝ) (η : ℕ → ℝ) :
    empiricalMeanFromTable N (fun τ ↦ E + η τ) =
      E + (1 / ((max 1 N : ℕ) : ℝ)) * ∑ τ ∈ Finset.range N, η τ := by
  have hmax : max 1 N = N := Nat.max_eq_right hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold empiricalMeanFromTable
  rw [hmax, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
  congr 1
  have := hN_pos.ne'; field_simp

/-- Upper confidence bonus $\sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, N)}}$ for horizon $T$,
confidence parameter $\delta$, and pull count $N = n_k[t]$. -/
noncomputable def ucbBonus (T : ℕ) (δ : ℝ) (N : ℕ) : ℝ :=
  √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ) / ((max 1 N : ℕ) : ℝ))

theorem ucbBonus_def (T : ℕ) (δ : ℝ) (N : ℕ) :
    ucbBonus T δ N = √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ) / ((max 1 N : ℕ) : ℝ)) := rfl

@[simp] theorem ucbBonus_zero (T : ℕ) (δ : ℝ) :
    ucbBonus T δ 0 = √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) := by
  simp [ucbBonus]

theorem ucbBonus_nonneg (T : ℕ) (δ : ℝ) (N : ℕ) : 0 ≤ ucbBonus T δ N :=
  Real.sqrt_nonneg _

theorem ucbBonus_pos {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    0 < ucbBonus T δ N := by
  unfold ucbBonus
  apply Real.sqrt_pos.mpr
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hnum : (1 : ℝ) < (T : ℝ) * ((T : ℝ) + 1) / δ := by
    rw [ one_lt_div hδ.1 ]
    linarith [hδ.2, show (2 : ℝ) ≤ (T : ℝ) * ((T : ℝ) + 1) by nlinarith]
  have hlog : 0 < Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ) := Real.log_pos hnum
  have hden : (0 : ℝ) < ((max 1 N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem ucbBonus_le_ucbBonus_zero (T : ℕ) (δ : ℝ) (N : ℕ) :
    ucbBonus T δ N ≤ ucbBonus T δ 0 := by
  by_cases hlog : 0 ≤ Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)
  · unfold ucbBonus
    apply Real.sqrt_le_sqrt
    have hmax : (1 : ℝ) ≤ ((max 1 N : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 N)
    simpa using div_le_self (by positivity) hmax
  · push Not at hlog
    have hden : (0 : ℝ) < ((max 1 N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ) / ((max 1 N : ℕ) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    have h2 : 2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ) ≤ 0 := by linarith
    rw [ucbBonus_def, ucbBonus_zero, Real.sqrt_eq_zero_of_nonpos h1,
      Real.sqrt_eq_zero_of_nonpos h2]

/-- UCB reward estimate $\tilde{E}_k[t] = \bar{E}_k[t] +
\sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, n_k[t])}}$. -/
noncomputable def ucbEstimate (Ebar : ℝ) (T : ℕ) (δ : ℝ) (N : ℕ) : ℝ :=
  Ebar + ucbBonus T δ N

theorem ucbEstimate_def (Ebar : ℝ) (T : ℕ) (δ : ℝ) (N : ℕ) :
    ucbEstimate Ebar T δ N = Ebar + ucbBonus T δ N := rfl

@[simp] theorem ucbEstimate_zero (T : ℕ) (δ : ℝ) :
    ucbEstimate 0 T δ 0 = √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) := by
  simp [ucbEstimate]

/-- Zero-pull upper confidence bound (`\label{eqn:e_k_tile_e_up}`, weak form): when $n_k[t] = 0$,
$E_k \le C$, and $C \le \sqrt{2 \log(T(T+1)/\delta)}$, we have $E_k \le \tilde{E}_k[t]$. -/
theorem ucbEstimate_zero_ge {Ek C : ℝ} {T : ℕ} {δ : ℝ}
    (hEk : Ek ≤ C) (hC : C ≤ √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ))) :
    Ek ≤ ucbEstimate 0 T δ 0 := by
  rw [ucbEstimate_zero]; exact hEk.trans hC

/-- Zero-pull upper confidence bound (`\label{eqn:e_k_tile_e_up}`, strict form): when $n_k[t] = 0$
and $E_k \le C < \sqrt{2 \log(T(T+1)/\delta)}$ (for instance when
$C \le \sqrt{\log(T(T+1)/\delta)}$ with $T \ge 1$ and $\delta \in (0, 1)$), we have
$E_k < \tilde{E}_k[t]$. -/
theorem ucbEstimate_zero_gt {Ek C : ℝ} {T : ℕ} {δ : ℝ} (hT : 0 < T)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hEk : Ek ≤ C)
    (hC : C ≤ √(Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ))) :
    Ek < ucbEstimate 0 T δ 0 := by
  rw [ucbEstimate_zero]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hnum : (1 : ℝ) < (T : ℝ) * ((T : ℝ) + 1) / δ := by
    rw [one_lt_div hδ.1]
    linarith [hδ.2, show (2 : ℝ) ≤ (T : ℝ) * ((T : ℝ) + 1) by nlinarith]
  have hlog : 0 < Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ) := Real.log_pos hnum
  have hlt : √(Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) <
      √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) :=
    Real.sqrt_lt_sqrt hlog.le (by linarith)
  exact (hEk.trans hC).trans_lt hlt

/-- Zero-pull lower confidence bound (`\label{eqn:e_k_tile_e_lp}`, strict form): when $n_k[t] = 0$,
$0 \le E_k$, $T \ge 1$, and $\delta \in (0, 1)$, we have
$\tilde{E}_k[t] - 2 \sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, n_k[t])}} < E_k$. -/
theorem ucbEstimate_zero_sub_two_bonus_lt {Ek : ℝ} {T : ℕ} {δ : ℝ}
    (hEk : 0 ≤ Ek) (hT : 0 < T) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ucbEstimate 0 T δ 0 - 2 * ucbBonus T δ 0 < Ek := by
  have hpos : 0 < ucbBonus T δ 0 := ucbBonus_pos hT hδ 0
  unfold ucbEstimate
  linarith

/-- Zero-pull lower confidence bound (`\label{eqn:e_k_tile_e_lp}`, weak form): when $n_k[t] = 0$
and $0 \le E_k$, we have
$\tilde{E}_k[t] - 2 \sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, n_k[t])}} \le E_k$. -/
theorem ucbEstimate_zero_sub_two_bonus_le {Ek : ℝ} (T : ℕ) (δ : ℝ) (hEk : 0 ≤ Ek) :
    ucbEstimate 0 T δ 0 - 2 * ucbBonus T δ 0 ≤ Ek := by
  have hnn : 0 ≤ ucbBonus T δ 0 := ucbBonus_nonneg T δ 0
  unfold ucbEstimate
  linarith

/-- UCB surrogate utility function $f_t(\vec{p}, \vec{x}) = \sum_{k=1}^n \frac{\tilde{E}_k[t]
p_k}{1 + x_k}$ at time slot $t$. -/
noncomputable def ucbUtility {n : ℕ} (Etilde : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : ℝ :=
  expectedUtility Etilde p x

theorem ucbUtility_def {n : ℕ} (Etilde : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : ucbUtility Etilde p x = expectedUtility Etilde p x := rfl

/-- Concentration inequality: for $1$-sub-Gaussian reward noises
$\eta_\tau = \tilde{W}_k[\tau] - E_k$ and any random pull count $N(\omega) \le T$ ($T \ge 1$),
$P\left(\frac{1}{\max(1, N)} \sum_{\tau=0}^{\max(1, N)-1} (\tilde{W}_k[\tau] - E_k) \ge
\sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, N)}}\right) \le \delta$. -/
theorem measureReal_tableAvg_sub_ge_ucbBonus_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : ℕ → Ω → ℝ} (h_indep : iIndepFun η μ)
    (h_subG : ∀ τ, HasSubgaussianMGF (η τ) 1 μ) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {N : Ω → ℕ} (hN_le : ∀ ω, N ω ≤ T) :
    μ.real {ω | ucbBonus T δ (N ω) ≤
      (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), η τ ω} ≤ δ := by
  have hδ_pos : 0 < δ := hδ.1
  let G : Ω → ℕ := fun ω ↦ max 1 (N ω)
  have hG_pos : ∀ ω, 0 < G ω := fun _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hG_le : ∀ ω, G ω ≤ T := fun ω ↦ max_le (Nat.succ_le_of_lt hT) (hN_le ω)
  have hsub : {ω | ucbBonus T δ (N ω) ≤
      (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), η τ ω} ⊆
      {ω | √(2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) ≤
        (1 / (G ω : ℝ)) * ∑ τ ∈ Finset.range (G ω), η τ ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, ucbBonus, G] at hω ⊢
    refine (Real.sqrt_le_sqrt ?_).trans hω
    have hG_real_pos : (0 : ℝ) < (G ω : ℝ) := Nat.cast_pos.mpr (hG_pos ω)
    have hGT : (G ω : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (hG_le ω)
    have hprod_pos : 0 < (G ω : ℝ) * ((G ω : ℝ) + 1) / δ := by positivity
    have hprod_le : (G ω : ℝ) * ((G ω : ℝ) + 1) / δ ≤ (T : ℝ) * ((T : ℝ) + 1) / δ := by
      apply div_le_div_of_nonneg_right _ hδ.1.le
      nlinarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log hprod_pos hprod_le) zero_le_two) hG_real_pos.le
  exact (measureReal_mono hsub).trans
    (measureReal_subgaussian_randomAvg_ge_sqrt_self_le h_indep h_subG hδ hG_pos)

/-- Concentration inequality: for $1$-sub-Gaussian reward noises
$\eta_\tau = \tilde{W}_k[\tau] - E_k$ and any random pull count $N(\omega) \le T$ ($T \ge 1$),
$P\left(\frac{1}{\max(1, N)} \sum_{\tau=0}^{\max(1, N)-1} (\tilde{W}_k[\tau] - E_k) \le
-\sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, N)}}\right) \le \delta$. -/
theorem measureReal_tableAvg_sub_le_neg_ucbBonus_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : ℕ → Ω → ℝ} (h_indep : iIndepFun η μ)
    (h_subG : ∀ τ, HasSubgaussianMGF (η τ) 1 μ) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {N : Ω → ℕ} (hN_le : ∀ ω, N ω ≤ T) :
    μ.real {ω | (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), η τ ω ≤
      -ucbBonus T δ (N ω)} ≤ δ := by
  have h_indep_neg : iIndepFun (fun τ ω ↦ -η τ ω) μ :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_subG_neg : ∀ τ, HasSubgaussianMGF (fun ω ↦ -η τ ω) 1 μ := fun τ ↦ (h_subG τ).neg
  have hset : {ω | (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), η τ ω ≤
      -ucbBonus T δ (N ω)} =
      {ω | ucbBonus T δ (N ω) ≤
        (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), -η τ ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_tableAvg_sub_ge_ucbBonus_le_delta h_indep_neg h_subG_neg hT hδ hN_le

/-- Lower tail bound (`\label{eqn:low_bnd}`, weak inequality): when $E_k <
\sqrt{2 \log(T(T+1)/\delta)}$ and $N(\omega) \le T$, the probability that
$\tilde{E}_k[t] \le E_k$ is at most $\delta$. -/
theorem measureReal_ucbEstimate_le_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : ℕ → Ω → ℝ} (h_indep : iIndepFun η μ)
    (h_subG : ∀ τ, HasSubgaussianMGF (η τ) 1 μ) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {Ek : ℝ}
    (hEk : Ek < √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)))
    {N : Ω → ℕ} (hN_le : ∀ ω, N ω ≤ T) :
    μ.real {ω | ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) ≤ Ek} ≤ δ := by
  have hsub : {ω | ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) ≤ Ek} ⊆
      {ω | (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), η τ ω ≤
        -ucbBonus T δ (N ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rcases Nat.eq_zero_or_pos (N ω) with hN0 | hN_pos
    · rw [hN0, empiricalMeanFromTable_zero, ucbEstimate_zero] at hω
      exact False.elim (not_le.mpr hEk hω)
    · rw [ucbEstimate_def, empiricalMeanFromTable_add_const hN_pos, Nat.max_eq_right hN_pos] at hω
      rw [Nat.max_eq_right hN_pos]
      linarith
  exact (measureReal_mono hsub).trans
    (measureReal_tableAvg_sub_le_neg_ucbBonus_le_delta h_indep h_subG hT hδ hN_le)

/-- Lower tail bound (`\label{eqn:low_bnd}`, strict inequality): when $E_k \le
\sqrt{2 \log(T(T+1)/\delta)}$ and $N(\omega) \le T$, the probability that
$\tilde{E}_k[t] < E_k$ is at most $\delta$. -/
theorem measureReal_ucbEstimate_lt_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : ℕ → Ω → ℝ} (h_indep : iIndepFun η μ)
    (h_subG : ∀ τ, HasSubgaussianMGF (η τ) 1 μ) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {Ek : ℝ}
    (hEk : Ek ≤ √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)))
    {N : Ω → ℕ} (hN_le : ∀ ω, N ω ≤ T) :
    μ.real {ω | ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) < Ek} ≤ δ := by
  have hsub : {ω | ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) < Ek} ⊆
      {ω | (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), η τ ω ≤
        -ucbBonus T δ (N ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rcases Nat.eq_zero_or_pos (N ω) with hN0 | hN_pos
    · rw [hN0, empiricalMeanFromTable_zero, ucbEstimate_zero] at hω
      exact False.elim (not_lt.mpr hEk hω)
    · rw [ucbEstimate_def, empiricalMeanFromTable_add_const hN_pos, Nat.max_eq_right hN_pos] at hω
      rw [Nat.max_eq_right hN_pos]
      linarith
  exact (measureReal_mono hsub).trans
    (measureReal_tableAvg_sub_le_neg_ucbBonus_le_delta h_indep h_subG hT hδ hN_le)

/-- Upper tail bound (`\label{eqn:up_bnd}`, weak inequality): when $0 \le E_k$ and
$N(\omega) \le T$, the probability that
$E_k \le \tilde{E}_k[t] - 2 \sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, N)}}$ is at most $\delta$. -/
theorem measureReal_le_ucbEstimate_sub_two_bonus_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : ℕ → Ω → ℝ} (h_indep : iIndepFun η μ)
    (h_subG : ∀ τ, HasSubgaussianMGF (η τ) 1 μ) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {Ek : ℝ} (hEk : 0 ≤ Ek)
    {N : Ω → ℕ} (hN_le : ∀ ω, N ω ≤ T) :
    μ.real {ω | Ek ≤ ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) - 2 * ucbBonus T δ (N ω)} ≤ δ := by
  have hsub : {ω | Ek ≤ ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) - 2 * ucbBonus T δ (N ω)} ⊆
      {ω | ucbBonus T δ (N ω) ≤
        (1 / ((max 1 (N ω) : ℕ) : ℝ)) * ∑ τ ∈ Finset.range (max 1 (N ω)), η τ ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rcases Nat.eq_zero_or_pos (N ω) with hN0 | hN_pos
    · rw [hN0, empiricalMeanFromTable_zero] at hω
      exact False.elim (not_le.mpr (ucbEstimate_zero_sub_two_bonus_lt hEk hT hδ) hω)
    · rw [ucbEstimate_def, empiricalMeanFromTable_add_const hN_pos, Nat.max_eq_right hN_pos] at hω
      rw [Nat.max_eq_right hN_pos]
      linarith
  exact (measureReal_mono hsub).trans
    (measureReal_tableAvg_sub_ge_ucbBonus_le_delta h_indep h_subG hT hδ hN_le)

/-- Upper tail bound (`\label{eqn:up_bnd}`, strict inequality): when $0 \le E_k$ and
$N(\omega) \le T$, the probability that
$E_k < \tilde{E}_k[t] - 2 \sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, N)}}$ is at most $\delta$. -/
theorem measureReal_lt_ucbEstimate_sub_two_bonus_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : ℕ → Ω → ℝ} (h_indep : iIndepFun η μ)
    (h_subG : ∀ τ, HasSubgaussianMGF (η τ) 1 μ) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {Ek : ℝ} (hEk : 0 ≤ Ek)
    {N : Ω → ℕ} (hN_le : ∀ ω, N ω ≤ T) :
    μ.real {ω | Ek < ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) - 2 * ucbBonus T δ (N ω)} ≤ δ := by
  have hsub : {ω | Ek < ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
      T δ (N ω) - 2 * ucbBonus T δ (N ω)} ⊆
      {ω | Ek ≤ ucbEstimate (empiricalMeanFromTable (N ω) (fun τ ↦ Ek + η τ ω))
        T δ (N ω) - 2 * ucbBonus T δ (N ω)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω
  exact (measureReal_mono hsub).trans
    (measureReal_le_ucbEstimate_sub_two_bonus_le_delta h_indep h_subG hT hδ hEk hN_le)

/-- Good event $A$ (weak form) on which $E_k \le \tilde{E}_k[t] \le E_k +
2 \sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, n_k[t])}}$ for all $t < T$ and $k \in \{1, \dots, n\}$.
-/
def goodEvent {n : ℕ} {Ω : Type*} (T : ℕ) (δ : ℝ) (E : Fin n → ℝ)
    (Etilde : ℕ → Fin n → Ω → ℝ) (N : ℕ → Fin n → Ω → ℕ) : Set Ω :=
  {ω | ∀ t < T, ∀ k : Fin n,
    E k ≤ Etilde t k ω ∧ Etilde t k ω - 2 * ucbBonus T δ (N t k ω) ≤ E k}

@[simp, grind =] theorem mem_goodEvent_iff {n : ℕ} {Ω : Type*} {T : ℕ} {δ : ℝ}
    {E : Fin n → ℝ} {Etilde : ℕ → Fin n → Ω → ℝ} {N : ℕ → Fin n → Ω → ℕ} {ω : Ω} :
    ω ∈ goodEvent T δ E Etilde N ↔
      ∀ t < T, ∀ k : Fin n,
        E k ≤ Etilde t k ω ∧ Etilde t k ω - 2 * ucbBonus T δ (N t k ω) ≤ E k := Iff.rfl

/-- Strict good event $A$ (`\label{eqn:good_ev_1}` and `\label{eqn:good_ev_2}`) on which
$E_k < \tilde{E}_k[t]$ and $\tilde{E}_k[t] -
2 \sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, n_k[t])}} < E_k$ for all $t < T$ and
$k \in \{1, \dots, n\}$. -/
def strictGoodEvent {n : ℕ} {Ω : Type*} (T : ℕ) (δ : ℝ) (E : Fin n → ℝ)
    (Etilde : ℕ → Fin n → Ω → ℝ) (N : ℕ → Fin n → Ω → ℕ) : Set Ω :=
  {ω | ∀ t < T, ∀ k : Fin n,
    E k < Etilde t k ω ∧ Etilde t k ω - 2 * ucbBonus T δ (N t k ω) < E k}

@[simp, grind =] theorem mem_strictGoodEvent_iff {n : ℕ} {Ω : Type*} {T : ℕ} {δ : ℝ}
    {E : Fin n → ℝ} {Etilde : ℕ → Fin n → Ω → ℝ} {N : ℕ → Fin n → Ω → ℕ} {ω : Ω} :
    ω ∈ strictGoodEvent T δ E Etilde N ↔
      ∀ t < T, ∀ k : Fin n,
        E k < Etilde t k ω ∧ Etilde t k ω - 2 * ucbBonus T δ (N t k ω) < E k := Iff.rfl

theorem strictGoodEvent_subset_goodEvent {n : ℕ} {Ω : Type*} (T : ℕ) (δ : ℝ) (E : Fin n → ℝ)
    (Etilde : ℕ → Fin n → Ω → ℝ) (N : ℕ → Fin n → Ω → ℕ) :
    strictGoodEvent T δ E Etilde N ⊆ goodEvent T δ E Etilde N := fun _ hω t ht k ↦
  ⟨(hω t ht k).1.le, (hω t ht k).2.le⟩

/-- Union bound on the complement of the good event:
$P(A^c) \le 2 T n \delta$. -/
theorem measureReal_goodEvent_compl_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : Fin n → ℕ → Ω → ℝ}
    (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {E : Fin n → ℝ} (hE_nonneg : ∀ k, 0 ≤ E k)
    (hE_le : ∀ k, E k ≤ √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)))
    {N : ℕ → Fin n → Ω → ℕ} (hN_le : ∀ t < T, ∀ k ω, N t k ω ≤ T) :
    let Etilde : ℕ → Fin n → Ω → ℝ := fun t k ω ↦
      ucbEstimate (empiricalMeanFromTable (N t k ω) (fun τ ↦ E k + η k τ ω)) T δ (N t k ω)
    μ.real (goodEvent T δ E Etilde N)ᶜ ≤ 2 * (T : ℝ) * (n : ℝ) * δ := by
  intro Etilde
  have hsub : (goodEvent T δ E Etilde N)ᶜ ⊆
      (⋃ t ∈ Finset.range T, ⋃ k : Fin n,
        ({ω | Etilde t k ω < E k} ∪ {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) := by
    intro ω hω
    simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_le] at hω
    rcases hω with ⟨t, ht, k, htk⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨t, ht, k, htk⟩
  calc μ.real (goodEvent T δ E Etilde N)ᶜ
      ≤ μ.real (⋃ t ∈ Finset.range T, ⋃ k : Fin n,
          ({ω | Etilde t k ω < E k} ∪
            {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ t ∈ Finset.range T, μ.real (⋃ k : Fin n,
          ({ω | Etilde t k ω < E k} ∪
            {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Finset.range T, ∑ k : Fin n,
          (μ.real {ω | Etilde t k ω < E k} +
            μ.real {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)}) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        refine (measureReal_iUnion_fintype_le _).trans ?_
        exact Finset.sum_le_sum fun k _ ↦ measureReal_union_le _ _
    _ ≤ ∑ _t ∈ Finset.range T, ∑ _k : Fin n, (δ + δ) := by
        refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun k _ ↦ ?_
        have ht_lt : t < T := Finset.mem_range.mp ht
        exact add_le_add
          (measureReal_ucbEstimate_lt_le_delta (h_indep k) (h_subG k) hT hδ (hE_le k)
            (hN_le t ht_lt k))
          (measureReal_lt_ucbEstimate_sub_two_bonus_le_delta (h_indep k) (h_subG k) hT hδ
            (hE_nonneg k) (hN_le t ht_lt k))
    _ = 2 * (T : ℝ) * (n : ℝ) * δ := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Union bound on the complement of the strict good event:
when $E_k < \sqrt{2 \log(T(T+1)/\delta)}$ for all $k$, $P(A_{\mathrm{strict}}^c) \le 2 T n \delta$.
-/
theorem measureReal_strictGoodEvent_compl_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : Fin n → ℕ → Ω → ℝ}
    (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {E : Fin n → ℝ} (hE_nonneg : ∀ k, 0 ≤ E k)
    (hE_lt : ∀ k, E k < √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)))
    {N : ℕ → Fin n → Ω → ℕ} (hN_le : ∀ t < T, ∀ k ω, N t k ω ≤ T) :
    let Etilde : ℕ → Fin n → Ω → ℝ := fun t k ω ↦
      ucbEstimate (empiricalMeanFromTable (N t k ω) (fun τ ↦ E k + η k τ ω)) T δ (N t k ω)
    μ.real (strictGoodEvent T δ E Etilde N)ᶜ ≤ 2 * (T : ℝ) * (n : ℝ) * δ := by
  intro Etilde
  have hsub : (strictGoodEvent T δ E Etilde N)ᶜ ⊆
      (⋃ t ∈ Finset.range T, ⋃ k : Fin n,
        ({ω | Etilde t k ω ≤ E k} ∪ {ω | E k ≤ Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) := by
    intro ω hω
    simp only [strictGoodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_lt] at hω
    rcases hω with ⟨t, ht, k, htk⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨t, ht, k, htk⟩
  calc μ.real (strictGoodEvent T δ E Etilde N)ᶜ
      ≤ μ.real (⋃ t ∈ Finset.range T, ⋃ k : Fin n,
          ({ω | Etilde t k ω ≤ E k} ∪
            {ω | E k ≤ Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ t ∈ Finset.range T, μ.real (⋃ k : Fin n,
          ({ω | Etilde t k ω ≤ E k} ∪
            {ω | E k ≤ Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Finset.range T, ∑ k : Fin n,
          (μ.real {ω | Etilde t k ω ≤ E k} +
            μ.real {ω | E k ≤ Etilde t k ω - 2 * ucbBonus T δ (N t k ω)}) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        refine (measureReal_iUnion_fintype_le _).trans ?_
        exact Finset.sum_le_sum fun k _ ↦ measureReal_union_le _ _
    _ ≤ ∑ _t ∈ Finset.range T, ∑ _k : Fin n, (δ + δ) := by
        refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun k _ ↦ ?_
        have ht_lt : t < T := Finset.mem_range.mp ht
        exact add_le_add
          (measureReal_ucbEstimate_le_le_delta (h_indep k) (h_subG k) hT hδ (hE_lt k)
            (hN_le t ht_lt k))
          (measureReal_le_ucbEstimate_sub_two_bonus_le_delta (h_indep k) (h_subG k) hT hδ
            (hE_nonneg k) (hN_le t ht_lt k))
    _ = 2 * (T : ℝ) * (n : ℝ) * δ := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

end Papers.arxiv_2402_05300

end
