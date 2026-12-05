module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15107.BinomialCalibration
public import Papers.arxiv_2405_15107.Defs

/-!
# Construction of the Sample-Splitting Binomial Black-Box Test

Construction and execution-trace characterization of $\widehat{T}_{\mathrm{Binom}}$ from Yuetian
Luo and Rina Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under
Computational Constraints* (`arXiv:2405.15107v1`):
1. `pooledFeature`, `blockSample`, `blockPredDiff`, `blockExceed`, and `binomCount`: disjoint
   sample-splitting blocks and empirical exceedance statistic
   $B = \sum_{k=1}^K \mathbb{I}\{\Delta^{(k)} > \epsilon\}$.
2. `binomStep`, `binomDecide`, `binomBlackBoxTest`, `binomBlackBoxTest_output_eq`, and
   `binomBlackBoxTest_output_eq_true`: adaptive `BlackBoxTest` executing $2K$ training calls within
   budget $B_{\mathrm{train}}$ and returning the randomized binomial threshold decision.

## Main declarations

- `pooledFeature`, `blockSample`, `blockPredDiff`, `blockExceed`, `binomCount`.
- `binomStepData`, `binomStep`, `binomDecide`, `binomBlackBoxTest`,
  `binomBlackBoxTest_output_eq`, `binomBlackBoxTest_output_eq_true`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 2.2 (`\eqref{eq:delta-k}`, lines 302–313) and Section 3 (`\eqref{eqn:binomial-test}`,
  lines 386–398): `blockSample`, `blockPredDiff`, `binomCount`, `binomBlackBoxTest`,
  `binomBlackBoxTest_output_eq`.

## Formalization Notes

Uses the repaired sample-splitting fold count `splitCount` from `BinomialCalibration`; see
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2405_15107
/-! ### 3. Sample-Splitting Binomial Test -/
section BinomTestConstruction
/-- The `idx`-th feature drawn from the combined pool $(\mathcal{D}_\ell, \mathcal{D}_u)$ of
$N_\ell + N_u$ data points. -/
def pooledFeature {X Y : Type*} {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    (idx : Fin (N_ℓ + N_u)) : X :=
  if h : idx.1 < N_ℓ then (ω.1 ⟨idx.1, h⟩).1 else ω.2.1 ⟨idx.1 - N_ℓ, by omega⟩
theorem pooledFeature_def {X Y : Type*} {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    (idx : Fin (N_ℓ + N_u)) :
    pooledFeature ω idx =
      if h : idx.1 < N_ℓ then (ω.1 ⟨idx.1, h⟩).1 else ω.2.1 ⟨idx.1 - N_ℓ, by omega⟩ := rfl
/-- Measurability of the `idx`-th pooled feature map `pooledFeature · idx`. -/
theorem measurable_pooledFeature {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N_ℓ N_u : ℕ} (idx : Fin (N_ℓ + N_u)) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ pooledFeature ω idx) := by
  dsimp only [pooledFeature]
  split_ifs with h
  · exact measurable_fst.comp
      ((measurable_pi_apply (⟨idx.1, h⟩ : Fin N_ℓ)).comp measurable_fst)
  · exact (measurable_pi_apply (⟨idx.1 - N_ℓ, by omega⟩ : Fin N_u)).comp
      (measurable_fst.comp measurable_snd)

/-- The $k$-th independent sample-splitting block consisting of $n$ labeled training examples,
one test feature from the combined pool, and one random seed in $[0, 1]$. -/
noncomputable def blockSample {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    {N_ℓ N_u : ℕ} (k : Fin (splitCount n B_train N_ℓ N_u))
    (ω : TestSample X Y N_ℓ N_u) : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 :=
  (fun j : Fin n ↦ ω.1 ⟨k.1 * n + j.1, by
      have := splitCount_mul_le_labeled hn hB N_ℓ N_u; have := k.2; have := j.2; nlinarith⟩,
    pooledFeature ω ⟨splitCount n B_train N_ℓ N_u * n + k.1, by
      have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u; have := k.2; nlinarith⟩,
    ω.2.2.2 k.1)

/-- Definitional expansion of `blockSample`. -/
theorem blockSample_def {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    {N_ℓ N_u : ℕ} (k : Fin (splitCount n B_train N_ℓ N_u))
    (ω : TestSample X Y N_ℓ N_u) :
    blockSample n hn B_train hB k ω =
      (fun j : Fin n ↦ ω.1 ⟨k.1 * n + j.1, by
          have := splitCount_mul_le_labeled hn hB N_ℓ N_u; have := k.2; have := j.2; nlinarith⟩,
        pooledFeature ω ⟨splitCount n B_train N_ℓ N_u * n + k.1, by
          have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u; have := k.2; nlinarith⟩,
        ω.2.2.2 k.1) := rfl

/-- Leave-one-out prediction perturbation $|\mathcal{A}(\mathcal{D}_n; \xi)(x) -
\mathcal{A}(\mathcal{D}_{n-1}; \xi)(x)|$ evaluated on a single sample-splitting block. -/
def blockPredDiff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n)
    (b : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1) : ℝ :=
  |A.run n b.1 b.2.2 b.2.1 -
    A.run (n - 1) (fun j : Fin (n - 1) ↦ b.1 ⟨j.1, by omega⟩) b.2.2 b.2.1|

/-- Binary exceedance indicator $\mathbb{I}\{\Delta^{(k)} > \epsilon\} \in \{0, 1\}$ on a single
sample-splitting block. -/
noncomputable def blockExceed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (b : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1) : ℕ :=
  if ε < blockPredDiff A hn b then 1 else 0

/-- Definitional expansion of `blockExceed`. -/
theorem blockExceed_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (b : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1) :
    blockExceed A hn ε b = if ε < blockPredDiff A hn b then 1 else 0 := rfl

/-- Empirical count $B = \sum_{k=1}^{K} \mathbb{I}\{\Delta^{(k)} > \epsilon\}$ of stability
exceedances across the $K = \lfloor \kappa_{\mathrm{eff}} \rfloor_+$ disjoint folds. -/
noncomputable def binomCount {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (ε : ℝ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) : ℕ :=
  ∑ k : Fin (splitCount n B_train N_ℓ N_u),
    blockExceed A hn ε (blockSample n hn B_train hB k ω)

/-- Sum-of-blocks expansion of `binomCount`. -/
theorem binomCount_eq_sum_blockExceed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (ε : ℝ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    binomCount A n hn B_train hB ε ω =
      ∑ k : Fin (splitCount n B_train N_ℓ N_u),
        blockExceed A hn ε (blockSample n hn B_train hB k ω) := rfl

theorem binomCount_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (ε : ℝ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    binomCount A n hn B_train hB ε ω =
      ∑ k : Fin (splitCount n B_train N_ℓ N_u),
        if ε < |A.run n (fun j : Fin n ↦ ω.1 ⟨k.1 * n + j.1, by
              have := splitCount_mul_le_labeled hn hB N_ℓ N_u
              have := k.2; have := j.2; nlinarith⟩)
            (ω.2.2.2 k.1)
            (pooledFeature ω ⟨splitCount n B_train N_ℓ N_u * n + k.1, by
              have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u
              have := k.2; nlinarith⟩) -
          A.run (n - 1) (fun j : Fin (n - 1) ↦ ω.1 ⟨k.1 * n + j.1, by
              have := splitCount_mul_le_labeled hn hB N_ℓ N_u
              have := k.2; have hj : j.1 < n := by omega
              nlinarith⟩)
            (ω.2.2.2 k.1)
            (pooledFeature ω ⟨splitCount n B_train N_ℓ N_u * n + k.1, by
              have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u
              have := k.2; nlinarith⟩)|
        then 1 else 0 := rfl

/-- Measurability of `blockPredDiff A hn`. -/
theorem measurable_blockPredDiff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (blockPredDiff A hn) := by
  have h1 : Measurable (fun b : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 ↦
      (b.1, b.2.2, b.2.1)) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun b : (Fin n → X × Y) × X × Set.Icc (0 : ℝ) 1 ↦
      ((fun j : Fin (n - 1) ↦ b.1 ⟨j.1, by omega⟩), b.2.2, b.2.1)) :=
    (Measurable.of_eval fun j : Fin (n - 1) ↦
      (measurable_pi_apply (⟨j.1, by omega⟩ : Fin n)).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have heq : blockPredDiff A hn = fun b ↦
      ‖A.run n b.1 b.2.2 b.2.1 -
        A.run (n - 1) (fun j : Fin (n - 1) ↦ b.1 ⟨j.1, by omega⟩) b.2.2 b.2.1‖ := by
    funext b; exact (Real.norm_eq_abs _).symm
  rw [heq]
  exact (((A.measurable_run n).comp h1).sub ((A.measurable_run (n - 1)).comp h2)).norm

/-- Measurability of `blockExceed A hn ε`. -/
theorem measurable_blockExceed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    Measurable (blockExceed A hn ε) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_blockPredDiff A hn))
    measurable_const measurable_const

/-- Measurability of the `k`-th sample-splitting block projection `blockSample`. -/
theorem measurable_blockSample {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    {N_ℓ N_u : ℕ} (k : Fin (splitCount n B_train N_ℓ N_u)) :
    Measurable (blockSample n hn B_train hB k (X := X) (Y := Y)) := by
  refine (Measurable.of_eval fun j : Fin n ↦ ?_).prodMk
    ((measurable_pooledFeature _).prodMk ?_)
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply k.1).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Measurability of the exceedance count statistic `binomCount`. -/
theorem measurable_binomCount {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (ε : ℝ) (N_ℓ N_u : ℕ) :
    Measurable (binomCount A n hn B_train hB ε (N_ℓ := N_ℓ) (N_u := N_u)) :=
  Finset.measurable_sum _ fun k _ ↦
    (measurable_blockExceed A hn ε).comp (measurable_blockSample n hn B_train hB k)

/-- Training dataset queried at round `r < 2 * splitCount n B_train N_ℓ N_u` by the
sample-splitting binomial test: size `n` on even rounds `2k` and size `n - 1` on odd rounds
`2k + 1`. -/
def binomStepData {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    {N_ℓ N_u : ℕ} (r : ℕ) (hr : r < 2 * splitCount n B_train N_ℓ N_u)
    (ω : TestSample X Y N_ℓ N_u) : LabeledDataset X Y :=
  if r % 2 = 0 then
    ⟨n, fun j : Fin n ↦ ω.1 ⟨(r / 2) * n + j.1, by
      have hdiv : r / 2 < splitCount n B_train N_ℓ N_u := by omega
      have := splitCount_mul_le_labeled hn hB N_ℓ N_u; have := j.2; nlinarith⟩⟩
  else
    ⟨n - 1, fun j : Fin (n - 1) ↦ ω.1 ⟨(r / 2) * n + j.1, by
      have hdiv : r / 2 < splitCount n B_train N_ℓ N_u := by omega
      have := splitCount_mul_le_labeled hn hB N_ℓ N_u
      have hj : j.1 < n := by omega
      nlinarith⟩⟩

/-- Definitional expansion of `binomStepData`. -/
theorem binomStepData_def {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    {N_ℓ N_u : ℕ} (r : ℕ) (hr : r < 2 * splitCount n B_train N_ℓ N_u)
    (ω : TestSample X Y N_ℓ N_u) :
    binomStepData n hn B_train hB r hr ω =
      if r % 2 = 0 then
        ⟨n, fun j : Fin n ↦ ω.1 ⟨(r / 2) * n + j.1, by
          have hdiv : r / 2 < splitCount n B_train N_ℓ N_u := by omega
          have := splitCount_mul_le_labeled hn hB N_ℓ N_u; have := j.2; nlinarith⟩⟩
      else
        ⟨n - 1, fun j : Fin (n - 1) ↦ ω.1 ⟨(r / 2) * n + j.1, by
          have hdiv : r / 2 < splitCount n B_train N_ℓ N_u := by omega
          have := splitCount_mul_le_labeled hn hB N_ℓ N_u
          have hj : j.1 < n := by omega
          nlinarith⟩⟩ := rfl

/-- Stagewise query rule of the sample-splitting binomial test. -/
noncomputable def binomStep {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) :
    StepRule X Y :=
  fun r ω _ ↦
    if hr : r < 2 * splitCount n B_train _ _ then
      some (binomStepData n hn B_train hB r hr ω, ω.2.2.2 (r / 2))
    else
      none

/-- Stopping decision rule of the sample-splitting binomial test. -/
noncomputable def binomDecide {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    DecideRule X Y :=
  fun {N_ℓ N_u} r ω log ↦
    let K := splitCount n B_train N_ℓ N_u
    if hr : 2 * K ≤ r then
      let B : ℕ := ∑ k : Fin K,
        if ε < |log.model ⟨2 * k.1, by omega⟩
            (pooledFeature ω ⟨K * n + k.1, by
              have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u; have := k.2; nlinarith⟩) -
          log.model ⟨2 * k.1 + 1, by omega⟩
            (pooledFeature ω ⟨K * n + k.1, by
              have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u; have := k.2; nlinarith⟩)|
        then 1 else 0
      decide (B < binomCutoffK K δ α hδ0 hδ1 hα0 hα1 ∨
        (B = binomCutoffK K δ α hδ0 hδ1 hα0 hα1 ∧
          (ω.2.2.1 : ℝ) ≤ binomCutoffA K δ α hδ0 hδ1 hα0 hα1))
    else
      false

private noncomputable def binomExpectedLog {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    (r : ℕ) → QueryLog X Y r
  | 0 => QueryLog.empty
  | r + 1 =>
    if hr : r < 2 * splitCount n B_train N_ℓ N_u then
      let D := binomStepData n hn B_train hB r hr ω
      let ξ := ω.2.2.2 (r / 2)
      (binomExpectedLog n hn B_train hB A ω r).snoc D (A.run D.1 D.2 ξ) ξ
    else
      (binomExpectedLog n hn B_train hB A ω r).snoc ⟨0, Fin.elim0⟩ (fun _ ↦ 0)
        ⟨0, le_rfl, zero_le_one⟩

private theorem binomExpectedLog_budgetUsed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {r : ℕ} (hr : r ≤ 2 * splitCount n B_train N_ℓ N_u) :
    (binomExpectedLog n hn B_train hB A ω r).budgetUsed =
      (r / 2) * (2 * n - 1) + (r % 2) * n := by
  induction r with
  | zero => simp [binomExpectedLog]
  | succ r ih =>
    have hr' : r < 2 * splitCount n B_train N_ℓ N_u := Nat.lt_of_succ_le hr
    simp only [binomExpectedLog, dite_eq_left hr', QueryLog.budgetUsed_snoc,
      ih (Nat.le_of_succ_le hr)]
    dsimp only [binomStepData]
    by_cases hmod : r % 2 = 0
    · rw [ite_eq_left hmod]
      have hdiv : (r + 1) / 2 = r / 2 := by omega
      have hmod' : (r + 1) % 2 = 1 := by omega
      rw [hdiv, hmod', hmod]; dsimp only; omega
    · rw [ite_eq_right hmod]
      have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
      have hmod1 : r % 2 = 1 := by omega
      have hmod' : (r + 1) % 2 = 0 := by omega
      rw [hdiv, hmod', hmod1, Nat.add_mul, one_mul, zero_mul, add_zero, one_mul]; dsimp only; omega
private theorem binomExpectedLog_budget_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {r : ℕ} (hr : r < 2 * splitCount n B_train N_ℓ N_u) :
    ((binomExpectedLog n hn B_train hB A ω r).budgetUsed +
      (binomStepData n hn B_train hB r hr ω).1 : ℝ) ≤ B_train := by
  have h1 : (binomExpectedLog n hn B_train hB A ω r).budgetUsed +
      (binomStepData n hn B_train hB r hr ω).1 =
      (binomExpectedLog n hn B_train hB A ω (r + 1)).budgetUsed := by
    simp only [binomExpectedLog, dite_eq_left hr, QueryLog.budgetUsed_snoc]
  rw [← Nat.cast_add, h1, binomExpectedLog_budgetUsed n hn B_train hB A ω (Nat.succ_le_of_lt hr)]
  have hnat : ((r + 1) / 2) * (2 * n - 1) + ((r + 1) % 2) * n ≤
      splitCount n B_train N_ℓ N_u * (2 * n - 1) := by
    by_cases hmod : (r + 1) % 2 = 0
    · rw [hmod, zero_mul, add_zero]; exact Nat.mul_le_mul_right _ (by omega)
    · have hmod1 : (r + 1) % 2 = 1 := by omega
      rw [hmod1, one_mul]
      calc ((r + 1) / 2) * (2 * n - 1) + n
          ≤ ((r + 1) / 2) * (2 * n - 1) + (2 * n - 1) := Nat.add_le_add_left (by omega) _
        _ = ((r + 1) / 2 + 1) * (2 * n - 1) := by rw [Nat.add_mul, one_mul]
        _ ≤ splitCount n B_train N_ℓ N_u * (2 * n - 1) := Nat.mul_le_mul_right _ (by omega)
  exact (Nat.cast_le.mpr hnat).trans (splitCount_mul_train_le hn hB N_ℓ N_u)
private theorem binomExpectedLog_model {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {m : ℕ} (hm : m ≤ 2 * splitCount n B_train N_ℓ N_u) (i : Fin m) :
    (binomExpectedLog n hn B_train hB A ω m).model i =
      A.run (binomStepData n hn B_train hB i.1 (by omega) ω).1
        (binomStepData n hn B_train hB i.1 (by omega) ω).2 (ω.2.2.2 (i.1 / 2)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hm' : m < 2 * splitCount n B_train N_ℓ N_u := Nat.lt_of_succ_le hm
    simp only [binomExpectedLog, dite_eq_left hm']
    refine Fin.lastCases (by simp) (fun j ↦ ?_) i
    rw [QueryLog.snoc_model_castSucc]; exact ih (Nat.le_of_succ_le hm) j
private theorem stepTrace_binom_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {r : ℕ} (hr : r ≤ 2 * splitCount n B_train N_ℓ N_u) :
    stepTrace B_train (binomStep n hn B_train hB)
      (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω r =
      Sum.inl (binomExpectedLog n hn B_train hB A ω r) := by
  induction r with
  | zero => rw [stepTrace_zero]; rfl
  | succ r ih =>
    have hr' : r < 2 * splitCount n B_train N_ℓ N_u := Nat.lt_of_succ_le hr
    rw [stepTrace_succ, ih (Nat.le_of_succ_le hr)]
    dsimp only [binomStep]; rw [dite_eq_left hr']; dsimp only
    rw [ite_eq_left (binomExpectedLog_budget_le n hn B_train hB A ω hr')]
    simp only [binomExpectedLog, dite_eq_left hr']
private theorem stepTrace_binom_stop {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    stepTrace B_train (binomStep n hn B_train hB)
      (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω
      (2 * splitCount n B_train N_ℓ N_u + 1) =
      Sum.inr (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1
        (2 * splitCount n B_train N_ℓ N_u) ω
        (binomExpectedLog n hn B_train hB A ω (2 * splitCount n B_train N_ℓ N_u))) := by
  rw [stepTrace_succ, stepTrace_binom_le n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω le_rfl]
  dsimp only [binomStep]; rw [dite_eq_right (lt_irrefl _)]
private theorem stepTrace_inr_of_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} {step : StepRule X Y} {decide : DecideRule X Y}
    {A : Algorithm X Y} {N_ℓ N_u : ℕ} {ω : TestSample X Y N_ℓ N_u} {m k : ℕ} {b : Bool}
    (hmk : m ≤ k) (h : stepTrace B_train step decide A ω m = Sum.inr b) :
    stepTrace B_train step decide A ω k = Sum.inr b := by
  induction hmk with
  | refl => exact h
  | step _ ih => rw [stepTrace_succ, ih]
private theorem binom_terminates {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    ∃ r : ℕ, (stepTrace B_train (binomStep n hn B_train hB)
      (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω r).isRight :=
  ⟨2 * splitCount n B_train N_ℓ N_u + 1, by rw [stepTrace_binom_stop]; rfl⟩
private theorem binom_find_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    Nat.find (binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω) =
      2 * splitCount n B_train N_ℓ N_u + 1 := by
  refine le_antisymm (Nat.find_le (by rw [stepTrace_binom_stop]; rfl)) ?_
  by_contra hlt
  have hle : Nat.find (binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω) ≤
      2 * splitCount n B_train N_ℓ N_u := by omega
  have hspec := Nat.find_spec (binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω)
  rw [stepTrace_binom_le n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω hle] at hspec
  simp at hspec
private theorem binomDecide_expectedLog_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1
        (2 * splitCount n B_train N_ℓ N_u) ω
        (binomExpectedLog n hn B_train hB A ω (2 * splitCount n B_train N_ℓ N_u)) =
      decide (binomCount A n hn B_train hB ε ω <
          binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1 ∨
        (binomCount A n hn B_train hB ε ω =
          binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1 ∧
          (ω.2.2.1 : ℝ) ≤ binomCutoffA (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1)) := by
  dsimp only [binomDecide]
  rw [dite_eq_left le_rfl]
  have hsum : (∑ k : Fin (splitCount n B_train N_ℓ N_u),
      if ε < |(binomExpectedLog n hn B_train hB A ω (2 * splitCount n B_train N_ℓ N_u)).model
          ⟨2 * k.1, by omega⟩
          (pooledFeature ω ⟨splitCount n B_train N_ℓ N_u * n + k.1, by
            have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u; have := k.2; nlinarith⟩) -
        (binomExpectedLog n hn B_train hB A ω (2 * splitCount n B_train N_ℓ N_u)).model
          ⟨2 * k.1 + 1, by omega⟩
          (pooledFeature ω ⟨splitCount n B_train N_ℓ N_u * n + k.1, by
            have := splitCount_mul_add_one_le_total hn hB N_ℓ N_u; have := k.2; nlinarith⟩)|
      then 1 else 0) = binomCount A n hn B_train hB ε ω := by
    rw [binomCount_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm1 := binomExpectedLog_model n hn B_train hB A ω le_rfl
      (⟨2 * k.1, by omega⟩ : Fin (2 * splitCount n B_train N_ℓ N_u))
    have hm2 := binomExpectedLog_model n hn B_train hB A ω le_rfl
      (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * splitCount n B_train N_ℓ N_u))
    have hdiv1 : (2 * k.1) / 2 = k.1 := by omega
    have hdiv2 : (2 * k.1 + 1) / 2 = k.1 := by omega
    have hmod1 : (2 * k.1) % 2 = 0 := by omega
    have hmod2 : ¬ ((2 * k.1 + 1) % 2 = 0) := by omega
    have hd1 : binomStepData n hn B_train hB (2 * k.1) (by omega) ω =
        ⟨n, fun j : Fin n ↦ ω.1 ⟨k.1 * n + j.1, by
          have := splitCount_mul_le_labeled hn hB N_ℓ N_u
          have := k.2; have := j.2; nlinarith⟩⟩ := by
      dsimp only [binomStepData]; rw [ite_eq_left hmod1]; simp only [hdiv1]
    have hd2 : binomStepData n hn B_train hB (2 * k.1 + 1) (by omega) ω =
        ⟨n - 1, fun j : Fin (n - 1) ↦ ω.1 ⟨k.1 * n + j.1, by
          have := splitCount_mul_le_labeled hn hB N_ℓ N_u
          have := k.2; have hj : j.1 < n := by omega
          nlinarith⟩⟩ := by
      dsimp only [binomStepData]; rw [ite_eq_right hmod2]; simp only [hdiv2]
    rw [hm1, hm2, hd1, hd2, hdiv1, hdiv2]
  rw [hsum]

private theorem measurable_binomStepData {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train)
    {N_ℓ N_u : ℕ} (r : ℕ) (hr : r < 2 * splitCount n B_train N_ℓ N_u) :
    Measurable (binomStepData n hn B_train hB r hr (X := X) (Y := Y)) := by
  have hsig (m : ℕ) : Measurable (fun v : Fin m → X × Y ↦ (⟨m, v⟩ : LabeledDataset X Y)) :=
    fun s hs ↦ (@MeasurableSpace.measurableSet_iInf (LabeledDataset X Y) ℕ
      (fun k ↦ (inferInstance : MeasurableSpace (Fin k → X × Y)).map (Sigma.mk k)) s).mp hs m
  have hdiv : r / 2 < splitCount n B_train N_ℓ N_u := by omega
  have hK : splitCount n B_train N_ℓ N_u * n ≤ N_ℓ := splitCount_mul_le_labeled hn hB N_ℓ N_u
  have hidx1 (j : Fin n) : (r / 2) * n + j.1 < N_ℓ := by have := j.2; nlinarith
  have hidx2 (j : Fin (n - 1)) : (r / 2) * n + j.1 < N_ℓ := by
    have hj : j.1 < n := by omega
    nlinarith
  have h1 : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      (⟨n, fun j : Fin n ↦ ω.1 ⟨(r / 2) * n + j.1, hidx1 j⟩⟩ : LabeledDataset X Y)) :=
    (hsig n).comp (Measurable.of_eval fun j : Fin n ↦
      (measurable_pi_apply (⟨(r / 2) * n + j.1, hidx1 j⟩ : Fin N_ℓ)).comp measurable_fst)
  have h2 : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      (⟨n - 1, fun j : Fin (n - 1) ↦ ω.1 ⟨(r / 2) * n + j.1, hidx2 j⟩⟩ : LabeledDataset X Y)) :=
    (hsig (n - 1)).comp (Measurable.of_eval fun j : Fin (n - 1) ↦
      (measurable_pi_apply (⟨(r / 2) * n + j.1, hidx2 j⟩ : Fin N_ℓ)).comp measurable_fst)
  exact Measurable.ite (p := fun _ ↦ r % 2 = 0) (MeasurableSet.const (r % 2 = 0)) h1 h2

private theorem binom_measurable_roundCount {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {N_ℓ N_u : ℕ} (A : Algorithm X Y) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      Nat.find (binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω) - 1) := by
  have hconst : (fun ω : TestSample X Y N_ℓ N_u ↦
      Nat.find (binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω) - 1) =
      fun _ ↦ 2 * splitCount n B_train N_ℓ N_u := by
    funext ω; rw [binom_find_eq]; omega
  rw [hconst]; exact measurable_const

private theorem binom_measurable_queryAt {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {N_ℓ N_u : ℕ} (A : Algorithm X Y) (r : ℕ) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      match stepTrace B_train (binomStep n hn B_train hB)
        (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω (r + 1) with
      | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
      | Sum.inr _ => none) := by
  by_cases hr : r < 2 * splitCount n B_train N_ℓ N_u
  · have hsome : (fun ω : TestSample X Y N_ℓ N_u ↦
        match stepTrace B_train (binomStep n hn B_train hB)
          (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω (r + 1) with
        | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
        | Sum.inr _ => none) =
        fun ω ↦ some (binomStepData n hn B_train hB r hr ω, ω.2.2.2 (r / 2)) := by
      funext ω
      rw [stepTrace_binom_le n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω (Nat.succ_le_of_lt hr)]
      dsimp only [binomExpectedLog]; rw [dite_eq_left hr]
      simp only [QueryLog.snoc_data_last, QueryLog.snoc_seed_last]
    rw [hsome]
    exact Option.measurable_some.comp ((measurable_binomStepData n hn B_train hB r hr).prodMk
      ((measurable_pi_apply (r / 2)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · have hnone : (fun ω : TestSample X Y N_ℓ N_u ↦
        match stepTrace B_train (binomStep n hn B_train hB)
          (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω (r + 1) with
        | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
        | Sum.inr _ => none) =
        fun _ ↦ (none : Option (LabeledDataset X Y × Set.Icc (0 : ℝ) 1)) := by
      funext ω
      have hge : 2 * splitCount n B_train N_ℓ N_u + 1 ≤ r + 1 := by omega
      rw [stepTrace_inr_of_le hge
        (stepTrace_binom_stop n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω)]
    rw [hnone]; exact measurable_const

private theorem binom_measurable_output {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {N_ℓ N_u : ℕ} (A : Algorithm X Y) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      sumBool (stepTrace B_train (binomStep n hn B_train hB)
        (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω
        (Nat.find (binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω)))) := by
  let K := splitCount n B_train N_ℓ N_u
  let k₀ := binomCutoffK K δ α hδ0 hδ1 hα0 hα1
  let a₀ := binomCutoffA K δ α hδ0 hδ1 hα0 hα1
  have hB_meas : Measurable (binomCount A n hn B_train hB ε (N_ℓ := N_ℓ) (N_u := N_u)) :=
    measurable_binomCount A n hn B_train hB ε N_ℓ N_u
  have hζ_meas : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ (ω.2.2.1 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hset : MeasurableSet
      {ω : TestSample X Y N_ℓ N_u | binomCount A n hn B_train hB ε ω < k₀ ∨
        (binomCount A n hn B_train hB ε ω = k₀ ∧ (ω.2.2.1 : ℝ) ≤ a₀)} :=
    (hB_meas (measurableSet_Iio (a := k₀))).union
      ((hB_meas (measurableSet_singleton k₀)).inter (hζ_meas measurableSet_Iic))
  have hpre : (fun ω : TestSample X Y N_ℓ N_u ↦
      decide (binomCount A n hn B_train hB ε ω < k₀ ∨
        (binomCount A n hn B_train hB ε ω = k₀ ∧ (ω.2.2.1 : ℝ) ≤ a₀))) ⁻¹' {true} =
      {ω : TestSample X Y N_ℓ N_u | binomCount A n hn B_train hB ε ω < k₀ ∨
        (binomCount A n hn B_train hB ε ω = k₀ ∧ (ω.2.2.1 : ℝ) ≤ a₀)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decide_eq_true_eq]
  have heq : (fun ω : TestSample X Y N_ℓ N_u ↦
      sumBool (stepTrace B_train (binomStep n hn B_train hB)
        (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A ω
        (Nat.find (binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω)))) =
      fun ω ↦ decide (binomCount A n hn B_train hB ε ω < k₀ ∨
        (binomCount A n hn B_train hB ε ω = k₀ ∧ (ω.2.2.1 : ℝ) ≤ a₀)) := by
    funext ω; rw [binom_find_eq, stepTrace_binom_stop, sumBool_inr, binomDecide_expectedLog_eq]
  rw [heq]; exact measurable_to_bool (hpre ▸ hset)

/-- The sample-splitting binomial test $\widehat{T}_{\mathrm{Binom}}$ under computational
training budget $B_{\mathrm{train}}$. -/
noncomputable def binomBlackBoxTest {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) : BlackBoxTest X Y B_train where
  step := binomStep n hn B_train hB
  decide := binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1
  terminates := by
    intro _ _ A ω
    exact binom_terminates n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω
  measurable_roundCount := by
    intro _ _ A
    exact binom_measurable_roundCount n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A
  measurable_queryAt := by
    intro _ _ A r
    exact binom_measurable_queryAt n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A r
  measurable_output := by
    intro _ _ A
    exact binom_measurable_output n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A

/-- Exact characterization of the binary output of `binomBlackBoxTest`. -/
theorem binomBlackBoxTest_output_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    (binomBlackBoxTest n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1).output A ω =
      decide (binomCount A n hn B_train hB ε ω <
          binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1 ∨
        (binomCount A n hn B_train hB ε ω =
          binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1 ∧
          (ω.2.2.1 : ℝ) ≤ binomCutoffA (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1)) := by
  let T : BlackBoxTest X Y B_train :=
    binomBlackBoxTest n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1
  change T.output A ω = _
  rw [BlackBoxTest.output_def]
  have hfind : Nat.find (T.terminates A ω) = 2 * splitCount n B_train N_ℓ N_u + 1 :=
    binom_find_eq n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω
  have hstop : stepTrace B_train (fun {_ _} ↦ T.step) (fun {_ _} ↦ T.decide) A ω
      (2 * splitCount n B_train N_ℓ N_u + 1) =
      Sum.inr (binomDecide n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1
        (2 * splitCount n B_train N_ℓ N_u) ω
        (binomExpectedLog n hn B_train hB A ω (2 * splitCount n B_train N_ℓ N_u))) :=
    stepTrace_binom_stop n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω
  rw [hfind, hstop, sumBool_inr, binomDecide_expectedLog_eq]

/-- Equivalence characterizing when `binomBlackBoxTest` rejects (`output = true`). -/
theorem binomBlackBoxTest_output_eq_true {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    (binomBlackBoxTest n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1).output A ω = true ↔
      binomCount A n hn B_train hB ε ω <
          binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1 ∨
        (binomCount A n hn B_train hB ε ω =
          binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1 ∧
          (ω.2.2.1 : ℝ) ≤ binomCutoffA (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1) := by
  rw [binomBlackBoxTest_output_eq, decide_eq_true_eq]

end BinomTestConstruction

end Papers.arxiv_2405_15107
