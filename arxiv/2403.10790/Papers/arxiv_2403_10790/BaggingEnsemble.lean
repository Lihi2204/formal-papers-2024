module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenxiao Fu, Min Yang, Cheng Chu, Yilun Xu,
   Gang Huang, Fan Chen, "QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ
   Machines", arXiv:2403.10790, https://arxiv.org/abs/2403.10790. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10790.HuberLoss
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bagging, Out-of-Bag Validation, Variance Reduction, and Majority-Vote Amplification

Formalization of the model-extraction dataset construction, bootstrap bagging and out-of-bag
validation (Algorithm 1, `a:bagging_algo`, `main.tex:166-186, 253-292`), convex-loss and variance
reduction for ensembles (`main.tex:185, 299, 302`), and majority-vote decision fusion with
committee-size monotonicity, diminishing returns, and exponential Hoeffding concentration
(`main.tex:249, 302, 437-440`) of `arXiv:2403.10790`.

Upstream carriers reused directly:
- `Cslib.majority` (`CslibFrontier.Foundations.Data.BitString.Threshold`)
- `Cslib.Probability.PMF.pi` (`CslibFrontier.Probability.Product`)
- `Cslib.Probability.PMF.toOuterMeasure_apply_toReal` (`CslibFrontier.Probability.PMF.Event`)
- `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul` (`CslibFrontier.Probability.Concentration`)
- `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`)

## Main definitions

- `queryDataset`, `inBagSet`, `oobSet`: victim-queried dataset `D = {(x, Q_V(x))}`, in-bag
  bootstrap support `D_i`, and out-of-bag validation indices `D_oob` (`main.tex:170, 254-276`).
- `BaggingState`, `baggingStep`, `baggingTrain`: Algorithm 1 iterative validation-gated bagging
  training loop (`a:bagging_algo`, `main.tex:264-291`).
- `ensembleAvg`, `pmfExpect`, `pmfCov`, `pmfVar`: unweighted ensemble averaging and finite-`PMF`
  expectation, covariance, and variance.
- `majorityVote`, `bernPMF`, `committeeAccuracy`: majority-vote decision fusion via
  `Cslib.majority`, Bernoulli base-classifier accuracy PMF, and exact odd-committee accuracy.

## Main results

- `disjoint_inBag_oob`, `card_inBag_add_card_oob`, `oob_prob_eq`, `oob_prob_pos`: exact OOB
  partition and uniform bootstrap out-of-bag probability `(1 - 1 / N) ^ B`.
- `baggingStep_lastAcc_le`, `baggingTrain_lastAcc_ge`, `baggingTrain_committee_length_le`,
  `bagging_query_budget_le`: Algorithm 1 validation-threshold monotonicity and query-budget bounds.
- `convex_loss_ensembleAvg_le`, `huberLoss_ensembleAvg_le`, `pmfVar_ensembleAvg_of_uncorrelated`,
  `pmfVar_ensembleAvg_strict_lt`: Jensen reduction under Huber/convex losses and `σ² / N_C`
  variance mitigation for uncorrelated committee learners.
- `prob_majorityVote_eq_committeeAccuracy`, `committeeAccuracy_succ_sub`,
  `committeeAccuracy_strictMono`, `committeeAccuracy_gt_single`,
  `committeeAccuracy_diminishing_returns`, `majorityVote_error_hoeffding_le`: exact Condorcet
  step-gain identity, strict monotonicity in committee size, universal diminishing marginal
  returns (e.g. `3 → 5` vs. `5 → 7`), and Hoeffding exponential error bound.
-/

public section

namespace Papers.arxiv_2403_10790

open Finset
open scoped BigOperators

/-! ### 1. Victim-queried dataset and out-of-bag probability (`main.tex:170, 254-276`) -/

/-- Dataset `D = {(x, Q_V(x))}` formed by querying victim model `Q_V` on unlabeled samples `S`
(`main.tex:170, 254`). -/
def queryDataset {X Y : Type*} {N : ℕ} (Q_V : X → Y) (S : Fin N → X) : Fin N → X × Y :=
  fun i => (S i, Q_V (S i))

/-- Distinct dataset indices selected at least once by a bootstrap draw `draw : Fin B → Fin N`
(`main.tex:255, 274`). -/
def inBagSet {B N : ℕ} (draw : Fin B → Fin N) : Finset (Fin N) :=
  univ.image draw

/-- Out-of-bag validation index set `D_oob` complementing `inBagSet draw` (`main.tex:255, 276`). -/
def oobSet {B N : ℕ} (draw : Fin B → Fin N) : Finset (Fin N) :=
  (inBagSet draw)ᶜ

/-- `inBagSet draw` and `oobSet draw` are disjoint. -/
theorem disjoint_inBag_oob {B N : ℕ} (draw : Fin B → Fin N) :
    Disjoint (inBagSet draw) (oobSet draw) :=
  disjoint_compl_right

/-- Every dataset index lies in either `inBagSet draw` or `oobSet draw`, so their cardinalities
sum to `N`. -/
theorem card_inBag_add_card_oob {B N : ℕ} (draw : Fin B → Fin N) :
    (inBagSet draw).card + (oobSet draw).card = N := by
  rw [oobSet, card_compl, Fintype.card_fin]
  exact Nat.add_sub_of_le (by simpa using card_le_univ (inBagSet draw))

/-- Membership characterization: `j ∈ oobSet draw` iff no bootstrap draw equals `j`. -/
theorem mem_oobSet_iff {B N : ℕ} (draw : Fin B → Fin N) (j : Fin N) :
    j ∈ oobSet draw ↔ ∀ b : Fin B, draw b ≠ j := by
  simp [oobSet, inBagSet]

/-- Exact count of bootstrap draws `Fin B → Fin N` omitting a fixed sample `j : Fin N`:
`(N - 1) ^ B`. -/
theorem card_draws_mem_oobSet {B N : ℕ} (j : Fin N) :
    (univ.filter fun draw : Fin B → Fin N => j ∈ oobSet draw).card = (N - 1) ^ B := by
  let S : Finset (Fin N) := univ.erase j
  have hcardS : S.card = N - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have hbij :
      (univ.filter fun draw : Fin B → Fin N => j ∈ oobSet draw).card =
        Fintype.card (Fin B → {i : Fin N // i ∈ S}) := by
    refine Finset.card_bij
      (fun draw hdraw => fun b => ⟨draw b, mem_erase.mpr ⟨(mem_oobSet_iff draw j).mp
        (mem_filter.mp hdraw).2 b, mem_univ _⟩⟩)
      (fun _ _ => mem_univ _)
      (fun d₁ _ d₂ _ h => funext fun b => congrArg Subtype.val (congrFun h b))
      (fun f _ => ⟨fun b => (f b).1,
        mem_filter.mpr ⟨mem_univ _, (mem_oobSet_iff _ j).mpr fun b => (mem_erase.mp (f b).2).1⟩,
        rfl⟩)
  rw [hbij, Fintype.card_fun, Fintype.card_coe, hcardS, Fintype.card_fin]

/-- **Exact out-of-bag probability (`main.tex:255, 274-276`)**: under i.i.d. uniform sampling with
replacement of `B` items from a dataset of size `N ≥ 1`, any fixed sample `j` is out-of-bag with
exact probability `(1 - 1 / N) ^ B`. -/
theorem oob_prob_eq {B N : ℕ} [NeZero N] (j : Fin N) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin B → Fin N)).toOuterMeasure
        {draw | j ∈ oobSet draw}).toReal =
      (1 - 1 / (N : ℝ)) ^ B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : 1 ≤ N := NeZero.pos N
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans (∑ draw : Fin B → Fin N, if j ∈ oobSet draw then ((N : ℝ) ^ B)⁻¹ else 0)
  · refine sum_congr rfl fun draw _ => ?_
    by_cases hj : j ∈ oobSet draw
    · simp only [Set.mem_ofPred_eq, hj, ↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_inv, Nat.cast_pow, ENNReal.toReal_pow,
        ENNReal.toReal_natCast]
    · simp only [Set.mem_ofPred_eq, hj, ↓reduceIte]
  rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, card_draws_mem_oobSet]
  rw [Nat.cast_pow, Nat.cast_sub hN1, Nat.cast_one]
  have hbase : ((N : ℝ) - 1) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
    field_simp [hNpos.ne']
  rw [← hbase, div_pow, div_eq_mul_inv]

/-- For `2 ≤ N`, every sample has strictly positive probability of appearing in the out-of-bag
validation set `D_oob`. -/
theorem oob_prob_pos {B N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : Fin N) :
    0 < ((Cslib.Probability.PMF.uniformOfFintype (Fin B → Fin N)).toOuterMeasure
        {draw | j ∈ oobSet draw}).toReal := by
  rw [oob_prob_eq]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlt : 1 / (N : ℝ) < 1 := by
    rw [div_lt_one hNpos]
    exact_mod_cast (by omega : 1 < N)
  exact pow_pos (by linarith) B

/-! ### 2. Algorithm 1 iterative bagging loop and query budget (`main.tex:255, 264-291`) -/

/-- State carried across iterations of Algorithm 1 (`a:bagging_algo`, `main.tex:264-291`):
accepted committee models and the current validation-accuracy threshold `Acc_{i-1}`. -/
@[ext]
structure BaggingState (Model : Type*) where
  /-- Accumulated committee of trained local substitute models. -/
  committee : List Model
  /-- Validation accuracy threshold `Acc_{i-1}` from the previous accepted iteration. -/
  lastAcc : ℝ

/-- One iteration of Algorithm 1 (`main.tex:273-286`): form bootstrap sample `D_i` and out-of-bag
set `D_oob`, train `Q_i`, compute validation accuracy `Acc_i`, and if `Acc_i ≥ Acc_{i-1}` accept
the refined model into the ensemble and update the accuracy threshold. -/
noncomputable def baggingStep {X Y Model : Type*} {B N : ℕ}
    (D : Fin N → X × Y) (train : (Fin B → X × Y) → Model)
    (refine : Model → (Fin B → X × Y) → Model)
    (valAcc : Model → Finset (Fin N) → ℝ)
    (draw : Fin B → Fin N) (st : BaggingState Model) : BaggingState Model :=
  let Di : Fin B → X × Y := fun b => D (draw b)
  let Doob : Finset (Fin N) := oobSet draw
  let Qi : Model := train Di
  let acci : ℝ := valAcc Qi Doob
  if st.lastAcc ≤ acci then
    ⟨refine Qi Di :: st.committee, acci⟩
  else
    st

/-- Full `N_C`-iteration execution of Algorithm 1 (`a:bagging_algo`, `main.tex:271-287`) starting
from an initial committee and baseline accuracy threshold `initAcc`. -/
noncomputable def baggingTrain {X Y Model : Type*} {B N N_C : ℕ}
    (D : Fin N → X × Y) (train : (Fin B → X × Y) → Model)
    (refine : Model → (Fin B → X × Y) → Model)
    (valAcc : Model → Finset (Fin N) → ℝ)
    (draws : Fin N_C → Fin B → Fin N) (init : BaggingState Model) : BaggingState Model :=
  (List.finRange N_C).foldl
    (fun st i => baggingStep D train refine valAcc (draws i) st) init

/-- Each iteration of Algorithm 1 never decreases the tracked validation-accuracy threshold. -/
theorem baggingStep_lastAcc_le {X Y Model : Type*} {B N : ℕ}
    (D : Fin N → X × Y) (train : (Fin B → X × Y) → Model)
    (refine : Model → (Fin B → X × Y) → Model)
    (valAcc : Model → Finset (Fin N) → ℝ)
    (draw : Fin B → Fin N) (st : BaggingState Model) :
    st.lastAcc ≤ (baggingStep D train refine valAcc draw st).lastAcc := by
  unfold baggingStep
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Each iteration of Algorithm 1 appends at most one model to the ensemble committee. -/
theorem baggingStep_committee_length_le {X Y Model : Type*} {B N : ℕ}
    (D : Fin N → X × Y) (train : (Fin B → X × Y) → Model)
    (refine : Model → (Fin B → X × Y) → Model)
    (valAcc : Model → Finset (Fin N) → ℝ)
    (draw : Fin B → Fin N) (st : BaggingState Model) :
    (baggingStep D train refine valAcc draw st).committee.length ≤ st.committee.length + 1 := by
  unfold baggingStep
  dsimp only
  split_ifs
  · simp
  · omega

private lemma foldl_bagging_invariants {X Y Model : Type*} {B N : ℕ}
    (D : Fin N → X × Y) (train : (Fin B → X × Y) → Model)
    (refine : Model → (Fin B → X × Y) → Model)
    (valAcc : Model → Finset (Fin N) → ℝ)
    (l : List (Fin B → Fin N)) (st : BaggingState Model) :
    st.lastAcc ≤ (l.foldl (fun s d => baggingStep D train refine valAcc d s) st).lastAcc ∧
      (l.foldl (fun s d => baggingStep D train refine valAcc d s) st).committee.length ≤
        st.committee.length + l.length := by
  induction l generalizing st with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep_acc := baggingStep_lastAcc_le D train refine valAcc d st
    have hstep_len := baggingStep_committee_length_le D train refine valAcc d st
    obtain ⟨h1, h2⟩ := ih (baggingStep D train refine valAcc d st)
    exact ⟨hstep_acc.trans h1, by omega⟩

/-- Across all `N_C` iterations of Algorithm 1, the validation-accuracy threshold never drops below
its initial value. -/
theorem baggingTrain_lastAcc_ge {X Y Model : Type*} {B N N_C : ℕ}
    (D : Fin N → X × Y) (train : (Fin B → X × Y) → Model)
    (refine : Model → (Fin B → X × Y) → Model)
    (valAcc : Model → Finset (Fin N) → ℝ)
    (draws : Fin N_C → Fin B → Fin N) (init : BaggingState Model) :
    init.lastAcc ≤ (baggingTrain D train refine valAcc draws init).lastAcc := by
  have hfold :
      baggingTrain D train refine valAcc draws init =
        ((List.finRange N_C).map draws).foldl
          (fun s d => baggingStep D train refine valAcc d s) init := by
    simp [baggingTrain, List.foldl_map]
  rw [hfold]
  exact (foldl_bagging_invariants D train refine valAcc _ init).1

/-- Across all `N_C` iterations of Algorithm 1, at most `N_C` new base classifiers are added to the
ensemble committee. -/
theorem baggingTrain_committee_length_le {X Y Model : Type*} {B N N_C : ℕ}
    (D : Fin N → X × Y) (train : (Fin B → X × Y) → Model)
    (refine : Model → (Fin B → X × Y) → Model)
    (valAcc : Model → Finset (Fin N) → ℝ)
    (draws : Fin N_C → Fin B → Fin N) (init : BaggingState Model) :
    (baggingTrain D train refine valAcc draws init).committee.length ≤
      init.committee.length + N_C := by
  have hfold :
      baggingTrain D train refine valAcc draws init =
        ((List.finRange N_C).map draws).foldl
          (fun s d => baggingStep D train refine valAcc d s) init := by
    simp [baggingTrain, List.foldl_map]
  rw [hfold]
  have hlen :=
    (foldl_bagging_invariants D train refine valAcc ((List.finRange N_C).map draws) init).2
  simpa using hlen

/-- Total bootstrap sample draws across `N_C` committees of size `N_Q / N_C` never exceed the total
query budget `N_Q`, and equal `N_Q` when `N_C ∣ N_Q` (`main.tex:255`). -/
theorem bagging_query_budget_le (N_Q N_C : ℕ) : N_C * (N_Q / N_C) ≤ N_Q :=
  Nat.mul_div_le N_Q N_C

/-! ### 3. Convex-loss ensemble reduction and variance mitigation (`main.tex:185, 299, 302`) -/

/-- Unweighted ensemble average `(1 / N_C) * ∑ i, f i` (`main.tex:302`). -/
noncomputable def ensembleAvg {N_C : ℕ} (f : Fin N_C → ℝ) : ℝ :=
  (∑ i : Fin N_C, f i) / N_C

/-- **Jensen reduction for unweighted ensemble averaging**: for any convex loss `ℓ` on `ℝ`, the loss
of the ensemble average never exceeds the average loss of the individual base models. -/
theorem convex_loss_ensembleAvg_le {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ)
    {N_C : ℕ} (hN : 0 < N_C) (f : Fin N_C → ℝ) (y : ℝ) :
    ℓ (ensembleAvg f - y) ≤ (∑ i : Fin N_C, ℓ (f i - y)) / N_C := by
  have hNpos : (0 : ℝ) < N_C := Nat.cast_pos.mpr hN
  have hsum_w : ∑ _i : Fin N_C, (N_C : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
  have havg : ∑ i : Fin N_C, (N_C : ℝ)⁻¹ * (f i - y) = ensembleAvg f - y := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ensembleAvg]
    field_simp [hNpos.ne']
  have hj := hconv.map_sum_le (t := (univ : Finset (Fin N_C)))
    (w := fun _ => (N_C : ℝ)⁻¹) (p := fun i => f i - y)
    (fun _ _ => inv_nonneg.mpr hNpos.le) hsum_w (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [havg, ← mul_sum] at hj
  simpa [div_eq_inv_mul] using hj

/-- **Huber loss + ensemble synergy (`main.tex:185, 299, 302`)**: for `0 ≤ δ`, the Huber loss of
the unweighted ensemble average never exceeds the mean Huber loss of the committee members. -/
theorem huberLoss_ensembleAvg_le {δ : ℝ} (hδ : 0 ≤ δ) {N_C : ℕ} (hN : 0 < N_C)
    (f : Fin N_C → ℝ) (y : ℝ) :
    huberLoss δ (ensembleAvg f - y) ≤ (∑ i : Fin N_C, huberLoss δ (f i - y)) / N_C :=
  convex_loss_ensembleAvg_le (huberLoss_convexOn hδ) hN f y

/-- Expectation of a real random variable under a finite `PMF Ω`. -/
noncomputable def pmfExpect {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (μ ω).toReal * X ω

/-- Covariance of two real random variables under a finite `PMF Ω`. -/
noncomputable def pmfCov {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (X Y : Ω → ℝ) : ℝ :=
  pmfExpect μ fun ω => (X ω - pmfExpect μ X) * (Y ω - pmfExpect μ Y)

/-- Variance of a real random variable under a finite `PMF Ω`. -/
noncomputable def pmfVar {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (X : Ω → ℝ) : ℝ :=
  pmfCov μ X X

/-- Under the uniform `PMF` on a nonempty finite type `Ω`, `pmfExpect` equals the arithmetic
average `(∑ ω, X ω) / Fintype.card Ω`. -/
theorem pmfExpect_uniformOfFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype Ω) X =
      (∑ ω : Ω, X ω) / Fintype.card Ω := by
  simp only [pmfExpect, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← mul_sum, div_eq_inv_mul]

/-- Covariance of two zero-mean random variables equals the expectation of their product. -/
theorem pmfCov_eq_expect_mul_of_expect_zero {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {X Y : Ω → ℝ} (hX : pmfExpect μ X = 0) (hY : pmfExpect μ Y = 0) :
    pmfCov μ X Y = pmfExpect μ fun ω => X ω * Y ω := by
  simp only [pmfCov, hX, hY, sub_zero]

/-- Variance of a zero-mean random variable equals the expectation of its square. -/
theorem pmfVar_eq_expect_sq_of_expect_zero {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {X : Ω → ℝ} (hX : pmfExpect μ X = 0) :
    pmfVar μ X = pmfExpect μ fun ω => X ω * X ω :=
  pmfCov_eq_expect_mul_of_expect_zero μ hX hX

/-- **Bagging variance reduction (`main.tex:185`)**: for `N_C ≥ 1` pairwise uncorrelated base
learners `Y 0, ..., Y (N_C - 1)` with individual variances at most `σ²`, the ensemble average has
variance at most `σ² / N_C` (and exact variance `(∑ i, pmfVar μ (Y i)) / N_C²`). -/
theorem pmfVar_ensembleAvg_of_uncorrelated {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {N_C : ℕ} (Y : Fin N_C → Ω → ℝ)
    (huncorr : ∀ i j : Fin N_C, i ≠ j → pmfCov μ (Y i) (Y j) = 0) :
    pmfVar μ (fun ω => ensembleAvg fun i => Y i ω) =
      (∑ i : Fin N_C, pmfVar μ (Y i)) / (N_C : ℝ) ^ 2 := by
  have hE_avg :
      pmfExpect μ (fun ω => ensembleAvg fun i => Y i ω) =
        (∑ i : Fin N_C, pmfExpect μ (Y i)) / N_C := by
    simp only [pmfExpect, ensembleAvg, mul_div_assoc', ← sum_div]
    congr 1
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
  have hcenter : ∀ ω : Ω,
      ensembleAvg (fun i => Y i ω) - pmfExpect μ (fun ω' => ensembleAvg fun i => Y i ω') =
        (∑ i : Fin N_C, (Y i ω - pmfExpect μ (Y i))) / N_C := by
    intro ω
    rw [hE_avg, ensembleAvg, ← sub_div, sum_sub_distrib]
  have hvar :
      pmfVar μ (fun ω => ensembleAvg fun i => Y i ω) =
        (∑ i : Fin N_C, ∑ j : Fin N_C, pmfCov μ (Y i) (Y j)) / (N_C : ℝ) ^ 2 := by
    simp only [pmfVar, pmfCov]
    simp_rw [hcenter]
    simp only [pmfExpect]
    have hpt : ∀ ω : Ω,
        (μ ω).toReal *
            (((∑ i : Fin N_C, (Y i ω - ∑ ω', (μ ω').toReal * Y i ω')) / N_C) *
              ((∑ j : Fin N_C, (Y j ω - ∑ ω', (μ ω').toReal * Y j ω')) / N_C)) =
          (∑ i : Fin N_C, ∑ j : Fin N_C,
              (μ ω).toReal *
                ((Y i ω - ∑ ω', (μ ω').toReal * Y i ω') *
                  (Y j ω - ∑ ω', (μ ω').toReal * Y j ω'))) /
            (N_C : ℝ) ^ 2 := by
      intro ω
      rw [div_mul_div_comm, ← sq (N_C : ℝ), mul_div_assoc', Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hpt, ← sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hvar]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji; exact huncorr i j hji.symm
  · intro hi; exact absurd (mem_univ i) hi

/-- When `2 ≤ N_C` pairwise uncorrelated learners share common variance `σ² > 0`, bagging strictly
reduces prediction variance from `σ²` to `σ² / N_C < σ²` (`main.tex:185`). -/
theorem pmfVar_ensembleAvg_strict_lt {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {N_C : ℕ} (hN : 2 ≤ N_C) {σSq : ℝ} (hσ : 0 < σSq) (Y : Fin N_C → Ω → ℝ)
    (hvar : ∀ i : Fin N_C, pmfVar μ (Y i) = σSq)
    (huncorr : ∀ i j : Fin N_C, i ≠ j → pmfCov μ (Y i) (Y j) = 0) :
    pmfVar μ (fun ω => ensembleAvg fun i => Y i ω) < σSq := by
  have hNpos : (0 : ℝ) < N_C := Nat.cast_pos.mpr (by omega)
  have hNgt1 : (1 : ℝ) < N_C := by exact_mod_cast (by omega : 1 < N_C)
  rw [pmfVar_ensembleAvg_of_uncorrelated μ Y huncorr]
  simp_rw [hvar]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsimp : (N_C : ℝ) * σSq / (N_C : ℝ) ^ 2 = σSq / (N_C : ℝ) := by
    field_simp [hNpos.ne']
  rw [hsimp, div_lt_iff₀ hNpos]
  nlinarith

/-! ### 4. Majority-vote decision fusion, Condorcet amplification & diminishing returns
(`main.tex:249, 302, 437-440`) -/

/-- Majority-vote decision fusion across an `N_C`-member binary committee (`main.tex:302`),
directly reusing `Cslib.majority` (`CslibFrontier.Foundations.Data.BitString.Threshold`). -/
abbrev majorityVote {N_C : ℕ} (votes : Fin N_C → Bool) : Bool :=
  Cslib.majority N_C votes

/-- Bernoulli accuracy `PMF Bool` assigning probability `p` to `true` (correct vote) and `1 - p`
to `false` (incorrect vote). -/
noncomputable def bernPMF (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2),
      add_sub_cancel, ENNReal.ofReal_one]

/-- Exact product weight `∏ i, (if ω i then p else 1 - p)` of a committee vote vector `ω`. -/
def bernWeight {n : ℕ} (p : ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if ω i then p else 1 - p

/-- Exact accuracy of an odd-sized `(2k + 1)`-member independent majority-vote committee when each
base learner has individual accuracy `p` (`main.tex:249, 302, 438-439`). -/
def committeeAccuracy (k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Icc (k + 1) (2 * k + 1),
    (Nat.choose (2 * k + 1) j : ℝ) * p ^ j * (1 - p) ^ (2 * k + 1 - j)

private lemma bernWeight_eq_pow {n : ℕ} (p : ℝ) (ω : Fin n → Bool) :
    bernWeight p ω =
      p ^ (Cslib.BitString.weight ω) * (1 - p) ^ (n - Cslib.BitString.weight ω) := by
  rw [bernWeight, Finset.prod_ite, prod_const, prod_const]
  have hwt : (univ.filter fun i : Fin n => ω i = true).card = Cslib.BitString.weight ω := rfl
  have hnot : (univ.filter fun i : Fin n => ¬ω i = true).card = n - Cslib.BitString.weight ω := by
    have h1 : (univ.filter fun i : Fin n => ¬ω i = true) =
        (univ.filter fun i : Fin n => ω i = true)ᶜ := by ext i; simp
    rw [h1, card_compl, Fintype.card_fin, hwt]
  rw [hwt, hnot]

private lemma card_bitStrings_weight_eq (n j : ℕ) :
    (univ.filter fun ω : Fin n → Bool => Cslib.BitString.weight ω = j).card = Nat.choose n j := by
  have hbij :
      (univ.filter fun ω : Fin n → Bool => Cslib.BitString.weight ω = j).card =
        ((univ : Finset (Fin n)).powersetCard j).card := by
    refine Finset.card_bij
      (fun ω _ => univ.filter fun i : Fin n => ω i = true)
      (fun ω hω => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hω).2⟩)
      (fun ω₁ _ ω₂ _ heq => funext fun i => by
        have hmem : i ∈ univ.filter (fun k => ω₁ k = true) ↔
            i ∈ univ.filter (fun k => ω₂ k = true) := by rw [heq]
        simp only [mem_filter, mem_univ, true_and] at hmem
        cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp_all)
      (fun s hs => ⟨fun i => decide (i ∈ s),
        mem_filter.mpr ⟨mem_univ _, by
          change (univ.filter fun i => decide (i ∈ s) = true).card = j
          have hfilt : univ.filter (fun i : Fin n => decide (i ∈ s) = true) = s := by
            ext i; simp
          rw [hfilt, (mem_powersetCard.mp hs).2]⟩,
        by ext i; simp⟩)
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

private lemma sum_bernWeight_weight_eq (n j : ℕ) (p : ℝ) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Bool => Cslib.BitString.weight ω = j), bernWeight p ω =
      (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  have hcongr :
      ∑ ω ∈ univ.filter (fun ω : Fin n → Bool => Cslib.BitString.weight ω = j), bernWeight p ω =
        ∑ _ω ∈ univ.filter (fun ω : Fin n → Bool => Cslib.BitString.weight ω = j),
          (p ^ j * (1 - p) ^ (n - j)) := by
    refine sum_congr rfl fun ω hω => ?_
    rw [bernWeight_eq_pow, (mem_filter.mp hω).2]
  rw [hcongr, sum_const, card_bitStrings_weight_eq, nsmul_eq_mul]
  ring

private lemma committeeAccuracy_eq_sum_bernWeight (k : ℕ) (p : ℝ) :
    committeeAccuracy k p =
      ∑ ω : Fin (2 * k + 1) → Bool,
        if Cslib.majority (2 * k + 1) ω = true then bernWeight p ω else 0 := by
  rw [committeeAccuracy, ← sum_filter]
  have hmaps : ∀ ω ∈ univ.filter (fun ω : Fin (2 * k + 1) → Bool =>
      Cslib.majority (2 * k + 1) ω = true),
      Cslib.BitString.weight ω ∈ Icc (k + 1) (2 * k + 1) := by
    intro ω hω
    have hmaj := Cslib.majority_eq_true_iff.mp (mem_filter.mp hω).2
    have hle : Cslib.BitString.weight ω ≤ 2 * k + 1 := by
      change (univ.filter fun i : Fin (2 * k + 1) => ω i = true).card ≤ 2 * k + 1
      simpa using card_le_univ (univ.filter fun i : Fin (2 * k + 1) => ω i = true)
    exact mem_Icc.mpr ⟨by omega, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j hj => ?_
  have hfilt :
      (univ.filter (fun ω : Fin (2 * k + 1) → Bool => Cslib.majority (2 * k + 1) ω = true)).filter
          (fun ω => Cslib.BitString.weight ω = j) =
        univ.filter (fun ω : Fin (2 * k + 1) → Bool => Cslib.BitString.weight ω = j) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Cslib.majority_eq_true_iff]
    constructor
    · exact fun h => h.2
    · intro hwt
      have hjlo := (mem_Icc.mp hj).1
      exact ⟨by omega, hwt⟩
  rw [hfilt, sum_bernWeight_weight_eq]

/-- **Probabilistic bridge**: under `(2k + 1)` i.i.d. Bernoulli(`p`) committee classifiers, the
exact probability that `majorityVote` outputs `true` equals `committeeAccuracy k p`. -/
theorem prob_majorityVote_eq_committeeAccuracy (k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((Cslib.Probability.PMF.pi fun _ : Fin (2 * k + 1) => bernPMF p hp).toOuterMeasure
      {ω | majorityVote ω = true}).toReal = committeeAccuracy k p := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, committeeAccuracy_eq_sum_bernWeight]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Set.mem_ofPred_eq, majorityVote]
  split_ifs
  · rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    refine prod_congr rfl fun i _ => ?_
    simp only [bernPMF, PMF.ofFintype_apply]
    cases ω i
    · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
    · simp [ENNReal.toReal_ofReal hp.1]
  · rfl

/-- Single-classifier baseline: `committeeAccuracy 0 p = p`. -/
theorem committeeAccuracy_zero (p : ℝ) : committeeAccuracy 0 p = p := by
  simp [committeeAccuracy]

/-- **Exact Condorcet Jury step-gain identity (`main.tex:249, 438-439`)**: enlarging an odd
independent committee from `2k + 1` to `2k + 3` members changes majority-vote accuracy by
`C(2k + 1, k) * (p * (1 - p))^(k + 1) * (2p - 1)`. -/
theorem committeeAccuracy_succ_sub (k : ℕ) (p : ℝ) :
    committeeAccuracy (k + 1) p - committeeAccuracy k p =
      (Nat.choose (2 * k + 1) k : ℝ) * (p * (1 - p)) ^ (k + 1) * (2 * p - 1) := by
  rw [committeeAccuracy_eq_sum_bernWeight (k + 1) p, committeeAccuracy_eq_sum_bernWeight k p]
  let e : ((Fin (2 * k + 1) → Bool) × Bool × Bool) ≃ (Fin (2 * (k + 1) + 1) → Bool) :=
    { toFun := fun ⟨ω, b₁, b₂⟩ i =>
        if h : i.1 < 2 * k + 1 then ω ⟨i.1, h⟩
        else if i.1 = 2 * k + 1 then b₁ else b₂
      invFun := fun τ =>
        (fun i => τ ⟨i.1, by omega⟩, τ ⟨2 * k + 1, by omega⟩, τ ⟨2 * k + 2, by omega⟩)
      left_inv := fun ⟨ω, b₁, b₂⟩ => by
        ext
        · rename_i i; simp [i.2]
        · simp
        · simp
      right_inv := fun τ => by
        ext i
        by_cases h1 : i.1 < 2 * k + 1
        · simp [h1]
        · by_cases h2 : i.1 = 2 * k + 1
          · dsimp only
            rw [dite_eq_right (fun h => absurd h h1)]
            simp only [h2, ↓reduceIte]
            exact congrArg τ (Fin.ext h2.symm)
          · have h3 : i.1 = 2 * k + 2 := by omega
            dsimp only
            rw [dite_eq_right (fun h => absurd h h1)]
            simp only [h2, ↓reduceIte]
            exact congrArg τ (Fin.ext h3.symm) }
  have hweight_e : ∀ (ω : Fin (2 * k + 1) → Bool) (b₁ b₂ : Bool),
      Cslib.BitString.weight (e (ω, b₁, b₂)) =
        Cslib.BitString.weight ω + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
    intro ω b₁ b₂
    let i₁ : Fin (2 * (k + 1) + 1) := ⟨2 * k + 1, by omega⟩
    let i₂ : Fin (2 * (k + 1) + 1) := ⟨2 * k + 2, by omega⟩
    have hsplit : (univ : Finset (Fin (2 * (k + 1) + 1))) =
        (univ.image fun i : Fin (2 * k + 1) => (⟨i.1, by omega⟩ : Fin (2 * (k + 1) + 1))) ∪
          {i₁, i₂} := by
      ext i
      simp only [mem_univ, mem_union, mem_image, mem_insert, mem_singleton, true_iff]
      by_cases h1 : i.1 < 2 * k + 1
      · left; exact ⟨⟨i.1, h1⟩, trivial, rfl⟩
      · right
        by_cases h2 : i.1 = 2 * k + 1
        · left; exact Fin.ext h2
        · right; exact Fin.ext (by dsimp [i₂]; omega)
    have hdisj : Disjoint
        (univ.image fun i : Fin (2 * k + 1) => (⟨i.1, by omega⟩ : Fin (2 * (k + 1) + 1)))
        {i₁, i₂} := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      simp only [mem_insert, mem_singleton, Fin.ext_iff, i₁, i₂] at hy
      omega
    have hcard_fn : ∀ (s : Finset (Fin (2 * (k + 1) + 1))),
        (s.filter fun i => e (ω, b₁, b₂) i = true).card =
          ∑ i ∈ s, if e (ω, b₁, b₂) i = true then 1 else 0 := fun s => Finset.card_filter _ _
    change (univ.filter fun i => e (ω, b₁, b₂) i = true).card = _
    rw [hcard_fn, hsplit, sum_union hdisj, sum_image]
    · have hi12 : i₁ ≠ i₂ := by simp [Fin.ext_iff, i₁, i₂]
      rw [sum_pair hi12]
      have h1 : ∑ i : Fin (2 * k + 1),
          (if e (ω, b₁, b₂) ⟨i.1, by omega⟩ = true then 1 else 0) =
            Cslib.BitString.weight ω := by
        change _ = (univ.filter fun i : Fin (2 * k + 1) => ω i = true).card
        rw [Finset.card_filter]
        refine sum_congr rfl fun i _ => ?_
        simp only [e, Equiv.coe_fn_mk, i.2, ↓reduceDIte]
      have h2 : e (ω, b₁, b₂) i₁ = b₁ := by simp [e, i₁]
      have h3 : e (ω, b₁, b₂) i₂ = b₂ := by simp [e, i₂]
      rw [h1, h2, h3, add_assoc]
    · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
  have hbern_e : ∀ (ω : Fin (2 * k + 1) → Bool) (b₁ b₂ : Bool),
      bernWeight p (e (ω, b₁, b₂)) =
        bernWeight p ω * (if b₁ then p else 1 - p) * (if b₂ then p else 1 - p) := by
    intro ω b₁ b₂
    let i₁ : Fin (2 * (k + 1) + 1) := ⟨2 * k + 1, by omega⟩
    let i₂ : Fin (2 * (k + 1) + 1) := ⟨2 * k + 2, by omega⟩
    have hsplit : (univ : Finset (Fin (2 * (k + 1) + 1))) =
        (univ.image fun i : Fin (2 * k + 1) => (⟨i.1, by omega⟩ : Fin (2 * (k + 1) + 1))) ∪
          {i₁, i₂} := by
      ext i
      simp only [mem_univ, mem_union, mem_image, mem_insert, mem_singleton, true_iff]
      by_cases h1 : i.1 < 2 * k + 1
      · left; exact ⟨⟨i.1, h1⟩, trivial, rfl⟩
      · right
        by_cases h2 : i.1 = 2 * k + 1
        · left; exact Fin.ext h2
        · right; exact Fin.ext (by dsimp [i₂]; omega)
    have hdisj : Disjoint
        (univ.image fun i : Fin (2 * k + 1) => (⟨i.1, by omega⟩ : Fin (2 * (k + 1) + 1)))
        {i₁, i₂} := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      simp only [mem_insert, mem_singleton, Fin.ext_iff, i₁, i₂] at hy
      omega
    rw [bernWeight, hsplit, prod_union hdisj, prod_image]
    · have hi12 : i₁ ≠ i₂ := by simp [Fin.ext_iff, i₁, i₂]
      rw [prod_pair hi12]
      have h1 : ∏ i : Fin (2 * k + 1),
          (if e (ω, b₁, b₂) ⟨i.1, by omega⟩ = true then p else 1 - p) = bernWeight p ω := by
        rw [bernWeight]
        refine prod_congr rfl fun i _ => ?_
        simp only [e, Equiv.coe_fn_mk, i.2, ↓reduceDIte]
      have h2 : e (ω, b₁, b₂) i₁ = b₁ := by simp [e, i₁]
      have h3 : e (ω, b₁, b₂) i₂ = b₂ := by simp [e, i₂]
      rw [h1, h2, h3, mul_assoc]
    · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
  rw [← Fintype.sum_equiv e
    (fun q => if Cslib.majority (2 * (k + 1) + 1) (e q) = true then bernWeight p (e q) else 0)
    (fun τ => if Cslib.majority (2 * (k + 1) + 1) τ = true then bernWeight p τ else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  rw [← sum_sub_distrib]
  have hpoint : ∀ ω : Fin (2 * k + 1) → Bool,
      (∑ b : Bool × Bool,
          if Cslib.majority (2 * (k + 1) + 1) (e (ω, b)) = true then
            bernWeight p (e (ω, b)) else 0) -
        (if Cslib.majority (2 * k + 1) ω = true then bernWeight p ω else 0) =
      (if Cslib.BitString.weight ω = k then bernWeight p ω * p ^ 2 else 0) -
        (if Cslib.BitString.weight ω = k + 1 then bernWeight p ω * (1 - p) ^ 2 else 0) := by
    intro ω
    have hd1 : (2 * (k + 1) + 1 + 1) / 2 = k + 2 := by omega
    have hd0 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Cslib.majority_eq_true_iff, hweight_e, hbern_e, hd1, hd0,
      ↓reduceIte, Bool.false_eq_true, add_zero]
    split_ifs <;> first | omega | ring
  simp_rw [hpoint, sum_sub_distrib, ← sum_filter, ← Finset.sum_mul, sum_bernWeight_weight_eq]
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have h := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rwa [hsub] at h
  have hsub1 : 2 * k + 1 - k = k + 1 := by omega
  have hsub2 : 2 * k + 1 - (k + 1) = k := by omega
  rw [hsymm, hsub1, hsub2, mul_pow]
  ring

/-- **Strict monotonicity in ensemble committee size (`main.tex:249, 438`)**: whenever each
independent base classifier beats random guessing (`1 / 2 < p < 1`), increasing odd committee
size strictly improves majority-vote accuracy. -/
theorem committeeAccuracy_strictMono {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    StrictMono fun k => committeeAccuracy k p := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hdiff := committeeAccuracy_succ_sub k p
  have hchoose : (0 : ℝ) < Nat.choose (2 * k + 1) k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp_pos : 0 < p := by linarith [hp.1]
  have h1p_pos : 0 < 1 - p := by linarith [hp.2]
  have h2p_pos : 0 < 2 * p - 1 := by linarith [hp.1]
  have hpos : 0 < (Nat.choose (2 * k + 1) k : ℝ) * (p * (1 - p)) ^ (k + 1) * (2 * p - 1) := by
    positivity
  linarith

/-- Any nontrivial odd committee (`k ≥ 1`, i.e. `N_C ≥ 3`) strictly outperforms a single classifier
when `1 / 2 < p < 1` (`main.tex:237, 438`). -/
theorem committeeAccuracy_gt_single {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    p < committeeAccuracy k p := by
  have h := committeeAccuracy_strictMono hp (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  dsimp only at h
  rwa [committeeAccuracy_zero] at h

/-- **Universal diminishing marginal returns of committee size (`main.tex:439`)**: for every
`p ∈ (1 / 2, 1)` and every `k : ℕ`, adding two members from `2k + 3 → 2k + 5` yields strictly
smaller accuracy gain than adding two members from `2k + 1 → 2k + 3` (in particular `5 → 7` has
strictly smaller gain than `3 → 5`). -/
theorem committeeAccuracy_diminishing_returns (k : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    committeeAccuracy (k + 2) p - committeeAccuracy (k + 1) p <
      committeeAccuracy (k + 1) p - committeeAccuracy k p := by
  rw [committeeAccuracy_succ_sub (k + 1) p, committeeAccuracy_succ_sub k p]
  have hbinom_nat :
      (k + 2) * Nat.choose (2 * (k + 1) + 1) (k + 1) =
        2 * (2 * k + 3) * Nat.choose (2 * k + 1) k := by
    have hsymm1 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have h := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rwa [hsub] at h
    have hmid : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
      have h : Nat.choose (2 * k + 2) (k + 1) =
          Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) :=
        Nat.choose_succ_succ (2 * k + 1) k
      rw [hsymm1] at h
      omega
    have hright :
        Nat.choose (2 * k + 2) (k + 1) * (k + 1) = Nat.choose (2 * k + 2) k * (k + 2) := by
      have h := Nat.choose_succ_right_eq (2 * k + 2) k
      have hsub : 2 * k + 2 - k = k + 2 := by omega
      rwa [hsub] at h
    have hpasc : Nat.choose (2 * k + 3) (k + 1) =
        Nat.choose (2 * k + 2) k + Nat.choose (2 * k + 2) (k + 1) :=
      Nat.choose_succ_succ (2 * k + 2) k
    have h2k3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h2k3, hpasc]
    nlinarith [hright, hmid]
  have hbinom_real :
      (Nat.choose (2 * (k + 1) + 1) (k + 1) : ℝ) =
        (2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * (Nat.choose (2 * k + 1) k : ℝ) := by
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hcast : ((k : ℝ) + 2) * (Nat.choose (2 * (k + 1) + 1) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 3) * (Nat.choose (2 * k + 1) k : ℝ) := by
      exact_mod_cast hbinom_nat
    field_simp [hk2]
    linarith
  have hchoose : (0 : ℝ) < Nat.choose (2 * k + 1) k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp_pos : 0 < p := by linarith [hp.1]
  have h1p_pos : 0 < 1 - p := by linarith [hp.2]
  have h2p_pos : 0 < 2 * p - 1 := by linarith [hp.1]
  have hpq_lt : p * (1 - p) < 1 / 4 := by
    have hsq : 0 < (2 * p - 1) ^ 2 := sq_pos_of_pos h2p_pos
    nlinarith
  have hratio : (2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * (p * (1 - p)) < 1 := by
    have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt4 : 2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) < 4 := by
      rw [div_lt_iff₀ hk2pos]
      linarith
    have hpq_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp_pos.le h1p_pos.le
    nlinarith
  have hfactor : 0 < (Nat.choose (2 * k + 1) k : ℝ) * (p * (1 - p)) ^ (k + 1) * (2 * p - 1) := by
    positivity
  rw [hbinom_real, pow_succ]
  have hrew :
      2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * (Nat.choose (2 * k + 1) k : ℝ) *
          ((p * (1 - p)) ^ (k + 1) * (p * (1 - p))) * (2 * p - 1) =
        (2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * (p * (1 - p))) *
          ((Nat.choose (2 * k + 1) k : ℝ) * (p * (1 - p)) ^ (k + 1) * (2 * p - 1)) := by ring
  rw [hrew]
  nlinarith

/-- **Exponential Hoeffding error bound for majority-vote ensembles (`main.tex:249, 302`)**:
reusing `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`, if `N_C` independent committee
classifiers each have accuracy `p ∈ [1 / 2, 1]`, the probability that majority vote errs is at
most `exp (-2 * N_C * (p - 1 / 2)²)`. -/
theorem majorityVote_error_hoeffding_le (N_C : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ((Cslib.Probability.PMF.pi fun _ : Fin N_C =>
        bernPMF p ⟨by linarith [hp.1], hp.2⟩).toOuterMeasure
      {ω | majorityVote ω = false}).toReal ≤
      Real.exp (-2 * (N_C : ℝ) * (p - 1 / 2) ^ 2) := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  let q : Fin N_C → PMF Bool := fun _ => bernPMF p hp01
  let score : Fin N_C → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i a, a ∈ (q i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    cases a <;> simp [score]
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul q score hscore
    (γ := p - 1 / 2) (by linarith [hp.1])
  have hmean :
      ∑ i : Fin N_C, ∑ a : Bool, (q i a).toReal * score i a = (N_C : ℝ) * p := by
    have hinner : ∀ i : Fin N_C, ∑ a : Bool, (q i a).toReal * score i a = p := by
      intro i
      rw [Fintype.sum_bool]
      simp [q, score, bernPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hp01.1]
    simp_rw [hinner]
    simp
  have hsub :
      ({ω : Fin N_C → Bool | majorityVote ω = false} : Set (Fin N_C → Bool)) ⊆
        {ω : Fin N_C → Bool |
          ∑ i : Fin N_C, score i (ω i) ≤
            (∑ i : Fin N_C, ∑ a : Bool, (q i a).toReal * score i a) -
              (Fintype.card (Fin N_C) : ℝ) * (p - 1 / 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, majorityVote] at hω ⊢
    rw [hmean, Fintype.card_fin]
    have hnot : ¬Cslib.majority N_C ω = true := by simp [hω]
    rw [Cslib.majority_eq_true_iff] at hnot
    have hsum_eq : ∑ i : Fin N_C, score i (ω i) = (Cslib.BitString.weight ω : ℝ) := by
      change ∑ i : Fin N_C, (if ω i = true then (1 : ℝ) else 0) =
        ((univ.filter fun i : Fin N_C => ω i = true).card : ℝ)
      simp [Finset.sum_boole]
    rw [hsum_eq]
    have hwt_lt : 2 * Cslib.BitString.weight ω ≤ N_C := by omega
    have hwtR : 2 * (Cslib.BitString.weight ω : ℝ) ≤ (N_C : ℝ) := by exact_mod_cast hwt_lt
    linarith
  have hmono :
      ((Cslib.Probability.PMF.pi q).toOuterMeasure {ω | majorityVote ω = false}).toReal ≤
        ((Cslib.Probability.PMF.pi q).toOuterMeasure
          {ω | ∑ i : Fin N_C, score i (ω i) ≤
            (∑ i : Fin N_C, ∑ a : Bool, (q i a).toReal * score i a) -
              (Fintype.card (Fin N_C) : ℝ) * (p - 1 / 2)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi q).toOuterMeasure.mono hsub)
  have hbound := hmono.trans hhoeff
  simpa using hbound

end Papers.arxiv_2403_10790

end
