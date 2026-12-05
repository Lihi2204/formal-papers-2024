module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v1),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17751.Defs
public import Papers.arxiv_2412_17751.Prelims
public import PaperLib.Probability.GroupTesting.GreedyAdaptive
public import PaperLib.Probability.GroupTesting.GreedyAdaptiveBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 8 (Part A): Majority-Vote Repetition API and Noisy Bayesian Posterior

Formalizes the majority-vote repetition framework and exact noisy Bayesian posterior machinery
underlying Section 8 (`main.tex:1217-1333`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi
Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v1`):

1. **Majority-vote repetition library**: `majorityVoteTree`, `majErrorProb` with exact symmetry
   identities for odd repetition counts, exponential decay `majErrorProb_le_exp` and threshold
   `majErrorProb_ceil_le`, adaptive tree repetition `repeatTree`
   (`noisyAdaptiveErrorProb_repeatTree_le`, `noisyAdaptiveExpectedTests_repeatTree_le`), and
   semi-non-adaptive repetition `repeatSNAGT` with structural tree equivalence
   `repeatSNAGT_toDTree_eq_repeatTree`.
2. **Noisy Bayesian posterior & entropy telescoping**: `noisyOutcomeProb`, `noisyBayesUpdate`,
   weighted posterior branch expectation `bayesBranch`, exact entropy drop identity
   (`noisyBayesUpdate_entropy_drop`), balanced-test drop lower bound
   (`balanced_noisy_entropy_drop_ge`), and threshold equivalence
   `one_sub_rpow_lt_iff_logb_sub_binEntropy_pos`.

Theorem 8.1 (`theorem:noisyadapt`) and Stage-2 noisy individual testing are formalized in
`Part2_Sec8a_Adapt.lean`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity

/-! ### Part 1: Majority-Vote Repetition Library -/

/-- Auxiliary majority-vote query tree querying pool `Q` `rem` more times while accumulating
counts `trues` and `falses`, then branching to `cont (decide (falses < trues))`. -/
def majorityVoteTreeAux {V : Type*} (Q : Finset V) :
    ℕ → ℕ → ℕ → (Bool → AdaptiveAlgorithm V) → AdaptiveAlgorithm V
  | 0, trues, falses, cont => cont (decide (falses < trues))
  | rem + 1, trues, falses, cont =>
      .node Q fun b ↦
        if b then majorityVoteTreeAux Q rem (trues + 1) falses cont
        else majorityVoteTreeAux Q rem trues (falses + 1) cont

@[simp] lemma majorityVoteTreeAux_zero {V : Type*} (Q : Finset V) (trues falses : ℕ)
    (cont : Bool → AdaptiveAlgorithm V) :
    majorityVoteTreeAux Q 0 trues falses cont = cont (decide (falses < trues)) := by rfl

@[simp] lemma majorityVoteTreeAux_succ {V : Type*} (Q : Finset V) (rem trues falses : ℕ)
    (cont : Bool → AdaptiveAlgorithm V) :
    majorityVoteTreeAux Q (rem + 1) trues falses cont =
      .node Q fun b ↦
        if b then majorityVoteTreeAux Q rem (trues + 1) falses cont
        else majorityVoteTreeAux Q rem trues (falses + 1) cont := by rfl

/-- Majority-vote gadget repeating pool query `Q` `ℓ` times and feeding the strict majority
verdict into continuation `cont`. -/
def majorityVoteTree {V : Type*} (Q : Finset V) (ℓ : ℕ)
    (cont : Bool → AdaptiveAlgorithm V) : AdaptiveAlgorithm V :=
  majorityVoteTreeAux Q ℓ 0 0 cont

lemma majorityVoteTree_def {V : Type*} (Q : Finset V) (ℓ : ℕ)
    (cont : Bool → AdaptiveAlgorithm V) :
    majorityVoteTree Q ℓ cont = majorityVoteTreeAux Q ℓ 0 0 cont := by rfl

/-- Upper-tail binomial flip probability $\sum_{2k \ge \ell} \binom{\ell}{k} \delta^k
(1 - \delta)^{\ell - k}$; for odd $\ell$, this is the exact majority-vote error probability
under symmetric flip noise $\delta$. -/
def majErrorProb (δ : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    if ℓ ≤ 2 * k then (Nat.choose ℓ k : ℝ) * δ ^ k * (1 - δ) ^ (ℓ - k) else 0

lemma majErrorProb_def (δ : ℝ) (ℓ : ℕ) :
    majErrorProb δ ℓ =
      ∑ k ∈ Finset.range (ℓ + 1),
        if ℓ ≤ 2 * k then (Nat.choose ℓ k : ℝ) * δ ^ k * (1 - δ) ^ (ℓ - k) else 0 := by rfl

private def binomProb (δ : ℝ) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    if P k then (Nat.choose n k : ℝ) * δ ^ k * (1 - δ) ^ (n - k) else 0

private lemma binomProb_zero (δ : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    binomProb δ 0 P = if P 0 then 1 else 0 := by
  simp [binomProb]

private lemma binomProb_congr (δ : ℝ) (n : ℕ) {P Q : ℕ → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ k ≤ n, P k ↔ Q k) :
    binomProb δ n P = binomProb δ n Q := by
  unfold binomProb
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma binomProb_true (δ : ℝ) (n : ℕ) :
    binomProb δ n (fun _ ↦ True) = 1 := by
  unfold binomProb
  have h := add_pow δ (1 - δ) n
  have h1 : δ + (1 - δ) = 1 := by ring
  rw [h1, one_pow] at h
  refine (Finset.sum_congr rfl fun k _ ↦ by simp only [↓reduceIte]; ring).trans h.symm

private lemma binomProb_add_not (δ : ℝ) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    binomProb δ n P + binomProb δ n (fun k ↦ ¬ P k) = 1 := by
  rw [← binomProb_true δ n]
  unfold binomProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by by_cases h : P k <;> simp [h]

private lemma binomProb_succ (δ : ℝ) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    binomProb δ (n + 1) P =
      (1 - δ) * binomProb δ n P + δ * binomProb δ n (fun k ↦ P (k + 1)) := by
  unfold binomProb
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_range_succ' (f := fun k ↦ (1 - δ) * _), Finset.sum_range_succ (f := fun k ↦ δ * _)]
  have hmid :
      ∑ k ∈ Finset.range n,
        (if P (k + 1) then (Nat.choose (n + 1) (k + 1) : ℝ) * δ ^ (k + 1) *
            (1 - δ) ^ (n + 1 - (k + 1)) else 0) =
      (∑ k ∈ Finset.range n,
        (1 - δ) * (if P (k + 1) then (Nat.choose n (k + 1) : ℝ) * δ ^ (k + 1) *
            (1 - δ) ^ (n - (k + 1)) else 0)) +
      (∑ k ∈ Finset.range n,
        δ * (if P (k + 1) then (Nat.choose n k : ℝ) * δ ^ k * (1 - δ) ^ (n - k) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    by_cases hP : P (k + 1)
    · simp only [hP, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
        pow_succ]
      rw [hsub, pow_succ]; ring
    · simp [hP]
  rw [hmid]
  have h0 : (if P 0 then (Nat.choose (n + 1) 0 : ℝ) * δ ^ 0 * (1 - δ) ^ (n + 1 - 0) else 0) =
      (1 - δ) * (if P 0 then (Nat.choose n 0 : ℝ) * δ ^ 0 * (1 - δ) ^ (n - 0) else 0) := by
    by_cases hP : P 0
    · simp [hP, pow_succ]; ring
    · simp [hP]
  have hn : (if P (n + 1) then (Nat.choose (n + 1) (n + 1) : ℝ) * δ ^ (n + 1) *
        (1 - δ) ^ (n + 1 - (n + 1)) else 0) =
      δ * (if P (n + 1) then (Nat.choose n n : ℝ) * δ ^ n * (1 - δ) ^ (n - n) else 0) := by
    by_cases hP : P (n + 1)
    · simp [hP, pow_succ]; ring
    · simp [hP]
  rw [h0, hn]; ring

private lemma binomProb_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ)
    (P : ℕ → Prop) [DecidablePred P] : 0 ≤ binomProb δ n P := by
  unfold binomProb
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ0 _))
      (pow_nonneg (by linarith) _)
  · exact le_rfl

lemma majErrorProb_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ℓ : ℕ) :
    0 ≤ majErrorProb δ ℓ :=
  binomProb_nonneg hδ0 hδ1 ℓ (fun k ↦ ℓ ≤ 2 * k)

lemma majErrorProb_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ℓ : ℕ) :
    majErrorProb δ ℓ ≤ 1 := by
  have h := binomProb_add_not δ ℓ (fun k ↦ ℓ ≤ 2 * k)
  have hnn := binomProb_nonneg hδ0 hδ1 ℓ (fun k ↦ ¬ ℓ ≤ 2 * k)
  change binomProb δ ℓ (fun k ↦ ℓ ≤ 2 * k) ≤ 1
  linarith

/-- For `0 ≤ δ ≤ 1 / 2` and odd `ℓ`, the majority-vote flip probability is at most `1 / 2`. -/
lemma majErrorProb_le_half {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) {ℓ : ℕ} (hodd : Odd ℓ) :
    majErrorProb δ ℓ ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ := hodd
  have hcompl :
      binomProb δ (2 * m + 1) (fun k ↦ 2 * m + 1 ≤ 2 * k) ≤
      binomProb δ (2 * m + 1) (fun k ↦ ¬ 2 * m + 1 ≤ 2 * k) := by
    unfold binomProb
    rw [← Finset.sum_range_reflect (fun k ↦ if ¬ 2 * m + 1 ≤ 2 * k then
      (Nat.choose (2 * m + 1) k : ℝ) * δ ^ k * (1 - δ) ^ (2 * m + 1 - k) else 0) (2 * m + 1 + 1)]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkℓ : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub_idx : 2 * m + 1 + 1 - 1 - k = 2 * m + 1 - k := by omega
    rw [hsub_idx]
    by_cases h : 2 * m + 1 ≤ 2 * k
    · have h' : ¬ 2 * m + 1 ≤ 2 * (2 * m + 1 - k) := by omega
      simp only [h, h', not_false_eq_true, ↓reduceIte, Nat.choose_symm hkℓ, Nat.sub_sub_self hkℓ]
      set j := 2 * m + 1 - k
      have hk_eq : k = j + (2 * k - (2 * m + 1)) := by omega
      have hpow : δ ^ k * (1 - δ) ^ j ≤ δ ^ j * (1 - δ) ^ k := by
        rw [hk_eq, pow_add, pow_add]
        have hstep : δ ^ (2 * k - (2 * m + 1)) ≤ (1 - δ) ^ (2 * k - (2 * m + 1)) :=
          pow_le_pow_left₀ hδ0 (by linarith) _
        have hfac : 0 ≤ δ ^ j * (1 - δ) ^ j :=
          mul_nonneg (pow_nonneg hδ0 _) (pow_nonneg (by linarith) _)
        nlinarith
      have hch : (0 : ℝ) ≤ Nat.choose (2 * m + 1) k := Nat.cast_nonneg _
      nlinarith
    · have h' : 2 * m + 1 ≤ 2 * (2 * m + 1 - k) := by omega
      simp [h, h']
  have hsum := binomProb_add_not δ (2 * m + 1) (fun k ↦ 2 * m + 1 ≤ 2 * k)
  change binomProb δ (2 * m + 1) (fun k ↦ 2 * m + 1 ≤ 2 * k) ≤ 1 / 2
  linarith

/-- Elementary Chernoff-Hoeffding exponential upper bound on `majErrorProb`: for `0 ≤ δ < 1 / 2`
and any `ℓ : ℕ`, `majErrorProb δ ℓ ≤ exp(-ℓ (1 - 2δ)^2 / 2)`. -/
theorem majErrorProb_le_exp {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (ℓ : ℕ) :
    majErrorProb δ ℓ ≤ Real.exp (-(ℓ : ℝ) * (1 - 2 * δ) ^ 2 / 2) := by
  set a : ℝ := Real.sqrt (δ * (1 - δ))
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = δ * (1 - δ) := Real.sq_sqrt (mul_nonneg hδ0 (by linarith))
  have hterm : ∀ k ∈ Finset.range (ℓ + 1),
      (if ℓ ≤ 2 * k then (Nat.choose ℓ k : ℝ) * δ ^ k * (1 - δ) ^ (ℓ - k) else 0) ≤
        (Nat.choose ℓ k : ℝ) * a ^ ℓ := by
    intro k hk
    have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h2k : ℓ ≤ 2 * k
    · simp only [h2k, ↓reduceIte]
      have hle : δ ^ k * (1 - δ) ^ (ℓ - k) ≤ a ^ ℓ := by
        have hsq : (δ ^ k * (1 - δ) ^ (ℓ - k)) ^ 2 ≤ (a ^ ℓ) ^ 2 := by
          have hlhs : (δ ^ k * (1 - δ) ^ (ℓ - k)) ^ 2 =
              δ ^ ℓ * δ ^ (2 * k - ℓ) * (1 - δ) ^ (2 * (ℓ - k)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            have h1 : k * 2 = ℓ + (2 * k - ℓ) := by omega
            have h2 : (ℓ - k) * 2 = 2 * (ℓ - k) := by ring
            rw [h1, h2, pow_add]
          have hrhs : (a ^ ℓ) ^ 2 =
              δ ^ ℓ * (1 - δ) ^ (2 * k - ℓ) * (1 - δ) ^ (2 * (ℓ - k)) := by
            rw [← pow_mul, mul_comm ℓ 2, pow_mul, ha_sq, mul_pow]
            have h2 : ℓ = (2 * k - ℓ) + 2 * (ℓ - k) := by omega
            calc
              δ ^ ℓ * (1 - δ) ^ ℓ = δ ^ ℓ * (1 - δ) ^ ((2 * k - ℓ) + 2 * (ℓ - k)) := by rw [← h2]
              _ = δ ^ ℓ * (1 - δ) ^ (2 * k - ℓ) * (1 - δ) ^ (2 * (ℓ - k)) := by
                rw [pow_add, mul_assoc]
          rw [hlhs, hrhs]
          have hstep : δ ^ (2 * k - ℓ) ≤ (1 - δ) ^ (2 * k - ℓ) :=
            pow_le_pow_left₀ hδ0 (by linarith) _
          have hfac : 0 ≤ δ ^ ℓ * (1 - δ) ^ (2 * (ℓ - k)) :=
            mul_nonneg (pow_nonneg hδ0 _) (pow_nonneg (by linarith) _)
          nlinarith
        nlinarith [pow_nonneg hδ0 k, pow_nonneg (by linarith : 0 ≤ 1 - δ) (ℓ - k),
          pow_nonneg ha_nn ℓ]
      have hch : (0 : ℝ) ≤ Nat.choose ℓ k := Nat.cast_nonneg _
      nlinarith
    · simp only [h2k, ↓reduceIte]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha_nn _)
  have hsum : majErrorProb δ ℓ ≤ (2 * a) ^ ℓ := by
    calc
      majErrorProb δ ℓ ≤ ∑ k ∈ Finset.range (ℓ + 1), (Nat.choose ℓ k : ℝ) * a ^ ℓ :=
        Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range (ℓ + 1), (Nat.choose ℓ k : ℝ)) * a ^ ℓ := by rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ ℓ * a ^ ℓ := by
        have h := add_pow (1 : ℝ) (1 : ℝ) ℓ
        norm_num at h; rw [← h]
      _ = (2 * a) ^ ℓ := by rw [mul_pow]
  have h2a_le : 2 * a ≤ Real.exp (-(1 - 2 * δ) ^ 2 / 2) := by
    have hsq : (2 * a) ^ 2 ≤ (Real.exp (-(1 - 2 * δ) ^ 2 / 2)) ^ 2 := by
      have h1 : (2 * a) ^ 2 = 1 - (1 - 2 * δ) ^ 2 := by
        calc
          (2 * a) ^ 2 = 4 * a ^ 2 := by ring
          _ = 4 * (δ * (1 - δ)) := by rw [ha_sq]
          _ = 1 - (1 - 2 * δ) ^ 2 := by ring
      have h2 : (Real.exp (-(1 - 2 * δ) ^ 2 / 2)) ^ 2 = Real.exp (-(1 - 2 * δ) ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h1, h2]
      linarith [Real.add_one_le_exp (-(1 - 2 * δ) ^ 2)]
    nlinarith [Real.exp_pos (-(1 - 2 * δ) ^ 2 / 2)]
  calc
    majErrorProb δ ℓ ≤ (2 * a) ^ ℓ := hsum
    _ ≤ (Real.exp (-(1 - 2 * δ) ^ 2 / 2)) ^ ℓ := pow_le_pow_left₀ (by linarith) h2a_le ℓ
    _ = Real.exp (-(ℓ : ℝ) * (1 - 2 * δ) ^ 2 / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Odd repetition threshold guaranteeing majority-vote flip probability at most `1 / x` for every
`x > 0` and symmetric flip probability `δ ∈ [0, 1/2)`. -/
theorem majErrorProb_ceil_le {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hx : 0 < x) :
    majErrorProb δ (2 * Nat.ceil (Real.log x / (1 - 2 * δ) ^ 2) + 1) ≤ 1 / x := by
  set γ : ℝ := (1 - 2 * δ) ^ 2
  have hγ : 0 < γ := sq_pos_of_pos (by linarith)
  have hge : 2 * (Real.log x / γ) ≤
      ((2 * Nat.ceil (Real.log x / γ) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (Real.log x / γ); push_cast; linarith
  have hexp_le : -((2 * Nat.ceil (Real.log x / γ) + 1 : ℕ) : ℝ) * γ / 2 ≤ -Real.log x := by
    have hmul := mul_le_mul_of_nonneg_right hge hγ.le
    have hsimp : 2 * (Real.log x / γ) * γ = 2 * Real.log x := by field_simp [hγ.ne']
    linarith
  calc
    majErrorProb δ (2 * Nat.ceil (Real.log x / γ) + 1)
        ≤ Real.exp (-((2 * Nat.ceil (Real.log x / γ) + 1 : ℕ) : ℝ) * γ / 2) :=
          majErrorProb_le_exp hδ0 hδ1 _
    _ ≤ Real.exp (-Real.log x) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / x := by rw [Real.exp_neg, Real.exp_log hx, one_div]

private def majFlipPred (rTrue : Bool) (rem trues falses k : ℕ) : Prop :=
  if rTrue then trues + rem ≤ falses + 2 * k else falses + rem < trues + 2 * k

private instance (rTrue : Bool) (rem trues falses : ℕ) :
    DecidablePred (majFlipPred rTrue rem trues falses) := by
  intro k; unfold majFlipPred; cases rTrue <;> infer_instance

private lemma eval_majorityVoteTreeAux {V : Type*} (Q : Finset V) (δ a : ℝ) (rTrue : Bool)
    (F : AdaptiveAlgorithm V → ℝ)
    (hnode : ∀ k : Bool → AdaptiveAlgorithm V,
      F (.node Q k) = a + (1 - δ) * F (k rTrue) + δ * F (k (!rTrue)))
    (cont : Bool → AdaptiveAlgorithm V) :
    ∀ (rem trues falses : ℕ),
      F (majorityVoteTreeAux Q rem trues falses cont) =
        (rem : ℝ) * a +
          (1 - binomProb δ rem (majFlipPred rTrue rem trues falses)) * F (cont rTrue) +
          binomProb δ rem (majFlipPred rTrue rem trues falses) * F (cont (!rTrue))
  | 0, trues, falses => by
      simp only [majorityVoteTreeAux_zero, Nat.cast_zero, zero_mul, zero_add, binomProb_zero,
        majFlipPred]
      cases rTrue
      · by_cases hlt : falses < trues <;> simp [hlt]
      · by_cases hlt : falses < trues
        · have hle : ¬ trues ≤ falses := by omega
          simp [hlt, hle]
        · have hle : trues ≤ falses := by omega
          simp [hlt, hle]
  | rem + 1, trues, falses => by
      rw [majorityVoteTreeAux_succ, hnode]
      have hrec := binomProb_succ δ rem (majFlipPred rTrue (rem + 1) trues falses)
      cases rTrue
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        rw [eval_majorityVoteTreeAux Q δ a false F hnode cont rem trues (falses + 1),
          eval_majorityVoteTreeAux Q δ a false F hnode cont rem (trues + 1) falses]
        have h1 : binomProb δ rem (majFlipPred false rem trues (falses + 1)) =
            binomProb δ rem (majFlipPred false (rem + 1) trues falses) :=
          binomProb_congr δ rem fun k _ ↦ by simp [majFlipPred]; omega
        have h2 : binomProb δ rem (majFlipPred false rem (trues + 1) falses) =
            binomProb δ rem (fun k ↦ majFlipPred false (rem + 1) trues falses (k + 1)) :=
          binomProb_congr δ rem fun k _ ↦ by simp [majFlipPred]; omega
        simp only [Bool.not_false] at *
        rw [h1, h2, hrec, Nat.cast_add, Nat.cast_one]; ring
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        rw [eval_majorityVoteTreeAux Q δ a true F hnode cont rem (trues + 1) falses,
          eval_majorityVoteTreeAux Q δ a true F hnode cont rem trues (falses + 1)]
        have h1 : binomProb δ rem (majFlipPred true rem (trues + 1) falses) =
            binomProb δ rem (majFlipPred true (rem + 1) trues falses) :=
          binomProb_congr δ rem fun k _ ↦ by simp [majFlipPred]; omega
        have h2 : binomProb δ rem (majFlipPred true rem trues (falses + 1)) =
            binomProb δ rem (fun k ↦ majFlipPred true (rem + 1) trues falses (k + 1)) :=
          binomProb_congr δ rem fun k _ ↦ by simp [majFlipPred]; omega
        simp only [Bool.not_true] at *
        rw [h1, h2, hrec, Nat.cast_add, Nat.cast_one]; ring

private lemma binomProb_majFlipPred_odd (δ : ℝ) (rTrue : Bool) {ℓ : ℕ} (hodd : Odd ℓ) :
    binomProb δ ℓ (majFlipPred rTrue ℓ 0 0) = majErrorProb δ ℓ := by
  obtain ⟨m, rfl⟩ := hodd
  refine binomProb_congr δ (2 * m + 1) fun k _ ↦ ?_
  cases rTrue
  · simp [majFlipPred]; omega
  · simp [majFlipPred]

/-- Exact noisy expected cost symmetry identity for `majorityVoteTree` with odd repetition `ℓ`. -/
theorem noisyExpectedCost_majorityVoteTree {V : Type*} [DecidableEq V]
    (δ : ℝ) (e Q : Finset V) {ℓ : ℕ} (hodd : Odd ℓ) (cont : Bool → AdaptiveAlgorithm V) :
    noisyExpectedCost δ e (majorityVoteTree Q ℓ cont) =
      (ℓ : ℝ) + (1 - majErrorProb δ ℓ) * noisyExpectedCost δ e (cont (testOutcome e Q)) +
        majErrorProb δ ℓ * noisyExpectedCost δ e (cont (!testOutcome e Q)) := by
  rw [majorityVoteTree_def,
    eval_majorityVoteTreeAux Q δ 1 (testOutcome e Q) (noisyExpectedCost δ e)
      (fun k ↦ noisyExpectedCost_node δ e Q k) cont ℓ 0 0,
    binomProb_majFlipPred_odd δ _ hodd, mul_one]

/-- Exact noisy recovery probability symmetry identity for `majorityVoteTree` with odd `ℓ`. -/
theorem noisySuccessProb_majorityVoteTree {V : Type*} [DecidableEq V]
    (δ : ℝ) (e Q : Finset V) {ℓ : ℕ} (hodd : Odd ℓ) (cont : Bool → AdaptiveAlgorithm V) :
    noisySuccessProb δ e (majorityVoteTree Q ℓ cont) =
      (1 - majErrorProb δ ℓ) * noisySuccessProb δ e (cont (testOutcome e Q)) +
        majErrorProb δ ℓ * noisySuccessProb δ e (cont (!testOutcome e Q)) := by
  rw [majorityVoteTree_def,
    eval_majorityVoteTreeAux Q δ 0 (testOutcome e Q) (noisySuccessProb δ e)
      (fun k ↦ by rw [noisySuccessProb_node]; ring) cont ℓ 0 0,
    binomProb_majFlipPred_odd δ _ hodd, mul_zero, zero_add]

/-- Maximum root-to-leaf depth of an adaptive decision tree `T`. -/
def dtreeMaxDepth {V : Type*} : AdaptiveAlgorithm V → ℕ
  | .leaf _ => 0
  | .node _ cont => 1 + max (dtreeMaxDepth (cont false)) (dtreeMaxDepth (cont true))

@[simp] lemma dtreeMaxDepth_leaf {V : Type*} (S : Finset V) :
    dtreeMaxDepth (.leaf S : AdaptiveAlgorithm V) = 0 := by rfl

@[simp] lemma dtreeMaxDepth_node {V : Type*} (Q : Finset V) (cont : Bool → AdaptiveAlgorithm V) :
    dtreeMaxDepth (.node Q cont) =
      1 + max (dtreeMaxDepth (cont false)) (dtreeMaxDepth (cont true)) := by rfl

/-- Majority-vote repetition transform `repeatTree ℓ T` replacing every internal query of `T`
with `ℓ` repetitions followed by a majority vote. -/
def repeatTree {V : Type*} (ℓ : ℕ) : AdaptiveAlgorithm V → AdaptiveAlgorithm V
  | .leaf S => .leaf S
  | .node Q cont => majorityVoteTree Q ℓ fun b ↦ repeatTree ℓ (cont b)

@[simp] lemma repeatTree_leaf {V : Type*} (ℓ : ℕ) (S : Finset V) :
    repeatTree ℓ (.leaf S : AdaptiveAlgorithm V) = .leaf S := by rfl

@[simp] lemma repeatTree_node {V : Type*} (ℓ : ℕ) (Q : Finset V)
    (cont : Bool → AdaptiveAlgorithm V) :
    repeatTree ℓ (.node Q cont) = majorityVoteTree Q ℓ fun b ↦ repeatTree ℓ (cont b) := by rfl

lemma noisySuccessProb_nonneg {V : Type*} [DecidableEq V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (e : Finset V) :
    ∀ T : AdaptiveAlgorithm V, 0 ≤ noisySuccessProb δ e T
  | .leaf S => by simp only [noisySuccessProb_leaf]; split_ifs <;> norm_num
  | .node Q cont => by
      rw [noisySuccessProb_node]
      exact add_nonneg (mul_nonneg (by linarith) (noisySuccessProb_nonneg hδ0 hδ1 e _))
        (mul_nonneg hδ0 (noisySuccessProb_nonneg hδ0 hδ1 e _))

private lemma noisyExpectedCost_nonneg {V : Type*} [DecidableEq V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (e : Finset V) :
    ∀ T : AdaptiveAlgorithm V, 0 ≤ noisyExpectedCost δ e T
  | .leaf _ => by simp
  | .node Q cont => by
      rw [noisyExpectedCost_node]
      nlinarith [noisyExpectedCost_nonneg hδ0 hδ1 e (cont (groupOracle (edgeIndicator e) Q)),
        noisyExpectedCost_nonneg hδ0 hδ1 e (cont (!groupOracle (edgeIndicator e) Q))]

private lemma noisyExpectedCost_repeatTree_le_mul_depth {V : Type*} [DecidableEq V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ℓ : ℕ} (hodd : Odd ℓ) (e : Finset V) :
    ∀ T : AdaptiveAlgorithm V,
      noisyExpectedCost δ e (repeatTree ℓ T) ≤ (ℓ : ℝ) * (dtreeMaxDepth T : ℝ)
  | .leaf _ => by simp
  | .node Q cont => by
      rw [repeatTree_node, noisyExpectedCost_majorityVoteTree δ e Q hodd, dtreeMaxDepth_node]
      have hp0 := majErrorProb_nonneg hδ0 hδ1 ℓ
      have hp1 := majErrorProb_le_one hδ0 hδ1 ℓ
      have ih1 := noisyExpectedCost_repeatTree_le_mul_depth hδ0 hδ1 hodd e
        (cont (testOutcome e Q))
      have ih2 := noisyExpectedCost_repeatTree_le_mul_depth hδ0 hδ1 hodd e
        (cont (!testOutcome e Q))
      have hle1 : (dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) ≤
          (max (dtreeMaxDepth (cont false)) (dtreeMaxDepth (cont true)) : ℕ) := by
        exact_mod_cast
          (by cases testOutcome e Q <;> [exact le_max_left _ _; exact le_max_right _ _])
      have hle2 : (dtreeMaxDepth (cont (!testOutcome e Q)) : ℝ) ≤
          (max (dtreeMaxDepth (cont false)) (dtreeMaxDepth (cont true)) : ℕ) := by
        exact_mod_cast
          (by cases testOutcome e Q <;> [exact le_max_right _ _; exact le_max_left _ _])
      have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      push_cast at hle1 hle2 ⊢
      have h1 : (1 - majErrorProb δ ℓ) *
          noisyExpectedCost δ e (repeatTree ℓ (cont (testOutcome e Q))) ≤
          (1 - majErrorProb δ ℓ) * ((ℓ : ℝ) * max (dtreeMaxDepth (cont false) : ℝ)
            (dtreeMaxDepth (cont true) : ℝ)) :=
        mul_le_mul_of_nonneg_left (ih1.trans (mul_le_mul_of_nonneg_left hle1 hℓ0)) (by linarith)
      have h2 : majErrorProb δ ℓ *
          noisyExpectedCost δ e (repeatTree ℓ (cont (!testOutcome e Q))) ≤
          majErrorProb δ ℓ * ((ℓ : ℝ) * max (dtreeMaxDepth (cont false) : ℝ)
            (dtreeMaxDepth (cont true) : ℝ)) :=
        mul_le_mul_of_nonneg_left (ih2.trans (mul_le_mul_of_nonneg_left hle2 hℓ0)) hp0
      linarith

private lemma noisySuccessProb_repeatTree_ge {V : Type*} [DecidableEq V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ℓ : ℕ} (hodd : Odd ℓ) (e : Finset V) :
    ∀ T : AdaptiveAlgorithm V,
      (if adaptiveEstimate T e = e then (1 : ℝ) else 0) -
          (dtreeMaxDepth T : ℝ) * majErrorProb δ ℓ ≤
        noisySuccessProb δ e (repeatTree ℓ T)
  | .leaf S => by
      change (if hypergraphEval (.leaf S) e = e then (1 : ℝ) else 0) - _ ≤ _
      simp
  | .node Q cont => by
      rw [repeatTree_node, noisySuccessProb_majorityVoteTree δ e Q hodd, dtreeMaxDepth_node]
      have hp0 := majErrorProb_nonneg hδ0 hδ1 ℓ
      have hp1 := majErrorProb_le_one hδ0 hδ1 ℓ
      have ih := noisySuccessProb_repeatTree_ge hδ0 hδ1 hodd e (cont (testOutcome e Q))
      have hnn := noisySuccessProb_nonneg hδ0 hδ1 e (repeatTree ℓ (cont (!testOutcome e Q)))
      have hle : (dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) ≤
          (max (dtreeMaxDepth (cont false)) (dtreeMaxDepth (cont true)) : ℕ) := by
        exact_mod_cast
          (by cases testOutcome e Q <;> [exact le_max_left _ _; exact le_max_right _ _])
      have hind : (if adaptiveEstimate (.node Q cont) e = e then (1 : ℝ) else 0) =
          if adaptiveEstimate (cont (testOutcome e Q)) e = e then 1 else 0 := by
        change (if hypergraphEval (.node Q cont) e = e then (1 : ℝ) else 0) = _
        rw [hypergraphEval_node]
      have hind_le : (if adaptiveEstimate (cont (testOutcome e Q)) e =
        e then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      rw [hind]; push_cast at hle ⊢
      have h1 : (1 - majErrorProb δ ℓ) *
          ((if adaptiveEstimate (cont (testOutcome e Q)) e = e then (1 : ℝ) else 0) -
            (dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) * majErrorProb δ ℓ) ≤
          (1 - majErrorProb δ ℓ) *
            noisySuccessProb δ e (repeatTree ℓ (cont (testOutcome e Q))) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 : 0 ≤ majErrorProb δ ℓ *
          noisySuccessProb δ e (repeatTree ℓ (cont (!testOutcome e Q))) :=
        mul_nonneg hp0 hnn
      have h3 : (dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) * majErrorProb δ ℓ ≤
          max (dtreeMaxDepth (cont false) : ℝ) (dtreeMaxDepth (cont true) : ℝ) *
            majErrorProb δ ℓ :=
        mul_le_mul_of_nonneg_right hle hp0
      have h4 : 0 ≤ (dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) *
          majErrorProb δ ℓ * majErrorProb δ ℓ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0) hp0
      have h5 : (if adaptiveEstimate (cont (testOutcome e Q)) e = e then (1 : ℝ) else 0) *
          majErrorProb δ ℓ ≤ majErrorProb δ ℓ := by nlinarith
      linarith

private lemma noisyExpectedCost_repeatTree_le {V : Type*} [DecidableEq V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ℓ : ℕ} (hodd : Odd ℓ) (e : Finset V) :
    ∀ T : AdaptiveAlgorithm V,
      noisyExpectedCost δ e (repeatTree ℓ T) ≤
        (ℓ : ℝ) * (adaptiveTests T e : ℝ) +
          (ℓ : ℝ) * (dtreeMaxDepth T : ℝ) ^ 2 * majErrorProb δ ℓ
  | .leaf S => by
      change noisyExpectedCost δ e (.leaf S) ≤
        (ℓ : ℝ) * (hypergraphCost (.leaf S) e : ℝ) + _
      simp
  | .node Q cont => by
      rw [repeatTree_node, noisyExpectedCost_majorityVoteTree δ e Q hodd, dtreeMaxDepth_node]
      have hp0 := majErrorProb_nonneg hδ0 hδ1 ℓ
      have hp1 := majErrorProb_le_one hδ0 hδ1 ℓ
      have ih := noisyExpectedCost_repeatTree_le hδ0 hδ1 hodd e (cont (testOutcome e Q))
      have hbad := noisyExpectedCost_repeatTree_le_mul_depth hδ0 hδ1 hodd e
        (cont (!testOutcome e Q))
      have hcost_nn := noisyExpectedCost_nonneg hδ0 hδ1 e (repeatTree ℓ (cont (testOutcome e Q)))
      set m : ℕ := max (dtreeMaxDepth (cont false)) (dtreeMaxDepth (cont true))
      have hle1 : (dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) ≤ m := by
        exact_mod_cast
          (by cases testOutcome e Q <;> [exact le_max_left _ _; exact le_max_right _ _])
      have hle2 : (dtreeMaxDepth (cont (!testOutcome e Q)) : ℝ) ≤ m := by
        exact_mod_cast
          (by cases testOutcome e Q <;> [exact le_max_right _ _; exact le_max_left _ _])
      have hsq : (dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) ^ 2 +
          (dtreeMaxDepth (cont (!testOutcome e Q)) : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m,
          Nat.cast_nonneg (α := ℝ) (dtreeMaxDepth (cont (testOutcome e Q)))]
      have htest : (adaptiveTests (.node Q cont) e : ℝ) =
          1 + (adaptiveTests (cont (testOutcome e Q)) e : ℝ) := by
        change (hypergraphCost (.node Q cont) e : ℝ) = _
        rw [hypergraphCost_node]; push_cast; rfl
      rw [htest]
      have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      have hstep1 : (1 - majErrorProb δ ℓ) *
          noisyExpectedCost δ e (repeatTree ℓ (cont (testOutcome e Q))) ≤
          noisyExpectedCost δ e (repeatTree ℓ (cont (testOutcome e Q))) := by nlinarith
      have hstep2 : majErrorProb δ ℓ *
          noisyExpectedCost δ e (repeatTree ℓ (cont (!testOutcome e Q))) ≤
          (ℓ : ℝ) * (dtreeMaxDepth (cont (!testOutcome e Q)) : ℝ) * majErrorProb δ ℓ := by
        nlinarith
      have hcomb : (ℓ : ℝ) * majErrorProb δ ℓ *
          ((dtreeMaxDepth (cont (testOutcome e Q)) : ℝ) ^ 2 +
            (dtreeMaxDepth (cont (!testOutcome e Q)) : ℝ)) ≤
          (ℓ : ℝ) * majErrorProb δ ℓ * (1 + (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hℓ0 hp0)
      push_cast; linarith

/-- Error probability bound for repeating every test of adaptive tree `T` `ℓ` times (odd `ℓ`). -/
theorem noisyAdaptiveErrorProb_repeatTree_le {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {ℓ : ℕ} (hodd : Odd ℓ) (T : AdaptiveAlgorithm V) :
    noisyAdaptiveErrorProb 𝒟 δ (repeatTree ℓ T) ≤
      adaptiveErrorProb 𝒟 T + (dtreeMaxDepth T : ℝ) * majErrorProb δ ℓ := by
  change noisyTreeErrorProb 𝒟 δ (repeatTree ℓ T) ≤ _
  rw [noisyTreeErrorProb_def, noisyTreeSuccessProb_def]
  have h1 := hypergraphSuccessProb_add_errorProb 𝒟 T
  have hsucc : adaptiveSuccessProb 𝒟 T - (dtreeMaxDepth T : ℝ) * majErrorProb δ ℓ ≤
      ∑ e : Finset V, (𝒟 e).toReal * noisySuccessProb δ e (repeatTree ℓ T) := by
    calc
      adaptiveSuccessProb 𝒟 T - (dtreeMaxDepth T : ℝ) * majErrorProb δ ℓ
          = (∑ e : Finset V, (𝒟 e).toReal * (if adaptiveEstimate T e = e then 1 else 0)) -
              (∑ e : Finset V, (𝒟 e).toReal) * ((dtreeMaxDepth T : ℝ) * majErrorProb δ ℓ) := by
            rw [𝒟.sum_toReal_eq_one, one_mul]
            congr 1; change hypergraphSuccessProb 𝒟 T = _; rw [hypergraphSuccessProb_def]
            refine Finset.sum_congr rfl fun e _ ↦ by
              change (if adaptiveEstimate T e = e then (𝒟 e).toReal else 0) = _
              split_ifs <;> ring
      _ = ∑ e : Finset V, (𝒟 e).toReal *
            ((if adaptiveEstimate T e = e then 1 else 0) -
              (dtreeMaxDepth T : ℝ) * majErrorProb δ ℓ) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ ↦ by ring
      _ ≤ ∑ e : Finset V, (𝒟 e).toReal * noisySuccessProb δ e (repeatTree ℓ T) :=
            Finset.sum_le_sum fun e _ ↦
              mul_le_mul_of_nonneg_left
                (noisySuccessProb_repeatTree_ge hδ0 (by linarith) hodd e T) ENNReal.toReal_nonneg
  linarith

/-- Expected test-count bound for repeating every test of adaptive tree `T` `ℓ` times (odd `ℓ`). -/
theorem noisyAdaptiveExpectedTests_repeatTree_le {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {ℓ : ℕ} (hodd : Odd ℓ) (T : AdaptiveAlgorithm V) :
    noisyAdaptiveExpectedTests 𝒟 δ (repeatTree ℓ T) ≤
      (ℓ : ℝ) * adaptiveExpectedTests 𝒟 T +
        (ℓ : ℝ) * (dtreeMaxDepth T : ℝ) ^ 2 * majErrorProb δ ℓ := by
  change noisyTreeExpectedCost 𝒟 δ (repeatTree ℓ T) ≤ _
  rw [noisyTreeExpectedCost_def]
  calc
    ∑ e : Finset V, (𝒟 e).toReal * noisyExpectedCost δ e (repeatTree ℓ T)
        ≤ ∑ e : Finset V, (𝒟 e).toReal *
            ((ℓ : ℝ) * (adaptiveTests T e : ℝ) +
              (ℓ : ℝ) * (dtreeMaxDepth T : ℝ) ^ 2 * majErrorProb δ ℓ) :=
          Finset.sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left
              (noisyExpectedCost_repeatTree_le hδ0 (by linarith) hodd e T) ENNReal.toReal_nonneg
    _ = (ℓ : ℝ) * (∑ e : Finset V, (𝒟 e).toReal * (adaptiveTests T e : ℝ)) +
          (∑ e : Finset V, (𝒟 e).toReal) *
            ((ℓ : ℝ) * (dtreeMaxDepth T : ℝ) ^ 2 * majErrorProb δ ℓ) := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
    _ = (ℓ : ℝ) * adaptiveExpectedTests 𝒟 T +
          (ℓ : ℝ) * (dtreeMaxDepth T : ℝ) ^ 2 * majErrorProb δ ℓ := by
          rw [𝒟.sum_toReal_eq_one, one_mul]
          congr 1; exact (hypergraphExpectedCost_def 𝒟 T).symm ▸ rfl

/-- Majority verdict of the `j`-th length-`ℓ` block in a bit history `hist : Fin m → Bool`. -/
def blockMajorityAt (ℓ : ℕ) {m : ℕ} (hist : Fin m → Bool) (j : ℕ)
    (hj : ℓ * (j + 1) ≤ m) : Bool :=
  let trues := (Finset.univ.filter fun i : Fin ℓ ↦
    hist ⟨ℓ * j + i.1, by have := i.2; nlinarith⟩ = true).card
  let falses := (Finset.univ.filter fun i : Fin ℓ ↦
    hist ⟨ℓ * j + i.1, by have := i.2; nlinarith⟩ = false).card
  decide (falses < trues)

/-- Blockwise majority summary mapping a length-`m` bit history to `m / ℓ` majority verdicts. -/
def blockMajority (ℓ : ℕ) {m : ℕ} (hist : Fin m → Bool) : Fin (m / ℓ) → Bool :=
  fun j ↦ blockMajorityAt ℓ hist j.1 (by
    have h1 : j.1 + 1 ≤ m / ℓ := j.2
    calc
      ℓ * (j.1 + 1) ≤ ℓ * (m / ℓ) := Nat.mul_le_mul_left ℓ h1
      _ ≤ m := Nat.mul_div_le m ℓ)

/-- Semi-non-adaptive group testing scheme obtained by repeating each predetermined test of `S`
`ℓ` consecutive times and applying `S.stop` / `S.decode` to the blockwise majority history. -/
def repeatSNAGT {V : Type*} (ℓ : ℕ) (S : SNAGTAlgorithm V) : SNAGTAlgorithm V where
  horizon := ℓ * S.horizon
  tests := fun k ↦ S.tests (k / ℓ)
  stop := fun k hist ↦ if k % ℓ = 0 then S.stop (k / ℓ) (blockMajority ℓ hist) else false
  decode := fun k hist ↦ S.decode (k / ℓ) (blockMajority ℓ hist)

@[simp] lemma repeatSNAGT_horizon {V : Type*} (ℓ : ℕ) (S : SNAGTAlgorithm V) :
    (repeatSNAGT ℓ S).horizon = ℓ * S.horizon := by rfl

@[simp] lemma repeatSNAGT_tests {V : Type*} (ℓ : ℕ) (S : SNAGTAlgorithm V) (k : ℕ) :
    (repeatSNAGT ℓ S).tests k = S.tests (k / ℓ) := by rfl

@[simp] lemma repeatSNAGT_stop {V : Type*} (ℓ : ℕ) (S : SNAGTAlgorithm V) (k : ℕ)
    (hist : Fin k → Bool) :
    (repeatSNAGT ℓ S).stop k hist =
      if k % ℓ = 0 then S.stop (k / ℓ) (blockMajority ℓ hist) else false := by rfl

@[simp] lemma repeatSNAGT_decode {V : Type*} (ℓ : ℕ) (S : SNAGTAlgorithm V) (k : ℕ)
    (hist : Fin k → Bool) :
    (repeatSNAGT ℓ S).decode k hist = S.decode (k / ℓ) (blockMajority ℓ hist) := by rfl

private lemma toDTreeFrom_congr {V : Type*} (S : SNAGTAlgorithm V) {rem k₁ k₂ : ℕ}
    (hk : k₁ = k₂) {h₁ : Fin k₁ → Bool} {h₂ : Fin k₂ → Bool}
    (hh : ∀ i : Fin k₁, h₁ i = h₂ ⟨i.1, hk ▸ i.2⟩) :
    S.toDTreeFrom rem k₁ h₁ = S.toDTreeFrom rem k₂ h₂ := by
  subst hk; congr 1; funext i; exact hh i

private lemma snoc_blockMajorityAt {ℓ m j : ℕ} (hist : Fin m → Bool) (b : Bool)
    (hj : ℓ * (j + 1) ≤ m) :
    blockMajorityAt ℓ (Fin.snoc hist b) j (by omega) = blockMajorityAt ℓ hist j hj := by
  unfold blockMajorityAt
  have heq : ∀ i : Fin ℓ,
      (Fin.snoc hist b : Fin (m + 1) → Bool) ⟨ℓ * j + i.1, by have := i.2; nlinarith⟩ =
        hist ⟨ℓ * j + i.1, by have := i.2; nlinarith⟩ := fun i ↦ by
    have hlt : ℓ * j + i.1 < m := by have := i.2; nlinarith
    simp [Fin.snoc, hlt]
  simp only [heq]

private lemma card_filter_snoc_block {ℓ k t : ℕ} (hist : Fin (ℓ * k + t) → Bool) (b v : Bool) :
    (Finset.univ.filter fun i : Fin (t + 1) ↦
        (Fin.snoc hist b : Fin (ℓ * k + t + 1) → Bool)
          ⟨ℓ * k + i.1, by have := i.2; omega⟩ = v).card =
      (Finset.univ.filter fun i : Fin t ↦
        hist ⟨ℓ * k + i.1, by have := i.2; omega⟩ = v).card + (if b = v then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : ℓ * k + i.1 < ℓ * k + t := by have := i.2; omega
    simp [Fin.snoc, hlt]
  · simp [Fin.snoc]

private lemma repeatSNAGT_toDTreeFrom_eq {V : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (S : SNAGTAlgorithm V) :
    ∀ (rem k : ℕ) (hist : Fin (ℓ * k) → Bool),
      (repeatSNAGT ℓ S).toDTreeFrom (ℓ * rem) (ℓ * k) hist =
        repeatTree ℓ (S.toDTreeFrom rem k
          (fun j ↦ blockMajorityAt ℓ hist j.1 (by have := j.2; nlinarith)))
  | 0, k, hist => by
      simp only [mul_zero, SemiNonAdaptiveGroupTest.toDTreeFrom_zero, repeatSNAGT_decode,
        repeatTree_leaf]
      have hdiv : ℓ * k / ℓ = k := Nat.mul_div_right k hℓ
      have hcongr : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f₁ : Fin n₁ → Bool) (f₂ : Fin n₂ → Bool),
          (∀ i : Fin n₁, f₁ i = f₂ ⟨i.1, hn ▸ i.2⟩) → S.decode n₁ f₁ = S.decode n₂ f₂ := by
        intro n₁ n₂ hn f₁ f₂ hf; subst hn; congr 1; funext i; exact hf i
      congr 1; exact hcongr _ _ hdiv _ _ fun j ↦ rfl
  | rem + 1, k, hist => by
      have hdiv : ℓ * k / ℓ = k := Nat.mul_div_right k hℓ
      have hmod : (ℓ * k) % ℓ = 0 := Nat.mul_mod_right ℓ k
      set hm : Fin k → Bool := fun j ↦ blockMajorityAt ℓ hist j.1 (by have := j.2; nlinarith)
      have hstop_eq : (repeatSNAGT ℓ S).stop (ℓ * k) hist = S.stop k hm := by
        simp only [repeatSNAGT_stop, hmod, ↓reduceIte]
        have hcongr : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f₁ : Fin n₁ → Bool) (f₂ : Fin n₂ → Bool),
            (∀ i : Fin n₁, f₁ i = f₂ ⟨i.1, hn ▸ i.2⟩) → S.stop n₁ f₁ = S.stop n₂ f₂ := by
          intro n₁ n₂ hn f₁ f₂ hf; subst hn; congr 1; funext i; exact hf i
        exact hcongr _ _ hdiv _ _ fun j ↦ rfl
      have hdec_eq : (repeatSNAGT ℓ S).decode (ℓ * k) hist = S.decode k hm := by
        simp only [repeatSNAGT_decode]
        have hcongr : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f₁ : Fin n₁ → Bool) (f₂ : Fin n₂ → Bool),
            (∀ i : Fin n₁, f₁ i = f₂ ⟨i.1, hn ▸ i.2⟩) → S.decode n₁ f₁ = S.decode n₂ f₂ := by
          intro n₁ n₂ hn f₁ f₂ hf; subst hn; congr 1; funext i; exact hf i
        exact hcongr _ _ hdiv _ _ fun j ↦ rfl
      rw [SemiNonAdaptiveGroupTest.toDTreeFrom_succ]
      by_cases hstop : S.stop k hm = true
      · obtain ⟨r, hr⟩ : ∃ r, ℓ * (rem + 1) = r + 1 :=
          ⟨ℓ * rem + (ℓ - 1), by rw [mul_add, mul_one]; omega⟩
        rw [hr, SemiNonAdaptiveGroupTest.toDTreeFrom_succ, hstop_eq, hstop, hdec_eq]
        simp
      · simp only [hstop, Bool.false_eq_true, ↓reduceIte, repeatTree_node, majorityVoteTree_def]
        suffices hinner : ∀ (r t : ℕ) (hrt : r + t = ℓ) (hcur : Fin (ℓ * k + t) → Bool),
            (∀ j : Fin k, blockMajorityAt ℓ hcur j.1 (by have := j.2; nlinarith) = hm j) →
            (t = 0 → (repeatSNAGT ℓ S).stop (ℓ * k + t) hcur = false) →
            (repeatSNAGT ℓ S).toDTreeFrom (ℓ * rem + r) (ℓ * k + t) hcur =
              majorityVoteTreeAux (S.tests k) r
                (Finset.univ.filter fun i : Fin t ↦
                  hcur ⟨ℓ * k + i.1, by have := i.2; omega⟩ = true).card
                (Finset.univ.filter fun i : Fin t ↦
                  hcur ⟨ℓ * k + i.1, by have := i.2; omega⟩ = false).card
                (fun b ↦ repeatTree ℓ (S.toDTreeFrom rem (k + 1) (Fin.snoc hm b))) by
          have h0 := hinner ℓ 0 (by omega) hist (fun _ ↦ rfl) (fun _ ↦ by
            change (repeatSNAGT ℓ S).stop (ℓ * k) hist = false
            rw [hstop_eq]; exact Bool.eq_false_iff.mpr hstop)
          simpa [mul_add, mul_one] using h0
        intro r
        induction r with
        | zero =>
            intro t hrt hcur hpref _
            have htℓ : t = ℓ := by omega
            subst t
            rw [add_zero, majorityVoteTreeAux_zero]
            have hm_eq : ℓ * k + ℓ = ℓ * (k + 1) := by ring
            rw [toDTreeFrom_congr (repeatSNAGT ℓ S) hm_eq (h₂ := fun i ↦ hcur ⟨i.1, by omega⟩)
              (fun _ ↦ rfl), repeatSNAGT_toDTreeFrom_eq hℓ S rem (k + 1)]
            congr 1
            refine toDTreeFrom_congr S rfl fun j ↦ ?_
            by_cases hjk : j.1 < k
            · simp only [Fin.snoc, hjk, ↓reduceDIte, cast_eq]
              exact hpref ⟨j.1, hjk⟩
            · have hjeq : j.1 = k := by omega
              have hjlast : j = Fin.last k := Fin.ext hjeq
              rw [hjlast, Fin.snoc_last]
              unfold blockMajorityAt
              simp
        | succ r' ih =>
            intro t hrt hcur hpref hstop0
            rw [← add_assoc, SemiNonAdaptiveGroupTest.toDTreeFrom_succ, majorityVoteTreeAux_succ]
            have hstop_cur : (repeatSNAGT ℓ S).stop (ℓ * k + t) hcur = false := by
              by_cases ht0 : t = 0
              · exact hstop0 ht0
              · simp only [repeatSNAGT_stop]
                have hmod_ne : (ℓ * k + t) % ℓ ≠ 0 := by
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact ht0
                simp only [hmod_ne, ↓reduceIte]
            have htest_cur : (repeatSNAGT ℓ S).tests (ℓ * k + t) = S.tests k := by
              simp only [repeatSNAGT_tests]
              rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt (by omega), add_zero]
            simp only [hstop_cur, Bool.false_eq_true, ↓reduceIte, htest_cur]
            congr 1; funext b
            have hpref' : ∀ j : Fin k,
                blockMajorityAt ℓ (Fin.snoc hcur b) j.1 (by have := j.2; nlinarith) = hm j :=
              fun j ↦ by rw [snoc_blockMajorityAt hcur b (by have := j.2; nlinarith), hpref j]
            have hstep := ih (t + 1) (by omega) (Fin.snoc hcur b) hpref' (by omega)
            change (repeatSNAGT ℓ S).toDTreeFrom (ℓ * rem + r') (ℓ * k + (t + 1))
                (Fin.snoc hcur b) = _
            rw [hstep, card_filter_snoc_block hcur b true, card_filter_snoc_block hcur b false]
            cases b <;> simp

/-- Structural decision-tree equality between `(repeatSNAGT ℓ S).toDTree` and
`repeatTree ℓ S.toDTree` for every positive repetition count `ℓ > 0`. -/
theorem repeatSNAGT_toDTree_eq_repeatTree {V : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (S : SNAGTAlgorithm V) :
    (repeatSNAGT ℓ S).toDTree = repeatTree ℓ S.toDTree := by
  rw [SemiNonAdaptiveGroupTest.toDTree_def, SemiNonAdaptiveGroupTest.toDTree_def,
    repeatSNAGT_horizon]
  refine (repeatSNAGT_toDTreeFrom_eq hℓ S S.horizon 0 Fin.elim0).trans ?_
  congr 1; exact toDTreeFrom_congr S rfl fun i ↦ Fin.elim0 i

/-- Decision-tree depth of a SNAGT scheme is bounded by its horizon. -/
theorem dtreeMaxDepth_toDTree_le_horizon {V : Type*} (S : SNAGTAlgorithm V) :
    dtreeMaxDepth S.toDTree ≤ S.horizon := by
  suffices h : ∀ (rem k : ℕ) (hist : Fin k → Bool),
      dtreeMaxDepth (S.toDTreeFrom rem k hist) ≤ rem by
    rw [SemiNonAdaptiveGroupTest.toDTree_def]; exact h S.horizon 0 Fin.elim0
  intro rem
  induction rem with
  | zero => intro k hist; simp [SemiNonAdaptiveGroupTest.toDTreeFrom_zero]
  | succ rem ih =>
      intro k hist
      rw [SemiNonAdaptiveGroupTest.toDTreeFrom_succ]
      split_ifs
      · simp
      · rw [dtreeMaxDepth_node]
        have h1 := ih (k + 1) (Fin.snoc hist false)
        have h2 := ih (k + 1) (Fin.snoc hist true)
        omega

/-- Exact noisy expected cost identity for `repeatSNAGT` via `repeatTree`. -/
theorem noisyExpectedCost_repeatSNAGT_toDTree {V : Type*} [DecidableEq V]
    (δ : ℝ) (e : Finset V) {ℓ : ℕ} (hodd : Odd ℓ) (S : SNAGTAlgorithm V) :
    noisyExpectedCost δ e (repeatSNAGT ℓ S).toDTree =
      noisyExpectedCost δ e (repeatTree ℓ S.toDTree) := by
  rw [repeatSNAGT_toDTree_eq_repeatTree hodd.pos S]

/-- Exact noisy recovery probability identity for `repeatSNAGT` via `repeatTree`. -/
theorem noisySuccessProb_repeatSNAGT_toDTree {V : Type*} [DecidableEq V]
    (δ : ℝ) (e : Finset V) {ℓ : ℕ} (hodd : Odd ℓ) (S : SNAGTAlgorithm V) :
    noisySuccessProb δ e (repeatSNAGT ℓ S).toDTree =
      noisySuccessProb δ e (repeatTree ℓ S.toDTree) := by
  rw [repeatSNAGT_toDTree_eq_repeatTree hodd.pos S]

/-- Error probability bound for a majority-vote repeated SNAGT scheme. -/
theorem noisyAdaptiveErrorProb_repeatSNAGT_le {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {ℓ : ℕ} (hodd : Odd ℓ) (S : SNAGTAlgorithm V) :
    noisyAdaptiveErrorProb 𝒟 δ (repeatSNAGT ℓ S).toDTree ≤
      S.errorProb 𝒟 + (S.horizon : ℝ) * majErrorProb δ ℓ := by
  rw [repeatSNAGT_toDTree_eq_repeatTree hodd.pos S, SemiNonAdaptiveGroupTest.errorProb_def]
  have h := noisyAdaptiveErrorProb_repeatTree_le 𝒟 hδ0 hδ1 hodd S.toDTree
  have hd : (dtreeMaxDepth S.toDTree : ℝ) ≤ (S.horizon : ℝ) :=
    Nat.cast_le.mpr (dtreeMaxDepth_toDTree_le_horizon S)
  have hp := majErrorProb_nonneg hδ0 (by linarith) ℓ
  change _ ≤ adaptiveErrorProb 𝒟 S.toDTree + _; nlinarith

/-- Expected test-count bound for a majority-vote repeated SNAGT scheme. -/
theorem noisyAdaptiveExpectedTests_repeatSNAGT_le {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {ℓ : ℕ} (hodd : Odd ℓ) (S : SNAGTAlgorithm V) :
    noisyAdaptiveExpectedTests 𝒟 δ (repeatSNAGT ℓ S).toDTree ≤
      (ℓ : ℝ) * S.expectedCost 𝒟 + (ℓ : ℝ) * (S.horizon : ℝ) ^ 2 * majErrorProb δ ℓ := by
  rw [repeatSNAGT_toDTree_eq_repeatTree hodd.pos S, SemiNonAdaptiveGroupTest.expectedCost_def]
  have h := noisyAdaptiveExpectedTests_repeatTree_le 𝒟 hδ0 hδ1 hodd S.toDTree
  have hd : (dtreeMaxDepth S.toDTree : ℝ) ≤ (S.horizon : ℝ) :=
    Nat.cast_le.mpr (dtreeMaxDepth_toDTree_le_horizon S)
  have hsq : (dtreeMaxDepth S.toDTree : ℝ) ^ 2 ≤ (S.horizon : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
  have hℓp : 0 ≤ (ℓ : ℝ) * majErrorProb δ ℓ :=
    mul_nonneg (Nat.cast_nonneg _) (majErrorProb_nonneg hδ0 (by linarith) ℓ)
  change _ ≤ (ℓ : ℝ) * adaptiveExpectedTests 𝒟 S.toDTree + _; nlinarith

/-! ### Part 2: Exact Noisy Bayesian Posterior and Entropy Telescoping -/

/-- Marginal probability of observing noisy outcome `b` when querying `Q` under prior `q` and
symmetric flip probability `δ`. -/
def noisyOutcomeProb {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (Q : Finset V) (b : Bool) : ℝ :=
  ∑ e : Finset V, (q e).toReal * (if testOutcome e Q = b then 1 - δ else δ)

lemma noisyOutcomeProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (Q : Finset V) (b : Bool) :
    noisyOutcomeProb q δ Q b =
      ∑ e : Finset V, (q e).toReal * (if testOutcome e Q = b then 1 - δ else δ) := by rfl

lemma noisyOutcomeProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Q : Finset V) (b : Bool) :
    0 ≤ noisyOutcomeProb q δ Q b := by
  rw [noisyOutcomeProb_def]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith)

lemma noisyOutcomeProb_true_add_false {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (Q : Finset V) :
    noisyOutcomeProb q δ Q true + noisyOutcomeProb q δ Q false = 1 := by
  rw [noisyOutcomeProb_def, noisyOutcomeProb_def, ← Finset.sum_add_distrib, ← q.sum_toReal_eq_one]
  refine Finset.sum_congr rfl fun e _ ↦ by cases testOutcome e Q <;> simp <;> ring

lemma noisyOutcomeProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Q : Finset V) (b : Bool) :
    noisyOutcomeProb q δ Q b ≤ 1 := by
  have hsum := noisyOutcomeProb_true_add_false q δ Q
  have ht := noisyOutcomeProb_nonneg q hδ0 hδ1 Q true
  have hf := noisyOutcomeProb_nonneg q hδ0 hδ1 Q false
  cases b <;> linarith

lemma noisyOutcomeProb_compl_false {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (S : Finset V) :
    noisyOutcomeProb q δ (Finset.univ \ S) false =
      (1 - δ) * subsetMass q S + δ * (1 - subsetMass q S) := by
  have hcomp : ∑ e : Finset V, (if e ⊆ S then (0 : ℝ) else (q e).toReal) = 1 - subsetMass q S := by
    rw [subsetMass_def]
    have hadd : (∑ e : Finset V, if e ⊆ S then (q e).toReal else 0) +
        (∑ e : Finset V, if e ⊆ S then (0 : ℝ) else (q e).toReal) = 1 := by
      rw [← Finset.sum_add_distrib, ← q.sum_toReal_eq_one]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    linarith
  rw [noisyOutcomeProb_def, ← hcomp, subsetMass_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [groupOracle_compl_eq_false_iff]; split_ifs <;> ring

lemma noisyOutcomeProb_compl_true {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (S : Finset V) :
    noisyOutcomeProb q δ (Finset.univ \ S) true =
      (1 - δ) * (1 - subsetMass q S) + δ * subsetMass q S := by
  have hsum := noisyOutcomeProb_true_add_false q δ (Finset.univ \ S)
  rw [noisyOutcomeProb_compl_false] at hsum; linarith

/-- Exact Bayesian posterior distribution over hyperedges after observing noisy test outcome `b`
on pool `Q` under symmetric flip noise `δ` (`main.tex:1252`). -/
noncomputable def noisyBayesUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (hpos : 0 < noisyOutcomeProb q δ Q b) :
    HypergraphPrior V :=
  PMF.ofFintype
    (fun e ↦ ENNReal.ofReal
      ((q e).toReal * (if testOutcome e Q = b then 1 - δ else δ) / noisyOutcomeProb q δ Q b))
    (by
      have hnn : ∀ e : Finset V, 0 ≤ (q e).toReal *
          (if testOutcome e Q = b then 1 - δ else δ) / noisyOutcomeProb q δ Q b := fun e ↦
        div_nonneg (mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith)) hpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hnn e, ← Finset.sum_div,
        ← noisyOutcomeProb_def, div_self hpos.ne', ENNReal.ofReal_one])

@[simp] lemma noisyBayesUpdate_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (hpos : 0 < noisyOutcomeProb q δ Q b) (e : Finset V) :
    (noisyBayesUpdate q δ hδ0 hδ1 Q b hpos e).toReal =
      (q e).toReal * (if testOutcome e Q = b then 1 - δ else δ) / noisyOutcomeProb q δ Q b := by
  rw [noisyBayesUpdate, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith)) hpos.le

/-- Expected value of functional `F` on the noisy Bayesian posterior branch `(Q, b)`, weighted by
`noisyOutcomeProb q δ Q b` (and `0` when the branch has probability zero). -/
noncomputable def bayesBranch {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (F : HypergraphPrior V → ℝ) : ℝ :=
  if hb : 0 < noisyOutcomeProb q δ Q b then
    noisyOutcomeProb q δ Q b * F (noisyBayesUpdate q δ hδ0 hδ1 Q b hb)
  else 0

lemma bayesBranch_def {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (F : HypergraphPrior V → ℝ) :
    bayesBranch q δ hδ0 hδ1 Q b F =
      if hb : 0 < noisyOutcomeProb q δ Q b then
        noisyOutcomeProb q δ Q b * F (noisyBayesUpdate q δ hδ0 hδ1 Q b hb)
      else 0 := by rfl

lemma bayesBranch_const {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (a : ℝ) :
    bayesBranch q δ hδ0 hδ1 Q b (fun _ ↦ a) = noisyOutcomeProb q δ Q b * a := by
  unfold bayesBranch
  split_ifs with hb
  · rfl
  · have h0 : noisyOutcomeProb q δ Q b = 0 :=
      le_antisymm (le_of_not_gt hb) (noisyOutcomeProb_nonneg q hδ0 hδ1 Q b)
    simp [h0]

lemma bayesBranch_add {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (F G : HypergraphPrior V → ℝ) :
    bayesBranch q δ hδ0 hδ1 Q b (fun q' ↦ F q' + G q') =
      bayesBranch q δ hδ0 hδ1 Q b F + bayesBranch q δ hδ0 hδ1 Q b G := by
  unfold bayesBranch; split_ifs <;> ring

lemma bayesBranch_mul_left {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (a : ℝ) (F : HypergraphPrior V → ℝ) :
    bayesBranch q δ hδ0 hδ1 Q b (fun q' ↦ a * F q') = a * bayesBranch q δ hδ0 hδ1 Q b F := by
  unfold bayesBranch; split_ifs <;> ring

lemma bayesBranch_div_right {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (a : ℝ) (F : HypergraphPrior V → ℝ) :
    bayesBranch q δ hδ0 hδ1 Q b (fun q' ↦ F q' / a) = bayesBranch q δ hδ0 hδ1 Q b F / a := by
  unfold bayesBranch; split_ifs <;> ring

lemma bayesBranch_mono {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) {F G : HypergraphPrior V → ℝ} (hFG : ∀ q', F q' ≤ G q') :
    bayesBranch q δ hδ0 hδ1 Q b F ≤ bayesBranch q δ hδ0 hδ1 Q b G := by
  unfold bayesBranch
  split_ifs with hb
  · exact mul_le_mul_of_nonneg_left (hFG _) hb.le
  · exact le_rfl

lemma bayesBranch_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (b : Bool) (f : Finset V → ℝ) :
    bayesBranch q δ hδ0 hδ1 Q b (fun q' ↦ ∑ e : Finset V, (q' e).toReal * f e) =
      ∑ e : Finset V, (q e).toReal * (if testOutcome e Q = b then 1 - δ else δ) * f e := by
  unfold bayesBranch
  split_ifs with hb
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [noisyBayesUpdate_toReal]; field_simp [hb.ne']
  · have hzero : noisyOutcomeProb q δ Q b = 0 :=
      le_antisymm (le_of_not_gt hb) (noisyOutcomeProb_nonneg q hδ0 hδ1 Q b)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith :
        0 ≤ if testOutcome e Q = b then 1 - δ else δ)).mp hzero
    symm; exact Finset.sum_eq_zero fun e _ ↦ by rw [hall e (Finset.mem_univ e), zero_mul]

lemma noisy_total_expectation {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Q : Finset V)
    (g : Bool → Finset V → ℝ) :
    (∑ e : Finset V, (q e).toReal *
        ((1 - δ) * g (testOutcome e Q) e + δ * g (!testOutcome e Q) e)) =
      bayesBranch q δ hδ0 hδ1 Q true (fun q' ↦ ∑ e : Finset V, (q' e).toReal * g true e) +
      bayesBranch q δ hδ0 hδ1 Q false (fun q' ↦ ∑ e : Finset V, (q' e).toReal * g false e) := by
  rw [bayesBranch_sum_eq, bayesBranch_sum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by cases testOutcome e Q <;> simp <;> ring

lemma expectedInfected_noisyBayes_total {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Q : Finset V) :
    expectedInfected q =
      bayesBranch q δ hδ0 hδ1 Q true expectedInfected +
      bayesBranch q δ hδ0 hδ1 Q false expectedInfected := by
  have h := noisy_total_expectation q hδ0 hδ1 Q (fun _ e ↦ (e.card : ℝ))
  have hlhs : (∑ e : Finset V, (q e).toReal * ((1 - δ) * (e.card : ℝ) + δ * (e.card : ℝ))) =
      expectedInfected q := by
    rw [eq_mu_double_counting]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hfun : (fun q' : HypergraphPrior V ↦ ∑ e : Finset V, (q' e).toReal * (e.card : ℝ)) =
      expectedInfected := funext fun q' ↦ (eq_mu_double_counting q').symm
  rw [hlhs, hfun] at h
  exact h

/-- Exact entropy drop identity under a noisy Bayesian update: the expected posterior entropy
decreases by `Real.binEntropy p_t / log 2 - Real.binEntropy δ / log 2`. -/
theorem noisyBayesUpdate_entropy_drop {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Q : Finset V) :
    priorEntropy q -
        ((if ht : 0 < noisyOutcomeProb q δ Q true then
          noisyOutcomeProb q δ Q true *
            priorEntropy (noisyBayesUpdate q δ hδ0 hδ1 Q true ht)
        else 0) +
        (if hf : 0 < noisyOutcomeProb q δ Q false then
          noisyOutcomeProb q δ Q false *
            priorEntropy (noisyBayesUpdate q δ hδ0 hδ1 Q false hf)
        else 0)) =
      Real.binEntropy (noisyOutcomeProb q δ Q true) / Real.log 2 -
        Real.binEntropy δ / Real.log 2 := by
  have hbranch : ∀ b : Bool,
      ∑ e : Finset V,
        ((if testOutcome e Q = b then 1 - δ else δ) * Real.negMulLog (q e).toReal +
          (q e).toReal * Real.negMulLog (if testOutcome e Q = b then 1 - δ else δ)) =
      Real.negMulLog (noisyOutcomeProb q δ Q b) +
        bayesBranch q δ hδ0 hδ1 Q b (fun q' ↦ ∑ e : Finset V, Real.negMulLog (q' e).toReal) := by
    intro b; unfold bayesBranch
    split_ifs with hb
    · have hsum1 : ∑ e : Finset V,
          (noisyBayesUpdate q δ hδ0 hδ1 Q b hb e).toReal *
            Real.negMulLog (noisyOutcomeProb q δ Q b) =
          Real.negMulLog (noisyOutcomeProb q δ Q b) := by
        rw [← Finset.sum_mul, (noisyBayesUpdate q δ hδ0 hδ1 Q b hb).sum_toReal_eq_one, one_mul]
      rw [← hsum1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hprod : (q e).toReal * (if testOutcome e Q = b then 1 - δ else δ) =
          noisyOutcomeProb q δ Q b * (noisyBayesUpdate q δ hδ0 hδ1 Q b hb e).toReal := by
        rw [noisyBayesUpdate_toReal]; field_simp [hb.ne']
      have h1 := Real.negMulLog_mul (q e).toReal (if testOutcome e Q = b then 1 - δ else δ)
      have h2 := Real.negMulLog_mul (noisyOutcomeProb q δ Q b)
        (noisyBayesUpdate q δ hδ0 hδ1 Q b hb e).toReal
      rw [hprod] at h1; linarith
    · have hzero : noisyOutcomeProb q δ Q b = 0 :=
        le_antisymm (le_of_not_gt hb) (noisyOutcomeProb_nonneg q hδ0 hδ1 Q b)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith :
          0 ≤ if testOutcome e Q = b then 1 - δ else δ)).mp hzero
      rw [hzero, Real.negMulLog_zero, add_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rcases mul_eq_zero.mp (hall e (Finset.mem_univ e)) with hq0 | hw0
      · simp [hq0]
      · simp [hw0]
  have hsum_both := congrArg₂ (· + ·) (hbranch true) (hbranch false)
  have hlhs :
      (∑ e : Finset V,
        ((if testOutcome e Q = true then 1 - δ else δ) * Real.negMulLog (q e).toReal +
          (q e).toReal * Real.negMulLog (if testOutcome e Q = true then 1 - δ else δ))) +
      (∑ e : Finset V,
        ((if testOutcome e Q = false then 1 - δ else δ) * Real.negMulLog (q e).toReal +
          (q e).toReal * Real.negMulLog (if testOutcome e Q = false then 1 - δ else δ))) =
      (∑ e : Finset V, Real.negMulLog (q e).toReal) + Real.binEntropy δ := by
    rw [← Finset.sum_add_distrib]
    have hbin : ∑ e : Finset V, (q e).toReal * Real.binEntropy δ = Real.binEntropy δ := by
      rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
    rw [← hbin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    cases testOutcome e Q <;> simp <;> ring
  have hbin_pt : Real.negMulLog (noisyOutcomeProb q δ Q true) +
      Real.negMulLog (noisyOutcomeProb q δ Q false) =
      Real.binEntropy (noisyOutcomeProb q δ Q true) := by
    have hpt : noisyOutcomeProb q δ Q false = 1 - noisyOutcomeProb q δ Q true := by
      linarith [noisyOutcomeProb_true_add_false q δ Q]
    rw [hpt, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [hlhs] at hsum_both
  have hnat : (∑ e : Finset V, Real.negMulLog (q e).toReal) -
      (bayesBranch q δ hδ0 hδ1 Q true (fun q' ↦ ∑ e, Real.negMulLog (q' e).toReal) +
        bayesBranch q δ hδ0 hδ1 Q false (fun q' ↦ ∑ e, Real.negMulLog (q' e).toReal)) =
      Real.binEntropy (noisyOutcomeProb q δ Q true) - Real.binEntropy δ := by linarith
  have hdiv := congrArg (· / Real.log 2) hnat
  simp only [sub_div, add_div, ← bayesBranch_div_right] at hdiv
  change pmfEntropyBase 2 q - (bayesBranch q δ hδ0 hδ1 Q true (pmfEntropyBase 2) +
    bayesBranch q δ hδ0 hδ1 Q false (pmfEntropyBase 2)) = _
  simp_rw [pmfEntropyBase_def, Nat.cast_ofNat]
  exact hdiv

private lemma concaveOn_binEntropy_Icc : ConcaveOn ℝ (Set.Icc 0 1) Real.binEntropy := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, smul_eq_mul]
  have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
  have h2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by linarith [hx.2] : 0 ≤ 1 - x))
    (Set.mem_Ici.mpr (by linarith [hy.2] : 0 ≤ 1 - y)) ha hb hab
  have hlin : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  simp only [smul_eq_mul] at h1 h2; rw [hlin] at h2; linarith

/-- Expected posterior entropy after any noisy binary query is at most the prior entropy. -/
theorem noisyBayesUpdate_entropy_drop_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Q : Finset V) :
    0 ≤ priorEntropy q -
        ((if ht : 0 < noisyOutcomeProb q δ Q true then
          noisyOutcomeProb q δ Q true *
            priorEntropy (noisyBayesUpdate q δ hδ0 hδ1 Q true ht)
        else 0) +
        (if hf : 0 < noisyOutcomeProb q δ Q false then
          noisyOutcomeProb q δ Q false *
            priorEntropy (noisyBayesUpdate q δ hδ0 hδ1 Q false hf)
        else 0)) := by
  rw [noisyBayesUpdate_entropy_drop q hδ0 hδ1 Q]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  suffices hbin : Real.binEntropy δ ≤ Real.binEntropy (noisyOutcomeProb q δ Q true) by
    rw [sub_nonneg]; exact div_le_div_of_nonneg_right hbin hlog2.le
  set t : ℝ := ∑ e : Finset V, if testOutcome e Q = true then (q e).toReal else 0
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun e _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have ht1 : t ≤ 1 := by
    rw [← q.sum_toReal_eq_one]
    exact Finset.sum_le_sum fun e _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hpt : noisyOutcomeProb q δ Q true = t * (1 - δ) + (1 - t) * δ := by
    have hcomp : ∑ e : Finset V, (if testOutcome e Q = true then (0 : ℝ) else (q e).toReal) =
        1 - t := by
      have hadd : t + ∑ e : Finset V,
          (if testOutcome e Q = true then (0 : ℝ) else (q e).toReal) = 1 := by
        rw [← Finset.sum_add_distrib, ← q.sum_toReal_eq_one]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      linarith
    rw [noisyOutcomeProb_def, ← hcomp, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  have hc := concaveOn_binEntropy_Icc.2 (x := 1 - δ) (y := δ)
    ⟨by linarith, by linarith⟩ ⟨hδ0, hδ1⟩ ht0 (by linarith) (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul, Real.binEntropy_one_sub] at hc
  rw [hpt]; linarith

/-- Balanced-test noisy entropy drop lower bound: when `c ≤ subsetMass q S ≤ 1 - c` with
`0 < c < 1 / 2` and `0 ≤ δ < 1 / 2`, querying `V \ S` decreases entropy in expectation by at least
`Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2`. -/
theorem balanced_noisy_entropy_drop_ge {V : Type*} [Fintype V] [DecidableEq V]
    (q : HypergraphPrior V) (S : Finset V) {δ c : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hbal : c ≤ subsetMass q S ∧ subsetMass q S ≤ 1 - c) :
    Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2 ≤
      priorEntropy q -
        ((if ht : 0 < noisyOutcomeProb q δ (Finset.univ \ S) true then
          noisyOutcomeProb q δ (Finset.univ \ S) true *
            priorEntropy (noisyBayesUpdate q δ hδ0 (by linarith) (Finset.univ \ S) true ht)
        else 0) +
        (if hf : 0 < noisyOutcomeProb q δ (Finset.univ \ S) false then
          noisyOutcomeProb q δ (Finset.univ \ S) false *
            priorEntropy (noisyBayesUpdate q δ hδ0 (by linarith) (Finset.univ \ S) false hf)
        else 0)) := by
  rw [noisyBayesUpdate_entropy_drop q hδ0 (by linarith) (Finset.univ \ S)]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set p := noisyOutcomeProb q δ (Finset.univ \ S) true
  have hp_eq := noisyOutcomeProb_compl_true q δ S
  have hplo : c ≤ p := by nlinarith [hbal.1, hbal.2]
  have hphi : p ≤ 1 - c := by nlinarith [hbal.1, hbal.2]
  have h12c : 0 < 1 - 2 * c := by linarith
  set α : ℝ := (1 - c - p) / (1 - 2 * c)
  have hp_comb : α * c + (1 - α) * (1 - c) = p := by
    have hne : (1 - 2 * c : ℝ) ≠ 0 := h12c.ne'
    dsimp only [α]
    rw [div_mul_eq_mul_div, one_sub_div hne, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring
  have hconc := concaveOn_binEntropy_Icc.2 (x := c) (y := 1 - c)
    ⟨hc0.le, by linarith⟩ ⟨by linarith, by linarith⟩
    (div_nonneg (by linarith) h12c.le) (by linarith [(div_le_one h12c).mpr (by linarith : 1 - c -
      p ≤ 1 - 2 * c)])
    (by ring : α + (1 - α) = 1)
  simp only [smul_eq_mul, Real.binEntropy_one_sub] at hconc
  rw [hp_comb] at hconc
  have hbin_ge : Real.log (1 / (1 - c)) ≤ Real.binEntropy c := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
      one_div, Real.log_inv]
    nlinarith [Real.log_le_log hc0 (by linarith : c ≤ 1 - c)]
  have hlogb : Real.logb 2 (1 / (1 - c)) ≤ Real.binEntropy p / Real.log 2 := by
    rw [Real.logb]; exact div_le_div_of_nonneg_right (hbin_ge.trans (by linarith)) hlog2.le
  linarith

/-- Equivalence between the threshold condition $1 - (1 - \delta)^{1-\delta}\delta^\delta < c$ of
Theorem 8.1 (`main.tex:1226`) and positivity of the entropy-drop rate
$\log_2(1/(1-c)) - H(\delta)$. -/
theorem one_sub_rpow_lt_iff_logb_sub_binEntropy_pos {δ c : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hc1 : c < 1 / 2) :
    1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c ↔
      0 < Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h1c : 0 < 1 - c := by linarith
  rcases eq_or_lt_of_le hδ0 with rfl | hδpos
  · simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, Real.binEntropy_zero, zero_div,
      Real.logb, one_div, Real.log_inv]
    constructor
    · intro hc0; exact div_pos (by linarith [Real.log_neg h1c (by linarith)]) hlog2
    · intro hpos
      have hneg : Real.log (1 - c) < 0 := by
        have := (div_pos_iff_of_pos_right hlog2).mp hpos; linarith
      by_contra hle; push Not at hle
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 - c)]
  · have hexp : (1 - δ) ^ (1 - δ) * δ ^ δ = Real.exp (-Real.binEntropy δ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hδpos, ← Real.exp_add]
      congr 1
      simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring
    rw [hexp, Real.logb, one_div, Real.log_inv]
    constructor
    · intro hlt
      have hlog_lt : Real.log (1 - c) < -Real.binEntropy δ := by
        have := Real.log_lt_log h1c (by linarith); rwa [Real.log_exp] at this
      rw [sub_pos]; exact div_lt_div_of_pos_right (by linarith) hlog2
    · intro hpos
      rw [sub_pos, div_lt_div_iff_of_pos_right hlog2] at hpos
      have hexp_lt := Real.exp_lt_exp.mpr (by linarith : Real.log (1 - c) < -Real.binEntropy δ)
      rw [Real.exp_log h1c] at hexp_lt; linarith

end Papers.arxiv_2412_17751
