module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Load
   Balancing in Federated Learning", arXiv:2408.00217 (v1), https://arxiv.org/abs/2408.00217v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Decentralized Age-State Markov Chain: Transition Matrix, Steady State, and Moments

This module formalizes the decentralized age-based Markov chain model, its stationary
distribution, and its conditional return-time moment recurrences from Section III
(`\label{sec:selection}`, Figure `\ref{fig:markov}`, and Eqs. (7)–(17)) of Javani and Wang,
*Load Balancing in Federated Learning* (`arXiv:2408.00217v1`):

1. **Age-state transition matrix and Markov kernel (`ageTransitionMatrix`, `ageTransitionKernel`)**:
   on state space `Fin (m + 1)` (`{0, 1, ..., m}`), a client at age `j` transmits with probability
   `p j` (resetting to `0`) and remains silent with probability `1 - p j` (advancing to
   `min (j + 1) m`). We prove row-stochasticity (`IsStochasticMatrix`) and unichain structure
   (`Matrix.IsUnichain` whenever `0 < p (Fin.last m)`).
2. **Steady-state distribution (`steadyStateDist`)**: closed-form stationary distribution
   `π_0, ..., π_m` (Eqs. (7)–(10)), proving nonnegativity, unit sum, left-stationarity
   `π ᵥ* P = π`, the selection balance equation `π_0 = ∑_i π_i p_i`, and Kac's identity
   `π_0 = 1 / E_0`.
3. **Conditional first and second return-time moments (`expectedReturnFrom`, `secondMomentFrom`,
   `returnTimeVariance`)**: one-step recurrences (Eqs. (11), (12), (15), (16)) and closed-form
   expressions from state `0` (Eqs. (13), (14), (17)).

## Main declarations

* `Papers.arxiv_2408_00217.ageNextState`, `Papers.arxiv_2408_00217.ageTransitionMatrix`,
  `Papers.arxiv_2408_00217.isStochasticMatrix_ageTransitionMatrix`,
  `Papers.arxiv_2408_00217.ageTransitionKernel`,
  `Papers.arxiv_2408_00217.isUnichain_ageTransitionMatrix`.
* `Papers.arxiv_2408_00217.survivalProd`, `Papers.arxiv_2408_00217.steadyStateDist`,
  `Papers.arxiv_2408_00217.steadyStateDist_vecMul_ageTransitionMatrix`,
  `Papers.arxiv_2408_00217.steadyStateDist_zero_eq_sum_mul`,
  `Papers.arxiv_2408_00217.kac_steadyStateDist_zero`.
* `Papers.arxiv_2408_00217.expectedReturnFrom`, `Papers.arxiv_2408_00217.secondMomentFrom`,
  `Papers.arxiv_2408_00217.returnTimeVariance`.

## Source correspondence

* `globecom2024.tex` (`arXiv:2408.00217v1`):
  * Section III, Figure `\ref{fig:markov}`:
    `ageNextState`, `ageTransitionMatrix`, `isStochasticMatrix_ageTransitionMatrix`,
    `ageTransitionKernel`, `isUnichain_ageTransitionMatrix`.
  * Eqs. (7)–(10): `survivalProd`, `steadyStateDist`, `steadyStateDist_nonneg`,
    `sum_steadyStateDist_eq_one`, `steadyStateDist_vecMul_ageTransitionMatrix`,
    `steadyStateDist_zero_eq_sum_mul`, `kac_steadyStateDist_zero`.
  * Eqs. (11)–(17): `expectedReturnFrom`, `expectedReturnFrom_recurrence`,
    `expectedReturnFrom_last`, `expectedReturnFrom_zero`, `secondMomentFrom`,
    `secondMomentFrom_recurrence`, `secondMomentFrom_last`, `secondMomentFrom_zero`,
    `returnTimeVariance`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2408_00217

/-! ### 1. Transition Matrix, Stochasticity, Kernel, and Unichain Structure -/

section TransitionMatrix

/-- Next state upon non-selection from state `j : Fin (m + 1)`: advances `j` to `j + 1` when
`j < m` and stays at `m` when `j = m`. -/
def ageNextState {m : ℕ} (j : Fin (m + 1)) : Fin (m + 1) :=
  ⟨min (j.val + 1) m, by omega⟩

@[simp]
theorem ageNextState_val {m : ℕ} (j : Fin (m + 1)) :
    (ageNextState j).val = min (j.val + 1) m := rfl

theorem ageNextState_ne_zero {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) :
    ageNextState j ≠ 0 := by
  intro h
  have hv : (ageNextState j).val = 0 := congrArg Fin.val h
  simp only [ageNextState_val] at hv
  omega

theorem ageNextState_castSucc {m : ℕ} (j : Fin m) :
    ageNextState j.castSucc = j.succ := by
  ext
  simp only [ageNextState_val, Fin.val_castSucc, Fin.val_succ]
  omega

@[simp]
theorem ageNextState_last (m : ℕ) :
    ageNextState (Fin.last m) = Fin.last m := by
  ext
  simp

/-- Transition probability matrix `P` on `Fin (m + 1)` for the age-based Markov chain with
state-dependent selection probabilities `p : Fin (m + 1) → ℝ`: from state `j`, the chain
transitions to `0` with probability `p j` and to `ageNextState j` with probability `1 - p j`. -/
def ageTransitionMatrix (m : ℕ) (p : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun j x ↦ (if x = 0 then p j else 0) + (if x = ageNextState j then 1 - p j else 0)

theorem ageTransitionMatrix_apply (m : ℕ) (p : Fin (m + 1) → ℝ) (j x : Fin (m + 1)) :
    ageTransitionMatrix m p j x =
      (if x = 0 then p j else 0) + (if x = ageNextState j then 1 - p j else 0) := rfl

theorem ageTransitionMatrix_apply_zero_of_one_le {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    ageTransitionMatrix m p j 0 = p j := by
  have hne : (0 : Fin (m + 1)) ≠ ageNextState j := (ageNextState_ne_zero hm j).symm
  simp [ageTransitionMatrix_apply, hne]

theorem ageTransitionMatrix_apply_next_of_one_le {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    ageTransitionMatrix m p j (ageNextState j) = 1 - p j := by
  have hne : ageNextState j ≠ 0 := ageNextState_ne_zero hm j
  simp [ageTransitionMatrix_apply, hne]

theorem ageTransitionMatrix_apply_ne {m : ℕ} (p : Fin (m + 1) → ℝ) {j x : Fin (m + 1)}
    (hx0 : x ≠ 0) (hxn : x ≠ ageNextState j) :
    ageTransitionMatrix m p j x = 0 := by
  simp [ageTransitionMatrix_apply, hx0, hxn]

/-- Whenever `0 ≤ p j ≤ 1` for all `j`, `ageTransitionMatrix m p` is row-stochastic. -/
theorem isStochasticMatrix_ageTransitionMatrix {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    IsStochasticMatrix (ageTransitionMatrix m p) := by
  refine ⟨fun j x ↦ ?_, fun j ↦ ?_⟩
  · rw [ageTransitionMatrix_apply]
    split_ifs <;> linarith [hp0 j, hp1 j]
  · simp only [ageTransitionMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring

/-- The Markov transition kernel induced by `ageTransitionMatrix m p`. -/
noncomputable def ageTransitionKernel {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    Kernel (Fin (m + 1)) (Fin (m + 1)) :=
  Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic (isStochasticMatrix_ageTransitionMatrix hp0 hp1))

instance isMarkovKernel_ageTransitionKernel {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    IsMarkovKernel (ageTransitionKernel hp0 hp1) := by
  unfold ageTransitionKernel
  infer_instance

theorem ageTransitionKernel_apply_singleton {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (j x : Fin (m + 1)) :
    ageTransitionKernel hp0 hp1 j {x} =
      ENNReal.ofReal (ageTransitionMatrix m p j x) := by
  rw [ageTransitionKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal,
    IsStochasticMatrix.coe_toRowStochastic_apply]

/-- Auxiliary multi-step positivity: from any state `j`, state `0` is reachable in at most
`m - j.val + 1` steps whenever `0 < p (Fin.last m)`. -/
private lemma exists_pow_pos_zero {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m))
    (j : Fin (m + 1)) :
    ∃ n : ℕ, 0 < (ageTransitionMatrix m p ^ n) j 0 := by
  have hstoch := isStochasticMatrix_ageTransitionMatrix hp0 hp1
  have hnonneg : ∀ (n : ℕ) (a b : Fin (m + 1)), 0 ≤ (ageTransitionMatrix m p ^ n) a b := by
    intro n a b
    rw [← IsStochasticMatrix.coe_toRowStochastic_pow_apply hstoch]
    exact NNReal.coe_nonneg _
  suffices h : ∀ (d : ℕ) (j : Fin (m + 1)), m - j.val ≤ d →
      ∃ n : ℕ, 0 < (ageTransitionMatrix m p ^ n) j 0 from h m j (Nat.sub_le m j.val)
  intro d
  induction d with
  | zero =>
    intro j hd
    have hj_last : j = Fin.last m := by
      ext
      simp only [Fin.val_last]
      omega
    subst hj_last
    refine ⟨1, ?_⟩
    rw [pow_one, ageTransitionMatrix_apply]
    split_ifs with h1 h2
    · linarith [hp1 (Fin.last m)]
    · linarith
    · exact absurd rfl h1
    · exact absurd rfl h1
  | succ d ih =>
    intro j hd
    by_cases hpj : 0 < p j
    · refine ⟨1, ?_⟩
      rw [pow_one, ageTransitionMatrix_apply]
      split_ifs with h1 h2
      · linarith [hp1 j]
      · linarith
      · exact absurd rfl h1
      · exact absurd rfl h1
    · have hpj0 : p j = 0 := le_antisymm (not_lt.mp hpj) (hp0 j)
      by_cases hjm : j = Fin.last m
      · subst hjm
        linarith
      · have hjlt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
          (fun h ↦ hjm (Fin.ext h))
        have hm1 : 1 ≤ m := by omega
        have hnext_le : m - (ageNextState j).val ≤ d := by
          simp only [ageNextState_val]
          omega
        obtain ⟨n, hn⟩ := ih (ageNextState j) hnext_le
        refine ⟨n + 1, ?_⟩
        rw [pow_succ', Matrix.mul_apply]
        have hterm : 0 < ageTransitionMatrix m p j (ageNextState j) *
            (ageTransitionMatrix m p ^ n) (ageNextState j) 0 := by
          rw [ageTransitionMatrix_apply_next_of_one_le hm1]
          exact mul_pos (by linarith) hn
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun x _ ↦ mul_nonneg (hstoch.nonneg j x) (hnonneg n x 0)) (Finset.mem_univ _))

/-- Whenever `0 < p (Fin.last m)`, the age-state transition matrix is unichain
(`Matrix.IsUnichain`), because state `0` is reachable from every state. -/
theorem isUnichain_ageTransitionMatrix {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    (ageTransitionMatrix m p).IsUnichain := by
  have hstoch := isStochasticMatrix_ageTransitionMatrix hp0 hp1
  rw [Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hstoch]
  have hreach : ∃ y : Fin (m + 1), ∀ x : Fin (m + 1),
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hstoch)).Reaches x y := by
    refine ⟨0, fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_pow_pos_zero hp0 hp1 hpm x
    rw [Kernel.reaches_def]
    refine ⟨n, ?_⟩
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hstoch]
    exact hn
  exact ((Kernel.tfae_isUnichain_of_finite
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hstoch))).out 2 1).mp hreach

end TransitionMatrix

/-! ### 2. Survival Products and Steady-State Distribution (Eqs. (7)–(10)) -/

section SteadyState

/-- Natural-number indexed lookup into `p : Fin (m + 1) → ℝ`, defaulting to `0` for `j ≥ m + 1`. -/
def probAt (m : ℕ) (p : Fin (m + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < m + 1 then p ⟨j, h⟩ else 0

theorem probAt_of_lt {m : ℕ} (p : Fin (m + 1) → ℝ) {j : ℕ} (hj : j < m + 1) :
    probAt m p j = p ⟨j, hj⟩ := by
  unfold probAt
  split_ifs
  rfl

@[simp]
theorem probAt_fin {m : ℕ} (p : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    probAt m p j.val = p j :=
  probAt_of_lt p j.2

theorem probAt_nonneg {m : ℕ} {p : Fin (m + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (j : ℕ) :
    0 ≤ probAt m p j := by
  unfold probAt
  split_ifs with h
  · exact hp0 ⟨j, h⟩
  · exact le_rfl

theorem probAt_le_one {m : ℕ} {p : Fin (m + 1) → ℝ} (hp1 : ∀ j, p j ≤ 1) (j : ℕ) :
    probAt m p j ≤ 1 := by
  unfold probAt
  split_ifs with h
  · exact hp1 ⟨j, h⟩
  · exact zero_le_one

/-- Cumulative non-selection survival product `∏_{j=0}^{r-1} (1 - p_j)` for `r ≤ m + 1`. -/
def survivalProd (m : ℕ) (p : Fin (m + 1) → ℝ) (r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, (1 - probAt m p j)

@[simp]
theorem survivalProd_zero (m : ℕ) (p : Fin (m + 1) → ℝ) :
    survivalProd m p 0 = 1 := by
  simp [survivalProd]

theorem survivalProd_succ (m : ℕ) (p : Fin (m + 1) → ℝ) (r : ℕ) :
    survivalProd m p (r + 1) = survivalProd m p r * (1 - probAt m p r) := by
  simp [survivalProd, Finset.prod_range_succ]

theorem survivalProd_nonneg {m : ℕ} {p : Fin (m + 1) → ℝ} (hp1 : ∀ j, p j ≤ 1) (r : ℕ) :
    0 ≤ survivalProd m p r :=
  Finset.prod_nonneg fun j _ ↦ by linarith [probAt_le_one hp1 j]

theorem survivalProd_le_one {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (r : ℕ) :
    survivalProd m p r ≤ 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [survivalProd_succ]
    have hnonneg : 0 ≤ survivalProd m p k := survivalProd_nonneg hp1 k
    have hle : 1 - probAt m p k ≤ 1 := by linarith [probAt_nonneg hp0 k]
    nlinarith

theorem survivalProd_antitone {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    survivalProd m p r₂ ≤ survivalProd m p r₁ := by
  induction hr with
  | refl => exact le_rfl
  | @step k hk ih =>
    refine le_trans ?_ ih
    rw [survivalProd_succ]
    have hnonneg : 0 ≤ survivalProd m p k := survivalProd_nonneg hp1 k
    have hle : 1 - probAt m p k ≤ 1 := by linarith [probAt_nonneg hp0 k]
    nlinarith

/-- Normalization denominator `E_0 = 1 + ∑_{i=0}^{m-2} ∏_{j=0}^i (1 - p_j) +
(1 / p_m) ∏_{j=0}^{m-1} (1 - p_j)` from Eq. (8) and Eq. (13). -/
noncomputable def returnMeanDenominator (m : ℕ) (p : Fin (m + 1) → ℝ) : ℝ :=
  1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
    survivalProd m p m / p (Fin.last m)

theorem returnMeanDenominator_def (m : ℕ) (p : Fin (m + 1) → ℝ) :
    returnMeanDenominator m p =
      1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
        survivalProd m p m / p (Fin.last m) := rfl

theorem returnMeanDenominator_ge_one {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    1 ≤ returnMeanDenominator m p := by
  unfold returnMeanDenominator
  have hsum : 0 ≤ ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1) :=
    Finset.sum_nonneg fun i _ ↦ survivalProd_nonneg hp1 (i + 1)
  have hdiv : 0 ≤ survivalProd m p m / p (Fin.last m) :=
    div_nonneg (survivalProd_nonneg hp1 m) hpm.le
  linarith

theorem returnMeanDenominator_pos {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    0 < returnMeanDenominator m p :=
  lt_of_lt_of_le zero_lt_one (returnMeanDenominator_ge_one hp1 hpm)

/-- Steady-state probability distribution `π_0, ..., π_m` on `Fin (m + 1)` from Eqs. (8)–(10). -/
noncomputable def steadyStateDist (m : ℕ) (p : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if i.val < m then survivalProd m p i.val / returnMeanDenominator m p
  else (survivalProd m p m / p (Fin.last m)) / returnMeanDenominator m p

theorem steadyStateDist_zero {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ) :
    steadyStateDist m p 0 = 1 / returnMeanDenominator m p := by
  have h0 : (0 : Fin (m + 1)).val < m := by simp; omega
  unfold steadyStateDist
  split_ifs
  simp

theorem steadyStateDist_of_lt {m : ℕ} (p : Fin (m + 1) → ℝ) {i : Fin (m + 1)} (hi : i.val < m) :
    steadyStateDist m p i = survivalProd m p i.val / returnMeanDenominator m p := by
  unfold steadyStateDist
  split_ifs
  rfl

theorem steadyStateDist_last (m : ℕ) (p : Fin (m + 1) → ℝ) :
    steadyStateDist m p (Fin.last m) =
      (survivalProd m p m / p (Fin.last m)) / returnMeanDenominator m p := by
  simp [steadyStateDist]

theorem steadyStateDist_nonneg {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) (i : Fin (m + 1)) :
    0 ≤ steadyStateDist m p i := by
  have hZ := returnMeanDenominator_pos hp1 hpm
  unfold steadyStateDist
  split_ifs
  · exact div_nonneg (survivalProd_nonneg hp1 i.val) hZ.le
  · exact div_nonneg (div_nonneg (survivalProd_nonneg hp1 m) hpm.le) hZ.le

/-- Helper identity: the unnormalized weights `w_i` sum to `returnMeanDenominator m p` for `m ≥ 1`.
-/
private lemma sum_unnormalized_steadyState {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), if i.val < m then survivalProd m p i.val
      else survivalProd m p m / p (Fin.last m)) = returnMeanDenominator m p := by
  cases m with
  | zero => omega
  | succ m' =>
    calc
      (∑ i : Fin (m' + 1 + 1), if i.val < m' + 1 then survivalProd (m' + 1) p i.val
        else survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1)))
        = (∑ i : Fin (m' + 1), if (i.castSucc : Fin (m' + 1 + 1)).val < m' + 1 then
            survivalProd (m' + 1) p (i.castSucc : Fin (m' + 1 + 1)).val
            else survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1))) +
          (if (Fin.last (m' + 1) : Fin (m' + 1 + 1)).val < m' + 1 then
            survivalProd (m' + 1) p (Fin.last (m' + 1) : Fin (m' + 1 + 1)).val
            else survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1))) :=
          Fin.sum_univ_castSucc _
      _ = (∑ i : Fin (m' + 1), survivalProd (m' + 1) p i.val) +
            survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1)) := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Fin.val_castSucc]
            split_ifs with h
            · rfl
            · exact absurd i.2 h
          · simp
      _ = returnMeanDenominator (m' + 1) p := by
          cases m' with
          | zero =>
            simp [returnMeanDenominator]
          | succ m'' =>
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, survivalProd_zero, Fin.val_succ,
              Fin.sum_univ_eq_sum_range (f := fun i ↦ survivalProd (m'' + 1 + 1) p (i + 1)),
              returnMeanDenominator, Nat.add_sub_cancel]

/-- The steady-state probabilities sum to `1` (Eq. (7)). -/
theorem sum_steadyStateDist_eq_one {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    ∑ i : Fin (m + 1), steadyStateDist m p i = 1 := by
  have hZ := returnMeanDenominator_pos hp1 hpm
  have hdiv :
      (∑ i : Fin (m + 1), steadyStateDist m p i) =
        (∑ i : Fin (m + 1), if i.val < m then survivalProd m p i.val
          else survivalProd m p m / p (Fin.last m)) / returnMeanDenominator m p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold steadyStateDist
    split_ifs <;> rfl
  rw [hdiv, sum_unnormalized_steadyState hm, div_self hZ.ne']

/-- Steady-state selection rate identity: `π_0 = ∑_{i=0}^m π_i p_i` (Eq. (4)). -/
theorem steadyStateDist_zero_eq_sum_mul {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hpm : 0 < p (Fin.last m)) :
    steadyStateDist m p 0 = ∑ i : Fin (m + 1), steadyStateDist m p i * p i := by
  rw [steadyStateDist_zero hm]
  have hnum :
      (∑ i : Fin (m + 1), (if i.val < m then survivalProd m p i.val
        else survivalProd m p m / p (Fin.last m)) * p i) = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hcast :
        (∑ i : Fin m, (if (i.castSucc : Fin (m + 1)).val < m then
          survivalProd m p (i.castSucc : Fin (m + 1)).val
          else survivalProd m p m / p (Fin.last m)) * p i.castSucc) =
        ∑ i : Fin m, (survivalProd m p i.val - survivalProd m p (i.val + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i.castSucc : Fin (m + 1)).val < m := i.2
      have hite :
          (if (i.castSucc : Fin (m + 1)).val < m then
            survivalProd m p (i.castSucc : Fin (m + 1)).val
            else survivalProd m p m / p (Fin.last m)) = survivalProd m p i.val := by
        split_ifs
        rfl
      rw [hite, survivalProd_succ, probAt_of_lt p (Nat.lt_succ_of_lt i.2)]
      have heq : (⟨i.val, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = i.castSucc := by ext; rfl
      rw [heq]
      ring
    rw [hcast,
      Fin.sum_univ_eq_sum_range (f := fun i ↦ survivalProd m p i - survivalProd m p (i + 1)),
      Finset.sum_range_sub' (survivalProd m p) m]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, survivalProd_zero]
    rw [div_mul_cancel₀ _ hpm.ne']
    ring
  calc
    1 / returnMeanDenominator m p =
        (∑ i : Fin (m + 1), (if i.val < m then survivalProd m p i.val
          else survivalProd m p m / p (Fin.last m)) * p i) / returnMeanDenominator m p := by
      rw [hnum]
    _ = ∑ i : Fin (m + 1), steadyStateDist m p i * p i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold steadyStateDist
      split_ifs <;> ring

/-- Stationarity of `steadyStateDist m p` for `ageTransitionMatrix m p`: `π ᵥ* P = π`
(Eqs. (4)–(6)). -/
theorem steadyStateDist_vecMul_ageTransitionMatrix {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    steadyStateDist m p ᵥ* ageTransitionMatrix m p = steadyStateDist m p := by
  ext x
  simp only [Matrix.vecMul, dotProduct]
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
  · simp_rw [ageTransitionMatrix_apply_zero_of_one_le hm]
    exact (steadyStateDist_zero_eq_sum_mul hm hpm).symm
  · have hj_ne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
    have hsum :
        (∑ i : Fin (m + 1), steadyStateDist m p i * ageTransitionMatrix m p i j.succ) =
          ∑ i : Fin (m + 1),
            if j.succ = ageNextState i then steadyStateDist m p i * (1 - p i) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ageTransitionMatrix_apply]
      split_ifs with h1 h2
      · exact absurd h1 hj_ne0
      · exact absurd h1 hj_ne0
      · ring
      · ring
    rw [hsum]
    by_cases hj_last : j.succ = Fin.last m
    · rw [hj_last]
      have honly :
          (∑ i : Fin (m + 1),
            if Fin.last m = ageNextState i then steadyStateDist m p i * (1 - p i) else 0) =
            steadyStateDist m p (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) *
              (1 - p (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) +
            steadyStateDist m p (Fin.last m) * (1 - p (Fin.last m)) := by
        let prev : Fin (m + 1) := Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        have hne_prev : prev ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          simp only [prev, Fin.val_castSucc, Fin.val_last] at hv
          omega
        have hcond : ∀ i : Fin (m + 1),
            (Fin.last m = ageNextState i) ↔ (i = prev ∨ i = Fin.last m) := by
          intro i
          simp only [Fin.ext_iff, ageNextState_val, Fin.val_last, prev, Fin.val_castSucc]
          omega
        rw [← Finset.sum_filter]
        have hfilt :
            Finset.univ.filter (fun i : Fin (m + 1) ↦ Fin.last m = ageNextState i) =
              {prev, Fin.last m} := by
          ext i
          simp [hcond i]
        rw [hfilt, Finset.sum_pair hne_prev]
      rw [honly]
      have hZ := returnMeanDenominator_pos hp1 hpm
      have hprev_lt :
          (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin (m + 1)).val < m := by
        simp
        omega
      rw [steadyStateDist_of_lt p hprev_lt, steadyStateDist_last]
      simp only [Fin.val_castSucc]
      have hsucc := survivalProd_succ m p (m - 1)
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [hm_eq, probAt_of_lt p (show m - 1 < m + 1 by omega)] at hsucc
      have heq_idx : (⟨m - 1, by omega⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by ext; rfl
      rw [heq_idx] at hsucc
      have h1 : survivalProd m p (m - 1) / returnMeanDenominator m p *
          (1 - p (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) =
          survivalProd m p m / returnMeanDenominator m p := by
        rw [div_mul_eq_mul_div, hsucc]
      rw [h1]
      field_simp [hZ.ne', hpm.ne']
      ring
    · have hj_lt_m : j.val + 1 < m := by
        have hne : j.succ.val ≠ (Fin.last m).val := fun h ↦ hj_last (Fin.ext h)
        simp only [Fin.val_succ, Fin.val_last] at hne
        omega
      have honly :
          (∑ i : Fin (m + 1),
            if j.succ = ageNextState i then steadyStateDist m p i * (1 - p i) else 0) =
            if j.succ = ageNextState j.castSucc then
              steadyStateDist m p j.castSucc * (1 - p j.castSucc) else 0 := by
        refine Finset.sum_eq_single j.castSucc ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
        intro i _ hi
        split_ifs with heq
        · exfalso
          apply hi
          ext
          have hv := congrArg Fin.val heq
          have hj_val : j.succ.val = j.val + 1 := Fin.val_succ j
          have hcs_val : (j.castSucc : Fin (m + 1)).val = j.val := Fin.val_castSucc j
          rw [hj_val, ageNextState_val] at hv
          omega
        · rfl
      rw [honly]
      split_ifs with hself
      · have hj_cs_lt : (j.castSucc : Fin (m + 1)).val < m := j.2
        have hj_succ_lt : j.succ.val < m := by rw [Fin.val_succ]; exact hj_lt_m
        rw [steadyStateDist_of_lt p hj_cs_lt, steadyStateDist_of_lt p hj_succ_lt]
        simp only [Fin.val_castSucc, Fin.val_succ]
        have hsucc := survivalProd_succ m p j.val
        rw [probAt_of_lt p (Nat.lt_succ_of_lt j.2)] at hsucc
        have heq_idx : (⟨j.val, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) = j.castSucc := by ext; rfl
        rw [heq_idx] at hsucc
        rw [div_mul_eq_mul_div, hsucc]
      · exact absurd (ageNextState_castSucc j).symm hself

end SteadyState

/-! ### 3. Conditional Return-Time First and Second Moments (Eqs. (11)–(17)) -/

section ReturnTimeMoments

/-- Conditional expected return time `E_i` from state `i : Fin (m + 1)` to state `0`
(Eqs. (12)–(14)):
`E_i = 1 + ∑_{r=i}^{m-2} ∏_{j=i}^r (1 - p_j) + (1 / p_m) ∏_{j=i}^{m-1} (1 - p_j)` for `i < m`,
and `E_m = 1 / p_m`. -/
noncomputable def expectedReturnFrom (m : ℕ) (p : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if i.val < m then
    1 + (∑ r ∈ Finset.Ico i.val (m - 1), ∏ j ∈ Finset.Icc i.val r, (1 - probAt m p j)) +
      (∏ j ∈ Finset.Ico i.val m, (1 - probAt m p j)) / p (Fin.last m)
  else
    1 / p (Fin.last m)

theorem expectedReturnFrom_def (m : ℕ) (p : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    expectedReturnFrom m p i =
      if i.val < m then
        1 + (∑ r ∈ Finset.Ico i.val (m - 1), ∏ j ∈ Finset.Icc i.val r, (1 - probAt m p j)) +
          (∏ j ∈ Finset.Ico i.val m, (1 - probAt m p j)) / p (Fin.last m)
      else
        1 / p (Fin.last m) := rfl

/-- At the boundary state `m`, `E_m = 1 / p_m` (Eq. (12)). -/
theorem expectedReturnFrom_last (m : ℕ) (p : Fin (m + 1) → ℝ) :
    expectedReturnFrom m p (Fin.last m) = 1 / p (Fin.last m) := by
  simp [expectedReturnFrom]

/-- From state `0`, `E_0` equals `returnMeanDenominator m p` (Eq. (13)). -/
theorem expectedReturnFrom_zero {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ) :
    expectedReturnFrom m p 0 = returnMeanDenominator m p := by
  have h0 : (0 : Fin (m + 1)).val < m := by simp; omega
  unfold expectedReturnFrom
  split_ifs
  simp only [Fin.val_zero, returnMeanDenominator]
  have hsum :
      (∑ r ∈ Finset.Ico 0 (m - 1), ∏ j ∈ Finset.Icc 0 r, (1 - probAt m p j)) =
        ∑ r ∈ Finset.range (m - 1), survivalProd m p (r + 1) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hIcc : Finset.Icc 0 r = Finset.range (r + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, survivalProd]
  have hprod :
      (∏ j ∈ Finset.Ico 0 m, (1 - probAt m p j)) = survivalProd m p m := by
    rw [Nat.Ico_zero_eq_range, survivalProd]
  rw [hsum, hprod]

/-- Kac's return-time identity: `π_0 = 1 / E_0` (Eq. (8)). -/
theorem kac_steadyStateDist_zero {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ) :
    steadyStateDist m p 0 = 1 / expectedReturnFrom m p 0 := by
  rw [steadyStateDist_zero hm, expectedReturnFrom_zero hm]

/-- One-step recurrence for conditional expected return times: `E_i = 1 + (1 - p_i) E_{i+1}`
for `i < m` (Eq. (11)). -/
theorem expectedReturnFrom_recurrence {m : ℕ} (p : Fin (m + 1) → ℝ) (i : Fin m) :
    expectedReturnFrom m p i.castSucc = 1 + (1 - p i.castSucc) * expectedReturnFrom m p i.succ := by
  have hi_lt : (i.castSucc : Fin (m + 1)).val < m := i.2
  have hlhs :
      expectedReturnFrom m p i.castSucc =
        1 + (∑ r ∈ Finset.Ico i.val (m - 1), ∏ j ∈ Finset.Icc i.val r, (1 - probAt m p j)) +
          (∏ j ∈ Finset.Ico i.val m, (1 - probAt m p j)) / p (Fin.last m) := by
    unfold expectedReturnFrom
    split_ifs
    rfl
  rw [hlhs]
  by_cases hisucc : i.val + 1 < m
  · have hisucc' : (i.succ : Fin (m + 1)).val < m := hisucc
    have hrhs :
        expectedReturnFrom m p i.succ =
          1 + (∑ r ∈ Finset.Ico (i.val + 1) (m - 1),
                ∏ j ∈ Finset.Icc (i.val + 1) r, (1 - probAt m p j)) +
            (∏ j ∈ Finset.Ico (i.val + 1) m, (1 - probAt m p j)) / p (Fin.last m) := by
      unfold expectedReturnFrom
      split_ifs
      rfl
    rw [hrhs]
    have hprod_tail :
        (∏ j ∈ Finset.Ico i.val m, (1 - probAt m p j)) =
          (1 - p i.castSucc) * ∏ j ∈ Finset.Ico (i.val + 1) m, (1 - probAt m p j) := by
      rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.left_mem_Ico.mpr (by omega))]
      have hdiff : Finset.Ico i.val m \ {i.val} = Finset.Ico (i.val + 1) m := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hdiff, probAt_of_lt p (Nat.lt_succ_of_lt i.2), mul_comm]
      rfl
    have hsum_split :
        (∑ r ∈ Finset.Ico i.val (m - 1), ∏ j ∈ Finset.Icc i.val r, (1 - probAt m p j)) =
          (1 - p i.castSucc) * (1 + ∑ r ∈ Finset.Ico (i.val + 1) (m - 1),
            ∏ j ∈ Finset.Icc (i.val + 1) r, (1 - probAt m p j)) := by
      have hne : i.val < m - 1 := by omega
      rw [Finset.sum_eq_sum_sdiff_singleton_add (Finset.left_mem_Ico.mpr hne)]
      have hdiff : Finset.Ico i.val (m - 1) \ {i.val} = Finset.Ico (i.val + 1) (m - 1) := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hdiff, Finset.Icc_self, Finset.prod_singleton, probAt_of_lt p (Nat.lt_succ_of_lt i.2)]
      have hterm :
          (∑ r ∈ Finset.Ico (i.val + 1) (m - 1),
            ∏ j ∈ Finset.Icc i.val r, (1 - probAt m p j)) =
          (1 - p i.castSucc) * ∑ r ∈ Finset.Ico (i.val + 1) (m - 1),
            ∏ j ∈ Finset.Icc (i.val + 1) r, (1 - probAt m p j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hir : i.val ≤ r := by simp only [Finset.mem_Ico] at hr; omega
        rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.left_mem_Icc.mpr hir)]
        have hdiff2 : Finset.Icc i.val r \ {i.val} = Finset.Icc (i.val + 1) r := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
          omega
        rw [hdiff2, probAt_of_lt p (Nat.lt_succ_of_lt i.2), mul_comm]
        rfl
      rw [hterm]
      have heq1 : (⟨i.val, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = i.castSucc := by ext; rfl
      rw [heq1]
      ring
    rw [hsum_split, hprod_tail]
    ring
  · have him : i.val + 1 = m := by omega
    have hisucc' : ¬ (i.succ : Fin (m + 1)).val < m := by simp [him]
    have hrhs : expectedReturnFrom m p i.succ = 1 / p (Fin.last m) := by
      unfold expectedReturnFrom
      split_ifs
      rfl
    rw [hrhs]
    have hIco_empty : Finset.Ico i.val (m - 1) = ∅ :=
      Finset.Ico_eq_empty_of_le (by omega)
    have hIco : Finset.Ico i.val m = {i.val} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hIco_empty, Finset.sum_empty, hIco, Finset.prod_singleton,
      probAt_of_lt p (Nat.lt_succ_of_lt i.2)]
    have heq1 : (⟨i.val, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = i.castSucc := by ext; rfl
    rw [heq1]
    ring

/-- Natural-number indexed lookup for `expectedReturnFrom m p`. -/
noncomputable def expectedReturnAt (m : ℕ) (p : Fin (m + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < m + 1 then expectedReturnFrom m p ⟨j, h⟩ else 0

theorem expectedReturnAt_of_lt {m : ℕ} (p : Fin (m + 1) → ℝ) {j : ℕ} (hj : j < m + 1) :
    expectedReturnAt m p j = expectedReturnFrom m p ⟨j, hj⟩ := by
  unfold expectedReturnAt
  split_ifs
  rfl

/-- Auxiliary backward recursion defining `secondMomentFrom` by distance `d = m - i.val` from `m`.
-/
noncomputable def secondMomentAux (m : ℕ) (p : Fin (m + 1) → ℝ) : ℕ → ℝ
  | 0 => (2 - p (Fin.last m)) / p (Fin.last m) ^ 2
  | d + 1 =>
    let idx := m - (d + 1)
    1 + (1 - probAt m p idx) * (2 * expectedReturnAt m p (idx + 1) + secondMomentAux m p d)

/-- Conditional second moment `E[X_i^2]` of return time to `0` from state `i` (Eqs. (15)–(17)). -/
noncomputable def secondMomentFrom (m : ℕ) (p : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  secondMomentAux m p (m - i.val)

/-- Natural-number indexed lookup for `secondMomentFrom m p`. -/
noncomputable def secondMomentAt (m : ℕ) (p : Fin (m + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < m + 1 then secondMomentFrom m p ⟨j, h⟩ else 0

theorem secondMomentAt_of_lt {m : ℕ} (p : Fin (m + 1) → ℝ) {j : ℕ} (hj : j < m + 1) :
    secondMomentAt m p j = secondMomentFrom m p ⟨j, hj⟩ := by
  unfold secondMomentAt
  split_ifs
  rfl

/-- Boundary second moment `E[X_m^2] = (2 - p_m) / p_m^2` (Eq. (16)). -/
theorem secondMomentFrom_last (m : ℕ) (p : Fin (m + 1) → ℝ) :
    secondMomentFrom m p (Fin.last m) = (2 - p (Fin.last m)) / p (Fin.last m) ^ 2 := by
  simp [secondMomentFrom, secondMomentAux]

/-- One-step recurrence for conditional second moments:
`E[X_i^2] = 1 + (1 - p_i)(2 E_{i+1} + E[X_{i+1}^2])` for `i < m` (Eq. (15)). -/
theorem secondMomentFrom_recurrence (m : ℕ) (p : Fin (m + 1) → ℝ) (i : Fin m) :
    secondMomentFrom m p i.castSucc =
      1 + (1 - p i.castSucc) *
        (2 * expectedReturnFrom m p i.succ + secondMomentFrom m p i.succ) := by
  have hsub : m - (i.castSucc : Fin (m + 1)).val = (m - i.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hidx : m - ((m - i.succ.val) + 1) = i.val := by
    simp only [Fin.val_succ]
    omega
  rw [secondMomentFrom, hsub, secondMomentAux]
  change 1 + (1 - probAt m p (m - (m - i.succ.val + 1))) *
      (2 * expectedReturnAt m p (m - (m - i.succ.val + 1) + 1) +
        secondMomentAux m p (m - i.succ.val)) = _
  rw [hidx, probAt_of_lt p (Nat.lt_succ_of_lt i.2),
    expectedReturnAt_of_lt p (Nat.succ_lt_succ i.2)]
  have h1 : (⟨i.val, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = i.castSucc := by ext; rfl
  have h2 : (⟨i.val + 1, Nat.succ_lt_succ i.2⟩ : Fin (m + 1)) = i.succ := by ext; rfl
  rw [h1, h2, secondMomentFrom]

/-- Closed-form expression for `E[X^2] = E[X_0^2]` (Eq. (17)):
`1 + ∑_{i=0}^{m-2} ∏_{j=0}^i (1 - p_j) + 2 ∑_{i=0}^{m-1} E_{i+1} ∏_{j=0}^i (1 - p_j) +
E[X_m^2] ∏_{i=0}^{m-1} (1 - p_i)`. -/
theorem secondMomentFrom_zero {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ) :
    secondMomentFrom m p 0 =
      1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
        2 * (∑ i : Fin m, expectedReturnFrom m p i.succ * survivalProd m p (i.val + 1)) +
        secondMomentFrom m p (Fin.last m) * survivalProd m p m := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [Nat.add_sub_cancel]
    suffices h : ∀ (r : ℕ) (hr : r ≤ m'),
        secondMomentFrom (m' + 1) p 0 =
          1 + (∑ i ∈ Finset.range r, survivalProd (m' + 1) p (i + 1)) +
            2 * (∑ i ∈ Finset.range (r + 1),
              expectedReturnAt (m' + 1) p (i + 1) * survivalProd (m' + 1) p (i + 1)) +
            secondMomentAt (m' + 1) p (r + 1) * survivalProd (m' + 1) p (r + 1) by
      have h0 := h m' le_rfl
      rw [h0]
      congr 1
      · congr 1
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (f := fun i ↦
          expectedReturnAt (m' + 1) p (i + 1) * survivalProd (m' + 1) p (i + 1))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [expectedReturnAt_of_lt p (Nat.succ_lt_succ i.2)]
        rfl
      · rw [secondMomentAt_of_lt p (Nat.lt_succ_self (m' + 1))]
        rfl
    intro r
    induction r with
    | zero =>
      intro _
      have hrec := secondMomentFrom_recurrence (m' + 1) p ⟨0, Nat.zero_lt_succ m'⟩
      have hcast : (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)).castSucc = 0 := by ext; rfl
      have hsucc : (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)).succ =
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩ := by ext; rfl
      rw [hcast, hsucc] at hrec
      have hsp : survivalProd (m' + 1) p 1 = 1 - p 0 := by
        rw [survivalProd_succ, survivalProd_zero, one_mul, probAt_of_lt p (Nat.zero_lt_succ _)]
        rfl
      rw [hrec, Finset.range_zero, Finset.sum_empty, add_zero, Finset.range_one,
        Finset.sum_singleton, expectedReturnAt_of_lt p (Nat.succ_lt_succ (Nat.zero_lt_succ m')),
        secondMomentAt_of_lt p (Nat.succ_lt_succ (Nat.zero_lt_succ m')), zero_add, hsp]
      ring
    | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      rw [hprev]
      have hr1 : r + 1 < m' + 1 := Nat.succ_lt_succ hr
      have hrec := secondMomentFrom_recurrence (m' + 1) p ⟨r + 1, hr1⟩
      have hcast : (⟨r + 1, hr1⟩ : Fin (m' + 1)).castSucc =
          ⟨r + 1, Nat.lt_succ_of_lt hr1⟩ := by ext; rfl
      have hsucc : (⟨r + 1, hr1⟩ : Fin (m' + 1)).succ =
          ⟨r + 2, Nat.succ_lt_succ hr1⟩ := by ext; rfl
      rw [hcast, hsucc] at hrec
      rw [secondMomentAt_of_lt p (Nat.lt_succ_of_lt hr1), hrec,
        Finset.sum_range_succ (f := fun i ↦ survivalProd (m' + 1) p (i + 1)),
        Finset.sum_range_succ (f := fun i ↦
          expectedReturnAt (m' + 1) p (i + 1) * survivalProd (m' + 1) p (i + 1)) (r + 1),
        expectedReturnAt_of_lt p (Nat.succ_lt_succ hr1),
        secondMomentAt_of_lt p (Nat.succ_lt_succ hr1)]
      have hsp := survivalProd_succ (m' + 1) p (r + 1)
      rw [probAt_of_lt p (Nat.lt_succ_of_lt hr1)] at hsp
      rw [hsp]
      ring

/-- Return-time variance `Var[X] = E[X^2] - E[X]^2` for the age-state Markov chain. -/
noncomputable def returnTimeVariance (m : ℕ) (p : Fin (m + 1) → ℝ) : ℝ :=
  secondMomentFrom m p 0 - (expectedReturnFrom m p 0) ^ 2

theorem returnTimeVariance_def (m : ℕ) (p : Fin (m + 1) → ℝ) :
    returnTimeVariance m p = secondMomentFrom m p 0 - (expectedReturnFrom m p 0) ^ 2 := rfl

end ReturnTimeMoments

end Papers.arxiv_2408_00217
