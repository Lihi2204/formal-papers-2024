module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Robust Q-Learning under Corrupted Rewards

Core state-action Bellman operators, synchronous Q-learning updates, strong-contamination and Huber
reward attack models, the sample-splitting univariate trimmed-mean estimator (`Algorithm 1`), and
the thresholded robust Q-learning algorithm (`Algorithm 2`) from Maity and Mitra
(`arXiv:2409.03237v1`, Sections 2–4 and 6).

## Main declarations

* `Papers.«arxiv-2409.03237».qBellmanOp`, `Papers.«arxiv-2409.03237».contractingWith_qBellmanOp`,
  `Papers.«arxiv-2409.03237».optQValue`: discounted state-action Bellman optimality operator and
  its unique Banach fixed point $Q^*$.
* `Papers.«arxiv-2409.03237».empQBellmanOp`, `Papers.«arxiv-2409.03237».syncQStep`,
  `Papers.«arxiv-2409.03237».syncQIter`: empirical Bellman operator and vanilla synchronous
  Q-learning iterates.
* `Papers.«arxiv-2409.03237».IsStrongContamination`,
  `Papers.«arxiv-2409.03237».IsStrongContaminationOnFin`,
  `Papers.«arxiv-2409.03237».perturbedMeanReward`, `Papers.«arxiv-2409.03237».IsHuberSyncSampling`:
  strong-contamination and Huber reward-corruption attack models.
* `Papers.«arxiv-2409.03237».trimZeta`, `Papers.«arxiv-2409.03237».clampInterval`,
  `Papers.«arxiv-2409.03237».sortSample`, `Papers.«arxiv-2409.03237».trimQuantiles`,
  `Papers.«arxiv-2409.03237».trimMeanSplit`, `Papers.«arxiv-2409.03237».trimMeanHistory`:
  univariate trimmed-mean estimator (`Algorithm 1`).
* `Papers.«arxiv-2409.03237».deltaOne`, `Papers.«arxiv-2409.03237».tLim`,
  `Papers.«arxiv-2409.03237».rewardThreshold`, `Papers.«arxiv-2409.03237».thresholdReward`,
  `Papers.«arxiv-2409.03237».robustRewardEst`, `Papers.«arxiv-2409.03237».robustQStep`,
  `Papers.«arxiv-2409.03237».robustQIter`: thresholded $\varepsilon$-robust Q-learning updates
  (`Algorithm 2`).

## Source correspondence

* Section 2 (`\label{sec:prob_form}`), Eq. `(3)`–`(5)`: `qBellmanOp`, `norm_qBellmanOp_sub_le`,
  `optQValue`, `empQBellmanOp`, `syncQIter`, `IsStrongContamination`.
* Section 3 (`\label{sec:Motivation}`): `perturbedMeanReward`, `IsHuberSyncSampling`.
* Section 4 (`\label{sec:Algorithm}`), `Algorithm 1` (`\label{alg:trim}`) and `Algorithm 2`
  (`\label{algo:algo2}`): `trimZeta`, `clampInterval`, `sortSample`, `trimQuantiles`,
  `trimMeanSplit`, `trimMeanHistory`, `deltaOne`, `tLim`, `rewardThreshold`, `thresholdReward`,
  `robustRewardEst`, `robustQStep`, `robustQIter`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_03237

/-! ### State-Action Bellman Optimality Operator -/

section QBellman
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (R : S → A → ℝ)

/-- State-action Bellman optimality operator
$(\mathcal{T}^* Q)(s, a) = R(s, a) + \gamma \sum_{s' \in S} P(s' \mid s, a) \max_{a' \in A}
Q(s', a')$ (Eq. `(3)` of `arXiv:2409.03237v1`). -/
def qBellmanOp (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a'))

/-- Definitional unfolding of `qBellmanOp`. -/
lemma qBellmanOp_def (γ : ℝ) (Q : S × A → ℝ) :
    qBellmanOp P R γ Q = fun sa ↦ R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) := rfl

/-- Evaluation formula for `qBellmanOp` at `(s, a)`. -/
@[simp] lemma qBellmanOp_apply (γ : ℝ) (Q : S × A → ℝ) (s : S) (a : A) :
    qBellmanOp P R γ Q (s, a) = R s a + γ * ∑ s' : S, (P s a s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) := rfl

/-- Connection between `qBellmanOp` and `ProbabilityTheory.bellmanActionVal`. -/
lemma qBellmanOp_eq_bellmanActionVal (γ : ℝ) (Q : S × A → ℝ) (s : S) (a : A) :
    qBellmanOp P R γ Q (s, a) =
      bellmanActionVal P R γ (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')))
        s a := by
  rw [qBellmanOp_apply, bellmanActionVal_def]

/-- Pointwise bound on the difference of two `qBellmanOp` evaluations. -/
lemma abs_qBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) (sa : S × A) :
    |qBellmanOp P R γ Q₁ sa - qBellmanOp P R γ Q₂ sa| ≤ γ * ‖Q₁ - Q₂‖ := by
  rw [qBellmanOp_def, qBellmanOp_def]
  have hdiff :
      (R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a'))) -
      (R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a'))) =
      γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a'))) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_; ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s' : S, (P sa.1 sa.2 s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a')))|
      ≤ ∑ s' : S, |(P sa.1 sa.2 s').toReal *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a')))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * ‖Q₁ - Q₂‖ := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [abs_sub_le_iff]
        constructor
        · rw [sub_le_iff_le_add]
          refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
          have h1 : Q₁ (s', a') - Q₂ (s', a') ≤ ‖Q₁ - Q₂‖ :=
            (le_abs_self _).trans (norm_le_pi_norm (Q₁ - Q₂) (s', a'))
          have h2 : Q₂ (s', a') ≤ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ (s', b)) :=
            Finset.le_sup' (fun b ↦ Q₂ (s', b)) (Finset.mem_univ a')
          linarith
        · rw [sub_le_iff_le_add]
          refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
          have h1 : Q₂ (s', a') - Q₁ (s', a') ≤ ‖Q₁ - Q₂‖ :=
            (le_abs_self _).trans (by
              simpa [Pi.sub_apply, abs_sub_comm] using norm_le_pi_norm (Q₁ - Q₂) (s', a'))
          have h2 : Q₁ (s', a') ≤ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₁ (s', b)) :=
            Finset.le_sup' (fun b ↦ Q₁ (s', b)) (Finset.mem_univ a')
          linarith
    _ = ‖Q₁ - Q₂‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Supremum-norm $\gamma$-contraction of `qBellmanOp` (Eq. `(4)` of `arXiv:2409.03237v1`). -/
lemma norm_qBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖qBellmanOp P R γ Q₁ - qBellmanOp P R γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))]
  intro sa
  exact abs_qBellmanOp_sub_le P R hγ₀ Q₁ Q₂ sa

/-- `qBellmanOp` is a `ContractingWith` map in the supremum norm for `0 ≤ γ < 1`. -/
lemma contractingWith_qBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (qBellmanOp P R γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (qBellmanOp P R γ Q₁) (qBellmanOp P R γ Q₂) ≤ γ * dist Q₁ Q₂
  simpa only [dist_eq_norm] using norm_qBellmanOp_sub_le P R hγ₀ Q₁ Q₂

/-- Unique optimal state-action value function $Q^*$ (`arXiv:2409.03237v1`, Section 2). -/
def optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  (contractingWith_qBellmanOp P R hγ₀ hγ₁).fixedPoint (qBellmanOp P R γ)

/-- Definitional unfolding of `optQValue`. -/
lemma optQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optQValue P R hγ₀ hγ₁ =
      (contractingWith_qBellmanOp P R hγ₀ hγ₁).fixedPoint (qBellmanOp P R γ) := rfl

/-- Fixed-point equation $\mathcal{T}^* Q^* = Q^*$. -/
@[simp] lemma qBellmanOp_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    qBellmanOp P R γ (optQValue P R hγ₀ hγ₁) = optQValue P R hγ₀ hγ₁ :=
  (contractingWith_qBellmanOp P R hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point $Q^*$: any fixed point of `qBellmanOp` equals `optQValue`. -/
lemma optQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : qBellmanOp P R γ Q = Q) : Q = optQValue P R hγ₀ hγ₁ :=
  (contractingWith_qBellmanOp P R hγ₀ hγ₁).fixedPoint_unique hQ

/-- Uniform bound $\|Q^*\| \le \bar{r} / (1 - \gamma)$ whenever $|R(s, a)| \le \bar{r}$. -/
lemma norm_optQValue_le {γ rBar : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hr : 0 ≤ rBar)
    (hR : ∀ s a, |R s a| ≤ rBar) :
    ‖optQValue P R hγ₀ hγ₁‖ ≤ rBar / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hnorm0 : ‖qBellmanOp P R γ 0‖ ≤ rBar := by
    rw [pi_norm_le_iff_of_nonneg hr]
    intro sa
    simp [qBellmanOp, hR sa.1 sa.2]
  have hfix : ‖optQValue P R hγ₀ hγ₁‖ ≤
      ‖qBellmanOp P R γ (optQValue P R hγ₀ hγ₁) - qBellmanOp P R γ 0‖ + ‖qBellmanOp P R γ 0‖ := by
    conv_lhs => rw [← qBellmanOp_optQValue P R hγ₀ hγ₁]
    simpa using norm_add_le (qBellmanOp P R γ (optQValue P R hγ₀ hγ₁) - qBellmanOp P R γ 0)
      (qBellmanOp P R γ 0)
  have hcon : ‖qBellmanOp P R γ (optQValue P R hγ₀ hγ₁) - qBellmanOp P R γ 0‖ ≤
      γ * ‖optQValue P R hγ₀ hγ₁‖ := by
    simpa using norm_qBellmanOp_sub_le P R hγ₀ (optQValue P R hγ₀ hγ₁) 0
  rw [le_div_iff₀ h1γ]
  linarith

end QBellman

/-! ### Empirical Bellman Operator and Vanilla Synchronous Q-Learning -/

section SyncQ
variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Empirical Bellman operator
$(\mathcal{T}_t Q)(s, a) = r_t(s, a) + \gamma \max_{a'} Q(s_t(s, a), a')$
(Eq. `(5)` of `arXiv:2409.03237v1`). -/
def empQBellmanOp (γ : ℝ) (sNext : S → A → S) (rObs : S → A → ℝ) (Q : S × A → ℝ)
    (sa : S × A) : ℝ :=
  rObs sa.1 sa.2 + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext sa.1 sa.2, a'))

/-- Definitional unfolding of `empQBellmanOp`. -/
lemma empQBellmanOp_def (γ : ℝ) (sNext : S → A → S) (rObs : S → A → ℝ)
    (Q : S × A → ℝ) :
    empQBellmanOp γ sNext rObs Q = fun sa ↦
      rObs sa.1 sa.2 + γ *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext sa.1 sa.2, a')) :=
  rfl

/-- Evaluation formula for `empQBellmanOp` at `(s, a)`. -/
@[simp] lemma empQBellmanOp_apply (γ : ℝ) (sNext : S → A → S) (rObs : S → A → ℝ)
    (Q : S × A → ℝ) (s : S) (a : A) :
    empQBellmanOp γ sNext rObs Q (s, a) =
      rObs s a + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext s a, a')) := rfl

/-- One synchronous Q-learning update step (Eq. `(5)` of `arXiv:2409.03237v1`). -/
def syncQStep (γ α : ℝ) (sNext : S → A → S) (rObs : S → A → ℝ) (Q : S × A → ℝ)
    (sa : S × A) : ℝ :=
  (1 - α) * Q sa + α * empQBellmanOp γ sNext rObs Q sa

/-- Definitional unfolding of `syncQStep`. -/
lemma syncQStep_def (γ α : ℝ) (sNext : S → A → S) (rObs : S → A → ℝ) (Q : S × A → ℝ) :
    syncQStep γ α sNext rObs Q = fun sa ↦
      (1 - α) * Q sa + α * empQBellmanOp γ sNext rObs Q sa := rfl

/-- Evaluation formula for `syncQStep`. -/
@[simp] lemma syncQStep_apply (γ α : ℝ) (sNext : S → A → S) (rObs : S → A → ℝ)
    (Q : S × A → ℝ) (sa : S × A) :
    syncQStep γ α sNext rObs Q sa = (1 - α) * Q sa + α * empQBellmanOp γ sNext rObs Q sa := rfl

/-- Vanilla synchronous Q-learning iterate sequence $Q_t$ starting from $Q_0$. -/
def syncQIter (γ : ℝ) (α : ℕ → ℝ) (sNext : ℕ → S → A → S) (rObs : ℕ → S → A → ℝ)
    (Q₀ : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => Q₀
  | t + 1 => syncQStep γ (α t) (sNext t) (rObs t) (syncQIter γ α sNext rObs Q₀ t)

/-- Base case `syncQIter ... 0 = Q₀`. -/
@[simp] lemma syncQIter_zero (γ : ℝ) (α : ℕ → ℝ) (sNext : ℕ → S → A → S) (rObs : ℕ → S → A → ℝ)
    (Q₀ : S × A → ℝ) :
    syncQIter γ α sNext rObs Q₀ 0 = Q₀ := rfl

/-- Step equation for `syncQIter`. -/
@[simp] lemma syncQIter_succ (γ : ℝ) (α : ℕ → ℝ) (sNext : ℕ → S → A → S) (rObs : ℕ → S → A → ℝ)
    (Q₀ : S × A → ℝ) (t : ℕ) :
    syncQIter γ α sNext rObs Q₀ (t + 1) =
      syncQStep γ (α t) (sNext t) (rObs t) (syncQIter γ α sNext rObs Q₀ t) := rfl

end SyncQ

/-! ### Strong-Contamination and Huber Attack Models -/

section AttackModels

/-- Strong-contamination reward attack model (`arXiv:2409.03237v1`, Section 2): for every
$t \in \mathbb{N}$, at most an $\varepsilon$-fraction of the first $t + 1$ iterations
$\{0, \dots, t\}$ have any corrupted reward entry $y_k(s, a) \neq r_k(s, a)$. -/
def IsStrongContamination {S A : Type*} [Fintype S] [Fintype A]
    (ε : ℝ) (rClean yObs : ℕ → S → A → ℝ) : Prop :=
  ∀ t : ℕ,
    ((Finset.range (t + 1)).filter (fun k ↦ ∃ s a, yObs k s a ≠ rClean k s a)).card ≤
      ⌊ε * (t + 1 : ℝ)⌋₊

/-- Definitional unfolding of `IsStrongContamination`. -/
lemma isStrongContamination_def {S A : Type*} [Fintype S] [Fintype A]
    (ε : ℝ) (rClean yObs : ℕ → S → A → ℝ) :
    IsStrongContamination ε rClean yObs =
      (∀ t : ℕ,
        ((Finset.range (t + 1)).filter (fun k ↦ ∃ s a, yObs k s a ≠ rClean k s a)).card ≤
          ⌊ε * (t + 1 : ℝ)⌋₊) := rfl

/-- Characterization of `IsStrongContamination`. -/
@[simp] lemma isStrongContamination_iff {S A : Type*} [Fintype S] [Fintype A]
    {ε : ℝ} {rClean yObs : ℕ → S → A → ℝ} :
    IsStrongContamination ε rClean yObs ↔
      ∀ t : ℕ,
        ((Finset.range (t + 1)).filter (fun k ↦ ∃ s a, yObs k s a ≠ rClean k s a)).card ≤
          ⌊ε * (t + 1 : ℝ)⌋₊ := Iff.rfl

/-- Static strong-contamination model on a finite index set of size `M` (`Algorithm 1` /
`Theorem 3`): at most $\lfloor \varepsilon M \rfloor$ indices differ from the clean sample. -/
def IsStrongContaminationOnFin {M : ℕ} (ε : ℝ) (zClean zObs : Fin M → ℝ) : Prop :=
  (Finset.univ.filter (fun i : Fin M ↦ zObs i ≠ zClean i)).card ≤ ⌊ε * (M : ℝ)⌋₊

/-- Definitional unfolding of `IsStrongContaminationOnFin`. -/
lemma isStrongContaminationOnFin_def {M : ℕ} (ε : ℝ) (zClean zObs : Fin M → ℝ) :
    IsStrongContaminationOnFin ε zClean zObs =
      ((Finset.univ.filter (fun i : Fin M ↦ zObs i ≠ zClean i)).card ≤ ⌊ε * (M : ℝ)⌋₊) := rfl

/-- Characterization of `IsStrongContaminationOnFin`. -/
@[simp] lemma isStrongContaminationOnFin_iff {M : ℕ} {ε : ℝ} {zClean zObs : Fin M → ℝ} :
    IsStrongContaminationOnFin ε zClean zObs ↔
      (Finset.univ.filter (fun i : Fin M ↦ zObs i ≠ zClean i)).card ≤ ⌊ε * (M : ℝ)⌋₊ := Iff.rfl

/-- Perturbed mean reward $\tilde{R}_c(s, a) = (1 - \varepsilon) R(s, a) + \varepsilon C(s, a)$
under the Huber attack model (`arXiv:2409.03237v1`, Section 3). -/
def perturbedMeanReward {S A : Type*} (ε : ℝ) (R C : S → A → ℝ) (s : S) (a : A) : ℝ :=
  (1 - ε) * R s a + ε * C s a

/-- Definitional unfolding of `perturbedMeanReward`. -/
lemma perturbedMeanReward_def {S A : Type*} (ε : ℝ) (R C : S → A → ℝ) :
    perturbedMeanReward ε R C = fun s a ↦ (1 - ε) * R s a + ε * C s a := rfl

/-- Evaluation formula for `perturbedMeanReward`. -/
@[simp] lemma perturbedMeanReward_apply {S A : Type*} (ε : ℝ) (R C : S → A → ℝ) (s : S) (a : A) :
    perturbedMeanReward ε R C s a = (1 - ε) * R s a + ε * C s a := rfl

/-- Filtered synchronous sampling process under a Huber reward attack (`arXiv:2409.03237v1`,
Section 3): at each step $t$, $(s_t, y_t)$ is $\mathcal{F}_{t+1}$-measurable, $y_t(s, a)$ has
conditional mean $\tilde{R}_c(s, a) = (1 - \varepsilon) R(s, a) + \varepsilon C(s, a)$ and
uniformly bounded conditional second moment $\le M_{\mathrm{bdd}}^2$ given $\mathcal{F}_t$, and
$s_t(s, a)$ has conditional transition distribution $P(\cdot \mid s, a)$ given $\mathcal{F}_t$. -/
def IsHuberSyncSampling {S A Ω : Type*} [MeasurableSpace S] [DecidableEq S]
    {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (ε M_bdd : ℝ)
    (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ) : Prop :=
  0 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ M_bdd ∧
    (∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a)) ∧
    (∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a)) ∧
    (∀ t s a, Integrable (fun ω ↦ (yObs t ω s a) ^ 2) μ) ∧
    (∀ t s a, μ[fun ω ↦ (yObs t ω s a) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ M_bdd ^ 2) ∧
    (∀ t s a, μ[fun ω ↦ yObs t ω s a | ℱ t] =ᵐ[μ] fun _ ↦ perturbedMeanReward ε R C s a) ∧
    (∀ t s a s', μ[fun ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
      fun _ ↦ (P s a s').toReal)

/-- Definitional unfolding of `IsHuberSyncSampling`. -/
lemma isHuberSyncSampling_def {S A Ω : Type*} [MeasurableSpace S] [DecidableEq S]
    {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (ε M_bdd : ℝ)
    (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ) :
    IsHuberSyncSampling μ ℱ ε M_bdd P R C sNext yObs =
      (0 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ M_bdd ∧
        (∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a)) ∧
        (∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a)) ∧
        (∀ t s a, Integrable (fun ω ↦ (yObs t ω s a) ^ 2) μ) ∧
        (∀ t s a, μ[fun ω ↦ (yObs t ω s a) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ M_bdd ^ 2) ∧
        (∀ t s a, μ[fun ω ↦ yObs t ω s a | ℱ t] =ᵐ[μ] fun _ ↦ perturbedMeanReward ε R C s a) ∧
        (∀ t s a s', μ[fun ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
          fun _ ↦ (P s a s').toReal)) := rfl

end AttackModels

/-! ### Univariate Trimmed-Mean Estimator (`Algorithm 1`) -/

section TrimmedMean

/-- Trimming level $\zeta = 8 \varepsilon + 24 \frac{\log(4/\delta)}{M}$
(`Algorithm 1`, Line 1 of `arXiv:2409.03237v1`). -/
def trimZeta (ε δ : ℝ) (M : ℕ) : ℝ :=
  8 * ε + 24 * Real.log (4 / δ) / (M : ℝ)

/-- Definitional unfolding of `trimZeta`. -/
lemma trimZeta_def (ε δ : ℝ) (M : ℕ) :
    trimZeta ε δ M = 8 * ε + 24 * Real.log (4 / δ) / (M : ℝ) := rfl

/-- Truncation map $\phi_{\gamma, \beta}(x)$ clamping $x$ to $[\gamma, \beta]$
(`Algorithm 1`, Line 3 of `arXiv:2409.03237v1`). -/
def clampInterval (γ β x : ℝ) : ℝ :=
  if x > β then β else if x < γ then γ else x

/-- Definitional unfolding of `clampInterval`. -/
lemma clampInterval_def (γ β x : ℝ) :
    clampInterval γ β x = if x > β then β else if x < γ then γ else x := rfl

/-- When $\gamma \le \beta$, `clampInterval γ β x` lies in $[\gamma, \beta]$. -/
lemma clampInterval_mem_Icc {γ β : ℝ} (hγβ : γ ≤ β) (x : ℝ) :
    clampInterval γ β x ∈ Set.Icc γ β := by
  simp only [clampInterval_def, Set.mem_Icc, gt_iff_lt]
  split_ifs with h1 h2
  · exact ⟨hγβ, le_rfl⟩
  · exact ⟨le_rfl, hγβ⟩
  · exact ⟨not_lt.mp h2, not_lt.mp h1⟩

/-- Non-decreasing arrangement $Z^*_1 \le \dots \le Z^*_m$ of a sample `z : Fin m → ℝ`
(`Algorithm 1`, Line 2 of `arXiv:2409.03237v1`). -/
def sortSample {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ :=
  z ∘ Tuple.sort z

/-- Definitional unfolding of `sortSample`. -/
lemma sortSample_def {m : ℕ} (z : Fin m → ℝ) : sortSample z = z ∘ Tuple.sort z := rfl

/-- `sortSample z` is monotone non-decreasing. -/
lemma monotone_sortSample {m : ℕ} (z : Fin m → ℝ) : Monotone (sortSample z) :=
  Tuple.monotone_sort z

/-- Quantile pair $(\gamma, \beta) = (Z^*_{\zeta M / 2}, Z^*_{(1 - \zeta) M / 2})$ computed from
the first half `z : Fin m → ℝ` with $M = 2m$ (`Algorithm 1`, Line 2 of `arXiv:2409.03237v1`). -/
def trimQuantiles (ε δ : ℝ) {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) : ℝ × ℝ :=
  let ζ := trimZeta ε δ (2 * m)
  let zs := sortSample z
  let k := min ⌊ζ * (m : ℝ)⌋₊ (m - 1)
  let i₁ := k
  let i₂ := max k (m - 1 - k)
  (zs ⟨i₁, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.one_pos)⟩,
   zs ⟨i₂, Nat.max_lt.mpr
     ⟨Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.one_pos),
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hm Nat.one_pos)⟩⟩)

/-- Definitional unfolding of `trimQuantiles`. -/
lemma trimQuantiles_def (ε δ : ℝ) {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    trimQuantiles ε δ hm z =
      let ζ := trimZeta ε δ (2 * m)
      let zs := sortSample z
      let k := min ⌊ζ * (m : ℝ)⌋₊ (m - 1)
      let i₁ := k
      let i₂ := max k (m - 1 - k)
      (zs ⟨i₁, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.one_pos)⟩,
       zs ⟨i₂, Nat.max_lt.mpr
         ⟨Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.one_pos),
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hm Nat.one_pos)⟩⟩) := rfl

/-- The lower trimmed quantile never exceeds the upper trimmed quantile. -/
lemma trimQuantiles_fst_le_snd (ε δ : ℝ) {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    (trimQuantiles ε δ hm z).1 ≤ (trimQuantiles ε δ hm z).2 :=
  monotone_sortSample z (Fin.mk_le_mk.mpr (Nat.le_max_left _ _))

/-- Sample-splitting univariate trimmed-mean estimator (`Algorithm 1` of `arXiv:2409.03237v1`):
uses `z₁ : Fin m → ℝ` to estimate quantiles $(\gamma, \beta)$ and averages
$\phi_{\gamma, \beta}(\tilde{Z}_i)$ over `z₂ : Fin m → ℝ`. -/
def trimMeanSplit (ε δ : ℝ) {m : ℕ} (hm : 0 < m) (z₁ z₂ : Fin m → ℝ) : ℝ :=
  let q := trimQuantiles ε δ hm z₁
  (1 / (m : ℝ)) * ∑ i : Fin m, clampInterval q.1 q.2 (z₂ i)

/-- Definitional unfolding of `trimMeanSplit`. -/
lemma trimMeanSplit_def (ε δ : ℝ) {m : ℕ} (hm : 0 < m) (z₁ z₂ : Fin m → ℝ) :
    trimMeanSplit ε δ hm z₁ z₂ =
      let q := trimQuantiles ε δ hm z₁
      (1 / (m : ℝ)) * ∑ i : Fin m, clampInterval q.1 q.2 (z₂ i) := rfl

/-- Historical `TRIM` operator (`Algorithm 2`, Line 6 of `arXiv:2409.03237v1`): splits
$\{y_k\}_{0 \le k \le t}$ into two equal halves of size $m = \lfloor (t + 1) / 2 \rfloor$ for
$t \ge 1$ (and returns $y_0$ for $t = 0$). -/
def trimMeanHistory (ε δ : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  if h : 0 < (t + 1) / 2 then
    let m := (t + 1) / 2
    trimMeanSplit ε δ h (fun i : Fin m ↦ y i.1) (fun i : Fin m ↦ y (m + i.1))
  else
    y 0

/-- Definitional unfolding of `trimMeanHistory`. -/
lemma trimMeanHistory_def (ε δ : ℝ) (y : ℕ → ℝ) (t : ℕ) :
    trimMeanHistory ε δ y t =
      if h : 0 < (t + 1) / 2 then
        let m := (t + 1) / 2
        trimMeanSplit ε δ h (fun i : Fin m ↦ y i.1) (fun i : Fin m ↦ y (m + i.1))
      else
        y 0 := rfl

end TrimmedMean

/-! ### $\varepsilon$-Robust Q-Learning Algorithm (`Algorithm 2`) -/

section RobustQ

/-- Scaled confidence level $\delta_1 = \delta / (2 |\mathcal{S}| |\mathcal{A}| T)$
(`Algorithm 2`, Line 6 of `arXiv:2409.03237v1`). -/
def deltaOne (δ : ℝ) (cardS cardA T : ℕ) : ℝ :=
  δ / (2 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ))

/-- Definitional unfolding of `deltaOne`. -/
lemma deltaOne_def (δ : ℝ) (cardS cardA T : ℕ) :
    deltaOne δ cardS cardA T = δ / (2 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ)) := rfl

/-- Burn-in threshold $T_{\lim} = \lceil 2 \log(4 / \delta_1) \rceil$
(Eq. `(8)` of `arXiv:2409.03237v1`). -/
def tLim (δ₁ : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (4 / δ₁))

/-- Definitional unfolding of `tLim`. -/
lemma tLim_def (δ₁ : ℝ) : tLim δ₁ = Nat.ceil (2 * Real.log (4 / δ₁)) := rfl

/-- Dynamic reward threshold $G_t$ (Eq. `(9)` of `arXiv:2409.03237v1`). -/
def rewardThreshold (C rBar ε δ₁ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ tLim δ₁ then 2 * rBar
  else C * rBar * (Real.sqrt (Real.log (4 / δ₁) / (t : ℝ)) + Real.sqrt ε) + rBar

/-- Definitional unfolding of `rewardThreshold`. -/
lemma rewardThreshold_def (C rBar ε δ₁ : ℝ) (t : ℕ) :
    rewardThreshold C rBar ε δ₁ t =
      if t ≤ tLim δ₁ then 2 * rBar
      else C * rBar * (Real.sqrt (Real.log (4 / δ₁) / (t : ℝ)) + Real.sqrt ε) + rBar := rfl

/-- Sign-preserving magnitude clamping (`Algorithm 2`, Lines 7–8 of `arXiv:2409.03237v1`). -/
def thresholdReward (G r : ℝ) : ℝ :=
  if |r| > G then (if 0 < r then G else if r < 0 then -G else 0) else r

/-- Definitional unfolding of `thresholdReward`. -/
lemma thresholdReward_def (G r : ℝ) :
    thresholdReward G r =
      if |r| > G then (if 0 < r then G else if r < 0 then -G else 0) else r := rfl

/-- When $0 \le G$, `|thresholdReward G r| ≤ G`. -/
lemma abs_thresholdReward_le {G : ℝ} (hG : 0 ≤ G) (r : ℝ) :
    |thresholdReward G r| ≤ G := by
  simp only [thresholdReward_def, gt_iff_lt]
  split_ifs with h hpos hneg
  · exact (abs_of_nonneg hG).le
  · rw [abs_neg]; exact (abs_of_nonneg hG).le
  · simpa using hG
  · exact not_lt.mp h

/-- Combined reward-filtering and thresholding step (`Algorithm 2`, Lines 6–8). -/
def robustRewardEst (C rBar ε δ₁ : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  thresholdReward (rewardThreshold C rBar ε δ₁ t) (trimMeanHistory ε δ₁ y t)

/-- Definitional unfolding of `robustRewardEst`. -/
lemma robustRewardEst_def (C rBar ε δ₁ : ℝ) (y : ℕ → ℝ) (t : ℕ) :
    robustRewardEst C rBar ε δ₁ y t =
      thresholdReward (rewardThreshold C rBar ε δ₁ t) (trimMeanHistory ε δ₁ y t) := rfl

/-- One $\varepsilon$-robust synchronous Q-learning step (Eq. `(10)` of `arXiv:2409.03237v1`). -/
def robustQStep {S A : Type*} [Fintype A] [Nonempty A] (γ α : ℝ)
    (sNext : S → A → S) (rEst : S → A → ℝ) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  (1 - α) * Q sa + α * empQBellmanOp γ sNext rEst Q sa

/-- Definitional unfolding of `robustQStep`. -/
lemma robustQStep_def {S A : Type*} [Fintype A] [Nonempty A] (γ α : ℝ)
    (sNext : S → A → S) (rEst : S → A → ℝ) (Q : S × A → ℝ) :
    robustQStep γ α sNext rEst Q = fun sa ↦
      (1 - α) * Q sa + α * empQBellmanOp γ sNext rEst Q sa := rfl

/-- Evaluation formula for `robustQStep`. -/
@[simp] lemma robustQStep_apply {S A : Type*} [Fintype A] [Nonempty A] (γ α : ℝ)
    (sNext : S → A → S) (rEst : S → A → ℝ) (Q : S × A → ℝ) (sa : S × A) :
    robustQStep γ α sNext rEst Q sa = (1 - α) * Q sa + α * empQBellmanOp γ sNext rEst Q sa := rfl

/-- Sequence of iterates $Q_t$ produced by `Algorithm 2` (`arXiv:2409.03237v1`). -/
def robustQIter {S A : Type*} [Fintype A] [Nonempty A] (γ α C rBar ε δ₁ : ℝ)
    (sNext : ℕ → S → A → S) (yObs : ℕ → S → A → ℝ) (Q₀ : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => Q₀
  | t + 1 =>
    robustQStep γ α (sNext t)
      (fun s a ↦ robustRewardEst C rBar ε δ₁ (fun k ↦ yObs k s a) t)
      (robustQIter γ α C rBar ε δ₁ sNext yObs Q₀ t)

/-- Base case `robustQIter ... 0 = Q₀`. -/
@[simp] lemma robustQIter_zero {S A : Type*} [Fintype A] [Nonempty A] (γ α C rBar ε δ₁ : ℝ)
    (sNext : ℕ → S → A → S) (yObs : ℕ → S → A → ℝ) (Q₀ : S × A → ℝ) :
    robustQIter γ α C rBar ε δ₁ sNext yObs Q₀ 0 = Q₀ := rfl

/-- Step equation for `robustQIter` (Eq. `(10)` of `arXiv:2409.03237v1`). -/
@[simp] lemma robustQIter_succ {S A : Type*} [Fintype A] [Nonempty A] (γ α C rBar ε δ₁ : ℝ)
    (sNext : ℕ → S → A → S) (yObs : ℕ → S → A → ℝ) (Q₀ : S × A → ℝ) (t : ℕ) :
    robustQIter γ α C rBar ε δ₁ sNext yObs Q₀ (t + 1) =
      robustQStep γ α (sNext t)
        (fun s a ↦ robustRewardEst C rBar ε δ₁ (fun k ↦ yObs k s a) t)
        (robustQIter γ α C rBar ε δ₁ sNext yObs Q₀ t) := rfl

end RobustQ

end Papers.arxiv_2409_03237
