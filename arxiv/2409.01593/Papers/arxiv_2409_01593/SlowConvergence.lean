module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import Papers.arxiv_2409_01593.ClusterConsensus
public import Papers.arxiv_2409_01593.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Non-Equilibrium Limit and Slow Convergence

Formalization of Remark 1 and the deterministic construction and trajectory
analysis for Theorem `result2` (`\label{result2}`, Section III.C) in
`main.tex`:
1. Concrete 3-agent 1D counterexample showing that the almost-sure limit $(0, 1, 1)$ of a
   heterogeneous DW trajectory need not be an equilibrium point (`remark1_not_equilibrium`,
   `remark1_limit_as_of_inf_pair`, `remark1_limit_ae`).
2. Construction of the initial configuration $X(0)$ (`slowInitState`) parametrized by
   $\varepsilon$ (`slowEps`) and $a_K$ (`slowParamA`), exact evolution formulas up to the
   $K$-th interaction of $\{i, j\}$ (`slowControl_before_kth`, `slowControl_at_kth`), and
   almost-sure unboundedness of the $(r_j / 2)$-convergence time under almost-sure convergence
   (`slow_convergence_of_ae_tendsto`, `slow_convergence_iSup_of_ae_tendsto`).

## Main declarations

* `Papers.arxiv_2409_01593.remark1InitState`, `Papers.arxiv_2409_01593.remark1LimitState`,
  `Papers.arxiv_2409_01593.remark1Confidence`, `Papers.arxiv_2409_01593.remark1Weights`:
  parameters and states for Remark 1.
* `Papers.arxiv_2409_01593.remark1_not_equilibrium`,
  `Papers.arxiv_2409_01593.remark1_limit_as_of_inf_pair`,
  `Papers.arxiv_2409_01593.remark1_limit_ae`: proof that $(0, 3/4, 5/4)$ converges almost
  surely to $(0, 1, 1)$, which is not an equilibrium point.
* `Papers.arxiv_2409_01593.slowEps`, `Papers.arxiv_2409_01593.slowParamA`,
  `Papers.arxiv_2409_01593.slowInitState`: explicit initial configuration for Theorem `result2`.
* `Papers.arxiv_2409_01593.countPair`, `Papers.arxiv_2409_01593.slowControl_before_kth`,
  `Papers.arxiv_2409_01593.slowControl_at_kth`: exact trajectory formulas before and at the
  $K$-th selection of $\{i, j\}$.
* `Papers.arxiv_2409_01593.slow_convergence_of_ae_tendsto`,
  `Papers.arxiv_2409_01593.slow_convergence_iSup_of_ae_tendsto`: almost-sure unboundedness of
  the convergence time $\tau_{X(0)}(r_j / 2)$ (`Theorem \ref{result2}`).

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Remark 1 `\label{remfig1}` and
Section III.C Theorem `\label{result2}`):
* Remark 1: `remark1InitState`, `remark1LimitState`, `remark1Confidence`,
  `remark1Weights`, `remark1_not_equilibrium`, `remark1_limit_as_of_inf_pair`,
  `remark1_limit_ae`.
* Equations `(\ref{mr2_1})`–`(\ref{m2_5})`: `slowEps`, `slowParamA`, `slowInitState`,
  `slow_sep_ineq`, `slowControl_before_kth`, `slowControl_at_kth`.
* Theorem `\label{result2}`: `slow_convergence_of_ae_tendsto`,
  `slow_convergence_iSup_of_ae_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01593

/-! ### 1. Coordinate helpers for `EuclideanSpace.single` and infinite-often pairs -/

private lemma single_zero_apply {d : ℕ} [NeZero d] (c : ℝ) :
    EuclideanSpace.single (0 : Fin d) c (0 : Fin d) = c := by
  simp [EuclideanSpace.single]

private lemma single_norm_eq_abs {d : ℕ} [NeZero d] (c : ℝ) :
    ‖EuclideanSpace.single (0 : Fin d) c‖ = |c| := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma single_add_single {d : ℕ} [NeZero d] (a b : ℝ) :
    EuclideanSpace.single (0 : Fin d) a + EuclideanSpace.single (0 : Fin d) b =
      EuclideanSpace.single (0 : Fin d) (a + b) :=
  (PiLp.single_add 2 (0 : Fin d)).symm

private lemma single_sub_single {d : ℕ} [NeZero d] (a b : ℝ) :
    EuclideanSpace.single (0 : Fin d) a - EuclideanSpace.single (0 : Fin d) b =
      EuclideanSpace.single (0 : Fin d) (a - b) :=
  (PiLp.single_sub 2 (0 : Fin d)).symm

private lemma smul_single_eq {d : ℕ} [NeZero d] (s a : ℝ) :
    s • EuclideanSpace.single (0 : Fin d) a = EuclideanSpace.single (0 : Fin d) (s * a) := by
  ext m
  simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma continuous_single_fin1 :
    Continuous (fun c : ℝ ↦ EuclideanSpace.single (0 : Fin 1) c) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, single_sub_single (d := 1) y x, single_norm_eq_abs (d := 1)]
  simpa [Real.dist_eq] using hy

/-- Number of times pair `e` appears in `u` strictly before time `t`. -/
def countPair {n : ℕ} (e : AgentPair n) (u : ℕ → AgentPair n) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s ↦ u s = e).card

lemma countPair_def {n : ℕ} (e : AgentPair n) (u : ℕ → AgentPair n) (t : ℕ) :
    countPair e u t = ((Finset.range t).filter fun s ↦ u s = e).card := rfl

@[simp]
lemma countPair_zero {n : ℕ} (e : AgentPair n) (u : ℕ → AgentPair n) :
    countPair e u 0 = 0 := by
  simp [countPair_def]

lemma countPair_succ {n : ℕ} (e : AgentPair n) (u : ℕ → AgentPair n) (t : ℕ) :
    countPair e u (t + 1) = countPair e u t + if u t = e then 1 else 0 := by
  simp only [countPair_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Nat.add_comm]

lemma countPair_le_self {n : ℕ} (e : AgentPair n) (u : ℕ → AgentPair n) (t : ℕ) :
    countPair e u t ≤ t := by
  calc countPair e u t ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

lemma countPair_mono {n : ℕ} (e : AgentPair n) (u : ℕ → AgentPair n) {s t : ℕ} (hst : s ≤ t) :
    countPair e u s ≤ countPair e u t :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hst))

private lemma tendsto_countPair_of_infinite {n : ℕ} {e : AgentPair n} {u : ℕ → AgentPair n}
    (hinf : Set.Infinite {t : ℕ | u t = e}) :
    Tendsto (countPair e u) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  induction b with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨t₀, ht₀⟩ := ih
    obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hinf.exists_gt t₀
    refine ⟨t₁ + 1, fun t ht ↦ ?_⟩
    have h1 : b + 1 ≤ countPair e u (t₁ + 1) := by
      have hu : u t₁ = e := ht₁_mem
      rw [countPair_succ, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      exact Nat.add_le_add_right (ht₀ t₁ ht₁_gt.le) 1
    exact h1.trans (countPair_mono e u ht)

private lemma exists_kth_occurrence {n : ℕ} {e : AgentPair n} {u : ℕ → AgentPair n}
    (hinf : Set.Infinite {t : ℕ | u t = e}) (m : ℕ) :
    ∃ t : ℕ, countPair e u t = m ∧ u t = e := by
  have htend := tendsto_countPair_of_infinite hinf
  obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp htend) (m + 1)
  have hle : m + 1 ≤ countPair e u T := hT T le_rfl
  clear hT htend
  induction T with
  | zero => simp at hle
  | succ T ih =>
    rw [countPair_succ] at hle
    split_ifs at hle with hEq
    · by_cases hTm : countPair e u T = m
      · exact ⟨T, hTm, hEq⟩
      · exact ih (Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ hle) (Ne.symm hTm))
    · rw [add_zero] at hle
      exact ih hle

/-- Under `dwMeasure n hn`, any fixed agent pair `e` occurs infinitely often almost surely. -/
theorem ae_infinite_pair {n : ℕ} (hn : 2 ≤ n) (e : AgentPair n) :
    ∀ᵐ ω ∂dwMeasure n hn, Set.Infinite {t : ℕ | ω t = e} := by
  have hiff : ∀ ω : SampleSpace n,
      Set.Infinite {t : ℕ | ω t = e} ↔ ∀ N : ℕ, ∃ t ≥ N, ω t = e := by
    intro ω
    constructor
    · intro h N
      obtain ⟨t, ht_mem, ht_gt⟩ := h.exists_gt N
      exact ⟨t, ht_gt.le, ht_mem⟩
    · intro h
      rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨t, ht_ge, ht_eq⟩ := h (N + 1)
      exact ⟨t, ht_eq, by omega⟩
  simp_rw [hiff, ae_all_iff]
  intro N
  rw [ae_iff]
  push Not
  have hcard_pos : 0 < Fintype.card (AgentPair n) :=
    Fintype.card_pos_iff.mpr (nonempty_agentPair hn)
  let A : Finset (AgentPair n) := Finset.univ.erase e
  have hA_card : A.card = Fintype.card (AgentPair n) - 1 := by
    simp [A, Finset.card_erase_of_mem (Finset.mem_univ e)]
  let q : ℝ≥0∞ := (A.card : ℝ≥0∞) / (Fintype.card (AgentPair n) : ℝ≥0∞)
  have hq_lt_one : q < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr hcard_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul, Nat.cast_lt]
    omega
  have hbound : ∀ M : ℕ, dwMeasure n hn {ω : SampleSpace n | ∀ t ≥ N, ω t ≠ e} ≤ q ^ M := by
    intro M
    have hsub : {ω : SampleSpace n | ∀ t ≥ N, ω t ≠ e} ⊆
        Set.pi (Finset.Ico N (N + M) : Set ℕ) (fun _ ↦ (A : Set (AgentPair n))) := by
      intro ω hω t ht
      simp only [Finset.coe_Ico, Set.mem_Ico] at ht
      simp only [A, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact hω t ht.1
    calc dwMeasure n hn {ω : SampleSpace n | ∀ t ≥ N, ω t ≠ e}
        ≤ dwMeasure n hn
            (Set.pi (Finset.Ico N (N + M) : Set ℕ) (fun _ ↦ (A : Set (AgentPair n)))) :=
          measure_mono hsub
      _ = ∏ _t ∈ Finset.Ico N (N + M), q :=
          dwMeasure_pi_cylinder hn (Finset.Ico N (N + M)) (fun _ ↦ A)
      _ = q ^ M := by simp [Finset.prod_const, Nat.card_Ico]
  have htend : Tendsto (fun M : ℕ ↦ q ^ M) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one
  exact le_antisymm (ge_of_tendsto' htend hbound) zero_le

/-! ### 2. Remark 1: non-equilibrium almost-sure limit -/

/-- Initial opinion configuration $(0, 3/4, 5/4) \in \mathbb{R}^{3 \times 1}$ from Remark 1. -/
noncomputable def remark1InitState : OpinionState 3 1 :=
  ![EuclideanSpace.single (0 : Fin 1) (0 : ℝ),
    EuclideanSpace.single (0 : Fin 1) (3 / 4 : ℝ),
    EuclideanSpace.single (0 : Fin 1) (5 / 4 : ℝ)]

/-- Asymptotic limit configuration $(0, 1, 1) \in \mathbb{R}^{3 \times 1}$ from Remark 1. -/
noncomputable def remark1LimitState : OpinionState 3 1 :=
  ![EuclideanSpace.single (0 : Fin 1) (0 : ℝ),
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ)]

/-- Confidence bounds $(r_1, r_2, r_3) = (1/2, 1/2, 1)$ from Remark 1. -/
noncomputable def remark1Confidence : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]

/-- Weighting factors $\mu_1 = \mu_2 = \mu_3 = 1/3$ from Remark 1. -/
noncomputable def remark1Weights : Fin 3 → ℝ := fun _ ↦ 1 / 3

lemma remark1Confidence_valid : ValidConfidence remark1Confidence := by
  intro i
  fin_cases i <;> simp [remark1Confidence]

lemma remark1Weights_valid : ValidWeights remark1Weights := by
  intro i
  simp only [remark1Weights]
  constructor <;> norm_num

/-- In Remark 1, $(0, 1, 1)$ is not an equilibrium point because agent 3 (`2 : Fin 3`) has
confidence bound $r_3 = 1 \ge \|0 - 1\|$, so picking $\{1, 3\}$ (`{0, 2}`) moves agent 3 to
$2/3 \neq 1$. -/
theorem remark1_not_equilibrium :
    dwStep remark1Confidence remark1Weights (unorderedPair 0 2 (by decide)) remark1LimitState ≠
      remark1LimitState := by
  intro hEq
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (congr_fun hEq 2)
  have hstep : dwStep remark1Confidence remark1Weights
      (unorderedPair 0 2 (by decide)) remark1LimitState 2 =
      if ‖remark1LimitState 0 - remark1LimitState 2‖ ≤ remark1Confidence 2 then
        remark1LimitState 2 + remark1Weights 2 • (remark1LimitState 0 - remark1LimitState 2)
      else remark1LimitState 2 :=
    dwStep_unorderedPair_right remark1Confidence remark1Weights 0 2 (by decide) remark1LimitState
  have hdist : ‖remark1LimitState 0 - remark1LimitState 2‖ ≤ remark1Confidence 2 := by
    simp only [remark1LimitState, remark1Confidence, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, single_sub_single, single_norm_eq_abs]
    norm_num
  rw [hstep, ite_eq_left_iff.mpr (fun hnot ↦ absurd hdist hnot)] at h2
  simp only [remark1LimitState, remark1Weights, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, single_sub_single, smul_single_eq, single_add_single,
    single_zero_apply] at h2
  norm_num at h2

private lemma agentPair3_cases (e : AgentPair 3) :
    e = unorderedPair 0 1 (by decide) ∨
      e = unorderedPair 0 2 (by decide) ∨
      e = unorderedPair 1 2 (by decide) := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> simp at hab
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Or.inl (Subtype.ext rfl))
  · exact Or.inr (Or.inr (Subtype.ext rfl))

private lemma remark1_traj_formula (ω : SampleSpace 3) (t : ℕ) :
    let k := countPair (unorderedPair 1 2 (by decide)) ω t
    let X := dwTraj remark1Confidence remark1Weights remark1InitState ω t
    X 0 = EuclideanSpace.single (0 : Fin 1) 0 ∧
      X 1 = EuclideanSpace.single (0 : Fin 1) (1 - (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k) ∧
      X 2 = EuclideanSpace.single (0 : Fin 1) (1 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k) := by
  induction t with
  | zero =>
    simp [remark1InitState]
    norm_num
  | succ t ih =>
    rcases ih with ⟨h0, h1, h2⟩
    set k : ℕ := countPair (unorderedPair 1 2 (by decide)) ω t
    set q : ℝ := (1 / 3 : ℝ) ^ k
    have hq_pos : 0 < q := pow_pos (by norm_num) k
    have hq_le1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [dwTraj_succ, countPair_succ]
    rcases agentPair3_cases (ω t) with he01 | he02 | he12
    · have hne : ω t ≠ unorderedPair 1 2 (by decide) := by rw [he01]; decide
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), add_zero, he01]
      have hdist01 : ¬ ‖dwTraj remark1Confidence remark1Weights remark1InitState ω t 1 -
          dwTraj remark1Confidence remark1Weights remark1InitState ω t 0‖ ≤
          remark1Confidence 0 := by
        rw [h1, h0, single_sub_single, single_norm_eq_abs]
        simp only [remark1Confidence, Matrix.cons_val_zero]
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hdist10 : ¬ ‖dwTraj remark1Confidence remark1Weights remark1InitState ω t 0 -
          dwTraj remark1Confidence remark1Weights remark1InitState ω t 1‖ ≤
          remark1Confidence 1 := by
        rw [norm_sub_rev]
        exact hdist01
      refine ⟨?_, ?_, ?_⟩
      · rw [dwStep_unorderedPair_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hdist01)]; exact h0
      · rw [dwStep_unorderedPair_right, ite_eq_right_iff.mpr (fun h ↦ absurd h hdist10)]; exact h1
      · rw [dwStep_apply_other _ _ _ _ ((memPair_unorderedPair 2 0 1 (by decide)).not.mpr
          (by decide))]
        exact h2
    · have hne : ω t ≠ unorderedPair 1 2 (by decide) := by rw [he02]; decide
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), add_zero, he02]
      have hdist02 : ¬ ‖dwTraj remark1Confidence remark1Weights remark1InitState ω t 2 -
          dwTraj remark1Confidence remark1Weights remark1InitState ω t 0‖ ≤
          remark1Confidence 0 := by
        rw [h2, h0, single_sub_single, single_norm_eq_abs]
        simp only [remark1Confidence, Matrix.cons_val_zero]
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hdist20 : ¬ ‖dwTraj remark1Confidence remark1Weights remark1InitState ω t 0 -
          dwTraj remark1Confidence remark1Weights remark1InitState ω t 2‖ ≤
          remark1Confidence 2 := by
        rw [h0, h2, single_sub_single, single_norm_eq_abs]
        simp only [remark1Confidence, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [abs_of_nonpos (by linarith)]
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [dwStep_unorderedPair_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hdist02)]; exact h0
      · rw [dwStep_apply_other _ _ _ _ ((memPair_unorderedPair 1 0 2 (by decide)).not.mpr
          (by decide))]
        exact h1
      · rw [dwStep_unorderedPair_right, ite_eq_right_iff.mpr (fun h ↦ absurd h hdist20)]; exact h2
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd he12 hnot), he12]
      have hdist12 : ‖dwTraj remark1Confidence remark1Weights remark1InitState ω t 2 -
          dwTraj remark1Confidence remark1Weights remark1InitState ω t 1‖ ≤
          remark1Confidence 1 := by
        rw [h2, h1, single_sub_single, single_norm_eq_abs]
        simp only [remark1Confidence, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hdist21 : ‖dwTraj remark1Confidence remark1Weights remark1InitState ω t 1 -
          dwTraj remark1Confidence remark1Weights remark1InitState ω t 2‖ ≤
          remark1Confidence 2 := by
        rw [norm_sub_rev]
        exact hdist12.trans (by simp [remark1Confidence]; norm_num)
      refine ⟨?_, ?_, ?_⟩
      · rw [dwStep_apply_other _ _ _ _ ((memPair_unorderedPair 0 1 2 (by decide)).not.mpr
          (by decide))]
        exact h0
      · rw [dwStep_unorderedPair_left,
          ite_eq_left_iff.mpr (fun h ↦ absurd hdist12 h), h1, h2]
        simp only [remark1Weights, single_sub_single, smul_single_eq, single_add_single]
        congr 1
        dsimp only [q, k]
        rw [pow_succ']
        ring
      · rw [dwStep_unorderedPair_right,
          ite_eq_left_iff.mpr (fun h ↦ absurd hdist21 h), h1, h2]
        simp only [remark1Weights, single_sub_single, smul_single_eq, single_add_single]
        congr 1
        dsimp only [q, k]
        rw [pow_succ']
        ring

/-- For any sample path $\omega$ in which $\{2, 3\}$ (`{1, 2}`) appears infinitely often,
the Remark 1 trajectory converges to $(0, 1, 1)$. -/
theorem remark1_limit_as_of_inf_pair {ω : SampleSpace 3}
    (hinf : Set.Infinite {t : ℕ | ω t = unorderedPair 1 2 (by decide)}) :
    Tendsto (fun t ↦ dwTraj remark1Confidence remark1Weights remark1InitState ω t)
      atTop (𝓝 remark1LimitState) := by
  rw [tendsto_pi_nhds]
  have hk_tend : Tendsto (countPair (unorderedPair 1 2 (by decide)) ω) atTop atTop :=
    tendsto_countPair_of_infinite hinf
  have hpow_tend : Tendsto (fun t ↦ (1 / 3 : ℝ) ^ countPair (unorderedPair 1 2 (by decide)) ω t)
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hk_tend
  intro i
  fin_cases i
  · dsimp only
    have hlim0 : remark1LimitState ⟨0, by decide⟩ = EuclideanSpace.single (0 : Fin 1) 0 := by
      simp [remark1LimitState]
    rw [show (fun t ↦ dwTraj remark1Confidence remark1Weights remark1InitState ω t ⟨0, by decide⟩) =
        fun _ ↦ remark1LimitState ⟨0, by decide⟩ from
          funext fun t ↦ (remark1_traj_formula ω t).1.trans hlim0.symm]
    exact tendsto_const_nhds
  · dsimp only
    rw [show (fun t ↦ dwTraj remark1Confidence remark1Weights remark1InitState ω t ⟨1, by decide⟩) =
        fun t ↦ EuclideanSpace.single (0 : Fin 1)
          (1 - (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ countPair (unorderedPair 1 2 (by decide)) ω t) from
        funext fun t ↦ (remark1_traj_formula ω t).2.1]
    have hlim : remark1LimitState ⟨1, by decide⟩ =
        EuclideanSpace.single (0 : Fin 1) (1 - (1 / 4 : ℝ) * 0) := by
      simp [remark1LimitState]
    rw [hlim]
    exact continuous_single_fin1.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow_tend))
  · dsimp only
    rw [show (fun t ↦ dwTraj remark1Confidence remark1Weights remark1InitState ω t ⟨2, by decide⟩) =
        fun t ↦ EuclideanSpace.single (0 : Fin 1)
          (1 + (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ countPair (unorderedPair 1 2 (by decide)) ω t) from
        funext fun t ↦ (remark1_traj_formula ω t).2.2]
    have hlim : remark1LimitState ⟨2, by decide⟩ =
        EuclideanSpace.single (0 : Fin 1) (1 + (1 / 4 : ℝ) * 0) := by
      simp [remark1LimitState]
    rw [hlim]
    exact continuous_single_fin1.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_tend))

/-- Almost surely under `dwMeasure 3`, the Remark 1 trajectory converges to $(0, 1, 1)$, which is
not an equilibrium point. -/
theorem remark1_limit_ae :
    ∀ᵐ ω ∂dwMeasure 3 (by decide),
      Tendsto (fun t ↦ dwTraj remark1Confidence remark1Weights remark1InitState ω t)
        atTop (𝓝 remark1LimitState) := by
  filter_upwards [ae_infinite_pair (by decide) (unorderedPair 1 2 (by decide))] with ω hinf
  exact remark1_limit_as_of_inf_pair hinf

/-! ### 3. Theorem `result2`: slow convergence construction -/

/-- Parameter $\varepsilon$ from equation `(\ref{mr2_1})` in Section III.C of `main.tex`. -/
noncomputable def slowEps {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  min ((r j - r i) * μ j / 2) (r i * μ i * μ j / (μ i + μ j))

lemma slowEps_def {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) :
    slowEps r μ i j = min ((r j - r i) * μ j / 2) (r i * μ i * μ j / (μ i + μ j)) := rfl

lemma slowEps_pos {n : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j : Fin n} (hrij : r i < r j) :
    0 < slowEps r μ i j := by
  rw [slowEps_def]
  refine lt_min ?_ ?_
  · have h1 : 0 < r j - r i := sub_pos.mpr hrij
    have h2 : 0 < μ j := (hμ j).1
    positivity
  · have h1 : 0 < r i := hr i
    have h2 : 0 < μ i := (hμ i).1
    have h3 : 0 < μ j := (hμ j).1
    positivity

lemma slowEps_lt_mul {n : ℕ} {r μ : Fin n → ℝ} (hμ : ValidWeights μ)
    {i j : Fin n} (hrij : r i < r j) :
    slowEps r μ i j < (r j - r i) * μ j := by
  have hpos : 0 < (r j - r i) * μ j := mul_pos (sub_pos.mpr hrij) (hμ j).1
  exact (min_le_left _ _).trans_lt (by linarith)

lemma slowEps_le_ratio {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) :
    slowEps r μ i j ≤ r i * μ i * μ j / (μ i + μ j) :=
  min_le_right _ _

/-- Parameter $a_K$ from equation `(\ref{mr2_2})` in Section III.C of `main.tex`. -/
noncomputable def slowParamA {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (K : ℕ) : ℝ :=
  r j + slowEps r μ i j * (1 - (1 - μ i - μ j) ^ K) / (μ i + μ j * (1 - μ i - μ j) ^ K)

lemma slowParamA_def {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (K : ℕ) :
    slowParamA r μ i j K =
      r j + slowEps r μ i j * (1 - (1 - μ i - μ j) ^ K) / (μ i + μ j * (1 - μ i - μ j) ^ K) :=
  rfl

private lemma one_sub_mu_bounds {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ) {i j : Fin n}
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2)) :
    0 < 1 - μ i - μ j ∧ 1 - μ i - μ j < 1 := by
  have h1 : 0 < μ i := (hμ i).1
  have h2 : 0 < μ j := (hμ j).1
  rcases hμ_ord with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> constructor <;> linarith

lemma slowParamA_ge {n : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j : Fin n} (hrij : r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2)) (K : ℕ) :
    r j ≤ slowParamA r μ i j K := by
  obtain ⟨hq0, hq1⟩ := one_sub_mu_bounds hμ hμ_ord
  have hpow_le : (1 - μ i - μ j) ^ K ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hnum : 0 ≤ slowEps r μ i j * (1 - (1 - μ i - μ j) ^ K) :=
    mul_nonneg (slowEps_pos hr hμ hrij).le (sub_nonneg.mpr hpow_le)
  have hden : 0 < μ i + μ j * (1 - μ i - μ j) ^ K := by
    have := (hμ i).1
    have := (hμ j).1
    have := pow_nonneg hq0.le K
    positivity
  rw [slowParamA_def]
  linarith [div_nonneg hnum hden.le]

lemma slowParamA_lt {n : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j : Fin n} (hrij : r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2)) (K : ℕ) :
    slowParamA r μ i j K < r j + slowEps r μ i j / μ i := by
  obtain ⟨hq0, hq1⟩ := one_sub_mu_bounds hμ hμ_ord
  have hpow_pos : 0 < (1 - μ i - μ j) ^ K := pow_pos hq0 K
  have hε_pos : 0 < slowEps r μ i j := slowEps_pos hr hμ hrij
  have hμi_pos : 0 < μ i := (hμ i).1
  have hμj_pos : 0 < μ j := (hμ j).1
  have hden : 0 < μ i + μ j * (1 - μ i - μ j) ^ K := by positivity
  rw [slowParamA_def, add_lt_add_iff_left, div_lt_div_iff₀ hden hμi_pos]
  have h1 : 0 < slowEps r μ i j * (μ i + μ j) * (1 - μ i - μ j) ^ K := by positivity
  linarith

/-- Separation inequalities `(\ref{m2_3})` in Section III.C of `main.tex`. -/
theorem slow_sep_ineq {n : ℕ} [NeZero n] {r μ : Fin n → ℝ} (hr : ValidConfidence r)
    (hμ : ValidWeights μ) {i j : Fin n} (hrij : r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2)) (K : ℕ) :
    slowParamA r μ i j K + rMax r < 3 * rMax r ∧
      slowParamA r μ i j K - (r j - slowEps r μ i j / μ j) < r i ∧
      r i < r j - slowEps r μ i j / μ j := by
  have hε_pos : 0 < slowEps r μ i j := slowEps_pos hr hμ hrij
  have hε_lt : slowEps r μ i j < (r j - r i) * μ j := slowEps_lt_mul hμ hrij
  have hε_le : slowEps r μ i j ≤ r i * μ i * μ j / (μ i + μ j) := slowEps_le_ratio r μ i j
  have hμi_pos : 0 < μ i := (hμ i).1
  have hμj_pos : 0 < μ j := (hμ j).1
  have hμ_sum_pos : 0 < μ i + μ j := by linarith
  have ha_lt : slowParamA r μ i j K < r j + slowEps r μ i j / μ i :=
    slowParamA_lt hr hμ hrij hμ_ord K
  have hε_div_i : slowEps r μ i j / μ i < r i := by
    rw [div_lt_iff₀ hμi_pos]
    have h1 : slowEps r μ i j * (μ i + μ j) ≤ r i * μ i * μ j :=
      (le_div_iff₀ hμ_sum_pos).mp hε_le
    nlinarith [hr i]
  have hε_sum_div : slowEps r μ i j / μ i + slowEps r μ i j / μ j ≤ r i := by
    have h1 : slowEps r μ i j * (μ i + μ j) ≤ r i * (μ i * μ j) := by
      have h := (le_div_iff₀ hμ_sum_pos).mp hε_le
      linarith
    have h2 : slowEps r μ i j / μ i + slowEps r μ i j / μ j =
        slowEps r μ i j * (μ i + μ j) / (μ i * μ j) := by
      field_simp [hμi_pos.ne', hμj_pos.ne']
      ring
    rw [h2, div_le_iff₀ (mul_pos hμi_pos hμj_pos)]
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · have hri_max : r i ≤ rMax r := le_rMax r i
    have hrj_max : r j ≤ rMax r := le_rMax r j
    linarith
  · linarith
  · have h1 : slowEps r μ i j / μ j < r j - r i := (div_lt_iff₀ hμj_pos).mpr hε_lt
    linarith

/-- Initial opinion state $X(0)$ from Section III.C:
$\mathbf{x}_k(0) = \mathbf{0}$, $\mathbf{x}_i(0) = (r_j - \varepsilon / \mu_j) e_0$,
$\mathbf{x}_j(0) = a_K e_0$, and $\mathbf{x}_l(0) = 3 r_{\max} e_0$ for $l \notin \{i, j, k\}$. -/
noncomputable def slowInitState {n d : ℕ} [NeZero n] [NeZero d]
    (r μ : Fin n → ℝ) (i j k : Fin n) (K : ℕ) : OpinionState n d :=
  fun l ↦
    if l = k then 0
    else if l = i then
      EuclideanSpace.single (0 : Fin d) (r j - slowEps r μ i j / μ j)
    else if l = j then
      EuclideanSpace.single (0 : Fin d) (slowParamA r μ i j K)
    else
      EuclideanSpace.single (0 : Fin d) (3 * rMax r)

lemma slowInitState_def {n d : ℕ} [NeZero n] [NeZero d]
    (r μ : Fin n → ℝ) (i j k : Fin n) (K : ℕ) :
    slowInitState r μ i j k K = fun l ↦
      if l = k then 0
      else if l = i then
        EuclideanSpace.single (0 : Fin d) (r j - slowEps r μ i j / μ j)
      else if l = j then
        EuclideanSpace.single (0 : Fin d) (slowParamA r μ i j K)
      else
        EuclideanSpace.single (0 : Fin d) (3 * rMax r) := rfl

@[simp]
lemma slowInitState_apply_k {n d : ℕ} [NeZero n] [NeZero d]
    (r μ : Fin n → ℝ) (i j k : Fin n) (K : ℕ) :
    (slowInitState r μ i j k K : OpinionState n d) k = 0 := by
  simp only [slowInitState_def, ↓reduceIte]

@[simp]
lemma slowInitState_apply_i {n d : ℕ} [NeZero n] [NeZero d]
    (r μ : Fin n → ℝ) {i j k : Fin n} (hik : i ≠ k) (K : ℕ) :
    slowInitState r μ i j k K i =
      EuclideanSpace.single (0 : Fin d) (r j - slowEps r μ i j / μ j) := by
  simp only [slowInitState_def, hik, ↓reduceIte]

@[simp]
lemma slowInitState_apply_j {n d : ℕ} [NeZero n] [NeZero d]
    (r μ : Fin n → ℝ) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (K : ℕ) :
    slowInitState r μ i j k K j =
      EuclideanSpace.single (0 : Fin d) (slowParamA r μ i j K) := by
  simp only [slowInitState_def, hjk, hij.symm, ↓reduceIte]

@[simp]
lemma slowInitState_apply_other {n d : ℕ} [NeZero n] [NeZero d]
    (r μ : Fin n → ℝ) {i j k l : Fin n} (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) (K : ℕ) :
    slowInitState r μ i j k K l = EuclideanSpace.single (0 : Fin d) (3 * rMax r) := by
  simp only [slowInitState_def, hlk, hli, hlj, ↓reduceIte]

private noncomputable def slowCoordI {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (K h : ℕ) : ℝ :=
  let a := slowParamA r μ i j K
  let x₀i := r j - slowEps r μ i j / μ j
  let q := 1 - μ i - μ j
  a - (1 - μ i * (1 - q ^ h) / (μ i + μ j)) * (a - x₀i)

private noncomputable def slowCoordJ {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (K h : ℕ) : ℝ :=
  let a := slowParamA r μ i j K
  let x₀i := r j - slowEps r μ i j / μ j
  let q := 1 - μ i - μ j
  a - (μ j * (1 - q ^ h) / (μ i + μ j)) * (a - x₀i)

private lemma slowCoordI_zero {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (K : ℕ) :
    slowCoordI r μ i j K 0 = r j - slowEps r μ i j / μ j := by
  simp [slowCoordI]

private lemma slowCoordJ_zero {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (K : ℕ) :
    slowCoordJ r μ i j K 0 = slowParamA r μ i j K := by
  simp [slowCoordJ]

private lemma slowCoordJ_sub_slowCoordI {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (r : Fin n → ℝ) (i j : Fin n) (K h : ℕ) :
    slowCoordJ r μ i j K h - slowCoordI r μ i j K h =
      (1 - μ i - μ j) ^ h * (slowParamA r μ i j K - (r j - slowEps r μ i j / μ j)) := by
  have hsum : μ i + μ j ≠ 0 := by linarith [(hμ i).1, (hμ j).1]
  simp only [slowCoordI, slowCoordJ]
  field_simp [hsum]
  ring

private lemma slowCoordI_succ {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (r : Fin n → ℝ) (i j : Fin n) (K h : ℕ) :
    slowCoordI r μ i j K (h + 1) =
      slowCoordI r μ i j K h + μ i * (slowCoordJ r μ i j K h - slowCoordI r μ i j K h) := by
  have hsum : μ i + μ j ≠ 0 := by linarith [(hμ i).1, (hμ j).1]
  rw [slowCoordJ_sub_slowCoordI hμ]
  simp only [slowCoordI, pow_succ']
  field_simp [hsum]
  ring

private lemma slowCoordJ_succ {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (r : Fin n → ℝ) (i j : Fin n) (K h : ℕ) :
    slowCoordJ r μ i j K (h + 1) =
      slowCoordJ r μ i j K h + μ j * (slowCoordI r μ i j K h - slowCoordJ r μ i j K h) := by
  have hsum : μ i + μ j ≠ 0 := by linarith [(hμ i).1, (hμ j).1]
  have hdiff : slowCoordI r μ i j K h - slowCoordJ r μ i j K h =
      -(slowCoordJ r μ i j K h - slowCoordI r μ i j K h) := by ring
  rw [hdiff, slowCoordJ_sub_slowCoordI hμ]
  simp only [slowCoordJ, pow_succ']
  field_simp [hsum]
  ring

private lemma slowCoordJ_eq_rj {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (r : Fin n → ℝ) (i j : Fin n) (K : ℕ)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2)) :
    slowCoordJ r μ i j K K = r j := by
  obtain ⟨hq0, _⟩ := one_sub_mu_bounds hμ hμ_ord
  have hμi_pos : 0 < μ i := (hμ i).1
  have hμj_pos : 0 < μ j := (hμ j).1
  have hsum : μ i + μ j ≠ 0 := by linarith
  have hden : μ i + μ j * (1 - μ i - μ j) ^ K ≠ 0 := by
    have := pow_nonneg hq0.le K
    positivity
  simp only [slowCoordJ, slowParamA]
  field_simp [hsum, hden, hμj_pos.ne']
  ring

private lemma slowCoord_bounds {n : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r)
    (hμ : ValidWeights μ) {i j : Fin n} (hrij : r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    {K h : ℕ} (hh : h ≤ K) :
    r i < slowCoordI r μ i j K h ∧
      slowCoordI r μ i j K h < slowCoordJ r μ i j K h ∧
      r j ≤ slowCoordJ r μ i j K h ∧
      (h < K → r j < slowCoordJ r μ i j K h) ∧
      slowCoordJ r μ i j K h ≤ slowParamA r μ i j K := by
  obtain ⟨hq0, hq1⟩ := one_sub_mu_bounds hμ hμ_ord
  have hμi_pos : 0 < μ i := (hμ i).1
  have hμj_pos : 0 < μ j := (hμ j).1
  have hsum_pos : 0 < μ i + μ j := by linarith
  have hε_pos : 0 < slowEps r μ i j := slowEps_pos hr hμ hrij
  have hε_lt : slowEps r μ i j < (r j - r i) * μ j := slowEps_lt_mul hμ hrij
  have ha_ge : r j ≤ slowParamA r μ i j K := slowParamA_ge hr hμ hrij hμ_ord K
  have hΔ_pos : 0 < slowParamA r μ i j K - (r j - slowEps r μ i j / μ j) := by
    have : 0 < slowEps r μ i j / μ j := div_pos hε_pos hμj_pos
    linarith
  have hpow_pos : 0 < (1 - μ i - μ j) ^ h := pow_pos hq0 h
  have hpow_le1 : (1 - μ i - μ j) ^ h ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hpow_ge : (1 - μ i - μ j) ^ K ≤ (1 - μ i - μ j) ^ h :=
    pow_le_pow_of_le_one hq0.le hq1.le hh
  have hi_ge0 : r j - slowEps r μ i j / μ j ≤ slowCoordI r μ i j K h := by
    have hcoeff : μ i * (1 - (1 - μ i - μ j) ^ h) / (μ i + μ j) ≥ 0 := by
      have : 0 ≤ 1 - (1 - μ i - μ j) ^ h := sub_nonneg.mpr hpow_le1
      positivity
    have h1 : r j - slowEps r μ i j / μ j = slowCoordI r μ i j K 0 :=
      (slowCoordI_zero r μ i j K).symm
    rw [h1]
    simp only [slowCoordI, pow_zero, sub_self, mul_zero, zero_div, sub_zero, one_mul]
    nlinarith
  have hri_lt0 : r i < r j - slowEps r μ i j / μ j := by
    have : slowEps r μ i j / μ j < r j - r i := (div_lt_iff₀ hμj_pos).mpr hε_lt
    linarith
  have hdiff_pos : 0 < slowCoordJ r μ i j K h - slowCoordI r μ i j K h := by
    rw [slowCoordJ_sub_slowCoordI hμ]
    exact mul_pos hpow_pos hΔ_pos
  have hj_ge_K : slowCoordJ r μ i j K K ≤ slowCoordJ r μ i j K h := by
    simp only [slowCoordJ]
    have hnum : μ j * (1 - (1 - μ i - μ j) ^ h) ≤ μ j * (1 - (1 - μ i - μ j) ^ K) := by
      nlinarith
    have hdiv : μ j * (1 - (1 - μ i - μ j) ^ h) / (μ i + μ j) ≤
        μ j * (1 - (1 - μ i - μ j) ^ K) / (μ i + μ j) :=
      div_le_div_of_nonneg_right hnum hsum_pos.le
    nlinarith
  have hj_gt_K : h < K → slowCoordJ r μ i j K K < slowCoordJ r μ i j K h := by
    intro hlt
    simp only [slowCoordJ]
    have hpow_lt : (1 - μ i - μ j) ^ K < (1 - μ i - μ j) ^ h := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [Nat.add_assoc, pow_add]
      have hpow_d : (1 - μ i - μ j) ^ (d' + 1) < 1 :=
        pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero d')
      nlinarith
    have hnum : μ j * (1 - (1 - μ i - μ j) ^ h) < μ j * (1 - (1 - μ i - μ j) ^ K) := by
      nlinarith
    have hdiv : μ j * (1 - (1 - μ i - μ j) ^ h) / (μ i + μ j) <
        μ j * (1 - (1 - μ i - μ j) ^ K) / (μ i + μ j) :=
      div_lt_div_of_pos_right hnum hsum_pos
    nlinarith
  have hj_le_a : slowCoordJ r μ i j K h ≤ slowParamA r μ i j K := by
    simp only [slowCoordJ]
    have hdiv : 0 ≤ μ j * (1 - (1 - μ i - μ j) ^ h) / (μ i + μ j) := by
      have : 0 ≤ 1 - (1 - μ i - μ j) ^ h := sub_nonneg.mpr hpow_le1
      positivity
    nlinarith
  rw [slowCoordJ_eq_rj hμ r i j K hμ_ord] at hj_ge_K hj_gt_K
  exact ⟨hri_lt0.trans_le hi_ge0, sub_pos.mp hdiff_pos, hj_ge_K, hj_gt_K, hj_le_a⟩

private lemma dwStep_slow_other_pair {n d : ℕ} [NeZero n] [NeZero d]
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    {K h : ℕ} (hh : h < K)
    {X : OpinionState n d}
    (hXk : X k = 0)
    (hXi : X i = EuclideanSpace.single (0 : Fin d) (slowCoordI r μ i j K h))
    (hXj : X j = EuclideanSpace.single (0 : Fin d) (slowCoordJ r μ i j K h))
    (hXl : ∀ l, l ≠ i → l ≠ j → l ≠ k → X l = EuclideanSpace.single (0 : Fin d) (3 * rMax r))
    {e : AgentPair n} (he : e ≠ unorderedPair i j hij) :
    dwStep r μ e X = X := by
  obtain ⟨hi_gt, hij_lt, _, hj_gt_fn, hj_le_a⟩ := slowCoord_bounds hr hμ hr_ord.2 hμ_ord hh.le
  have hj_gt : r j < slowCoordJ r μ i j K h := hj_gt_fn hh
  obtain ⟨ha_sep, _, _⟩ := slow_sep_ineq hr hμ hr_ord.2 hμ_ord K
  have hci_pos : 0 < slowCoordI r μ i j K h := (hr i).trans hi_gt
  have hcj_pos : 0 < slowCoordJ r μ i j K h := hci_pos.trans hij_lt
  have hdist_ki : r i < ‖X k - X i‖ := by
    rw [hXk, hXi, zero_sub, norm_neg, single_norm_eq_abs, abs_of_pos hci_pos]
    exact hi_gt
  have hdist_kj : r j < ‖X k - X j‖ := by
    rw [hXk, hXj, zero_sub, norm_neg, single_norm_eq_abs, abs_of_pos hcj_pos]
    exact hj_gt
  have hdist_out : ∀ m, (m = i ∨ m = j ∨ m = k) → ∀ l, l ≠ i → l ≠ j → l ≠ k →
      rMax r < ‖X l - X m‖ := by
    intro m hm l hli hlj hlk
    rw [hXl l hli hlj hlk]
    rcases hm with hm_i | hm_j | hm_k
    · rw [hm_i, hXi, single_sub_single, single_norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · rw [hm_j, hXj, single_sub_single, single_norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · rw [hm_k, hXk, sub_zero, single_norm_eq_abs,
        abs_of_pos (by linarith [rMin_pos hr, rMin_le r k])]
      linarith [rMin_pos hr, rMin_le r k]
  have hstep_pair : ∀ a b : Fin n, (hab : a ≠ b) →
      (unorderedPair a b hab ≠ unorderedPair i j hij) →
      (if ‖X b - X a‖ ≤ r a then X a + μ a • (X b - X a) else X a) = X a := by
    intro a b hab hne
    by_cases ha_in : a = i ∨ a = j ∨ a = k
    · rw [ite_eq_right_iff]
      intro hle
      exfalso
      by_cases hb_in : b = i ∨ b = j ∨ b = k
      · rcases ha_in with ha_i | ha_j | ha_k <;> rcases hb_in with hb_i | hb_j | hb_k
        · exact hab (ha_i.trans hb_i.symm)
        · apply hne; subst ha_i; subst hb_j; rfl
        · rw [ha_i, hb_k] at hle; linarith [hdist_ki]
        · apply hne; subst ha_j; subst hb_i; exact unorderedPair_comm a b hab
        · exact hab (ha_j.trans hb_j.symm)
        · rw [ha_j, hb_k] at hle; linarith [hdist_kj]
        · rw [ha_k, hb_i, norm_sub_rev] at hle; linarith [hdist_ki, hr_ord.1]
        · rw [ha_k, hb_j, norm_sub_rev] at hle; linarith [hdist_kj, hr_ord.1, hr_ord.2]
        · exact hab (ha_k.trans hb_k.symm)
      · push Not at hb_in
        have hgt := hdist_out a ha_in b hb_in.1 hb_in.2.1 hb_in.2.2
        linarith [le_rMax r a]
    · push Not at ha_in
      by_cases hb_in : b = i ∨ b = j ∨ b = k
      · rw [ite_eq_right_iff]
        intro hle
        exfalso
        have hgt := hdist_out b hb_in a ha_in.1 ha_in.2.1 ha_in.2.2
        rw [norm_sub_rev] at hgt
        linarith [le_rMax r a]
      · push Not at hb_in
        rw [hXl b hb_in.1 hb_in.2.1 hb_in.2.2, hXl a ha_in.1 ha_in.2.1 ha_in.2.2]
        simp
  funext m
  by_cases hm1 : m = e.1.1
  · rw [hm1, dwStep_apply_fst]
    have hpair : unorderedPair e.1.1 e.1.2 e.2.ne = e := by
      simp [unorderedPair_def, e.2]
    have hne1 : unorderedPair e.1.1 e.1.2 e.2.ne ≠ unorderedPair i j hij := by rwa [hpair]
    exact hstep_pair e.1.1 e.1.2 e.2.ne hne1
  · by_cases hm2 : m = e.1.2
    · rw [hm2, dwStep_apply_snd]
      have hpair : unorderedPair e.1.2 e.1.1 e.2.ne' = e := by
        rw [unorderedPair_comm]
        simp [unorderedPair_def, e.2]
      have hne2 : unorderedPair e.1.2 e.1.1 e.2.ne' ≠ unorderedPair i j hij := by rwa [hpair]
      exact hstep_pair e.1.2 e.1.1 e.2.ne' hne2
    · exact dwStep_apply_other r μ e X (by simp [memPair_iff, hm1, hm2])

private lemma slowTraj_zero_ij {n d : ℕ} [NeZero n] [NeZero d]
    (r μ : Fin n → ℝ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (K : ℕ) (u : ℕ → AgentPair n) :
    dwControlTraj r μ u (slowInitState r μ i j k K) 0 i =
        EuclideanSpace.single (0 : Fin d) (r j - slowEps r μ i j / μ j) ∧
      dwControlTraj r μ u (slowInitState r μ i j k K) 0 j =
        EuclideanSpace.single (0 : Fin d) (slowParamA r μ i j K) :=
  ⟨slowInitState_apply_i r μ hik K, slowInitState_apply_j r μ hij hjk K⟩

/-- Exact trajectory characterization (`(\ref{m2_3})`–`(\ref{m2_5})`) strictly before the $K$-th
selection of $\{i, j\}$ completes (`countPair {i, j} u t < K`). -/
theorem slowControl_before_kth {n d : ℕ} [NeZero n] [NeZero d]
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    (K : ℕ) (u : ℕ → AgentPair n) {t : ℕ}
    (ht : countPair (unorderedPair i j hij) u t < K) :
    let X := dwControlTraj r μ u (slowInitState r μ i j k K)
    let h := countPair (unorderedPair i j hij) u t
    X t k = 0 ∧
      (∀ l, l ≠ i → l ≠ j → l ≠ k → X t l = EuclideanSpace.single (0 : Fin d) (3 * rMax r)) ∧
      X t j - X t i = (1 - μ i - μ j) ^ h • (X 0 j - X 0 i) ∧
      X t j = X 0 j - (μ j * (1 - (1 - μ i - μ j) ^ h) / (μ i + μ j)) • (X 0 j - X 0 i) ∧
      r i < ‖X t k - X t i‖ ∧
      r j < ‖X t k - X t j‖ := by
  have hcoords : ∀ s : ℕ, countPair (unorderedPair i j hij) u s < K →
      let X := dwControlTraj r μ u (slowInitState r μ i j k K)
      let hs := countPair (unorderedPair i j hij) u s
      X s k = 0 ∧
        X s i = EuclideanSpace.single (0 : Fin d) (slowCoordI r μ i j K hs) ∧
        X s j = EuclideanSpace.single (0 : Fin d) (slowCoordJ r μ i j K hs) ∧
        (∀ l, l ≠ i → l ≠ j → l ≠ k → X s l = EuclideanSpace.single (0 : Fin d) (3 * rMax r)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨slowInitState_apply_k r μ i j k K, ?_, ?_, ?_⟩
      · simp [slowCoordI_zero, slowInitState_apply_i r μ hik K]
      · simp [slowCoordJ_zero, slowInitState_apply_j r μ hij hjk K]
      · intro l hli hlj hlk
        exact slowInitState_apply_other r μ hli hlj hlk K
    | succ s ih =>
      intro hs1
      have hs0 : countPair (unorderedPair i j hij) u s < K :=
        (countPair_mono _ u (Nat.le_succ s)).trans_lt hs1
      obtain ⟨hXk, hXi, hXj, hXl⟩ := ih hs0
      set hs := countPair (unorderedPair i j hij) u s
      simp only [dwControlTraj_succ, countPair_succ]
      by_cases he : u s = unorderedPair i j hij
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd he hnot), he]
        obtain ⟨hi_gt, hij_lt, _, _, _⟩ := slowCoord_bounds hr hμ hr_ord.2 hμ_ord hs0.le
        obtain ⟨_, ha_sub_lt, _⟩ := slow_sep_ineq hr hμ hr_ord.2 hμ_ord K
        obtain ⟨hq0, hq1⟩ := one_sub_mu_bounds hμ hμ_ord
        have hdiff_le_ri : ‖dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) s j -
            dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) s i‖ ≤ r i := by
          rw [hXj, hXi, single_sub_single (d := d), single_norm_eq_abs (d := d),
            abs_of_pos (sub_pos.mpr hij_lt), slowCoordJ_sub_slowCoordI hμ]
          have hpow_le1 : (1 - μ i - μ j) ^ hs ≤ 1 := pow_le_one₀ hq0.le hq1.le
          have hΔ_pos : 0 < slowParamA r μ i j K - (r j - slowEps r μ i j / μ j) := by
            linarith [slowParamA_ge hr hμ hr_ord.2 hμ_ord K,
              div_pos (slowEps_pos hr hμ hr_ord.2) (hμ j).1]
          nlinarith
        have hdiff_le_rj : ‖dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) s i -
            dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) s j‖ ≤ r j := by
          rw [norm_sub_rev]
          exact hdiff_le_ri.trans hr_ord.2.le
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [dwStep_apply_other _ _ _ _ ((memPair_unorderedPair k i j hij).not.mpr
            (by push Not; exact ⟨hik.symm, hjk.symm⟩))]
          exact hXk
        · rw [dwStep_unorderedPair_left,
            ite_eq_left_iff.mpr (fun hnot ↦ absurd hdiff_le_ri hnot), hXi, hXj,
            single_sub_single, smul_single_eq, single_add_single, ← slowCoordI_succ hμ]
        · rw [dwStep_unorderedPair_right,
            ite_eq_left_iff.mpr (fun hnot ↦ absurd hdiff_le_rj hnot), hXi, hXj,
            single_sub_single, smul_single_eq, single_add_single, ← slowCoordJ_succ hμ]
        · intro l hli hlj hlk
          rw [dwStep_apply_other _ _ _ _ ((memPair_unorderedPair l i j hij).not.mpr
            (by push Not; exact ⟨hli, hlj⟩))]
          exact hXl l hli hlj hlk
      · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq he), add_zero]
        have hstep_eq := dwStep_slow_other_pair hr hμ hij hik hjk hr_ord hμ_ord hs0
          hXk hXi hXj hXl he
        rw [hstep_eq]
        exact ⟨hXk, hXi, hXj, hXl⟩
  obtain ⟨hXk, hXi, hXj, hXl⟩ := hcoords t ht
  set h := countPair (unorderedPair i j hij) u t
  obtain ⟨hi_gt, hij_lt, _, hj_gt_fn, _⟩ := slowCoord_bounds hr hμ hr_ord.2 hμ_ord ht.le
  obtain ⟨hX0i, hX0j⟩ := slowTraj_zero_ij (d := d) r μ hij hik hjk K u
  refine ⟨hXk, hXl, ?_, ?_, ?_, ?_⟩
  · rw [hXj, hXi, hX0j, hX0i, single_sub_single, single_sub_single, smul_single_eq,
      slowCoordJ_sub_slowCoordI hμ]
  · rw [hXj, hX0j, hX0i, single_sub_single, smul_single_eq, single_sub_single]
    congr 1
  · rw [hXk, hXi, zero_sub, norm_neg, single_norm_eq_abs, abs_of_pos ((hr i).trans hi_gt)]
    exact hi_gt
  · rw [hXk, hXj, zero_sub, norm_neg, single_norm_eq_abs,
      abs_of_pos ((hr i).trans (hi_gt.trans hij_lt))]
    exact hj_gt_fn ht

/-- At the $K$-th selection time $t_K$ of $\{i, j\}$ ($K \ge 1$), agent $j$ reaches
$r_j e_0$ at time $t_K + 1 \ge K$ while agent $k$ stays at $\mathbf{0}$, outside agents stay at
$3 r_{\max} e_0$, and $X(t_K + 1)_j - X(t_K + 1)_i = (1 - \mu_i - \mu_j)^K (X(0)_j - X(0)_i)$. -/
theorem slowControl_at_kth {n d : ℕ} [NeZero n] [NeZero d]
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    {K : ℕ} (hK : 1 ≤ K) (u : ℕ → AgentPair n) {tK : ℕ}
    (htK_count : countPair (unorderedPair i j hij) u tK = K - 1)
    (htK_pair : u tK = unorderedPair i j hij) :
    let X := dwControlTraj r μ u (slowInitState r μ i j k K)
    K ≤ tK + 1 ∧
      X (tK + 1) k = 0 ∧
      X (tK + 1) j = EuclideanSpace.single (0 : Fin d) (r j) ∧
      (∀ l, l ≠ i → l ≠ j → l ≠ k →
        X (tK + 1) l = EuclideanSpace.single (0 : Fin d) (3 * rMax r)) ∧
      X (tK + 1) j - X (tK + 1) i = (1 - μ i - μ j) ^ K • (X 0 j - X 0 i) ∧
      r i < ‖X (tK + 1) k - X (tK + 1) i‖ := by
  have htK_lt : countPair (unorderedPair i j hij) u tK < K := by omega
  have htK1_count : countPair (unorderedPair i j hij) u (tK + 1) = K := by
    rw [countPair_succ, htK_count, ite_eq_left_iff.mpr (fun hnot ↦ absurd htK_pair hnot)]
    omega
  have hle : K ≤ tK + 1 := by
    calc K = countPair (unorderedPair i j hij) u (tK + 1) := htK1_count.symm
      _ ≤ tK + 1 := countPair_le_self _ _ _
  have hbefore :=
    slowControl_before_kth (n := n) (d := d) hr hμ hij hik hjk hr_ord hμ_ord K u htK_lt
  obtain ⟨hXk, hXl, hdiff_prev, hXj_prev, _, _⟩ := hbefore
  rw [htK_count] at hdiff_prev hXj_prev
  obtain ⟨hX0i, hX0j⟩ := slowTraj_zero_ij (d := d) r μ hij hik hjk K u
  obtain ⟨hq0, hq1⟩ := one_sub_mu_bounds hμ hμ_ord
  obtain ⟨_, ha_sub_lt, _⟩ := slow_sep_ineq hr hμ hr_ord.2 hμ_ord K
  have hΔ_pos : 0 < slowParamA r μ i j K - (r j - slowEps r μ i j / μ j) := by
    linarith [slowParamA_ge hr hμ hr_ord.2 hμ_ord K,
      div_pos (slowEps_pos hr hμ hr_ord.2) (hμ j).1]
  have hdiff_prev_eq : dwControlTraj r μ u (slowInitState r μ i j k K) tK j -
      dwControlTraj r μ u (slowInitState r μ i j k K) tK i =
      EuclideanSpace.single (0 : Fin d)
        ((1 - μ i - μ j) ^ (K - 1) *
          (slowParamA r μ i j K - (r j - slowEps r μ i j / μ j))) := by
    rw [hdiff_prev, hX0j, hX0i, single_sub_single, smul_single_eq]
  have hdist_le_ri : ‖dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK j -
      dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK i‖ ≤ r i := by
    rw [hdiff_prev_eq, single_norm_eq_abs (d := d),
      abs_of_pos (mul_pos (pow_pos hq0 _) hΔ_pos)]
    have hpow_le1 : (1 - μ i - μ j) ^ (K - 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    nlinarith
  have hdist_le_rj : ‖dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK i -
      dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK j‖ ≤ r j := by
    rw [norm_sub_rev]
    exact hdist_le_ri.trans hr_ord.2.le
  have hXj_eq : dwControlTraj r μ u (slowInitState r μ i j k K) tK j =
      EuclideanSpace.single (0 : Fin d) (slowCoordJ r μ i j K (K - 1)) := by
    rw [hXj_prev, hX0j, hX0i, single_sub_single, smul_single_eq, single_sub_single]
    rfl
  have hXi_eq : dwControlTraj r μ u (slowInitState r μ i j k K) tK i =
      EuclideanSpace.single (0 : Fin d) (slowCoordI r μ i j K (K - 1)) := by
    have h1 : dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK i =
        dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK j -
          (dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK j -
            dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) tK i) := by abel
    rw [h1, hdiff_prev_eq, hXj_eq, single_sub_single]
    congr 1
    have hsub := slowCoordJ_sub_slowCoordI hμ r i j K (K - 1)
    linarith
  have hsucc_k : dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) (tK + 1) k = 0 := by
    rw [dwControlTraj_succ, htK_pair,
      dwStep_apply_other _ _ _ _ ((memPair_unorderedPair k i j hij).not.mpr
        (by push Not; exact ⟨hik.symm, hjk.symm⟩))]
    exact hXk
  have hsucc_i : dwControlTraj r μ u (slowInitState r μ i j k K) (tK + 1) i =
      EuclideanSpace.single (0 : Fin d) (slowCoordI r μ i j K K) := by
    rw [dwControlTraj_succ, htK_pair, dwStep_unorderedPair_left,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hdist_le_ri hnot), hXi_eq, hXj_eq,
      single_sub_single, smul_single_eq, single_add_single, ← slowCoordI_succ hμ,
      Nat.sub_add_cancel hK]
  have hsucc_j : dwControlTraj r μ u (slowInitState r μ i j k K) (tK + 1) j =
      EuclideanSpace.single (0 : Fin d) (r j) := by
    rw [dwControlTraj_succ, htK_pair, dwStep_unorderedPair_right,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hdist_le_rj hnot), hXi_eq, hXj_eq,
      single_sub_single, smul_single_eq, single_add_single, ← slowCoordJ_succ hμ,
      Nat.sub_add_cancel hK, slowCoordJ_eq_rj hμ r i j K hμ_ord]
  have hsucc_l : ∀ l, l ≠ i → l ≠ j → l ≠ k →
      dwControlTraj r μ u (slowInitState r μ i j k K) (tK + 1) l =
        EuclideanSpace.single (0 : Fin d) (3 * rMax r) := by
    intro l hli hlj hlk
    rw [dwControlTraj_succ, htK_pair,
      dwStep_apply_other _ _ _ _ ((memPair_unorderedPair l i j hij).not.mpr
        (by push Not; exact ⟨hli, hlj⟩))]
    exact hXl l hli hlj hlk
  have hsucc_diff : dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) (tK + 1) j -
      dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) (tK + 1) i =
      (1 - μ i - μ j) ^ K •
        (dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) 0 j -
          dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) 0 i) := by
    rw [hsucc_j, ← slowCoordJ_eq_rj hμ r i j K hμ_ord, hsucc_i, hX0j, hX0i,
      single_sub_single, single_sub_single, smul_single_eq, slowCoordJ_sub_slowCoordI hμ]
  have hsucc_ki : r i < ‖dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) (tK + 1) k -
      dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) (tK + 1) i‖ := by
    obtain ⟨hi_gt, _, _, _, _⟩ := slowCoord_bounds hr hμ hr_ord.2 hμ_ord (le_rfl : K ≤ K)
    rw [hsucc_k, hsucc_i, zero_sub, norm_neg, single_norm_eq_abs (d := d),
      abs_of_pos ((hr i).trans hi_gt)]
    exact hi_gt
  exact ⟨hle, hsucc_k, hsucc_j, hsucc_l, hsucc_diff, hsucc_ki⟩

private lemma slowTraj_post_kth_inv {n d : ℕ} [NeZero n] [NeZero d]
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    {K : ℕ} (hK : 1 ≤ K) (u : ℕ → AgentPair n) {tK : ℕ}
    (htK_count : countPair (unorderedPair i j hij) u tK = K - 1)
    (htK_pair : u tK = unorderedPair i j hij) (s : ℕ) :
    let X := dwControlTraj r μ u (slowInitState r μ i j k K)
    (∀ l, l ≠ i → l ≠ j → l ≠ k →
        X (tK + 1 + s) l = EuclideanSpace.single (0 : Fin d) (3 * rMax r)) ∧
      (∀ m, (m = i ∨ m = j ∨ m = k) →
        ∃ y : ℝ, 0 ≤ y ∧ y ≤ r j ∧ X (tK + 1 + s) m = EuclideanSpace.single (0 : Fin d) y) := by
  induction s with
  | zero =>
    have hat :=
      slowControl_at_kth (n := n) (d := d) hr hμ hij hik hjk hr_ord hμ_ord hK u htK_count htK_pair
    obtain ⟨_, hXk0, hXj0_rj, hXl0, hdiff0, _⟩ := hat
    rw [Nat.add_zero]
    refine ⟨hXl0, fun m hm ↦ ?_⟩
    rcases hm with hm_i | hm_j | hm_k
    · rw [hm_i]
      obtain ⟨hX0i, hX0j⟩ := slowTraj_zero_ij (d := d) r μ hij hik hjk K u
      rw [hXj0_rj, hX0j, hX0i, single_sub_single, smul_single_eq] at hdiff0
      set Δ : ℝ := (1 - μ i - μ j) ^ K * (slowParamA r μ i j K - (r j - slowEps r μ i j / μ j))
      have hXi_eq : dwControlTraj r μ u (slowInitState r μ i j k K) (tK + 1) i =
          EuclideanSpace.single (0 : Fin d) (r j - Δ) := by
        have h1 : dwControlTraj r μ u (slowInitState r μ i j k K) (tK + 1) i =
            EuclideanSpace.single (0 : Fin d) (r j) -
              (EuclideanSpace.single (0 : Fin d) (r j) -
                dwControlTraj r μ u (slowInitState r μ i j k K) (tK + 1) i) := by abel
        rw [h1, hdiff0, single_sub_single]
      obtain ⟨hq0, hq1⟩ := one_sub_mu_bounds hμ hμ_ord
      obtain ⟨_, ha_sub_lt, _⟩ := slow_sep_ineq hr hμ hr_ord.2 hμ_ord K
      have hdiff_pos : 0 < slowParamA r μ i j K - (r j - slowEps r μ i j / μ j) := by
        linarith [slowParamA_ge hr hμ hr_ord.2 hμ_ord K,
          div_pos (slowEps_pos hr hμ hr_ord.2) (hμ j).1]
      have hΔ_pos : 0 < Δ := mul_pos (pow_pos hq0 K) hdiff_pos
      have hΔ_lt_rj : Δ < r j := by
        have hpow_le1 : (1 - μ i - μ j) ^ K ≤ 1 := pow_le_one₀ hq0.le hq1.le
        nlinarith [hr_ord.2]
      exact ⟨r j - Δ, by linarith, by linarith, hXi_eq⟩
    · rw [hm_j]
      exact ⟨r j, (hr j).le, le_rfl, hXj0_rj⟩
    · rw [hm_k]
      refine ⟨0, le_rfl, (hr j).le, ?_⟩
      rw [hXk0]
      ext idx
      simp [EuclideanSpace.single]
  | succ s ih =>
    obtain ⟨hXl_s, hXm_s⟩ := ih
    dsimp only
    rw [← Nat.add_assoc (tK + 1) s 1, dwControlTraj_succ]
    set Xs := dwControlTraj r μ u (slowInitState (d := d) r μ i j k K) (tK + 1 + s)
    have hrj_max : r j ≤ rMax r := le_rMax r j
    have hno_cross : ∀ m, (m = i ∨ m = j ∨ m = k) → ∀ l, l ≠ i → l ≠ j → l ≠ k →
        ¬ ‖Xs l - Xs m‖ ≤ r m ∧ ¬ ‖Xs m - Xs l‖ ≤ r l := by
      intro m hm l hli hlj hlk
      obtain ⟨y, hy0, hyrj, hXm_eq⟩ := hXm_s m hm
      have hdist_val : ‖Xs l - Xs m‖ = 3 * rMax r - y := by
        rw [hXl_s l hli hlj hlk, hXm_eq, single_sub_single (d := d),
          single_norm_eq_abs (d := d), abs_of_pos (by linarith [hr j])]
      refine ⟨?_, ?_⟩
      · rw [hdist_val]; linarith [le_rMax r m, hr j]
      · rw [norm_sub_rev, hdist_val]; linarith [le_rMax r l, hr j]
    set u_step := u (tK + 1 + s)
    refine ⟨?_, ?_⟩
    · intro l hli hlj hlk
      by_cases hl1 : l = u_step.1.1
      · have hstep1 : dwStep r μ u_step Xs l =
            if ‖Xs u_step.1.2 - Xs l‖ ≤ r l then
              Xs l + μ l • (Xs u_step.1.2 - Xs l)
            else Xs l := by
          rw [hl1, dwStep_apply_fst]
        rw [hstep1]
        by_cases hb : u_step.1.2 = i ∨ u_step.1.2 = j ∨ u_step.1.2 = k
        · rw [ite_eq_right_iff.mpr fun hle ↦
            False.elim ((hno_cross _ hb l hli hlj hlk).2 hle), hXl_s l hli hlj hlk]
        · push Not at hb
          rw [hXl_s _ hb.1 hb.2.1 hb.2.2, hXl_s l hli hlj hlk, sub_self, smul_zero, add_zero,
            ite_self]
      · by_cases hl2 : l = u_step.1.2
        · have hstep2 : dwStep r μ u_step Xs l =
              if ‖Xs u_step.1.1 - Xs l‖ ≤ r l then
                Xs l + μ l • (Xs u_step.1.1 - Xs l)
              else Xs l := by
            rw [hl2, dwStep_apply_snd]
          rw [hstep2]
          by_cases ha : u_step.1.1 = i ∨ u_step.1.1 = j ∨ u_step.1.1 = k
          · rw [ite_eq_right_iff.mpr fun hle ↦
              False.elim ((hno_cross _ ha l hli hlj hlk).2 hle), hXl_s l hli hlj hlk]
          · push Not at ha
            rw [hXl_s _ ha.1 ha.2.1 ha.2.2, hXl_s l hli hlj hlk, sub_self, smul_zero, add_zero,
              ite_self]
        · rw [dwStep_apply_other _ _ _ _ (by simp [memPair_iff, hl1, hl2])]
          exact hXl_s l hli hlj hlk
    · intro m hm
      obtain ⟨ym, hym0, hymrj, hXm_eq⟩ := hXm_s m hm
      have hstep_comb : ∀ b : Fin n,
          (‖Xs b - Xs m‖ ≤ r m → b = i ∨ b = j ∨ b = k) →
          ∃ y' : ℝ, 0 ≤ y' ∧ y' ≤ r j ∧
            (if ‖Xs b - Xs m‖ ≤ r m then Xs m + μ m • (Xs b - Xs m) else Xs m) =
              EuclideanSpace.single (0 : Fin d) y' := by
        intro b hb_in
        split_ifs with hcond
        · obtain ⟨yb, hyb0, hybrj, hXb_eq⟩ := hXm_s b (hb_in hcond)
          refine ⟨ym + μ m * (yb - ym), by nlinarith [(hμ m).1, (hμ m).2],
            by nlinarith [(hμ m).1, (hμ m).2], ?_⟩
          rw [hXm_eq, hXb_eq, single_sub_single (d := d), smul_single_eq, single_add_single]
        · exact ⟨ym, hym0, hymrj, hXm_eq⟩
      by_cases hm1 : m = u_step.1.1
      · have hstep1 : dwStep r μ u_step Xs m =
            if ‖Xs u_step.1.2 - Xs m‖ ≤ r m then
              Xs m + μ m • (Xs u_step.1.2 - Xs m)
            else Xs m := by
          rw [hm1, dwStep_apply_fst]
        rw [hstep1]
        refine hstep_comb u_step.1.2 fun hcond ↦ ?_
        by_contra hb
        push Not at hb
        exact (hno_cross m hm _ hb.1 hb.2.1 hb.2.2).1 hcond
      · by_cases hm2 : m = u_step.1.2
        · have hstep2 : dwStep r μ u_step Xs m =
              if ‖Xs u_step.1.1 - Xs m‖ ≤ r m then
                Xs m + μ m • (Xs u_step.1.1 - Xs m)
              else Xs m := by
            rw [hm2, dwStep_apply_snd]
          rw [hstep2]
          refine hstep_comb u_step.1.1 fun hcond ↦ ?_
          by_contra hb
          push Not at hb
          exact (hno_cross m hm _ hb.1 hb.2.1 hb.2.2).1 hcond
        · rw [dwStep_apply_other _ _ _ _ (by simp [memPair_iff, hm1, hm2])]
          exact ⟨ym, hym0, hymrj, hXm_eq⟩

/-- **Theorem `result2` (`\label{result2}`, Section III.C)**: Assuming almost-sure convergence
of heterogeneous DW trajectories to separated limit configurations, if there exist three distinct
agents $i, j, k$ with $r_k \le r_i < r_j$ and $\mu_i + \mu_j < 1$ ($\mu_i, \mu_j \le 1/2$, at
least one strict), then almost surely for every $K \in \mathbb{N}$ there exists an initial state
$X(0)$ whose $(r_j / 2)$-convergence time is at least $K$. -/
theorem slow_convergence_of_ae_tendsto {n d : ℕ} [NeZero d] (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    (hae : ∀ X₀ : OpinionState n d, ∀ᵐ ω ∂dwMeasure n hn,
      ∃ xStar : OpinionState n d,
        (∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t l) atTop (𝓝 (xStar l))) ∧
        (∀ a b : Fin n, a ≠ b → xStar a = xStar b ∨ max (r a) (r b) ≤ ‖xStar a - xStar b‖)) :
    ∀ᵐ ω ∂dwMeasure n hn,
      ∀ K : ℕ, ∃ (X₀ xStar : OpinionState n d),
        (∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t l) atTop (𝓝 (xStar l))) ∧
        (K : ℕ∞) ≤ convTime (dwTraj r μ X₀ ω) xStar (r j / 2) := by
  have hNe : NeZero n := ⟨by omega⟩
  have hae_K : ∀ K : ℕ, ∀ᵐ ω ∂dwMeasure n hn,
      ∃ xStar : OpinionState n d,
        (∀ l : Fin n,
          Tendsto (fun t ↦ dwTraj r μ (slowInitState r μ i j k K) ω t l) atTop (𝓝 (xStar l))) ∧
        (∀ a b : Fin n, a ≠ b → xStar a = xStar b ∨ max (r a) (r b) ≤ ‖xStar a - xStar b‖) :=
    fun K ↦ hae (slowInitState r μ i j k K)
  rw [← ae_all_iff] at hae_K
  filter_upwards [ae_infinite_pair hn (unorderedPair i j hij),
    ae_infinite_pair hn (unorderedPair j k hjk), hae_K] with ω hinf_ij hinf_jk hconv K
  obtain ⟨xStar, htend, hsep⟩ := hconv K
  refine ⟨slowInitState r μ i j k K, xStar, htend, ?_⟩
  cases K with
  | zero => exact zero_le
  | succ K₀ =>
    set K : ℕ := K₀ + 1
    have hK : 1 ≤ K := Nat.le_add_left 1 K₀
    obtain ⟨tK, htK_count, htK_pair⟩ := exists_kth_occurrence hinf_ij (K - 1)
    obtain ⟨hK_le, _, _⟩ :=
      slowControl_at_kth (n := n) (d := d) hr hμ hij hik hjk hr_ord hμ_ord hK ω htK_count htK_pair
    have hxj_eq_xk : xStar j = xStar k := by
      rcases hsep j k hjk with hEq | hfar
      · exact hEq
      · exfalso
        have hrj_le : r j ≤ ‖xStar j - xStar k‖ := (le_max_left (r j) (r k)).trans hfar
        have hdist_tend : Tendsto
            (fun t ↦ ‖dwTraj r μ (slowInitState r μ i j k K) ω t j -
              dwTraj r μ (slowInitState r μ i j k K) ω t k‖)
            atTop (𝓝 ‖xStar j - xStar k‖) :=
          ((htend j).sub (htend k)).norm
        have hgap_pos : 0 < μ j * r j / 2 := div_pos (mul_pos (hμ j).1 (hr j)) (by norm_num)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist_tend (μ j * r j / 2) hgap_pos
        obtain ⟨t', ht'_pair, ht'_gt⟩ := hinf_jk.exists_gt (max N (tK + 1))
        have ht'_ge_T : tK + 1 ≤ t' := (le_max_right N (tK + 1)).trans ht'_gt.le
        set s : ℕ := t' - (tK + 1)
        have ht'_eq : t' = tK + 1 + s := (Nat.add_sub_of_le ht'_ge_T).symm
        obtain ⟨_, hXm⟩ :=
          slowTraj_post_kth_inv (n := n) (d := d) hr hμ hij hik hjk hr_ord hμ_ord hK ω
            htK_count htK_pair s
        rw [← ht'_eq] at hXm
        obtain ⟨yj, hyj0, hyjrj, hXj_eq⟩ := hXm j (Or.inr (Or.inl rfl))
        obtain ⟨yk, hyk0, hykrj, hXk_eq⟩ := hXm k (Or.inr (Or.inr rfl))
        rw [← dwTraj_def] at hXj_eq hXk_eq
        have hdist_le_rj : ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω t' k -
            dwTraj r μ (slowInitState (d := d) r μ i j k K) ω t' j‖ ≤ r j := by
          rw [hXk_eq, hXj_eq, single_sub_single (d := d), single_norm_eq_abs (d := d), abs_le]
          constructor <;> linarith
        have hnext_j : dwTraj r μ (slowInitState r μ i j k K) ω (t' + 1) j =
            EuclideanSpace.single (0 : Fin d) ((1 - μ j) * yj + μ j * yk) := by
          rw [dwTraj_succ, ht'_pair, dwStep_unorderedPair_left,
            ite_eq_left_iff.mpr (fun hnot ↦ absurd hdist_le_rj hnot),
            hXj_eq, hXk_eq, single_sub_single, smul_single_eq, single_add_single]
          congr 1; ring
        have hnext_k : dwTraj r μ (slowInitState (d := d) r μ i j k K) ω (t' + 1) k =
            if ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω t' j -
                dwTraj r μ (slowInitState (d := d) r μ i j k K) ω t' k‖ ≤ r k then
              EuclideanSpace.single (0 : Fin d) ((1 - μ k) * yk + μ k * yj)
            else EuclideanSpace.single (0 : Fin d) yk := by
          rw [dwTraj_succ, ht'_pair, dwStep_unorderedPair_right]
          split_ifs
          · rw [hXj_eq, hXk_eq, single_sub_single, smul_single_eq, single_add_single]
            congr 1; ring
          · exact hXk_eq
        have hnext_dist : ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω (t' + 1) j -
            dwTraj r μ (slowInitState (d := d) r μ i j k K) ω (t' + 1) k‖ ≤ (1 - μ j) * r j := by
          rw [hnext_j, hnext_k]
          split_ifs with hle_k
          · rw [single_sub_single (d := d), single_norm_eq_abs (d := d), abs_le]
            have hdist_k : |yj - yk| ≤ r k := by
              rw [hXj_eq, hXk_eq, single_sub_single (d := d), single_norm_eq_abs (d := d)] at hle_k
              exact hle_k
            have h1 : (1 - μ j) * yj + μ j * yk - ((1 - μ k) * yk + μ k * yj) =
                (1 - μ j - μ k) * (yj - yk) := by ring
            rw [h1]
            have hμj1 : 0 < 1 - μ j := sub_pos.mpr (hμ j).2
            have hμk0 : 0 < μ k := (hμ k).1
            have hμk1 : μ k < 1 := (hμ k).2
            have habs_mul : |(1 - μ j - μ k) * (yj - yk)| ≤ (1 - μ j) * r j := by
              have hμj_half : μ j ≤ 1 / 2 := by rcases hμ_ord with h | h <;> linarith
              rw [abs_mul]
              by_cases hsign : 0 ≤ 1 - μ j - μ k
              · rw [abs_of_nonneg hsign]
                nlinarith [abs_nonneg (yj - yk), hdist_k, hr_ord.1, hr_ord.2]
              · push Not at hsign
                rw [abs_of_neg hsign]
                nlinarith [abs_nonneg (yj - yk), hdist_k, hμj_half, hr_ord.1, hr_ord.2]
            exact abs_le.mp habs_mul
          · rw [single_sub_single (d := d), single_norm_eq_abs (d := d), abs_le]
            have h1 : (1 - μ j) * yj + μ j * yk - yk = (1 - μ j) * (yj - yk) := by ring
            rw [h1]
            have hμj1 : 0 < 1 - μ j := sub_pos.mpr (hμ j).2
            constructor <;> nlinarith
        have hclose_lim := hN (t' + 1) (by omega)
        rw [Real.dist_eq, abs_lt] at hclose_lim
        nlinarith [hr j]
    rw [convTime_def]
    refine le_sInf ?_
    rintro _ ⟨m, rfl, hm1, hm_close⟩
    rw [Nat.cast_le]
    by_contra hlt
    push Not at hlt
    have hm_le_tK : m ≤ tK := by omega
    have hm_count : countPair (unorderedPair i j hij) ω m < K := by
      have h1 : countPair (unorderedPair i j hij) ω m ≤ countPair (unorderedPair i j hij) ω tK :=
        countPair_mono _ ω hm_le_tK
      omega
    obtain ⟨_, _, _, _, _, hgt⟩ :=
      slowControl_before_kth (n := n) (d := d) hr hμ hij hik hjk hr_ord hμ_ord K ω hm_count
    have htri : ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m k -
        dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m j‖ ≤ r j := by
      calc ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m k -
              dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m j‖
          = ‖(dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m k - xStar k) +
              (xStar j - dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m j)‖ := by
            rw [hxj_eq_xk]; congr 1; abel
        _ ≤ ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m k - xStar k‖ +
              ‖xStar j - dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m j‖ := norm_add_le _ _
        _ = ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m k - xStar k‖ +
              ‖dwTraj r μ (slowInitState (d := d) r μ i j k K) ω m j - xStar j‖ := by
            rw [norm_sub_rev (xStar j)]
        _ ≤ r j / 2 + r j / 2 := add_le_add (hm_close k) (hm_close j)
        _ = r j := by ring
    rw [dwTraj_def] at htri
    linarith

/-- Every convergent trajectory has strictly finite $\varepsilon$-convergence time for
$\varepsilon > 0$. -/
theorem convTime_lt_top_of_tendsto {n d : ℕ} (traj : ℕ → OpinionState n d)
    (xStar : OpinionState n d) {ε : ℝ} (hε : 0 < ε)
    (htend : ∀ l : Fin n, Tendsto (fun t ↦ traj t l) atTop (𝓝 (xStar l))) :
    convTime traj xStar ε < ⊤ := by
  have hN : ∀ l : Fin n, ∃ N : ℕ, ∀ t ≥ N, ‖traj t l - xStar l‖ ≤ ε := by
    intro l
    obtain ⟨N, hNl⟩ := Metric.tendsto_atTop.mp (htend l) ε hε
    exact ⟨N, fun t ht ↦ (dist_eq_norm _ _).symm.le.trans (hNl t ht).le⟩
  choose N hN using hN
  let M : ℕ := 1 + Finset.univ.sup N
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  have hM_close : ∀ l : Fin n, ‖traj M l - xStar l‖ ≤ ε := fun l ↦
    hN l M (Nat.le_add_left_of_le (Finset.le_sup (Finset.mem_univ l)))
  have hle : convTime traj xStar ε ≤ (M : ℕ∞) := by
    rw [convTime_def]
    exact sInf_le ⟨M, rfl, hM1, hM_close⟩
  exact hle.trans_lt (WithTop.coe_lt_top M)

/-- Supremum formulation of Theorem `result2`: under the hypotheses of
`slow_convergence_of_ae_tendsto`, almost surely the supremum of $\tau_{X(0)}(r_j / 2)$ over all
initial states $X(0) \in \mathbb{R}^{n \times d}$ for which `dwTraj r μ X₀ ω` converges to a limit
`xStar` equals $\infty$. -/
theorem slow_convergence_iSup_of_ae_tendsto {n d : ℕ} [NeZero d] (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    (hae : ∀ X₀ : OpinionState n d, ∀ᵐ ω ∂dwMeasure n hn,
      ∃ xStar : OpinionState n d,
        (∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t l) atTop (𝓝 (xStar l))) ∧
        (∀ a b : Fin n, a ≠ b → xStar a = xStar b ∨ max (r a) (r b) ≤ ‖xStar a - xStar b‖)) :
    ∀ᵐ ω ∂dwMeasure n hn,
      (⨆ p : { p : OpinionState n d × OpinionState n d //
          ∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ p.1 ω t l) atTop (𝓝 (p.2 l)) },
        convTime (dwTraj r μ p.1.1 ω) p.1.2 (r j / 2)) = ⊤ := by
  filter_upwards [slow_convergence_of_ae_tendsto hn hr hμ hij hik hjk hr_ord hμ_ord hae] with ω hω
  rw [eq_top_iff]
  have hge : ∀ K : ℕ, (K : ℕ∞) ≤
      ⨆ p : { p : OpinionState n d × OpinionState n d //
          ∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ p.1 ω t l) atTop (𝓝 (p.2 l)) },
        convTime (dwTraj r μ p.1.1 ω) p.1.2 (r j / 2) := by
    intro K
    obtain ⟨X₀, xStar, htend, hK⟩ := hω K
    exact hK.trans (le_iSup (fun p : { p : OpinionState n d × OpinionState n d //
      ∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ p.1 ω t l) atTop (𝓝 (p.2 l)) } ↦
      convTime (dwTraj r μ p.1.1 ω) p.1.2 (r j / 2)) ⟨(X₀, xStar), htend⟩)
  cases hsup : ⨆ p : { p : OpinionState n d × OpinionState n d //
      ∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ p.1 ω t l) atTop (𝓝 (p.2 l)) },
      convTime (dwTraj r μ p.1.1 ω) p.1.2 (r j / 2) with
  | top => exact le_rfl
  | coe m =>
    have hcontra := hge (m + 1)
    rw [hsup, Nat.cast_le] at hcontra
    omega

end Papers.arxiv_2409_01593
