module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2406_01959.Basic
public import Papers.arxiv_2406_01959.Convergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
import PaperLib.Probability.StochasticApproximation.RandomizedStopping
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ada-STORM: Anytime Doubling Trick (Theorem 2), Errata, and 2D Witness

Formalization of Section 3.3, Appendix B, Theorem 2,
errata counterexamples, and a 2D Euclidean witness (`arXiv:2406.01959v1`).

## Main declarations

* `doublingStage`, `doublingStageLen`, `doublingStageStart`, `doublingBudget`,
  `doublingNumStages`, `doublingLastCompleteStage`: anytime stage indexing and budget bounds.
* `doublingStormState`, `doublingStormX`, `doublingStormV`, `doublingStormEta`,
  `doublingStormBeta`, `doublingStormOutputIdx`: restarted doubling trajectory and stage lemmas.
* `doublingStorm_rate_explicit`, `doublingStorm_rate`: explicit and asymptotic `O(T^{-1/3})` rates.
* `doubling_log2_T_eq_zero_at_one`, `doubling_warmStart_suboptimality_counterexample`: errata.
* `exists_euclidean_fin2_nonconvex_doublingStorm_witness`: 2D Euclidean non-vacuity witness.

## Formalization Notes (`neurips_2024.tex`)

1. **Stage count at `T = 1` (Appendix B)**: `Nat.log 2 1 = 0`, whereas `∑_{j<K} 2^j < T` iff
   `2^K ≤ T + 1`, giving `doublingNumStages T = ⌊log₂(T + 1)⌋ ≥ 1` and `(T : ℝ) < 4 * 2^{K₀}`.
2. **Stage-boundary reset**: applying fixed-horizon bounds to the last complete stage requires
   resetting `x` to `x₀` at `doublingStageStart k`; warm-starting Stage 2 from Stage 1's terminal
   iterate violates `f(x) - f_* ≤ Δf` with probability `1`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 1. Anytime doubling-trick stage indexing -/

section StageIndexing

/-- 0-indexed doubling stage `⌊log₂(t + 1)⌋` containing global iteration `t`. -/
def doublingStage (t : ℕ) : ℕ := Nat.log 2 (t + 1)

/-- Definitional unfolding of `doublingStage`. -/
theorem doublingStage_def (t : ℕ) : doublingStage t = Nat.log 2 (t + 1) := rfl

/-- Length `2 ^ k` of doubling stage `k`. -/
def doublingStageLen (k : ℕ) : ℕ := 2 ^ k

/-- Definitional unfolding of `doublingStageLen`. -/
theorem doublingStageLen_def (k : ℕ) : doublingStageLen k = 2 ^ k := rfl

/-- Global 0-indexed start time `2 ^ k - 1` of doubling stage `k`. -/
def doublingStageStart (k : ℕ) : ℕ := 2 ^ k - 1

/-- Definitional unfolding of `doublingStageStart`. -/
theorem doublingStageStart_def (k : ℕ) : doublingStageStart k = 2 ^ k - 1 := rfl

/-- Current stage horizon budget `I_t = 2 ^ ⌊log₂(t + 1)⌋` at global iteration `t`. -/
def doublingBudget (t : ℕ) : ℕ := 2 ^ doublingStage t

/-- Definitional unfolding of `doublingBudget`. -/
theorem doublingBudget_def (t : ℕ) : doublingBudget t = 2 ^ doublingStage t := rfl

/-- Total number of complete doubling stages `⌊log₂(T + 1)⌋` within `T` iterations. -/
def doublingNumStages (T : ℕ) : ℕ := Nat.log 2 (T + 1)

/-- Definitional unfolding of `doublingNumStages`. -/
theorem doublingNumStages_def (T : ℕ) : doublingNumStages T = Nat.log 2 (T + 1) := rfl

/-- 0-indexed last complete stage `K₀ = doublingNumStages T - 1` within `T` iterations. -/
def doublingLastCompleteStage (T : ℕ) : ℕ := doublingNumStages T - 1

/-- Definitional unfolding of `doublingLastCompleteStage`. -/
theorem doublingLastCompleteStage_def (T : ℕ) :
    doublingLastCompleteStage T = doublingNumStages T - 1 := rfl

/-- Stage `0` begins at global iteration `0`. -/
@[simp, grind =]
theorem doublingStage_zero : doublingStage 0 = 0 := Nat.log_one_right 2

/-- Stage `0` start index is `0`. -/
@[simp, grind =]
theorem doublingStageStart_zero : doublingStageStart 0 = 0 := by
  rw [doublingStageStart_def]; norm_num

/-- Every doubling stage has positive length `1 ≤ doublingStageLen k`. -/
theorem one_le_doublingStageLen (k : ℕ) : 1 ≤ doublingStageLen k := Nat.one_le_two_pow

/-- Every global iteration has positive stage budget `1 ≤ doublingBudget t`. -/
theorem one_le_doublingBudget (t : ℕ) : 1 ≤ doublingBudget t := Nat.one_le_two_pow

/-- Stage `k + 1` starts immediately after stage `k` ends. -/
theorem doublingStageStart_succ (k : ℕ) :
    doublingStageStart (k + 1) = doublingStageStart k + doublingStageLen k := by
  rw [doublingStageStart_def, doublingStageStart_def, doublingStageLen_def]
  have hk := @Nat.one_le_two_pow k
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- Stage characterization: `doublingStage t = k` iff `t ∈ [2^k - 1, 2^k - 1 + 2^k)`. -/
theorem doublingStage_eq_iff (t k : ℕ) :
    doublingStage t = k ↔
      doublingStageStart k ≤ t ∧ t < doublingStageStart k + doublingStageLen k := by
  rw [doublingStage_def, Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, Nat.succ_ne_zero t⟩),
    doublingStageStart_def, doublingStageLen_def]
  have hk := @Nat.one_le_two_pow k
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- Lower stage boundary characterization: `doublingStageStart k ≤ t` iff `k ≤ doublingStage t`. -/
theorem doublingStageStart_le_iff (k t : ℕ) : doublingStageStart k ≤ t ↔ k ≤ doublingStage t := by
  rw [doublingStageStart_def, doublingStage_def,
    Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.succ_ne_zero t)]
  have hk := @Nat.one_le_two_pow k; omega

/-- Every global iteration `t` is at least its own stage start index. -/
theorem doublingStageStart_le (t : ℕ) : doublingStageStart (doublingStage t) ≤ t :=
  (doublingStageStart_le_iff _ _).2 le_rfl

/-- Every offset `s < 2 ^ k` inside stage `k` has `doublingStage (doublingStageStart k + s) = k`. -/
theorem doublingStage_start_add (k : ℕ) {s : ℕ} (hs : s < 2 ^ k) :
    doublingStage (doublingStageStart k + s) = k :=
  (doublingStage_eq_iff _ k).2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hs _⟩

/-- At least one complete stage is completed whenever `1 ≤ T`. -/
theorem one_le_doublingNumStages {T : ℕ} (hT : 1 ≤ T) : 1 ≤ doublingNumStages T :=
  Nat.log_pos Nat.one_lt_two (by omega)

/-- For `1 ≤ T`, the last complete stage `K₀ = doublingLastCompleteStage T` completes within `T`
iterations and has length `doublingStageLen K₀ > T / 4`. -/
theorem doublingLastCompleteStage_budget_bounds {T : ℕ} (hT : 1 ≤ T) :
    doublingStageStart (doublingLastCompleteStage T) +
        doublingStageLen (doublingLastCompleteStage T) ≤ T ∧
      (T : ℝ) < 4 * (doublingStageLen (doublingLastCompleteStage T) : ℝ) := by
  have hm := one_le_doublingNumStages hT
  have hm_eq : doublingLastCompleteStage T + 1 = doublingNumStages T := by
    rw [doublingLastCompleteStage_def]; omega
  have hpow_le : 2 ^ doublingNumStages T ≤ T + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero T)
  have hlt_pow : T + 1 < 2 ^ (doublingNumStages T + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (T + 1)
  refine ⟨by rw [← doublingStageStart_succ, hm_eq, doublingStageStart_def]; omega, ?_⟩
  have hnat : T < 4 * doublingStageLen (doublingLastCompleteStage T) := by
    rw [doublingStageLen_def]
    have h2 : 2 ^ (doublingNumStages T + 1) = 4 * 2 ^ doublingLastCompleteStage T := by
      rw [← hm_eq, show doublingLastCompleteStage T + 1 + 1 = doublingLastCompleteStage T + 2
        by omega, Nat.pow_add, Nat.mul_comm]
    omega
  exact_mod_cast hnat

end StageIndexing

/-! ### 2. Anytime restarted doubling Ada-STORM trajectory -/

section Trajectory

variable {H Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Anytime doubling-trick momentum parameter `β_t = I_t^{-2/3}`. -/
def doublingStormBeta (t : ℕ) : ℝ := adaStormBeta (doublingBudget t)

/-- Definitional unfolding of `doublingStormBeta`. -/
theorem doublingStormBeta_def (t : ℕ) :
    doublingStormBeta t = adaStormBeta (doublingBudget t) := rfl

/-- Recursive global state `(x_t, v_{0..t})` for anytime restarted doubling Ada-STORM, resetting
`x` to `x₀` and recomputing a fresh mini-batch estimator at every `doublingStageStart k`. -/
def doublingStormState (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ) :
    ℕ → Ω → H × (ℕ → H)
  | 0, ω =>
    let k₀ := doublingStage 0
    (x₀, fun _ ↦ (adaStormB₀ (doublingStageLen k₀) : ℝ)⁻¹ •
      ∑ i : Fin (adaStormB₀ (doublingStageLen k₀)), gradEst x₀ (ξ₀ k₀ i ω))
  | t + 1, ω =>
    let st := doublingStormState x₀ gradEst α ξ₀ ξ t ω; let vh := st.2
    let kNext := doublingStage (t + 1)
    if t + 1 = doublingStageStart kNext then
      (x₀, fun i ↦ if i ≤ t then vh i else (adaStormB₀ (doublingStageLen kNext) : ℝ)⁻¹ •
        ∑ j : Fin (adaStormB₀ (doublingStageLen kNext)), gradEst x₀ (ξ₀ kNext j ω))
    else
      let k := doublingStage t; let xt := st.1; let vt := vh t
      let M := adaStormM (doublingBudget t)
      let S := ∑ i ∈ Finset.Icc (doublingStageStart k) t, ‖vh i‖ ^ 2
      let ηt := if S ≤ M then M⁻¹ else M ^ (-(1 - α)) * S ^ (-α)
      let xt1 := xt - ηt • vt; let β := doublingStormBeta t; let s := t - doublingStageStart k
      let vNext := (1 - β) • vt + β • gradEst xt1 (ξ k s ω) +
        (1 - β) • (gradEst xt1 (ξ k s ω) - gradEst xt (ξ k s ω))
      (xt1, fun i ↦ if i ≤ t then vh i else vNext)

/-- Anytime restarted doubling Ada-STORM iterate sequence `x_t`. -/
def doublingStormX (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (t : ℕ) (ω : Ω) : H := (doublingStormState x₀ gradEst α ξ₀ ξ t ω).1

/-- Anytime restarted doubling Ada-STORM gradient estimator sequence `v_t`. -/
def doublingStormV (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (t : ℕ) (ω : Ω) : H := (doublingStormState x₀ gradEst α ξ₀ ξ t ω).2 t

/-- Anytime restarted doubling Ada-STORM adaptive clipped learning rate `η_t` with stage budget
`I_t = doublingBudget t` and within-stage cumulative squared estimator norm sum. -/
def doublingStormEta (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (t : ℕ) (ω : Ω) : ℝ :=
  let M := adaStormM (doublingBudget t)
  let S := ∑ i ∈ Finset.Icc (doublingStageStart (doublingStage t)) t,
    ‖doublingStormV x₀ gradEst α ξ₀ ξ i ω‖ ^ 2
  if S ≤ M then M⁻¹ else M ^ (-(1 - α)) * S ^ (-α)

/-- Definitional unfolding of `doublingStormEta`. -/
theorem doublingStormEta_def (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (t : ℕ) (ω : Ω) :
    doublingStormEta x₀ gradEst α ξ₀ ξ t ω =
      let M := adaStormM (doublingBudget t)
      let S := ∑ i ∈ Finset.Icc (doublingStageStart (doublingStage t)) t,
        ‖doublingStormV x₀ gradEst α ξ₀ ξ i ω‖ ^ 2
      if S ≤ M then M⁻¹ else M ^ (-(1 - α)) * S ^ (-α) := rfl

private lemma doublingStormState_snd_eq (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ) (ω : Ω) :
    ∀ t i : ℕ, i ≤ t →
      (doublingStormState x₀ gradEst α ξ₀ ξ t ω).2 i =
        doublingStormV x₀ gradEst α ξ₀ ξ i ω := by
  intro t; induction t with
  | zero => intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; rfl
  | succ m ih =>
    intro i hi; rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hm : i ≤ m := Nat.lt_succ_iff.1 hlt
      dsimp only [doublingStormState]; split_ifs <;> simp only [hm, ↓reduceIte] <;> exact ih i hm

private lemma doublingStormState_eta_eq (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (t : ℕ) (ω : Ω) :
    (let M := adaStormM (doublingBudget t)
     let S := ∑ i ∈ Finset.Icc (doublingStageStart (doublingStage t)) t,
       ‖(doublingStormState x₀ gradEst α ξ₀ ξ t ω).2 i‖ ^ 2
     if S ≤ M then M⁻¹ else M ^ (-(1 - α)) * S ^ (-α)) =
      doublingStormEta x₀ gradEst α ξ₀ ξ t ω := by
  rw [doublingStormEta_def]; dsimp only
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg (‖·‖ ^ 2)
    (doublingStormState_snd_eq x₀ gradEst α ξ₀ ξ ω t i (Finset.mem_Icc.1 hi).2)]

/-- Initial doubling Ada-STORM iterate `x_0 = x₀`. -/
@[simp, grind =]
theorem doublingStormX_zero (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ) (ω : Ω) :
    doublingStormX x₀ gradEst α ξ₀ ξ 0 ω = x₀ := rfl

/-- Stage-boundary iterate reset: `x_t = x₀` at `t = doublingStageStart (doublingStage t)`. -/
theorem doublingStormX_reset (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    {t : ℕ} (ht : t = doublingStageStart (doublingStage t)) (ω : Ω) :
    doublingStormX x₀ gradEst α ξ₀ ξ t ω = x₀ := by
  cases t with
  | zero => rfl
  | succ m =>
    change (doublingStormState x₀ gradEst α ξ₀ ξ (m + 1) ω).1 = x₀
    dsimp only [doublingStormState]; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- Within-stage iterate update `x_{t+1} = x_t - η_t • v_t` away from stage resets. -/
theorem doublingStormX_succ_of_ne (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    {t : ℕ} (ht : t + 1 ≠ doublingStageStart (doublingStage (t + 1))) (ω : Ω) :
    doublingStormX x₀ gradEst α ξ₀ ξ (t + 1) ω =
      doublingStormX x₀ gradEst α ξ₀ ξ t ω -
        doublingStormEta x₀ gradEst α ξ₀ ξ t ω • doublingStormV x₀ gradEst α ξ₀ ξ t ω := by
  change (doublingStormState x₀ gradEst α ξ₀ ξ (t + 1) ω).1 = _
  dsimp only [doublingStormState]
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht), doublingStormState_eta_eq]; rfl

/-- Stage-boundary reset of `v_t` at `t = doublingStageStart (doublingStage t)`. -/
theorem doublingStormV_reset (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    {t : ℕ} (ht : t = doublingStageStart (doublingStage t)) (ω : Ω) :
    doublingStormV x₀ gradEst α ξ₀ ξ t ω =
      (adaStormB₀ (doublingStageLen (doublingStage t)) : ℝ)⁻¹ •
        ∑ i : Fin (adaStormB₀ (doublingStageLen (doublingStage t))),
          gradEst x₀ (ξ₀ (doublingStage t) i ω) := by
  cases t with
  | zero => rfl
  | succ m =>
    change (doublingStormState x₀ gradEst α ξ₀ ξ (m + 1) ω).2 (m + 1) = _
    dsimp only [doublingStormState]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]; simp only [Nat.not_succ_le_self, ↓reduceIte]

/-- Within-stage STORM gradient estimator update `v_{t+1}` away from stage resets. -/
theorem doublingStormV_succ_of_ne (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    {t : ℕ} (ht : t + 1 ≠ doublingStageStart (doublingStage (t + 1))) (ω : Ω) :
    doublingStormV x₀ gradEst α ξ₀ ξ (t + 1) ω =
      (1 - doublingStormBeta t) • doublingStormV x₀ gradEst α ξ₀ ξ t ω +
        doublingStormBeta t •
          gradEst (doublingStormX x₀ gradEst α ξ₀ ξ (t + 1) ω)
            (ξ (doublingStage t) (t - doublingStageStart (doublingStage t)) ω) +
        (1 - doublingStormBeta t) •
          (gradEst (doublingStormX x₀ gradEst α ξ₀ ξ (t + 1) ω)
              (ξ (doublingStage t) (t - doublingStageStart (doublingStage t)) ω) -
            gradEst (doublingStormX x₀ gradEst α ξ₀ ξ t ω)
              (ξ (doublingStage t) (t - doublingStageStart (doublingStage t)) ω)) := by
  change (doublingStormState x₀ gradEst α ξ₀ ξ (t + 1) ω).2 (t + 1) = _
  dsimp only [doublingStormState]
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]; simp only [Nat.not_succ_le_self, ↓reduceIte]
  rw [doublingStormX_succ_of_ne x₀ gradEst α ξ₀ ξ ht ω, doublingStormState_eta_eq]; rfl

private lemma sum_fin_cast_eq {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (g : Ξ → H) (ω : Ω) :
    (adaStormB₀ (doublingStageLen k₁) : ℝ)⁻¹ •
        ∑ i : Fin (adaStormB₀ (doublingStageLen k₁)), g (ξ₀ k₁ i ω) =
      (adaStormB₀ (doublingStageLen k₂) : ℝ)⁻¹ •
        ∑ i : Fin (adaStormB₀ (doublingStageLen k₂)), g (ξ₀ k₂ i ω) := by
  subst hk; rfl

private lemma doublingStormEta_eq_adaStormEta_of_eq (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    {k s : ℕ} (hs : s < doublingStageLen k) (ω : Ω)
    (hV : ∀ j ≤ s, doublingStormV x₀ gradEst α ξ₀ ξ (doublingStageStart k + j) ω =
      adaStormV x₀ gradEst (doublingStageLen k) α (ξ₀ k) (ξ k) j ω) :
    doublingStormEta x₀ gradEst α ξ₀ ξ (doublingStageStart k + s) ω =
      adaStormEta x₀ gradEst (doublingStageLen k) α (ξ₀ k) (ξ k) s ω := by
  rw [doublingStormEta_def, adaStormEta_def, Optimization.adaptiveClippedStep_def]
  have hk_st : doublingStage (doublingStageStart k + s) = k := doublingStage_start_add k hs
  have hIcc : Finset.Icc (doublingStageStart (doublingStage (doublingStageStart k + s)))
      (doublingStageStart k + s) =
      Finset.Ico (doublingStageStart k) (doublingStageStart k + (s + 1)) := by
    rw [hk_st]; ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum : ∑ i ∈ Finset.Icc (doublingStageStart (doublingStage (doublingStageStart k + s)))
      (doublingStageStart k + s), ‖doublingStormV x₀ gradEst α ξ₀ ξ i ω‖ ^ 2 =
      ∑ j ∈ Finset.range (s + 1),
        ‖adaStormV x₀ gradEst (doublingStageLen k) α (ξ₀ k) (ξ k) j ω‖ ^ 2 := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range,
      show doublingStageStart k + (s + 1) - doublingStageStart k = s + 1 by omega]
    exact Finset.sum_congr rfl fun j hj ↦ hV j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) ▸ rfl
  dsimp only
  rw [hsum, show doublingBudget (doublingStageStart k + s) = doublingStageLen k by
    rw [doublingBudget_def, doublingStageLen_def, hk_st]]

private lemma doublingStorm_stage_eq_adaStorm (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) :
    ∀ s : ℕ, ∀ j ≤ s, j < doublingStageLen k →
      doublingStormX x₀ gradEst α ξ₀ ξ (doublingStageStart k + j) ω =
          adaStormX x₀ gradEst (doublingStageLen k) α (ξ₀ k) (ξ k) j ω ∧
        doublingStormV x₀ gradEst α ξ₀ ξ (doublingStageStart k + j) ω =
          adaStormV x₀ gradEst (doublingStageLen k) α (ξ₀ k) (ξ k) j ω := by
  intro s; induction s with
  | zero =>
    intro j hj _; obtain rfl := Nat.eq_zero_of_le_zero hj
    have hk_st : doublingStage (doublingStageStart k + 0) = k :=
      doublingStage_start_add k (Nat.two_pow_pos k)
    have hrst : doublingStageStart k + 0 =
        doublingStageStart (doublingStage (doublingStageStart k + 0)) := by rw [hk_st, Nat.add_zero]
    refine ⟨by rw [doublingStormX_reset x₀ gradEst α ξ₀ ξ hrst ω, adaStormX_zero], ?_⟩
    rw [doublingStormV_reset x₀ gradEst α ξ₀ ξ hrst ω, adaStormV_zero]
    exact sum_fin_cast_eq hk_st ξ₀ (fun z ↦ gradEst x₀ z) ω
  | succ m ih =>
    intro j hj hj_lt; rcases Nat.le_or_eq_of_le_succ hj with hjm | rfl
    · exact ih j hjm hj_lt
    · have hm_lt : m < doublingStageLen k := Nat.lt_of_succ_lt hj_lt
      have ht_st : doublingStage (doublingStageStart k + m) = k := doublingStage_start_add k hm_lt
      have ht1_st : doublingStage (doublingStageStart k + m + 1) = k := by
        simpa [Nat.add_assoc] using doublingStage_start_add k hj_lt
      have ht1_ne : doublingStageStart k + m + 1 ≠
          doublingStageStart (doublingStage (doublingStageStart k + m + 1)) := by rw [ht1_st]; omega
      have hIH := ih m le_rfl hm_lt
      have hη_eq := doublingStormEta_eq_adaStormEta_of_eq x₀ gradEst α ξ₀ ξ hm_lt ω
        fun j hj ↦ (ih j hj (lt_of_le_of_lt hj hm_lt)).2
      have hX_succ : doublingStormX x₀ gradEst α ξ₀ ξ (doublingStageStart k + (m + 1)) ω =
          adaStormX x₀ gradEst (doublingStageLen k) α (ξ₀ k) (ξ k) (m + 1) ω := by
        rw [← Nat.add_assoc, doublingStormX_succ_of_ne x₀ gradEst α ξ₀ ξ ht1_ne ω,
          hIH.1, hIH.2, hη_eq, adaStormX_succ]
      refine ⟨hX_succ, ?_⟩
      rw [Nat.succ_eq_add_one, ← Nat.add_assoc,
        doublingStormV_succ_of_ne x₀ gradEst α ξ₀ ξ ht1_ne ω, ht_st,
        show doublingStageStart k + m - doublingStageStart k = m by omega,
        show doublingStormBeta (doublingStageStart k + m) = adaStormBeta (doublingStageLen k) by
          rw [doublingStormBeta_def, doublingBudget_def, doublingStageLen_def, ht_st],
        hIH.2, hIH.1, Nat.add_assoc (doublingStageStart k) m 1, hX_succ, adaStormV_succ]

/-- Exact stage-by-stage equivalence for iterates: inside stage `k`, `doublingStormX` coincides
with a fresh `2 ^ k`-horizon `adaStormX` run on `(ξ₀ k, ξ k)`. -/
theorem doublingStormX_stage_step_eq_adaStormX (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (k : ℕ) {s : ℕ} (hs : s < 2 ^ k) (ω : Ω) :
    doublingStormX x₀ gradEst α ξ₀ ξ (doublingStageStart k + s) ω =
      adaStormX x₀ gradEst (2 ^ k) α (ξ₀ k) (ξ k) s ω :=
  (doublingStorm_stage_eq_adaStorm x₀ gradEst α ξ₀ ξ k ω s s le_rfl hs).1

/-- Exact stage-by-stage equivalence for gradient estimators `v`. -/
theorem doublingStormV_stage_step_eq_adaStormV (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (k : ℕ) {s : ℕ} (hs : s < 2 ^ k) (ω : Ω) :
    doublingStormV x₀ gradEst α ξ₀ ξ (doublingStageStart k + s) ω =
      adaStormV x₀ gradEst (2 ^ k) α (ξ₀ k) (ξ k) s ω :=
  (doublingStorm_stage_eq_adaStorm x₀ gradEst α ξ₀ ξ k ω s s le_rfl hs).2

/-- Exact stage-by-stage equivalence for adaptive clipped learning rates `η`. -/
theorem doublingStormEta_stage_step_eq_adaStormEta (x₀ : H) (gradEst : H → Ξ → H) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (k : ℕ) {s : ℕ} (hs : s < 2 ^ k) (ω : Ω) :
    doublingStormEta x₀ gradEst α ξ₀ ξ (doublingStageStart k + s) ω =
      adaStormEta x₀ gradEst (2 ^ k) α (ξ₀ k) (ξ k) s ω :=
  doublingStormEta_eq_adaStormEta_of_eq x₀ gradEst α ξ₀ ξ hs ω fun j hj ↦
    (doublingStorm_stage_eq_adaStorm x₀ gradEst α ξ₀ ξ k ω s j hj (lt_of_le_of_lt hj hs)).2

/-- Global iterate index selected by randomized offset `τ` in `doublingLastCompleteStage T`. -/
def doublingStormOutputIdx (T : ℕ)
    (τ : Fin (doublingStageLen (doublingLastCompleteStage T))) : ℕ :=
  doublingStageStart (doublingLastCompleteStage T) + τ.1

/-- Definitional unfolding of `doublingStormOutputIdx`. -/
theorem doublingStormOutputIdx_def (T : ℕ)
    (τ : Fin (doublingStageLen (doublingLastCompleteStage T))) :
    doublingStormOutputIdx T τ = doublingStageStart (doublingLastCompleteStage T) + τ.1 := rfl

/-- When `1 ≤ T`, `doublingStormOutputIdx T τ < T`. -/
theorem doublingStormOutputIdx_lt {T : ℕ} (hT : 1 ≤ T)
    (τ : Fin (doublingStageLen (doublingLastCompleteStage T))) :
    doublingStormOutputIdx T τ < T :=
  lt_of_lt_of_le (Nat.add_lt_add_left τ.isLt _) (doublingLastCompleteStage_budget_bounds hT).1

end Trajectory

/-! ### 3. Main convergence guarantees -/

section ConvergenceRates

variable {H Ξ Ω : Type*} {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma rpow_neg_third_stageLen_le {T : ℕ} (hT : 1 ≤ T) :
    (doublingStageLen (doublingLastCompleteStage T) : ℝ) ^ (-1 / 3 : ℝ) ≤
      4 ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-1 / 3 : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hle : (T : ℝ) / 4 ≤ (doublingStageLen (doublingLastCompleteStage T) : ℝ) := by
    linarith [(doublingLastCompleteStage_budget_bounds hT).2]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (T : ℝ) / 4) hle
    (by norm_num : (-1 / 3 : ℝ) ≤ 0)).trans_eq ?_
  rw [Real.div_rpow hT_pos.le (by norm_num), show (4 : ℝ) ^ (-1 / 3 : ℝ) = ((4 : ℝ) ^ (1 / 3 : ℝ))⁻¹
      by rw [← Real.rpow_neg (by norm_num)]; congr 1; norm_num, div_inv_eq_mul, mul_comm]

omit [IsProbabilityMeasure P] in
private lemma stage_indepFun
    {ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ} {ξ : ℕ → ℕ → Ω → Ξ}
    (hIndep : iIndepFun
      (Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
        (fun q : ℕ × ℕ ↦ ξ q.1 q.2)) P)
    {N : Type*} {mN : MeasurableSpace N} {τ : Ω → N}
    (hτ_indep : IndepFun τ (fun ω i ↦
      Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
        (fun q : ℕ × ℕ ↦ ξ q.1 q.2) i ω) P) (k : ℕ) :
    iIndepFun (Sum.elim (ξ₀ k) (ξ k)) P ∧ IndepFun τ (fun ω i ↦ Sum.elim (ξ₀ k) (ξ k) i ω) P := by
  let g : Fin (adaStormB₀ (doublingStageLen k)) ⊕ ℕ →
      (Σ j, Fin (adaStormB₀ (doublingStageLen j))) ⊕ (ℕ × ℕ) :=
    Sum.elim (fun i ↦ Sum.inl ⟨k, i⟩) (fun t ↦ Sum.inr (k, t))
  have hg_inj : Function.Injective g := by
    rintro (i₁ | t₁) (i₂ | t₂) h <;> simp only [g, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, true_and,
      reduceCtorEq] at h <;> [subst h; subst h] <;> rfl
  have hcomp :
      (fun x ↦ Sum.elim (fun p : Σ j, Fin (adaStormB₀ (doublingStageLen j)) ↦ ξ₀ p.1 p.2)
        (fun q : ℕ × ℕ ↦ ξ q.1 q.2) (g x)) = Sum.elim (ξ₀ k) (ξ k) := by
    funext x; cases x <;> rfl
  have hcomp2 : (fun ω i ↦ Sum.elim (ξ₀ k) (ξ k) i ω) =
      (fun (f : ((Σ j, Fin (adaStormB₀ (doublingStageLen j))) ⊕ (ℕ × ℕ)) → Ξ) i ↦ f (g i)) ∘
        (fun ω i ↦ Sum.elim (fun p : Σ j, Fin (adaStormB₀ (doublingStageLen j)) ↦ ξ₀ p.1 p.2)
          (fun q : ℕ × ℕ ↦ ξ q.1 q.2) i ω) := by ext ω x; cases x <;> rfl
  have hi := hIndep.precomp hg_inj; rw [hcomp] at hi; refine ⟨hi, ?_⟩
  rw [hcomp2]
  exact hτ_indep.comp measurable_id (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (g i))

private lemma doublingStorm_output_grad_eq (prob : AdaStormProblem H Ξ μ) (T : ℕ) (α : ℝ)
    (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ) (ξ : ℕ → ℕ → Ω → Ξ)
    (τ : Ω → Fin (doublingStageLen (doublingLastCompleteStage T))) :
    (fun ω ↦ ‖prob.gradf
        (doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ (doublingStormOutputIdx T (τ ω)) ω)‖) =
      fun ω ↦ ‖prob.gradf (adaStormX prob.x₀ prob.gradEst
        (doublingStageLen (doublingLastCompleteStage T)) α
        (ξ₀ (doublingLastCompleteStage T)) (ξ (doublingLastCompleteStage T)) (τ ω) ω)‖ := by
  ext ω; rw [doublingStormOutputIdx_def]
  exact congrArg (fun x ↦ ‖prob.gradf x‖)
    (doublingStorm_stage_eq_adaStorm prob.x₀ prob.gradEst α ξ₀ ξ (doublingLastCompleteStage T) ω
      (τ ω).1 (τ ω).1 le_rfl (τ ω).isLt).1

/-- **Anytime doubling Ada-STORM convergence rate (explicit constant):** for `1 ≤ T`,
`0 < α < 1 / 3`, i.i.d. stage-indexed oracle draws `(ξ₀, ξ)`, and an independent uniform output
index `τ` in `K₀ = doublingLastCompleteStage T`,
`𝔼[‖∇f(x_{output})‖] ≤ 4^{1/3} · adaStormExplicitConst α Δf σ L · T^{-1/3}`. -/
theorem doublingStorm_rate_explicit (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ} {ξ : ℕ → ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ k i, Measurable (ξ₀ k i)) (hξ_meas : ∀ k t, Measurable (ξ k t))
    (hξ₀_map : ∀ k i, P.map (ξ₀ k i) = μ) (hξ_map : ∀ k t, P.map (ξ k t) = μ)
    (hIndep : iIndepFun
      (Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
        (fun q : ℕ × ℕ ↦ ξ q.1 q.2)) P)
    {τ : Ω → Fin (doublingStageLen (doublingLastCompleteStage T))} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ i : Fin (doublingStageLen (doublingLastCompleteStage T)),
      P {ω | τ ω = i} = ENNReal.ofReal (doublingStageLen (doublingLastCompleteStage T) : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω i ↦
      Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
        (fun q : ℕ × ℕ ↦ ξ q.1 q.2) i ω) P) :
    ∫ ω, ‖prob.gradf
        (doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ (doublingStormOutputIdx T (τ ω)) ω)‖ ∂P ≤
      4 ^ (1 / 3 : ℝ) * adaStormExplicitConst α prob.Δf prob.σ prob.L *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let K₀ := doublingLastCompleteStage T
  obtain ⟨hInd_K₀, hτ_K₀⟩ := stage_indepFun hIndep hτ_indep K₀
  rw [doublingStorm_output_grad_eq prob T α ξ₀ ξ τ]
  have hrate := adaStorm_rate_explicit prob (one_le_doublingStageLen K₀) hα0 hα1
    (hξ₀_meas K₀) (hξ_meas K₀) (hξ₀_map K₀) (hξ_map K₀) hInd_K₀ hτ_meas hτ_unif hτ_K₀
  have hC_nn := adaStormExplicitConst_nonneg hα0 hα1 prob.Δf_nonneg prob.hL_nonneg (σ := prob.σ)
  exact hrate.trans
    ((mul_le_mul_of_nonneg_left (rpow_neg_third_stageLen_le hT) hC_nn).trans_eq (by ring))

/-- **Anytime doubling Ada-STORM convergence rate (asymptotic constant form):** for every
`AdaStormProblem`, `1 ≤ T`, and `0 < α < 1 / 3`, the expected gradient norm at
`doublingStormOutputIdx T (τ ω)` is bounded by `4^{1/3} * adaStormAsympConst α *
(1 + Δf^{1/(2(1-α))} + σ^{1/(1-α)} + L^{1/(2α)}) * T^{-1/3}`. -/
theorem doublingStorm_rate (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Ξ} {ξ : ℕ → ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ k i, Measurable (ξ₀ k i)) (hξ_meas : ∀ k t, Measurable (ξ k t))
    (hξ₀_map : ∀ k i, P.map (ξ₀ k i) = μ) (hξ_map : ∀ k t, P.map (ξ k t) = μ)
    (hIndep : iIndepFun
      (Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
        (fun q : ℕ × ℕ ↦ ξ q.1 q.2)) P)
    {τ : Ω → Fin (doublingStageLen (doublingLastCompleteStage T))} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ i : Fin (doublingStageLen (doublingLastCompleteStage T)),
      P {ω | τ ω = i} = ENNReal.ofReal (doublingStageLen (doublingLastCompleteStage T) : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω i ↦
      Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
        (fun q : ℕ × ℕ ↦ ξ q.1 q.2) i ω) P) :
    ∫ ω, ‖prob.gradf
        (doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ (doublingStormOutputIdx T (τ ω)) ω)‖ ∂P ≤
      4 ^ (1 / 3 : ℝ) * adaStormAsympConst α *
        (1 + prob.Δf ^ (1 / (2 * (1 - α))) + prob.σ ^ (1 / (1 - α)) +
          prob.L ^ (1 / (2 * α))) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let K₀ := doublingLastCompleteStage T
  obtain ⟨hInd_K₀, hτ_K₀⟩ := stage_indepFun hIndep hτ_indep K₀
  rw [doublingStorm_output_grad_eq prob T α ξ₀ ξ τ]
  have hrate := adaStorm_rate prob (one_le_doublingStageLen K₀) hα0 hα1
    (hξ₀_meas K₀) (hξ_meas K₀) (hξ₀_map K₀) (hξ_map K₀) hInd_K₀ hτ_meas hτ_unif hτ_K₀
  have hC_nn : 0 ≤ adaStormAsympConst α *
      (1 + prob.Δf ^ (1 / (2 * (1 - α))) + prob.σ ^ (1 / (1 - α)) +
        prob.L ^ (1 / (2 * α))) :=
    mul_nonneg (adaStormAsympConst_nonneg hα0 hα1)
      (by linarith [Real.rpow_nonneg prob.Δf_nonneg (1 / (2 * (1 - α))),
        Real.rpow_nonneg prob.hσ_nonneg (1 / (1 - α)),
        Real.rpow_nonneg prob.hL_nonneg (1 / (2 * α))])
  exact hrate.trans
    ((mul_le_mul_of_nonneg_left (rpow_neg_third_stageLen_le hT) hC_nn).trans_eq (by ring))

end ConvergenceRates

/-! ### 4. Errata counterexamples -/

section Errata

/-- **Indexing discrepancy at `T = 1`:** `Nat.log 2 1 = 0`, whereas `T = 1` already completes
the initial stage (`1 ≤ doublingNumStages 1`, matching `∑ j < K, 2^j + 1 = 2^K`). -/
theorem doubling_log2_T_eq_zero_at_one :
    Nat.log 2 1 = 0 ∧ 1 ≤ doublingNumStages 1 ∧
      doublingStageStart (doublingLastCompleteStage 1) +
        doublingStageLen (doublingLastCompleteStage 1) ≤ 1 ∧
      (∀ K : ℕ, ∑ j ∈ Finset.range K, doublingStageLen j < 2 ^ K) := by
  have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range K, doublingStageLen j + 1 = 2 ^ K := fun K ↦ by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, doublingStageLen_def, Nat.pow_succ, Nat.mul_two]; omega
  exact ⟨Nat.log_one_right 2, one_le_doublingNumStages le_rfl,
    (doublingLastCompleteStage_budget_bounds le_rfl).1, fun K ↦ by have := hgeom K; omega⟩

private noncomputable def warmStartCounterexampleProblem :
    AdaStormProblem ℝ Bool witnessCoinMeasure where
  f x := x ^ 2 / 2; gradf x := x; gradEst x b := x + if b then 1 else -1
  x₀ := 0; L := 1; σ := 1; fStar := 0; Δf := 0
  hL_nonneg := zero_le_one; hσ_nonneg := zero_le_one
  hFDeriv x := by
    refine (((((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := x)).pow 2).mul_const
      (2⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        change t ^ 2 / 2 = t ^ 2 * 2⁻¹; rw [div_eq_mul_inv])).congr_fderiv ?_
    ext; simp [innerSL_apply_apply]
  hEst_cont _ := continuous_id.add continuous_const
  hEst_meas _ := Measurable.stronglyMeasurable (measurable_of_countable _)
  hEst_L2 x := MemLp.of_bound
    (Measurable.stronglyMeasurable (measurable_of_countable _)).aestronglyMeasurable
    (‖x‖ + 1) (Eventually.of_forall fun b ↦ by
      cases b <;> [simpa using norm_add_le x (-1); simpa using norm_add_le x 1])
  hUnbiased x := by rw [integral_witnessCoinMeasure_vec, smul_eq_mul]; norm_num; ring
  hSmooth x y := by
    have heq : ∀ b : Bool, ‖(x + if b then (1 : ℝ) else -1) - (y + if b then 1 else -1)‖ ^ 2 =
        ‖x - y‖ ^ 2 := fun b ↦ by cases b <;> ring_nf
    simp_rw [heq, integral_const, probReal_univ, one_smul, one_pow, one_mul, le_rfl]
  hVar x := by
    have heq : ∀ b : Bool, ‖(x + if b then (1 : ℝ) else -1) - x‖ ^ 2 = 1 := fun b ↦ by
      cases b <;> norm_num
    simp_rw [heq, integral_const, probReal_univ, one_smul, one_pow, le_rfl]
  hf_lower y := by positivity
  hInit_gap := by norm_num

private lemma inv_smul_sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, f i = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by subst hn; simp

/-- **Warm-start vs. reset counterexample for doubling Ada-STORM:** on `ℝ` with `f(x) = x^2 / 2`,
`x₀ = 0`, `f_* = 0`, `Δf = 0`, `L = 1`, and fair-coin oracle `x ± 1` (`σ = 1`), warm-starting the
second stage from the first stage's terminal iterate `x₁ = x₀ - η₀ • v₀` yields
`f(x₁ ω) = 1 / 2 > Δf` for every outcome (`P {ω | Δf < f(x₁ ω)} = 1`), whereas resetting to `x₀`
at `doublingStageStart 1` preserves `f(x) - f_* ≤ Δf`. -/
theorem doubling_warmStart_suboptimality_counterexample
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Bool)
    (ξ : ℕ → ℕ → Ω → Bool) :
    ∃ prob : AdaStormProblem ℝ Bool witnessCoinMeasure,
      prob.f = (fun x : ℝ ↦ x ^ 2 / 2) ∧ prob.x₀ = 0 ∧ prob.fStar = 0 ∧
        prob.Δf = 0 ∧ prob.L = 1 ∧ prob.σ = 1 ∧
        prob.gradEst = (fun (x : ℝ) (b : Bool) ↦ x + if b then 1 else -1) ∧
        let x₁ : Ω → ℝ := fun ω ↦
          doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ 0 ω -
            doublingStormEta prob.x₀ prob.gradEst α ξ₀ ξ 0 ω •
              doublingStormV prob.x₀ prob.gradEst α ξ₀ ξ 0 ω
        (∀ ω, x₁ ω = adaStormX prob.x₀ prob.gradEst 1 α (ξ₀ 0) (ξ 0) 1 ω) ∧
        (∀ ω, prob.f (x₁ ω) = 1 / 2) ∧ P {ω | prob.Δf < prob.f (x₁ ω)} = 1 ∧
        (∀ ω, prob.f (doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ (doublingStageStart 1) ω) -
          prob.fStar ≤ prob.Δf) := by
  let prob := warmStartCounterexampleProblem
  have hB1 : adaStormB₀ (doublingStageLen 0) = 1 := by
    change Nat.ceil (((2 ^ 0 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = 1; norm_num
  have hM1 : adaStormM 1 = 1 := by rw [adaStormM_def, Nat.cast_one, Real.one_rpow]
  have hx1_eq : ∀ ω, doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ 0 ω -
      doublingStormEta prob.x₀ prob.gradEst α ξ₀ ξ 0 ω •
        doublingStormV prob.x₀ prob.gradEst α ξ₀ ξ 0 ω =
      -(if ξ₀ 0 ⟨0, hB1 ▸ Nat.zero_lt_one⟩ ω then (1 : ℝ) else -1) := fun ω ↦ by
    have hv : doublingStormV prob.x₀ prob.gradEst α ξ₀ ξ 0 ω =
        if ξ₀ 0 ⟨0, hB1 ▸ Nat.zero_lt_one⟩ ω then 1 else -1 := by
      change (adaStormB₀ (doublingStageLen 0) : ℝ)⁻¹ •
          ∑ i : Fin (adaStormB₀ (doublingStageLen 0)),
            ((0 : ℝ) + if ξ₀ 0 i ω then (1 : ℝ) else -1) = _
      simpa only [zero_add] using inv_smul_sum_fin_one hB1
        (fun i ↦ if ξ₀ 0 i ω then (1 : ℝ) else -1)
    have hη : doublingStormEta prob.x₀ prob.gradEst α ξ₀ ξ 0 ω = 1 := by
      rw [doublingStormEta_def]; dsimp only
      rw [show Finset.Icc (doublingStageStart (doublingStage 0)) 0 = {0} from by
          rw [doublingStage_zero, doublingStageStart_zero]; rfl,
        Finset.sum_singleton, hv, show adaStormM (doublingBudget 0) = 1 from hM1,
        show ‖if ξ₀ 0 ⟨0, hB1 ▸ Nat.zero_lt_one⟩ ω then (1 : ℝ) else -1‖ ^ 2 = 1 from by
          cases ξ₀ 0 ⟨0, hB1 ▸ Nat.zero_lt_one⟩ ω <;> norm_num]
      simp only [le_rfl, ↓reduceIte, inv_one]
    rw [doublingStormX_zero, hv, hη, one_smul]; change 0 - _ = _; rw [zero_sub]
  have hf_eq : ∀ ω, prob.f (doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ 0 ω -
      doublingStormEta prob.x₀ prob.gradEst α ξ₀ ξ 0 ω •
        doublingStormV prob.x₀ prob.gradEst α ξ₀ ξ 0 ω) = 1 / 2 := fun ω ↦ by
    rw [hx1_eq ω]
    change (-(if ξ₀ 0 ⟨0, hB1 ▸ Nat.zero_lt_one⟩ ω then (1 : ℝ) else -1)) ^ 2 / 2 = 1 / 2
    cases ξ₀ 0 ⟨0, hB1 ▸ Nat.zero_lt_one⟩ ω <;> norm_num
  refine ⟨prob, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hf_eq, ?_, ?_⟩
  · intro ω; dsimp only
    change _ = adaStormX prob.x₀ prob.gradEst (doublingStageLen 0) α (ξ₀ 0) (ξ 0) 1 ω
    rw [adaStormX_succ, adaStormX_zero, doublingStormX_zero]
    have hv := (doublingStorm_stage_eq_adaStorm prob.x₀ prob.gradEst α ξ₀ ξ 0 ω 0 0 le_rfl
      Nat.zero_lt_one).2
    have hη := doublingStormEta_eq_adaStormEta_of_eq prob.x₀ prob.gradEst α ξ₀ ξ (k := 0) (s := 0)
      Nat.zero_lt_one ω fun _ hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; exact hv
    rw [doublingStageStart_zero, Nat.zero_add] at hv hη; rw [hv, hη]
  · have huniv : {ω : Ω | prob.Δf < prob.f (doublingStormX prob.x₀ prob.gradEst α ξ₀ ξ 0 ω -
        doublingStormEta prob.x₀ prob.gradEst α ξ₀ ξ 0 ω •
          doublingStormV prob.x₀ prob.gradEst α ξ₀ ξ 0 ω)} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun ω ↦ by
        change prob.Δf < _; rw [hf_eq ω]; change (0 : ℝ) < 1 / 2; norm_num
    rw [huniv, measure_univ]
  · intro ω
    have hrst : doublingStageStart 1 =
        doublingStageStart (doublingStage (doublingStageStart 1)) := by
      have hs := doublingStage_start_add 1 (s := 0) (by norm_num)
      rw [Nat.add_zero] at hs; rw [hs]
    rw [doublingStormX_reset prob.x₀ prob.gradEst α ξ₀ ξ hrst ω]; exact prob.hInit_gap

end Errata

/-! ### 5. Nontrivial 2D Euclidean non-convex doubling Ada-STORM witness -/

section NonVacuityWitness

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:** for every horizon `T ≥ 1`, there
exists a product probability space `(Ω, P)`, i.i.d. fair-coin oracle draws `(ξ₀, ξ)`, and an
independent uniform stopping index `τ` inside `doublingLastCompleteStage T` satisfying every
hypothesis and conclusion of `doublingStorm_rate_explicit` for `witness2DProblem`. -/
theorem exists_euclidean_fin2_nonconvex_doublingStorm_witness (T : ℕ) (hT : 1 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Bool) (ξ : ℕ → ℕ → Ω → Bool)
      (τ : Ω → Fin (doublingStageLen (doublingLastCompleteStage T))),
      ¬ ConvexOn ℝ Set.univ witness2DProblem.f ∧ witness2DProblem.gradf witness2DProblem.x₀ ≠ 0 ∧
        (∀ k i, Measurable (ξ₀ k i)) ∧ (∀ k t, Measurable (ξ k t)) ∧
        (∀ k i, P.map (ξ₀ k i) = witnessCoinMeasure) ∧
        (∀ k t, P.map (ξ k t) = witnessCoinMeasure) ∧
        iIndepFun
          (Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
            (fun q : ℕ × ℕ ↦ ξ q.1 q.2)) P ∧
        Measurable τ ∧
        (∀ i : Fin (doublingStageLen (doublingLastCompleteStage T)),
          P {ω | τ ω = i} =
            ENNReal.ofReal (doublingStageLen (doublingLastCompleteStage T) : ℝ)⁻¹) ∧
        IndepFun τ (fun ω i ↦
          Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
            (fun q : ℕ × ℕ ↦ ξ q.1 q.2) i ω) P ∧
        (∀ ω, doublingStormOutputIdx T (τ ω) < T) ∧
        ∫ ω, ‖witness2DProblem.gradf
            (doublingStormX witness2DProblem.x₀ witness2DProblem.gradEst (1 / 4 : ℝ) ξ₀ ξ
              (doublingStormOutputIdx T (τ ω)) ω)‖ ∂P ≤
          4 ^ (1 / 3 : ℝ) * adaStormExplicitConst (1 / 4 : ℝ) witness2DProblem.Δf
            witness2DProblem.σ witness2DProblem.L * (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let Idx := (Σ k, Fin (adaStormB₀ (doublingStageLen k))) ⊕ (ℕ × ℕ)
  let K₀ := doublingLastCompleteStage T; let T₀ := doublingStageLen K₀
  have hT₀ : 1 ≤ T₀ := one_le_doublingStageLen K₀
  let Pπ : Measure (Idx → Bool) := Measure.infinitePi fun _ ↦ witnessCoinMeasure
  let Ω := (Idx → Bool) × Fin T₀
  let P : Measure Ω := Pπ.prod (ProbabilityTheory.uniformFinMeasure T₀ hT₀)
  let ξ₀ : ∀ k, Fin (adaStormB₀ (doublingStageLen k)) → Ω → Bool := fun k i ω ↦ ω.1 (Sum.inl ⟨k, i⟩)
  let ξ : ℕ → ℕ → Ω → Bool := fun k t ω ↦ ω.1 (Sum.inr (k, t))
  let τ : Ω → Fin T₀ := Prod.snd
  obtain ⟨_, _, _, _, _, _, _, hnc, hgrad0, _⟩ :=
    exists_euclidean_fin2_nonconvex_adaStorm_witness 1 le_rfl
  have hξ₀_meas : ∀ k i, Measurable (ξ₀ k i) := fun k i ↦
    (measurable_pi_apply (Sum.inl ⟨k, i⟩ : Idx)).comp measurable_fst
  have hξ_meas : ∀ k t, Measurable (ξ k t) := fun k t ↦
    (measurable_pi_apply (Sum.inr (k, t) : Idx)).comp measurable_fst
  have hfst : P.map Prod.fst = Pπ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_k : ∀ idx : Idx, P.map (fun ω : Ω ↦ ω.1 idx) = witnessCoinMeasure := fun idx ↦ by
    rw [show (fun ω : Ω ↦ ω.1 idx) = (fun x ↦ x idx) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply idx) measurable_fst, hfst]
    dsimp only [Pπ]; rw [Measure.infinitePi_map_eval]
  let fDraw : Idx → Ω → Bool :=
    Sum.elim (fun p : Σ k, Fin (adaStormB₀ (doublingStageLen k)) ↦ ξ₀ p.1 p.2)
      (fun q : ℕ × ℕ ↦ ξ q.1 q.2)
  have hIndep : iIndepFun fDraw P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hi := (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Idx ↦ witnessCoinMeasure)).measure_inter_preimage_eq_mul S hsets
    have hpre : ∀ idx : Idx,
        fDraw idx ⁻¹' sets idx = Prod.fst ⁻¹' ((fun x : Idx → Bool ↦ x idx) ⁻¹' sets idx) :=
      fun idx ↦ by ext ω; cases idx <;> rfl
    have hinter : (⋂ i ∈ S, fDraw i ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : Idx → Bool ↦ x i) ⁻¹' sets i) := by ext ω; simp [hpre]
    have hmS : MeasurableSet (⋂ i ∈ S, (fun x : Idx → Bool ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
    rw [hinter, ← Measure.map_apply measurable_fst hmS, hfst, hi]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hpre i, ← Measure.map_apply measurable_fst ((measurable_pi_apply i) (hsets i hi)), hfst]
  have hτ_unif : ∀ i : Fin T₀, P {ω | τ ω = i} = ENNReal.ofReal (T₀ : ℝ)⁻¹ := fun i ↦ by
    rw [show {ω : Ω | τ ω = i} = Set.univ ×ˢ ({i} : Set (Fin T₀)) from by rw [Set.univ_prod]; rfl,
      Measure.prod_prod, measure_univ, one_mul, ProbabilityTheory.uniformFinMeasure_apply_singleton,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hT₀), ENNReal.ofReal_natCast]
  have hτ_indep : IndepFun τ (fun ω i ↦ fDraw i ω) P := by
    rw [show (fun (ω : Ω) (i : Idx) ↦ fDraw i ω) = fun ω ↦ ω.1 from by
      ext ω i; cases i <;> rfl]
    exact (ProbabilityTheory.indepFun_prod measurable_id measurable_id).symm
  exact ⟨Ω, inferInstance, P, inferInstance, ξ₀, ξ, τ, hnc, hgrad0, hξ₀_meas, hξ_meas,
    (fun k i ↦ hmap_k (Sum.inl ⟨k, i⟩)), (fun k t ↦ hmap_k (Sum.inr (k, t))), hIndep,
    measurable_snd, hτ_unif, hτ_indep, (fun ω ↦ doublingStormOutputIdx_lt hT (τ ω)),
    doublingStorm_rate_explicit witness2DProblem hT (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 3) hξ₀_meas hξ_meas
      (fun k i ↦ hmap_k (Sum.inl ⟨k, i⟩)) (fun k t ↦ hmap_k (Sum.inr (k, t)))
      hIndep measurable_snd hτ_unif hτ_indep⟩

end NonVacuityWitness

end Papers.arxiv_2406_01959

end
