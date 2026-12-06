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

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# SAG-STORM Algorithm Definition, Filtration, and Measurability

Lean 4 formalization under standard Lean axioms of Algorithm 3 (`alg:fs`, SAG-STORM) and its
finite-prefix filtration and conditional-expectation calculus from Section 5 and Appendix D of
Wei Jiang, Sifan Yang, Yibo Wang, and Lijun Zhang, *Adaptive Variance Reduction for Stochastic
Optimization under Weaker Assumptions* (`arXiv:2406.01959v1`).

## Main declarations

* `SagStormState`, `sagStormInit`, `sagStormStep`, `sagStormState`, `sagStormX`, `sagStormV`,
  `sagStormG`, `sagStormEta`, `sagStormZ`: SAG-STORM state, trajectory, memory table, and stepsize.
* `sagFiltration`, `sagIntegrable_of_agree_lt`, `sagCondExp_prodMk_prefix_eq_avg`,
  `sagIntegral_ind_ne_mul_of_indep`: canonical filtration and finite-prefix conditional expectation.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 1. Algorithm 3 (SAG-STORM) state, recursion, and basic API -/

section AlgorithmDefs

/-- State tuple `(x_t, x_{t+1}, v_t, g_{t+1}, ∑_{k=0}^t ‖v_k‖ ^ 2)` of SAG-STORM at step `t`. -/
structure SagStormState (n : ℕ) (H : Type*) where
  /-- Current iterate `x_t`. -/ currX : H
  /-- Next iterate `x_{t+1}`. -/ nextX : H
  /-- Variance-reduced gradient estimator `v_t`. -/ est : H
  /-- Gradient memory table `g_{t+1}` after step `t`. -/ mem : Fin n → H
  /-- Cumulative squared estimator norm `∑_{k=0}^t ‖v_k‖ ^ 2`. -/ sumEstSq : ℝ

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Initial SAG-STORM state at `t = 0` using `∇F(x₀)` and component memory `i ↦ gradf i x₀`. -/
noncomputable def sagStormInit (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) : SagStormState n H :=
  let v₀ := TauCeti.finiteSumGrad gradf x₀; let s₀ := ‖v₀‖ ^ 2
  let η₀ := (Real.sqrt (n : ℝ)) ^ (-(1 - α)) * s₀ ^ (-α)
  { currX := x₀, nextX := x₀ - η₀ • v₀, est := v₀, mem := fun i ↦ gradf i x₀, sumEstSq := s₀ }
/-- Definitional expansion of `sagStormInit`. -/
theorem sagStormInit_def (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) : sagStormInit gradf α x₀ =
    let v₀ := TauCeti.finiteSumGrad gradf x₀; let s₀ := ‖v₀‖ ^ 2
    let η₀ := (Real.sqrt (n : ℝ)) ^ (-(1 - α)) * s₀ ^ (-α)
    { currX := x₀, nextX := x₀ - η₀ • v₀, est := v₀, mem := fun i ↦ gradf i x₀, sumEstSq := s₀ } :=
  rfl

/-- Single SAG-STORM transition from step `t` to `t + 1` upon sampling `j : Fin n`. -/
noncomputable def sagStormStep (gradf : Fin n → H → H) (α : ℝ) (st : SagStormState n H)
    (j : Fin n) : SagStormState n H :=
  let β := (n : ℝ)⁻¹
  let vNext := (1 - β) • st.est + gradf j st.nextX -
    (1 - β) • gradf j st.currX - β • (st.mem j - (n : ℝ)⁻¹ • ∑ i : Fin n, st.mem i)
  let sNext := st.sumEstSq + ‖vNext‖ ^ 2
  let ηNext := (Real.sqrt (n : ℝ)) ^ (-(1 - α)) * sNext ^ (-α)
  { currX := st.nextX, nextX := st.nextX - ηNext • vNext, est := vNext,
    mem := fun i ↦ if i = j then gradf j st.nextX else st.mem i, sumEstSq := sNext }
/-- Definitional expansion of `sagStormStep`. -/
theorem sagStormStep_def (gradf : Fin n → H → H) (α : ℝ) (st : SagStormState n H) (j : Fin n) :
    sagStormStep gradf α st j =
      let β := (n : ℝ)⁻¹
      let vNext := (1 - β) • st.est + gradf j st.nextX - (1 - β) • gradf j st.currX -
        β • (st.mem j - (n : ℝ)⁻¹ • ∑ i : Fin n, st.mem i)
      let sNext := st.sumEstSq + ‖vNext‖ ^ 2
      let ηNext := (Real.sqrt (n : ℝ)) ^ (-(1 - α)) * sNext ^ (-α)
      { currX := st.nextX, nextX := st.nextX - ηNext • vNext, est := vNext,
        mem := fun i ↦ if i = j then gradf j st.nextX else st.mem i, sumEstSq := sNext } := rfl

section WithSeq
variable (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) (seq : ℕ → Fin n)
/-- Deterministic SAG-STORM state trajectory driven by sample sequence `seq : ℕ → Fin n`. -/
noncomputable def sagStormState : ℕ → SagStormState n H
  | 0 => sagStormInit gradf α x₀
  | t + 1 => sagStormStep gradf α (sagStormState t) (seq t)
/-- Initial SAG-STORM state at `t = 0`. -/
@[simp, grind =] theorem sagStormState_zero :
    sagStormState gradf α x₀ seq 0 = sagStormInit gradf α x₀ := rfl
/-- Recursive step of `sagStormState` at `t + 1`. -/
@[simp, grind =] theorem sagStormState_succ (t : ℕ) : sagStormState gradf α x₀ seq (t + 1) =
    sagStormStep gradf α (sagStormState gradf α x₀ seq t) (seq t) := rfl
/-- SAG-STORM iterate `x_t`. -/
noncomputable def sagStormX (t : ℕ) : H := (sagStormState gradf α x₀ seq t).currX
/-- Definitional formula for `sagStormX`. -/
theorem sagStormX_def (t : ℕ) :
    sagStormX gradf α x₀ seq t = (sagStormState gradf α x₀ seq t).currX := rfl
/-- Initial iterate `sagStormX ... 0 = x₀`. -/
@[simp, grind =] theorem sagStormX_zero : sagStormX gradf α x₀ seq 0 = x₀ := rfl
/-- SAG-STORM variance-reduced gradient estimator `v_t`. -/
noncomputable def sagStormV (t : ℕ) : H := (sagStormState gradf α x₀ seq t).est
/-- Definitional formula for `sagStormV`. -/
theorem sagStormV_def (t : ℕ) :
    sagStormV gradf α x₀ seq t = (sagStormState gradf α x₀ seq t).est := rfl
/-- Initial estimator `sagStormV ... 0 = ∇F(x₀)`. -/
@[simp, grind =] theorem sagStormV_zero :
    sagStormV gradf α x₀ seq 0 = TauCeti.finiteSumGrad gradf x₀ := rfl
/-- SAG-STORM stored gradient memory table `g_t : Fin n → H` (`g_0 = g_1 = gradf · x₀`). -/
noncomputable def sagStormG : ℕ → Fin n → H
  | 0 => fun i ↦ gradf i x₀
  | t + 1 => (sagStormState gradf α x₀ seq t).mem
/-- Initial memory table `sagStormG ... 0 i = gradf i x₀`. -/
@[simp, grind =] theorem sagStormG_zero : sagStormG gradf α x₀ seq 0 = fun i ↦ gradf i x₀ := rfl
/-- Full-batch memory table `sagStormG ... 1 i = gradf i x₀`. -/
@[simp, grind =] theorem sagStormG_one : sagStormG gradf α x₀ seq 1 = fun i ↦ gradf i x₀ := rfl
/-- SAG-STORM adaptive step size `η_t = n^{-(1-α)/2} (∑_{k=0}^t ‖v_k‖ ^ 2)^{-α}`. -/
noncomputable def sagStormEta (t : ℕ) : ℝ :=
  Optimization.adaptivePowerStep (Real.sqrt (n : ℝ)) α (fun k ↦ ‖sagStormV gradf α x₀ seq k‖ ^ 2) t
/-- Definitional formula for `sagStormEta`. -/
theorem sagStormEta_def (t : ℕ) : sagStormEta gradf α x₀ seq t = Optimization.adaptivePowerStep
    (Real.sqrt (n : ℝ)) α (fun k ↦ ‖sagStormV gradf α x₀ seq k‖ ^ 2) t := rfl
/-- Auxiliary SAG estimator `z_t`: `z_{t+1} = gradf (seq t) x_{t+1} - g_{t+1}(seq t) + avg g`. -/
noncomputable def sagStormZ : ℕ → H
  | 0 => TauCeti.finiteSumGrad gradf x₀
  | t + 1 => let g := sagStormG gradf α x₀ seq (t + 1)
    gradf (seq t) (sagStormX gradf α x₀ seq (t + 1)) - g (seq t) + (n : ℝ)⁻¹ • ∑ i : Fin n, g i
/-- Initial auxiliary estimator `sagStormZ ... 0 = ∇F(x₀)`. -/
@[simp, grind =] theorem sagStormZ_zero :
    sagStormZ gradf α x₀ seq 0 = TauCeti.finiteSumGrad gradf x₀ := rfl
/-- Auxiliary estimator recurrence at `t + 1`. -/
@[simp, grind =] theorem sagStormZ_succ (t : ℕ) : sagStormZ gradf α x₀ seq (t + 1) =
    gradf (seq t) (sagStormX gradf α x₀ seq (t + 1)) - sagStormG gradf α x₀ seq (t + 1) (seq t) +
      (n : ℝ)⁻¹ • ∑ i : Fin n, sagStormG gradf α x₀ seq (t + 1) i := rfl
/-- `sumEstSq` at step `t` equals `∑ k < t + 1, ‖v_k‖ ^ 2`. -/
theorem sagStormState_sumEstSq_eq (t : ℕ) : (sagStormState gradf α x₀ seq t).sumEstSq =
    ∑ k ∈ Finset.range (t + 1), ‖sagStormV gradf α x₀ seq k‖ ^ 2 := by
  induction t with | zero => simp [sagStormState, sagStormInit, sagStormV] | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]; rfl
/-- `nextX` at step `t` equals `sagStormX ... (t + 1)`. -/
@[simp, grind =] theorem sagStormState_nextX_eq (t : ℕ) :
    (sagStormState gradf α x₀ seq t).nextX = sagStormX gradf α x₀ seq (t + 1) := rfl
/-- Step-size formula at `t`: `(n^{1/2})^{-(1-α)} * sumEstSq ^ (-α) = sagStormEta ... t`. -/
theorem sagStormEta_eq_state (t : ℕ) : (Real.sqrt (n : ℝ)) ^ (-(1 - α)) *
    (sagStormState gradf α x₀ seq t).sumEstSq ^ (-α) = sagStormEta gradf α x₀ seq t := by
  rw [sagStormState_sumEstSq_eq, sagStormEta_def, Optimization.adaptivePowerStep_def]
/-- Iterate update recurrence `x_{t+1} = x_t - η_t • v_t`. -/
@[simp, grind =] theorem sagStormX_succ (t : ℕ) : sagStormX gradf α x₀ seq (t + 1) =
    sagStormX gradf α x₀ seq t - sagStormEta gradf α x₀ seq t • sagStormV gradf α x₀ seq t := by
  cases t with
  | zero => rw [sagStormX_def, sagStormState_succ, sagStormStep_def, sagStormState_zero,
      sagStormInit_def, sagStormX_zero, sagStormV_zero]; dsimp only
            rw [← sagStormEta_eq_state gradf α x₀ seq 0]; rfl
  | succ t => rw [sagStormX_def, sagStormState_succ, sagStormStep_def]; dsimp only
              rw [sagStormX_def, sagStormV_def, sagStormEta_def, Optimization.adaptivePowerStep_def,
                ← sagStormState_sumEstSq_eq gradf α x₀ seq (t + 1)]; rfl
/-- Estimator update recurrence for `v_{t+1}`. -/
theorem sagStormV_succ (t : ℕ) : sagStormV gradf α x₀ seq (t + 1) =
    (1 - (n : ℝ)⁻¹) • sagStormV gradf α x₀ seq t +
      gradf (seq t) (sagStormX gradf α x₀ seq (t + 1)) -
      (1 - (n : ℝ)⁻¹) • gradf (seq t) (sagStormX gradf α x₀ seq t) - (n : ℝ)⁻¹ •
      (sagStormG gradf α x₀ seq (t + 1) (seq t) -
        (n : ℝ)⁻¹ • ∑ i : Fin n, sagStormG gradf α x₀ seq (t + 1) i) := rfl
/-- Rewritten estimator update in terms of `z_{t+1}` and the STORM difference correction. -/
theorem sagStormV_succ_eq_z (t : ℕ) : sagStormV gradf α x₀ seq (t + 1) =
    (1 - (n : ℝ)⁻¹) • sagStormV gradf α x₀ seq t + (n : ℝ)⁻¹ • sagStormZ gradf α x₀ seq (t + 1) +
      (1 - (n : ℝ)⁻¹) • (gradf (seq t) (sagStormX gradf α x₀ seq (t + 1)) -
        gradf (seq t) (sagStormX gradf α x₀ seq t)) := by
  rw [sagStormV_succ, sagStormZ_succ]; module
/-- Memory table update recurrence at `t + 2`. -/
@[simp, grind =] theorem sagStormG_succ_succ (t : ℕ) (i : Fin n) :
    sagStormG gradf α x₀ seq (t + 2) i = if i = seq t then
      gradf (seq t) (sagStormX gradf α x₀ seq (t + 1)) else
      sagStormG gradf α x₀ seq (t + 1) i := rfl
/-- Nonnegativity of `sagStormEta`. -/
theorem sagStormEta_nonneg (t : ℕ) : 0 ≤ sagStormEta gradf α x₀ seq t :=
  Optimization.adaptivePowerStep_nonneg (Real.sqrt_nonneg _) α (fun _ ↦ sq_nonneg _) t
end WithSeq

/-- Antitonicity of `sagStormEta` in `t` whenever `0 ≤ α` and `∇F(x₀) ≠ 0`. -/
theorem sagStormEta_antitone {α : ℝ} (hα : 0 ≤ α) (gradf : Fin n → H → H) {x₀ : H}
    (hx₀ : TauCeti.finiteSumGrad gradf x₀ ≠ 0) (seq : ℕ → Fin n) :
    Antitone (sagStormEta gradf α x₀ seq) := by
  refine Optimization.adaptivePowerStep_antitone (Real.sqrt_nonneg _) hα ?_ (fun _ ↦ sq_nonneg _)
  rw [sagStormV_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hx₀)

/-- State `sagStormState ... t` depends only on `(seq 0, ..., seq (t - 1))`. -/
theorem sagStormState_eq_of_lt (gradf : Fin n → H → H) (α : ℝ) (x₀ : H)
    {seq₁ seq₂ : ℕ → Fin n} {t : ℕ} (hseq : ∀ k < t, seq₁ k = seq₂ k) :
    sagStormState gradf α x₀ seq₁ t = sagStormState gradf α x₀ seq₂ t := by
  induction t with | zero => rfl | succ t ih => rw [sagStormState_succ, sagStormState_succ,
    ih (fun k hk ↦ hseq k (Nat.lt_succ_of_lt hk)), hseq t (Nat.lt_succ_self t)]

/-- When `∇F(x₀) = 0`, SAG-STORM stays identically at `x₀` with `v_t = 0` and `η_t = 0`. -/
theorem sagStorm_eq_of_grad_zero {α : ℝ} (hα : 0 < α) (gradf : Fin n → H → H) {x₀ : H}
    (hx₀ : TauCeti.finiteSumGrad gradf x₀ = 0) (seq : ℕ → Fin n) (t : ℕ) :
    sagStormV gradf α x₀ seq t = 0 ∧ sagStormEta gradf α x₀ seq t = 0 ∧
      sagStormX gradf α x₀ seq t = x₀ ∧ sagStormX gradf α x₀ seq (t + 1) = x₀ ∧
      sagStormG gradf α x₀ seq (t + 1) = (fun i ↦ gradf i x₀) := by
  have hz_e k (hk : ∀ m ≤ k, sagStormV gradf α x₀ seq m = 0) : sagStormEta gradf α x₀ seq k = 0 :=
    by rw [sagStormEta_def, Optimization.adaptivePowerStep_def, Finset.sum_eq_zero (fun i hi ↦ by
      rw [hk i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), norm_zero, zero_pow (by norm_num)]),
      Real.zero_rpow (neg_ne_zero.mpr hα.ne'), mul_zero]
  have hV_all k : sagStormV gradf α x₀ seq k = 0 ∧ sagStormX gradf α x₀ seq k = x₀ ∧
      sagStormX gradf α x₀ seq (k + 1) = x₀ ∧ sagStormG gradf α x₀ seq (k + 1) =
        fun i ↦ gradf i x₀ := by
    induction k using Nat.strong_induction_on with | ind k ih => cases k with
      | zero => have hv0 : sagStormV gradf α x₀ seq 0 = 0 := by simp [hx₀]
                exact ⟨hv0, rfl, by rw [sagStormX_succ, sagStormX_zero, hz_e 0 fun _ hm ↦
                  (Nat.le_zero.mp hm) ▸ hv0, zero_smul, sub_zero], rfl⟩
      | succ k =>
        have ihk := ih k (Nat.lt_succ_self k)
        have hvk1 : sagStormV gradf α x₀ seq (k + 1) = 0 := by
          rw [sagStormV_succ, ihk.1, ihk.2.1, ihk.2.2.1, ihk.2.2.2, smul_zero, zero_add,
            show (n : ℝ)⁻¹ • ∑ i : Fin n, gradf i x₀ = 0 from by
              simpa only [TauCeti.finiteSumGrad_def] using hx₀, sub_zero]; module
        exact ⟨hvk1, ihk.2.2.1, by rw [sagStormX_succ, ihk.2.2.1, hz_e (k + 1) fun _ hm ↦
          (Nat.lt_or_eq_of_le hm).elim (fun h ↦ (ih _ h).1) (fun h ↦ h ▸ hvk1), zero_smul,
          sub_zero], by ext i; rw [sagStormG_succ_succ, ihk.2.2.1, ihk.2.2.2]; split_ifs with h <;>
          simp [h]⟩
  exact ⟨(hV_all t).1, hz_e t fun m _ ↦ (hV_all m).1, (hV_all t).2.1, (hV_all t).2.2.1,
    (hV_all t).2.2.2⟩

end AlgorithmDefs

/-! ### 2. Finite-prefix measurability, filtration, and conditional expectation helpers -/

section MeasurabilityAndCondExp

/-- Extend a finite `Fin t → Fin n` prefix to `ℕ → Fin n`. -/
def sagExtendPrefix {n t : ℕ} (hn : 0 < n) (p : Fin t → Fin n) : ℕ → Fin n :=
  fun k ↦ if h : k < t then p ⟨k, h⟩ else ⟨0, hn⟩
/-- Evaluation of `sagExtendPrefix` on indices `< t`. -/
@[simp, grind =] theorem sagExtendPrefix_of_lt {n t k : ℕ} (hn : 0 < n) (p : Fin t → Fin n)
    (hk : k < t) : sagExtendPrefix hn p k = p ⟨k, hk⟩ := by
  simp [sagExtendPrefix, hk]
/-- Extract the first `t` coordinates of an index sequence `idx`. -/
def sagPrefixIdx {Ω : Type*} {n : ℕ} (idx : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) : Fin t → Fin n :=
  fun k ↦ idx k.1 ω
/-- Agreement of `sagExtendPrefix` with `idx` on coordinates `< t`. -/
theorem sagExtendPrefix_prefixIdx_eq_of_lt {Ω : Type*} {n t k : ℕ} (hn : 0 < n)
    (idx : ℕ → Ω → Fin n) (ω : Ω) (hk : k < t) :
    sagExtendPrefix hn (sagPrefixIdx idx t ω) k = idx k ω :=
  sagExtendPrefix_of_lt hn _ hk

section PrefixConseq
variable {n t : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
  (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) {seq₁ seq₂ : ℕ → Fin n}
/-- Prefix invariance of `sagStormX` up to step `t`. -/
theorem sagStormX_eq_of_lt (h : ∀ k < t, seq₁ k = seq₂ k) :
    sagStormX gradf α x₀ seq₁ t = sagStormX gradf α x₀ seq₂ t := by
  simp only [sagStormX_def, sagStormState_eq_of_lt gradf α x₀ h]
/-- Prefix invariance of `sagStormX` at `t + 1` from indices `< t`. -/
theorem sagStormX_succ_eq_of_lt (h : ∀ k < t, seq₁ k = seq₂ k) :
    sagStormX gradf α x₀ seq₁ (t + 1) = sagStormX gradf α x₀ seq₂ (t + 1) := by
  rw [← sagStormState_nextX_eq, ← sagStormState_nextX_eq, sagStormState_eq_of_lt gradf α x₀ h]
/-- Prefix invariance of `sagStormV` up to step `t`. -/
theorem sagStormV_eq_of_lt (h : ∀ k < t, seq₁ k = seq₂ k) :
    sagStormV gradf α x₀ seq₁ t = sagStormV gradf α x₀ seq₂ t := by
  simp only [sagStormV_def, sagStormState_eq_of_lt gradf α x₀ h]
/-- Prefix invariance of `sagStormG` at `t + 1` from indices `< t`. -/
theorem sagStormG_succ_eq_of_lt (h : ∀ k < t, seq₁ k = seq₂ k) :
    sagStormG gradf α x₀ seq₁ (t + 1) = sagStormG gradf α x₀ seq₂ (t + 1) :=
  congrArg SagStormState.mem (sagStormState_eq_of_lt gradf α x₀ h)
/-- Prefix invariance of `sagStormEta` up to step `t`. -/
theorem sagStormEta_eq_of_lt (h : ∀ k < t, seq₁ k = seq₂ k) :
    sagStormEta gradf α x₀ seq₁ t = sagStormEta gradf α x₀ seq₂ t := by
  rw [← sagStormEta_eq_state, ← sagStormEta_eq_state, sagStormState_eq_of_lt gradf α x₀ h]
/-- Prefix invariance of `sagStormZ` at `t + 1` from indices `< t + 1`. -/
theorem sagStormZ_succ_eq_of_lt (h : ∀ k < t + 1, seq₁ k = seq₂ k) :
    sagStormZ gradf α x₀ seq₁ (t + 1) = sagStormZ gradf α x₀ seq₂ (t + 1) := by
  have hlt : ∀ k < t, seq₁ k = seq₂ k := fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
  rw [sagStormZ_succ, sagStormZ_succ, h t (Nat.lt_succ_self t), sagStormX_succ_eq_of_lt gradf α x₀
    hlt, sagStormG_succ_eq_of_lt gradf α x₀ hlt]
end PrefixConseq

private lemma sagMeasurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := fun s _ ↦ by
  have hfin : (f ⁻¹' s).Finite := Set.toFinite _
  rw [← hfin.coe_toFinset]; exact hfin.toFinset.measurableSet
private lemma sagStronglyMeasurable_of_finite {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [TopologicalSpace E] [PseudoMetrizableSpace E]
    (f : α → E) : StronglyMeasurable f := by
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  exact stronglyMeasurable_iff_measurable_separable.mpr
    ⟨sagMeasurable_of_finite f, (Set.finite_range f).isSeparable⟩
private lemma sagMemLp_comp_of_finite {Ω α E : Type*} {mΩ : MeasurableSpace Ω} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → α} (hX : Measurable X) (f : α → E) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ f (X ω)) p P := by
  have : Fintype α := Fintype.ofFinite α
  exact MemLp.of_bound ((sagStronglyMeasurable_of_finite f).comp_measurable hX).aestronglyMeasurable
    (∑ a : α, ‖f a‖) (Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun a _ ↦ norm_nonneg (f a)) (Finset.mem_univ (X ω)))

/-- Natural filtration generated by the index stream `idx`. -/
noncomputable def sagFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) : Filtration ℕ mΩ where
  seq t := ⨆ k ∈ Set.Iio t, MeasurableSpace.comap (idx k) inferInstance
  mono' _ _ hst := iSup₂_le fun k hk ↦
    le_iSup₂ (f := fun k _ ↦ MeasurableSpace.comap (idx k) inferInstance) k (lt_of_lt_of_le hk hst)
  le' _ := iSup₂_le fun k _ ↦ (hidx k).comap_le

private lemma measurable_prefixIdx {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (t : ℕ) :
    Measurable[sagFiltration idx hidx t] (sagPrefixIdx idx t) := by
  let : MeasurableSpace Ω := sagFiltration idx hidx t; rw [measurable_pi_iff]
  exact fun k ↦ Measurable.of_comap_le
    (le_iSup₂ (f := fun m _ ↦ MeasurableSpace.comap (idx m) inferInstance) k.1 k.isLt)
/-- Filtration measurability from finite-prefix agreement `< M`. -/
theorem sagStronglyMeasurable_of_agree_lt {Ω E : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 0 < n) {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t)) [TopologicalSpace E]
    [PseudoMetrizableSpace E] (M : ℕ) (F : (ℕ → Fin n) → E)
    (hF : ∀ seq₁ seq₂, (∀ k < M, seq₁ k = seq₂ k) → F seq₁ = F seq₂) :
    StronglyMeasurable[sagFiltration idx hidx M] (fun ω ↦ F (fun k ↦ idx k ω)) := by
  rw [show (fun ω ↦ F (fun k ↦ idx k ω)) = (fun p : Fin M → Fin n ↦ F (sagExtendPrefix hn p)) ∘
      sagPrefixIdx idx M from by ext ω; exact hF _ _ fun k hk ↦
    (sagExtendPrefix_prefixIdx_eq_of_lt hn idx ω hk).symm]
  exact (sagStronglyMeasurable_of_finite _).comp_measurable (measurable_prefixIdx idx hidx M)
/-- `Lp` membership from finite-prefix agreement `< M`. -/
theorem sagMemLp_of_agree_lt {Ω E : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (hn : 0 < n)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t)) [NormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] (M : ℕ) (F : (ℕ → Fin n) → E)
    (hF : ∀ seq₁ seq₂, (∀ k < M, seq₁ k = seq₂ k) → F seq₁ = F seq₂) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ F (fun k ↦ idx k ω)) p P := by
  rw [show (fun ω ↦ F (fun k ↦ idx k ω)) =
      fun ω ↦ F (sagExtendPrefix hn (sagPrefixIdx idx M ω)) from by
    ext ω; exact hF _ _ fun k hk ↦ (sagExtendPrefix_prefixIdx_eq_of_lt hn idx ω hk).symm]
  exact sagMemLp_comp_of_finite ((measurable_prefixIdx idx hidx M).mono
    ((sagFiltration idx hidx).le M)
    le_rfl) (fun q : Fin M → Fin n ↦ F (sagExtendPrefix hn q)) p
/-- Integrability from finite-prefix agreement `< M`. -/
theorem sagIntegrable_of_agree_lt {Ω E : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (hn : 0 < n)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t)) [NormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] (M : ℕ) (F : (ℕ → Fin n) → E)
    (hF : ∀ seq₁ seq₂, (∀ k < M, seq₁ k = seq₂ k) → F seq₁ = F seq₂) :
    Integrable (fun ω ↦ F (fun k ↦ idx k ω)) P :=
  (sagMemLp_of_agree_lt hn hidx M F hF 1).integrable le_rfl

private lemma sagFiltration_indep_idx {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ}
    {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t)) (hidx_indep : iIndepFun idx P) (t : ℕ) :
    Indep (MeasurableSpace.comap (idx t) inferInstance) (sagFiltration idx hidx t) P := by
  simpa only [_root_.iSup_singleton, sagFiltration] using ProbabilityTheory.indep_iSup_of_disjoint
    (fun k ↦ (hidx k).comap_le) hidx_indep.iIndep (S := ({t} : Set ℕ)) (T := Set.Iio t)
    (Set.disjoint_singleton_left.mpr (lt_irrefl t))

private lemma integral_map_idx_eq_avg {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {Z : Ω → Fin n}
    (hZ : Measurable Z) (hZ_law : ∀ i : Fin n, P {ω | Z ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    (ψ : Fin n → E) : ∫ i : Fin n, ψ i ∂(P.map Z) = (n : ℝ)⁻¹ • ∑ i : Fin n, ψ i := by
  have : IsFiniteMeasure (P.map Z) := Measure.isFiniteMeasure_map P Z
  conv_lhs => rw [show ψ = fun i ↦ ∑ j : Fin n, ({j} : Set (Fin n)).indicator (fun _ ↦ ψ j) i
    from by ext i; rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true })]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    ((integrable_const (ψ j)).indicator (measurableSet_singleton j)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const (ψ j) (measurableSet_singleton j)]; congr 1
  rw [measureReal_def, Measure.map_apply hZ (measurableSet_singleton j)]
  change (P {ω | Z ω = j}).toReal = (n : ℝ)⁻¹; rw [hZ_law j, ENNReal.toReal_ofReal (by positivity)]

/-- Conditional expectation given `sagFiltration` as uniform average over `Fin n`. -/
theorem sagCondExp_prodMk_prefix_eq_avg {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) (t : ℕ)
    (φ : (Fin t → Fin n) → Fin n → E) :
    P[fun ω ↦ φ (sagPrefixIdx idx t ω) (idx t ω) | sagFiltration idx hidx t] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, φ (sagPrefixIdx idx t ω) j := by
  have hX := measurable_prefixIdx idx hidx t
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((sagFiltration idx hidx).le t) hX (hidx t) (sagFiltration_indep_idx hidx hidx_indep t)
    (f := Function.uncurry φ) (sagStronglyMeasurable_of_finite _) ((sagMemLp_comp_of_finite (P := P)
      ((hX.mono ((sagFiltration idx hidx).le t) le_rfl).prodMk (hidx t)) (Function.uncurry φ)
      1).integrable le_rfl)] with ω hω
  change P[fun ω ↦ Function.uncurry φ (sagPrefixIdx idx t ω, idx t ω) |
    sagFiltration idx hidx t] ω =
    _
  rw [hω]; exact integral_map_idx_eq_avg (hidx t) (hidx_law t) (φ (sagPrefixIdx idx t ω))

/-- Independence evaluation of `1_{idx t ≠ i}` against adapted weights. -/
theorem sagIntegral_ind_ne_mul_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) {t : ℕ}
    (i : Fin n) {Y : Ω → ℝ} (hY_sm : StronglyMeasurable[sagFiltration idx hidx t] Y)
    (hY_int : Integrable Y P) :
    ∫ ω, (if idx t ω = i then (0 : ℝ) else 1) * Y ω ∂P = (1 - (n : ℝ)⁻¹) * ∫ ω, Y ω ∂P := by
  let g : Ω → ℝ := fun ω ↦ if idx t ω = i then 0 else 1
  have hg_meas : Measurable g := by
    rw [show g = ({i}ᶜ : Set (Fin n)).indicator (fun _ ↦ (1 : ℝ)) ∘ idx t from by
      ext ω; simp [g, Set.indicator_apply]]
    exact (measurable_const.indicator (measurableSet_singleton i).compl).comp (hidx t)
  have hg_comap : MeasurableSpace.comap g inferInstance ≤
      MeasurableSpace.comap (idx t) inferInstance := by
    rw [show g = (fun j : Fin n ↦ if j = i then (0 : ℝ) else 1) ∘ idx t from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (sagMeasurable_of_finite _).comap_le
  have hind_fun : IndepFun g Y P := indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (sagFiltration_indep_idx hidx hidx_indep t) hg_comap)
    hY_sm.measurable.comap_le
  rw [hind_fun.integral_fun_mul_eq_mul_integral hg_meas.aestronglyMeasurable
    hY_int.aestronglyMeasurable]; congr 1
  rw [show g = fun ω ↦ 1 - (idx t ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω from by
      ext ω; by_cases h : idx t ω = i <;> simp [g, h],
    integral_sub (integrable_const (1 : ℝ))
      ((integrable_const (1 : ℝ)).indicator ((hidx t) (measurableSet_singleton i))),
    integral_const, probReal_univ, one_smul]
  change 1 - ∫ ω, (idx t ⁻¹' {i}).indicator (1 : Ω → ℝ) ω ∂P = 1 - (n : ℝ)⁻¹
  rw [integral_indicator_one ((hidx t) (measurableSet_singleton i)), measureReal_def]
  change 1 - (P {ω | idx t ω = i}).toReal = 1 - (n : ℝ)⁻¹
  rw [hidx_law t i, ENNReal.toReal_ofReal (by positivity)]

end MeasurabilityAndCondExp


end Papers.arxiv_2406_01959
