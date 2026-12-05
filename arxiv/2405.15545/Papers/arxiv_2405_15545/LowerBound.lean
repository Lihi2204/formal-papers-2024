module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2405_15545.Assumptions
public import Papers.arxiv_2405_15545.CarmonFunction
public import Papers.arxiv_2405_15545.EquilibriumExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Time Multiple Oracles Protocol and Minimax Time Complexity Lower Bounds

Formalization of the asynchronous parallel time multiple oracles protocol, zero-respecting
first-order algorithm class, uniform-with-replacement stochastic computation oracles, minimax time
complexity measure, both nonconvex finite-sum lower bounds, their combined lower bound, and minimax
optimality in the large-scale regime $\sqrt{m} \ge n$ under standard Lean axioms.

## Main declarations

* **Protocol & complexity**: `Papers.arxiv_2405_15545.OracleState`,
  `Papers.arxiv_2405_15545.OracleState.idle`, `Papers.arxiv_2405_15545.compOracleStep`,
  `Papers.arxiv_2405_15545.AlgStep`, `Papers.arxiv_2405_15545.ProtocolAlg`,
  `Papers.arxiv_2405_15545.ZeroRespectingAlg`, `Papers.arxiv_2405_15545.zeroRespectingAlg_iff`,
  `Papers.arxiv_2405_15545.gradStepAlg`,
  `Papers.arxiv_2405_15545.zeroRespectingAlg_gradStepAlg`,
  `Papers.arxiv_2405_15545.protocolState`, `Papers.arxiv_2405_15545.protocolTime`,
  `Papers.arxiv_2405_15545.protocolIter`, `Papers.arxiv_2405_15545.iidUniformMeasure`,
  `Papers.arxiv_2405_15545.isProbabilityMeasure_iidUniformMeasure`,
  `Papers.arxiv_2405_15545.minGradNormSqUpTo`, `Papers.arxiv_2405_15545.expectedMinGradNormSq`,
  `Papers.arxiv_2405_15545.timeComplexityMeasure`, `Papers.arxiv_2405_15545.maxCompletions`,
  `Papers.arxiv_2405_15545.worker_completions_le_floor`,
  `Papers.arxiv_2405_15545.minGradNormSqUpTo_eq_of_prefix_eq`,
  `Papers.arxiv_2405_15545.integral_minGradNormSqUpTo_eq`.
* **Lower bounds & minimax optimality**: `Papers.arxiv_2405_15545.secondHardFunc`,
  `Papers.arxiv_2405_15545.inFuncClass_secondHardFunc`,
  `Papers.arxiv_2405_15545.theorem_second_lower_bound`, `Papers.arxiv_2405_15545.carmonHardDim`,
  `Papers.arxiv_2405_15545.carmonHardFunc`,
  `Papers.arxiv_2405_15545.inFuncClass_carmonHardFunc`,
  `Papers.arxiv_2405_15545.theorem_lower_bound`,
  `Papers.arxiv_2405_15545.thm_lower_bound_simple`,
  `Papers.arxiv_2405_15545.le_timeComplexityMeasure`,
  `Papers.arxiv_2405_15545.largeScale_minimax_optimality`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):
`\eqref{eq:oracle_inside_random}`, `\eqref{eq:lower_compl_time}`, `\eqref{eq:lower_bound_main}`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15545

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Protocol

/-- Internal state `(s_t, s_x, s_q)` of a stochastic gradient computation oracle. -/
@[ext] structure OracleState (d : ℕ) where
  /-- Timestamp when the active gradient computation started (`0` when idle). -/
  s_t : ℝ
  /-- Query point stored when the active gradient computation started (`0` when idle). -/
  s_x : EuclideanSpace ℝ (Fin d)
  /-- Busy indicator (`true` while computing a gradient, `false` when idle). -/
  s_q : Bool

/-- Initial idle oracle state `(0, 0, false)`. -/
noncomputable def OracleState.idle (d : ℕ) : OracleState d := ⟨0, 0, false⟩
@[simp, grind =] theorem OracleState.idle_s_t (d : ℕ) : (OracleState.idle d).s_t = 0 := by rfl
@[simp, grind =] theorem OracleState.idle_s_x (d : ℕ) : (OracleState.idle d).s_x = 0 := by rfl
@[simp, grind =] theorem OracleState.idle_s_q (d : ℕ) : (OracleState.idle d).s_q = false := by rfl

/-- Single transition of computation oracle `O_{τ_i}` returning `(nextState, grad, didComplete)`. -/
noncomputable def compOracleStep {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ_i t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : OracleState d) (j : Fin m) :
    OracleState d × EuclideanSpace ℝ (Fin d) × Bool :=
  if !s.s_q then (⟨t, x, true⟩, 0, false)
  else if t < s.s_t + τ_i then (⟨s.s_t, s.s_x, true⟩, 0, false)
  else (OracleState.idle d, gradient (f j) s.s_x, true)

/-- Single-step mapping `A^k` mapping `k` past oracle outputs to `(t^{k+1}, i^{k+1}, x^k)`. -/
abbrev AlgStep (n d k : ℕ) :=
  (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ × Fin n × EuclideanSpace ℝ (Fin d)

/-- Full sequential protocol algorithm `A = {A^k}_{k ≥ 0}` across all steps `k : ℕ`. -/
abbrev ProtocolAlg (n d : ℕ) := ∀ k : ℕ, AlgStep n d k

/-- Zero-respecting protocol algorithm class `𝓐_zr`. -/
def ZeroRespectingAlg {n d : ℕ} (A : ProtocolAlg n d) : Prop :=
  0 ≤ (A 0 Fin.elim0).1 ∧
    (∀ (k : ℕ) (g : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (A k (fun r ↦ g r.castSucc)).1 ≤ (A (k + 1) g).1) ∧
    (∀ (k : ℕ) (g : Fin k → EuclideanSpace ℝ (Fin d)) (coord : Fin d),
      (A k g).2.2 coord ≠ 0 → ∃ r : Fin k, g r coord ≠ 0)

@[simp, grind =] theorem zeroRespectingAlg_iff {n d : ℕ} {A : ProtocolAlg n d} :
    ZeroRespectingAlg A ↔ 0 ≤ (A 0 Fin.elim0).1 ∧
      (∀ (k : ℕ) (g : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
        (A k (fun r ↦ g r.castSucc)).1 ≤ (A (k + 1) g).1) ∧
      (∀ (k : ℕ) (g : Fin k → EuclideanSpace ℝ (Fin d)) (coord : Fin d),
        (A k g).2.2 coord ≠ 0 → ∃ r : Fin k, g r coord ≠ 0) := by exact Iff.rfl

private lemma euc_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι) (g : ι → Euc d) (j : Fin d) :
    (∑ r ∈ s, g r) j = ∑ r ∈ s, g r j := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Concrete gradient-step protocol algorithm querying worker `0` at `⌊(k + 1) / 2⌋ * τ₀`. -/
noncomputable def gradStepAlg {n : ℕ} (hn : 0 < n) (d : ℕ) (τ₀ γ : ℝ) : ProtocolAlg n d :=
  fun k g ↦ ((((k + 1) / 2 : ℕ) : ℝ) * τ₀, ⟨0, hn⟩, -γ • ∑ r : Fin k, g r)

/-- `gradStepAlg` belongs to `ZeroRespectingAlg` whenever `0 ≤ τ₀`. -/
theorem zeroRespectingAlg_gradStepAlg {n : ℕ} (hn : 0 < n) (d : ℕ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (γ : ℝ) : ZeroRespectingAlg (gradStepAlg hn d τ₀ γ) := by
  refine ⟨by simp [gradStepAlg], fun k g ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.div_le_div_right (Nat.le_succ _)) hτ₀, fun k g coord hne ↦ ?_⟩
  by_contra hall; push Not at hall
  exact hne (by simp [gradStepAlg, PiLp.smul_apply, euc_sum_apply, hall])

/-- Sequential execution of the Time Multiple Oracles Protocol on sample stream `ω : ℕ → Fin m`. -/
noncomputable def protocolState {n m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : Fin n → ℝ) (A : ProtocolAlg n d) (ω : ℕ → Fin m) :
    ∀ k : ℕ, (Fin n → OracleState d) × ℕ × (Fin k → EuclideanSpace ℝ (Fin d))
  | 0 => (fun _ ↦ OracleState.idle d, 0, Fin.elim0)
  | k + 1 =>
    let st := protocolState f τ A ω k; let act := A k st.2.2
    let res := compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)
    (Function.update st.1 act.2.1 res.1, if res.2.2 then st.2.1 + 1 else st.2.1,
      Fin.snoc st.2.2 res.2.1)

/-- Protocol timestamp sequence `t^k` (`t^0 = 0`, `t^{k+1} = (A k g_hist_k).1`). -/
noncomputable def protocolTime {n m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : Fin n → ℝ) (A : ProtocolAlg n d) (ω : ℕ → Fin m) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (A k (protocolState f τ A ω k).2.2).1

@[simp, grind =] theorem protocolTime_zero {n m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : Fin n → ℝ) (A : ProtocolAlg n d) (ω : ℕ → Fin m) : protocolTime f τ A ω 0 = 0 := by rfl
@[simp, grind =] theorem protocolTime_succ {n m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : Fin n → ℝ) (A : ProtocolAlg n d) (ω : ℕ → Fin m) (k : ℕ) :
    protocolTime f τ A ω (k + 1) = (A k (protocolState f τ A ω k).2.2).1 := by rfl

/-- Protocol iterate sequence `x^k = (A k g_hist_k).2.2`. -/
noncomputable def protocolIter {n m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : Fin n → ℝ) (A : ProtocolAlg n d) (ω : ℕ → Fin m) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (A k (protocolState f τ A ω k).2.2).2.2

/-- Product probability measure on `ℕ → Fin m` modeling i.i.d. uniform sampling with replacement. -/
noncomputable def iidUniformMeasure (m : ℕ) : Measure (ℕ → Fin m) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))

/-- `iidUniformMeasure m` is a probability measure whenever `0 < m`. -/
theorem isProbabilityMeasure_iidUniformMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (iidUniformMeasure m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; dsimp [iidUniformMeasure]; infer_instance

/-- Minimum squared gradient norm `inf_{k : t^k ≤ t} ‖∇f(x^k)‖^2` achieved up to time `t`. -/
noncomputable def minGradNormSqUpTo {n m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : Fin n → ℝ) (A : ProtocolAlg n d) (t : ℝ) (ω : ℕ → Fin m) : ℝ :=
  sInf ((fun k : ℕ ↦ ‖gradient (TauCeti.finiteSumObj f) (protocolIter f τ A ω k)‖ ^ 2) ''
    {k : ℕ | protocolTime f τ A ω k ≤ t})

/-- Expected minimum squared gradient norm `𝔼[inf_{k ∈ S_t} ‖∇f(x^k)‖^2]` up to time `t`. -/
noncomputable def expectedMinGradNormSq {n m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : Fin n → ℝ) (A : ProtocolAlg n d) (t : ℝ) : ℝ :=
  ∫ ω, minGradNormSqUpTo f τ A t ω ∂(iidUniformMeasure m)

/-- Minimax time complexity measure `𝔪_time(𝓐_zr, 𝓕^m_{δ^0, L_+})` in `ℝ≥0∞`. -/
noncomputable def timeComplexityMeasure {n : ℕ} (m : ℕ) (delta0 L_plus eps : ℝ)
    (τ : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (A : ∀ d : ℕ, ProtocolAlg n d) (_ : ∀ d : ℕ, ZeroRespectingAlg (A d)),
    ⨆ (d : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (_ : InFuncClass m d delta0 L_plus f),
      ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : expectedMinGradNormSq f τ (A d) t ≤ eps), ENNReal.ofReal t

end Protocol

section FiniteHorizonBridge

/-- Maximum total stochastic gradient completions `∑ i : Fin n, ⌊t / τ i⌋₊` in `t` seconds. -/
noncomputable def maxCompletions {n : ℕ} (τ : Fin n → ℝ) (t : ℝ) : ℕ := ∑ i : Fin n, ⌊t / τ i⌋₊

section BridgeHelpers
variable {n m d : ℕ}

private lemma done_iff (f : Fin m → Euc d → ℝ) (τ_i t : ℝ) (x : Euc d) (s : OracleState d)
    (j : Fin m) : (compOracleStep f τ_i t x s j).2.2 = true ↔ s.s_q = true ∧ s.s_t + τ_i ≤ t := by
  dsimp [compOracleStep]; cases hsq : s.s_q; · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    split_ifs with hlt <;> simp [hlt, not_le.2, not_lt.1]

private lemma step_eq_false {f : Fin m → Euc d → ℝ} {τ_i t : ℝ} {x : Euc d} {s : OracleState d}
    {j₁ : Fin m} (h : (compOracleStep f τ_i t x s j₁).2.2 = false) (j₂ : Fin m) :
    compOracleStep f τ_i t x s j₁ = compOracleStep f τ_i t x s j₂ := by
  dsimp [compOracleStep] at h ⊢; split_ifs with h1 h2 <;> simp_all

private lemma pTime_mono (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) {A : ProtocolAlg n d}
    (hA : ZeroRespectingAlg A) (ω : ℕ → Fin m) : Monotone (protocolTime f τ A ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_; cases k with
  | zero => rw [protocolTime_zero, protocolTime_succ,
      Subsingleton.elim (protocolState f τ A ω 0).2.2 Fin.elim0]; exact hA.1
  | succ k => simp only [protocolTime_succ, protocolState]
              simpa using hA.2.1 k (Fin.snoc (protocolState f τ A ω k).2.2 _)

private lemma pTime_nn (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) {A : ProtocolAlg n d}
    (hA : ZeroRespectingAlg A) (ω : ℕ → Fin m) (k : ℕ) : 0 ≤ protocolTime f τ A ω k := by
  simpa using pTime_mono f τ hA ω (Nat.zero_le k)

private lemma comp_mono (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n d)
    (ω : ℕ → Fin m) : Monotone (fun k ↦ (protocolState f τ A ω k).2.1) :=
  monotone_nat_of_le_succ fun k ↦ by simp only [protocolState]; split_ifs <;> omega

private lemma busy_nn (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) {A : ProtocolAlg n d}
    (hA : ZeroRespectingAlg A) (ω : ℕ → Fin m) : ∀ (k : ℕ) (i : Fin n),
      ((protocolState f τ A ω k).1 i).s_q = true → 0 ≤ ((protocolState f τ A ω k).1 i).s_t
  | 0, _, hq => by simp [protocolState] at hq
  | k + 1, i, hq => by
    have hnn := pTime_nn f τ hA ω (k + 1); rw [protocolTime_succ] at hnn
    dsimp only [protocolState] at hq ⊢
    rcases eq_or_ne (A k (protocolState f τ A ω k).2.2).2.1 i with hi | hi
    · rw [← hi, Function.update_self] at hq ⊢; dsimp [compOracleStep] at hq ⊢
      cases hsq : ((protocolState f τ A ω k).1 (A k (protocolState f τ A ω k).2.2).2.1).s_q
      · simp only [Bool.not_false, ↓reduceIte]; exact hnn
      · simp only [hsq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq ⊢
        split_ifs at hq ⊢; · exact busy_nn f τ hA ω k _ hsq
        · simp at hq
    · rw [Function.update_of_ne (Ne.symm hi)] at hq ⊢; exact busy_nn f τ hA ω k i hq

private def winStep (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n d) (ω : ℕ → Fin m)
    (i : Fin n) (t₀ Δ : ℝ) (r : ℕ) : Prop :=
  let st := protocolState f τ A ω r; let act := A r st.2.2
  act.2.1 = i ∧ (st.1 i).s_q = true ∧ (st.1 i).s_t + τ i ≤ act.1 ∧ t₀ ≤ (st.1 i).s_t ∧
    act.1 ≤ t₀ + Δ

private noncomputable def winCnt (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n d)
    (ω : ℕ → Fin m) (i : Fin n) (t₀ Δ : ℝ) (k : ℕ) : ℕ :=
  by classical exact ((Finset.range k).filter (winStep f τ A ω i t₀ Δ)).card

private lemma winCnt_succ {f : Fin m → Euc d → ℝ} {τ : Fin n → ℝ} {A : ProtocolAlg n d}
    {ω : ℕ → Fin m} {i : Fin n} {t₀ Δ : ℝ} {k : ℕ} :
    winCnt f τ A ω i t₀ Δ (k + 1) = winCnt f τ A ω i t₀ Δ k +
      by classical exact if winStep f τ A ω i t₀ Δ k then 1 else 0 := by
  classical simp only [winCnt, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h <;> simp [Finset.card_insert_of_notMem]

private lemma win_inv {f : Fin m → Euc d → ℝ} {τ : Fin n → ℝ} {A : ProtocolAlg n d}
    (hA : ZeroRespectingAlg A) (ω : ℕ → Fin m) (i : Fin n) (t₀ Δ : ℝ) :
    ∀ k : ℕ, let cnt := winCnt f τ A ω i t₀ Δ k; let s := (protocolState f τ A ω k).1 i
      (cnt = 0 ∨ (t₀ + (cnt : ℝ) * τ i ≤ protocolTime f τ A ω k ∧
        t₀ + (cnt : ℝ) * τ i ≤ t₀ + Δ)) ∧ (s.s_q = true → t₀ ≤ s.s_t → t₀ + (cnt : ℝ) * τ i ≤ s.s_t)
  | 0 => by simp [winCnt, protocolState]
  | k + 1 => by
    classical obtain ⟨ihA, ihB⟩ := win_inv hA ω i t₀ Δ k
    have htime := pTime_mono f τ hA ω (Nat.le_succ k)
    set st := protocolState f τ A ω k; set act := A k st.2.2
    have hstay : winCnt f τ A ω i t₀ Δ k = 0 ∨ _ :=
      ihA.imp id (fun h ↦ And.intro (h.1.trans htime) h.2)
    have hupd : (protocolState f τ A ω (k + 1)).1 = Function.update st.1 act.2.1
      (compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)).1 := rfl
    dsimp only; rw [hupd, winCnt_succ]; by_cases hwi : act.2.1 = i
    · rw [hwi, Function.update_self]; dsimp [compOracleStep]; cases hsq : (st.1 i).s_q
      · simp only [show ¬ winStep f τ A ω i t₀ Δ k from fun hc ↦ by have := hc.2.1; simp [st, hsq]
          at this, ↓reduceIte, add_zero, Bool.not_false]
        refine ⟨hstay, fun _ hst ↦ ?_⟩; rcases ihA with h0 | hp; · rw [h0]; simpa using hst
        · exact hp.1.trans htime
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : act.1 < (st.1 i).s_t + τ i
        · simp only [hlt, show ¬ winStep f τ A ω i t₀ Δ k from fun hc ↦ not_le_of_gt hlt hc.2.2.1,
            ↓reduceIte, add_zero]; exact ⟨hstay, fun _ hst ↦ ihB hsq hst⟩
        · simp only [hlt, ↓reduceIte]; by_cases hwin : t₀ ≤ (st.1 i).s_t ∧ act.1 ≤ t₀ + Δ
          · simp only [show winStep f τ A ω i t₀ Δ k from
              ⟨hwi, hsq, not_lt.1 hlt, hwin.1, hwin.2⟩, ↓reduceIte]
            have hs : t₀ + ((winCnt f τ A ω i t₀ Δ k + 1 : ℕ) : ℝ) * τ i ≤ act.1 := by
              have := ihB hsq hwin.1; have := not_lt.1 hlt; push_cast; linarith
            exact ⟨Or.inr ⟨hs, hs.trans hwin.2⟩, fun hq ↦ by simp at hq⟩
          · simp only [show ¬ winStep f τ A ω i t₀ Δ k from
              fun hc ↦ hwin ⟨hc.2.2.2.1, hc.2.2.2.2⟩, ↓reduceIte, add_zero]
            exact ⟨hstay, fun hq ↦ by simp at hq⟩
    · simp only [show ¬ winStep f τ A ω i t₀ Δ k from fun hc ↦ hwi hc.1, ↓reduceIte, add_zero,
        Function.update_of_ne (Ne.symm hwi)]; exact ⟨hstay, ihB⟩

private lemma winCnt_le {f : Fin m → Euc d → ℝ} {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {A : ProtocolAlg n d} (hA : ZeroRespectingAlg A) (ω : ℕ → Fin m) (i : Fin n) (t₀ Δ : ℝ)
    (k : ℕ) : winCnt f τ A ω i t₀ Δ k ≤ ⌊Δ / τ i⌋₊ := by
  rcases (win_inv hA ω i t₀ Δ k).1 with h0 | ⟨_, hle⟩
  · rw [h0]; exact Nat.zero_le _
  · exact Nat.le_floor ((le_div_iff₀ (hτ i)).2 (by linarith))

private lemma pState_congr (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n d) {N : ℕ}
    {ω₁ ω₂ : ℕ → Fin m} (hω : ∀ r < N, ω₁ r = ω₂ r) :
    ∀ k : ℕ, (protocolState f τ A ω₁ k).2.1 ≤ N →
      protocolState f τ A ω₁ k = protocolState f τ A ω₂ k
  | 0, _ => rfl
  | k + 1, hle => by
    have ih := pState_congr f τ A hω k ((comp_mono f τ A ω₁ (Nat.le_succ k)).trans hle)
    set st := protocolState f τ A ω₂ k; set act := A k st.2.2
    have hc1 : (protocolState f τ A ω₁ (k + 1)).2.1 =
        if (compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω₁ st.2.1)).2.2 then
          st.2.1 + 1 else st.2.1 := by simp [protocolState, ih, act]
    rw [hc1] at hle; simp only [protocolState, ih]
    by_cases hd : (compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω₁ st.2.1)).2.2 = true
    · simp only [hd, ↓reduceIte] at hle; rw [hω st.2.1 (by omega)]
    · rw [step_eq_false (Bool.eq_false_iff.2 hd) (ω₂ st.2.1)]

end BridgeHelpers

/-- Up to any step `k` with `protocolTime f τ A ω k ≤ t`, total completed stochastic gradients
are at most `maxCompletions τ t = ∑ i : Fin n, ⌊t / τ i⌋₊`. -/
theorem worker_completions_le_floor {n m d : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) {A : ProtocolAlg n d} (hA : ZeroRespectingAlg A)
    (ω : ℕ → Fin m) {t : ℝ} {k : ℕ} (htk : protocolTime f τ A ω k ≤ t) :
    (protocolState f τ A ω k).2.1 ≤ maxCompletions τ t := by
  suffices heq : (protocolState f τ A ω k).2.1 = ∑ i : Fin n, winCnt f τ A ω i 0 t k by
    rw [heq]; exact Finset.sum_le_sum fun i _ ↦ winCnt_le hτ hA ω i 0 t k
  induction k with
  | zero => simp [protocolState, winCnt]
  | succ k ih =>
    classical have hih := ih ((pTime_mono f τ hA ω (Nat.le_succ k)).trans htk)
    simp_rw [winCnt_succ, Finset.sum_add_distrib, ← hih]
    set st := protocolState f τ A ω k; set act := A k st.2.2
    change (if (compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)).2.2 then
      st.2.1 + 1 else st.2.1) = _
    by_cases hd : (compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)).2.2 = true
    · obtain ⟨hq, hlt⟩ := (done_iff _ _ _ _ _ _).1 hd
      simp [hd, show ∀ i : Fin n, winStep f τ A ω i 0 t k ↔ i = act.2.1 from fun i ↦
        ⟨fun hc ↦ hc.1.symm, fun h ↦ h ▸ ⟨rfl, hq, hlt, busy_nn f τ hA ω k act.2.1 hq,
          by simpa using htk⟩⟩]
    · have hnot := mt (done_iff f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)).2 hd
      simp [Bool.eq_false_iff.2 hd, show ∀ i : Fin n, ¬ winStep f τ A ω i 0 t k from
        fun _ hc ↦ hnot ⟨hc.1.symm ▸ hc.2.1, hc.1.symm ▸ hc.2.2.1⟩]

/-- `minGradNormSqUpTo` up to time `t` depends only on the first `maxCompletions τ t` draws. -/
theorem minGradNormSqUpTo_eq_of_prefix_eq {n m d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {A : ProtocolAlg n d} (hA : ZeroRespectingAlg A) {t : ℝ}
    {ω₁ ω₂ : ℕ → Fin m} (hω : ∀ r < maxCompletions τ t, ω₁ r = ω₂ r) :
    minGradNormSqUpTo f τ A t ω₁ = minGradNormSqUpTo f τ A t ω₂ := by
  by_cases ht : 0 ≤ t
  · have hsub : ∀ {ωa ωb : ℕ → Fin m}, (∀ r < maxCompletions τ t, ωa r = ωb r) → ∀ k : ℕ,
        protocolTime f τ A ωa k ≤ t →
          protocolTime f τ A ωb k ≤ t ∧ protocolState f τ A ωa k = protocolState f τ A ωb k := by
      intro ωa ωb hab k htk; have hc := worker_completions_le_floor hτ hA ωa htk
      refine ⟨?_, pState_congr f τ A hab k hc⟩; cases k with
      | zero => simpa using ht
      | succ k' =>
        have hc' := (comp_mono f τ A ωa (Nat.le_succ k')).trans hc
        simpa [protocolTime_succ, ← pState_congr f τ A hab k' hc'] using htk
    dsimp [minGradNormSqUpTo]; congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨k, (hsub hω k hk).1, hy ▸ by simp [protocolIter, (hsub hω k hk).2]⟩,
      fun ⟨k, hk, hy⟩ ↦ let hs := hsub (fun r hr ↦ (hω r hr).symm) k hk
        ⟨k, hs.1, hy ▸ by simp [protocolIter, hs.2]⟩⟩
  · have hemp : ∀ ω : ℕ → Fin m, {k : ℕ | protocolTime f τ A ω k ≤ t} = ∅ := fun ω ↦ by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith [pTime_nn f τ hA ω k]
    simp [minGradNormSqUpTo, hemp]

private def projPfx (N m : ℕ) (ω : ℕ → Fin m) : Fin N → Fin m := fun r ↦ ω r.1
private def padPfx {N m : ℕ} (hm : 0 < m) (u : Fin N → Fin m) : ℕ → Fin m :=
  fun r ↦ if hr : r < N then u ⟨r, hr⟩ else ⟨0, hm⟩

private lemma map_projPfx {m : ℕ} (hm : 0 < m) (N : ℕ) (u : Fin N → Fin m) :
    ((iidUniformMeasure m).map (projPfx N m)) {u} = (((m ^ N : ℕ) : ℝ≥0∞))⁻¹ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmeas : Measurable (projPfx N m) := Measurable.of_eval fun r ↦ measurable_pi_apply r.1
  rw [Measure.map_apply hmeas (measurableSet_singleton u)]
  let tSet : ℕ → Set (Fin m) := fun k ↦ if hk : k < N then {u ⟨k, hk⟩} else Set.univ
  have hpre : projPfx N m ⁻¹' {u} = (Finset.range N : Set ℕ).pi tSet := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, projPfx, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range, tSet]
    exact ⟨fun h k hk ↦ by simp [hk, h ⟨k, hk⟩], fun h r ↦ by simpa [r.2] using h r.1 r.2⟩
  rw [hpre]; dsimp [iidUniformMeasure]
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_congr rfl (fun k hk ↦ by
      simp [tSet, Finset.mem_range.1 hk, ProbabilityTheory.uniformOn_univ] :
      ∀ k ∈ Finset.range N, _ = (m : ℝ≥0∞)⁻¹),
    Finset.prod_const, Finset.card_range, ← ENNReal.inv_pow, Nat.cast_pow]

/-- Exact finite-tuple average formula for `expectedMinGradNormSq` over `Fin N → Fin m`. -/
theorem integral_minGradNormSqUpTo_eq {n m d : ℕ} (hm : 0 < m)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {A : ProtocolAlg n d} (hA : ZeroRespectingAlg A) (t : ℝ) :
    expectedMinGradNormSq f τ A t = ((m ^ maxCompletions τ t : ℕ) : ℝ)⁻¹ *
      ∑ u : Fin (maxCompletions τ t) → Fin m, minGradNormSqUpTo f τ A t
        (fun r ↦ if hr : r < maxCompletions τ t then u ⟨r, hr⟩ else ⟨0, hm⟩) := by
  set N := maxCompletions τ t
  let H : (Fin N → Fin m) → ℝ := fun u ↦ minGradNormSqUpTo f τ A t (padPfx hm u)
  have hmeas : Measurable (projPfx N m) := Measurable.of_eval fun r ↦ measurable_pi_apply r.1
  have : IsProbabilityMeasure (iidUniformMeasure m) := isProbabilityMeasure_iidUniformMeasure hm
  have : IsProbabilityMeasure ((iidUniformMeasure m).map (projPfx N m)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint : Integrable H ((iidUniformMeasure m).map (projPfx N m)) := Integrable.of_finite
  have heq : minGradNormSqUpTo f τ A t = fun ω ↦ H (projPfx N m ω) := funext fun ω ↦
    minGradNormSqUpTo_eq_of_prefix_eq f hτ hA fun r hr ↦ by simp [padPfx, projPfx, hr, N]
  have hreal : ∀ u : Fin N → Fin m,
      ((iidUniformMeasure m).map (projPfx N m)).real {u} = ((m ^ N : ℕ) : ℝ)⁻¹ := fun u ↦ by
    rw [measureReal_def, map_projPfx hm N u, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  conv_lhs => dsimp [expectedMinGradNormSq]; rw [heq,
    ← integral_map hmeas.aemeasurable hint.aestronglyMeasurable, integral_fintype hint]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]; rfl

private lemma minGrad_nn {n m d : ℕ} (f : Fin m → Euc d → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n d)
    (t : ℝ) (ω : ℕ → Fin m) : 0 ≤ minGradNormSqUpTo f τ A t ω :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ sq_nonneg _

private lemma le_minGrad {n m d : ℕ} {f : Fin m → Euc d → ℝ} {τ : Fin n → ℝ} {A : ProtocolAlg n d}
    {t : ℝ} (ht : 0 ≤ t) {ω : ℕ → Fin m} {c : ℝ}
    (h : ∀ k : ℕ, protocolTime f τ A ω k ≤ t →
      c ≤ ‖gradient (TauCeti.finiteSumObj f) (protocolIter f τ A ω k)‖ ^ 2) :
    c ≤ minGradNormSqUpTo f τ A t ω :=
  le_csInf ⟨_, ⟨0, by simpa using ht, rfl⟩⟩ fun _ ⟨k, hk, hy⟩ ↦ hy ▸ h k hk

private lemma four_mul_maxComp_le {n m : ℕ} (hn : 0 < n) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (hmono : Monotone τ) {t : ℝ} (ht : t ≤ (1 / 8 : ℝ) * equilTimeReal hn (m : ℝ) τ) :
    4 * maxCompletions τ t ≤ m := by
  let t' : ℝ := (1 / 8 : ℝ) * equilTimeReal hn (m : ℝ) τ
  have hmc : maxCompletions τ t ≤ maxCompletions τ t' :=
    Finset.sum_le_sum fun i _ ↦ Nat.floor_mono (div_le_div_of_nonneg_right ht (hτ i).le)
  suffices hreal : ((maxCompletions τ t' : ℕ) : ℝ) ≤ (m : ℝ) / 4 by
    have : 4 * maxCompletions τ t' ≤ m := by
      exact_mod_cast (by linarith : (4 * maxCompletions τ t' : ℝ) ≤ m)
    omega
  let jm : Fin n := equilMaxArgmin hn (m : ℝ) τ
  have hsplit : maxCompletions τ t' = ∑ i ∈ Finset.Iic jm, ⌊t' / τ i⌋₊ := by
    dsimp only [maxCompletions]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ≤ jm)]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ jm), ⌊t' / τ i⌋₊ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Nat.floor_eq_zero.2 ((div_lt_one (hτ i)).2 ?_)
      have hlt := equilTimeReal_lt_of_gt_maxArgmin hn hτ hmono (not_le.1 (Finset.mem_filter.1 hi).2)
      dsimp [t']; linarith [equilTimeReal_pos hn (Nat.cast_nonneg m) hτ]
    rw [show Finset.univ.filter (fun i : Fin n ↦ i ≤ jm) = Finset.Iic jm by ext i; simp, h2,
      add_zero]
  rw [hsplit, Nat.cast_sum]
  have hterm : ∀ i ∈ Finset.Iic jm, (⌊t' / τ i⌋₊ : ℝ) ≤ 2 * (t' / τ i) - 1 / 4 := fun i hi ↦ by
    have htau := le_equilTimeReal_of_le_argmin hn (Nat.cast_nonneg m) hτ hmono
      (Finset.mem_Iic.1 hi) (equilTermReal_equilMaxArgmin hn (m : ℝ) τ)
    have hx : 1 / 8 ≤ t' / τ i := (le_div_iff₀ (hτ i)).2 (by dsimp [t']; linarith)
    rcases lt_or_ge (t' / τ i) 1 with hlt | hge
    · rw [Nat.floor_eq_zero.2 hlt, Nat.cast_zero]; linarith
    · linarith [Nat.floor_le (by linarith : 0 ≤ t' / τ i)]
  have hsum_pos := sum_Iic_inv_pos hτ jm
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, Nat.cast_add,
    Nat.cast_one]; simp only [div_eq_mul_inv, ← Finset.mul_sum]
  dsimp only [jm] at hsum_pos; dsimp only [t', jm]
  rw [← equilTermReal_equilMaxArgmin hn (m : ℝ) τ, equilTermReal_apply]
  field_simp [hsum_pos.ne']; ring

end FiniteHorizonBridge

section SecondLowerBound

/-- Hard finite-sum quadratic instance `f_i(x) = √(2 L_+ m δ^0) ⟪e_i, x⟫ + (L_+ / 2) ‖x‖^2`. -/
noncomputable def secondHardFunc {m : ℕ} (delta0 L_plus : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (2 * L_plus * (m : ℝ) * delta0) * ⟪EuclideanSpace.single i (1 : ℝ), x⟫ +
    (L_plus / 2) * ‖x‖ ^ 2

private lemma hasFDerivAt_secHard {m : ℕ} (delta0 L_plus : ℝ) (i : Fin m) (x : Euc m) :
    HasFDerivAt (secondHardFunc delta0 L_plus i)
      (innerSL ℝ (Real.sqrt (2 * L_plus * (m : ℝ) * delta0) •
        EuclideanSpace.single i (1 : ℝ) + L_plus • x)) x :=
  ((((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt (x := x)).const_mul
    (Real.sqrt (2 * L_plus * (m : ℝ) * delta0))).add
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (L_plus / 2))).congr_fderiv
    (by ext u; simp [nsmul_eq_mul]; ring)

private lemma grad_secHard {m : ℕ} (delta0 L_plus : ℝ) (i : Fin m) (x : Euc m) :
    gradient (secondHardFunc delta0 L_plus i) x =
      Real.sqrt (2 * L_plus * (m : ℝ) * delta0) • EuclideanSpace.single i (1 : ℝ) + L_plus • x :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_secHard delta0 L_plus i x).congr_fderiv (by ext u; simp))).gradient

/-- `secondHardFunc` belongs to `InFuncClass m m delta0 L_plus` whenever `0 < m`, `0 < L_plus`,
and `0 ≤ delta0`. -/
theorem inFuncClass_secondHardFunc {m : ℕ} (hm : 0 < m) {delta0 L_plus : ℝ}
    (hdelta : 0 ≤ delta0) (hL : 0 < L_plus) :
    InFuncClass m m delta0 L_plus (secondHardFunc delta0 L_plus) := by
  set f := secondHardFunc (m := m) delta0 L_plus; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hdiff : ∀ i : Fin m, Differentiable ℝ (f i) :=
    fun i x ↦ (hasFDerivAt_secHard delta0 L_plus i x).differentiableAt
  have hms : IsMeanSquaredSmooth f L_plus := by
    rw [isMeanSquaredSmooth_iff]; refine ⟨hL.le, hdiff, fun x y ↦ ?_⟩
    have hterm : ∀ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 =
        L_plus ^ 2 * ‖x - y‖ ^ 2 := fun i ↦ by
      let v := Real.sqrt (2 * L_plus * (m : ℝ) * delta0) • EuclideanSpace.single i (1 : ℝ)
      rw [grad_secHard, grad_secHard, show (v + L_plus • x) - (v + L_plus • y) = L_plus • (x - y)
        by module, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul, le_rfl]
  have hlow : ∀ x : Euc m, -delta0 ≤ TauCeti.finiteSumObj f x := fun x ↦ by
    let c := Real.sqrt (2 * L_plus * (m : ℝ) * delta0); rw [TauCeti.finiteSumObj_def]
    have hcoord : ∀ i : Fin m, -(c ^ 2 / (2 * L_plus * (m : ℝ) ^ 2)) ≤
        (m : ℝ)⁻¹ * (c * x i) + (L_plus / 2) * ‖x i‖ ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      have hid : (L_plus * x i + c / (m : ℝ)) ^ 2 / (2 * L_plus) -
          c ^ 2 / (2 * L_plus * (m : ℝ) ^ 2) = (m : ℝ)⁻¹ * (c * x i) + (L_plus / 2) * (x i) ^ 2 :=
        by field_simp [hL.ne', hm_pos.ne']; ring
      linarith [div_nonneg (sq_nonneg (L_plus * x i + c / (m : ℝ)))
        (by positivity : 0 ≤ 2 * L_plus)]
    have hobj : (m : ℝ)⁻¹ * ∑ i : Fin m, f i x =
        ∑ i : Fin m, ((m : ℝ)⁻¹ * (c * x i) + (L_plus / 2) * ‖x i‖ ^ 2) := by
      dsimp only [f, secondHardFunc, c]
      simp only [EuclideanSpace.inner_single_left, one_mul, conj_trivial, EuclideanSpace.norm_sq_eq,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_add, ← Finset.mul_sum]; field_simp [hm_pos.ne']
    rw [hobj]; have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have : (m : ℝ) * -(c ^ 2 / (2 * L_plus * (m : ℝ) ^ 2)) = -delta0 := by
      dsimp [c]; rw [Real.sq_sqrt (by positivity)]; field_simp [hL.ne', hm_pos.ne']
    linarith
  have h0 : TauCeti.finiteSumObj f 0 = 0 := by simp [TauCeti.finiteSumObj_def, f, secondHardFunc]
  have hinf := le_csInf (Set.range_nonempty (TauCeti.finiteSumObj f)) fun _ ⟨x, hx⟩ ↦ hx ▸ hlow x
  rw [inFuncClass_iff]
  exact ⟨hdiff, hms, ⟨-delta0, by rintro _ ⟨x, rfl⟩; exact hlow x⟩, by linarith⟩

private lemma secHard_supp_inv {n m : ℕ} (delta0 L_plus : ℝ) (τ : Fin n → ℝ)
    {A : ProtocolAlg n m} (hA : ZeroRespectingAlg A) (ω : ℕ → Fin m) :
    ∀ k : ℕ, let st := protocolState (secondHardFunc delta0 L_plus) τ A ω k
      let D : Finset (Fin m) := (Finset.range st.2.1).image ω
      (∀ (r : Fin k) (i : Fin m), i ∉ D → st.2.2 r i = 0) ∧
      (∀ (w : Fin n) (i : Fin m), (st.1 w).s_q = true → i ∉ D → (st.1 w).s_x i = 0)
  | 0 => ⟨fun r ↦ Fin.elim0 r, fun _ _ hq ↦ by simp [protocolState] at hq⟩
  | k + 1 => by
    set f := secondHardFunc (m := m) delta0 L_plus
    obtain ⟨ihG, ihS⟩ := secHard_supp_inv delta0 L_plus τ hA ω k
    set st := protocolState f τ A ω k; set act := A k st.2.2
    set D : Finset (Fin m) := (Finset.range st.2.1).image ω
    have hx_zero : ∀ i : Fin m, i ∉ D → act.2.2 i = 0 := fun i hi ↦ by
      by_contra hne; obtain ⟨r, hr⟩ := hA.2.2 k st.2.2 i hne; exact hr (ihG r i hi)
    set res := compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)
    have hD_sub : D ⊆ (Finset.range (if res.2.2 then st.2.1 + 1 else st.2.1)).image ω :=
      Finset.image_subset_image (Finset.range_mono (by split_ifs <;> omega))
    have hres_g : ∀ i : Fin m,
        i ∉ (Finset.range (if res.2.2 then st.2.1 + 1 else st.2.1)).image ω → res.2.1 i = 0 := by
      intro i hi; dsimp only [res, compOracleStep]; cases hsq : (st.1 act.2.1).s_q; · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs with hlt; · simp
        · have hd : res.2.2 = true := by simp [res, compOracleStep, hsq, hlt]
          rw [hd] at hi; simp only [↓reduceIte, Finset.mem_image, Finset.mem_range] at hi
          push Not at hi
          have hiD : i ∉ D := fun hm' ↦ let ⟨r, hr, hri⟩ := Finset.mem_image.1 hm'
            hi r (Nat.lt_succ_of_lt (Finset.mem_range.1 hr)) hri
          rw [grad_secHard]; simp [PiLp.add_apply, PiLp.smul_apply,
            Ne.symm (hi st.2.1 (Nat.lt_succ_self _)), ihS act.2.1 i hsq hiD]
    dsimp only [protocolState]
    refine ⟨fun r i hi ↦ Fin.lastCases (by simpa using hres_g i hi)
      (fun r' ↦ by simpa using ihG r' i (fun h ↦ hi (hD_sub h))) r, fun w i hq hi ↦ ?_⟩
    rcases eq_or_ne act.2.1 w with hw | hw
    · rw [← hw, Function.update_self, show protocolState f τ A ω k = st from rfl,
        show A k st.2.2 = act from rfl] at hq ⊢
      dsimp only [res, compOracleStep] at hq ⊢; cases hsq : (st.1 act.2.1).s_q
      · simp only [Bool.not_false, ↓reduceIte]; exact hx_zero i (fun h ↦ hi (hD_sub h))
      · simp only [hsq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq ⊢
        split_ifs at hq ⊢; · exact ihS _ i hsq (fun h ↦ hi (hD_sub h))
        · simp at hq
    · rw [Function.update_of_ne (Ne.symm hw)] at hq ⊢; exact ihS w i hq (fun h ↦ hi (hD_sub h))

/-- Second lower bound: for `0 < τ_1 ≤ ... ≤ τ_n`, `0 < m`, `0 < L_+`, `0 < δ^0`, and
`0 < ε < (1 / 2) L_+ δ^0`, any zero-respecting algorithm `A` on `EuclideanSpace ℝ (Fin m)` has
expected minimum squared gradient norm `> ε` on `secondHardFunc` up to `(1 / 8) * t^*(m, τ)`. -/
theorem theorem_second_lower_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {L_plus delta0 eps : ℝ} (hL : 0 < L_plus) (hdelta : 0 < delta0) (heps : 0 < eps)
    (heps_lt : eps < (1 / 2 : ℝ) * L_plus * delta0) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ) (A : ProtocolAlg n m)
    (hA : ZeroRespectingAlg A) :
    ∃ f : Fin m → EuclideanSpace ℝ (Fin m) → ℝ, InFuncClass m m delta0 L_plus f ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ (1 / 8 : ℝ) * equilTimeReal hn (m : ℝ) τ →
        eps < expectedMinGradNormSq f τ A t := by
  refine ⟨secondHardFunc delta0 L_plus, inFuncClass_secondHardFunc hm hdelta.le hL,
    fun t ht0 htle ↦ ?_⟩
  set f := secondHardFunc (m := m) delta0 L_plus; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hpt : ∀ (ω : ℕ → Fin m) (k : ℕ), protocolTime f τ A ω k ≤ t →
      L_plus * delta0 ≤ ‖gradient (TauCeti.finiteSumObj f) (protocolIter f τ A ω k)‖ ^ 2 := by
    intro ω k htk; have hc_le := worker_completions_le_floor hτ hA ω htk
    have h4 := four_mul_maxComp_le hn hτ hmono htle
    set st := protocolState f τ A ω k; set D : Finset (Fin m) := (Finset.range st.2.1).image ω
    have hD_card : D.card ≤ maxCompletions τ t :=
      Finset.card_image_le.trans (by simpa [Finset.card_range] using hc_le)
    let U : Finset (Fin m) := Finset.univ \ D; set x := protocolIter f τ A ω k
    have hU_card : m ≤ 2 * U.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D); simp [U] at this ⊢; omega
    obtain ⟨invG, _⟩ := secHard_supp_inv delta0 L_plus τ hA ω k
    have hx_zero : ∀ i ∈ U, x i = 0 := fun i hi ↦ by
      by_contra hne; obtain ⟨r, hr⟩ := hA.2.2 k st.2.2 i hne
      exact hr (invG r i (Finset.mem_sdiff.1 hi).2)
    have hdiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) x :=
      fun i ↦ (hasFDerivAt_secHard delta0 L_plus i x).differentiableAt
    let c := Real.sqrt (2 * L_plus * (m : ℝ) * delta0)
    have hgc : ∀ i ∈ U, gradient (TauCeti.finiteSumObj f) x i = c * (m : ℝ)⁻¹ := fun i hi ↦ by
      rw [gradient_finiteSumObj hdiff, PiLp.smul_apply, euc_sum_apply, smul_eq_mul]
      have hterm : ∀ r : Fin m, gradient (f r) x i = if i = r then c else 0 := fun r ↦ by
        rw [grad_secHard]; simp [PiLp.add_apply, PiLp.smul_apply, hx_zero i hi, c]
      simp_rw [hterm]; simp [Finset.sum_ite_eq, mul_comm]
    have hsq_ge : (U.card : ℝ) * (c * (m : ℝ)⁻¹) ^ 2 ≤
        ‖gradient (TauCeti.finiteSumObj f) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← nsmul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_congr rfl (fun i hi ↦ by rw [hgc i hi, Real.norm_eq_abs, sq_abs] :
          ∀ i ∈ U, ‖gradient (TauCeti.finiteSumObj f) x i‖ ^ 2 = (c * (m : ℝ)⁻¹) ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hc_sq : (c * (m : ℝ)⁻¹) ^ 2 = 2 * L_plus * delta0 * (m : ℝ)⁻¹ := by
      dsimp [c]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']
    have hU_real : (m : ℝ) / 2 ≤ (U.card : ℝ) := by
      linarith [show (m : ℝ) ≤ 2 * (U.card : ℝ) by exact_mod_cast hU_card]
    exact ((by field_simp [hm_pos.ne'] :
      L_plus * delta0 = ((m : ℝ) / 2) * (2 * L_plus * delta0 * (m : ℝ)⁻¹)).le.trans
      (hc_sq ▸ mul_le_mul_of_nonneg_right hU_real (by positivity))).trans hsq_ge
  rw [integral_minGradNormSqUpTo_eq hm f hτ hA t]; set N := maxCompletions τ t
  have hmN_pos : (0 : ℝ) < (m ^ N : ℕ) := Nat.cast_pos.2 (Nat.pow_pos hm)
  have havg_ge : L_plus * delta0 ≤ ((m ^ N : ℕ) : ℝ)⁻¹ * ∑ u : Fin N → Fin m,
      minGradNormSqUpTo f τ A t (fun r ↦ if hr : r < N then u ⟨r, hr⟩ else ⟨0, hm⟩) := by
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u _ ↦ le_minGrad ht0 fun k htk ↦ hpt _ k htk) (by positivity))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hmN_pos.ne', one_mul]
  exact (lt_two_mul_self heps).trans ((by linarith : 2 * eps < L_plus * delta0).trans_le havg_ge)

end SecondLowerBound

section FirstLowerBound

/-- Zero-chain dimension `T = ⌊δ^0 L_+ / (7296 √m ε)⌋₊` (`4 * 152 * 12 = 7296`). -/
noncomputable def carmonHardDim (m : ℕ) (delta0 L_plus eps : ℝ) : ℕ :=
  ⌊delta0 * L_plus / (7296 * Real.sqrt (m : ℝ) * eps)⌋₊

private noncomputable def cScaled (T m : ℕ) (L_plus lam : ℝ) (i : Fin m) (x : Euc T) : ℝ :=
  if i.1 = 0 then (Real.sqrt (m : ℝ) * L_plus * lam ^ 2 / 152) * carmonF T (lam⁻¹ • x) else 0

/-- Scaled Carmon hard finite-sum objective placing all signal in component `0`. -/
noncomputable def carmonHardFunc {m : ℕ} (delta0 L_plus eps : ℝ) :
    Fin m → EuclideanSpace ℝ (Fin (carmonHardDim m delta0 L_plus eps)) → ℝ :=
  cScaled (carmonHardDim m delta0 L_plus eps) m L_plus
    (2 * 152 * Real.sqrt (m : ℝ) * Real.sqrt eps / L_plus)

private lemma hasFDerivAt_cScaled {T m : ℕ} {L_plus lam : ℝ} {i : Fin m} (hi : i.1 = 0)
    (x : Euc T) : HasFDerivAt (cScaled T m L_plus lam i)
      (innerSL ℝ (((Real.sqrt (m : ℝ) * L_plus * lam ^ 2 / 152) * lam⁻¹) •
        carmonFGrad T (lam⁻¹ • x))) x := by
  let sc := Real.sqrt (m : ℝ) * L_plus * lam ^ 2 / 152
  rw [show cScaled T m L_plus lam i = fun y : Euc T ↦
    sc * carmonF T ((lam⁻¹ • ContinuousLinearMap.id ℝ (Euc T)) y) by ext y; simp [cScaled, hi, sc]]
  refine (((hasFDerivAt_carmonF T (lam⁻¹ • x)).comp x
    (lam⁻¹ • ContinuousLinearMap.id ℝ (Euc T)).hasFDerivAt).const_mul sc).congr_fderiv ?_
  ext v; simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right]; dsimp [sc]; ring

private lemma diff_cScaled {T m : ℕ} {L_plus lam : ℝ} (i : Fin m) :
    Differentiable ℝ (cScaled T m L_plus lam i) := fun x ↦ by
  by_cases hi : i.1 = 0; · exact (hasFDerivAt_cScaled hi x).differentiableAt
  · rw [show cScaled T m L_plus lam i = fun _ ↦ (0 : ℝ) by ext y; simp [cScaled, hi]]
    exact differentiableAt_const 0

private lemma grad_cScaled {T m : ℕ} (L_plus lam : ℝ) (i : Fin m) (x : Euc T) :
    gradient (cScaled T m L_plus lam i) x = if i.1 = 0 then
      ((Real.sqrt (m : ℝ) * L_plus * lam ^ 2 / 152) * lam⁻¹) • gradient (carmonF T) (lam⁻¹ • x)
      else 0 := by
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte, gradient_carmonF]
    exact (hasGradientAt_iff_hasFDerivAt.2
      ((hasFDerivAt_cScaled hi x).congr_fderiv (by ext v; simp))).gradient
  · simp only [hi, ↓reduceIte]
    rw [show cScaled T m L_plus lam i = fun _ ↦ (0 : ℝ) by ext y; simp [cScaled, hi]]; simp

/-- `carmonHardFunc` belongs to `InFuncClass` whenever `0 < m`, `0 < L_plus`, `0 ≤ delta0`, and
`0 < eps`. -/
theorem inFuncClass_carmonHardFunc {m : ℕ} (hm : 0 < m) {delta0 L_plus eps : ℝ}
    (hdelta : 0 ≤ delta0) (hL : 0 < L_plus) (heps : 0 < eps) :
    InFuncClass m (carmonHardDim m delta0 L_plus eps) delta0 L_plus
      (carmonHardFunc delta0 L_plus eps) := by
  let T := carmonHardDim m delta0 L_plus eps
  let lam := 2 * 152 * Real.sqrt (m : ℝ) * Real.sqrt eps / L_plus; set f := cScaled T m L_plus lam
  change InFuncClass m T delta0 L_plus f
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm; have hsm_pos := Real.sqrt_pos.2 hm_pos
  have hlam_pos : 0 < lam := by positivity
  have hms : IsMeanSquaredSmooth f L_plus := by
    rw [isMeanSquaredSmooth_iff]; refine ⟨hL.le, diff_cScaled, fun x y ↦ ?_⟩
    rw [Finset.sum_eq_single ⟨0, hm⟩ (fun i _ hne ↦ by
      simp [f, grad_cScaled, show i.1 ≠ 0 from fun h0 ↦ hne (Fin.ext h0)]) (by simp),
      grad_cScaled, grad_cScaled]; simp only [↓reduceIte, ← smul_sub]
    let coef := (Real.sqrt (m : ℝ) * L_plus * lam ^ 2 / 152) * lam⁻¹
    have hcoef_nn : 0 ≤ coef := by positivity
    rw [norm_smul, Real.norm_of_nonneg hcoef_nn]
    have hlip := (hasLipschitzGrad_carmonF T).lipschitz (lam⁻¹ • x) (lam⁻¹ • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam_pos.le)] at hlip
    have h1 : coef * ‖gradient (carmonF T) (lam⁻¹ • x) - gradient (carmonF T) (lam⁻¹ • y)‖ ≤
        Real.sqrt (m : ℝ) * L_plus * ‖x - y‖ :=
      (mul_le_mul_of_nonneg_left hlip hcoef_nn).trans_eq
        (by dsimp [coef]; field_simp [hlam_pos.ne'])
    have hsq := (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le] :
        (Real.sqrt (m : ℝ) * L_plus * ‖x - y‖) ^ 2 = (m : ℝ) * L_plus ^ 2 * ‖x - y‖ ^ 2)
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hm_pos.ne'])
  have hgap : ∀ x : Euc T, TauCeti.finiteSumObj f 0 - TauCeti.finiteSumObj f x ≤ delta0 :=
    fun x ↦ by
      have hobj : ∀ z : Euc T, TauCeti.finiteSumObj f z =
          (4 * 152 * Real.sqrt (m : ℝ) * eps / L_plus) * carmonF T (lam⁻¹ • z) := fun z ↦ by
        rw [TauCeti.finiteSumObj_def, Finset.sum_eq_single ⟨0, hm⟩ (fun i _ hne ↦ by
          simp [f, cScaled, show i.1 ≠ 0 from fun h0 ↦ hne (Fin.ext h0)]) (by simp)]
        simp only [f, cScaled, ↓reduceIte]; dsimp [lam]
        have hsm2 := Real.sq_sqrt hm_pos.le; have hse2 := Real.sq_sqrt heps.le
        field_simp [hm_pos.ne', hL.ne']; ring_nf; rw [hsm2, hse2]; ring
      rw [hobj 0, hobj x, smul_zero, ← mul_sub]
      have hT_le : (T : ℝ) ≤ delta0 * L_plus / (7296 * Real.sqrt (m : ℝ) * eps) :=
        Nat.floor_le (by positivity)
      exact (mul_le_mul_of_nonneg_left (carmonF_zero_sub_le T (lam⁻¹ • x)) (by positivity)).trans
        ((by ring_nf; exact le_rfl : _ ≤ (7296 * Real.sqrt (m : ℝ) * eps / L_plus) * (T : ℝ)).trans
          ((mul_le_mul_of_nonneg_left hT_le (by positivity)).trans_eq
            (by field_simp [hL.ne', hsm_pos.ne', heps.ne'])))
  have hinf : TauCeti.finiteSumObj f 0 - delta0 ≤ sInf (Set.range (TauCeti.finiteSumObj f)) :=
    le_csInf (Set.range_nonempty (TauCeti.finiteSumObj f)) fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; linarith [hgap x]
  rw [inFuncClass_iff]; exact ⟨diff_cScaled, hms, ⟨TauCeti.finiteSumObj f 0 - delta0,
    by rintro _ ⟨x, rfl⟩; linarith [hgap x]⟩, by linarith⟩

private lemma four_eps_lt_cScaled {T m : ℕ} (hm : 0 < m) {L_plus eps : ℝ} (hL : 0 < L_plus)
    (heps : 0 < eps) {x : Euc T} (hprog : prog x < T) :
    let lam := 2 * 152 * Real.sqrt (m : ℝ) * Real.sqrt eps / L_plus
    4 * eps < ‖gradient (TauCeti.finiteSumObj (cScaled T m L_plus lam)) x‖ ^ 2 := by
  intro lam; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsm_pos := Real.sqrt_pos.2 hm_pos; have hse_pos := Real.sqrt_pos.2 heps
  have hlam_pos : 0 < lam := by positivity
  rw [gradient_finiteSumObj (fun i ↦ diff_cScaled i x), Finset.sum_eq_single ⟨0, hm⟩
    (fun i _ hne ↦ by simp [grad_cScaled, show i.1 ≠ 0 from fun h0 ↦ hne (Fin.ext h0)]) (by simp),
    grad_cScaled]; simp only [↓reduceIte, smul_smul]
  have hcoef : (m : ℝ)⁻¹ * ((Real.sqrt (m : ℝ) * L_plus * lam ^ 2 / 152) * lam⁻¹) =
      2 * Real.sqrt eps := by
    dsimp [lam]; field_simp [hm_pos.ne', hL.ne', hsm_pos.ne', hse_pos.ne']
    rw [Real.sq_sqrt hm_pos.le]
  rw [hcoef, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hprog' : prog (lam⁻¹ • x) < T := by rwa [prog_smul_of_ne_zero (inv_ne_zero hlam_pos.ne')]
  have hgt := lt_mul_of_one_lt_right (by positivity : 0 < 2 * Real.sqrt eps)
    (one_lt_norm_gradient_carmonF_of_prog_lt T _ hprog')
  have hsq := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
  rwa [mul_pow, Real.sq_sqrt heps.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq

section Supermartingale
variable {n m T : ℕ}

private def SlotComp (f : Fin m → Euc T → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n T) (t : ℝ)
    (ω : ℕ → Fin m) (r k : ℕ) : Prop :=
  let st := protocolState f τ A ω k; let act := A k st.2.2
  st.2.1 = r ∧ act.1 ≤ t ∧ (st.1 act.2.1).s_q = true ∧ (st.1 act.2.1).s_t + τ act.2.1 ≤ act.1

private lemma slotComp_uniq {f : Fin m → Euc T → ℝ} {τ : Fin n → ℝ} {A : ProtocolAlg n T} {t : ℝ}
    {ω : ℕ → Fin m} {r k₁ k₂ : ℕ} (h₁ : SlotComp f τ A t ω r k₁) (h₂ : SlotComp f τ A t ω r k₂) :
    k₁ = k₂ := by
  have hlt : ∀ {a b : ℕ}, SlotComp f τ A t ω r a → SlotComp f τ A t ω r b → a < b → False :=
    fun {a b} ha hb hab ↦ by
      set st := protocolState f τ A ω a; set act := A a st.2.2
      have hd := (done_iff f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)).2
        ⟨ha.2.2.1, ha.2.2.2⟩
      have hc1 : (protocolState f τ A ω (a + 1)).2.1 = r + 1 := by
        change (if (compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)).2.2 then
          st.2.1 + 1 else st.2.1) = r + 1; rw [hd]; simp [st, ha.1]
      have hle := comp_mono f τ A ω (Nat.succ_le_of_lt hab)
      dsimp only at hle; rw [hc1, hb.1] at hle; omega
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact False.elim (hlt h₁ h₂ h)
  · rfl
  · exact False.elim (hlt h₂ h₁ h)

private lemma slotComp_congr {f : Fin m → Euc T → ℝ} {τ : Fin n → ℝ} {A : ProtocolAlg n T} {t : ℝ}
    {r k : ℕ} {ω₁ ω₂ : ℕ → Fin m} (hω : ∀ j < r, ω₁ j = ω₂ j) :
    SlotComp f τ A t ω₁ r k ↔ SlotComp f τ A t ω₂ r k := by
  have hdir : ∀ {ωa ωb : ℕ → Fin m}, (∀ j < r, ωa j = ωb j) → SlotComp f τ A t ωa r k →
      SlotComp f τ A t ωb r k := fun hab ha ↦ by
    have hst := pState_congr f τ A hab k (le_of_eq ha.1); unfold SlotComp at ha ⊢; rwa [← hst]
  exact ⟨hdir hω, hdir fun j hj ↦ (hω j hj).symm⟩

private noncomputable def sStep (f : Fin m → Euc T → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n T)
    (t : ℝ) (ω : ℕ → Fin m) (r : ℕ) : Option ℕ :=
  by classical exact if h : ∃ k : ℕ, SlotComp f τ A t ω r k then some (Classical.choose h) else none

private lemma sStep_some_iff {f : Fin m → Euc T → ℝ} {τ : Fin n → ℝ} {A : ProtocolAlg n T} {t : ℝ}
    {ω : ℕ → Fin m} {r k : ℕ} : sStep f τ A t ω r = some k ↔ SlotComp f τ A t ω r k := by
  classical dsimp [sStep]; split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hk ↦ hk ▸ Classical.choose_spec h,
      fun hk ↦ slotComp_uniq (Classical.choose_spec h) hk⟩
  · exact ⟨by simp, fun hk ↦ False.elim (h ⟨k, hk⟩)⟩

private lemma sStep_congr {f : Fin m → Euc T → ℝ} {τ : Fin n → ℝ} {A : ProtocolAlg n T} {t : ℝ}
    {r : ℕ} {ω₁ ω₂ : ℕ → Fin m} (hω : ∀ j < r, ω₁ j = ω₂ j) :
    sStep f τ A t ω₁ r = sStep f τ A t ω₂ r := by
  unfold sStep; rw [funext fun k ↦ propext (slotComp_congr hω : SlotComp f τ A t ω₁ r k ↔ _)]

private noncomputable def tStep (T : ℕ) (t' : ℝ) (tr : ℕ × ℝ × ℕ × ℕ) (psx : ℕ) (tact : ℝ)
    (hit : Bool) : ℕ × ℝ × ℕ × ℕ :=
  if tr.1 < T ∧ tr.1 ≤ psx then
    if tact ≤ tr.2.1 + t' then
      if hit then (tr.1 + 1, tact, tr.2.2.1 + 1, 0) else (tr.1, tr.2.1, tr.2.2.1, tr.2.2.2 + 1)
    else if hit then (tr.1 + 1, tact, tr.2.2.1, 0) else tr
  else tr

private noncomputable def sTrack (f : Fin m → Euc T → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n T)
    (t t' : ℝ) (ω : ℕ → Fin m) : ℕ → ℕ × ℝ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | r + 1 =>
    let prev := sTrack f τ A t t' ω r
    match sStep f τ A t ω r with
    | none => prev
    | some k =>
      let st := protocolState f τ A ω k; let act := A k st.2.2
      tStep T t' prev (prog (st.1 act.2.1).s_x) act.1 ((ω r).1 == 0)

private lemma sTrack_congr (f : Fin m → Euc T → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n T)
    (t t' : ℝ) : ∀ {r : ℕ} {ω₁ ω₂ : ℕ → Fin m}, (∀ j < r, ω₁ j = ω₂ j) →
      sTrack f τ A t t' ω₁ r = sTrack f τ A t t' ω₂ r
  | 0, _, _, _ => rfl
  | r + 1, ω₁, ω₂, hω => by
    have hω' : ∀ j < r, ω₁ j = ω₂ j := fun j hj ↦ hω j (Nat.lt_succ_of_lt hj)
    dsimp only [sTrack]; rw [sTrack_congr f τ A t t' hω', sStep_congr hω']
    cases hs : sStep f τ A t ω₂ r with
    | none => rfl
    | some k =>
      have hst := pState_congr f τ A hω' k
        (le_of_eq ((slotComp_congr hω').2 (sStep_some_iff.1 hs)).1)
      dsimp only; rw [hst, hω r (Nat.lt_succ_self r)]

private lemma sTrack_mono (f : Fin m → Euc T → ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n T)
    (t t' : ℝ) (ω : ℕ → Fin m) : Monotone (fun r ↦ (sTrack f τ A t t' ω r).1) :=
  monotone_nat_of_le_succ fun r ↦ by
    dsimp only [sTrack]; cases sStep f τ A t ω r with
    | none => exact le_rfl
    | some _ => dsimp only [tStep]; split_ifs <;> omega

private lemma zr_prog_le {A : ProtocolAlg n T} (hA : ZeroRespectingAlg A) {k P : ℕ}
    {g : Fin k → Euc T} (hg : ∀ j : Fin k, prog (g j) ≤ P) : prog (A k g).2.2 ≤ P := by
  rw [prog_le_iff]; intro i hi; by_contra hne; obtain ⟨j, hj⟩ := hA.2.2 k g i hne
  exact hj (coord_eq_zero_of_prog_le i ((hg j).trans hi))

private lemma sTrack_step_inv {L_plus lam : ℝ} (τ : Fin n → ℝ) {A : ProtocolAlg n T}
    (hA : ZeroRespectingAlg A) (t t' : ℝ) (ω : ℕ → Fin m) :
    ∀ k : ℕ, protocolTime (cScaled T m L_plus lam) τ A ω k ≤ t →
      let st := protocolState (cScaled T m L_plus lam) τ A ω k
      let tr := sTrack (cScaled T m L_plus lam) τ A t t' ω st.2.1
      tr.2.1 ≤ protocolTime (cScaled T m L_plus lam) τ A ω k ∧
      (∀ j : Fin k, prog (st.2.2 j) ≤ tr.1) ∧
      (∀ w : Fin n, (st.1 w).s_q = true → prog (st.1 w).s_x ≤ tr.1 ∧
        (tr.1 < T → tr.1 ≤ prog (st.1 w).s_x → tr.2.1 ≤ (st.1 w).s_t)) := by
  set f := cScaled T m L_plus lam; intro k; induction k with
  | zero => intro _; exact ⟨le_rfl, fun j ↦ Fin.elim0 j, fun _ hq ↦ by simp [protocolState] at hq⟩
  | succ k ih =>
    intro htk1; have hmono := pTime_mono f τ hA ω (Nat.le_succ k)
    obtain ⟨ihtP, ihG, ihS⟩ := ih (hmono.trans htk1)
    set st := protocolState f τ A ω k; set act := A k st.2.2; set tr := sTrack f τ A t t' ω st.2.1
    have hx_prog : prog act.2.2 ≤ tr.1 := zr_prog_le hA ihG
    set res := compOracleStep f (τ act.2.1) act.1 act.2.2 (st.1 act.2.1) (ω st.2.1)
    by_cases hdone : res.2.2 = true
    · obtain ⟨hsq, hge⟩ := (done_iff _ _ _ _ _ _).1 hdone
      have hc1 : (protocolState f τ A ω (k + 1)).2.1 = st.2.1 + 1 := by
        change (if res.2.2 then st.2.1 + 1 else st.2.1) = st.2.1 + 1; simp [hdone]
      have hres_eq : res = (OracleState.idle T, gradient (f (ω st.2.1)) (st.1 act.2.1).s_x, true) :=
        by dsimp [res, compOracleStep]; simp [hsq, not_lt.2 hge]
      have hsx_le : prog (st.1 act.2.1).s_x ≤ tr.1 := (ihS act.2.1 hsq).1
      have hg_le : prog (gradient (f (ω st.2.1)) (st.1 act.2.1).s_x) ≤
          prog (st.1 act.2.1).s_x + 1 := by
        rw [grad_cScaled]; split_ifs with h0
        · exact (prog_smul_le _ _).trans
            ((prog_gradient_carmonF_le T _).trans (Nat.add_le_add_right (prog_smul_le _ _) 1))
        · simp
      have htr1 : sTrack f τ A t t' ω (st.2.1 + 1) =
          tStep T t' tr (prog (st.1 act.2.1).s_x) act.1 ((ω st.2.1).1 == 0) := by
        dsimp only [sTrack]; rw [sStep_some_iff.2 ⟨rfl, htk1, hsq, hge⟩]
      dsimp only; rw [hc1, htr1]
      set tr' := tStep T t' tr (prog (st.1 act.2.1).s_x) act.1 ((ω st.2.1).1 == 0)
      have hcore : tr.1 ≤ tr'.1 ∧ tr'.2.1 ≤ act.1 ∧ prog res.2.1 ≤ tr'.1 ∧
          ((tr'.1 = tr.1 ∧ tr'.2.1 = tr.2.1) ∨ tr'.1 = tr.1 + 1) := by
        rw [show res.2.1 = gradient (f (ω st.2.1)) (st.1 act.2.1).s_x by rw [hres_eq]]
        dsimp only [tr', tStep]; split_ifs with hfr hqck h0 h0'
        · exact ⟨Nat.le_succ _, le_rfl, hg_le.trans (Nat.add_le_add_right hsx_le 1), Or.inr rfl⟩
        · have : prog (gradient (f (ω st.2.1)) (st.1 act.2.1).s_x) = 0 := by
            simp [f, grad_cScaled, show (ω st.2.1).1 ≠ 0 from fun h ↦ h0 (beq_iff_eq.2 h)]
          exact ⟨le_rfl, ihtP.trans hmono, by omega, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Nat.le_succ _, le_rfl, hg_le.trans (Nat.add_le_add_right hsx_le 1), Or.inr rfl⟩
        · have : prog (gradient (f (ω st.2.1)) (st.1 act.2.1).s_x) = 0 := by
            simp [f, grad_cScaled, show (ω st.2.1).1 ≠ 0 from fun h ↦ h0' (beq_iff_eq.2 h)]
          exact ⟨le_rfl, ihtP.trans hmono, by omega, Or.inl ⟨rfl, rfl⟩⟩
        · refine ⟨le_rfl, ihtP.trans hmono, ?_, Or.inl ⟨rfl, rfl⟩⟩
          by_cases hPT : tr.1 < T
          · have : ¬ tr.1 ≤ prog (st.1 act.2.1).s_x := fun h ↦ hfr ⟨hPT, h⟩
            exact hg_le.trans (by omega)
          · exact (prog_le _).trans (by omega)
      refine ⟨hcore.2.1, fun j ↦ Fin.lastCases (by simpa [protocolState, st, act, res] using
        hcore.2.2.1) (fun j' ↦ by simpa [protocolState] using (ihG j').trans hcore.1) j,
        fun w hq ↦ ?_⟩
      have hupd : (protocolState f τ A ω (k + 1)).1 w = Function.update st.1 act.2.1 res.1 w := rfl
      rw [hupd, show res.1 = OracleState.idle T by rw [hres_eq]] at hq ⊢
      rcases eq_or_ne act.2.1 w with rfl | hne; · simp at hq
      · rw [Function.update_of_ne (Ne.symm hne)] at hq ⊢
        rcases hcore.2.2.2 with ⟨heq1, heq2⟩ | hinc
        · rw [heq1, heq2]; exact ihS w hq
        · exact ⟨(ihS w hq).1.trans hcore.1,
            fun _ hge' ↦ absurd hge' (by have := (ihS w hq).1; omega)⟩
    · have hf : res.2.2 = false := Bool.eq_false_iff.2 hdone
      have hc1 : (protocolState f τ A ω (k + 1)).2.1 = st.2.1 := by
        change (if res.2.2 then st.2.1 + 1 else st.2.1) = st.2.1; simp [hf]
      have hg0 : res.2.1 = 0 := by
        dsimp [res, compOracleStep] at hf ⊢; split_ifs at hf ⊢ <;> simp_all
      dsimp only; rw [hc1]
      refine ⟨ihtP.trans hmono, fun j ↦ Fin.lastCases (by simp [protocolState, st, act, res, hg0])
        (fun j' ↦ by simpa [protocolState] using ihG j') j, fun w hq ↦ ?_⟩
      have hupd : (protocolState f τ A ω (k + 1)).1 w = Function.update st.1 act.2.1 res.1 w := rfl
      rw [hupd] at hq ⊢; rcases eq_or_ne act.2.1 w with hw | hw
      · rw [← hw, Function.update_self] at hq ⊢; dsimp [res, compOracleStep] at hq hf ⊢
        cases hsq : (st.1 act.2.1).s_q
        · simp only [hsq, Bool.not_false, ↓reduceIte] at hq ⊢
          exact ⟨hx_prog, fun _ _ ↦ ihtP.trans hmono⟩
        · simp only [hsq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq hf ⊢
          split_ifs at hq hf ⊢; exact ihS _ hsq
      · rw [Function.update_of_ne (Ne.symm hw)] at hq ⊢; exact ihS w hq

private lemma sum_winCnt_step {f : Fin m → Euc T → ℝ} {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {A : ProtocolAlg n T} (hA : ZeroRespectingAlg A) {ω : ℕ → Fin m} {t₀ t' : ℝ} {k W : ℕ}
    (hW : W ≤ ∑ i : Fin n, winCnt f τ A ω i t₀ t' k)
    (hwin : winStep f τ A ω (A k (protocolState f τ A ω k).2.2).2.1 t₀ t' k) :
    W + 1 ≤ maxCompletions τ t' ∧
      ∀ k' : ℕ, k + 1 ≤ k' → W + 1 ≤ ∑ i : Fin n, winCnt f τ A ω i t₀ t' k' := by
  classical
  have hsum1 : W + 1 ≤ ∑ i : Fin n, winCnt f τ A ω i t₀ t' (k + 1) := by
    simp_rw [winCnt_succ, Finset.sum_add_distrib]
    have : (∑ i : Fin n, if winStep f τ A ω i t₀ t' k then 1 else 0) = 1 := by
      simp [show ∀ i : Fin n, winStep f τ A ω i t₀ t' k ↔
        i = (A k (protocolState f τ A ω k).2.2).2.1 from
        fun i ↦ ⟨fun hc ↦ hc.1.symm, fun hi ↦ hi ▸ hwin⟩]
    omega
  exact ⟨hsum1.trans (Finset.sum_le_sum fun i _ ↦ winCnt_le hτ hA ω i t₀ t' _),
    fun k' hk' ↦ hsum1.trans (Finset.sum_le_sum fun i _ ↦
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk')))⟩

private lemma sTrack_inv {L_plus lam : ℝ} {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {A : ProtocolAlg n T} (hA : ZeroRespectingAlg A) {t t' : ℝ} (ht : 0 ≤ t) (ω : ℕ → Fin m) :
    ∀ r : ℕ, let tr := sTrack (cScaled T m L_plus lam) τ A t t' ω r
      tr.1 ≤ T ∧ tr.2.2.1 ≤ tr.1 ∧ tr.2.1 ≤ t ∧ ((tr.1 - tr.2.2.1 : ℕ) : ℝ) * t' ≤ tr.2.1 ∧
      tr.2.2.2 ≤ maxCompletions τ t' ∧
      ∀ k : ℕ, r ≤ (protocolState (cScaled T m L_plus lam) τ A ω k).2.1 →
        tr.2.2.2 ≤ ∑ i : Fin n, winCnt (cScaled T m L_plus lam) τ A ω i tr.2.1 t' k
  | 0 => by simp [sTrack, ht]
  | r + 1 => by
    set f := cScaled T m L_plus lam
    obtain ⟨hPT, hQP, htP_le, htele, hW_le, hW⟩ := sTrack_inv hτ hA ht ω r
    set tr := sTrack f τ A t t' ω r
    have hstay : tr.1 ≤ T ∧ tr.2.2.1 ≤ tr.1 ∧ tr.2.1 ≤ t ∧
        ((tr.1 - tr.2.2.1 : ℕ) : ℝ) * t' ≤ tr.2.1 ∧ tr.2.2.2 ≤ maxCompletions τ t' ∧
        ∀ k : ℕ, r + 1 ≤ (protocolState f τ A ω k).2.1 →
          tr.2.2.2 ≤ ∑ i : Fin n, winCnt f τ A ω i tr.2.1 t' k :=
      ⟨hPT, hQP, htP_le, htele, hW_le, fun k' hk' ↦ hW k' (Nat.le_of_succ_le hk')⟩
    dsimp only [sTrack]; cases hs : sStep f τ A t ω r with
    | none => exact hstay
    | some k =>
      obtain ⟨hkr_c, hkr_t, hkr_q, hkr_ge⟩ := sStep_some_iff.1 hs
      obtain ⟨_, _, hstepS⟩ := sTrack_step_inv τ hA t t' ω k
        ((pTime_mono f τ hA ω (Nat.le_succ k)).trans hkr_t)
      rw [hkr_c] at hstepS; set st := protocolState f τ A ω k; set act := A k st.2.2; dsimp only
      rw [show sTrack f τ A t t' ω r = tr from rfl, show protocolState f τ A ω k = st from rfl,
        show A k st.2.2 = act from rfl]
      dsimp only [tStep]; split_ifs with hfr hqck h0 h0'
      · dsimp only; have htP_act : tr.2.1 ≤ act.1 := by
          linarith [(hstepS act.2.1 hkr_q).2 hfr.1 hfr.2, hτ act.2.1]
        exact ⟨by omega, by omega, hkr_t, by rw [Nat.succ_sub_succ]; exact htele.trans htP_act,
          Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
      · obtain ⟨hW1, hWsum⟩ := sum_winCnt_step hτ hA (hW k (le_of_eq hkr_c.symm))
          ⟨rfl, hkr_q, hkr_ge, (hstepS act.2.1 hkr_q).2 hfr.1 hfr.2, hqck⟩
        refine ⟨hPT, hQP, htP_le, htele, hW1, fun k' hk' ↦ hWsum k' ?_⟩
        by_contra hlt; have hle := comp_mono f τ A ω (Nat.le_of_lt_succ (not_le.1 hlt))
        dsimp only at hle; rw [hkr_c] at hle; omega
      · dsimp only; refine ⟨by omega, by omega, hkr_t, ?_, Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
        have hsub : ((tr.1 + 1 - tr.2.2.1 : ℕ) : ℝ) = ((tr.1 - tr.2.2.1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show tr.1 + 1 - tr.2.2.1 = (tr.1 - tr.2.2.1) + 1 by omega)
        rw [hsub, add_mul, one_mul]; linarith [not_le.1 hqck]
      · exact hstay
      · exact hstay

private noncomputable def sPot (hm : 0 < m) (L_plus lam : ℝ) (τ : Fin n → ℝ) (A : ProtocolAlg n T)
    (t t' : ℝ) (r : ℕ) (u : Fin r → Fin m) : ℝ :=
  let tr := sTrack (cScaled T m L_plus lam) τ A t t' (padPfx hm u) r
  (2 : ℝ) ^ tr.2.2.1 * (1 + (m : ℝ)⁻¹) ^ ((T - tr.1) * maxCompletions τ t' - tr.2.2.2)

private lemma sPot_step_le (hm : 0 < m) {L_plus lam : ℝ} {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {A : ProtocolAlg n T} (hA : ZeroRespectingAlg A) {t t' : ℝ} (ht : 0 ≤ t) (r : ℕ)
    (u : Fin r → Fin m) :
    (m : ℝ)⁻¹ * ∑ j : Fin m, sPot hm L_plus lam τ A t t' (r + 1) (Fin.snoc u j) ≤
      sPot hm L_plus lam τ A t t' r u := by
  classical
  set f := cScaled T m L_plus lam; set Kw := maxCompletions τ t'
  let M := sPot hm L_plus lam τ A t t'; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hb_ge : (1 : ℝ) ≤ 1 + (m : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
  set ω₀ := padPfx hm u; set tr := sTrack f τ A t t' ω₀ r
  obtain ⟨_, _, _, _, hW_le, hW⟩ := sTrack_inv hτ hA ht ω₀ r
  have hW_le' : tr.2.2.2 ≤ Kw := hW_le
  have hpad : ∀ (j : Fin m) (idx : ℕ), idx < r → padPfx hm (Fin.snoc u j) idx = ω₀ idx :=
    fun j idx hidx ↦ by simp [padPfx, ω₀, hidx, Nat.lt_succ_of_lt hidx, Fin.snoc]
  have havg_le : (∀ j : Fin m, M (r + 1) (Fin.snoc u j) ≤ M r u) →
      (m : ℝ)⁻¹ * ∑ j : Fin m, M (r + 1) (Fin.snoc u j) ≤ M r u := fun hp ↦
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hp j) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul])
  cases hs : sStep f τ A t ω₀ r with
  | none =>
    refine havg_le fun j ↦ ?_; dsimp only [M, sPot]
    have heq : sTrack f τ A t t' (padPfx hm (Fin.snoc u j)) (r + 1) = tr := by
      dsimp only [sTrack]; rw [sTrack_congr f τ A t t' (hpad j), sStep_congr (hpad j), hs]
    rw [heq]
  | some k =>
    obtain ⟨hkr_c, hkr_t, hkr_q, hkr_ge⟩ := sStep_some_iff.1 hs
    set st := protocolState f τ A ω₀ k; set act := A k st.2.2
    have htr_succ : ∀ j : Fin m, sTrack f τ A t t' (padPfx hm (Fin.snoc u j)) (r + 1) =
        tStep T t' tr (prog (st.1 act.2.1).s_x) act.1 (j.1 == 0) := fun j ↦ by
      dsimp only [sTrack]; rw [sTrack_congr f τ A t t' (hpad j), sStep_congr (hpad j), hs]
      have hst_j := pState_congr f τ A (hpad j) k
        (le_of_eq ((slotComp_congr (hpad j)).2 ⟨hkr_c, hkr_t, hkr_q, hkr_ge⟩).1)
      dsimp only; rw [hst_j, show padPfx hm (Fin.snoc u j) r = j by simp [padPfx, Fin.snoc]]
    by_cases hfr : tr.1 < T ∧ tr.1 ≤ prog (st.1 act.2.1).s_x
    · have hPLT := hfr.1
      have hsub : (T - (tr.1 + 1)) * Kw = (T - tr.1) * Kw - Kw := by
        rw [show T - tr.1 = (T - (tr.1 + 1)) + 1 by omega, add_mul, one_mul, Nat.add_sub_cancel]
      by_cases hqck : act.1 ≤ tr.2.1 + t'
      · obtain ⟨_, _, hstepS⟩ := sTrack_step_inv τ hA t t' ω₀ k
          ((pTime_mono f τ hA ω₀ (Nat.le_succ k)).trans hkr_t)
        rw [hkr_c] at hstepS
        have hins_le : tr.2.2.2 + 1 ≤ Kw := (sum_winCnt_step hτ hA (hW k (le_of_eq hkr_c.symm))
          ⟨rfl, hkr_q, hkr_ge, (hstepS act.2.1 hkr_q).2 hfr.1 hfr.2, hqck⟩).1
        set dExp : ℕ := (T - tr.1) * Kw - tr.2.2.2 - 1
        have hKw_le : Kw ≤ (T - tr.1) * Kw := by
          simpa using Nat.mul_le_mul_right Kw (show 1 ≤ T - tr.1 by omega)
        have hd_succ : dExp + 1 = (T - tr.1) * Kw - tr.2.2.2 := by omega
        have hj0 : M (r + 1) (Fin.snoc u ⟨0, hm⟩) ≤
            2 * ((2 : ℝ) ^ tr.2.2.1 * (1 + (m : ℝ)⁻¹) ^ dExp) := by
          dsimp only [M, sPot]; rw [htr_succ ⟨0, hm⟩, show maxCompletions τ t' = Kw from rfl]
          dsimp only [tStep]; simp only [hfr, and_self, hqck, beq_self_eq_true, ↓reduceIte]
          rw [Nat.sub_zero, pow_succ, mul_comm ((2 : ℝ) ^ tr.2.2.1) 2, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hb_ge (by omega)) (by positivity)) (by norm_num)
        have hj_nz : ∀ j : Fin m, j ≠ ⟨0, hm⟩ → M (r + 1) (Fin.snoc u j) =
            (2 : ℝ) ^ tr.2.2.1 * (1 + (m : ℝ)⁻¹) ^ dExp := fun j hj ↦ by
          dsimp only [M, sPot]; rw [htr_succ j]; dsimp only [tStep]
          simp only [hfr, and_self, hqck, beq_false_of_ne (fun h0 ↦ hj (Fin.ext h0)),
            Bool.false_eq_true, ↓reduceIte]; rfl
        have hsum_sp : ∑ j : Fin m, M (r + 1) (Fin.snoc u j) ≤
            ((m : ℝ) + 1) * ((2 : ℝ) ^ tr.2.2.1 * (1 + (m : ℝ)⁻¹) ^ dExp) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)),
            Finset.sum_congr rfl (fun j hj ↦ hj_nz j (Finset.ne_of_mem_erase hj)),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]; linarith [hj0]
        change (m : ℝ)⁻¹ * ∑ j : Fin m, M (r + 1) (Fin.snoc u j) ≤ M r u
        rw [show M r u = (2 : ℝ) ^ tr.2.2.1 * (1 + (m : ℝ)⁻¹) ^ (dExp + 1) by
          dsimp only [M, sPot]; change (2 : ℝ) ^ tr.2.2.1 * _ = _; rw [hd_succ], pow_succ]
        exact (mul_le_mul_of_nonneg_left hsum_sp (by positivity)).trans_eq
          (by field_simp [hm_pos.ne'])
      · refine havg_le fun j ↦ ?_; dsimp only [M, sPot]
        rw [htr_succ j, show maxCompletions τ t' = Kw from rfl]; dsimp only [tStep]
        simp only [hfr, and_self, hqck, ↓reduceIte]; cases (j.1 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl
        · simp only [↓reduceIte]; rw [Nat.sub_zero]
          change _ ≤ (2 : ℝ) ^ tr.2.2.1 * (1 + (m : ℝ)⁻¹) ^ ((T - tr.1) * Kw - tr.2.2.2)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb_ge (by omega)) (by positivity)
    · refine havg_le fun j ↦ ?_
      dsimp only [M, sPot]; rw [htr_succ j]; dsimp only [tStep]; split_ifs; exact le_rfl

private lemma sPot_avg_le (hm : 0 < m) {L_plus lam : ℝ} {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {A : ProtocolAlg n T} (hA : ZeroRespectingAlg A) {t t' : ℝ} (ht : 0 ≤ t) :
    ∀ r : ℕ, ((m ^ r : ℕ) : ℝ)⁻¹ * ∑ u : Fin r → Fin m, sPot hm L_plus lam τ A t t' r u ≤
      (1 + (m : ℝ)⁻¹) ^ (T * maxCompletions τ t')
  | 0 => by simp [Finset.univ_unique, sPot, sTrack]
  | r + 1 => by
    let e : (Fin r → Fin m) × Fin m ≃ (Fin (r + 1) → Fin m) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun v ↦ (Fin.init v, v (Fin.last r))
        left_inv := fun ⟨u, j⟩ ↦ Prod.ext (by ext i; simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])
        right_inv := Fin.snoc_init_self }
    rw [show ∑ v : Fin (r + 1) → Fin m, sPot hm L_plus lam τ A t t' (r + 1) v =
      ∑ u : Fin r → Fin m, ∑ j : Fin m, sPot hm L_plus lam τ A t t' (r + 1) (Fin.snoc u j) by
        rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]; rfl,
      pow_succ, Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ sPot_step_le hm hτ hA ht r u)
      (by positivity)).trans (sPot_avg_le hm hτ hA ht r)

private lemma two_mul_exp_le {T Q : ℕ} (hT : 4 ≤ T) (hQ : 3 * T ≤ 4 * Q) :
    2 * Real.exp ((T : ℝ) / 4) ≤ (2 : ℝ) ^ Q := by
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = 4 + k := ⟨T - 4, by omega⟩
  rw [show (2 * Real.exp (((4 + k : ℕ) : ℝ) / 4)) ^ 4 = 16 * (Real.exp 1) ^ (4 + k) by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      show ((4 : ℕ) : ℝ) * (((4 + k : ℕ) : ℝ) / 4) = ((4 + k : ℕ) : ℝ) * 1 by ring]; norm_num]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le hexp3 _)
    (by norm_num)).trans ((?hmid : (16 : ℝ) * 3 ^ (4 + k) ≤ (2 : ℝ) ^ (3 * (4 + k))).trans
      ((pow_le_pow_right₀ (by norm_num) hQ).trans_eq (by rw [mul_comm, pow_mul])))
  rw [pow_add, mul_add, pow_add, pow_mul (2 : ℝ) 3 k]
  exact (by ring_nf; exact le_rfl : (16 : ℝ) * (3 ^ 4 * 3 ^ k) ≤ 1296 * 3 ^ k).trans
    ((mul_le_mul (by norm_num : (1296 : ℝ) ≤ 4096) (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (3 : ℝ) ≤ 2 ^ 3) k) (by positivity) (by norm_num)).trans_eq (by norm_num))

private lemma cScaled_gt_eps (hn : 0 < n) (hm : 0 < m) (hT : 4 ≤ T) {L_plus eps : ℝ}
    (hL : 0 < L_plus) (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (hmono : Monotone τ) (A : ProtocolAlg n T) (hA : ZeroRespectingAlg A) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_cap : t ≤ (1 / 4 : ℝ) * (T : ℝ) * ((1 / 8 : ℝ) * equilTimeReal hn (m : ℝ) τ)) :
    let lam := 2 * 152 * Real.sqrt (m : ℝ) * Real.sqrt eps / L_plus
    eps < expectedMinGradNormSq (cScaled T m L_plus lam) τ A t := by
  classical intro lam; set f := cScaled T m L_plus lam
  let t' : ℝ := (1 / 8 : ℝ) * equilTimeReal hn (m : ℝ) τ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have ht'_pos : 0 < t' := mul_pos (by norm_num) (equilTimeReal_pos hn hm_pos.le hτ)
  set N := maxCompletions τ t; set Kw := maxCompletions τ t'
  have hKw4 : 4 * Kw ≤ m := four_mul_maxComp_le hn hτ hmono le_rfl
  have hinit : (1 + (m : ℝ)⁻¹) ^ (T * Kw) ≤ Real.exp ((T : ℝ) / 4) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm (1 : ℝ) (m : ℝ)⁻¹).trans_le (Real.add_one_le_exp (m : ℝ)⁻¹)) _).trans
      ((Real.exp_nat_mul _ _).symm.le.trans (Real.exp_le_exp.2 ?_))
    have hKw_le : (Kw : ℝ) ≤ (m : ℝ) / 4 := by
      linarith only [show (4 * Kw : ℝ) ≤ m by exact_mod_cast hKw4]
    rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKw_le (Nat.cast_nonneg T)) (by positivity)).trans_eq
      (by field_simp [hm_pos.ne'])
  have hpot_avg := (sPot_avg_le (T := T) (L_plus := L_plus) (lam := lam) hm hτ hA ht0 N).trans hinit
  let Bad : Finset (Fin N → Fin m) := Finset.univ.filter
    (fun u ↦ T ≤ (sTrack f τ A t t' (padPfx hm u) N).1)
  have hbad_pot : ∀ u ∈ Bad, 2 * Real.exp ((T : ℝ) / 4) ≤ sPot hm L_plus lam τ A t t' N u :=
    fun u hu ↦ by
      have hPT_ge : T ≤ (sTrack f τ A t t' (padPfx hm u) N).1 := (Finset.mem_filter.1 hu).2
      obtain ⟨hPT_le, hQP, htP_le, htele, _, _⟩ := sTrack_inv hτ hA ht0 (padPfx hm u) N
      have hP_eq : (sTrack f τ A t t' (padPfx hm u) N).1 = T := le_antisymm hPT_le hPT_ge
      set Q := (sTrack f τ A t t' (padPfx hm u) N).2.2.1
      have hQ_ge : 3 * T ≤ 4 * Q := by
        rw [hP_eq] at htele
        have h2 := le_of_mul_le_mul_right ((show ((T - Q : ℕ) : ℝ) * t' ≤
          (sTrack f τ A t t' (padPfx hm u) N).2.1 from htele).trans (htP_le.trans ht_cap)) ht'_pos
        rw [Nat.cast_sub (hP_eq ▸ hQP)] at h2
        exact_mod_cast (by linarith only [h2] : (3 * T : ℝ) ≤ 4 * Q)
      rw [show sPot hm L_plus lam τ A t t' N u = (2 : ℝ) ^ Q by
        simp [sPot, f, Q, Nat.sub_eq_zero_of_le hPT_ge]]
      exact two_mul_exp_le hT hQ_ge
  have hmN_pos : (0 : ℝ) < (m ^ N : ℕ) := Nat.cast_pos.2 (Nat.pow_pos hm)
  have hbad_card : 2 * (Bad.card : ℝ) ≤ ((m ^ N : ℕ) : ℝ) := by
    have hsum_bad : (Bad.card : ℝ) * (2 * Real.exp ((T : ℝ) / 4)) ≤
        ((m ^ N : ℕ) : ℝ) * Real.exp ((T : ℝ) / 4) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum hbad_pot).trans ((Finset.sum_le_univ_sum_of_nonneg fun u ↦ by
        dsimp only [sPot]; positivity).trans ((inv_mul_le_iff₀ hmN_pos).1 hpot_avg))
    nlinarith only [hsum_bad, Real.exp_pos ((T : ℝ) / 4)]
  let Good : Finset (Fin N → Fin m) := Finset.univ \ Bad
  have hgood_card : ((m ^ N : ℕ) : ℝ) ≤ 2 * (Good.card : ℝ) := by
    have htot : Good.card + Bad.card = m ^ N := by
      simpa [Good] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad)
    linarith only [hbad_card,
      show (Good.card : ℝ) + (Bad.card : ℝ) = ((m ^ N : ℕ) : ℝ) by exact_mod_cast htot]
  have hgood_min : ∀ u ∈ Good, 4 * eps ≤ minGradNormSqUpTo f τ A t (padPfx hm u) := fun u hu ↦ by
    have hP_lt : (sTrack f τ A t t' (padPfx hm u) N).1 < T := by
      simpa [Bad] using (Finset.mem_sdiff.1 hu).2
    refine le_minGrad ht0 fun k htk ↦ ?_
    have hc_le := worker_completions_le_floor hτ hA (padPfx hm u) htk
    have hstep := sTrack_step_inv τ hA t t' (padPfx hm u) k htk
    exact (four_eps_lt_cScaled hm hL heps ((zr_prog_le hA hstep.2.1).trans
      (sTrack_mono f τ A t t' (padPfx hm u) hc_le) |>.trans_lt hP_lt)).le
  rw [integral_minGradNormSqUpTo_eq hm f hτ hA t]
  have hsum_ge : (Good.card : ℝ) * (4 * eps) ≤
      ∑ u : Fin N → Fin m, minGradNormSqUpTo f τ A t (padPfx hm u) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum hgood_min).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ minGrad_nn f τ A t _)
  refine (lt_two_mul_self heps).trans_le ((le_of_eq (by field_simp [hmN_pos.ne'] :
    2 * eps = ((m ^ N : ℕ) : ℝ)⁻¹ * (((m ^ N : ℕ) : ℝ) * (2 * eps)))).trans ?_)
  exact (mul_le_mul_of_nonneg_left (by nlinarith only [hgood_card, heps]) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hsum_ge (by positivity))

end Supermartingale

/-- First lower bound: when `30000 * √m < δ^0 L_+ / ε`, for any zero-respecting algorithm `A`,
`carmonHardFunc` has expected minimum squared gradient norm `> ε` up to
`(1 / 400000) * (δ^0 L_+ / (√m ε)) * t^*(m, τ)`. -/
theorem theorem_lower_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {L_plus delta0 eps : ℝ} (hL : 0 < L_plus) (hdelta : 0 < delta0) (heps : 0 < eps)
    (hc2 : 30000 * Real.sqrt (m : ℝ) < delta0 * L_plus / eps)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ)
    (A : ProtocolAlg n (carmonHardDim m delta0 L_plus eps)) (hA : ZeroRespectingAlg A) :
    ∃ f : Fin m → EuclideanSpace ℝ (Fin (carmonHardDim m delta0 L_plus eps)) → ℝ,
      InFuncClass m (carmonHardDim m delta0 L_plus eps) delta0 L_plus f ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ (1 / 400000 : ℝ) * (delta0 * L_plus / (Real.sqrt (m : ℝ) * eps)) *
          equilTimeReal hn (m : ℝ) τ → eps < expectedMinGradNormSq f τ A t := by
  refine ⟨carmonHardFunc delta0 L_plus eps, inFuncClass_carmonHardFunc hm hdelta.le hL heps,
    fun t ht0 htle ↦ ?_⟩
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  let X : ℝ := delta0 * L_plus / (7296 * Real.sqrt (m : ℝ) * eps)
  have hX_gt4 : (30000 / 7296 : ℝ) < X := by
    have h1 := (lt_div_iff₀ heps).1 hc2; dsimp [X]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hT_ge4 : 4 ≤ carmonHardDim m delta0 L_plus eps :=
    Nat.le_floor (by dsimp [X] at hX_gt4; linarith)
  have hT_ge : (3 / 4 : ℝ) * X ≤ (carmonHardDim m delta0 L_plus eps : ℝ) := by
    dsimp [carmonHardDim, X] at hX_gt4 ⊢
    linarith [Nat.lt_floor_add_one (delta0 * L_plus / (7296 * Real.sqrt (m : ℝ) * eps))]
  have h1 : (1 / 400000 : ℝ) * (delta0 * L_plus / (Real.sqrt (m : ℝ) * eps)) ≤
      (1 / 32 : ℝ) * ((3 / 4 : ℝ) * X) := by
    dsimp [X]; have : 0 < delta0 * L_plus / (Real.sqrt (m : ℝ) * eps) := by positivity
    rw [show delta0 * L_plus / (7296 * Real.sqrt (m : ℝ) * eps) =
      (1 / 7296 : ℝ) * (delta0 * L_plus / (Real.sqrt (m : ℝ) * eps)) by ring]; linarith
  refine cScaled_gt_eps hn hm hT_ge4 hL heps hτ hmono A hA ht0 (htle.trans ?_)
  exact (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hT_ge (by norm_num)))
    (equilTimeReal_pos hn (Nat.cast_nonneg m) hτ).le).trans_eq (by ring)

end FirstLowerBound

section CombinedLowerBound

/-- Combined lower bound: for `0 < τ_1 ≤ ... ≤ τ_n`, `0 < m`, `0 < L_+`, `0 < δ^0`, and
`0 < ε < (1 / 2) L_+ δ^0`, no zero-respecting algorithm family can reach an `ε`-stationary point
in expectation in time at most `(1 / 800000) * (t^*(m, τ) + (δ^0 L_+ / (√m ε)) * t^*(m, τ))`. -/
theorem thm_lower_bound_simple {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {L_plus delta0 eps : ℝ} (hL : 0 < L_plus) (hdelta : 0 < delta0) (heps : 0 < eps)
    (heps_lt : eps < (1 / 2 : ℝ) * L_plus * delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ)
    (A : ∀ d : ℕ, ProtocolAlg n d) (hA : ∀ d : ℕ, ZeroRespectingAlg (A d)) :
    ∃ (d : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ), InFuncClass m d delta0 L_plus f ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ (1 / 800000 : ℝ) * (equilTimeReal hn (m : ℝ) τ +
        (delta0 * L_plus / (Real.sqrt (m : ℝ) * eps)) * equilTimeReal hn (m : ℝ) τ) →
        eps < expectedMinGradNormSq f τ (A d) t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm; have hsm_pos := Real.sqrt_pos.2 hm_pos
  have heq_pos := equilTimeReal_pos hn hm_pos.le hτ
  by_cases hreg : delta0 * L_plus / eps ≤ 30000 * Real.sqrt (m : ℝ)
  · obtain ⟨f, hf, hbound⟩ :=
      theorem_second_lower_bound hn hm hL hdelta heps heps_lt hτ hmono (A m) (hA m)
    refine ⟨m, f, hf, fun t ht0 htle ↦ hbound t ht0 (htle.trans ?_)⟩
    have : delta0 * L_plus / (Real.sqrt (m : ℝ) * eps) ≤ 30000 := by
      rw [div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ heps).1 hreg]
    nlinarith
  · obtain ⟨f, hf, hbound⟩ := theorem_lower_bound hn hm hL hdelta heps (not_le.1 hreg)
      hτ hmono (A (carmonHardDim m delta0 L_plus eps)) (hA _)
    refine ⟨_, f, hf, fun t ht0 htle ↦ hbound t ht0 (htle.trans ?_)⟩
    have : 30000 < delta0 * L_plus / (Real.sqrt (m : ℝ) * eps) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [(lt_div_iff₀ heps).1 (not_le.1 hreg)]
    nlinarith

/-- Lower bound on `timeComplexityMeasure` over `𝓐_zr` and `𝓕^m_{δ^0, L_+}`. -/
theorem le_timeComplexityMeasure {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {L_plus delta0 eps : ℝ} (hL : 0 < L_plus) (hdelta : 0 < delta0) (heps : 0 < eps)
    (heps_lt : eps < (1 / 2 : ℝ) * L_plus * delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ) :
    ENNReal.ofReal ((1 / 800000 : ℝ) * (equilTimeReal hn (m : ℝ) τ +
        (delta0 * L_plus / (Real.sqrt (m : ℝ) * eps)) * equilTimeReal hn (m : ℝ) τ)) ≤
      timeComplexityMeasure m delta0 L_plus eps τ := by
  dsimp [timeComplexityMeasure]; refine le_iInf₂ fun A hA ↦ ?_
  obtain ⟨d, f, hf, hbound⟩ := thm_lower_bound_simple hn hm hL hdelta heps heps_lt hτ hmono A hA
  refine le_iSup_of_le d (le_iSup₂_of_le f hf (le_iInf₂ fun t ht0 ↦ le_iInf fun hle_eps ↦
    ENNReal.ofReal_le_ofReal ?_))
  by_contra hlt; exact not_lt_of_ge hle_eps (hbound t ht0 (le_of_lt (not_le.1 hlt)))

/-- Minimax time-complexity optimality in the large-scale regime (`(n : ℝ) ≤ √m`). -/
theorem largeScale_minimax_optimality {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : (n : ℝ) ≤ Real.sqrt (m : ℝ)) {L_plus L_minus L_pm delta0 eps : ℝ}
    (hL : 0 < L_plus) (hLm : L_minus ≤ L_plus) (hLpm : L_pm ≤ L_plus)
    (hdelta : 0 < delta0) (heps : 0 < eps) (heps_lt : eps < (1 / 2 : ℝ) * L_plus * delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ) :
    largeScaleTimeBound hn m delta0 L_minus L_pm eps (fun i ↦ ENNReal.ofReal (τ i)) ≤
      307200000 * timeComplexityMeasure m delta0 L_plus eps τ := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m; have hsm_nn := Real.sqrt_nonneg (m : ℝ)
  have hsqrt_le := equilTimeReal_sqrt_le_two_div_sqrt_mul hn hm hlarge hτ
  have heq_m := equilTime_ofReal hn hm_nn hτ; rw [ENNReal.ofReal_natCast] at heq_m
  have heq_sm := equilTime_ofReal hn hsm_nn hτ
  have hcoef_le : 192 * delta0 * max L_minus L_pm / eps ≤ 192 * delta0 * L_plus / eps :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le hLm hLpm) (by positivity)) heps.le
  let LB := (1 / 800000 : ℝ) * (equilTimeReal hn (m : ℝ) τ +
    (delta0 * L_plus / (Real.sqrt (m : ℝ) * eps)) * equilTimeReal hn (m : ℝ) τ)
  have heq_pos := equilTimeReal_pos hn hm_nn hτ; have heq_sm_pos := equilTimeReal_pos hn hsm_nn hτ
  have hreal_ub : 12 * equilTimeReal hn (m : ℝ) τ +
      (192 * delta0 * L_plus / eps) * equilTimeReal hn (Real.sqrt (m : ℝ)) τ ≤ 307200000 * LB := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 192 * delta0 * L_plus / eps)
    have h2 : (192 * delta0 * L_plus / eps) *
        (2 / Real.sqrt (m : ℝ) * equilTimeReal hn (m : ℝ) τ) =
        384 * (delta0 * L_plus / (Real.sqrt (m : ℝ) * eps) * equilTimeReal hn (m : ℝ) τ) := by ring
    dsimp [LB]; linarith
  have hlb := le_timeComplexityMeasure hn hm hL hdelta heps heps_lt hτ hmono
  rw [largeScaleTimeBound_def, heq_m, heq_sm]
  have hstep1 : 12 * ENNReal.ofReal (equilTimeReal hn (m : ℝ) τ) +
      ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
        ENNReal.ofReal (equilTimeReal hn (Real.sqrt (m : ℝ)) τ) ≤
      ENNReal.ofReal (12 * equilTimeReal hn (m : ℝ) τ +
        (192 * delta0 * L_plus / eps) * equilTimeReal hn (Real.sqrt (m : ℝ)) τ) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal 12 = 12 by norm_num, ENNReal.ofReal_mul (by positivity)]; gcongr
  refine hstep1.trans ((ENNReal.ofReal_le_ofReal hreal_ub).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 307200000 = 307200000 by norm_num]
  gcongr

end CombinedLowerBound

end Papers.arxiv_2405_15545
