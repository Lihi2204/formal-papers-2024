module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.MainResults
public import Papers.arxiv_2409_03871.SimulationExample

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dither Frequency Adaptation and Non-$C^1$ Adaptive-Control Instantiations

Proves global state convergence and dither frequency boundedness/convergence under sampled-data
frequency adaptation for `arXiv:2409.03871v1` (*Inferring
Global Exponential Stability Properties using Lie-bracket Approximations (Extended Version)*, Marc
Weber, Bahman Gharesifard, Christian Ebenbauer) under standard Lean axioms, together with
end-to-end instantiations of finite-horizon trajectory approximation, global uniform exponential
stability, and frequency adaptation on the scalar non-$C^1$ adaptive-control system.

## Main declarations

* **Dither frequency adaptation**:
  `Papers.arxiv_2409_03871.esStepTrajectory`,
  `Papers.arxiv_2409_03871.adaptiveSample`,
  `Papers.arxiv_2409_03871.adaptiveState`,
  `Papers.arxiv_2409_03871.adaptiveFreq`,
  `Papers.arxiv_2409_03871.IsAdaptiveSolution`,
  `Papers.arxiv_2409_03871.continuous_adaptiveState`,
  `Papers.arxiv_2409_03871.hasDerivAt_adaptiveFreq`,
  `Papers.arxiv_2409_03871.isAdaptiveSolution_adaptive`,
  `Papers.arxiv_2409_03871.eqOn_adaptive_of_isAdaptiveSolution`,
  `Papers.arxiv_2409_03871.frequency_adaptation`.
* **Scalar non-$C^1$ adaptive-control instantiations**:
  `Papers.arxiv_2409_03871.global_exponential_stability_exampleRepaired`,
  `Papers.arxiv_2409_03871.frequency_adaptation_exampleRepaired`,
  `Papers.arxiv_2409_03871.exampleNonzeroInit`,
  `Papers.arxiv_2409_03871.trajectory_approximation_example_numerical`,
  `Papers.arxiv_2409_03871.global_exponential_stability_example_numerical`,
  `Papers.arxiv_2409_03871.frequency_adaptation_example_numerical`.

## Source correspondence

* `src/lemmata/frequency-adaptation.tex`:
  `\label{lemma:frequency-adaptation}`,
  `\label{eqn:augmented-system:frequency}`.
* `src/sections/proofs/00--proofs.extended.tex`:
  `\label{proof:frequency-adaptation}`.
* `src/sections/simulation-example/`
  `00--simulation-example.extended.tex`: `\label{sec:simulation-example}`,
  `\label{eqn:example-system}`.

## Formalization Notes

* Adaptive-control instantiations use the sign-repaired dither pair `exampleInputRepaired`
  ($(u_1, u_2) = (\cos, \sin)$), which yields $\dot{\bar{x}} = (a - b^2 k)\bar{x}$ and global
  uniform exponential stability whenever $b \neq 0$ and $a / b^2 < k$; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-! ### 3. Global convergence under dither frequency adaptation -/

/-- Global Carathéodory trajectory of `esVectorField f u p ω` from `(ts, xs)` for arbitrary
real frequency parameter `ω` (including nonpositive `ω`). -/
def esStepTrajectory {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω ts : ℝ)
    (xs : EuclideanSpace ℝ (Fin n)) : ℝ → EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (IsGlobalTrajectory (esVectorField f u p ω) ts xs)

/-- Definitional characterization of `esStepTrajectory`. -/
theorem esStepTrajectory_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω ts : ℝ)
    (xs : EuclideanSpace ℝ (Fin n)) :
    esStepTrajectory f u p ω ts xs =
      Classical.epsilon (IsGlobalTrajectory (esVectorField f u p ω) ts xs) := rfl

/-- Discrete sample sequence $(x_k, w_k)$ at sampling instants $t_k = t_0 + k t_f$ for the coupled
frequency-adaptive system with $p_i = 1/2$. -/
def adaptiveSample {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (x₀, w₀)
  | k + 1 =>
    let xw := adaptiveSample f u tf t₀ x₀ w₀ k
    let tk := t₀ + (k : ℝ) * tf
    let tk1 := t₀ + ((k + 1 : ℕ) : ℝ) * tf
    let γ := esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ)) xw.2 tk xw.1
    (γ tk1, xw.2 + ∫ s in tk..tk1, ‖γ s‖ ^ 2)

/-- Initial value of `adaptiveSample` at $k = 0$. -/
@[simp]
theorem adaptiveSample_zero {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) :
    adaptiveSample f u tf t₀ x₀ w₀ 0 = (x₀, w₀) := rfl

/-- One-step recursion of `adaptiveSample` from sample $k$ to $k + 1$. -/
theorem adaptiveSample_succ {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (k : ℕ) :
    adaptiveSample f u tf t₀ x₀ w₀ (k + 1) =
      let xw := adaptiveSample f u tf t₀ x₀ w₀ k
      let tk := t₀ + (k : ℝ) * tf
      let tk1 := t₀ + ((k + 1 : ℕ) : ℝ) * tf
      let γ := esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ)) xw.2 tk xw.1
      (γ tk1, xw.2 + ∫ s in tk..tk1, ‖γ s‖ ^ 2) := rfl

/-- State trajectory $x(t; t_0, x_0)$ of the sampled-data frequency-adaptive system with
$p_i = 1/2$ across $[t_0, \infty)$ (constant equal to $x_0$ for $t < t_0$). -/
def adaptiveState {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if t < t₀ then x₀
  else
    let k := ⌊(t - t₀) / tf⌋₊
    let xw := adaptiveSample f u tf t₀ x₀ w₀ k
    esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ)) xw.2 (t₀ + (k : ℝ) * tf) xw.1 t

/-- Definitional expansion of `adaptiveState` at time `t`. -/
theorem adaptiveState_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (t : ℝ) :
    adaptiveState f u tf t₀ x₀ w₀ t =
      if t < t₀ then x₀
      else
        let k := ⌊(t - t₀) / tf⌋₊
        let xw := adaptiveSample f u tf t₀ x₀ w₀ k
        esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ)) xw.2 (t₀ + (k : ℝ) * tf) xw.1 t := rfl

/-- Dither frequency trajectory $w(t; t_0, w_0) = w_0 + \int_{t_0}^t \|x(s)\|^2 \, ds$ of the
coupled adaptive system. -/
def adaptiveFreq {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (t : ℝ) : ℝ :=
  w₀ + ∫ s in t₀..t, ‖adaptiveState f u tf t₀ x₀ w₀ s‖ ^ 2

/-- Definitional expansion of `adaptiveFreq` at time `t`. -/
theorem adaptiveFreq_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (t : ℝ) :
    adaptiveFreq f u tf t₀ x₀ w₀ t =
      w₀ + ∫ s in t₀..t, ‖adaptiveState f u tf t₀ x₀ w₀ s‖ ^ 2 := rfl

/-- Solution predicate on $[t_0, \infty)$ for the coupled sampled-data frequency-adaptive system
with $p_i = 1/2$. -/
structure IsAdaptiveSolution {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (tf t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (w : ℝ → ℝ) : Prop where
  /-- Continuity of the state trajectory $x$ on $[t_0, \infty)$. -/
  continuousOn_state : ContinuousOn x (Ici t₀)
  /-- Continuity of the frequency trajectory $w$ on $[t_0, \infty)$. -/
  continuousOn_freq : ContinuousOn w (Ici t₀)
  /-- Initial state condition $x(t_0) = x_0$. -/
  state_init : x t₀ = x₀
  /-- Piecewise Carathéodory integral equation on each sampling interval
  $[t_0 + k t_f, t_0 + (k + 1) t_f]$. -/
  state_eq : ∀ (k : ℕ), ∀ t ∈ Icc (t₀ + (k : ℝ) * tf) (t₀ + ((k + 1 : ℕ) : ℝ) * tf),
    x t = x (t₀ + (k : ℝ) * tf) +
      ∫ s in (t₀ + (k : ℝ) * tf)..t,
        esVectorField f u (fun _ ↦ (1 / 2 : ℝ)) (w (t₀ + (k : ℝ) * tf)) s (x s)
  /-- Integrated adaptation law $w(t) = w_0 + \int_{t_0}^t \|x(s)\|^2 \, ds$ on $[t_0, \infty)$. -/
  freq_eq : ∀ t ∈ Ici t₀, w t = w₀ + ∫ s in t₀..t, ‖x s‖ ^ 2

private lemma rpow_half_of_nonpos {w : ℝ} (hw : w ≤ 0) : w ^ (1 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_nonpos hw]
  split_ifs with h1 h2
  · norm_num at h2
  · rfl
  · rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]

private lemma abs_rpow_half_le_max {w M : ℝ} (hw : w ≤ M) :
    |w ^ (1 / 2 : ℝ)| ≤ max M 0 ^ (1 / 2 : ℝ) := by
  rcases le_or_gt w 0 with hle | hgt
  · rw [rpow_half_of_nonpos hle, abs_zero]
    exact Real.rpow_nonneg (le_max_right M 0) _
  · rw [abs_of_nonneg (Real.rpow_nonneg hgt.le _)]
    exact Real.rpow_le_rpow hgt.le (hw.trans (le_max_left M 0)) (by norm_num)

section AdaptiveProofs

variable {n l : ℕ}
  {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {u : Fin l → ℝ → ℝ}

private lemma esVectorField_global_props (p : Fin l → ℝ) {L : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (ω : ℝ) :
    let K := L * (1 + ∑ i : Fin l, |ω ^ p i|)
    0 ≤ K ∧
      (∀ x, Measurable (fun t ↦ esVectorField f u p ω t x)) ∧
      (∀ t, esVectorField f u p ω t 0 = 0) ∧
      (∀ t x y, ‖esVectorField f u p ω t x - esVectorField f u p ω t y‖ ≤ K * ‖x - y‖) := by
  intro K
  refine ⟨mul_nonneg hf.L_pos.le
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)), ?_, ?_, ?_⟩
  · intro x; rw [funext fun t ↦ esVectorField_def f u p ω t x]
    exact (hf.cont_f 0 x).measurable.add (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.mul ((hu.measurable i).comp (measurable_const_mul ω))).smul
        (hf.cont_f i.succ x).measurable)
  · intro t; rw [esVectorField_def, hf.zero_f 0 t, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hf.zero_f i.succ t, smul_zero]
  · intro t x y
    rw [esVectorField_def, esVectorField_def, add_sub_add_comm, ← Finset.sum_sub_distrib]
    have h1 : ‖(f 0 t x - f 0 t y) +
        ∑ i : Fin l, ((ω ^ p i * u i (ω * t)) • f i.succ t x -
          (ω ^ p i * u i (ω * t)) • f i.succ t y)‖ ≤
        ‖f 0 t x - f 0 t y‖ +
          ∑ i : Fin l, ‖(ω ^ p i * u i (ω * t)) • (f i.succ t x - f i.succ t y)‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      simpa [smul_sub] using norm_sum_le Finset.univ
        (fun i : Fin l ↦ (ω ^ p i * u i (ω * t)) • (f i.succ t x - f i.succ t y))
    have hterm : ∀ i : Fin l,
        ‖(ω ^ p i * u i (ω * t)) • (f i.succ t x - f i.succ t y)‖ ≤
          |ω ^ p i| * (L * ‖x - y‖) := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hcoef : |ω ^ p i| * |u i (ω * t)| ≤ |ω ^ p i| * 1 :=
        mul_le_mul_of_nonneg_left (hu.abs_le_one i (ω * t)) (abs_nonneg _)
      exact (mul_le_mul hcoef (hf.lip_f i.succ t x y) (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) zero_le_one)).trans_eq (by ring)
    have hsum : (∑ i : Fin l, ‖(ω ^ p i * u i (ω * t)) • (f i.succ t x - f i.succ t y)‖) ≤
        (∑ i : Fin l, |ω ^ p i|) * (L * ‖x - y‖) :=
      (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.sum_mul _ _ _).symm
    exact h1.trans ((add_le_add (hf.lip_f 0 t x y) hsum).trans_eq (by dsimp only [K]; ring))

private lemma existsUnique_esStepTrajectory (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) (ω ts : ℝ) (xs : EuclideanSpace ℝ (Fin n)) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalTrajectory (esVectorField f u p ω) ts xs γ := by
  rw [assumptionFi_def] at hf; obtain ⟨L, hfL⟩ := hf
  obtain ⟨hK, hmeas, hzero, hlip⟩ := esVectorField_global_props p hu hfL ω
  exact existsUnique_isGlobalTrajectory hK hmeas hzero hlip ts xs

private lemma isGlobalTrajectory_esStepTrajectory (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) (ω ts : ℝ) (xs : EuclideanSpace ℝ (Fin n)) :
    IsGlobalTrajectory (esVectorField f u p ω) ts xs (esStepTrajectory f u p ω ts xs) :=
  Classical.epsilon_spec (existsUnique_esStepTrajectory p hu hf ω ts xs).exists

private lemma esStepTrajectory_eq_esTrajectory (p : Fin l → ℝ)
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω : ℝ} (hω : 0 < ω)
    (ts : ℝ) (xs : EuclideanSpace ℝ (Fin n)) :
    esStepTrajectory f u p ω ts xs = esTrajectory f u p ω ts xs :=
  eq_esTrajectory_of_isGlobalTrajectory p hu hf hω
    (isGlobalTrajectory_esStepTrajectory p hu hf ω ts xs)

private lemma adaptiveState_eq_esStepTrajectory_on_Icc {tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (htf : 0 < tf)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc (t₀ + (k : ℝ) * tf) (t₀ + ((k + 1 : ℕ) : ℝ) * tf)) :
    adaptiveState f u tf t₀ x₀ w₀ t =
      esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ))
        (adaptiveSample f u tf t₀ x₀ w₀ k).2 (t₀ + (k : ℝ) * tf)
        (adaptiveSample f u tf t₀ x₀ w₀ k).1 t := by
  have ht0 : ¬ t < t₀ := by linarith [ht.1, mul_nonneg (Nat.cast_nonneg k) htf.le]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · set tk1 : ℝ := t₀ + ((k + 1 : ℕ) : ℝ) * tf
    rw [adaptiveState_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    have hfl : ⌊(tk1 - t₀) / tf⌋₊ = k + 1 := by
      have heq : (tk1 - t₀) / tf = ((k + 1 : ℕ) : ℝ) := by
        dsimp only [tk1]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ htf.ne']
      rw [heq, Nat.floor_natCast]
    rw [hfl]
    have hinit := isGlobalTrajectory_esStepTrajectory (fun _ ↦ (1 / 2 : ℝ)) hu hf
      (adaptiveSample f u tf t₀ x₀ w₀ (k + 1)).2 tk1
      (adaptiveSample f u tf t₀ x₀ w₀ (k + 1)).1
    rw [isGlobalTrajectory_def] at hinit
    have hval := hinit.2.2 tk1
    rw [intervalIntegral.integral_same, add_zero] at hval
    change esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ))
        (adaptiveSample f u tf t₀ x₀ w₀ (k + 1)).2 tk1
        (adaptiveSample f u tf t₀ x₀ w₀ (k + 1)).1 tk1 = _
    rw [hval, adaptiveSample_succ]
  · rw [adaptiveState_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    have hfl : ⌊(t - t₀) / tf⌋₊ = k := by
      rw [Nat.floor_eq_iff (div_nonneg (by linarith) htf.le)]
      exact ⟨(le_div_iff₀ htf).mpr (by linarith [ht.1]),
        (div_lt_iff₀ htf).mpr (by push_cast at ht_lt; linarith)⟩
    rw [hfl]

/-- Global continuity of `adaptiveState` on `ℝ`. -/
theorem continuous_adaptiveState {tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (htf : 0 < tf)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) :
    Continuous (adaptiveState f u tf t₀ x₀ w₀) := by
  let x := adaptiveState f u tf t₀ x₀ w₀
  have hx_t0 : x t₀ = x₀ := by
    have h0 := adaptiveState_eq_esStepTrajectory_on_Icc hu hf htf t₀ x₀ w₀ 0 (t := t₀)
      ⟨by simp, by simpa using htf.le⟩
    have htr := isGlobalTrajectory_esStepTrajectory (fun _ ↦ (1 / 2 : ℝ)) hu hf w₀ t₀ x₀
    rw [isGlobalTrajectory_def] at htr
    exact h0.trans (by simpa using htr.2.2 t₀)
  have hcont_Iic : ContinuousOn x (Iic t₀) := by
    refine (continuous_const : Continuous fun _ : ℝ ↦ x₀).continuousOn.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs with rfl | hslt
    · exact hx_t0
    · dsimp only [x]; rw [adaptiveState_def]
      split_ifs with hlt
      · rfl
      · exact absurd hslt hlt
  have hcont_N : ∀ N : ℕ, ContinuousOn x (Icc t₀ (t₀ + (N : ℝ) * tf)) := by
    intro N; induction N with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, Icc_self]
        exact continuousOn_singleton x t₀
    | succ N ih =>
        have htr := isGlobalTrajectory_esStepTrajectory (fun _ ↦ (1 / 2 : ℝ)) hu hf
          (adaptiveSample f u tf t₀ x₀ w₀ N).2 (t₀ + (N : ℝ) * tf)
          (adaptiveSample f u tf t₀ x₀ w₀ N).1
        rw [isGlobalTrajectory_def] at htr
        have hstep : ContinuousOn x
            (Icc (t₀ + (N : ℝ) * tf) (t₀ + ((N + 1 : ℕ) : ℝ) * tf)) :=
          htr.1.continuousOn.congr fun s hs ↦
            adaptiveState_eq_esStepTrajectory_on_Icc hu hf htf t₀ x₀ w₀ N hs
        have ha : t₀ ≤ t₀ + (N : ℝ) * tf :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) htf.le)
        have hb : t₀ + (N : ℝ) * tf ≤ t₀ + ((N + 1 : ℕ) : ℝ) * tf := by push_cast; linarith
        rw [← Icc_union_Icc_eq_Icc ha hb]
        exact ih.union_of_isClosed hstep isClosed_Icc isClosed_Icc
  rw [continuous_iff_continuousAt]; intro t
  set N : ℕ := ⌊(max t t₀ - t₀) / tf⌋₊ + 1
  have htN : t < t₀ + (N : ℝ) * tf := by
    have hmul := (div_lt_iff₀ htf).mp (Nat.lt_floor_add_one ((max t t₀ - t₀) / tf))
    dsimp only [N]; push_cast; linarith [le_max_left t t₀]
  have ht0N : t₀ ≤ t₀ + (N : ℝ) * tf :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) htf.le)
  have hcont_IicN : ContinuousOn x (Iic (t₀ + (N : ℝ) * tf)) := by
    rw [← Iic_union_Icc_eq_Iic ht0N]
    exact hcont_Iic.union_of_isClosed (hcont_N N) isClosed_Iic isClosed_Icc
  exact hcont_IicN.continuousAt (Iic_mem_nhds htN)

/-- Differentiability of `adaptiveFreq`: $\dot{w}(t) = \|x(t)\|^2$ for every $t \in \mathbb{R}$
(in particular for all $t > t_0$). -/
theorem hasDerivAt_adaptiveFreq {tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (htf : 0 < tf)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (t : ℝ) :
    HasDerivAt (adaptiveFreq f u tf t₀ x₀ w₀) (‖adaptiveState f u tf t₀ x₀ w₀ t‖ ^ 2) t := by
  have hsq_cont : Continuous (fun s ↦ ‖adaptiveState f u tf t₀ x₀ w₀ s‖ ^ 2) :=
    (continuous_adaptiveState hu hf htf t₀ x₀ w₀).norm.pow 2
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hsq_cont.intervalIntegrable t₀ t)
    (hsq_cont.stronglyMeasurableAtFilter volume (𝓝 t))
    hsq_cont.continuousAt
  rw [funext (adaptiveFreq_def f u tf t₀ x₀ w₀)]
  simpa using hd.const_add w₀

private lemma adaptiveSample_eq_state_freq {tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (htf : 0 < tf)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) (k : ℕ) :
    adaptiveSample f u tf t₀ x₀ w₀ k =
      (adaptiveState f u tf t₀ x₀ w₀ (t₀ + (k : ℝ) * tf),
        adaptiveFreq f u tf t₀ x₀ w₀ (t₀ + (k : ℝ) * tf)) := by
  have hsq_int : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ ‖adaptiveState f u tf t₀ x₀ w₀ s‖ ^ 2) volume a b :=
    fun a b ↦ ((continuous_adaptiveState hu hf htf t₀ x₀ w₀).norm.pow 2).intervalIntegrable a b
  have hx_tk : ∀ m : ℕ, adaptiveState f u tf t₀ x₀ w₀ (t₀ + (m : ℝ) * tf) =
      (adaptiveSample f u tf t₀ x₀ w₀ m).1 := fun m ↦ by
    have h0 := adaptiveState_eq_esStepTrajectory_on_Icc hu hf htf t₀ x₀ w₀ m
      ⟨le_rfl, by push_cast; linarith⟩
    have htr := isGlobalTrajectory_esStepTrajectory (fun _ ↦ (1 / 2 : ℝ)) hu hf
      (adaptiveSample f u tf t₀ x₀ w₀ m).2 (t₀ + (m : ℝ) * tf)
      (adaptiveSample f u tf t₀ x₀ w₀ m).1
    rw [isGlobalTrajectory_def] at htr
    exact h0.trans (by simpa using htr.2.2 (t₀ + (m : ℝ) * tf))
  induction k with
  | zero =>
      refine Prod.ext ?_ ?_
      · simpa using (hx_tk 0).symm
      · simp [adaptiveFreq_def]
  | succ k ih =>
      refine Prod.ext (hx_tk (k + 1)).symm ?_
      set tk : ℝ := t₀ + (k : ℝ) * tf
      set tk1 : ℝ := t₀ + ((k + 1 : ℕ) : ℝ) * tf
      have htk_le : tk ≤ tk1 := by dsimp only [tk, tk1]; push_cast; linarith
      have h2_ih : (adaptiveSample f u tf t₀ x₀ w₀ k).2 = adaptiveFreq f u tf t₀ x₀ w₀ tk :=
        congrArg Prod.snd ih
      rw [adaptiveSample_succ]; dsimp only
      have hcongr : EqOn
          (fun s ↦ ‖esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ))
            (adaptiveSample f u tf t₀ x₀ w₀ k).2 tk
            (adaptiveSample f u tf t₀ x₀ w₀ k).1 s‖ ^ 2)
          (fun s ↦ ‖adaptiveState f u tf t₀ x₀ w₀ s‖ ^ 2) (uIcc tk tk1) := by
        rw [uIcc_of_le htk_le]; intro s hs; dsimp only
        rw [adaptiveState_eq_esStepTrajectory_on_Icc hu hf htf t₀ x₀ w₀ k hs]
      change (adaptiveSample f u tf t₀ x₀ w₀ k).2 +
          (∫ s in tk..tk1, ‖esStepTrajectory f u (fun _ ↦ (1 / 2 : ℝ))
            (adaptiveSample f u tf t₀ x₀ w₀ k).2 tk
            (adaptiveSample f u tf t₀ x₀ w₀ k).1 s‖ ^ 2) =
        adaptiveFreq f u tf t₀ x₀ w₀ tk1
      rw [intervalIntegral.integral_congr hcongr, h2_ih, adaptiveFreq_def, adaptiveFreq_def,
        add_assoc, intervalIntegral.integral_add_adjacent_intervals (hsq_int t₀ tk)
          (hsq_int tk tk1)]

/-- The constructed pair `(adaptiveState, adaptiveFreq)` satisfies `IsAdaptiveSolution` on
`Ici t₀`. -/
theorem isAdaptiveSolution_adaptive {tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (htf : 0 < tf)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) :
    IsAdaptiveSolution f u tf t₀ x₀ w₀
      (adaptiveState f u tf t₀ x₀ w₀) (adaptiveFreq f u tf t₀ x₀ w₀) where
  continuousOn_state := (continuous_adaptiveState hu hf htf t₀ x₀ w₀).continuousOn
  continuousOn_freq :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_adaptiveFreq hu hf htf t₀ x₀ w₀ t).continuousAt).continuousOn
  state_init := by
    simpa using (congrArg Prod.fst (adaptiveSample_eq_state_freq hu hf htf t₀ x₀ w₀ 0)).symm
  state_eq k t ht := by
    set tk : ℝ := t₀ + (k : ℝ) * tf
    have h_eq := adaptiveSample_eq_state_freq hu hf htf t₀ x₀ w₀ k
    have hx_k : (adaptiveSample f u tf t₀ x₀ w₀ k).1 = adaptiveState f u tf t₀ x₀ w₀ tk :=
      congrArg Prod.fst h_eq
    have hw_k : (adaptiveSample f u tf t₀ x₀ w₀ k).2 = adaptiveFreq f u tf t₀ x₀ w₀ tk :=
      congrArg Prod.snd h_eq
    have htr := isGlobalTrajectory_esStepTrajectory (fun _ ↦ (1 / 2 : ℝ)) hu hf
      (adaptiveSample f u tf t₀ x₀ w₀ k).2 tk (adaptiveSample f u tf t₀ x₀ w₀ k).1
    rw [isGlobalTrajectory_def] at htr
    rw [adaptiveState_eq_esStepTrajectory_on_Icc hu hf htf t₀ x₀ w₀ k ht, htr.2.2 t, ← hx_k]
    congr 1; refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht.1]; intro s hs; dsimp only
    rw [← hw_k,
      adaptiveState_eq_esStepTrajectory_on_Icc hu hf htf t₀ x₀ w₀ k ⟨hs.1, hs.2.trans ht.2⟩]
  freq_eq t _ := adaptiveFreq_def f u tf t₀ x₀ w₀ t

/-- Uniqueness of solutions to the coupled sampled-data frequency-adaptive system on `Ici t₀`. -/
theorem eqOn_adaptive_of_isAdaptiveSolution {tf t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {w₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (htf : 0 < tf)
    (hsol : IsAdaptiveSolution f u tf t₀ x₀ w₀ x w) :
    EqOn x (adaptiveState f u tf t₀ x₀ w₀) (Ici t₀) ∧
      EqOn w (adaptiveFreq f u tf t₀ x₀ w₀) (Ici t₀) := by
  have had := isAdaptiveSolution_adaptive hu hf htf t₀ x₀ w₀
  rw [assumptionFi_def] at hf; obtain ⟨L, hfL⟩ := hf
  have hind : ∀ k : ℕ,
      EqOn x (adaptiveState f u tf t₀ x₀ w₀) (Icc t₀ (t₀ + (k : ℝ) * tf)) ∧
        w (t₀ + (k : ℝ) * tf) = adaptiveFreq f u tf t₀ x₀ w₀ (t₀ + (k : ℝ) * tf) := by
    intro k; induction k with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine ⟨fun s hs ↦ ?_, ?_⟩
        · rw [hs.2.antisymm hs.1, hsol.state_init, had.state_init]
        · rw [hsol.freq_eq t₀ (le_rfl : t₀ ∈ Ici t₀), had.freq_eq t₀ (le_rfl : t₀ ∈ Ici t₀),
            intervalIntegral.integral_same, intervalIntegral.integral_same]
    | succ k ih =>
        set tk : ℝ := t₀ + (k : ℝ) * tf
        set tk1 : ℝ := t₀ + ((k + 1 : ℕ) : ℝ) * tf
        have ht0_tk : t₀ ≤ tk := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) htf.le)
        have htk_tk1 : tk ≤ tk1 := by dsimp only [tk, tk1]; push_cast; linarith
        have hxk : x tk = adaptiveState f u tf t₀ x₀ w₀ tk := ih.1 ⟨ht0_tk, le_rfl⟩
        have hwk : w tk = adaptiveFreq f u tf t₀ x₀ w₀ tk := ih.2
        obtain ⟨hK, hmeas, hzero, hlip⟩ := esVectorField_global_props (fun _ ↦ (1 / 2 : ℝ)) hu
          hfL (adaptiveFreq f u tf t₀ x₀ w₀ tk)
        have hCL : ODE.IsCaratheodoryLipschitzOn
            (esVectorField f u (fun _ ↦ (1 / 2 : ℝ)) (adaptiveFreq f u tf t₀ x₀ w₀ tk))
            tk tk1 (fun _ ↦ _) :=
          ⟨htk_tk1, integrableOn_const measure_Icc_lt_top.ne,
            Filter.Eventually.of_forall fun _ ↦ hK, fun y ↦ (hmeas y).aestronglyMeasurable,
            by simp_rw [hzero]; exact integrableOn_zero, Filter.Eventually.of_forall hlip⟩
        have heq1 := hCL.eqOn_forwardSol_of_eq_add_intervalIntegral
          (x₀ := adaptiveState f u tf t₀ x₀ w₀ tk)
          (hsol.continuousOn_state.mono fun s hs ↦ ht0_tk.trans hs.1)
          fun s hs ↦ by rw [← hxk, ← hwk]; exact hsol.state_eq k s hs
        have heq2 := hCL.eqOn_forwardSol_of_eq_add_intervalIntegral
          (x₀ := adaptiveState f u tf t₀ x₀ w₀ tk)
          (had.continuousOn_state.mono fun s hs ↦ ht0_tk.trans hs.1)
          fun s hs ↦ had.state_eq k s hs
        have heq_full : EqOn x (adaptiveState f u tf t₀ x₀ w₀) (Icc t₀ tk1) := fun s hs ↦ by
          rcases le_total s tk with hle | hge
          · exact ih.1 ⟨hs.1, hle⟩
          · exact (heq1 ⟨hge, hs.2⟩).trans (heq2 ⟨hge, hs.2⟩).symm
        have ht0_tk1 : t₀ ≤ tk1 := ht0_tk.trans htk_tk1
        refine ⟨heq_full, ?_⟩
        rw [hsol.freq_eq tk1 ht0_tk1, had.freq_eq tk1 ht0_tk1]
        congr 1; refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le ht0_tk1]; intro s hs; dsimp only; rw [heq_full hs]
  have hx_all : EqOn x (adaptiveState f u tf t₀ x₀ w₀) (Ici t₀) := fun t ht ↦ by
    set k : ℕ := ⌊(t - t₀) / tf⌋₊ + 1
    have hlt := (div_lt_iff₀ htf).mp (Nat.lt_floor_add_one ((t - t₀) / tf))
    exact (hind k).1 ⟨ht, by dsimp only [k]; push_cast; linarith⟩
  refine ⟨hx_all, fun t ht ↦ ?_⟩
  rw [hsol.freq_eq t ht, had.freq_eq t ht]
  congr 1; refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le ht]; intro s hs; dsimp only; rw [hx_all hs.1]

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ m ∈ Finset.range N, r ^ m) ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ m ∈ Finset.range N, r ^ m) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  calc (∑ m ∈ Finset.range N, r ^ m)
    _ = ((∑ m ∈ Finset.range N, r ^ m) * (1 - r)) * (1 - r)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ h1r.ne', mul_one]
    _ ≤ 1 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hr0 N])
        (inv_nonneg.mpr h1r.le)
    _ = (1 - r)⁻¹ := one_mul _

/-- Global state convergence to `0`, frequency boundedness, and asymptotic convergence of the
dither frequency for the sampled-data coupled system with $p_i = 1/2$ from any initial state `x₀`
and any initial frequency `w₀ : ℝ`. -/
theorem frequency_adaptation {barAlpha barBeta tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f)
    (hAlpha : 1 ≤ barAlpha) (hBeta : 0 < barBeta)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ), t₀ ≤ t →
      ‖lbsTrajectory f u (fun _ ↦ (1 / 2 : ℝ)) t₀ x₀ t‖ ≤
        barAlpha * ‖x₀‖ * Real.exp (-barBeta * (t - t₀)))
    (htf : 0 < tf) (hD_ex : ∃ D > 0, barAlpha * Real.exp (-barBeta * tf) + D < 1)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ : ℝ) :
    Tendsto (fun t ↦ ‖adaptiveState f u tf t₀ x₀ w₀ t‖) atTop (𝓝 0) ∧
      BddAbove (adaptiveFreq f u tf t₀ x₀ w₀ '' Ici t₀) ∧
      ∃ wLim : ℝ, Tendsto (adaptiveFreq f u tf t₀ x₀ w₀) atTop (𝓝 wLim) := by
  let ph : Fin l → ℝ := fun _ ↦ 1 / 2
  have hph_mem : ∀ i : Fin l, ph i ∈ Ioo (0 : ℝ) 1 := fun _ ↦ by dsimp only [ph]; norm_num
  have hph_pi : AssumptionPi f u ph := by
    rw [assumptionPi_def]; intro i j hij; dsimp only [ph] at hij; norm_num at hij
  have hph_3 : ThirdOrderCondition f ph :=
    (hasSubQuadraticTriplePowers_of_lt_two_thirds (p := ph) fun _ ↦ by
      dsimp only [ph]; norm_num).thirdOrderCondition f
  have hf_ex : AssumptionFi f := hf
  rw [assumptionFi_def] at hf; obtain ⟨L, hfL⟩ := hf
  obtain ⟨D, hD, hq⟩ := hD_ex
  let x := adaptiveState f u tf t₀ x₀ w₀
  let w := adaptiveFreq f u tf t₀ x₀ w₀
  have hx_cont : Continuous x := continuous_adaptiveState hu hf_ex htf t₀ x₀ w₀
  have hsq_int : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ ‖x s‖ ^ 2) volume a b :=
    fun a b ↦ (hx_cont.norm.pow 2).intervalIntegrable a b
  have hw_sub : ∀ a b : ℝ, w b - w a = ∫ s in a..b, ‖x s‖ ^ 2 := fun a b ↦ by
    dsimp only [w]; rw [adaptiveFreq_def, adaptiveFreq_def, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (hsq_int t₀ a) (hsq_int a b)]; ring
  have hw_mono : MonotoneOn w (Ici t₀) := fun a _ b _ hab ↦ by
    linarith [hw_sub a b, intervalIntegral.integral_nonneg (μ := volume) hab
      fun s _ ↦ sq_nonneg ‖x s‖]
  let tk : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * tf
  have htk_mem : ∀ k : ℕ, tk k ∈ Ici t₀ := fun k ↦
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) htf.le)
  have htk_mono : Monotone tk := fun a b hab ↦ by dsimp only [tk]; gcongr
  set q : ℝ := barAlpha * Real.exp (-barBeta * tf) + D
  have hAlpha_pos : 0 < barAlpha := zero_lt_one.trans_le hAlpha
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hbdd : BddAbove (w '' Ici t₀) := by
    by_contra hnot_bdd
    set ωStar : ℝ := omegaStar ph L barAlpha D tf
    have hex_gt : ∃ t₁ ∈ Ici t₀, ωStar < w t₁ := by
      by_contra hle_all; push Not at hle_all
      exact hnot_bdd ⟨ωStar, by rintro _ ⟨t, ht, rfl⟩; exact hle_all t ht⟩
    obtain ⟨t₁, ht₁, hω_lt_t₁⟩ := hex_gt
    set kS : ℕ := ⌊(t₁ - t₀) / tf⌋₊ + 1
    have ht₁_le_kS : t₁ ≤ tk kS := by
      have := (div_lt_iff₀ htf).mp (Nat.lt_floor_add_one ((t₁ - t₀) / tf))
      dsimp only [tk, kS]; push_cast; linarith
    have hω_lt_m : ∀ m : ℕ, ωStar < w (tk (kS + m)) := fun m ↦
      (hω_lt_t₁.trans_le (hw_mono ht₁ (htk_mem kS) ht₁_le_kS)).trans_le
        (hw_mono (htk_mem kS) (htk_mem (kS + m)) (htk_mono (Nat.le_add_right kS m)))
    have hx_on_m : ∀ (m : ℕ) {s : ℝ}, s ∈ Icc (tk (kS + m)) (tk (kS + m + 1)) →
        x s = esTrajectory f u ph (w (tk (kS + m))) (tk (kS + m)) (x (tk (kS + m))) s := by
      intro m s hs
      have hωm_pos : 0 < w (tk (kS + m)) := (omegaStar_pos ph L barAlpha D tf).trans (hω_lt_m m)
      have h_eq := adaptiveSample_eq_state_freq hu hf_ex htf t₀ x₀ w₀ (kS + m)
      have h1 := adaptiveState_eq_esStepTrajectory_on_Icc hu hf_ex htf t₀ x₀ w₀ (kS + m) hs
      dsimp only [x, w, tk, ph]
      rw [h1, congrArg Prod.fst h_eq, congrArg Prod.snd h_eq,
        esStepTrajectory_eq_esTrajectory (fun _ ↦ (1 / 2 : ℝ)) hu hf_ex hωm_pos]
    have hdecay : ∀ m : ℕ, ‖x (tk (kS + m))‖ ≤ q ^ m * ‖x (tk kS)‖ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          have hs_mem : tk (kS + (m + 1)) ∈ Icc (tk (kS + m)) (tk (kS + m + 1)) :=
            ⟨by dsimp only [tk]; push_cast; linarith,
              le_of_eq (by dsimp only [tk]; push_cast; ring)⟩
          have htk_eq : tk (kS + (m + 1)) = tk (kS + m) + tf := by
            dsimp only [tk]; push_cast; ring
          rw [hx_on_m m hs_mem, htk_eq]
          have hstep := norm_esTrajectory_step_le hu hfL hph_mem hph_pi hph_3 hAlpha hBeta
            hlbs htf hD (hω_lt_m m) (tk (kS + m)) (x (tk (kS + m))) ⟨by linarith, le_rfl⟩
          rw [add_sub_cancel_left] at hstep
          exact hstep.trans ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq
            (by rw [pow_succ', mul_assoc]))
    set C_sq : ℝ := (barAlpha + D) ^ 2 * ‖x (tk kS)‖ ^ 2
    have hC_sq_nn : 0 ≤ C_sq := by dsimp only [C_sq]; positivity
    have hint_m : ∀ m : ℕ,
        (∫ s in tk (kS + m)..tk (kS + m + 1), ‖x s‖ ^ 2) ≤ tf * C_sq * (q ^ 2) ^ m := by
      intro m
      have htk_le : tk (kS + m) ≤ tk (kS + m + 1) := by dsimp only [tk]; push_cast; linarith
      have htk_diff : tk (kS + m + 1) - tk (kS + m) = tf := by dsimp only [tk]; push_cast; ring
      have hpt : ∀ s ∈ Icc (tk (kS + m)) (tk (kS + m + 1)),
          ‖x s‖ ^ 2 ≤ C_sq * (q ^ 2) ^ m := fun s hs ↦ by
        have htk_tf : tk (kS + m + 1) = tk (kS + m) + tf := by dsimp only [tk]; push_cast; ring
        have hstep := norm_esTrajectory_step_le hu hfL hph_mem hph_pi hph_3 hAlpha hBeta
          hlbs htf hD (hω_lt_m m) (tk (kS + m)) (x (tk (kS + m))) ⟨hs.1, htk_tf ▸ hs.2⟩
        rw [← hx_on_m m hs] at hstep
        have hexp_le : Real.exp (-barBeta * (s - tk (kS + m))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have hfac : barAlpha * Real.exp (-barBeta * (s - tk (kS + m))) + D ≤ barAlpha + D := by
          linarith [mul_le_mul_of_nonneg_left hexp_le hAlpha_pos.le]
        have hnorm_le := hstep.trans (mul_le_mul hfac (hdecay m) (norm_nonneg _) (by positivity))
        refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]; dsimp only [C_sq]; ring
      have hmono_int := intervalIntegral.integral_mono_on htk_le
        (hsq_int _ _) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, htk_diff] at hmono_int
      exact hmono_int.trans_eq (by ring)
    have hq2_lt : q ^ 2 < 1 := by nlinarith
    set M_ub : ℝ := w (tk kS) + tf * C_sq * (1 - q ^ 2)⁻¹
    have hw_kSN_le : ∀ N : ℕ, w (tk (kS + N)) ≤ M_ub := fun N ↦ by
      have htel : w (tk (kS + N)) - w (tk kS) =
          ∑ m ∈ Finset.range N, ∫ s in tk (kS + m)..tk (kS + m + 1), ‖x s‖ ^ 2 := by
        induction N with
        | zero => simp
        | succ N ih =>
            rw [Finset.sum_range_succ, ← hw_sub (tk (kS + N)) (tk (kS + N + 1)),
              show kS + (N + 1) = kS + N + 1 by omega]; linarith
      have hsum_le : (∑ m ∈ Finset.range N, ∫ s in tk (kS + m)..tk (kS + m + 1), ‖x s‖ ^ 2) ≤
          tf * C_sq * (1 - q ^ 2)⁻¹ :=
        (Finset.sum_le_sum fun m _ ↦ hint_m m).trans
          ((Finset.mul_sum _ _ (tf * C_sq)).symm.le.trans
            ((mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub (sq_nonneg q) hq2_lt N)
              (mul_nonneg htf.le hC_sq_nn)).trans_eq (by ring)))
      dsimp only [M_ub]; linarith
    refine hnot_bdd ⟨M_ub, ?_⟩; rintro _ ⟨t, ht, rfl⟩
    set N : ℕ := ⌊(t - t₀) / tf⌋₊ + 1
    have ht_le_N : t ≤ tk N := by
      have := (div_lt_iff₀ htf).mp (Nat.lt_floor_add_one ((t - t₀) / tf))
      dsimp only [tk, N]; push_cast; linarith
    exact (hw_mono ht (htk_mem (kS + N))
      (ht_le_N.trans (htk_mono (Nat.le_add_left N kS)))).trans (hw_kSN_le N)
  let wc : ℝ → ℝ := fun t ↦ w (max t t₀)
  have hwc_mono : Monotone wc := fun a b hab ↦
    hw_mono (le_max_right a t₀) (le_max_right b t₀) (max_le_max_right t₀ hab)
  have hwc_bdd : BddAbove (range wc) := by
    refine hbdd.mono ?_; rintro _ ⟨t, rfl⟩; exact ⟨max t t₀, le_max_right t t₀, rfl⟩
  set wLim : ℝ := ⨆ t, wc t
  have hw_tend : Tendsto w atTop (𝓝 wLim) :=
    (tendsto_atTop_ciSup hwc_mono hwc_bdd).congr'
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; dsimp only [wc]; rw [max_eq_left ht])
  have hw_le_lim : ∀ t ∈ Ici t₀, w t ≤ wLim := fun t ht ↦ by
    have hle : wc t ≤ wLim := le_ciSup hwc_bdd t
    dsimp only [wc] at hle; rwa [max_eq_left ht] at hle
  set K_uf : ℝ := L * (1 + (l : ℝ) * max wLim 0 ^ (1 / 2 : ℝ))
  have hK_uf_nn : 0 ≤ K_uf := by
    have := hfL.L_pos.le
    have := Real.rpow_nonneg (le_max_right wLim 0) (1 / 2 : ℝ)
    dsimp only [K_uf]; positivity
  have hvf_le : ∀ (k : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ‖esVectorField f u ph (w (tk k)) s y‖ ≤ K_uf * ‖y‖ := fun k s y ↦ by
    have hrp_le : |w (tk k) ^ (1 / 2 : ℝ)| ≤ max wLim 0 ^ (1 / 2 : ℝ) :=
      abs_rpow_half_le_max (hw_le_lim (tk k) (htk_mem k))
    have hterm : ∀ i : Fin l,
        ‖(w (tk k) ^ ph i * u i (w (tk k) * s)) • f i.succ s y‖ ≤
          max wLim 0 ^ (1 / 2 : ℝ) * (L * ‖y‖) := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]; dsimp only [ph]
      have hcoef : |w (tk k) ^ (1 / 2 : ℝ)| * |u i (w (tk k) * s)| ≤
          max wLim 0 ^ (1 / 2 : ℝ) * 1 :=
        mul_le_mul hrp_le (hu.abs_le_one i _) (abs_nonneg _)
          (Real.rpow_nonneg (le_max_right wLim 0) _)
      exact (mul_le_mul hcoef (hfL.norm_f_le i.succ s y) (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (le_max_right wLim 0) _) zero_le_one)).trans_eq (by ring)
    have hsum : (∑ i : Fin l, ‖(w (tk k) ^ ph i * u i (w (tk k) * s)) • f i.succ s y‖) ≤
        (l : ℝ) * (max wLim 0 ^ (1 / 2 : ℝ) * (L * ‖y‖)) :=
      (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [esVectorField_def]
    exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))).trans
      ((add_le_add (hfL.norm_f_le 0 s y) hsum).trans_eq (by dsimp only [K_uf]; ring))
  have hx_sq_le_step : ∀ (k : ℕ) {t : ℝ}, t ∈ Icc (tk k) (tk (k + 1)) →
      ‖x t‖ ^ 2 ≤ (Real.exp (2 * K_uf * tf) / tf) * (w (tk (k + 1)) - w (tk k)) := by
    intro k t ht
    have hwk_eq : (adaptiveSample f u tf t₀ x₀ w₀ k).2 = w (tk k) :=
      congrArg Prod.snd (adaptiveSample_eq_state_freq hu hf_ex htf t₀ x₀ w₀ k)
    let γ := esStepTrajectory f u ph (adaptiveSample f u tf t₀ x₀ w₀ k).2 (tk k)
      (adaptiveSample f u tf t₀ x₀ w₀ k).1
    have hγ_tr := isGlobalTrajectory_esStepTrajectory ph hu hf_ex
      (adaptiveSample f u tf t₀ x₀ w₀ k).2 (tk k) (adaptiveSample f u tf t₀ x₀ w₀ k).1
    rw [isGlobalTrajectory_def] at hγ_tr
    have hγ_sub : ∀ a b : ℝ, γ b - γ a =
        ∫ τ in a..b, esVectorField f u ph (w (tk k)) τ (γ τ) := fun a b ↦ by
      have hb_eq : γ b = _ := hγ_tr.2.2 b
      have ha_eq : γ a = _ := hγ_tr.2.2 a
      rw [hb_eq, ha_eq, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hγ_tr.2.1 (tk k) a)
          (hγ_tr.2.1 a b)]
      dsimp only [γ]; rw [hwk_eq]; abel
    have hratio : ∀ s ∈ Icc (tk k) (tk (k + 1)),
        ‖x t‖ ≤ Real.exp (K_uf * tf) * ‖x s‖ := fun s hs ↦ by
      dsimp only [x]
      rw [adaptiveState_eq_esStepTrajectory_on_Icc hu hf_ex htf t₀ x₀ w₀ k ht,
        adaptiveState_eq_esStepTrajectory_on_Icc hu hf_ex htf t₀ x₀ w₀ k hs]
      change ‖γ t‖ ≤ Real.exp (K_uf * tf) * ‖γ s‖
      rcases le_total s t with hst | hts
      · have hle_int : ∀ r ∈ Icc s t, ‖γ r‖ ≤ ‖γ s‖ + ∫ τ in s..r, K_uf * ‖γ τ‖ := fun r hr ↦ by
          have h1 : ‖γ r - γ s‖ ≤ ∫ τ in s..r, K_uf * ‖γ τ‖ := by
            rw [hγ_sub s r]
            exact intervalIntegral.norm_integral_le_of_norm_le hr.1
              (Filter.Eventually.of_forall fun τ _ ↦ hvf_le k τ (γ τ))
              ((hγ_tr.1.norm.const_mul K_uf).intervalIntegrable s r)
          calc ‖γ r‖ = ‖γ s + (γ r - γ s)‖ := by abel_nf
            _ ≤ ‖γ s‖ + ‖γ r - γ s‖ := norm_add_le _ _
            _ ≤ ‖γ s‖ + ∫ τ in s..r, K_uf * ‖γ τ‖ := add_le_add le_rfl h1
        have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
          hγ_tr.1.norm.continuousOn (integrableOn_const measure_Icc_lt_top.ne)
          (Filter.Eventually.of_forall fun _ ↦ hK_uf_nn) hle_int t (right_mem_Icc.mpr hst)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) K_uf] at hgr
        have hts_le : t - s ≤ tf := by
          have : tk (k + 1) - tk k = tf := by dsimp only [tk]; push_cast; ring
          linarith [hs.1, ht.2]
        exact hgr.trans ((mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts_le hK_uf_nn))
          (norm_nonneg _)).trans_eq (mul_comm _ _))
      · have hle_int : ∀ r ∈ Icc t s, ‖γ r‖ ≤ ‖γ s‖ + ∫ τ in r..s, K_uf * ‖γ τ‖ := fun r hr ↦ by
          have h1 : ‖γ s - γ r‖ ≤ ∫ τ in r..s, K_uf * ‖γ τ‖ := by
            rw [hγ_sub r s]
            exact intervalIntegral.norm_integral_le_of_norm_le hr.2
              (Filter.Eventually.of_forall fun τ _ ↦ hvf_le k τ (γ τ))
              ((hγ_tr.1.norm.const_mul K_uf).intervalIntegrable r s)
          calc ‖γ r‖ = ‖γ s - (γ s - γ r)‖ := by abel_nf
            _ ≤ ‖γ s‖ + ‖γ s - γ r‖ := norm_sub_le _ _
            _ ≤ ‖γ s‖ + ∫ τ in r..s, K_uf * ‖γ τ‖ := add_le_add le_rfl h1
        have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
          hγ_tr.1.norm.continuousOn (integrableOn_const measure_Icc_lt_top.ne)
          (Filter.Eventually.of_forall fun _ ↦ hK_uf_nn) hle_int t (left_mem_Icc.mpr hts)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t) K_uf] at hgr
        have hst_le : s - t ≤ tf := by
          have : tk (k + 1) - tk k = tf := by dsimp only [tk]; push_cast; ring
          linarith [ht.1, hs.2]
        exact hgr.trans ((mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst_le hK_uf_nn))
          (norm_nonneg _)).trans_eq (mul_comm _ _))
    have htk_le : tk k ≤ tk (k + 1) := by dsimp only [tk]; push_cast; linarith
    have htk_diff : tk (k + 1) - tk k = tf := by dsimp only [tk]; push_cast; ring
    have hsq_pt : ∀ s ∈ Icc (tk k) (tk (k + 1)),
        ‖x t‖ ^ 2 ≤ Real.exp (2 * K_uf * tf) * ‖x s‖ ^ 2 := fun s hs ↦ by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hratio s hs) 2).trans_eq ?_
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    have hint_le := intervalIntegral.integral_mono_on htk_le
      intervalIntegrable_const ((hsq_int _ _).const_mul _) hsq_pt
    rw [intervalIntegral.integral_const, smul_eq_mul, htk_diff,
      intervalIntegral.integral_const_mul, ← hw_sub (tk k) (tk (k + 1))] at hint_le
    exact ((mul_div_cancel_left₀ (‖x t‖ ^ 2) htf.ne').symm.le.trans
      (div_le_div_of_nonneg_right hint_le htf.le)).trans_eq (by ring)
  have hx_tend : Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
    let kFn : ℝ → ℕ := fun t ↦ ⌊(t - t₀) / tf⌋₊
    have htk_lo : Tendsto (fun t ↦ tk (kFn t)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; refine ⟨max t₀ (b + tf), fun t ht ↦ ?_⟩
      have hlt := (div_lt_iff₀ htf).mp (Nat.lt_floor_add_one ((t - t₀) / tf))
      dsimp only [tk, kFn]
      linarith [(le_max_left t₀ (b + tf)).trans ht, (le_max_right t₀ (b + tf)).trans ht]
    have htk_hi : Tendsto (fun t ↦ tk (kFn t + 1)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; refine ⟨max t₀ b, fun t ht ↦ ?_⟩
      have hlt := (div_lt_iff₀ htf).mp (Nat.lt_floor_add_one ((t - t₀) / tf))
      dsimp only [tk, kFn]; push_cast
      linarith [(le_max_left t₀ b).trans ht, (le_max_right t₀ b).trans ht]
    have hrhs_tend : Tendsto
        (fun t ↦ (Real.exp (2 * K_uf * tf) / tf) * (w (tk (kFn t + 1)) - w (tk (kFn t))))
        atTop (𝓝 0) := by
      have hdiff := (hw_tend.comp htk_hi).sub (hw_tend.comp htk_lo)
      rw [sub_self] at hdiff
      simpa using hdiff.const_mul (Real.exp (2 * K_uf * tf) / tf)
    have hsq_tend : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hm1 : tk (kFn t) ≤ t := by
        have := (le_div_iff₀ htf).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) htf.le))
        dsimp only [tk, kFn]; linarith
      have hm2 : t ≤ tk (kFn t + 1) := by
        have := (div_lt_iff₀ htf).mp (Nat.lt_floor_add_one ((t - t₀) / tf))
        dsimp only [tk, kFn]; push_cast; linarith
      exact hx_sq_le_step (kFn t) ⟨hm1, hm2⟩
    have hsqrt_tend : Tendsto (Real.sqrt ∘ fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    exact hsqrt_tend.congr fun t ↦ Real.sqrt_sq (norm_nonneg (x t))
  exact ⟨hx_tend, hbdd, wLim, hw_tend⟩

end AdaptiveProofs

/-! ### 4. Scalar non-$C^1$ adaptive-control intended-domain instantiations -/

private lemma exampleVectorField_eq_of_neg (a b : ℝ) {k : ℝ} (hk : k < 0) :
    exampleVectorField a b k = exampleVectorField a b 0 := by
  have hk_rpow : k ^ (1 / 2 : ℝ) = 0 := rpow_half_of_nonpos hk.le
  have h0_rpow : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := rpow_half_of_nonpos le_rfl
  ext i t x j
  rw [exampleVectorField_ofLp, exampleVectorField_ofLp]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [exampleScalarF_zero_idx, exampleScalarF_zero_idx]
  · rw [exampleScalarF_one_idx, exampleScalarF_one_idx, hk_rpow, h0_rpow]
  · rw [exampleScalarF_two_idx, exampleScalarF_two_idx, hk_rpow, h0_rpow]

private lemma exists_lbs_gues_exampleRepaired (a : ℝ) {b k : ℝ}
    (hb : b ≠ 0) (hk : a / b ^ 2 < k) :
    ∃ barBeta > 0, ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ), t₀ ≤ t →
      ‖lbsTrajectory (exampleVectorField a b k) exampleInputRepaired examplePowers t₀ x₀ t‖ ≤
        1 * ‖x₀‖ * Real.exp (-barBeta * (t - t₀)) := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have habk : a < b ^ 2 * k := by have := (div_lt_iff₀ hb2).mp hk; linarith
  rcases le_or_gt 0 k with hk_nn | hk_neg
  · exact ⟨b ^ 2 * k - a, sub_pos.mpr habk,
      fun t₀ x₀ t _ ↦ norm_lbsTrajectory_exampleRepaired_le a b k hk_nn t₀ x₀ t⟩
  · have ha_neg : a < 0 := habk.trans (mul_neg_of_pos_of_neg hb2 hk_neg)
    refine ⟨-a, neg_pos.mpr ha_neg, fun t₀ x₀ t _ ↦ ?_⟩
    rw [exampleVectorField_eq_of_neg a b hk_neg]
    simpa using norm_lbsTrajectory_exampleRepaired_le a b 0 le_rfl t₀ x₀ t

/-- End-to-end global uniform exponential stability for the scalar non-$C^1$ adaptive-control
system (`exampleVectorField a b k`, `exampleInputRepaired`, `examplePowers`) whenever $b \neq 0$
and $a / b^2 < k$. -/
theorem global_exponential_stability_exampleRepaired (a : ℝ) {b k : ℝ}
    (hb : b ≠ 0) (hk : a / b ^ 2 < k) :
    ∃ ωStar > 0, ∃ α ≥ 1, ∃ β > 0, ∀ ω > ωStar,
      ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ), t₀ ≤ t →
        ‖esTrajectory (exampleVectorField a b k) exampleInputRepaired examplePowers
            ω t₀ x₀ t‖ ≤ α * ‖x₀‖ * Real.exp (-β * (t - t₀)) := by
  obtain ⟨barBeta, hBeta, hlbs⟩ := exists_lbs_gues_exampleRepaired a hb hk
  exact global_exponential_stability_subQuadratic
    assumptionUi_exampleInputRepaired (assumptionFi_exampleVectorField a b k)
    examplePowers_mem_Ioo (assumptionPi_exampleRepaired a b k)
    hasSubQuadraticTriplePowers_examplePowers le_rfl hBeta hlbs

/-- End-to-end global state convergence and frequency boundedness/convergence for the scalar
non-$C^1$ adaptive-control system under dither frequency adaptation whenever $b \neq 0$ and
$a / b^2 < k$, for any initial state `x₀` and any initial frequency `w₀ : ℝ`. -/
theorem frequency_adaptation_exampleRepaired (a : ℝ) {b k tf : ℝ}
    (hb : b ≠ 0) (hk : a / b ^ 2 < k) (htf : 0 < tf)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (w₀ : ℝ) :
    Tendsto (fun t ↦ ‖adaptiveState (exampleVectorField a b k) exampleInputRepaired
        tf t₀ x₀ w₀ t‖) atTop (𝓝 0) ∧
      BddAbove (adaptiveFreq (exampleVectorField a b k) exampleInputRepaired
        tf t₀ x₀ w₀ '' Ici t₀) ∧
      ∃ wLim : ℝ, Tendsto (adaptiveFreq (exampleVectorField a b k) exampleInputRepaired
        tf t₀ x₀ w₀) atTop (𝓝 wLim) := by
  obtain ⟨barBeta, hBeta, hlbs⟩ := exists_lbs_gues_exampleRepaired a hb hk
  rw [examplePowers_def] at hlbs
  have hexp_lt : 1 * Real.exp (-barBeta * tf) < 1 := by
    rw [one_mul]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  exact frequency_adaptation assumptionUi_exampleInputRepaired
    (assumptionFi_exampleVectorField a b k) le_rfl hBeta hlbs htf
    ⟨(1 - 1 * Real.exp (-barBeta * tf)) / 2, by linarith, by linarith⟩ t₀ x₀ w₀

/-- Concrete non-zero initial state $x_0 = e_0 \in \mathbb{R}^1$ (`‖x₀‖ = 1`) for the numerical
scalar non-$C^1$ adaptive-control instantiations $(a, b, k) = (2, -3, 1/2)$. -/
def exampleNonzeroInit : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

/-- Definitional expansion of `exampleNonzeroInit`. -/
theorem exampleNonzeroInit_def :
    exampleNonzeroInit = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

/-- Unit-norm property `‖exampleNonzeroInit‖ = 1` (hence `exampleNonzeroInit ≠ 0`). -/
@[simp]
theorem norm_exampleNonzeroInit : ‖exampleNonzeroInit‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0

/-- Non-vanishing of `exampleNonzeroInit`. -/
theorem exampleNonzeroInit_ne_zero : exampleNonzeroInit ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_exampleNonzeroInit]; exact one_ne_zero

/-- Concrete instantiation of finite-horizon trajectory approximation on the scalar non-$C^1$
adaptive-control numerical parameters $(a, b, k) = (2, -3, 1/2)$ with $L = 2838$, $t_f = 1$, and
non-zero initial state `exampleNonzeroInit`. -/
theorem trajectory_approximation_example_numerical {D ω : ℝ} (hD : 0 < D)
    (hω : omegaStar examplePowers 2838 1 D 1 < ω) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + 1)) :
    ‖esTrajectory (exampleVectorField 2 (-3) (1 / 2)) exampleInputRepaired examplePowers
          ω t₀ exampleNonzeroInit t -
        lbsTrajectory (exampleVectorField 2 (-3) (1 / 2)) exampleInputRepaired examplePowers
          t₀ exampleNonzeroInit t‖ < D := by
  have h := trajectory_approximation_of_gt_omegaStar
    assumptionUi_exampleInputRepaired assumptionFiWith_example_numerical
    examplePowers_mem_Ioo (assumptionPi_exampleRepaired 2 (-3) (1 / 2))
    (thirdOrderCondition_exampleVectorField 2 (-3) (1 / 2)) zero_lt_one le_rfl
    (fun s₀ y₀ s hs ↦ by
      simpa using norm_lbsTrajectory_exampleRepaired_le_init 2 (-3) (1 / 2)
        (by norm_num) (by norm_num) s₀ y₀ hs.1)
    hD hω t₀ exampleNonzeroInit_ne_zero ht
  simpa [norm_exampleNonzeroInit] using h

/-- Concrete quantitative global uniform exponential stability for the scalar non-$C^1$
adaptive-control numerical parameters $(a, b, k) = (2, -3, 1/2)$ with $L = 2838$,
$\bar{\alpha} = 1$, $\bar{\beta} = 5/2$, $t_f = 1$, $D = (1 - e^{-5/2}) / 2$, and non-zero initial
state `exampleNonzeroInit`. -/
theorem global_exponential_stability_example_numerical {ω : ℝ}
    (hω : omegaStar examplePowers 2838 1 ((1 - Real.exp (-5 / 2)) / 2) 1 < ω)
    (t₀ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    let D := (1 - Real.exp (-5 / 2)) / 2
    ‖esTrajectory (exampleVectorField 2 (-3) (1 / 2)) exampleInputRepaired examplePowers
        ω t₀ exampleNonzeroInit t‖ ≤
      gesAlpha 1 D (5 / 2) 1 * Real.exp (-gesBeta 1 D (5 / 2) 1 * (t - t₀)) := by
  intro D
  have hexp_lt : Real.exp (-5 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hD : 0 < D := by dsimp only [D]; linarith
  have hq : 1 * Real.exp (-(5 / 2 : ℝ) * 1) + D < 1 := by
    rw [one_mul, show -(5 / 2 : ℝ) * 1 = -5 / 2 by ring]; dsimp only [D]; linarith
  have hlbs : ∀ (s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 1)) (s : ℝ), s₀ ≤ s →
      ‖lbsTrajectory (exampleVectorField 2 (-3) (1 / 2)) exampleInputRepaired examplePowers
          s₀ y₀ s‖ ≤ 1 * ‖y₀‖ * Real.exp (-(5 / 2 : ℝ) * (s - s₀)) := fun s₀ y₀ s _ ↦ by
    have h := norm_lbsTrajectory_exampleRepaired_le 2 (-3) (1 / 2) (by norm_num) s₀ y₀ s
    rwa [show (-3 : ℝ) ^ 2 * (1 / 2) - 2 = 5 / 2 by norm_num] at h
  simpa [norm_exampleNonzeroInit] using global_exponential_stability_explicit
    assumptionUi_exampleInputRepaired assumptionFiWith_example_numerical
    examplePowers_mem_Ioo (assumptionPi_exampleRepaired 2 (-3) (1 / 2))
    (thirdOrderCondition_exampleVectorField 2 (-3) (1 / 2))
    le_rfl (by norm_num) hlbs zero_lt_one hD hq hω t₀ exampleNonzeroInit ht

/-- Concrete instantiation of dither frequency adaptation on the scalar non-$C^1$ adaptive-control
numerical parameters $(a, b, k) = (2, -3, 1/2)$ with $t_f = 1$, initial state `exampleNonzeroInit`,
and any initial frequency $w_0 \in \mathbb{R}$. -/
theorem frequency_adaptation_example_numerical (t₀ w₀ : ℝ) :
    Tendsto (fun t ↦ ‖adaptiveState (exampleVectorField 2 (-3) (1 / 2)) exampleInputRepaired
        1 t₀ exampleNonzeroInit w₀ t‖) atTop (𝓝 0) ∧
      BddAbove (adaptiveFreq (exampleVectorField 2 (-3) (1 / 2)) exampleInputRepaired
        1 t₀ exampleNonzeroInit w₀ '' Ici t₀) ∧
      ∃ wLim : ℝ, Tendsto (adaptiveFreq (exampleVectorField 2 (-3) (1 / 2)) exampleInputRepaired
        1 t₀ exampleNonzeroInit w₀) atTop (𝓝 wLim) :=
  frequency_adaptation_exampleRepaired 2 (by norm_num) (by norm_num) zero_lt_one t₀
    exampleNonzeroInit w₀

end

end Papers.arxiv_2409_03871
