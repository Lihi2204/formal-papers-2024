module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2405_07224.Dynamics
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Continuous-Time Regret and Constants of Motion

This module formalizes the regret guarantee of exponential weights (`Body/Dynamics.tex`) and the
conserved barycenter KL energy (`thm:constant`, `Body/Results.tex:108-112`,
`Appendix/App-Incompressible.tex:248-281`) for incompressible / harmonic games:

- Continuous-time regret `continuousRegret` (`eq:regret`), the constant $\mathcal{O}(1)$ regret
  bound `continuousRegret_ewStrategy_zero_le` ($\le \log |\mathcal{A}_i|$), and the no-regret
  asymptotic $o(T)$.
- Barycenter KL energy `energyPlayer` and `energyFun`, bridged to `InformationTheory.klDiv` via
  `TauCeti.klDiv_eq_ofReal_sum_log_singleton`.
- Theorem `thm:constant`: conservation of `energyFun` along `(EW)` and `(RD)` in incompressible
  and harmonic games (`energyFun_ewStrategy_eq`, `energyFun_eq_of_hasDerivAt_repField`).
- Strict convexity and compact convex sublevels of `energyFun` on `interiorSimplexWeights`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open Filter MeasureTheory Set
open scoped Topology

section NoRegret

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, Nonempty (A i)]

/-- Continuous-time regret (`eq:regret`) of player $i$ relative to strategy trajectory $x(t)$:
$\mathrm{Reg}_i(T) = \sup_{p_i \in \Delta(\mathcal{A}_i)} \int_0^T [u_i(p_i; x_{-i}(t)) -
u_i(x(t))]\,dt$. -/
noncomputable def continuousRegret (u : ι → (∀ j, A j) → ℝ) (x : ℝ → Weights ι A)
    (T : ℝ) (i : ι) : ℝ :=
  ⨆ p : Convexity.StdSimplex ℝ (A i),
    ∫ t in (0 : ℝ)..T,
      (GameTheory.multilinearPayoff u i (Function.update (x t) i p.weights) -
        GameTheory.multilinearPayoff u i (x t))

variable [∀ i, DecidableEq (A i)]

private theorem hasDerivAt_logSumExp_ewScore (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) (i : ι) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (∑ a : A i, Real.exp (ewScore u y₀ s i a)))
      (GameTheory.multilinearPayoff u i (ewStrategy u y₀ t)) t := by
  have hi : HasDerivAt (fun s ↦ ewScore u y₀ s i) (payoffField u (ewStrategy u y₀ t) i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) i).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_ewScore u y₀ t)
  have hexp (a : A i) : HasDerivAt (fun s ↦ Real.exp (ewScore u y₀ s i a))
      (Real.exp (ewScore u y₀ t i a) * payoffField u (ewStrategy u y₀ t) i a) t := by
    have ha :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt
        t hi
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, mul_comm] using
      (Real.hasDerivAt_exp _).comp t ha
  have hsum : HasDerivAt (fun s ↦ ∑ a : A i, Real.exp (ewScore u y₀ s i a))
      (∑ a : A i, Real.exp (ewScore u y₀ t i a) * payoffField u (ewStrategy u y₀ t) i a) t :=
    HasDerivAt.fun_sum fun a _ ↦ hexp a
  have hpos : 0 < ∑ a : A i, Real.exp (ewScore u y₀ t i a) :=
    Finset.sum_pos (fun a _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine (hsum.log hpos.ne').congr_deriv ?_
  rw [multilinearPayoff_eq_sum_payoffField, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ewStrategy_def, logitChoiceProfile_apply, logitChoice_apply]
  ring

private theorem intervalIntegral_regret_ewStrategy_eq (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) (T : ℝ) (i : ι) (p : Convexity.StdSimplex ℝ (A i)) :
    (∫ t in (0 : ℝ)..T,
        (GameTheory.multilinearPayoff u i (Function.update (ewStrategy u y₀ t) i p.weights) -
          GameTheory.multilinearPayoff u i (ewStrategy u y₀ t))) =
      (∑ a : A i, p.weights a * ewScore u y₀ T i a -
        Real.log (∑ a : A i, Real.exp (ewScore u y₀ T i a))) +
      (Real.log (∑ a : A i, Real.exp (y₀ i a)) - ∑ a : A i, p.weights a * y₀ i a) := by
  have hcont_p : Continuous fun t : ℝ ↦
      GameTheory.multilinearPayoff u i (Function.update (ewStrategy u y₀ t) i p.weights) := by
    have heq : (fun t : ℝ ↦
          GameTheory.multilinearPayoff u i (Function.update (ewStrategy u y₀ t) i p.weights)) =
        fun t ↦ ∑ a : A i, p.weights a * payoffField u (ewStrategy u y₀ t) i a := by
      ext t; exact multilinearPayoff_update_eq_sum_payoffField u (ewStrategy u y₀ t) i p.weights
    rw [heq]
    have hpf : Continuous fun t : ℝ ↦ payoffField u (ewStrategy u y₀ t) :=
      (contDiff_payoffField u (n := 0)).continuous.comp (continuous_ewStrategy u y₀)
    fun_prop
  have hcont_x : Continuous fun t : ℝ ↦ GameTheory.multilinearPayoff u i (ewStrategy u y₀ t) := by
    have heq : (fun t : ℝ ↦ GameTheory.multilinearPayoff u i (ewStrategy u y₀ t)) =
        fun t ↦ multilinearExt (u i) (ewStrategy u y₀ t) := by
      ext t; exact multilinearPayoff_eq_multilinearExt u i (ewStrategy u y₀ t)
    rw [heq]
    exact (contDiff_multilinearExt (u i) (n := 0)).continuous.comp (continuous_ewStrategy u y₀)
  have hd_p : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ ∑ a : A i, p.weights a * ewScore u y₀ s i a)
        (GameTheory.multilinearPayoff u i (Function.update (ewStrategy u y₀ t) i p.weights)) t := by
    intro t _
    rw [multilinearPayoff_update_eq_sum_payoffField]
    refine HasDerivAt.fun_sum fun a _ ↦ ?_
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) i)).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_ewScore u y₀ t)).const_mul _
  have hd_x : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ Real.log (∑ a : A i, Real.exp (ewScore u y₀ s i a)))
        (GameTheory.multilinearPayoff u i (ewStrategy u y₀ t)) t :=
    fun t _ ↦ hasDerivAt_logSumExp_ewScore u y₀ i t
  rw [intervalIntegral.integral_sub
      (hcont_p.intervalIntegrable 0 T) (hcont_x.intervalIntegrable 0 T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_p (hcont_p.intervalIntegrable 0 T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_x (hcont_x.intervalIntegrable 0 T),
    ewScore_zero]
  ring

private theorem sum_weights_mul_le_logSumExp {α : Type*} [Fintype α]
    (p : Convexity.StdSimplex ℝ α) (z : α → ℝ) :
    ∑ a : α, p.weights a * z a ≤ Real.log (∑ a : α, Real.exp (z a)) := by
  have hle (a : α) : z a ≤ Real.log (∑ b : α, Real.exp (z b)) := by
    rw [← Real.log_exp (z a)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    exact Finset.single_le_sum (fun b _ ↦ (Real.exp_pos _).le) (Finset.mem_univ a)
  calc ∑ a : α, p.weights a * z a
      ≤ ∑ a : α, p.weights a * Real.log (∑ b : α, Real.exp (z b)) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle a) (p.weights_nonneg a)
    _ = Real.log (∑ b : α, Real.exp (z b)) := by
        rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

/-- General constant regret bound for `(EW)` from arbitrary initial score profile `y₀`. -/
theorem continuousRegret_ewStrategy_le (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A)
    (T : ℝ) (i : ι) :
    continuousRegret u (ewStrategy u y₀) T i ≤
      Real.log (∑ a : A i, Real.exp (y₀ i a)) -
        Finset.univ.inf' Finset.univ_nonempty (y₀ i) := by
  refine ciSup_le fun p ↦ ?_
  rw [intervalIntegral_regret_ewStrategy_eq u y₀ T i p]
  have h1 : ∑ a : A i, p.weights a * ewScore u y₀ T i a -
      Real.log (∑ a : A i, Real.exp (ewScore u y₀ T i a)) ≤ 0 :=
    sub_nonpos.mpr (sum_weights_mul_le_logSumExp p (ewScore u y₀ T i))
  have h2 : Finset.univ.inf' Finset.univ_nonempty (y₀ i) ≤ ∑ a : A i, p.weights a * y₀ i a := by
    calc Finset.univ.inf' Finset.univ_nonempty (y₀ i)
        = ∑ a : A i, p.weights a * Finset.univ.inf' Finset.univ_nonempty (y₀ i) := by
          rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
      _ ≤ ∑ a : A i, p.weights a * y₀ i a :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le (y₀ i) (Finset.mem_univ a)) (p.weights_nonneg a)
  linarith

/-- Constant $\mathcal{O}(1)$ regret bound (`Body/Dynamics.tex:43-46`): starting from `y₀ = 0`,
$\mathrm{Reg}_i(T) \le \log |\mathcal{A}_i|$ for all horizons $T$. -/
theorem continuousRegret_ewStrategy_zero_le (u : ι → (∀ j, A j) → ℝ) (T : ℝ) (i : ι) :
    continuousRegret u (ewStrategy u 0) T i ≤ Real.log (Fintype.card (A i) : ℝ) := by
  have h := continuousRegret_ewStrategy_le u 0 T i
  have hinf : Finset.univ.inf' Finset.univ_nonempty ((0 : Weights ι A) i) = 0 := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary (A i)))
    · exact (Finset.le_inf'_iff _ _).mpr fun a _ ↦ le_rfl
  simpa [hinf] using h

/-- External no-regret property (`Body/Dynamics.tex:18`):
$[\mathrm{Reg}_i(T)]_+ / T \to 0$ as $T \to \infty$, and $\mathrm{Reg}_i(T) / T \le \varepsilon$
eventually. -/
theorem tendsto_posPart_continuousRegret_ewStrategy_div (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) (i : ι) :
    Tendsto (fun T : ℝ ↦ max (continuousRegret u (ewStrategy u y₀) T i) 0 / T)
      atTop (𝓝 0) := by
  let C : ℝ := Real.log (∑ a : A i, Real.exp (y₀ i a)) -
    Finset.univ.inf' Finset.univ_nonempty (y₀ i)
  have hC_nn : 0 ≤ C := by
    have ha : Finset.univ.inf' Finset.univ_nonempty (y₀ i) ≤ y₀ i (Classical.arbitrary (A i)) :=
      Finset.inf'_le _ (Finset.mem_univ _)
    have hb : y₀ i (Classical.arbitrary (A i)) ≤ Real.log (∑ a : A i, Real.exp (y₀ i a)) := by
      rw [← Real.log_exp (y₀ i _)]
      exact Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _))
    linarith
  have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have htop : Tendsto (fun T : ℝ ↦ C / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact div_nonneg (le_max_right _ _) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact div_le_div_of_nonneg_right
      (max_le (continuousRegret_ewStrategy_le u y₀ T i) hC_nn) (by linarith)

theorem eventually_continuousRegret_ewStrategy_div_le (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, continuousRegret u (ewStrategy u y₀) T i / T ≤ ε := by
  filter_upwards
    [((tendsto_posPart_continuousRegret_ewStrategy_div u y₀ i).eventually
      (Iio_mem_nhds hε)), eventually_gt_atTop (0 : ℝ)] with T hT hTpos
  have hle : continuousRegret u (ewStrategy u y₀) T i / T ≤
      max (continuousRegret u (ewStrategy u y₀) T i) 0 / T :=
    div_le_div_of_nonneg_right (le_max_left _ _) hTpos.le
  exact hle.trans hT.le

end NoRegret

section ConstantOfMotion

/-- Scaled barycenter KL energy for a single player (`App-Incompressible.tex:258-260`):
$E_i(x_i) = -(|\mathcal{A}_i|\log|\mathcal{A}_i| + \sum_a \log x_{i,a})$. -/
noncomputable def energyPlayer {α : Type*} [Fintype α] (x : α → ℝ) : ℝ :=
  -((Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) + ∑ a : α, Real.log (x a))

theorem energyPlayer_def {α : Type*} [Fintype α] (x : α → ℝ) :
    energyPlayer x =
      -((Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) + ∑ a : α, Real.log (x a)) :=
  rfl

/-- Total conserved energy (`App-Incompressible.tex:274-279`):
$E(x) = \sum_i E_i(x_i) = \sum_i |\mathcal{A}_i| \mathrm{KL}(b_i \Vert x_i)$. -/
noncomputable def energyFun {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (x : Weights ι A) : ℝ :=
  ∑ i : ι, energyPlayer (x i)

theorem energyFun_def {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (x : Weights ι A) :
    energyFun x = ∑ i : ι, energyPlayer (x i) :=
  rfl

/-- Single-player barycenter KL energy is nonnegative (`Gibbs' inequality`). -/
theorem energyPlayer_nonneg {α : Type*} [Fintype α] [Nonempty α] {x : α → ℝ}
    (hx_pos : ∀ a, 0 < x a) (hx_sum : ∑ a : α, x a = 1) :
    0 ≤ energyPlayer x := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hgibbs (a : α) :
      1 - (Fintype.card α : ℝ) * x a ≤ -Real.log ((Fintype.card α : ℝ) * x a) := by
    have hp : 0 < (Fintype.card α : ℝ) * x a :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (hx_pos a)
    linarith [Real.log_le_sub_one_of_pos hp]
  have hsum_g := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hgibbs a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hx_sum, mul_one, sub_self] at hsum_g
  have hlog_eq : ∑ a : α, -Real.log ((Fintype.card α : ℝ) * x a) = energyPlayer x := by
    rw [energyPlayer_def]
    have hterm (a : α) : -Real.log ((Fintype.card α : ℝ) * x a) =
        -(Real.log (Fintype.card α : ℝ) + Real.log (x a)) := by
      rw [Real.log_mul hcard (hx_pos a).ne']
    simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  linarith

theorem energyFun_nonneg {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {x : Weights ι A}
    (hx : x ∈ interiorSimplexWeights) :
    0 ≤ energyFun x :=
  Finset.sum_nonneg fun i _ ↦ energyPlayer_nonneg (hx i).1 (hx i).2

theorem energyPlayer_eq_zero_iff {α : Type*} [Fintype α] [Nonempty α] {x : α → ℝ}
    (hx_pos : ∀ a, 0 < x a) (hx_sum : ∑ a : α, x a = 1) :
    energyPlayer x = 0 ↔ ∀ a : α, x a = (Fintype.card α : ℝ)⁻¹ := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro h0 a
    have hterm_nn (b : α) :
        0 ≤ (Fintype.card α : ℝ) * x b - 1 - Real.log ((Fintype.card α : ℝ) * x b) := by
      have hp : 0 < (Fintype.card α : ℝ) * x b :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (hx_pos b)
      linarith [Real.log_le_sub_one_of_pos hp]
    have hsum0 :
        ∑ b : α, ((Fintype.card α : ℝ) * x b - 1 - Real.log ((Fintype.card α : ℝ) * x b)) = 0 := by
      have hlog_eq : ∑ b : α, -Real.log ((Fintype.card α : ℝ) * x b) = energyPlayer x := by
        rw [energyPlayer_def]
        have hterm (b : α) : -Real.log ((Fintype.card α : ℝ) * x b) =
            -(Real.log (Fintype.card α : ℝ) + Real.log (x b)) := by
          rw [Real.log_mul hcard (hx_pos b).ne']
        simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hlog_eq,
        ← Finset.mul_sum, hx_sum, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h0]
      ring
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn b).mp hsum0 a
      (Finset.mem_univ a)
    have hlog_eq : Real.log ((Fintype.card α : ℝ) * x a) = (Fintype.card α : ℝ) * x a - 1 := by
      linarith
    have hmul1 : (Fintype.card α : ℝ) * x a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos
        (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (hx_pos a)) hne
      linarith
    exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul1)
  · intro hx
    rw [energyPlayer_def]
    simp_rw [hx, Real.log_inv, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring

theorem energyFun_eq_zero_iff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {x : Weights ι A}
    (hx : x ∈ interiorSimplexWeights) :
    energyFun x = 0 ↔ x = profileWeights (barycenterProfile (ι := ι) (A := A)) := by
  rw [energyFun_def, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ energyPlayer_nonneg (hx i).1 (hx i).2]
  constructor
  · intro h
    ext i a
    rw [profileWeights_apply, barycenterProfile_weights_apply]
    exact (energyPlayer_eq_zero_iff (hx i).1 (hx i).2).mp (h i (Finset.mem_univ i)) a
  · rintro rfl i _
    exact (energyPlayer_eq_zero_iff (hx i).1 (hx i).2).mpr
      fun a ↦ by simp [profileWeights_apply, barycenterProfile_weights_apply]

/-- Bridge to `InformationTheory.klDiv` via `TauCeti.klDiv_eq_ofReal_sum_log_singleton`:
$E_i(x_i) = |\mathcal{A}_i| \, \mathrm{KL}(\mu_{b_i} \Vert \nu_{x_i})$. -/
theorem energyPlayer_eq_card_mul_toReal_klDiv {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {x : α → ℝ}
    (hx_pos : ∀ a, 0 < x a) (hx_sum : ∑ a : α, x a = 1) :
    energyPlayer x =
      (Fintype.card α : ℝ) *
        (InformationTheory.klDiv
          (∑ a : α, ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹) • Measure.dirac a)
          (∑ a : α, ENNReal.ofReal (x a) • Measure.dirac a)).toReal := by
  classical
  let μ₀ : α → Measure α := fun a ↦ ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹) • Measure.dirac a
  let ν₀ : α → Measure α := fun a ↦ ENNReal.ofReal (x a) • Measure.dirac a
  let μ : Measure α := Measure.sum μ₀
  let ν : Measure α := Measure.sum ν₀
  have hμ_eq : (∑ a : α, ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹) • Measure.dirac a) = μ :=
    (Measure.sum_fintype μ₀).symm
  have hν_eq : (∑ a : α, ENNReal.ofReal (x a) • Measure.dirac a) = ν :=
    (Measure.sum_fintype ν₀).symm
  rw [hμ_eq, hν_eq]
  have hμ_sing (a : α) : μ {a} = ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹) := by
    rw [Measure.sum_apply _ (measurableSet_singleton a), tsum_fintype]
    rw [Finset.sum_eq_single a]
    · simp [μ₀, Measure.dirac_apply_of_mem (Set.mem_singleton a)]
    · intro b _ hba
      simp [μ₀, Measure.dirac_apply' b (measurableSet_singleton a), Pi.single_eq_of_ne hba]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hν_sing (a : α) : ν {a} = ENNReal.ofReal (x a) := by
    rw [Measure.sum_apply _ (measurableSet_singleton a), tsum_fintype]
    rw [Finset.sum_eq_single a]
    · simp [ν₀, Measure.dirac_apply_of_mem (Set.mem_singleton a)]
    · intro b _ hba
      simp [ν₀, Measure.dirac_apply' b (measurableSet_singleton a), Pi.single_eq_of_ne hba]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.ofReal_one]
  have hν_univ : ν Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [ν₀, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (hx_pos a).le, hx_sum, ENNReal.ofReal_one]
  have _ : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have _ : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  have hν_pos : ∀ a : α, ν {a} ≠ 0 := fun a ↦ by
    rw [hν_sing a]
    exact ENNReal.ofReal_ne_zero_iff.mpr (hx_pos a)
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos]
  have hμr (a : α) : μ.real {a} = (Fintype.card α : ℝ)⁻¹ := by
    rw [Measure.real, hμ_sing a, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hνr (a : α) : ν.real {a} = x a := by
    rw [Measure.real, hν_sing a, ENNReal.toReal_ofReal (hx_pos a).le]
  have hμr_univ : μ.real Set.univ = 1 := by rw [Measure.real, hμ_univ, ENNReal.toReal_one]
  have hνr_univ : ν.real Set.univ = 1 := by rw [Measure.real, hν_univ, ENNReal.toReal_one]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_eq :
      (∑ a : α, μ.real {a} * Real.log (μ.real {a} / ν.real {a})) + ν.real Set.univ -
          μ.real Set.univ =
        (Fintype.card α : ℝ)⁻¹ * energyPlayer x := by
    simp_rw [hμr, hνr, hμr_univ, hνr_univ]
    have hlog (a : α) :
        Real.log ((Fintype.card α : ℝ)⁻¹ / x a) =
          -Real.log (Fintype.card α : ℝ) - Real.log (x a) := by
      rw [Real.log_div (inv_ne_zero hcard) (hx_pos a).ne', Real.log_inv]
    simp_rw [hlog, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, energyPlayer_def]
    field_simp [hcard]
    ring
  rw [hsum_eq, ENNReal.toReal_ofReal
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (energyPlayer_nonneg hx_pos hx_sum)),
    ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- Time derivative of `energyFun` along any solution of `(RD)` in `interiorSimplexWeights`
(`App-Incompressible.tex:269`):
$\frac{d}{dt} E(x(t)) = -2\,\mathrm{div}\,\tilde{v}^\sharp(\pi_0(x(t)))$. -/
theorem hasDerivAt_energyFun_along_repField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (u : ι → (∀ j, A j) → ℝ) {x : ℝ → Weights ι A} {t : ℝ}
    (hx_mem : x t ∈ interiorSimplexWeights)
    (hx_deriv : HasDerivAt x (repField u (x t)) t) :
    HasDerivAt (fun s ↦ energyFun (x s))
      (-2 * shahDiv a₀ (effRepField u a₀) (piZero a₀ (x t))) t := by
  have hd_coord (i : ι) (a : A i) :
      HasDerivAt (fun s ↦ Real.log (x s i a))
        ((payoffField u (x t) i a - GameTheory.multilinearPayoff u i (x t))) t := by
    have hproj : HasDerivAt (fun s ↦ x s i a) (repField u (x t) i a) t :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) i)).hasFDerivAt.comp_hasDerivAt
        t hx_deriv
    have hpos : 0 < x t i a := (hx_mem i).1 a
    refine (hproj.log hpos.ne').congr_deriv ?_
    rw [repField_apply, ← multilinearPayoff_eq_sum_payoffField]
    field_simp [hpos.ne']
  have hd_sum :
      HasDerivAt (fun s ↦ energyFun (x s))
        (∑ i : ι, -∑ a : A i, (payoffField u (x t) i a - GameTheory.multilinearPayoff u i (x t)))
        t := by
    have heq : (fun s ↦ energyFun (x s)) =
        fun s ↦ ∑ i : ι,
          -((Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i) : ℝ) +
            ∑ a : A i, Real.log (x s i a)) := rfl
    rw [heq]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((HasDerivAt.fun_sum fun a _ ↦ hd_coord i a).const_add _).neg
  refine hd_sum.congr_deriv ?_
  have hpi : piZero a₀ (x t) ∈ openCornerOfCube a₀ :=
    piZero_mem_openCornerOfCube_of_mem a₀ hx_mem
  rw [shahDiv_effRepField_eq u a₀ hpi, iotaZero_piZero_eq_self a₀ fun i ↦ (hx_mem i).2]
  simp only [Finset.sum_neg_distrib]
  ring

/-- **Theorem `thm:constant` (Constant of motion along `(EW)` / `(RD)`)**
(`Body/Results.tex:108-112`, `App-Incompressible.tex:248-280`): if the game is incompressible
(equivalently harmonic), then
`energyFun (ewStrategy u y₀ t) = energyFun (ewStrategy u y₀ 0)` for all $t \in \mathbb{R}$. -/
theorem energyFun_ewStrategy_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {a₀ : ∀ i, A i} (hinc : IsIncompressibleGame u a₀)
    (y₀ : Weights ι A) (t : ℝ) :
    energyFun (ewStrategy u y₀ t) = energyFun (ewStrategy u y₀ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ energyFun (ewStrategy u y₀ r)) 0 s := by
    intro s
    have hd0 := hasDerivAt_energyFun_along_repField a₀ u
      (ewStrategy_mem_interiorSimplexWeights u y₀ s) (hasDerivAt_ewStrategy u y₀ s)
    rw [← effEwStrategy_def] at hd0
    exact hd0.congr_deriv (by rw [hinc _ (effEwStrategy_mem_openCornerOfCube a₀ u y₀ s), mul_zero])
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

theorem energyFun_ewStrategy_eq_of_isHarmonicGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} (hharm : IsHarmonicGame u) (y₀ : Weights ι A) (t : ℝ) :
    energyFun (ewStrategy u y₀ t) = energyFun (ewStrategy u y₀ 0) := by
  let a₀ : ∀ i, A i := fun i ↦ Classical.arbitrary (A i)
  exact energyFun_ewStrategy_eq
    ((isHarmonicGame_iff_isIncompressibleGame u a₀).mp hharm) y₀ t

/-- Conservation of `energyFun` along any smooth/differentiable `(RD)` trajectory in
`interiorSimplexWeights` for a harmonic/incompressible game. -/
theorem energyFun_eq_of_hasDerivAt_repField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} (hharm : IsHarmonicGame u) {x : ℝ → Weights ι A}
    (hx_mem : ∀ s, x s ∈ interiorSimplexWeights)
    (hx_deriv : ∀ s, HasDerivAt x (repField u (x s)) s) (t : ℝ) :
    energyFun (x t) = energyFun (x 0) := by
  have hne : ∀ i, Nonempty (A i) := fun i ↦ by
    by_contra hemp
    have h0 : ∑ a : A i, x 0 i a = 0 := Finset.sum_eq_zero fun a _ ↦ (hemp ⟨a⟩).elim
    linarith [(hx_mem 0 i).2]
  let a₀ : ∀ i, A i := fun i ↦ Classical.arbitrary (A i)
  have hinc := (isHarmonicGame_iff_isIncompressibleGame u a₀).mp hharm
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ energyFun (x r)) 0 s := by
    intro s
    have hd0 := hasDerivAt_energyFun_along_repField a₀ u (hx_mem s) (hx_deriv s)
    rw [hinc _ (piZero_mem_openCornerOfCube_of_mem a₀ (hx_mem s)), mul_zero] at hd0
    exact hd0
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Strict convexity of `energyFun` on the open positive orthant (`App-Incompressible.tex:281`). -/
theorem strictConvexOn_posOrthant_energyFun {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] :
    StrictConvexOn ℝ (posOrthant (ι := ι) (A := A)) energyFun := by
  have hconv : Convex ℝ (posOrthant (ι := ι) (A := A)) := by
    intro x hx y hy a b ha hb _ i c
    have hxpos : 0 < x i c := hx i c
    have hypos : 0 < y i c := hy i c
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      simpa using mul_pos hb_pos hypos
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hxpos) (mul_nonneg hb hypos.le)
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hneg : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.neg
  have hdiff : ∃ i₀ : ι, ∃ a₀ : A i₀, x i₀ a₀ ≠ y i₀ a₀ := by
    by_contra hall
    push Not at hall
    exact hxy (funext fun i ↦ funext fun c ↦ hall i c)
  rcases hdiff with ⟨i₀, a₀, hneq⟩
  have hle_coord (i : ι) (c : A i) :
      -Real.log ((a • x + b • y) i c) ≤ a * (-Real.log (x i c)) + b * (-Real.log (y i c)) := by
    simpa [smul_eq_mul] using hneg.convexOn.2 (hx i c) (hy i c) ha.le hb.le hab
  have hlt_coord :
      -Real.log ((a • x + b • y) i₀ a₀) <
        a * (-Real.log (x i₀ a₀)) + b * (-Real.log (y i₀ a₀)) := by
    simpa [smul_eq_mul] using hneg.2 (hx i₀ a₀) (hy i₀ a₀) hneq ha hb hab
  have hlt_player :
      energyPlayer ((a • x + b • y) i₀) <
        a * energyPlayer (x i₀) + b * energyPlayer (y i₀) := by
    have hsum_lt :
        (∑ c : A i₀, -Real.log ((a • x + b • y) i₀ c)) <
          ∑ c : A i₀, (a * (-Real.log (x i₀ c)) + b * (-Real.log (y i₀ c))) :=
      Finset.sum_lt_sum (fun c _ ↦ hle_coord i₀ c) ⟨a₀, Finset.mem_univ a₀, hlt_coord⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at hsum_lt
    simp only [energyPlayer_def]
    set M : ℝ := (Fintype.card (A i₀) : ℝ) * Real.log (Fintype.card (A i₀) : ℝ)
    have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith
  have hle_player (i : ι) :
      energyPlayer ((a • x + b • y) i) ≤
        a * energyPlayer (x i) + b * energyPlayer (y i) := by
    have hsum_le :
        (∑ c : A i, -Real.log ((a • x + b • y) i c)) ≤
          ∑ c : A i, (a * (-Real.log (x i c)) + b * (-Real.log (y i c))) :=
      Finset.sum_le_sum fun c _ ↦ hle_coord i c
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at hsum_le
    simp only [energyPlayer_def]
    set M : ℝ := (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i) : ℝ)
    have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith
  have hlt_total :
      ∑ i : ι, energyPlayer ((a • x + b • y) i) <
        ∑ i : ι, (a * energyPlayer (x i) + b * energyPlayer (y i)) :=
    Finset.sum_lt_sum (fun i _ ↦ hle_player i) ⟨i₀, Finset.mem_univ i₀, hlt_player⟩
  simpa [energyFun_def, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul] using hlt_total

theorem convex_interiorSimplexWeights {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)] :
    Convex ℝ (interiorSimplexWeights (ι := ι) (A := A)) := by
  intro x hx y hy a b ha hb hab i
  refine ⟨fun c ↦ ?_, ?_⟩
  · have hxpos := (hx i).1 c
    have hypos := (hy i).1 c
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      simpa using mul_pos hb_pos hypos
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hxpos) (mul_nonneg hb hypos.le)
  · calc ∑ c : A i, (a • x + b • y) i c
        = a * ∑ c : A i, x i c + b * ∑ c : A i, y i c := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = a * 1 + b * 1 := by rw [(hx i).2, (hy i).2]
      _ = 1 := by linarith

theorem strictConvexOn_interiorSimplexWeights_energyFun {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] :
    StrictConvexOn ℝ (interiorSimplexWeights (ι := ι) (A := A)) energyFun :=
  (strictConvexOn_posOrthant_energyFun (ι := ι) (A := A)).subset
    (interiorSimplexWeights_subset_posOrthant (ι := ι) (A := A)) convex_interiorSimplexWeights

theorem convex_sublevel_energyFun {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (C : ℝ) :
    Convex ℝ {x ∈ interiorSimplexWeights (ι := ι) (A := A) | energyFun x ≤ C} := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_interiorSimplexWeights hx.1 hy.1 ha hb hab, ?_⟩
  have hle := strictConvexOn_interiorSimplexWeights_energyFun.convexOn.2 hx.1 hy.1 ha hb hab
  have hcomb : a * energyFun x + b * energyFun y ≤ C := by
    calc a * energyFun x + b * energyFun y ≤ a * C + b * C :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = (a + b) * C := by ring
      _ = C := by rw [hab, one_mul]
  exact hle.trans hcomb

/-- Sublevel sets of `energyFun` on `interiorSimplexWeights` are compact
(`App-Incompressible.tex:281`). -/
theorem isCompact_sublevel_energyFun {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (C : ℝ) :
    IsCompact {x ∈ interiorSimplexWeights (ι := ι) (A := A) | energyFun x ≤ C} := by
  let M₀ : ℝ := ∑ i : ι, (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i) : ℝ)
  let ε : ℝ := Real.exp (-(C + M₀))
  have hε_pos : 0 < ε := Real.exp_pos _
  let T : Set (Weights ι A) := {x | ∀ i a, ε ≤ x i a}
  let S : Set (Weights ι A) := {x ∈ interiorSimplexWeights (ι := ι) (A := A) | energyFun x ≤ C}
  let K : Set (Weights ι A) :=
    (T ∩ {x | energyFun x ≤ C}) ∩ {x | ∀ i, ∑ a : A i, x i a = 1}
  have hSK : S = K := by
    ext x
    constructor
    · rintro ⟨hx_int, hxC⟩
      refine ⟨⟨fun i a ↦ ?_, hxC⟩, fun i ↦ (hx_int i).2⟩
      have hxle1 (j : ι) (b : A j) : x j b ≤ 1 := by
        calc x j b ≤ ∑ c : A j, x j c :=
              Finset.single_le_sum (fun c _ ↦ ((hx_int j).1 c).le) (Finset.mem_univ b)
          _ = 1 := (hx_int j).2
      have hlog_nn (j : ι) (b : A j) : 0 ≤ -Real.log (x j b) :=
        neg_nonneg.mpr (Real.log_nonpos ((hx_int j).1 b).le (hxle1 j b))
      have hsingle : -Real.log (x i a) ≤ ∑ j : ι, ∑ b : A j, -Real.log (x j b) := by
        calc -Real.log (x i a) ≤ ∑ b : A i, -Real.log (x i b) :=
              Finset.single_le_sum (fun b _ ↦ hlog_nn i b) (Finset.mem_univ a)
          _ ≤ ∑ j : ι, ∑ b : A j, -Real.log (x j b) :=
              Finset.single_le_sum (f := fun j : ι ↦ ∑ b : A j, -Real.log (x j b))
                (fun j _ ↦ Finset.sum_nonneg fun b _ ↦ hlog_nn j b) (Finset.mem_univ i)
      have hsum_eq : (∑ j : ι, ∑ b : A j, -Real.log (x j b)) = energyFun x + M₀ := by
        simp only [energyFun_def, energyPlayer_def, M₀, Finset.sum_neg_distrib,
          Finset.sum_add_distrib, neg_add_rev]
        ring
      have hlog_ge : -(C + M₀) ≤ Real.log (x i a) := by linarith
      calc ε = Real.exp (-(C + M₀)) := rfl
        _ ≤ Real.exp (Real.log (x i a)) := Real.exp_le_exp.mpr hlog_ge
        _ = x i a := Real.exp_log ((hx_int i).1 a)
    · rintro ⟨⟨hxT, hxC⟩, hxsum⟩
      exact ⟨fun i ↦ ⟨fun a ↦ hε_pos.trans_le (hxT i a), hxsum i⟩, hxC⟩
  change IsCompact S
  rw [hSK]
  have hT_closed : IsClosed T := by
    have heq : T = ⋂ i : ι, ⋂ a : A i, {x : Weights ι A | ε ≤ x i a} := by
      ext x; simp [T]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun a ↦ ?_
    exact isClosed_le continuous_const ((continuous_apply a).comp (continuous_apply i))
  have hE_cont : ContinuousOn (energyFun (ι := ι) (A := A)) T := by
    change ContinuousOn (fun x ↦ energyFun x) T
    simp only [energyFun_def, energyPlayer_def]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    refine ContinuousOn.neg
      (continuousOn_const.add (continuousOn_finsetSum Finset.univ fun a _ ↦ ?_))
    refine (Real.continuousOn_log.comp
      ((continuous_apply a).comp (continuous_apply i)).continuousOn) fun x hx ↦ ?_
    exact (hε_pos.trans_le (hx i a)).ne'
  have hTE_closed : IsClosed (T ∩ {x | energyFun x ≤ C}) :=
    hE_cont.preimage_isClosed_of_isClosed hT_closed isClosed_Iic
  have hsum_closed : IsClosed {x : Weights ι A | ∀ i, ∑ a : A i, x i a = 1} := by
    have heq : {x : Weights ι A | ∀ i, ∑ a : A i, x i a = 1} =
        ⋂ i : ι, {x : Weights ι A | ∑ a : A i, x i a = 1} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
  have hK_closed : IsClosed K := hTE_closed.inter hsum_closed
  have hK_sub : K ⊆ Metric.closedBall (0 : Weights ι A) 1 := by
    rintro x ⟨⟨hxT, _⟩, hxsum⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    have hxpos : 0 ≤ x i a := (hε_pos.trans_le (hxT i a)).le
    have hxle1 : x i a ≤ 1 := by
      calc x i a ≤ ∑ b : A i, x i b :=
            Finset.single_le_sum (fun b _ ↦ (hε_pos.trans_le (hxT i b)).le) (Finset.mem_univ a)
        _ = 1 := hxsum i
    rw [Real.norm_eq_abs, abs_of_nonneg hxpos]
    exact hxle1
  exact (isCompact_closedBall (0 : Weights ι A) 1).of_isClosed_subset hK_closed hK_sub

end ConstantOfMotion

end Papers.arxiv_2405_07224
