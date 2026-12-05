module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17553.DirichletSpectra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Practical Identifiability and Multi-Experiment Dirichlet Recovery

This module formalizes Section 5 practical identifiability and the Section 6 multi-experiment
Dirichlet recovery theorem of `arXiv:2411.17553` under standard Lean axioms using unified
`Interval1DBridge` carriers:

1. **Truncated sine model & Section 5 errata**: `practicalTruncatedIC`, `practicalTruncatedSol`,
   `isLinearParabolicSol_practicalTruncatedSol`, `practicalTruncatedSol_identifiable_of_two_modes`,
   `practicalTruncatedSol_dominant_decay`, and `practical_printed_exp_counterexample`.
2. **Two-experiment Dirichlet recovery on `(0, ℓ)`**: `dirichlet_two_experiment_identifiable` and
   `dirichlet_two_experiment_parabolic_identifiable`.

## Main declarations

* `Papers.«arxiv-2411.17553».practicalTruncatedIC`, `practicalTruncatedSol`,
  `isLinearParabolicSol_practicalTruncatedSol`, `practicalTruncatedSol_identifiable_of_two_modes`,
  `practicalTruncatedSol_dominant_decay`, `practical_printed_exp_counterexample`.
* `Papers.«arxiv-2411.17553».dirichlet_two_experiment_identifiable`,
  `dirichlet_two_experiment_parabolic_identifiable`.

## Source correspondence

Formalizes `arXiv:2411.17553` (`main.tex`), Section 5
(`\label{sec:practical}`, `\label{practical_ic}`, lines 843--882) and Section 6
(`\label{sec:discussion}`, lines 884--893). (Section 3.1 summary hierarchy theorems are proved in
`Papers.«arxiv-2411.17553».FlowIdentifiability`.)

## Formalization notes

Statement formalization notes (detailed in `README.md#formalization-notes`):
1. In Section 5 (`main.tex:865`), the printed formula $u(x,t) = \sum_{n=1}^N C_n
   \mathrm{e}^{\lambda_n t}\phi_n(x)$ prints positive $\lambda_n = (n\pi/\ell)^2$ in the
   exponent instead of $c - d(n\pi/\ell)^2$, and `main.tex:868, 881` write $\{C_n\}_{n=0}^N$
   whereas `\label{practical_ic}` starts at $n = 1$ (`practical_printed_exp_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open Filter
open scoped Topology

private lemma prac_hasDerivAt_rexp_mul (μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t :=
  (((hasDerivAt_id' t).const_mul μ).congr_deriv (mul_one μ)).exp.congr_deriv (mul_comm _ _)

private lemma prac_hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * x)) x :=
  (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).sin.congr_deriv (mul_comm _ _)

private lemma prac_hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * x))) x := by
  convert (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).cos using 1; ring

private lemma prac_param1D_eq_triple (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    A = param1D A.1 (A.2.1 0) A.2.2 := by
  refine Prod.ext (param1D_fst ..).symm (Prod.ext ?_ (param1D_growth ..).symm)
  ext i; fin_cases i; exact (param1D_drift_zero ..).symm

/-! ### 1. Practical Truncated Sine Model and Analytical Solution (`\label{practical_ic}`) -/

/-- $N$-mode truncated Dirichlet sine expansion (`\label{practical_ic}`). -/
def practicalTruncatedIC (ℓ : ℝ) (N : ℕ) (C : ℕ → ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x ↦ ∑ n ∈ Finset.Icc 1 N, C n * Real.sin (n * Real.pi * x 0 / ℓ)

theorem practicalTruncatedIC_def (ℓ : ℝ) (N : ℕ) (C : ℕ → ℝ) :
    practicalTruncatedIC ℓ N C =
      fun x ↦ ∑ n ∈ Finset.Icc 1 N, C n * Real.sin (n * Real.pi * x 0 / ℓ) := by rfl

@[simp, grind =]
theorem practicalTruncatedIC_apply (ℓ : ℝ) (N : ℕ) (C : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    practicalTruncatedIC ℓ N C x =
      ∑ n ∈ Finset.Icc 1 N, C n * Real.sin (n * Real.pi * x 0 / ℓ) := by rfl

/-- Exact analytical trajectory associated with `practicalTruncatedIC ℓ N C`. -/
def practicalTruncatedSol (ℓ d c : ℝ) (N : ℕ) (C : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  fun x t ↦ ∑ n ∈ Finset.Icc 1 N,
    C n * Real.exp ((c - d * (n * Real.pi / ℓ) ^ 2) * t) * Real.sin (n * Real.pi * x 0 / ℓ)

theorem practicalTruncatedSol_def (ℓ d c : ℝ) (N : ℕ) (C : ℕ → ℝ) :
    practicalTruncatedSol ℓ d c N C = fun x t ↦ ∑ n ∈ Finset.Icc 1 N,
      C n * Real.exp ((c - d * (n * Real.pi / ℓ) ^ 2) * t) *
        Real.sin (n * Real.pi * x 0 / ℓ) := by rfl

@[simp, grind =]
theorem practicalTruncatedSol_apply (ℓ d c : ℝ) (N : ℕ) (C : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    practicalTruncatedSol ℓ d c N C x t = ∑ n ∈ Finset.Icc 1 N,
      C n * Real.exp ((c - d * (n * Real.pi / ℓ) ^ 2) * t) *
        Real.sin (n * Real.pi * x 0 / ℓ) := by rfl

/-- `practicalTruncatedSol ℓ d c N C` solves `IsLinearParabolicSol` on unified
`openInterval1D ℓ` under homogeneous Dirichlet boundary conditions. -/
theorem isLinearParabolicSol_practicalTruncatedSol {ℓ : ℝ} (hℓ : 0 < ℓ) (d c T : ℝ) (N : ℕ)
    (C : ℕ → ℝ) :
    IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      (param1D d 0 c) (practicalTruncatedIC ℓ N C) (practicalTruncatedSol ℓ d c N C) := by
  have hsum : ∀ s : Finset ℕ,
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        (param1D d 0 c) (fun x ↦ ∑ n ∈ s, C n * Real.sin (n * Real.pi * x 0 / ℓ))
        (fun x t ↦ ∑ n ∈ s, dirichletNoDriftModeSol ℓ d c (C n) n x t) := fun s ↦ by
    refine Finset.induction_on s ?_ fun k s hk ih ↦ ?_
    · rw [isLinearParabolicSol_iff]
      refine ⟨(continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ rfl,
        fun _ _ ↦ ⟨continuousOn_const, contDiffOn_const⟩,
        fun x _ t _ ↦ ?_, fun _ _ ↦ by simp [dirichletBC_iff],
        fun _ _ ↦ ⟨by simp, continuousWithinAt_const⟩⟩
      simp only [Finset.sum_empty]; rw [ellipticOp_const, param1D_growth, mul_zero]
      exact hasDerivAt_const t 0
    · have hk_sol := (isLinearParabolicSol_dirichletNoDriftModeSol_pair (d₁ := d) (c₁ := c)
        (d₂ := d) (c₂ := c) hℓ (C k) T k (by ring)).1
      rw [isLinearParabolicSol_iff] at hk_sol ih ⊢
      have hcont_add : ContinuousOn (Function.uncurry fun x t ↦ ∑ n ∈ insert k s,
          dirichletNoDriftModeSol ℓ d c (C n) n x t)
          (closure (openInterval1D ℓ) ×ˢ Set.Ico 0 T) := by
        have hfn : (Function.uncurry fun x t ↦ ∑ n ∈ insert k s,
            dirichletNoDriftModeSol ℓ d c (C n) n x t) =
            (Function.uncurry (dirichletNoDriftModeSol ℓ d c (C k) k)) +
              (Function.uncurry fun x t ↦ ∑ n ∈ s, dirichletNoDriftModeSol ℓ d c (C n) n x t) :=
          funext fun ⟨x, t⟩ ↦ by
            simp only [Function.uncurry_apply_pair, Pi.add_apply, Finset.sum_insert hk]
        rw [hfn]; exact hk_sol.1.add ih.1
      refine ⟨hcont_add, fun t ht ↦ ?_, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
      · simp_rw [Finset.sum_insert hk]
        exact ⟨(hk_sol.2.1 t ht).1.add (ih.2.1 t ht).1,
          (hk_sol.2.1 t ht).2.add (ih.2.1 t ht).2⟩
      · simp_rw [Finset.sum_insert hk]
        have hopen := (isOpen_openInterval1D ℓ).mem_nhds hx
        rw [show (fun y ↦ dirichletNoDriftModeSol ℓ d c (C k) k y t +
            ∑ n ∈ s, dirichletNoDriftModeSol ℓ d c (C n) n y t) =
          (fun y ↦ dirichletNoDriftModeSol ℓ d c (C k) k y t) +
            (fun y ↦ ∑ n ∈ s, dirichletNoDriftModeSol ℓ d c (C n) n y t) from rfl,
          ellipticOp_fun_add _ ((hk_sol.2.1 t ht).2.contDiffAt hopen)
            ((ih.2.1 t ht).2.contDiffAt hopen)]
        exact (hk_sol.2.2.1 x hx t ht).add (ih.2.2.1 x hx t ht)
      · rw [dirichletBC_iff]; intro x hx
        rw [Finset.sum_insert hk, (dirichletBC_iff _ _).mp (hk_sol.2.2.2.1 t ht) x hx,
          (dirichletBC_iff _ _).mp (ih.2.2.2.1 t ht) x hx, add_zero]
      · simp_rw [Finset.sum_insert hk]
        exact ⟨by rw [(hk_sol.2.2.2.2 x hx).1, (ih.2.2.2.2 x hx).1],
          (hk_sol.2.2.2.2 x hx).2.add (ih.2.2.2.2 x hx).2⟩
  rw [practicalTruncatedIC_def, practicalTruncatedSol_def]
  simp only [dirichletNoDriftModeSol_def] at hsum
  exact hsum (Finset.Icc 1 N)

private lemma prac_integral_cos_int_pi {ℓ : ℝ} (hℓ : 0 < ℓ) {r : ℤ} (hr : r ≠ 0) :
    (∫ s in (0 : ℝ)..ℓ, Real.cos (r * Real.pi * s / ℓ)) = 0 := by
  have hr' : (r : ℝ) * Real.pi / ℓ ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hr) Real.pi_ne_zero) hℓ.ne'
  let G : ℝ → ℝ := fun s ↦ Real.sin (r * Real.pi * s / ℓ) / (r * Real.pi / ℓ)
  have hG : ∀ s : ℝ, HasDerivAt G (Real.cos (r * Real.pi * s / ℓ)) s := fun s ↦ by
    have hlin := ((hasDerivAt_id' s).const_mul ((r : ℝ) * Real.pi / ℓ)).congr_deriv (mul_one _)
    have hdiv := (hlin.sin.congr_deriv (mul_comm _ _)).div_const ((r : ℝ) * Real.pi / ℓ)
    refine (hdiv.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [hr'])
    filter_upwards with u; dsimp [G]; congr 2; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.cos (r * Real.pi * s / ℓ))
      MeasureTheory.volume 0 ℓ :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const ℓ)).intervalIntegrable
      0 ℓ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG s) hint]
  simp only [G, mul_zero, zero_div, Real.sin_zero, mul_div_cancel_right₀ _ hℓ.ne',
    Real.sin_int_mul_pi, sub_self]

private lemma prac_integral_sin_orthog {ℓ : ℝ} (hℓ : 0 < ℓ) {m n : ℕ} (hm : 0 < m) :
    (∫ s in (0 : ℝ)..ℓ, Real.sin (m * Real.pi * s / ℓ) * Real.sin (n * Real.pi * s / ℓ)) =
      if n = m then ℓ / 2 else 0 := by
  have hcos_int : ∀ r : ℤ, IntervalIntegrable
      (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos (r * Real.pi * s / ℓ)) MeasureTheory.volume 0 ℓ :=
    fun r ↦ (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const ℓ))).intervalIntegrable 0 ℓ
  split_ifs with hnm
  · subst n
    let p : ℤ := 2 * (m : ℤ)
    have hrew : (∫ s in (0 : ℝ)..ℓ,
          Real.sin (m * Real.pi * s / ℓ) * Real.sin (m * Real.pi * s / ℓ)) =
        ∫ s in (0 : ℝ)..ℓ,
          ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (p * Real.pi * s / ℓ)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hcos := Real.cos_add (m * Real.pi * s / ℓ) (m * Real.pi * s / ℓ)
      have hsq := Real.sin_sq_add_cos_sq (m * Real.pi * s / ℓ)
      have hp : (p : ℝ) * Real.pi * s / ℓ =
          m * Real.pi * s / ℓ + m * Real.pi * s / ℓ := by dsimp [p]; push_cast; ring
      rw [hp, hcos]; linarith
    rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const (hcos_int p),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      prac_integral_cos_int_pi hℓ (by dsimp [p]; omega)]
    simp [smul_eq_mul]; ring
  · let p : ℤ := (m : ℤ) - (n : ℤ)
    let q : ℤ := (m : ℤ) + (n : ℤ)
    have hrew : (∫ s in (0 : ℝ)..ℓ,
          Real.sin (m * Real.pi * s / ℓ) * Real.sin (n * Real.pi * s / ℓ)) =
        ∫ s in (0 : ℝ)..ℓ,
          ((1 / 2 : ℝ) * Real.cos (p * Real.pi * s / ℓ) -
            (1 / 2 : ℝ) * Real.cos (q * Real.pi * s / ℓ)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hc1 := Real.cos_sub (m * Real.pi * s / ℓ) (n * Real.pi * s / ℓ)
      have hc2 := Real.cos_add (m * Real.pi * s / ℓ) (n * Real.pi * s / ℓ)
      have hp : (p : ℝ) * Real.pi * s / ℓ = m * Real.pi * s / ℓ - n * Real.pi * s / ℓ := by
        dsimp [p]; push_cast; ring
      have hq : (q : ℝ) * Real.pi * s / ℓ = m * Real.pi * s / ℓ + n * Real.pi * s / ℓ := by
        dsimp [q]; push_cast; ring
      rw [hp, hq, hc1, hc2]; ring
    rw [hrew, intervalIntegral.integral_sub (hcos_int p) (hcos_int q),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      prac_integral_cos_int_pi hℓ (by dsimp [p]; omega),
      prac_integral_cos_int_pi hℓ (by dsimp [q]; omega)]
    ring

/-- Multi-mode structural identifiability (`\label{sec:practical}`): if $1 \le m < k \le N$ satisfy
$C_m \neq 0$ and $C_k \neq 0$, then agreement of `practicalTruncatedSol` on
`openInterval1D ℓ ×ˢ Set.Ioo 0 T` ($\ell > 0, T > 0$) uniquely determines $d_1 = d_2$ and
$c_1 = c_2$. -/
theorem practicalTruncatedSol_identifiable_of_two_modes {ℓ d₁ c₁ d₂ c₂ T : ℝ}
    (hℓ : 0 < ℓ) (hT : 0 < T) {N m k : ℕ} {C : ℕ → ℝ}
    (hm_ge : 1 ≤ m) (hmk : m < k) (hk_le : k ≤ N) (hCm : C m ≠ 0) (hCk : C k ≠ 0)
    (heq : ∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T,
      practicalTruncatedSol ℓ d₁ c₁ N C x t = practicalTruncatedSol ℓ d₂ c₂ N C x t) :
    d₁ = d₂ ∧ c₁ = c₂ := by
  let t₀ := T / 2
  have ht₀ : t₀ ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hsum_cont : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ),
      (∀ n ∈ S, Continuous (g n)) → Continuous (fun s ↦ ∑ n ∈ S, g n s) := fun S g ↦ by
    refine Finset.induction_on S (fun _ ↦ by simpa using continuous_const) fun a S ha ih hg ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).add (ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn))
  have hsum_int : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ), (∀ n ∈ S, Continuous (g n)) →
      (∫ s in (0 : ℝ)..ℓ, ∑ n ∈ S, g n s) = ∑ n ∈ S, ∫ s in (0 : ℝ)..ℓ, g n s := fun S g ↦ by
    refine Finset.induction_on S (fun _ ↦ by simp) fun a S ha ih hg ↦ ?_
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add
      ((hg a (Finset.mem_insert_self a S)).intervalIntegrable 0 ℓ)
      ((hsum_cont S g fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)).intervalIntegrable 0 ℓ),
      ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)]
  have hmode_eq : ∀ j ∈ Finset.Icc 1 N, 0 < j → C j ≠ 0 →
      c₁ - d₁ * (j * Real.pi / ℓ) ^ 2 = c₂ - d₂ * (j * Real.pi / ℓ) ^ 2 := by
    intro j hj hj_pos hCj
    let f : ℝ → ℝ → ℝ → ℝ := fun d c s ↦
      practicalTruncatedSol ℓ d c N C (euclideanFin1EquivReal.symm s) t₀
    have hf_cont : ∀ d c : ℝ, Continuous (f d c) := fun d c ↦ by
      have hfn : f d c = fun s ↦ ∑ n ∈ Finset.Icc 1 N,
          C n * Real.exp ((c - d * (n * Real.pi / ℓ) ^ 2) * t₀) *
            Real.sin (n * Real.pi * s / ℓ) := by
        ext s; simp [f, practicalTruncatedSol_apply]
      rw [hfn]
      exact hsum_cont _ _ fun n _ ↦ continuous_const.mul
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const ℓ))
    have hf_Icc : Set.EqOn (f d₁ c₁) (f d₂ c₂) (Set.Icc 0 ℓ) :=
      (show Set.EqOn (f d₁ c₁) (f d₂ c₂) (Set.Ioo 0 ℓ) from fun s hs ↦
        heq (euclideanFin1EquivReal.symm s) (by simpa using hs) t₀ ht₀).of_subset_closure
        (hf_cont d₁ c₁).continuousOn (hf_cont d₂ c₂).continuousOn
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge
    have hproj : ∀ d c : ℝ,
        (∫ s in (0 : ℝ)..ℓ, Real.sin (j * Real.pi * s / ℓ) * f d c s) =
          C j * Real.exp ((c - d * (j * Real.pi / ℓ) ^ 2) * t₀) * (ℓ / 2) := fun d c ↦ by
      let term : ℕ → ℝ → ℝ := fun n s ↦
        (C n * Real.exp ((c - d * (n * Real.pi / ℓ) ^ 2) * t₀)) *
          (Real.sin (j * Real.pi * s / ℓ) * Real.sin (n * Real.pi * s / ℓ))
      have hfn : (fun s : ℝ ↦ Real.sin (j * Real.pi * s / ℓ) * f d c s) =
          fun s ↦ ∑ n ∈ Finset.Icc 1 N, term n s := by
        ext s; simp only [f, term, practicalTruncatedSol_apply, euclideanFin1EquivReal_symm_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfn, hsum_int (Finset.Icc 1 N) term fun n _ ↦ continuous_const.mul
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const ℓ)).mul
          (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const ℓ)))]
      simp_rw [term, intervalIntegral.integral_const_mul, prac_integral_sin_orthog hℓ hj_pos,
        mul_ite, mul_zero, Finset.sum_ite_eq' (Finset.Icc 1 N) j]
      simp only [hj, ↓reduceIte]
    have hint_eq : (∫ s in (0 : ℝ)..ℓ, Real.sin (j * Real.pi * s / ℓ) * f d₁ c₁ s) =
        ∫ s in (0 : ℝ)..ℓ, Real.sin (j * Real.pi * s / ℓ) * f d₂ c₂ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hℓ.le] at hs; rw [hf_Icc hs]
    rw [hproj d₁ c₁, hproj d₂ c₂] at hint_eq
    exact mul_right_cancel₀ (half_pos hT).ne'
      (Real.exp_injective (mul_left_cancel₀ hCj (mul_right_cancel₀ (half_pos hℓ).ne' hint_eq)))
  have hm_eq := hmode_eq m (Finset.mem_Icc.mpr ⟨hm_ge, hmk.le.trans hk_le⟩) hm_ge hCm
  have hk_eq := hmode_eq k (Finset.mem_Icc.mpr ⟨hm_ge.trans hmk.le, hk_le⟩)
    (zero_lt_one.trans (hm_ge.trans_lt hmk)) hCk
  have hdiff : (d₁ - d₂) * ((k * Real.pi / ℓ) ^ 2 - (m * Real.pi / ℓ) ^ 2) = 0 := by linarith
  have hfreq_lt : m * Real.pi / ℓ < k * Real.pi / ℓ :=
    (div_lt_div_iff_of_pos_right hℓ).mpr
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmk) Real.pi_pos)
  have hm_nn : 0 ≤ (m : ℝ) * Real.pi / ℓ := by positivity
  have hd_eq : d₁ = d₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by nlinarith))
  exact ⟨hd_eq, by subst hd_eq; linarith⟩

/-- Dominant-mode exponential decay (`\label{sec:practical}`): for $d > 0$, $\ell > 0$, and
$N \ge 1$, rescaling `practicalTruncatedSol` by $\mathrm{e}^{-(c - d(\pi / \ell)^2)t}$ converges at
rate $\mathrm{e}^{-3d(\pi / \ell)^2 t}$ toward $C_1 \sin(\pi x_0 / \ell)$ as $t \to \infty$. -/
theorem practicalTruncatedSol_dominant_decay {ℓ d : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) (c : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (C : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (∀ t ≥ 0,
      |Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) * practicalTruncatedSol ℓ d c N C x t -
          C 1 * Real.sin (Real.pi * x 0 / ℓ)| ≤
        (∑ k ∈ Finset.Icc 2 N, |C k|) * Real.exp (-3 * d * (Real.pi / ℓ) ^ 2 * t)) ∧
      Tendsto (fun t : ℝ ↦
        Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) * practicalTruncatedSol ℓ d c N C x t -
          C 1 * Real.sin (Real.pi * x 0 / ℓ)) atTop (nhds 0) := by
  have hIcc_split : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hbound : ∀ t ≥ 0,
      |Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) * practicalTruncatedSol ℓ d c N C x t -
          C 1 * Real.sin (Real.pi * x 0 / ℓ)| ≤
        (∑ k ∈ Finset.Icc 2 N, |C k|) * Real.exp (-3 * d * (Real.pi / ℓ) ^ 2 * t) := fun t ht ↦ by
    rw [practicalTruncatedSol_apply, hIcc_split, Finset.sum_insert (by simp), mul_add]
    have h1 : Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) *
        (C 1 * Real.exp ((c - d * ((1 : ℕ) * Real.pi / ℓ) ^ 2) * t) *
          Real.sin ((1 : ℕ) * Real.pi * x 0 / ℓ)) = C 1 * Real.sin (Real.pi * x 0 / ℓ) := by
      simp only [Nat.cast_one, one_mul]
      rw [show Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) *
          (C 1 * Real.exp ((c - d * (Real.pi / ℓ) ^ 2) * t) * Real.sin (Real.pi * x 0 / ℓ)) =
        C 1 * (Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) *
          Real.exp ((c - d * (Real.pi / ℓ) ^ 2) * t)) * Real.sin (Real.pi * x 0 / ℓ) by ring,
        ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1, add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hrew : Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) *
        (C k * Real.exp ((c - d * (k * Real.pi / ℓ) ^ 2) * t) *
          Real.sin (k * Real.pi * x 0 / ℓ)) =
        C k * Real.exp (-d * ((k : ℝ) ^ 2 - 1) * (Real.pi / ℓ) ^ 2 * t) *
          Real.sin (k * Real.pi * x 0 / ℓ) := by
      rw [show Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) *
          (C k * Real.exp ((c - d * (k * Real.pi / ℓ) ^ 2) * t) *
            Real.sin (k * Real.pi * x 0 / ℓ)) =
        C k * (Real.exp (-(c - d * (Real.pi / ℓ) ^ 2) * t) *
          Real.exp ((c - d * (k * Real.pi / ℓ) ^ 2) * t)) *
          Real.sin (k * Real.pi * x 0 / ℓ) by ring, ← Real.exp_add]
      congr 2; congr 1; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-d * ((k : ℝ) ^ 2 - 1) * (Real.pi / ℓ) ^ 2 * t) ≤
        Real.exp (-3 * d * (Real.pi / ℓ) ^ 2 * t) := by
      apply Real.exp_le_exp.mpr
      have hk_sq : 3 ≤ (k : ℝ) ^ 2 - 1 := by nlinarith
      have hfac : 0 ≤ d * (Real.pi / ℓ) ^ 2 * t := by positivity
      nlinarith
    calc
      |C k| * Real.exp (-d * ((k : ℝ) ^ 2 - 1) * (Real.pi / ℓ) ^ 2 * t) *
          |Real.sin (k * Real.pi * x 0 / ℓ)|
          ≤ |C k| * Real.exp (-d * ((k : ℝ) ^ 2 - 1) * (Real.pi / ℓ) ^ 2 * t) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ |C k| * Real.exp (-3 * d * (Real.pi / ℓ) ^ 2 * t) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
  refine ⟨hbound, ?_⟩
  have hrate_neg : -3 * d * (Real.pi / ℓ) ^ 2 < 0 := by
    have hpos : 0 < 3 * d * (Real.pi / ℓ) ^ 2 := by positivity
    linarith
  have htend_exp : Tendsto (fun t : ℝ ↦ Real.exp (-3 * d * (Real.pi / ℓ) ^ 2 * t))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hrate_neg)
  have htend_rhs : Tendsto
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 2 N, |C k|) * Real.exp (-3 * d * (Real.pi / ℓ) ^ 2 * t))
      atTop (nhds 0) := by
    convert htend_exp.const_mul (∑ k ∈ Finset.Icc 2 N, |C k|) using 2
    rw [mul_zero]
  exact squeeze_zero_norm'
    (eventually_ge_atTop 0 |>.mono fun t ht ↦ by rw [Real.norm_eq_abs]; exact hbound t ht)
    htend_rhs

/-- Compiling disproof of the Section 5 printed exponent and $n = 0$ indexing slip
(`main.tex:865, 868, 881`): at $(c, d) = (1, 1/20)$ on $(0, 1)$,
$\mathrm{e}^{\pi^2 t}\sin(\pi x_0)$ fails to solve $u_t = \frac{1}{20} u_{xx} + u$ whereas
`practicalTruncatedSol 1 (1/20) 1 1 (fun _ ↦ 1)` solves it, and the $n = 0$ sine mode vanishes
identically. -/
theorem practical_printed_exp_counterexample :
    let u_printed : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun x t ↦ Real.exp (Real.pi ^ 2 * t) * Real.sin (Real.pi * x 0)
    ¬ IsLinearParabolicSol (openInterval1D 1) 1 (dirichletBC (boundary1D 1))
        (param1D (1 / 20) 0 1) (practicalTruncatedIC 1 1 (fun _ ↦ 1)) u_printed ∧
      IsLinearParabolicSol (openInterval1D 1) 1 (dirichletBC (boundary1D 1))
        (param1D (1 / 20) 0 1) (practicalTruncatedIC 1 1 (fun _ ↦ 1))
        (practicalTruncatedSol 1 (1 / 20) 1 1 (fun _ ↦ 1)) ∧
      (∀ (ℓ d c : ℝ) (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
        C₀ * Real.exp ((c - d * (((0 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2) * t) *
          Real.sin (((0 : ℕ) : ℝ) * Real.pi * x 0 / ℓ) = 0) := by
  refine ⟨fun hbad ↦ ?_, isLinearParabolicSol_practicalTruncatedSol zero_lt_one _ _ _ _ _,
    fun _ _ _ _ _ _ ↦ by simp⟩
  rw [isLinearParabolicSol_iff] at hbad
  let x₀ := euclideanFin1EquivReal.symm (1 / 2)
  have hx₀ : x₀ ∈ openInterval1D 1 := mem_openInterval1D_iff.mpr
    (by dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; norm_num)
  have hpde := hbad.2.2.1 x₀ hx₀ (1 / 2) (by norm_num)
  have hsp : ellipticOp (param1D (1 / 20) 0 1)
      (fun y ↦ Real.exp (Real.pi ^ 2 * (1 / 2)) * Real.sin (Real.pi * y 0)) x₀ =
      (1 - (1 / 20) * Real.pi ^ 2) * Real.exp (Real.pi ^ 2 * (1 / 2)) := by
    let φ : ℝ → ℝ := fun s ↦ Real.sin (Real.pi * s)
    have hφ_cd : ContDiff ℝ 2 φ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hd1 : ∀ s : ℝ, deriv φ s = Real.pi * Real.cos (Real.pi * s) :=
      fun s ↦ (prac_hasDerivAt_sin_mul Real.pi s).deriv
    have hd2 : iteratedDeriv 2 φ (1 / 2) = -(Real.pi ^ 2 * Real.sin (Real.pi * (1 / 2))) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
      convert ((prac_hasDerivAt_cos_mul Real.pi (1 / 2)).const_mul Real.pi).deriv using 1; ring
    have heq_fn : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (Real.pi ^ 2 * (1 / 2)) * Real.sin (Real.pi * y 0)) =
        lift1D (Real.exp (Real.pi ^ 2 * (1 / 2)) • φ) :=
      funext fun y ↦ by simp [lift1D_apply, φ]
    rw [heq_fn, ellipticOp_param1D_lift1D,
      SturmLiouville.advDiffOp1D_fun_smul _ _ _ _ hφ_cd.contDiffAt,
      SturmLiouville.advDiffOp1D_apply, show x₀ 0 = 1 / 2 by simp [x₀], hd2]
    dsimp [φ]; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
  rw [hsp] at hpde
  have hfun : (fun t ↦ Real.exp (Real.pi ^ 2 * t) * Real.sin (Real.pi * x₀ 0)) =
      fun t ↦ Real.exp (Real.pi ^ 2 * t) := funext fun t ↦ by
    rw [show x₀ 0 = 1 / 2 by simp [x₀], show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]
  rw [hfun] at hpde
  have heq_rate : Real.pi ^ 2 * Real.exp (Real.pi ^ 2 * (1 / 2)) =
      (1 - (1 / 20) * Real.pi ^ 2) * Real.exp (Real.pi ^ 2 * (1 / 2)) :=
    (prac_hasDerivAt_rexp_mul (Real.pi ^ 2) (1 / 2)).unique hpde
  have hlin : (21 / 20 : ℝ) * Real.pi ^ 2 = 1 := by
    have hmul := mul_right_cancel₀ (Real.exp_ne_zero (Real.pi ^ 2 * (1 / 2))) heq_rate
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-! ### 2. Two-Experiment Dirichlet Identifiability on `openInterval1D ℓ` -/

/-- Two-experiment identifiability in 1D Dirichlet Sturm--Liouville kernels
(`\label{sec:discussion}`): if $\ell > 0$ and $u_{0,1}, u_{0,2} \in C^2(\mathbb{R})$ vanish at
$0, \ell$ and are linearly independent on $[0, \ell]$, no distinct parameter triples can place both
$u_{0,1}$ and $u_{0,2}$ in the 1D Dirichlet kernel of their difference on $[0, \ell]$. -/
theorem dirichlet_two_experiment_identifiable {ℓ : ℝ} (hℓ : 0 < ℓ) {u₀₁ u₀₂ : ℝ → ℝ}
    (hu₁ : ContDiff ℝ 2 u₀₁) (hu₂ : ContDiff ℝ 2 u₀₂)
    (hbc₁ : u₀₁ 0 = 0 ∧ u₀₁ ℓ = 0) (hbc₂ : u₀₂ 0 = 0 ∧ u₀₂ ℓ = 0)
    (hlindep : ∀ α₁ α₂ : ℝ, (∀ s ∈ Set.Icc 0 ℓ, α₁ * u₀₁ s + α₂ * u₀₂ s = 0) → α₁ = 0 ∧ α₂ = 0)
    {d₁ b₁ c₁ d₂ b₂ c₂ : ℝ}
    (hker₁ : ∀ s ∈ Set.Icc 0 ℓ, SturmLiouville.advDiffOp1D (d₁ - d₂) (b₁ - b₂) (c₁ - c₂) u₀₁ s = 0)
    (hker₂ : ∀ s ∈ Set.Icc 0 ℓ,
      SturmLiouville.advDiffOp1D (d₁ - d₂) (b₁ - b₂) (c₁ - c₂) u₀₂ s = 0) :
    (d₁, b₁, c₁) = (d₂, b₂, c₂) := by
  have hne_of : ∀ u : ℝ → ℝ, u 0 = 0 ∧ u ℓ = 0 → ((∀ s ∈ Set.Icc 0 ℓ, u s = 0) → False) →
      ∃ s ∈ Set.Ioo 0 ℓ, u s ≠ 0 := fun u hbc hnot ↦ by
    by_contra! hall
    refine hnot fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact hbc.1
    · rcases eq_or_lt_of_le hs.2 with rfl | h2
      · exact hbc.2
      · exact hall s ⟨h1, h2⟩
  have hne₁ := hne_of u₀₁ hbc₁ fun h ↦ one_ne_zero (hlindep 1 0 fun s hs ↦ by simp [h s hs]).1
  have hne₂ := hne_of u₀₂ hbc₂ fun h ↦ one_ne_zero (hlindep 0 1 fun s hs ↦ by simp [h s hs]).2
  have hno_pos_diff : ∀ d b c : ℝ, 0 < d →
      (∀ s ∈ Set.Icc 0 ℓ, SturmLiouville.advDiffOp1D d b c u₀₁ s = 0) →
      (∀ s ∈ Set.Icc 0 ℓ, SturmLiouville.advDiffOp1D d b c u₀₂ s = 0) → False :=
    fun d b c hd hk₁ hk₂ ↦ by
      have hp₁ := (SturmLiouville.isDirichletEigenpair1D_iff ℓ d b c u₀₁).mpr
        ⟨hu₁, hk₁, hbc₁.1, hbc₁.2, hne₁⟩
      have hp₂ := (SturmLiouville.isDirichletEigenpair1D_iff ℓ d b c u₀₂).mpr
        ⟨hu₂, hk₂, hbc₂.1, hbc₂.2, hne₂⟩
      have hev : SturmLiouville.IsDirichletEigenvalue1D ℓ d b c :=
        (SturmLiouville.isDirichletEigenvalue1D_iff_exists ℓ d b c).mpr ⟨u₀₁, hp₁⟩
      obtain ⟨n, hn, rfl⟩ := (SturmLiouville.isDirichletEigenvalue1D_iff hd hℓ).mp hev
      obtain ⟨α₁, hα₁, heq₁⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D hd hℓ hn hp₁
      obtain ⟨α₂, _, heq₂⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D hd hℓ hn hp₂
      exact hα₁ (neg_eq_zero.mp
        (hlindep α₂ (-α₁) fun s hs ↦ by rw [heq₁ s hs, heq₂ s hs]; ring).2)
  rcases lt_trichotomy (d₁ - d₂) 0 with hd_neg | hd_zero | hd_pos
  · refine False.elim (hno_pos_diff (d₂ - d₁) (b₂ - b₁) (c₂ - c₁) (by linarith)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_))
    · have h := hker₁ s hs; rw [SturmLiouville.advDiffOp1D_apply] at h ⊢; linarith
    · have h := hker₂ s hs; rw [SturmLiouville.advDiffOp1D_apply] at h ⊢; linarith
  · have hd_eq : d₁ = d₂ := sub_eq_zero.mp hd_zero
    subst hd_eq; rw [sub_self] at hker₁
    by_contra hne_param
    have hbc_ne : b₁ - b₂ ≠ 0 ∨ c₁ - c₂ ≠ 0 := by
      by_contra! hboth
      exact hne_param (by rw [sub_eq_zero.mp hboth.1, sub_eq_zero.mp hboth.2])
    exact SturmLiouville.not_isDirichletEigenvalue1D_of_zero_diffusion hℓ hbc_ne
      ((SturmLiouville.isDirichletEigenvalue1D_iff_exists _ _ _ _).mpr
        ⟨u₀₁, (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mpr
          ⟨hu₁, hker₁, hbc₁.1, hbc₁.2, hne₁⟩⟩)
  · exact False.elim (hno_pos_diff (d₁ - d₂) (b₁ - b₂) (c₁ - c₂) hd_pos hker₁ hker₂)

/-- Parabolic two-experiment identifiability corollary directly on unified `openInterval1D ℓ`
assuming only classical closure-continuous / interior-$C^2$ regularity
(`ContinuousOn _ (closure _) ∧ ContDiffOn ℝ 2 _ (openInterval1D ℓ)`). -/
theorem dirichlet_two_experiment_parabolic_identifiable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    {u₀₁ u₀₂ : ℝ → ℝ}
    (hu₁ : ContinuousOn (lift1D u₀₁) (closure (openInterval1D ℓ)) ∧
      ContDiffOn ℝ 2 (lift1D u₀₁) (openInterval1D ℓ))
    (hu₂ : ContinuousOn (lift1D u₀₂) (closure (openInterval1D ℓ)) ∧
      ContDiffOn ℝ 2 (lift1D u₀₂) (openInterval1D ℓ))
    (hbc₁ : u₀₁ 0 = 0 ∧ u₀₁ ℓ = 0) (hbc₂ : u₀₂ 0 = 0 ∧ u₀₂ ℓ = 0)
    (hlindep : ∀ α₁ α₂ : ℝ, (∀ s ∈ Set.Icc 0 ℓ, α₁ * u₀₁ s + α₂ * u₀₂ s = 0) → α₁ = 0 ∧ α₂ = 0)
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hsol₁_A₁ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      A₁ (lift1D u₀₁) u₁)
    (hsol₁_A₂ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      A₂ (lift1D u₀₁) u₁)
    (hsol₂_A₁ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      A₁ (lift1D u₀₂) u₂)
    (hsol₂_A₂ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      A₂ (lift1D u₀₂) u₂) :
    A₁ = A₂ := by
  by_contra hne_A
  have hk₁ := thm_main_theorem_1b_initial (isOpen_openInterval1D ℓ) hT hu₁
    ((dirichletBC_lift1D_iff ℓ u₀₁).mpr hbc₁) hsol₁_A₁ hsol₁_A₂
  have hk₂ := thm_main_theorem_1b_initial (isOpen_openInterval1D ℓ) hT hu₂
    ((dirichletBC_lift1D_iff ℓ u₀₂).mpr hbc₂) hsol₂_A₁ hsol₂_A₂
  have hsub_eq : A₁ - A₂ = param1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) := by
    rw [← param1D_sub, ← prac_param1D_eq_triple A₁, ← prac_param1D_eq_triple A₂]
  have hne_p : A₁.1 - A₂.1 ≠ 0 ∨ A₁.2.1 0 - A₂.2.1 0 ≠ 0 ∨ A₁.2.2 - A₂.2.2 ≠ 0 := by
    by_contra! hall
    apply hne_A; rw [prac_param1D_eq_triple A₁, prac_param1D_eq_triple A₂, param1D_inj]
    exact ⟨sub_eq_zero.mp hall.1, sub_eq_zero.mp hall.2.1, sub_eq_zero.mp hall.2.2⟩
  rw [hsub_eq] at hk₁ hk₂
  obtain ⟨g₁, hg₁_cd, hg₁_eq, hg₁_ode⟩ :=
    memEllipticKer_openInterval1D_eqOn_contDiff hℓ hne_p hk₁
  obtain ⟨g₂, hg₂_cd, hg₂_eq, hg₂_ode⟩ :=
    memEllipticKer_openInterval1D_eqOn_contDiff hℓ hne_p hk₂
  rw [unlift1D_lift1D] at hg₁_eq hg₂_eq
  have hg₁_bc : g₁ 0 = 0 ∧ g₁ ℓ = 0 :=
    ⟨(hg₁_eq ⟨le_rfl, hℓ.le⟩).symm.trans hbc₁.1, (hg₁_eq ⟨hℓ.le, le_rfl⟩).symm.trans hbc₁.2⟩
  have hg₂_bc : g₂ 0 = 0 ∧ g₂ ℓ = 0 :=
    ⟨(hg₂_eq ⟨le_rfl, hℓ.le⟩).symm.trans hbc₂.1, (hg₂_eq ⟨hℓ.le, le_rfl⟩).symm.trans hbc₂.2⟩
  have hg_lindep : ∀ α₁ α₂ : ℝ, (∀ s ∈ Set.Icc 0 ℓ, α₁ * g₁ s + α₂ * g₂ s = 0) →
      α₁ = 0 ∧ α₂ = 0 := fun α₁ α₂ hlin ↦
    hlindep α₁ α₂ fun s hs ↦ by rw [hg₁_eq hs, hg₂_eq hs]; exact hlin s hs
  have heq_triple := dirichlet_two_experiment_identifiable hℓ hg₁_cd hg₂_cd hg₁_bc hg₂_bc hg_lindep
    (d₁ := A₁.1) (b₁ := A₁.2.1 0) (c₁ := A₁.2.2) (d₂ := A₂.1) (b₂ := A₂.2.1 0) (c₂ := A₂.2.2)
    (fun s _ ↦ hg₁_ode s) (fun s _ ↦ hg₂_ode s)
  rcases Prod.mk.inj heq_triple with ⟨hd_eq, hbc_eq⟩
  rcases Prod.mk.inj hbc_eq with ⟨hb_eq, hc_eq⟩
  exact hne_A (Prod.ext hd_eq (Prod.ext (by ext i; fin_cases i; exact hb_eq) hc_eq))


end Papers.arxiv_2411_17553
