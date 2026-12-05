module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "Polytropic Dynamical Systems with Time Singularity", arXiv:2405.08736 (v1),
https://arxiv.org/abs/2405.08736 (DOI: 10.34198/ejms.14324). Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md (modules under Papers/arxiv_2405_08736/). -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Singular Lane–Emden IVPs and ODE Preliminaries

Formalization of Sections 1 and 2 of Oday Hazaimah,
*Polytropic Dynamical Systems with Time Singularity* (`arXiv:2405.08736v1`):

- **Classical Lane–Emden equation and Biles–Robinson–Sparker singular IVP** (§1):
  the classical polytropic Lane–Emden equation `x'' + (2 / t) x' + x ^ n = 0` (`n ∈ ℕ`),
  the generalized singular IVP `x''(t) + p(t) x'(t) + q(t, x(t)) = 0` with `x(0) = a`, `x'(0) = 0`,
  its absolutely continuous solution predicate `Papers.arxiv_2405_08736.IsBilesLaneEmdenSol`, and
  the local existence and uniqueness theorem (`Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol`,
  `Papers.arxiv_2405_08736.eqOn_of_isBilesLaneEmdenSol`) proved by Banach contraction on the
  integrating-factor Volterra operator.
- **Integral equivalence, locally Lipschitz fields, and Picard–Lindelöf** (§2):
  integral-equation characterization `Papers.arxiv_2405_08736.isIVPSolOn_iff_integral`, locally
  Lipschitz characterization on compact subsets `Papers.arxiv_2405_08736.IsLocallyLipschitzInState`,
  and local existence and uniqueness for continuous locally Lipschitz ODEs on open domains
  `D ⊆ ℝ × EuclideanSpace ℝ (Fin n)`
  (`Papers.arxiv_2405_08736.exists_unique_local_ivp_sol_of_isLocallyLipschitzInState`).

## Main declarations

- `Papers.arxiv_2405_08736.IsClassicalLaneEmdenSol`,
  `Papers.arxiv_2405_08736.isClassicalLaneEmdenSol_def`,
  `Papers.arxiv_2405_08736.isClassicalLaneEmdenSol_iff`: classical Lane–Emden equation for
  polytropic index `n : ℕ`.
- `Papers.arxiv_2405_08736.IsBilesLaneEmdenSol`,
  `Papers.arxiv_2405_08736.isBilesLaneEmdenSol_def`,
  `Papers.arxiv_2405_08736.isBilesLaneEmdenSol_iff`: absolutely continuous solution predicate for
  the Biles–Robinson–Sparker singular IVP.
- `Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol`,
  `Papers.arxiv_2405_08736.eqOn_of_isBilesLaneEmdenSol`: local existence and uniqueness for the
  singular IVP `x'' + p(t) x' + q(t, x) = 0`, `x(0) = a`, `x'(0) = 0`.
- `Papers.arxiv_2405_08736.isIVPSolOn_iff_integral`: equivalence between differential and Volterra
  integral forms of `x'(t) = f(t, x(t))`, `x(t₀) = x₀` on an open interval `(a, b)`.
- `Papers.arxiv_2405_08736.IsLocallyLipschitzInState`,
  `Papers.arxiv_2405_08736.isLocallyLipschitzInState_def`,
  `Papers.arxiv_2405_08736.isLocallyLipschitzInState_iff`: locally Lipschitz condition in the state
  variable on compact subsets of an open domain `D ⊆ ℝ × E`.
- `Papers.arxiv_2405_08736.exists_unique_local_ivp_sol_of_isLocallyLipschitzInState`:
  Picard–Lindelöf local existence and unconditional local uniqueness on an open domain
  `D ⊆ ℝ × EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2405_08736.isClassicalLaneEmdenSol_zero_witness`,
  `Papers.arxiv_2405_08736.isBilesLaneEmdenSol_zero_witness`,
  `Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol_cubic_witness`: concrete analytical witnesses
  on genuine domains, including a nonlinear index-`3` polytrope.

## Source correspondence

- `Polytropic_Dynamical_Systems_with_Time_Singularity.tex`:
  - Eq. `\eqref{lane-emden2}`: `Papers.arxiv_2405_08736.IsClassicalLaneEmdenSol`.
  - Eq. `\eqref{Biles}` and Definition 1.1: `Papers.arxiv_2405_08736.IsBilesLaneEmdenSol`.
  - Theorem 1.1 (Biles et al.): `Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol`,
    `Papers.arxiv_2405_08736.eqOn_of_isBilesLaneEmdenSol`,
    `Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol_cubic_witness`.
  - Eq. `\eqref{ode}` and integral characterization (Section 2):
    `Papers.arxiv_2405_08736.isIVPSolOn_iff_integral`.
  - Definition 2.1 (contraction): `ContractingWith` (Mathlib).
  - Definition 2.2 (locally Lipschitz in `x`): `Papers.arxiv_2405_08736.IsLocallyLipschitzInState`.
  - Definition 2.3 (uniform convergence on `C[a, b]`): `TendstoUniformlyOn` / `C(Icc a b, ℝ)`.
  - Theorem 2.1 (`\label{PicLind}`, Picard–Lindelöf):
    `Papers.arxiv_2405_08736.exists_unique_local_ivp_sol_of_isLocallyLipschitzInState`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped NNReal

namespace Papers.arxiv_2405_08736

/-! ### 1. Classical Polytropic Lane–Emden Equation -/

/-- A function `x : ℝ → ℝ` is a classical solution of the polytropic Lane–Emden equation
`x''(t) + (2 / t) x'(t) + (x t) ^ n = 0` on `(0, T)` with initial data `x(0) = 1`, `x'(0) = 0`. -/
def IsClassicalLaneEmdenSol (n : ℕ) (T : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn x (Ico 0 T) ∧ ContinuousOn (deriv x) (Ico 0 T) ∧
    x 0 = 1 ∧ deriv x 0 = 0 ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt x (deriv x t) t ∧
      HasDerivAt (deriv x) (-(2 / t) * deriv x t - (x t) ^ n) t

/-- Unfolded definition of `Papers.arxiv_2405_08736.IsClassicalLaneEmdenSol`. -/
theorem isClassicalLaneEmdenSol_def (n : ℕ) (T : ℝ) (x : ℝ → ℝ) :
    IsClassicalLaneEmdenSol n T x =
      (0 < T ∧ ContinuousOn x (Ico 0 T) ∧ ContinuousOn (deriv x) (Ico 0 T) ∧
        x 0 = 1 ∧ deriv x 0 = 0 ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt x (deriv x t) t ∧
          HasDerivAt (deriv x) (-(2 / t) * deriv x t - (x t) ^ n) t) := rfl

@[simp, grind =]
theorem isClassicalLaneEmdenSol_iff (n : ℕ) (T : ℝ) (x : ℝ → ℝ) :
    IsClassicalLaneEmdenSol n T x ↔
      0 < T ∧ ContinuousOn x (Ico 0 T) ∧ ContinuousOn (deriv x) (Ico 0 T) ∧
        x 0 = 1 ∧ deriv x 0 = 0 ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt x (deriv x t) t ∧
          HasDerivAt (deriv x) (-(2 / t) * deriv x t - (x t) ^ n) t := Iff.rfl

/-- Concrete Chandrasekhar polytrope witness for index `n = 0`:
`x(t) = 1 - t ^ 2 / 6` solves the classical Lane–Emden equation on `(0, 1)`. -/
theorem isClassicalLaneEmdenSol_zero_witness :
    IsClassicalLaneEmdenSol 0 1 (fun t ↦ 1 - t ^ 2 / 6) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 6) (-t / 3) t := fun t ↦
    (((hasDerivAt_pow 2 t).div_const 6).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hderiv_eq : deriv (fun s : ℝ ↦ 1 - s ^ 2 / 6) = fun t ↦ -t / 3 :=
    funext fun t ↦ (hd t).deriv
  refine ⟨zero_lt_one, (continuous_const.sub ((continuous_pow 2).div_const 6)).continuousOn,
    ?_, by norm_num, by rw [hderiv_eq]; norm_num, fun t ht ↦ ?_⟩
  · rw [hderiv_eq]; exact (continuous_neg.div_const 3).continuousOn
  · refine ⟨by rw [hderiv_eq]; exact hd t, ?_⟩
    rw [hderiv_eq]
    have ht0 : t ≠ 0 := ht.1.ne'
    have hd2 : HasDerivAt (fun s : ℝ ↦ -s / 3) (-1 / 3) t :=
      ((hasDerivAt_id t).neg.div_const 3).congr_deriv (by ring)
    exact hd2.congr_deriv (by simp only [pow_zero]; field_simp [ht0]; ring)

/-! ### 2. Biles–Robinson–Sparker Singular Lane–Emden IVP (Theorem 1.1) -/

/-- A function `x : ℝ → ℝ` is an absolutely continuous solution on `[0, T]` of the singular IVP
`x''(t) + p(t) x'(t) + q(t, x(t)) = 0` (`t ∈ (0, T]`) with `x(0) = a`, `x'(0) = 0`, following
Biles–Robinson–Sparker (2002): `x` and `v` are absolutely continuous on `[0, T]` with
`v = x'` a.e. (`x t = a + ∫₀ᵗ v`), `x(0) = a`, `v(0) = 0`, and
`v'(t) + p(t) v(t) + q(t, x(t)) = 0` for a.e. `t ∈ (0, T)`. -/
def IsBilesLaneEmdenSol (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (a T : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < T ∧
    ∃ v : ℝ → ℝ,
      AbsolutelyContinuousOnInterval x 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      x 0 = a ∧ v 0 = 0 ∧
      (∀ t ∈ Icc 0 T, x t = a + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt v (-p t * v t - q t (x t)) t)

/-- Unfolded definition of `Papers.arxiv_2405_08736.IsBilesLaneEmdenSol`. -/
theorem isBilesLaneEmdenSol_def (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (a T : ℝ) (x : ℝ → ℝ) :
    IsBilesLaneEmdenSol p q a T x =
      (0 < T ∧
        ∃ v : ℝ → ℝ,
          AbsolutelyContinuousOnInterval x 0 T ∧
          AbsolutelyContinuousOnInterval v 0 T ∧
          x 0 = a ∧ v 0 = 0 ∧
          (∀ t ∈ Icc 0 T, x t = a + ∫ s in (0 : ℝ)..t, v s) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt v (-p t * v t - q t (x t)) t)) := rfl

@[simp, grind =]
theorem isBilesLaneEmdenSol_iff (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (a T : ℝ) (x : ℝ → ℝ) :
    IsBilesLaneEmdenSol p q a T x ↔
      0 < T ∧
        ∃ v : ℝ → ℝ,
          AbsolutelyContinuousOnInterval x 0 T ∧
          AbsolutelyContinuousOnInterval v 0 T ∧
          x 0 = a ∧ v 0 = 0 ∧
          (∀ t ∈ Icc 0 T, x t = a + ∫ s in (0 : ℝ)..t, v s) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt v (-p t * v t - q t (x t)) t) := Iff.rfl

section BilesProof

private lemma ac_const (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma int_linear_mul (K t : ℝ) : ∫ u in (0 : ℝ)..t, K * u = K * t ^ 2 / 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun u : ℝ ↦ K * u ^ 2 / 2) (f' := fun u : ℝ ↦ K * u)
    (fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul K).div_const 2).congr_deriv (by ring))
    ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
  rw [hftc]; ring

/-- On `[ε, 1]` with `0 < ε ≤ 1`, integrability of `s ↦ s * p s` on `[0, 1]` implies integrability
of `p` on `[ε, 1]` when `p ≥ 0` on `(0, 1]`. -/
private lemma integrableOn_of_mul_integrableOn {p : ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn p (Icc ε 1) := by
  refine (hp_int.mono_set (Icc_subset_Icc hε.le le_rfl) |>.div_const ε).mono'
    (hp_meas.mono_set (Icc_subset_Icc hε.le le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs_pos : 0 < s := hε.trans_le hs.1
  have hp_s : 0 ≤ p s := hp_nn s ⟨hs_pos, hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hp_s, le_div_iff₀ hε, mul_comm]
  exact mul_le_mul_of_nonneg_right hs.1 hp_s

/-- The integrating factor `exp (-∫ r in s..t, p r)` lies in `(0, 1]` for `0 < s ≤ t ≤ 1`. -/
private lemma biles_exp_nonneg_le_one {p : ℝ → ℝ}
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    0 < Real.exp (-(∫ r in s..t, p r)) ∧ Real.exp (-(∫ r in s..t, p r)) ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  exact intervalIntegral.integral_nonneg hst fun r hr ↦ hp_nn r ⟨hs.trans_le hr.1, hr.2.trans ht⟩

/-- Integrating factor identity: if `p` is integrable on `[ε, T]` (`ε ≤ T`), then
`s ↦ exp (∫ r in ε..s, p r)` is absolutely continuous on `[ε, T]` with a.e. derivative
`p(s) * exp (∫ r in ε..s, p r)` on `(ε, T)`. -/
private lemma biles_integrating_factor_deriv {p : ℝ → ℝ} {ε T : ℝ}
    (hεT : ε ≤ T) (hp_int : IntegrableOn p (Icc ε T)) :
    let P : ℝ → ℝ := fun s ↦ ∫ r in ε..s, p r
    AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (P s)) ε T ∧
      ∀ᵐ s ∂volume.restrict (Ioo ε T),
        HasDerivAt (fun u ↦ Real.exp (P u)) (p s * Real.exp (P s)) s := by
  intro P
  have hP_iff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := P) hεT hp_int).mpr fun t _ ↦ by simp [P]
  obtain ⟨hP_ac, hP_ae_cc⟩ := hP_iff
  have hE_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (P s)) ε T :=
    hP_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  refine ⟨hE_ac, ?_⟩
  have hP_deriv : ∀ᵐ s ∂volume.restrict (Ioo ε T), HasDerivAt P (p s) s :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hP_ae_cc
  filter_upwards [hP_deriv] with s hs
  exact hs.exp.congr_deriv (mul_comm _ _)

/-- The Volterra velocity operator `V(x)(t) = -∫₀ᵗ exp(-∫ₛᵗ p) q(s, x(s)) ds`. -/
private noncomputable def bilesVelOp (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s)

/-- The Volterra position operator `T(x)(t) = a + ∫₀ᵗ V(x)(u) du`. -/
private noncomputable def bilesPosOp (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (a : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  a + ∫ u in (0 : ℝ)..t, bilesVelOp p q x u

/-- Measurability of `s ↦ q s (x s)` when `q` is Carathéodory on `[0, 1] × [α, β]` and `x` is
continuous into `[α, β]`. -/
private lemma aestronglyMeasurable_caratheodory {q : ℝ → ℝ → ℝ} {α β T : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc α β) :
    AEStronglyMeasurable (fun t ↦ q t (x t)) (volume.restrict (Icc 0 T)) := by
  by_cases hT : T = 0
  · subst hT
    have hsub : volume.restrict (Icc (0 : ℝ) 0) = 0 := by
      rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
    rw [hsub]; exact aestronglyMeasurable_zero_measure _
  have hT_pos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hT)
  let stepFun : ℕ → ℝ → ℝ := fun n t ↦
    x (min T (max 0 ((⌊((n + 1 : ℝ) * t / T)⌋ : ℝ) * T / (n + 1 : ℝ))))
  have hstep_mem : ∀ n t, min T (max 0 ((⌊((n + 1 : ℝ) * t / T)⌋ : ℝ) * T / (n + 1 : ℝ))) ∈
      Icc 0 T := fun n t ↦ ⟨le_min hT0 (le_max_left _ _), min_le_left _ _⟩
  have hstep_tendsto : ∀ t ∈ Icc 0 T,
      Tendsto (fun n ↦ q t (stepFun n t)) atTop (𝓝 (q t (x t))) := fun t ht ↦ by
    have harg : Tendsto (fun n : ℕ ↦
        min T (max 0 ((⌊((n + 1 : ℝ) * t / T)⌋ : ℝ) * T / (n + 1 : ℝ)))) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (T / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      set z : ℝ := (n + 1 : ℝ) * t / T
      have hfl1 : z - 1 < (⌊z⌋ : ℝ) := Int.sub_one_lt_floor z
      have hfl2 : (⌊z⌋ : ℝ) ≤ z := Int.floor_le z
      have hval_le : (⌊z⌋ : ℝ) * T / (n + 1 : ℝ) ≤ t := by
        rw [div_le_iff₀ hn1]
        have := mul_le_mul_of_nonneg_right hfl2 hT0
        rwa [show z * T = t * (n + 1 : ℝ) by dsimp [z]; field_simp [hT_pos.ne']] at this
      have hval_ge : t - T / (n + 1 : ℝ) < (⌊z⌋ : ℝ) * T / (n + 1 : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right hfl1 hT_pos
        have hdiv := div_lt_div_of_pos_right hmul hn1
        convert hdiv using 1
        dsimp [z]; field_simp [hT_pos.ne', hn1.ne']
      have hclamp_le : min T (max 0 ((⌊z⌋ : ℝ) * T / (n + 1 : ℝ))) ≤ t :=
        (min_le_right _ _).trans (max_le ht.1 hval_le)
      have hclamp_ge : t - T / (n + 1 : ℝ) < min T (max 0 ((⌊z⌋ : ℝ) * T / (n + 1 : ℝ))) :=
        lt_min (by linarith [ht.2, div_pos hT_pos hn1]) (lt_max_of_lt_right hval_ge)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hclamp_le), neg_sub]
      have hTε : T / (n + 1 : ℝ) < ε := by
        rw [div_lt_iff₀ hn1]
        have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1 : T / ε < (n + 1 : ℝ) := by linarith
        rwa [div_lt_iff₀ hε, mul_comm] at h1
      linarith
    have hx_t : Tendsto (fun n ↦ stepFun n t) atTop (𝓝 (x t)) :=
      (hx_cont t ht).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun n ↦ hstep_mem n t))
    exact (hq_cont t ⟨ht.1, ht.2.trans hT1⟩ (x t) (hx_mem t ht)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_t
        (Eventually.of_forall fun n ↦ hx_mem _ (hstep_mem n t)))
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hstep_tendsto t ht)
  have hfin : ∀ t ∈ Icc 0 T,
      q t (stepFun n t) =
        ∑ k ∈ Finset.range (n + 2),
          (Ico ((k : ℝ) * T / (n + 1 : ℝ)) (((k : ℝ) + 1) * T / (n + 1 : ℝ))).indicator
            (fun s ↦ q s (x (min T (max 0 ((k : ℝ) * T / (n + 1 : ℝ)))))) t := by
    intro t ht
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    set z : ℝ := (n + 1 : ℝ) * t / T
    have hz0 : 0 ≤ z := div_nonneg (mul_nonneg hn1.le ht.1) hT0
    have hz1 : z ≤ (n + 1 : ℝ) := by
      dsimp [z]; rw [div_le_iff₀ hT_pos]; nlinarith [ht.2]
    set k₀ : ℕ := ⌊z⌋.toNat
    have hk₀_eq : (k₀ : ℝ) = (⌊z⌋ : ℝ) := by
      dsimp [k₀]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hz0)
    have hk₀_lt : k₀ < n + 2 := by
      have : (k₀ : ℝ) ≤ (n + 1 : ℝ) := hk₀_eq ▸ (Int.floor_le z).trans hz1
      exact_mod_cast (show (k₀ : ℝ) < ((n + 2 : ℕ) : ℝ) by push_cast; linarith)
    rw [Finset.sum_eq_single k₀]
    · have ht_mem : t ∈ Ico ((k₀ : ℝ) * T / (n + 1 : ℝ)) (((k₀ : ℝ) + 1) * T / (n + 1 : ℝ)) := by
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ hn1, hk₀_eq]
          have := mul_le_mul_of_nonneg_right (Int.floor_le z) hT0
          rwa [show z * T = t * (n + 1 : ℝ) by dsimp [z]; field_simp [hT_pos.ne']] at this
        · rw [lt_div_iff₀ hn1, hk₀_eq]
          have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one z) hT_pos
          rwa [show z * T = t * (n + 1 : ℝ) by dsimp [z]; field_simp [hT_pos.ne']] at this
      rw [Set.indicator_of_mem ht_mem]
      simp only [stepFun, z, hk₀_eq]
    · intro k _ hkne
      refine Set.indicator_of_notMem (fun hkmem ↦ hkne ?_) _
      have h1 : (k : ℝ) ≤ z := by
        dsimp [z]; rw [le_div_iff₀ hT_pos]
        have := (div_le_iff₀ hn1).mp hkmem.1; linarith
      have h2 : z < (k : ℝ) + 1 := by
        dsimp [z]; rw [div_lt_iff₀ hT_pos]
        have := (lt_div_iff₀ hn1).mp hkmem.2; linarith
      have hfl : ⌊z⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact_mod_cast (by rw [hk₀_eq, hfl]; rfl : (k : ℝ) = (k₀ : ℝ))
    · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
  have hsum_am : AEStronglyMeasurable
      (fun s ↦ ∑ k ∈ Finset.range (n + 2),
        (Ico ((k : ℝ) * T / (n + 1 : ℝ)) (((k : ℝ) + 1) * T / (n + 1 : ℝ))).indicator
          (fun u ↦ q u (x (min T (max 0 ((k : ℝ) * T / (n + 1 : ℝ)))))) s)
      (volume.restrict (Icc 0 T)) := by
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range (n + 2)) fun k _ ↦ ?_
    exact ((hq_meas _ (hx_mem _ ⟨le_min hT0 (le_max_left _ _), min_le_left _ _⟩)).mono_set
      (Icc_subset_Icc_right hT1)).indicator measurableSet_Ico
  refine hsum_am.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hfin t ht).symm

/-- Integrability of `s ↦ exp (-∫ r in s..t, p r) * q s (x s)` on `[0, t]` for `t ∈ [0, T]`. -/
private lemma biles_integrand_integrable {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {α β K T : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc α β)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ Real.exp (-(∫ r in s..t, p r)) * q s (x s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hq_am : AEStronglyMeasurable (fun s ↦ q s (x s)) (volume.restrict (Ioc 0 t)) :=
    (aestronglyMeasurable_caratheodory hT0 hT1 hq_cont hq_meas hx_cont hx_mem).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-(∫ r in s..t, p r))) (Ioc 0 t) := by
    intro s hs
    have hε_pos : 0 < s / 2 := half_pos hs.1
    have hp_eps : IntegrableOn p (Icc (s / 2) 1) :=
      integrableOn_of_mul_integrableOn hp_meas hp_nn hp_int hε_pos
    have hp_ii : IntervalIntegrable p volume (s / 2) t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hs.1, hs.2])).mpr
        (hp_eps.mono_set (Icc_subset_Icc_right (ht.2.trans hT1)))
    have hprim : ContinuousOn (fun u ↦ ∫ r in u..t, p r) (Icc (s / 2) t) := by
      have h1 : ContinuousOn (fun u ↦ ∫ r in (s / 2)..u, p r) (Icc (s / 2) t) := by
        simpa only [uIcc_of_le (show s / 2 ≤ t by linarith [hs.1, hs.2])] using
          intervalIntegral.continuousOn_primitive_interval' hp_ii left_mem_uIcc
      refine ((continuousOn_const (c := ∫ r in (s / 2)..t, p r)).sub h1).congr fun u hu ↦ ?_
      change ∫ r in u..t, p r = (∫ r in (s / 2)..t, p r) - ∫ r in (s / 2)..u, p r
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hp_ii.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le (show s / 2 ≤ t by linarith [hs.1, hs.2])]; exact hu)))
        (hp_ii.mono_set (uIcc_subset_uIcc_right (by
          rw [uIcc_of_le (show s / 2 ≤ t by linarith [hs.1, hs.2])]; exact hu)))
      linarith
    have hnhds : Icc (s / 2) t ∈ 𝓝[Ioc 0 t] s :=
      mem_nhdsWithin.mpr ⟨Ioi (s / 2), isOpen_Ioi, half_lt_self hs.1, fun u hu ↦ ⟨hu.1.le, hu.2.2⟩⟩
    exact ContinuousWithinAt.mono_of_mem_nhdsWithin
      (Real.continuous_exp.comp_continuousOn hprim.neg s ⟨(half_lt_self hs.1).le, hs.2⟩) hnhds
  refine (integrableOn_const (C := K) (hs := measure_Ioc_lt_top.ne)).mono'
    ((hexp_cont.aestronglyMeasurable measurableSet_Ioc).mul hq_am) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hE := biles_exp_nonneg_le_one hp_nn hs.1 hs.2 (ht.2.trans hT1)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE.1]
  have hqs : |q s (x s)| ≤ K :=
    hq_bdd s ⟨hs.1.le, hs.2.trans (ht.2.trans hT1)⟩ (x s) (hx_mem s ⟨hs.1.le, hs.2.trans ht.2⟩)
  calc Real.exp (-(∫ r in s..t, p r)) * |q s (x s)|
      ≤ 1 * K := mul_le_mul hE.2 hqs (abs_nonneg _) zero_le_one
    _ = K := one_mul K

/-- Pointwise bound `|bilesVelOp p q x t| ≤ K * t` for `t ∈ [0, T]`. -/
private lemma abs_bilesVelOp_le {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {α β K T : ℝ}
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    {x : ℝ → ℝ} (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc α β)
    (hT1 : T ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |bilesVelOp p q x t| ≤ K * t := by
  rw [bilesVelOp, abs_neg]
  have hbound : ∀ s ∈ Ioc 0 t,
      ‖Real.exp (-(∫ r in s..t, p r)) * q s (x s)‖ ≤ K := fun s hs ↦ by
    have hE := biles_exp_nonneg_le_one hp_nn hs.1 hs.2 (ht.2.trans hT1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE.1]
    have hqs : |q s (x s)| ≤ K :=
      hq_bdd s ⟨hs.1.le, hs.2.trans (ht.2.trans hT1)⟩ (x s) (hx_mem s ⟨hs.1.le, hs.2.trans ht.2⟩)
    exact (mul_le_mul hE.2 hqs (abs_nonneg _) zero_le_one).trans_eq (one_mul K)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := K)
    fun s hs ↦ by rw [uIoc_of_le ht.1] at hs; exact hbound s hs
  simpa [Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm] using h

/-- For `0 < ε ≤ t ≤ T ≤ 1`, the Volterra velocity `v = bilesVelOp p q x` satisfies the
integrating-factor integral identity
`exp (∫ ε..t, p) * v t = v ε - ∫ ε..t, exp (∫ ε..s, p) * q s (x s) ds`. -/
private lemma bilesVelOp_eq_integrating_factor {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {α β K T : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc α β)
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (htT : t ≤ T) :
    Real.exp (∫ r in ε..t, p r) * bilesVelOp p q x t =
      bilesVelOp p q x ε - ∫ s in ε..t, Real.exp (∫ r in ε..s, p r) * q s (x s) := by
  have ht_mem : t ∈ Icc 0 T := ⟨hε.le.trans hεt, htT⟩
  have hint_t := biles_integrand_integrable hT0 hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
    hx_cont hx_mem ht_mem
  have hint_0ε : IntervalIntegrable (fun s ↦ Real.exp (-(∫ r in s..t, p r)) * q s (x s))
      volume 0 ε :=
    hint_t.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht_mem.1]; exact ⟨hε.le, hεt⟩))
  have hint_εt : IntervalIntegrable (fun s ↦ Real.exp (-(∫ r in s..t, p r)) * q s (x s))
      volume ε t :=
    hint_t.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le ht_mem.1]; exact ⟨hε.le, hεt⟩))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0ε hint_εt
  have hmul : Real.exp (∫ r in ε..t, p r) * bilesVelOp p q x t =
      -(Real.exp (∫ r in ε..t, p r) *
          ∫ s in (0 : ℝ)..ε, Real.exp (-(∫ r in s..t, p r)) * q s (x s)) -
        Real.exp (∫ r in ε..t, p r) *
          ∫ s in ε..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s) := by
    rw [bilesVelOp, ← hsplit]; ring
  have hc1 : Real.exp (∫ r in ε..t, p r) *
      (∫ s in (0 : ℝ)..ε, Real.exp (-(∫ r in s..t, p r)) * q s (x s)) =
      ∫ s in (0 : ℝ)..ε, Real.exp (∫ r in ε..t, p r) *
        (Real.exp (-(∫ r in s..t, p r)) * q s (x s)) :=
    (intervalIntegral.integral_const_mul _ _).symm
  have hc2 : Real.exp (∫ r in ε..t, p r) *
      (∫ s in ε..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s)) =
      ∫ s in ε..t, Real.exp (∫ r in ε..t, p r) *
        (Real.exp (-(∫ r in s..t, p r)) * q s (x s)) :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [hmul, hc1, hc2]
  have h1 : (∫ s in (0 : ℝ)..ε, Real.exp (∫ r in ε..t, p r) *
      (Real.exp (-(∫ r in s..t, p r)) * q s (x s))) = -bilesVelOp p q x ε := by
    rw [bilesVelOp, neg_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le hε.le] at hs
    have hp_s : IntegrableOn p (Icc s 1) :=
      integrableOn_of_mul_integrableOn hp_meas hp_nn hp_int hs.1
    have hp_st : IntervalIntegrable p volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hs.2.trans hεt)).mpr
        (hp_s.mono_set (Icc_subset_Icc_right (htT.trans hT1)))
    have hp_sε : IntervalIntegrable p volume s ε :=
      hp_st.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hs.2.trans hεt)]; exact ⟨hs.2, hεt⟩))
    have hp_εt : IntervalIntegrable p volume ε t :=
      hp_st.mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le (hs.2.trans hεt)]; exact ⟨hs.2, hεt⟩))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hp_sε hp_εt
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; linarith
  have h2 : (∫ s in ε..t, Real.exp (∫ r in ε..t, p r) *
      (Real.exp (-(∫ r in s..t, p r)) * q s (x s))) =
      ∫ s in ε..t, Real.exp (∫ r in ε..s, p r) * q s (x s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hεt] at hs
    have hp_ε : IntegrableOn p (Icc ε 1) :=
      integrableOn_of_mul_integrableOn hp_meas hp_nn hp_int hε
    have hp_εt : IntervalIntegrable p volume ε t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hεt).mpr
        (hp_ε.mono_set (Icc_subset_Icc_right (htT.trans hT1)))
    have hp_εs : IntervalIntegrable p volume ε s :=
      hp_εt.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hεt]; exact hs))
    have hp_st : IntervalIntegrable p volume s t :=
      hp_εt.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hεt]; exact hs))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hp_εs hp_st
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; linarith
  rw [h1, h2]; ring

/-- Away from `0`, `bilesVelOp p q x` is absolutely continuous on `[ε, T]` (`0 < ε < T`) and solves
`v'(t) = -p(t) v(t) - q(t, x(t))` a.e. on `(ε, T)`. -/
private lemma bilesVelOp_ac_on_eps {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {α β K T ε : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hε : 0 < ε) (hεT : ε < T)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc α β) :
    AbsolutelyContinuousOnInterval (bilesVelOp p q x) ε T ∧
      (∀ᵐ t ∂volume.restrict (Ioo ε T),
        HasDerivAt (bilesVelOp p q x) (-p t * bilesVelOp p q x t - q t (x t)) t) := by
  have hp_eps : IntegrableOn p (Icc ε T) :=
    (integrableOn_of_mul_integrableOn hp_meas hp_nn hp_int hε).mono_set (Icc_subset_Icc_right hT1)
  have ⟨hE_ac, hE_deriv⟩ := biles_integrating_factor_deriv hεT.le hp_eps
  set P : ℝ → ℝ := fun s ↦ ∫ r in ε..s, p r
  set E : ℝ → ℝ := fun s ↦ Real.exp (P s)
  have hE_cont : ContinuousOn E (Icc ε T) := by
    simpa only [uIcc_of_le hεT.le] using hE_ac.continuousOn
  obtain ⟨M_E, hM_E⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  have hq_am : AEStronglyMeasurable (fun s ↦ q s (x s)) (volume.restrict (Icc ε T)) :=
    (aestronglyMeasurable_caratheodory hT0.le hT1 hq_cont hq_meas hx_cont hx_mem).mono_set
      (Icc_subset_Icc_left hε.le)
  have hEq_int : IntegrableOn (fun s ↦ E s * q s (x s)) (Icc ε T) := by
    refine (integrableOn_const (C := max M_E 0 * K) (hs := measure_Icc_lt_top.ne)).mono'
      ((hE_cont.aestronglyMeasurable measurableSet_Icc).mul hq_am) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hME_s : |E s| ≤ max M_E 0 :=
      (by simpa [Real.norm_eq_abs] using hM_E s hs : |E s| ≤ M_E).trans (le_max_left M_E 0)
    exact mul_le_mul hME_s
      (hq_bdd s ⟨hε.le.trans hs.1, hs.2.trans hT1⟩ (x s) (hx_mem s ⟨hε.le.trans hs.1, hs.2⟩))
      (abs_nonneg _) (le_max_right M_E 0)
  set G : ℝ → ℝ := fun t ↦ bilesVelOp p q x ε + ∫ s in ε..t, -(E s * q s (x s))
  have ⟨hG_ac, hG_ae_cc⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := G) hεT.le hEq_int.neg).mpr fun t _ ↦ by simp [G]
  have hG_deriv : ∀ᵐ t ∂volume.restrict (Ioo ε T), HasDerivAt G (-(E t * q t (x t))) t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hG_ae_cc
  have hinvE_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-P t)) ε T := by
    have hnegP := (biles_integrating_factor_deriv hεT.le hp_eps.neg).1
    refine hnegP.congr fun t _ ↦ ?_
    simp [P, intervalIntegral.integral_neg]
  have hv_eq : ∀ t ∈ Icc ε T, bilesVelOp p q x t = Real.exp (-P t) * G t := fun t ht ↦ by
    have h := bilesVelOp_eq_integrating_factor hT0.le hT1 hp_meas hp_nn hp_int hq_cont hq_meas
      hq_bdd hx_cont hx_mem hε ht.1 ht.2
    have hG_eq : G t = bilesVelOp p q x ε - ∫ s in ε..t, E s * q s (x s) := by
      simp only [G, intervalIntegral.integral_neg]; ring
    rw [hG_eq, Real.exp_neg, ← div_eq_inv_mul, eq_div_iff (Real.exp_pos _).ne', mul_comm]
    exact h
  have hv_ac : AbsolutelyContinuousOnInterval (bilesVelOp p q x) ε T :=
    (hinvE_ac.mul hG_ac).congr fun t ht ↦ by
      rw [uIcc_of_le hεT.le] at ht; exact (hv_eq t ht).symm
  refine ⟨hv_ac, ?_⟩
  filter_upwards [hE_deriv, hG_deriv, ae_restrict_mem measurableSet_Ioo] with t htE htG ht
  have hinvE_d : HasDerivAt (fun u ↦ (E u)⁻¹) (-(p t * E t) / (E t) ^ 2) t :=
    htE.inv (Real.exp_pos _).ne'
  have hprod : HasDerivAt (fun u ↦ (E u)⁻¹ * G u)
      ((-(p t * E t) / (E t) ^ 2) * G t + (E t)⁻¹ * (-(E t * q t (x t)))) t :=
    hinvE_d.mul htG
  have hcongr : bilesVelOp p q x =ᶠ[𝓝 t] fun u ↦ (E u)⁻¹ * G u :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun u hu ↦ by
      rw [hv_eq u hu, Real.exp_neg]
  have hGt : G t = E t * bilesVelOp p q x t := by
    have h := bilesVelOp_eq_integrating_factor hT0.le hT1 hp_meas hp_nn hp_int hq_cont hq_meas
      hq_bdd hx_cont hx_mem hε ht.1.le ht.2.le
    simp only [G, intervalIntegral.integral_neg]; linarith
  refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hEt_ne : E t ≠ 0 := (Real.exp_pos _).ne'
  rw [hGt]; field_simp [hEt_ne]; ring

/-- `bilesVelOp p q x` is absolutely continuous on `[0, T]` and solves
`v'(t) = -p(t) v(t) - q(t, x(t))` a.e. on `(0, T)`. -/
private lemma bilesVelOp_ac_and_deriv {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {α β K T : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc α β) :
    AbsolutelyContinuousOnInterval (bilesVelOp p q x) 0 T ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt (bilesVelOp p q x) (-p t * bilesVelOp p q x t - q t (x t)) t) := by
  have h_on_eps := fun ε (hε : 0 < ε) (hεT : ε < T) ↦
    bilesVelOp_ac_on_eps hT0 hT1 hε hεT hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd hx_cont hx_mem
  have hv_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (bilesVelOp p q x) (-p t * bilesVelOp p q x t - q t (x t)) t := by
    have hcov : Ioo (0 : ℝ) T = ⋃ k : ℕ, Ioo (T / (k + 2 : ℝ)) T := by
      ext t; simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨ht0, htT⟩ ↦ ?_, fun ⟨k, hk1, hk2⟩ ↦ ⟨lt_trans (by positivity) hk1, hk2⟩⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (T / t)
      refine ⟨k, ?_, htT⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : T / t < (k + 2 : ℝ) := by linarith
      rwa [div_lt_iff₀ ht0, mul_comm] at h1
    rw [hcov, ae_restrict_iUnion_iff]
    exact fun k ↦ (h_on_eps (T / (k + 2 : ℝ)) (by positivity) (div_lt_self hT0 (by linarith))).2
  have hv_cont_Ioo : ContinuousOn (bilesVelOp p q x) (Ioo 0 T) := fun t ht ↦ by
    have h_ac := (h_on_eps (t / 2) (half_pos ht.1) (by linarith [ht.1, ht.2])).1
    have hc : ContinuousOn (bilesVelOp p q x) (Icc (t / 2) T) := by
      simpa only [uIcc_of_le (show t / 2 ≤ T by linarith [ht.1, ht.2])] using h_ac.continuousOn
    exact (hc.continuousAt (Icc_mem_nhds (half_lt_self ht.1) ht.2)).continuousWithinAt
  have hf_int : IntegrableOn (fun s ↦ -p s * bilesVelOp p q x s - q s (x s)) (Icc 0 T) := by
    have hdom : IntegrableOn (fun s ↦ K * (s * p s) + K) (Icc 0 T) :=
      ((hp_int.mono_set (Icc_subset_Icc_right hT1)).const_mul K).add
        (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne))
    have ham_v : AEStronglyMeasurable (bilesVelOp p q x) (volume.restrict (Icc 0 T)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact hv_cont_Ioo.aestronglyMeasurable measurableSet_Ioo
    have ham_p : AEStronglyMeasurable p (volume.restrict (Icc 0 T)) :=
      hp_meas.mono_set (Icc_subset_Icc_right hT1)
    have ham_q : AEStronglyMeasurable (fun s ↦ q s (x s)) (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_caratheodory hT0.le hT1 hq_cont hq_meas hx_cont hx_mem
    refine hdom.mono' ((ham_p.neg.mul ham_v).sub ham_q) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hv_s : |bilesVelOp p q x s| ≤ K * s :=
      abs_bilesVelOp_le hp_nn hq_bdd hx_mem hT1 (Ioo_subset_Icc_self hs)
    have hp_s : 0 ≤ p s := hp_nn s ⟨hs.1, hs.2.le.trans hT1⟩
    have hq_s : |q s (x s)| ≤ K :=
      hq_bdd s ⟨hs.1.le, hs.2.le.trans hT1⟩ (x s) (hx_mem s (Ioo_subset_Icc_self hs))
    rw [Real.norm_eq_abs]
    have htri := abs_sub (-p s * bilesVelOp p q x s) (q s (x s))
    rw [abs_mul, abs_neg, abs_of_nonneg hp_s] at htri
    have hmul : p s * |bilesVelOp p q x s| ≤ K * (s * p s) :=
      (mul_le_mul_of_nonneg_left hv_s hp_s).trans_eq (by ring)
    linarith [le_abs_self (K * (s * p s) + K)]
  have hf_ii : IntervalIntegrable (fun s ↦ -p s * bilesVelOp p q x s - q s (x s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0.le).mpr hf_int
  have hv_eq_int : ∀ t ∈ Icc 0 T,
      bilesVelOp p q x t = ∫ s in (0 : ℝ)..t, (-p s * bilesVelOp p q x s - q s (x s)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [bilesVelOp]
    have hdiff : ∀ ε ∈ Ioo 0 t,
        bilesVelOp p q x t - bilesVelOp p q x ε =
          ∫ s in ε..t, (-p s * bilesVelOp p q x s - q s (x s)) := fun ε hε ↦ by
      have hεT_lt : ε < T := hε.2.trans_le ht.2
      have ⟨hv_ac_ε, hv_d_ε⟩ := h_on_eps ε hε.1 hεT_lt
      have hv_ac_εt : AbsolutelyContinuousOnInterval (bilesVelOp p q x) ε t :=
        hv_ac_ε.mono (by
          rw [uIcc_of_le hε.2.le, uIcc_of_le hεT_lt.le]; exact Icc_subset_Icc_right ht.2)
      have hv_d_εt_cc : ∀ᵐ s ∂volume.restrict (Icc ε t),
          HasDerivAt (bilesVelOp p q x) (-p s * bilesVelOp p q x s - q s (x s)) s := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hv_d_ε
      have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hε.2.le (hf_int.mono_set (Icc_subset_Icc hε.1.le ht.2))).mp ⟨hv_ac_εt, hv_d_εt_cc⟩
        t ⟨hε.2.le, le_rfl⟩
      linarith
    have hlim_lhs : Tendsto (fun k : ℕ ↦ bilesVelOp p q x t - bilesVelOp p q x (t / (k + 2 : ℝ)))
        atTop (𝓝 (bilesVelOp p q x t - 0)) := by
      refine tendsto_const_nhds.sub (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (K * t / δ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hmem : t / (k + 2 : ℝ) ∈ Icc 0 T :=
        ⟨by positivity, (div_le_self ht_pos.le (by linarith)).trans ht.2⟩
      rw [Real.dist_eq, sub_zero]
      calc |bilesVelOp p q x (t / (k + 2 : ℝ))|
          ≤ K * (t / (k + 2 : ℝ)) := abs_bilesVelOp_le hp_nn hq_bdd hx_mem hT1 hmem
        _ = K * t / (k + 2 : ℝ) := by ring
        _ < δ := by
            rw [div_lt_iff₀ hk2]
            have h1 : K * t / δ < (k + 2 : ℝ) := by
              have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              linarith
            rw [div_lt_iff₀ hδ] at h1; linarith
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        ∫ s in (t / (k + 2 : ℝ))..t, (-p s * bilesVelOp p q x s - q s (x s)))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, (-p s * bilesVelOp p q x s - q s (x s)))) := by
      have hprim : ContinuousOn (fun u ↦ ∫ s in u..t, (-p s * bilesVelOp p q x s - q s (x s)))
          (Icc 0 t) := by
        have h1 : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, (-p s * bilesVelOp p q x s - q s (x s)))
            (Icc 0 t) := by
          have hc := intervalIntegral.continuousOn_primitive_interval'
            (hf_ii.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT0.le]; exact ht)))
            left_mem_uIcc
          rwa [uIcc_of_le ht.1] at hc
        refine ((continuousOn_const
          (c := ∫ s in (0 : ℝ)..t, (-p s * bilesVelOp p q x s - q s (x s)))).sub h1).congr
          fun u hu ↦ ?_
        change (∫ s in u..t, (-p s * bilesVelOp p q x s - q s (x s))) =
          (∫ s in (0 : ℝ)..t, (-p s * bilesVelOp p q x s - q s (x s))) -
          ∫ s in (0 : ℝ)..u, (-p s * bilesVelOp p q x s - q s (x s))
        have hf_t := hf_ii.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT0.le]; exact ht))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hf_t.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht.1]; exact hu)))
          (hf_t.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le ht.1]; exact hu)))
        linarith
      have hzero : Tendsto (fun k : ℕ ↦ t / (k + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      exact (hprim 0 ⟨le_rfl, ht.1⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
          (Eventually.of_forall fun k ↦ ⟨by positivity, div_le_self ht_pos.le (by linarith)⟩))
    have heq_ev : ∀ k : ℕ,
        bilesVelOp p q x t - bilesVelOp p q x (t / (k + 2 : ℝ)) =
          ∫ s in (t / (k + 2 : ℝ))..t, (-p s * bilesVelOp p q x s - q s (x s)) := fun k ↦
      hdiff (t / (k + 2 : ℝ)) ⟨by positivity, div_lt_self ht_pos (by linarith)⟩
    have := tendsto_nhds_unique (hlim_lhs.congr heq_ev) hlim_rhs
    linarith
  refine ⟨(hf_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).congr
      fun t ht ↦ ?_, hv_ae⟩
  rw [uIcc_of_le hT0.le] at ht
  exact (hv_eq_int t ht).symm

/-- Every `IsBilesLaneEmdenSol` staying in `[α, β]` on `[0, T]` satisfies the Volterra equation
`x = bilesPosOp p q a x` on `[0, T]`. -/
private lemma eq_bilesPosOp_of_isBilesLaneEmdenSol {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {a α β K T : ℝ}
    (hT1 : T ≤ 1)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    {x : ℝ → ℝ} (hx : IsBilesLaneEmdenSol p q a T x) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc α β) :
    ∀ t ∈ Icc 0 T, x t = bilesPosOp p q a x t := by
  obtain ⟨hT0, v, hx_ac, hv_ac, hx0, hv0, hx_int, hv_ode⟩ := hx
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    simpa only [uIcc_of_le hT0.le] using hx_ac.continuousOn
  have hv_cont : ContinuousOn v (Icc 0 T) := by
    simpa only [uIcc_of_le hT0.le] using hv_ac.continuousOn
  have hv_eq : ∀ t ∈ Icc 0 T, v t = bilesVelOp p q x t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hv0, bilesVelOp]
    have hstep : ∀ ε ∈ Ioo 0 t,
        v t = Real.exp (-(∫ r in ε..t, p r)) * v ε -
          ∫ s in ε..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s) := by
      intro ε hε
      have hp_eps : IntegrableOn p (Icc ε t) :=
        (integrableOn_of_mul_integrableOn hp_meas hp_nn hp_int hε.1).mono_set
          (Icc_subset_Icc_right (ht.2.trans hT1))
      have ⟨hE_ac, hE_deriv⟩ := biles_integrating_factor_deriv hε.2.le hp_eps
      set P : ℝ → ℝ := fun s ↦ ∫ r in ε..s, p r
      set E : ℝ → ℝ := fun s ↦ Real.exp (P s)
      have hv_ac_εt : AbsolutelyContinuousOnInterval v ε t :=
        hv_ac.mono
          (by rw [uIcc_of_le hε.2.le, uIcc_of_le hT0.le]; exact Icc_subset_Icc hε.1.le ht.2)
      have hEv_ac : AbsolutelyContinuousOnInterval (fun s ↦ E s * v s) ε t :=
        hE_ac.mul hv_ac_εt
      have hEv_d_oo : ∀ᵐ s ∂volume.restrict (Ioo ε t),
          HasDerivAt (fun u ↦ E u * v u) (-(E s * q s (x s))) s := by
        have hv_ode' : ∀ᵐ s ∂volume.restrict (Ioo ε t),
            HasDerivAt v (-p s * v s - q s (x s)) s :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hε.1.le ht.2) hv_ode
        filter_upwards [hE_deriv, hv_ode'] with s hsE hsv
        exact (hsE.mul hsv).congr_deriv (by ring)
      have hEv_d_cc : ∀ᵐ s ∂volume.restrict (Icc ε t),
          HasDerivAt (fun u ↦ E u * v u) (-(E s * q s (x s))) s := by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      have hE_cont : ContinuousOn E (Icc ε t) := by
        simpa only [uIcc_of_le hε.2.le] using hE_ac.continuousOn
      obtain ⟨M_E, hM_E⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
      have hq_am : AEStronglyMeasurable (fun s ↦ q s (x s)) (volume.restrict (Icc ε t)) :=
        (aestronglyMeasurable_caratheodory hT0.le hT1 hq_cont hq_meas hx_cont hx_mem).mono_set
          (Icc_subset_Icc hε.1.le ht.2)
      have hEq_int : IntegrableOn (fun s ↦ -(E s * q s (x s))) (Icc ε t) := by
        refine (integrableOn_const (C := max M_E 0 * max K 0)
          (hs := measure_Icc_lt_top.ne)).mono'
          (((hE_cont.aestronglyMeasurable measurableSet_Icc).mul hq_am).neg) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        have hME_s : |E s| ≤ max M_E 0 :=
          (by simpa [Real.norm_eq_abs] using hM_E s hs : |E s| ≤ M_E).trans (le_max_left M_E 0)
        have hq_s : |q s (x s)| ≤ max K 0 :=
          (hq_bdd s ⟨hε.1.le.trans hs.1, hs.2.trans (ht.2.trans hT1)⟩ (x s)
            (hx_mem s ⟨hε.1.le.trans hs.1, hs.2.trans ht.2⟩)).trans (le_max_left K 0)
        exact mul_le_mul hME_s hq_s (abs_nonneg _) (le_max_right M_E 0)
      have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hε.2.le hEq_int).mp ⟨hEv_ac, hEv_d_cc⟩ t ⟨hε.2.le, le_rfl⟩
      have hEε : E ε = 1 := by simp [E, P]
      rw [hEε, one_mul, intervalIntegral.integral_neg] at hftc
      have hEt_pos : 0 < E t := Real.exp_pos _
      have hv_eq_div : v t = (E t)⁻¹ * (v ε - ∫ s in ε..t, E s * q s (x s)) := by
        rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hEt_pos.ne']; linarith
      rw [hv_eq_div, mul_sub, ← intervalIntegral.integral_const_mul]
      have hinv : (E t)⁻¹ = Real.exp (-(∫ r in ε..t, p r)) := (Real.exp_neg _).symm
      rw [hinv]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hε.2.le] at hs
      have hp_ii : IntervalIntegrable p volume ε t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hε.2.le).mpr hp_eps
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hp_ii.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hε.2.le]; exact hs)))
        (hp_ii.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hε.2.le]; exact hs)))
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; dsimp [P]; linarith
    have hint_t := biles_integrand_integrable hT0.le hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
      hx_cont hx_mem ht
    have hzero : Tendsto (fun k : ℕ ↦ t / (k + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hterm1 : Tendsto (fun k : ℕ ↦
        Real.exp (-(∫ r in (t / (k + 2 : ℝ))..t, p r)) * v (t / (k + 2 : ℝ))) atTop (𝓝 0) := by
      have hv_lim : Tendsto (fun k : ℕ ↦ v (t / (k + 2 : ℝ))) atTop (𝓝 0) := by
        have hc := (hv_cont 0 ⟨le_rfl, hT0.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
            (Eventually.of_forall fun k ↦
              ⟨by positivity, (div_le_self ht_pos.le (by linarith)).trans ht.2⟩))
        rw [hv0] at hc
        exact hc
      have hv_norm : Tendsto (fun k : ℕ ↦ ‖v (t / (k + 2 : ℝ))‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hv_lim.norm
      refine squeeze_zero_norm (fun k ↦ ?_) hv_norm
      set εk : ℝ := t / ((k : ℝ) + 2)
      have hεk_pos : 0 < εk := div_pos ht_pos (by positivity)
      have hεk_le : εk ≤ t := div_le_self ht_pos.le (by linarith)
      rw [Real.norm_eq_abs, abs_mul]
      have hE := biles_exp_nonneg_le_one hp_nn hεk_pos hεk_le (ht.2.trans hT1)
      rw [abs_of_pos hE.1, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hE.2 (abs_nonneg _)).trans_eq (one_mul _)
    have hterm2 : Tendsto (fun k : ℕ ↦
        ∫ s in (t / (k + 2 : ℝ))..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s))) := by
      have hprim : ContinuousOn (fun u ↦
          ∫ s in u..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s)) (Icc 0 t) := by
        have h1 : ContinuousOn (fun u ↦
            ∫ s in (0 : ℝ)..u, Real.exp (-(∫ r in s..t, p r)) * q s (x s)) (Icc 0 t) := by
          simpa only [uIcc_of_le ht.1] using
            intervalIntegral.continuousOn_primitive_interval' hint_t left_mem_uIcc
        refine ((continuousOn_const
          (c := ∫ s in (0 : ℝ)..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s))).sub h1).congr
          fun u hu ↦ ?_
        change (∫ s in u..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s)) =
          (∫ s in (0 : ℝ)..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s)) -
          ∫ s in (0 : ℝ)..u, Real.exp (-(∫ r in s..t, p r)) * q s (x s)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hint_t.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht.1]; exact hu)))
          (hint_t.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le ht.1]; exact hu)))
        linarith
      exact (hprim 0 ⟨le_rfl, ht.1⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
          (Eventually.of_forall fun k ↦ ⟨by positivity, div_le_self ht_pos.le (by linarith)⟩))
    have hlim := hterm1.sub hterm2
    have hconst : Tendsto (fun _ : ℕ ↦ v t) atTop (𝓝 (v t)) := tendsto_const_nhds
    have heq_ev : ∀ k : ℕ, v t =
        Real.exp (-(∫ r in (t / (k + 2 : ℝ))..t, p r)) * v (t / (k + 2 : ℝ)) -
          ∫ s in (t / (k + 2 : ℝ))..t, Real.exp (-(∫ r in s..t, p r)) * q s (x s) := fun k ↦
      hstep (t / (k + 2 : ℝ)) ⟨by positivity, div_lt_self ht_pos (by linarith)⟩
    have := tendsto_nhds_unique (hconst.congr heq_ev) hlim
    simpa [bilesVelOp] using this
  intro t ht
  rw [hx_int t ht, bilesPosOp]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact hv_eq s ⟨hs.1, hs.2.trans ht.2⟩

/-- Pointwise Lipschitz bound on `bilesVelOp`:
`|bilesVelOp p q f u - bilesVelOp p q g u| ≤ L * C * u` whenever `|f s - g s| ≤ C` on `[0, T]`. -/
private lemma abs_bilesVelOp_sub_le {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {α β K L T C : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    (hq_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y₁ ∈ Icc α β, ∀ y₂ ∈ Icc α β,
      |q t y₁ - q t y₂| ≤ L * |y₁ - y₂|)
    {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 T)) (hf_mem : ∀ t ∈ Icc 0 T, f t ∈ Icc α β)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg_mem : ∀ t ∈ Icc 0 T, g t ∈ Icc α β)
    (hfg : ∀ s ∈ Icc 0 T, |g s - f s| ≤ C) {u : ℝ} (hu : u ∈ Icc 0 T) :
    |bilesVelOp p q f u - bilesVelOp p q g u| ≤ L * C * u := by
  have hf_i := biles_integrand_integrable hT0 hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
    hf_cont hf_mem hu
  have hg_i := biles_integrand_integrable hT0 hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
    hg_cont hg_mem hu
  rw [bilesVelOp, bilesVelOp, neg_sub_neg, ← intervalIntegral.integral_sub hg_i hf_i]
  have hsub_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
    (C := L * C) fun s hs ↦ by
    rw [uIoc_of_le hu.1] at hs
    have hE := biles_exp_nonneg_le_one hp_nn hs.1 hs.2 (hu.2.trans hT1)
    change ‖Real.exp (-(∫ r in s..u, p r)) * q s (g s) -
      Real.exp (-(∫ r in s..u, p r)) * q s (f s)‖ ≤ L * C
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hE.1]
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hu.2⟩
    have hql := hq_lip s ⟨hs.1.le, hs.2.trans (hu.2.trans hT1)⟩
      (g s) (hg_mem s hs_mem) (f s) (hf_mem s hs_mem)
    calc Real.exp (-(∫ r in s..u, p r)) * |q s (g s) - q s (f s)|
        ≤ 1 * (L * C) :=
          mul_le_mul hE.2 (hql.trans (mul_le_mul_of_nonneg_left (hfg s hs_mem) hL))
            (abs_nonneg _) zero_le_one
      _ = L * C := one_mul _
  have := hC
  simpa [Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm, mul_assoc] using hsub_le

end BilesProof

/-- Existence for the Biles–Robinson–Sparker singular Lane–Emden IVP:
if `p` is measurable on `[0, 1]`, nonnegative on `(0, 1]`, and `s ↦ s * p s` is integrable on
`[0, 1]`, and `q` is Carathéodory on `[0, 1] × [α, β]` (`α < a < β`), uniformly bounded by `K > 0`,
and `L`-Lipschitz in its second argument on `[α, β]`, then there exist `T ∈ (0, 1]` and an
absolutely continuous solution `x` on `[0, T]` of `x'' + p(t) x' + q(t, x) = 0`, `x(0) = a`,
`x'(0) = 0` with `x(t) ∈ [α, β]` on `[0, T]`. -/
theorem exists_isBilesLaneEmdenSol {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {a α β K L : ℝ}
    (hα : α < a) (hβ : a < β) (hK : 0 < K) (hL : 0 ≤ L)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    (hq_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y₁ ∈ Icc α β, ∀ y₂ ∈ Icc α β,
      |q t y₁ - q t y₂| ≤ L * |y₁ - y₂|) :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ x : ℝ → ℝ,
      IsBilesLaneEmdenSol p q a T x ∧ ∀ t ∈ Icc 0 T, x t ∈ Icc α β := by
  let δ : ℝ := min (β - a) (a - α)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hβ) (sub_pos.mpr hα)
  let T : ℝ := min 1 (min (Real.sqrt (2 * δ / K)) (Real.sqrt (1 / (L + 1))))
  have hT_pos : 0 < T := by
    dsimp [T]; refine lt_min zero_lt_one (lt_min ?_ ?_) <;> exact Real.sqrt_pos.mpr (by positivity)
  have hT_le_one : T ≤ 1 := min_le_left _ _
  have hKT_le : K * T ^ 2 / 2 ≤ δ := by
    have hle : T ≤ Real.sqrt (2 * δ / K) := (min_le_right _ _).trans (min_le_left _ _)
    have hT_sq : T ^ 2 ≤ 2 * δ / K := (pow_le_pow_left₀ hT_pos.le hle 2).trans_eq
      (Real.sq_sqrt (by positivity))
    have := mul_le_mul_of_nonneg_left hT_sq hK.le
    rw [mul_div_cancel₀ _ hK.ne'] at this; linarith
  have hLT_lt : L * T ^ 2 / 2 < 1 := by
    have hle : T ≤ Real.sqrt (1 / (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hT_sq : T ^ 2 ≤ 1 / (L + 1) := (pow_le_pow_left₀ hT_pos.le hle 2).trans_eq
      (Real.sq_sqrt (by positivity))
    have h1 : L * T ^ 2 ≤ L / (L + 1) :=
      (mul_le_mul_of_nonneg_left hT_sq hL).trans_eq (by ring)
    have h2 : L / (L + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  let S : Set C(Icc (0 : ℝ) T, ℝ) := { f | ∀ t, f t ∈ Icc α β }
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ t : Icc (0 : ℝ) T, (fun f : C(Icc (0 : ℝ) T, ℝ) ↦ f t) ⁻¹' Icc α β := by
      ext f; simp [S]
    rw [hEq]
    exact isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)
  have hS_complete : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_nonempty : Nonempty S := ⟨⟨ContinuousMap.const _ a, fun _ ↦ ⟨hα.le, hβ.le⟩⟩⟩
  let extFun : S → ℝ → ℝ := fun f t ↦ f.1 (projIcc 0 T hT_pos.le t)
  have hext_cont : ∀ f : S, ContinuousOn (extFun f) (Icc 0 T) := fun f ↦
    (f.1.continuous.comp (continuous_projIcc (h := hT_pos.le))).continuousOn
  have hext_mem : ∀ f : S, ∀ t ∈ Icc 0 T, extFun f t ∈ Icc α β := fun f t _ ↦ f.2 _
  have hVel_cont : ∀ f : S, ContinuousOn (bilesVelOp p q (extFun f)) (Icc 0 T) := fun f ↦ by
    have hac := (bilesVelOp_ac_and_deriv hT_pos hT_le_one hp_meas hp_nn hp_int hq_cont hq_meas
      hq_bdd (hext_cont f) (hext_mem f)).1
    simpa only [uIcc_of_le hT_pos.le] using hac.continuousOn
  have hPos_cont : ∀ f : S, ContinuousOn (bilesPosOp p q a (extFun f)) (Icc 0 T) := fun f ↦ by
    have hv_ii : IntervalIntegrable (bilesVelOp p q (extFun f)) volume 0 T :=
      (hVel_cont f).intervalIntegrable_of_Icc hT_pos.le
    have hprim :
        ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, bilesVelOp p q (extFun f) u) (Icc 0 T) := by
      simpa only [uIcc_of_le hT_pos.le] using
        intervalIntegral.continuousOn_primitive_interval' hv_ii left_mem_uIcc
    exact continuousOn_const.add hprim
  have hPos_mem : ∀ f : S, ∀ t ∈ Icc 0 T, bilesPosOp p q a (extFun f) t ∈ Icc α β := fun f t ht ↦ by
    have hdist : |bilesPosOp p q a (extFun f) t - a| ≤ δ := by
      rw [bilesPosOp, add_sub_cancel_left]
      have hlin_ii : IntervalIntegrable (fun u : ℝ ↦ K * u) volume 0 t :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 t
      have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun u hu ↦ by
          rw [Real.norm_eq_abs]
          exact abs_bilesVelOp_le hp_nn hq_bdd (hext_mem f) hT_le_one ⟨hu.1.le, hu.2.trans ht.2⟩)
        hlin_ii
      rw [int_linear_mul K t, Real.norm_eq_abs] at hle
      exact hle.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hK.le) zero_le_two).trans hKT_le)
    have habs := abs_le.mp hdist
    exact ⟨by linarith [min_le_right (β - a) (a - α)], by linarith [min_le_left (β - a) (a - α)]⟩
  let Φ : S → S := fun f ↦
    ⟨⟨fun t ↦ bilesPosOp p q a (extFun f) t.1,
      (hPos_cont f).comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
      fun t ↦ hPos_mem f t.1 t.2⟩
  let c : ℝ≥0 := ⟨L * T ^ 2 / 2, by positivity⟩
  have hc_lt : c < 1 := by exact_mod_cast hLT_lt
  have hΦ_contr : ContractingWith c Φ := by
    refine ⟨hc_lt, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq,
      ContinuousMap.dist_le (mul_nonneg c.coe_nonneg dist_nonneg)]
    intro t
    have hvf_i : IntervalIntegrable (bilesVelOp p q (extFun f)) volume 0 t.1 :=
      (hVel_cont f).intervalIntegrable_of_Icc hT_pos.le |>.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT_pos.le]; exact t.2))
    have hvg_i : IntervalIntegrable (bilesVelOp p q (extFun g)) volume 0 t.1 :=
      (hVel_cont g).intervalIntegrable_of_Icc hT_pos.le |>.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT_pos.le]; exact t.2))
    change dist (bilesPosOp p q a (extFun f) t.1) (bilesPosOp p q a (extFun g) t.1) ≤ _
    rw [Real.dist_eq, bilesPosOp, bilesPosOp, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hvf_i hvg_i]
    have hlin_ii : IntervalIntegrable (fun u : ℝ ↦ (L * dist f.1 g.1) * u) volume 0 t.1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 t.1
    have hle := intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Eventually.of_forall fun u hu ↦ by
        rw [Real.norm_eq_abs]
        exact abs_bilesVelOp_sub_le hT_pos.le hT_le_one hL dist_nonneg hp_meas hp_nn hp_int
          hq_cont hq_meas hq_bdd hq_lip (hext_cont f) (hext_mem f) (hext_cont g) (hext_mem g)
          (fun s _ ↦ by
            rw [abs_sub_comm, ← Real.dist_eq]
            exact ContinuousMap.dist_apply_le_dist (projIcc 0 T hT_pos.le s))
          ⟨hu.1.le, hu.2.trans t.2.2⟩)
      hlin_ii
    rw [int_linear_mul (L * dist f.1 g.1) t.1, Real.norm_eq_abs] at hle
    have hcs : (c : ℝ) * dist f.1 g.1 = L * dist f.1 g.1 * T ^ 2 / 2 := by
      change (L * T ^ 2 / 2) * dist f.1 g.1 = _; ring
    rw [hcs]
    exact hle.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.2.1 t.2.2 2) (mul_nonneg hL dist_nonneg))
      zero_le_two)
  let fstar : S := hΦ_contr.fixedPoint Φ
  have hfstar_fp : Φ fstar = fstar := hΦ_contr.fixedPoint_isFixedPt
  let x : ℝ → ℝ := extFun fstar
  have hx_eq : ∀ t ∈ Icc 0 T, x t = bilesPosOp p q a x t := fun t ht ↦ by
    have hpt : (Φ fstar).1 ⟨t, ht⟩ = fstar.1 ⟨t, ht⟩ :=
      congrArg (fun g : S ↦ g.1 ⟨t, ht⟩) hfstar_fp
    change bilesPosOp p q a x t = fstar.1 ⟨t, ht⟩ at hpt
    have hxt : x t = fstar.1 ⟨t, ht⟩ := by simp [x, extFun, projIcc_of_mem hT_pos.le ht]
    rw [hxt, ← hpt]
  have ⟨hv_ac, hv_ode⟩ := bilesVelOp_ac_and_deriv hT_pos hT_le_one hp_meas hp_nn hp_int hq_cont
    hq_meas hq_bdd (hext_cont fstar) (hext_mem fstar)
  have hv_ii : IntervalIntegrable (bilesVelOp p q x) volume 0 T :=
    (hVel_cont fstar).intervalIntegrable_of_Icc hT_pos.le
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    ((ac_const a 0 T).add
      (hv_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ by
      rw [uIcc_of_le hT_pos.le] at ht; exact (hx_eq t ht).symm
  refine ⟨T, ⟨hT_pos, hT_le_one⟩, x, ⟨hT_pos, bilesVelOp p q x, hx_ac, hv_ac, ?_, ?_, ?_, hv_ode⟩,
    hext_mem fstar⟩
  · rw [hx_eq 0 ⟨le_rfl, hT_pos.le⟩]; simp [bilesPosOp]
  · simp [bilesVelOp]
  · intro t ht; exact hx_eq t ht

/-- Uniqueness for the Biles–Robinson–Sparker singular Lane–Emden IVP:
any two absolutely continuous solutions `x₁, x₂` on `[0, T]` (`0 < T ≤ 1`) taking values in
`[α, β]` coincide everywhere on `[0, T]`. -/
theorem eqOn_of_isBilesLaneEmdenSol {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {a α β K L T : ℝ}
    (hT1 : T ≤ 1) (hL : 0 ≤ L)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 1)))
    (hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ p s)
    (hp_int : IntegrableOn (fun s ↦ s * p s) (Icc 0 1))
    (hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (q t) (Icc α β))
    (hq_meas : ∀ y ∈ Icc α β, AEStronglyMeasurable (fun t ↦ q t y) (volume.restrict (Icc 0 1)))
    (hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc α β, |q t y| ≤ K)
    (hq_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y₁ ∈ Icc α β, ∀ y₂ ∈ Icc α β,
      |q t y₁ - q t y₂| ≤ L * |y₁ - y₂|)
    {x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsBilesLaneEmdenSol p q a T x₁) (hx₁_mem : ∀ t ∈ Icc 0 T, x₁ t ∈ Icc α β)
    (hx₂ : IsBilesLaneEmdenSol p q a T x₂) (hx₂_mem : ∀ t ∈ Icc 0 T, x₂ t ∈ Icc α β) :
    EqOn x₁ x₂ (Icc 0 T) := by
  have hT0 : 0 < T := hx₁.1
  have h1_eq := eq_bilesPosOp_of_isBilesLaneEmdenSol hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
    hx₁ hx₁_mem
  have h2_eq := eq_bilesPosOp_of_isBilesLaneEmdenSol hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
    hx₂ hx₂_mem
  obtain ⟨-, -, hx₁_ac, -, -, -, -, -⟩ := hx₁
  obtain ⟨-, -, hx₂_ac, -, -, -, -, -⟩ := hx₂
  have hx₁_cont : ContinuousOn x₁ (Icc 0 T) := by
    simpa [uIcc_of_le hT0.le] using hx₁_ac.continuousOn
  have hx₂_cont : ContinuousOn x₂ (Icc 0 T) := by
    simpa [uIcc_of_le hT0.le] using hx₂_ac.continuousOn
  have hv₁_cont : ContinuousOn (bilesVelOp p q x₁) (Icc 0 T) := by
    have hac := (bilesVelOp_ac_and_deriv hT0 hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
      hx₁_cont hx₁_mem).1
    simpa [uIcc_of_le hT0.le] using hac.continuousOn
  have hv₂_cont : ContinuousOn (bilesVelOp p q x₂) (Icc 0 T) := by
    have hac := (bilesVelOp_ac_and_deriv hT0 hT1 hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
      hx₂_cont hx₂_mem).1
    simpa [uIcc_of_le hT0.le] using hac.continuousOn
  have hdiff_cont : ContinuousOn (fun s ↦ |x₁ s - x₂ s|) (Icc 0 T) :=
    continuous_abs.comp_continuousOn (hx₁_cont.sub hx₂_cont)
  have hgronwall_hyp : ∀ t ∈ Icc 0 T,
      |x₁ t - x₂ t| ≤ 0 + ∫ s in (0 : ℝ)..t, L * |x₁ s - x₂ s| := by
    intro t ht
    rw [zero_add, h1_eq t ht, h2_eq t ht, bilesPosOp, bilesPosOp, add_sub_add_left_eq_sub]
    have hvi1 : IntervalIntegrable (bilesVelOp p q x₁) volume 0 t :=
      (hv₁_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hvi2 : IntervalIntegrable (bilesVelOp p q x₂) volume 0 t :=
      (hv₂_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [← intervalIntegral.integral_sub hvi1 hvi2]
    set I_t : ℝ := ∫ s in (0 : ℝ)..t, L * |x₁ s - x₂ s|
    have hLdiff_ii : IntervalIntegrable (fun s ↦ L * |x₁ s - x₂ s|) volume 0 T :=
      (continuousOn_const.mul hdiff_cont).intervalIntegrable_of_Icc hT0.le
    have hI_nn : 0 ≤ I_t := intervalIntegral.integral_nonneg ht.1 fun s _ ↦
      mul_nonneg hL (abs_nonneg _)
    have hvel_le : ∀ u ∈ Ioc 0 t,
        ‖bilesVelOp p q x₁ u - bilesVelOp p q x₂ u‖ ≤ I_t := by
      intro u hu
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.trans ht.2⟩
      have hf_i := biles_integrand_integrable hT0.le hT1 hp_meas hp_nn hp_int hq_cont hq_meas
        hq_bdd hx₁_cont hx₁_mem huT
      have hg_i := biles_integrand_integrable hT0.le hT1 hp_meas hp_nn hp_int hq_cont hq_meas
        hq_bdd hx₂_cont hx₂_mem huT
      rw [Real.norm_eq_abs, bilesVelOp, bilesVelOp, neg_sub_neg,
        ← intervalIntegral.integral_sub hg_i hf_i]
      have hLdiff_0u : IntervalIntegrable (fun s ↦ L * |x₁ s - x₂ s|) volume 0 u :=
        hLdiff_ii.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT0.le]; exact huT))
      have hLdiff_ut : IntervalIntegrable (fun s ↦ L * |x₁ s - x₂ s|) volume u t :=
        hLdiff_ii.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT0.le]; exact huT)
          (by rw [uIcc_of_le hT0.le]; exact ht))
      have hle_u := intervalIntegral.norm_integral_le_of_norm_le hu.1.le
        (Eventually.of_forall fun s hs ↦ by
          have hE := biles_exp_nonneg_le_one hp_nn hs.1 hs.2 (huT.2.trans hT1)
          change ‖Real.exp (-(∫ r in s..u, p r)) * q s (x₂ s) -
            Real.exp (-(∫ r in s..u, p r)) * q s (x₁ s)‖ ≤ L * |x₁ s - x₂ s|
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hE.1]
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans huT.2⟩
          have hql := hq_lip s ⟨hs.1.le, hs.2.trans (huT.2.trans hT1)⟩
            (x₂ s) (hx₂_mem s hsT) (x₁ s) (hx₁_mem s hsT)
          rw [abs_sub_comm (x₂ s) (x₁ s)] at hql
          exact (mul_le_mul hE.2 hql (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        hLdiff_0u
      rw [Real.norm_eq_abs] at hle_u
      have hrem_nn : 0 ≤ ∫ s in u..t, L * |x₁ s - x₂ s| :=
        intervalIntegral.integral_nonneg hu.2 fun s _ ↦ mul_nonneg hL (abs_nonneg _)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hLdiff_0u hLdiff_ut
      dsimp [I_t]; linarith
    have hpos_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := I_t)
      fun u hu ↦ by rw [uIoc_of_le ht.1] at hu; exact hvel_le u hu
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hpos_le
    exact hpos_le.trans (mul_le_of_le_one_right hI_nn (ht.2.trans hT1))
  have hzero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hdiff_cont
    (integrableOn_const (C := L) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hL) hgronwall_hyp
  intro t ht
  have hle0 := hzero t ht
  rw [zero_mul] at hle0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Concrete analytical witness for `Papers.arxiv_2405_08736.IsBilesLaneEmdenSol`:
`x(t) = 1 - t ^ 2 / 6` solves the singular Lane–Emden IVP `x'' + (2 / t) x' + 1 = 0` on `[0, 1]`
with `x(0) = 1`, `x'(0) = 0`. -/
theorem isBilesLaneEmdenSol_zero_witness :
    IsBilesLaneEmdenSol (fun t ↦ 2 / t) (fun _ _ ↦ 1) 1 1 (fun t ↦ 1 - t ^ 2 / 6) := by
  have hi_eq : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, (-1 / 3 : ℝ) * s = -(t ^ 2 / 6) := fun t ↦ by
    rw [int_linear_mul (-1 / 3) t]; ring
  have hx_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t ^ 2 / 6) 0 1 := by
    have hii : IntervalIntegrable (fun s : ℝ ↦ (-1 / 3 : ℝ) * s) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have h := hii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    refine ((ac_const 1 0 1).add h).congr fun t _ ↦ ?_
    simp only [Pi.add_apply]; rw [hi_eq t]; ring
  have hv_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ (-1 / 3 : ℝ) * t) 0 1 := by
    have hii : IntervalIntegrable (fun _ : ℝ ↦ (-1 / 3 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    refine (hii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).congr fun t _ ↦ ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  refine ⟨zero_lt_one, fun t ↦ (-1 / 3 : ℝ) * t, hx_ac, hv_ac, by norm_num, by norm_num, ?_, ?_⟩
  · intro t _
    rw [hi_eq t]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hd : HasDerivAt (fun s : ℝ ↦ (-1 / 3 : ℝ) * s) (-1 / 3) t :=
      ((hasDerivAt_id t).const_mul (-1 / 3 : ℝ)).congr_deriv (by ring)
    exact hd.congr_deriv (by field_simp [ht0]; ring)

/-- Concrete nonlinear polytropic witness instantiating
`Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol` and
`Papers.arxiv_2405_08736.eqOn_of_isBilesLaneEmdenSol`: the index-`3` singular Lane–Emden equation
`x''(t) + (2 / t) x'(t) + x(t) ^ 3 = 0` with `x(0) = 1`, `x'(0) = 0` admits a unique local
absolutely continuous solution valued in `[0, 2]`. -/
theorem exists_isBilesLaneEmdenSol_cubic_witness :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ x : ℝ → ℝ,
      IsBilesLaneEmdenSol (fun t ↦ 2 / t) (fun _ y ↦ y ^ 3) 1 T x ∧
      (∀ t ∈ Icc 0 T, x t ∈ Icc 0 2) ∧
      ∀ y : ℝ → ℝ,
        IsBilesLaneEmdenSol (fun t ↦ 2 / t) (fun _ y ↦ y ^ 3) 1 T y →
        (∀ t ∈ Icc 0 T, y t ∈ Icc 0 2) →
        EqOn y x (Icc 0 T) := by
  have hp_meas : AEStronglyMeasurable (fun t : ℝ ↦ 2 / t) (volume.restrict (Icc 0 1)) :=
    (measurable_const.div measurable_id).aestronglyMeasurable
  have hp_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ 2 / s := fun s hs ↦ div_nonneg zero_le_two hs.1.le
  have hp_int : IntegrableOn (fun s : ℝ ↦ s * (2 / s)) (Icc 0 1) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ s * (2 / s)) (Ioc 0 1) :=
      (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun s hs ↦ (mul_div_cancel₀ 2 hs.1.ne').symm) measurableSet_Ioc
    exact h1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hq_cont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun y : ℝ ↦ y ^ 3) (Icc 0 2) :=
    fun _ _ ↦ (continuous_pow 3).continuousOn
  have hq_meas : ∀ y ∈ Icc (0 : ℝ) 2,
      AEStronglyMeasurable (fun _ : ℝ ↦ y ^ 3) (volume.restrict (Icc 0 1)) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hq_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 2, |y ^ 3| ≤ 8 := fun _ _ y hy ↦ by
    rw [abs_of_nonneg (pow_nonneg hy.1 3)]
    exact (pow_le_pow_left₀ hy.1 hy.2 3).trans_eq (by norm_num)
  have hq_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y₁ ∈ Icc (0 : ℝ) 2, ∀ y₂ ∈ Icc (0 : ℝ) 2,
      |y₁ ^ 3 - y₂ ^ 3| ≤ 12 * |y₁ - y₂| := fun _ _ y₁ hy₁ y₂ hy₂ ↦ by
    have hfac : y₁ ^ 3 - y₂ ^ 3 = (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) * (y₁ - y₂) := by ring
    rw [hfac, abs_mul]
    have hsum_nn : 0 ≤ y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 := by nlinarith [hy₁.1, hy₂.1]
    have hsum_le : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 ≤ 12 := by nlinarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
    rw [abs_of_nonneg hsum_nn]
    exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
  obtain ⟨T, hT, x, hx_sol, hx_mem⟩ := exists_isBilesLaneEmdenSol (a := 1) (α := 0) (β := 2)
    (K := 8) (L := 12) zero_lt_one one_lt_two (by norm_num) (by norm_num) hp_meas hp_nn hp_int
    hq_cont hq_meas hq_bdd hq_lip
  refine ⟨T, hT, x, hx_sol, hx_mem, fun y hy_sol hy_mem ↦ ?_⟩
  exact eqOn_of_isBilesLaneEmdenSol hT.2 (by norm_num) hp_meas hp_nn hp_int hq_cont hq_meas hq_bdd
    hq_lip hy_sol hy_mem hx_sol hx_mem

/-! ### 3. Integral Equivalence and Picard–Lindelöf on Open Domains -/

section LocallyLipschitzDef

variable {E : Type*} [NormedAddCommGroup E]

/-- Locally Lipschitz condition in the state variable on compact subsets:
for every compact subset `K ⊆ D`, there exists `L > 0` such that
`‖f(t, x) - f(t, y)‖ ≤ L * ‖x - y‖` whenever `(t, x), (t, y) ∈ K`. -/
def IsLocallyLipschitzInState (D : Set (ℝ × E)) (f : ℝ × E → E) : Prop :=
  ∀ K ⊆ D, IsCompact K → ∃ L > (0 : ℝ),
    ∀ t x y, (t, x) ∈ K → (t, y) ∈ K → ‖f (t, x) - f (t, y)‖ ≤ L * ‖x - y‖

/-- Unfolded definition of `Papers.arxiv_2405_08736.IsLocallyLipschitzInState`. -/
theorem isLocallyLipschitzInState_def (D : Set (ℝ × E)) (f : ℝ × E → E) :
    IsLocallyLipschitzInState D f =
      (∀ K ⊆ D, IsCompact K → ∃ L > (0 : ℝ),
        ∀ t x y, (t, x) ∈ K → (t, y) ∈ K → ‖f (t, x) - f (t, y)‖ ≤ L * ‖x - y‖) := rfl

@[simp, grind =]
theorem isLocallyLipschitzInState_iff (D : Set (ℝ × E)) (f : ℝ × E → E) :
    IsLocallyLipschitzInState D f ↔
      ∀ K ⊆ D, IsCompact K → ∃ L > (0 : ℝ),
        ∀ t x y, (t, x) ∈ K → (t, y) ∈ K → ‖f (t, x) - f (t, y)‖ ≤ L * ‖x - y‖ := Iff.rfl

end LocallyLipschitzDef

section Section2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integral equivalence for initial value problems on an open domain:
for a continuous vector field `f : ℝ × E → E` on `D ⊆ ℝ × E` and `t₀ ∈ (a, b)`,
a continuous curve `x : ℝ → E` whose graph over `(a, b)` lies in `D` satisfies
`x'(t) = f(t, x(t))` on `(a, b)` with `x(t₀) = x₀` if and only if
`x(t) = x₀ + ∫_{t₀}^t f(s, x(s)) ds` for all `t ∈ (a, b)`. -/
theorem isIVPSolOn_iff_integral {D : Set (ℝ × E)} {f : ℝ × E → E}
    (hf : ContinuousOn f D) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {x₀ : E} {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ioo a b)) (hx_mem : ∀ t ∈ Ioo a b, (t, x t) ∈ D) :
    (x t₀ = x₀ ∧ ∀ t ∈ Ioo a b, HasDerivAt x (f (t, x t)) t) ↔
      ∀ t ∈ Ioo a b, x t = x₀ + ∫ s in t₀..t, f (s, x s) := by
  have hcomp : ContinuousOn (fun s ↦ f (s, x s)) (Ioo a b) :=
    hf.comp (continuousOn_id.prodMk hx_cont) hx_mem
  have huIcc_sub : ∀ {t : ℝ}, t ∈ Ioo a b → uIcc t₀ t ⊆ Ioo a b := fun {t} ht s hs ↦
    ⟨(lt_min ht₀.1 ht.1).trans_le hs.1, hs.2.trans_lt (max_lt ht₀.2 ht.2)⟩
  constructor
  · rintro ⟨hx0, hderiv⟩ t ht
    have hsub : uIcc t₀ t ⊆ Ioo a b := huIcc_sub ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
      (fun s hs ↦ hderiv s (hsub hs))
      ((hcomp.mono hsub).intervalIntegrable)
    rw [hftc, hx0, add_sub_cancel]
  · intro hint
    refine ⟨by simpa using hint t₀ ht₀, fun t ht ↦ ?_⟩
    have hint_t₀t : IntervalIntegrable (fun s ↦ f (s, x s)) volume t₀ t :=
      (hcomp.mono (huIcc_sub ht)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ f (s, x s)) (𝓝 t) volume :=
      hcomp.stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hcont_at : ContinuousAt (fun s ↦ f (s, x s)) t :=
      hcomp.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hderiv_int :=
      (intervalIntegral.integral_hasDerivAt_right hint_t₀t hmeas hcont_at).const_add x₀
    exact hderiv_int.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hint s hs)

end Section2

/-- Exit-time trapping bound: if `M' * ε ≤ ρ / 2` and `‖f(t, z)‖ ≤ M'` on
`Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ ρ`, then any curve `y` on `s ⊆ Icc (t₀ - ε) (t₀ + ε)`
starting at `y t₀ = x₀` whose segment from `t₀` to `t` lies in `s` and solves `y' = f(t, y)`
within `s` must satisfy `y t ∈ closedBall x₀ ρ`. -/
private lemma mem_closedBall_of_ivp_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → E} {t₀ ε ρ M' : ℝ} {x₀ : E} {s : Set ℝ}
    (hρ : 0 < ρ) (hM' : 0 < M') (hε : 0 < ε) (hM'ε : M' * ε ≤ ρ / 2)
    (hs_sub : s ⊆ Icc (t₀ - ε) (t₀ + ε))
    (hf_norm : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ z ∈ closedBall x₀ ρ, ‖f (t, z)‖ ≤ M')
    {y : ℝ → E} (hy0 : y t₀ = x₀)
    (hy_deriv : ∀ t ∈ s, HasDerivWithinAt y (f (t, y t)) s t)
    {t : ℝ} (ht_seg : MapsTo (fun θ : ℝ ↦ t₀ + θ * (t - t₀)) (Icc 0 1) s) :
    y t ∈ closedBall x₀ ρ := by
  by_contra hnot
  rw [Metric.mem_closedBall] at hnot; push Not at hnot
  let seg : ℝ → ℝ := fun θ ↦ t₀ + θ * (t - t₀)
  have ht_mem : t ∈ Icc (t₀ - ε) (t₀ + ε) := by
    simpa [seg] using hs_sub (ht_seg ⟨zero_le_one, le_rfl⟩)
  have hy_cont : ContinuousOn y s := fun u hu ↦ (hy_deriv u hu).continuousWithinAt
  let d : ℝ → ℝ := fun θ ↦ dist (y (seg θ)) x₀
  have hyseg_cont : ContinuousOn (fun θ ↦ y (seg θ)) (Icc 0 1) :=
    hy_cont.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn ht_seg
  have hd_cont : ContinuousOn d (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hyseg_cont.prodMk continuousOn_const)
  let ExitSet : Set ℝ := Icc 0 1 ∩ d ⁻¹' Ici ρ
  have hExit_closed : IsClosed ExitSet :=
    hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hExit_ne : ExitSet.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
    change ρ ≤ dist (y (t₀ + 1 * (t - t₀))) x₀
    rw [one_mul, add_sub_cancel]; exact hnot.le⟩
  have hExit_bdd : BddBelow ExitSet := ⟨0, fun _ hθ ↦ hθ.1.1⟩
  set θstar : ℝ := sInf ExitSet
  have hθstar_mem : θstar ∈ ExitSet := hExit_closed.csInf_mem hExit_ne hExit_bdd
  have hd0_eq : d 0 = 0 := by
    change dist (y (t₀ + 0 * (t - t₀))) x₀ = 0
    rw [zero_mul, add_zero, hy0, dist_self]
  have hθstar_pos : 0 < θstar := lt_of_le_of_ne hθstar_mem.1.1 fun h0 ↦ by
    have hd_ge : ρ ≤ d θstar := hθstar_mem.2
    rw [← h0, hd0_eq] at hd_ge; linarith
  have hd_le_ρ : ∀ θ ∈ Icc 0 θstar, y (seg θ) ∈ closedBall x₀ ρ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · by_contra hgt
      rw [Metric.mem_closedBall] at hgt; push Not at hgt
      obtain ⟨θ', hθ'_mem, hθ'_eq⟩ := intermediate_value_Icc hθstar_pos.le
        (hd_cont.mono (Icc_subset_Icc_right hθstar_mem.1.2))
        ⟨by rw [hd0_eq]; exact hρ.le, hgt.le⟩
      have hθ'_exit : θ' ∈ ExitSet :=
        ⟨⟨hθ'_mem.1, hθ'_mem.2.trans hθstar_mem.1.2⟩, hθ'_eq.ge⟩
      have hle_inf : θstar ≤ θ' := csInf_le hExit_bdd hθ'_exit
      have hne : θ' ≠ θstar := fun heq ↦ by rw [heq] at hθ'_eq; linarith
      exact hne (le_antisymm hθ'_mem.2 hle_inf)
    · by_contra hgt
      rw [Metric.mem_closedBall] at hgt; push Not at hgt
      have hex : θ ∈ ExitSet := ⟨⟨hθ.1, hlt.le.trans hθstar_mem.1.2⟩, hgt.le⟩
      linarith [csInf_le hExit_bdd hex]
  have hseg_d : ∀ θ ∈ Icc 0 θstar,
      HasDerivWithinAt (fun u ↦ y (seg u)) ((t - t₀) • f (seg θ, y (seg θ)))
        (Icc 0 θstar) θ := fun θ hθ ↦ by
    have hθ01 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans hθstar_mem.1.2⟩
    have h1 : HasDerivWithinAt seg (t - t₀) (Icc 0 θstar) θ :=
      (((hasDerivAt_id θ).mul_const (t - t₀)).const_add t₀).congr_deriv (one_mul _)
        |>.hasDerivWithinAt
    exact HasDerivWithinAt.scomp θ
      (hy_deriv (seg θ) (ht_seg hθ01)) h1
      (fun u hu ↦ ht_seg ⟨hu.1, hu.2.trans hθstar_mem.1.2⟩)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ y (seg u)) (f' := fun θ ↦ (t - t₀) • f (seg θ, y (seg θ)))
    (s := Icc 0 θstar) (C := M' * ε) hseg_d
    (fun θ hθ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |t - t₀| ≤ ε := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
      have hθ01 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans hθstar_mem.1.2⟩
      have h2 : ‖f (seg θ, y (seg θ))‖ ≤ M' :=
        hf_norm (seg θ) (hs_sub (ht_seg hθ01)) (y (seg θ)) (hd_le_ρ θ hθ)
      calc |t - t₀| * ‖f (seg θ, y (seg θ))‖ ≤ ε * M' :=
            mul_le_mul h1 h2 (norm_nonneg _) hε.le
        _ = M' * ε := mul_comm _ _)
    (convex_Icc 0 θstar) ⟨le_rfl, hθstar_pos.le⟩ ⟨hθstar_pos.le, le_rfl⟩
  have h0_val : y (seg 0) = x₀ := by
    change y (t₀ + 0 * (t - t₀)) = x₀; rw [zero_mul, add_zero, hy0]
  rw [h0_val, Real.norm_eq_abs, sub_zero, abs_of_pos hθstar_pos] at hmv
  have hd_ge : ρ ≤ ‖y (seg θstar) - x₀‖ := by rw [← dist_eq_norm]; exact hθstar_mem.2
  have hprod_le : M' * ε * θstar ≤ ρ / 2 :=
    (mul_le_of_le_one_right (mul_nonneg hM'.le hε.le) hθstar_mem.1.2).trans hM'ε
  linarith

/-- Picard–Lindelöf local existence and uniqueness on an open domain:
if `D ⊆ ℝ × EuclideanSpace ℝ (Fin n)` is open and `f : ℝ × EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)` is continuous on `D` and locally Lipschitz in `x`, then for every
`(t₀, x₀) ∈ D` there exist `ε > 0`, `r > 0`, and a solution `x` on `(t₀ - ε, t₀ + ε)` with
`x t₀ = x₀`, unique among all solutions of `y' = f(t, y)`, `y t₀ = x₀` on `(t₀ - ε, t₀ + ε)`. -/
theorem exists_unique_local_ivp_sol_of_isLocallyLipschitzInState {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {f : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f D) (hf_lip : IsLocallyLipschitzInState D f)
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hmem : (t₀, x₀) ∈ D) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ),
      Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ r ⊆ D ∧
      (∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        x t₀ = x₀ ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), (t, x t) ∈ D ∧ x t ∈ closedBall x₀ r ∧
          HasDerivAt x (f (t, x t)) t) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          y t₀ = x₀ →
          (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt y (f (t, y t)) t) →
          EqOn y x (Ioo (t₀ - ε) (t₀ + ε))) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD (t₀, x₀) hmem
  set ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  set K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc (t₀ - ρ) (t₀ + ρ) ×ˢ closedBall x₀ ρ
  have hK_sub : K ⊆ D := fun p hp ↦ hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, lt_of_le_of_lt (Metric.mem_closedBall.mp hp.2) (by dsimp [ρ]; linarith)⟩
    rw [Real.dist_eq, abs_lt]
    have hp1 : t₀ - ρ ≤ p.1 := hp.1.1
    have hp2 : p.1 ≤ t₀ + ρ := hp.1.2
    change -δ < p.1 - t₀ ∧ p.1 - t₀ < δ
    dsimp [ρ] at hp1 hp2
    exact ⟨by linarith, by linarith⟩)
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  obtain ⟨L, hL, hL_lip⟩ := hf_lip K hK_sub hK_compact
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hf_cont.mono hK_sub)
  set M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set ε : ℝ := min ρ (ρ / (2 * M'))
  have hε : 0 < ε := lt_min hρ (div_pos hρ (by positivity))
  have hM'ε : M' * ε ≤ ρ / 2 := by
    have hle : ε ≤ ρ / (2 * M') := min_le_right _ _
    calc M' * ε ≤ M' * (ρ / (2 * M')) := mul_le_mul_of_nonneg_left hle hM'.le
      _ = ρ / 2 := by field_simp [hM'.ne']
  have hsub_K : Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ ρ ⊆ K :=
    Set.prod_mono (Icc_subset_Icc (by linarith [min_le_left ρ (ρ / (2 * M'))])
      (by linarith [min_le_left ρ (ρ / (2 * M'))])) Subset.rfl
  let t₀' : Icc (t₀ - ε) (t₀ + ε) := ⟨t₀, by linarith, by linarith⟩
  let aNN : ℝ≥0 := ⟨ρ, hρ.le⟩
  let MNN : ℝ≥0 := ⟨M', hM'.le⟩
  let LNN : ℝ≥0 := ⟨L, hL.le⟩
  have hball_eq : closedBall x₀ (aNN : ℝ) = closedBall x₀ ρ := rfl
  have hf_norm : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ y ∈ closedBall x₀ ρ, ‖f (t, y)‖ ≤ M' :=
    fun t ht y hy ↦ (hM (t, y) (hsub_K ⟨ht, hy⟩)).trans (le_max_left M 1)
  have hPL : IsPicardLindelof (fun t y ↦ f (t, y)) t₀' x₀ aNN 0 MNN LNN := by
    refine
      { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
        continuousOn := fun y hy ↦
          (hf_cont.mono (hsub_K.trans hK_sub)).comp (continuousOn_id.prodMk continuousOn_const)
            fun t ht ↦ ⟨ht, hball_eq ▸ hy⟩
        norm_le := fun t ht y hy ↦ hf_norm t ht y (hball_eq ▸ hy)
        mul_max_le := ?_ }
    · rw [dist_eq_norm, dist_eq_norm]
      change ‖f (t, y₁) - f (t, y₂)‖ ≤ L * ‖y₁ - y₂‖
      exact hL_lip t y₁ y₂ (hsub_K ⟨ht, hball_eq ▸ hy₁⟩) (hsub_K ⟨ht, hball_eq ▸ hy₂⟩)
    · change M' * max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) ≤ ρ - 0
      have hmax_eq : max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) = ε := by
        rw [show t₀ + ε - t₀ = ε by ring, show t₀ - (t₀ - ε) = ε by ring, max_self]
      rw [hmax_eq]; linarith
  obtain ⟨x, hx0, hx_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hx0' : x t₀ = x₀ := hx0
  have ht₀_oo : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hx_mem_ball : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), x t ∈ closedBall x₀ ρ := fun t ht ↦
    mem_closedBall_of_ivp_within hρ hM' hε hM'ε Subset.rfl hf_norm hx0' hx_deriv
      fun θ hθ ↦ (convex_Icc (t₀ - ε) (t₀ + ε)).segment_subset (Ioo_subset_Icc_self ht₀_oo) ht
        (by
          rw [segment_eq_image ℝ]
          exact ⟨θ, hθ, by simp [smul_eq_mul]; ring⟩)
  refine ⟨ε, hε, ρ, hρ, hsub_K.trans hK_sub, x, hx0', fun t ht ↦ ?_, fun y hy0 hy ↦ ?_⟩
  · have ht_cc : t ∈ Icc (t₀ - ε) (t₀ + ε) := Ioo_subset_Icc_self ht
    exact ⟨hK_sub (hsub_K ⟨ht_cc, hx_mem_ball t ht_cc⟩), hx_mem_ball t ht_cc,
      (hx_deriv t ht_cc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  · have hy_mem_ball : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), y t ∈ closedBall x₀ ρ := fun t ht ↦
      mem_closedBall_of_ivp_within hρ hM' hε hM'ε Ioo_subset_Icc_self hf_norm hy0
        (fun s hs ↦ (hy s hs).hasDerivWithinAt)
        fun θ hθ ↦ (convex_Ioo (t₀ - ε) (t₀ + ε)).segment_subset ht₀_oo ht
          (by
            rw [segment_eq_image ℝ]
            exact ⟨θ, hθ, by simp [smul_eq_mul]; ring⟩)
    exact ODE_solution_unique_of_mem_Ioo (v := fun t z ↦ f (t, z))
      (s := fun _ ↦ closedBall x₀ ρ) (K := ⟨L, hL.le⟩) (t₀ := t₀)
      (fun t ht ↦ hPL.lipschitzOnWith t (Ioo_subset_Icc_self ht)) ht₀_oo
      (fun t ht ↦ ⟨hy t ht, hy_mem_ball t ht⟩)
      (fun t ht ↦ ⟨(hx_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
        hx_mem_ball t (Ioo_subset_Icc_self ht)⟩)
      (by rw [hy0, hx0'])

end Papers.arxiv_2405_08736
