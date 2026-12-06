module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamical behaviors of the
   special fractional-order Chen-Lee system", arXiv:2408.08140,
   https://arxiv.org/abs/2408.08140v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Solution
import PaperLib.Analysis.FractionalCalculus.CaputoInstability
import PaperLib.Analysis.FractionalCalculus.CaputoODE
import PaperLib.Analysis.FractionalCalculus.CaputoStability
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Preliminaries on Fractional Differential Systems

Formalizes Section 2 ("Preliminaries on fractional differential systems", lines 62–158 of
`Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`) for Mihai
Ivan, *"Dynamical behaviors of the special fractional-order Chen-Lee system"*, `arXiv:2408.08140`:

1. **Riemann–Liouville and Caputo operators**: reuses `MeasureTheory.riemannLiouvilleIntegral` and
   `MeasureTheory.caputoDeriv`, defines Caputo–Volterra (`IsCaputoVolterraSolOn`) and classical
   Caputo (`IsCaputoClassicalSolOn`) solutions on $[0, T]$, and proves the classical-to-Volterra
   bridge `IsCaputoClassicalSolOn.isCaputoVolterraSolOn` and the finite-dimensional
   Volterra-to-classical upgrade `IsCaputoVolterraSolOn.exists_eqOn_isCaputoClassicalSolOn`.
2. **Diethelm–Ford existence and uniqueness**: establishes uniqueness on $[0, T]$ via the weakly
   singular fractional Gronwall inequality (`eqOn_of_isCaputoVolterraSolOn`), local existence and
   uniqueness of Caputo–Volterra solutions in real Banach spaces
   (`exists_unique_caputoVolterraSolOn`), and local existence and uniqueness of classical
   differentiable Caputo solutions in finite-dimensional Euclidean spaces
   (`exists_unique_caputoClassicalSolOn`), plus a counterexample showing necessity of the trapping
   bound (`theorem1_counterexample_without_trapping`).
3. **Equilibrium points, Jacobian, Matignon's test, and spectral/trajectory criteria**: defines
   equilibrium points (`IsEquilibriumPoint`), the Jacobian matrix (`jacobianMatrix`), Matignon
   asymptotic and local stability (`IsMatignonAsymptoticallyStable`, `IsMatignonLocallyStable`,
   `IsMatignonUnstable`), proves the spectral criteria for real eigenvalues
   (`isMatignonUnstable_of_nonneg_real_root`, `isMatignonAsymptoticallyStable_of_neg_real_roots`),
   and establishes the nonlinear trajectory-level Matignon linearization theorems
   (`isCaputoLocallyAsymptoticallyStable_of_isMatignonAsymptoticallyStable`,
   `not_isCaputoLyapunovStable_of_eigval_sector`, `not_isCaputoLyapunovStable_of_pos_root`).

## Main declarations

- `Papers.arxiv_2408_08140.IsCaputoVolterraSolOn`,
  `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn`,
  `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn.isCaputoVolterraSolOn`,
  `Papers.arxiv_2408_08140.IsCaputoVolterraSolOn.exists_eqOn_isCaputoClassicalSolOn`: integral and
  differential formulations of the Caputo initial value problem on $[0, T]$.
- `Papers.arxiv_2408_08140.eqOn_of_isCaputoVolterraSolOn`,
  `Papers.arxiv_2408_08140.exists_unique_caputoVolterraSolOn`,
  `Papers.arxiv_2408_08140.exists_unique_caputoClassicalSolOn`,
  `Papers.arxiv_2408_08140.theorem1_counterexample_without_trapping`: uniqueness and local
  existence for nonlinear Caputo–Volterra and classical Caputo systems.
- `Papers.arxiv_2408_08140.IsEquilibriumPoint`,
  `Papers.arxiv_2408_08140.caputoDeriv_const_of_isEquilibriumPoint`,
  `Papers.arxiv_2408_08140.jacobianMatrix`: equilibrium states and linearization.
- `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable`,
  `Papers.arxiv_2408_08140.IsMatignonLocallyStable`,
  `Papers.arxiv_2408_08140.IsMatignonUnstable`,
  `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable.isMatignonLocallyStable`,
  `Papers.arxiv_2408_08140.isMatignonUnstable_of_abs_arg_lt`,
  `Papers.arxiv_2408_08140.isMatignonUnstable_of_nonneg_real_root`,
  `Papers.arxiv_2408_08140.isMatignonAsymptoticallyStable_of_neg_real_roots`,
  `Papers.arxiv_2408_08140.isCaputoLocallyAsymptoticallyStable_of_isMatignonAsymptoticallyStable`,
  `Papers.arxiv_2408_08140.not_isCaputoLyapunovStable_of_eigval_sector`,
  `Papers.arxiv_2408_08140.not_isCaputoLocallyAsymptoticallyStable_of_eigval_sector`,
  `Papers.arxiv_2408_08140.not_isCaputoLyapunovStable_of_pos_root`: Matignon's spectral
  stability criterion, real-eigenvalue tests, and nonlinear trajectory-level linearization theorems.

## Source correspondence

* `Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`
  (Section 2):
  - Equations `(1)`–`(4)` and Definition 1: `MeasureTheory.riemannLiouvilleIntegral`,
    `MeasureTheory.caputoDeriv`.
  - Equations `(5)`–`(8)`: `Papers.arxiv_2408_08140.IsCaputoVolterraSolOn`,
    `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn`,
    `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn.isCaputoVolterraSolOn`,
    `Papers.arxiv_2408_08140.IsCaputoVolterraSolOn.exists_eqOn_isCaputoClassicalSolOn`.
  - Theorem 1: `Papers.arxiv_2408_08140.eqOn_of_isCaputoVolterraSolOn`,
    `Papers.arxiv_2408_08140.exists_unique_caputoVolterraSolOn`,
    `Papers.arxiv_2408_08140.exists_unique_caputoClassicalSolOn`.
  - Equation `(9)`: `Papers.arxiv_2408_08140.IsEquilibriumPoint`,
    `Papers.arxiv_2408_08140.caputoDeriv_const_of_isEquilibriumPoint`,
    `Papers.arxiv_2408_08140.jacobianMatrix`.
  - Proposition 1 (Matignon's test) and Equation `(10)`:
    `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable`,
    `Papers.arxiv_2408_08140.IsMatignonLocallyStable`,
    `Papers.arxiv_2408_08140.IsMatignonUnstable`,
    `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable.isMatignonLocallyStable`,
    `Papers.arxiv_2408_08140.isMatignonUnstable_of_abs_arg_lt`,
    `Papers.arxiv_2408_08140.isCaputoLocallyAsymptoticallyStable_of_isMatignonAsymptoticallyStable`,
    `Papers.arxiv_2408_08140.not_isCaputoLyapunovStable_of_eigval_sector`.
  - Lemma 1(i)–(ii): `Papers.arxiv_2408_08140.isMatignonUnstable_of_nonneg_real_root`,
    `Papers.arxiv_2408_08140.isMatignonAsymptoticallyStable_of_neg_real_roots`,
    `Papers.arxiv_2408_08140.not_isCaputoLyapunovStable_of_pos_root`.

## Formalization Notes

* Theorem 1 in `arXiv:2408.08140v1` (lines 120–123) asserts existence and uniqueness of a
  solution on $[0, T] \times D$ for arbitrary $T > 0$ under differentiability, boundedness, and
  local Lipschitz continuity of $f$ on $D \subset \mathbb{R}^n$, omitting the Diethelm–Ford
  small-time trapping bound $M T^q / \Gamma(q + 1) \le \delta$ (and contraction bound
  $L T^q / \Gamma(q + 1) < 1$ for Banach contraction) needed for trajectories starting at $x_0$
  to remain in $\overline{B}(x_0, \delta) \subseteq D$ up to time $T$. Without the trapping
  bound, global existence in $D$ fails even for $f \equiv 1$ on $D = [-1, 1]$ at $x_0 = 0$,
  $q = 1/2$, $T = 4$ (`theorem1_counterexample_without_trapping`). The formalization in
  `exists_unique_caputoVolterraSolOn` and `exists_unique_caputoClassicalSolOn` restores these
  standard Diethelm–Ford hypotheses (`IsClosed D`, `closedBall x₀ δ ⊆ D`, global $L$-Lipschitz
  and bound $M$ on $D$, $M T^q / \Gamma(q + 1) \le \delta$, $L T^q / \Gamma(q + 1) < 1$) while
  dropping the redundant differentiability assumption on $f$.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2408_08140

/-! ### 1. Caputo–Volterra and Classical Caputo Initial Value Problems -/

section CaputoSolutions

/-- A function $x : \mathbb{R} \to E$ is a Caputo–Volterra solution on $[0, T]$ for order $q$,
vector field $f : E \to E$, and initial value $x_0 \in E$ if $x$ is continuous on $[0, T]$ and
satisfies $x(t) = x_0 + (I_{0^+}^q (f \circ x))(t)$ for all $t \in [0, T]$. -/
def IsCaputoVolterraSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, x t = x₀ + MeasureTheory.riemannLiouvilleIntegral q 0 (fun s ↦ f (x s)) t

/-- Unfolding equivalence for `IsCaputoVolterraSolOn`. -/
@[grind =] theorem isCaputoVolterraSolOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} {f : E → E} {x₀ : E} {T : ℝ} {x : ℝ → E} :
    IsCaputoVolterraSolOn q f x₀ T x ↔
      ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          x t = x₀ + MeasureTheory.riemannLiouvilleIntegral q 0 (fun s ↦ f (x s)) t :=
  Iff.rfl

/-- At $t = 0$, any Caputo–Volterra solution on $[0, T]$ with $0 \le T$ satisfies $x(0) = x_0$. -/
theorem IsCaputoVolterraSolOn.apply_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} {f : E → E} {x₀ : E} {T : ℝ} {x : ℝ → E}
    (hx : IsCaputoVolterraSolOn q f x₀ T x) (hT : 0 ≤ T) : x 0 = x₀ := by
  simpa using hx.2 0 ⟨le_rfl, hT⟩

/-- A function $x : \mathbb{R} \to E$ is a classical Caputo solution on $[0, T]$ for order $q$,
vector field $f : E \to E$, and initial value $x_0 \in E$ if $x$ is continuous on $[0, T]$,
$x(0) = x_0$, $x$ is differentiable on $(0, T]$ with $(1 - q)$-Riemann–Liouville integrable
derivative, and $({}^C D_{0^+}^q x)(t) = f(x(t))$ for all $t \in (0, T]$. -/
def IsCaputoClassicalSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧
    (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ x t) ∧
    (∀ t ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - q) 0 (deriv x) t) ∧
    (∀ t ∈ Set.Ioc 0 T, MeasureTheory.caputoDeriv q 0 x t = f (x t))

/-- Unfolding equivalence for `IsCaputoClassicalSolOn`. -/
@[grind =] theorem isCaputoClassicalSolOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} {f : E → E} {x₀ : E} {T : ℝ} {x : ℝ → E} :
    IsCaputoClassicalSolOn q f x₀ T x ↔
      ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧
        (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ x t) ∧
        (∀ t ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - q) 0 (deriv x) t) ∧
        (∀ t ∈ Set.Ioc 0 T, MeasureTheory.caputoDeriv q 0 x t = f (x t)) :=
  Iff.rfl

/-- Every classical Caputo solution on $[0, T]$ of order $q \in (0, 1)$ in a real Banach space $E$
with continuous forcing $t \mapsto f(x(t))$ on $[0, T]$ is a Caputo–Volterra solution on $[0, T]$.
-/
theorem IsCaputoClassicalSolOn.isCaputoVolterraSolOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ} {f : E → E} {x₀ : E} {T : ℝ} {x : ℝ → E}
    (hq0 : 0 < q) (hq1 : q < 1) (hx : IsCaputoClassicalSolOn q f x₀ T x)
    (hfx : ContinuousOn (fun s ↦ f (x s)) (Set.Icc 0 T)) :
    IsCaputoVolterraSolOn q f x₀ T x := by
  refine ⟨hx.1, fun t ht ↦ ?_⟩
  have hinv :=
    PaperLib.MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc
      hq0 hq1 hx.1 hx.2.2.1 hx.2.2.2.1 t ht
  have hfx_int : MeasureTheory.RiemannLiouvilleIntegrable q 0 (fun s ↦ f (x s)) t :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hq0
      (hfx.mono (Set.Icc_subset_Icc_right ht.2))
  have hcap_int :
      MeasureTheory.RiemannLiouvilleIntegrable q 0 (MeasureTheory.caputoDeriv q 0 x) t :=
    MeasureTheory.riemannLiouvilleIntegrable_iff.mpr
      ((MeasureTheory.riemannLiouvilleIntegrable_iff.mp hfx_int).congr_fun
        (fun s hs ↦ by simp [hx.2.2.2.2 s ⟨hs.1, hs.2.le.trans ht.2⟩]) measurableSet_Ioo)
  have hdiff_zero :
      MeasureTheory.riemannLiouvilleIntegral q 0 (MeasureTheory.caputoDeriv q 0 x) t -
        MeasureTheory.riemannLiouvilleIntegral q 0 (fun s ↦ f (x s)) t = 0 := by
    rw [← MeasureTheory.riemannLiouvilleIntegral_sub hcap_int hfx_int]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral q 0
        (MeasureTheory.caputoDeriv q 0 x - fun s ↦ f (x s)) t =
        MeasureTheory.riemannLiouvilleIntegral q 0 0 t :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by
        simp [hx.2.2.2.2 s ⟨hs.1, hs.2.le.trans ht.2⟩]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_zero]
  have heq : MeasureTheory.riemannLiouvilleIntegral q 0 (MeasureTheory.caputoDeriv q 0 x) t =
      MeasureTheory.riemannLiouvilleIntegral q 0 (fun s ↦ f (x s)) t :=
    sub_eq_zero.mp hdiff_zero
  rw [← heq, hinv, hx.2.1, add_sub_cancel]

end CaputoSolutions

/-! ### 2. Diethelm–Ford Existence and Uniqueness for Nonlinear Caputo–Volterra Systems -/

section DiethelmFord

private lemma continuousOn_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    {D : Set E} {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖) :
    ContinuousOn f D := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun v hv hvu ↦ ?_⟩
  rw [dist_eq_norm] at hvu ⊢
  calc ‖f v - f u‖ ≤ L * ‖v - u‖ := hLip v hv u hu
    _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hvu (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Uniqueness of Caputo–Volterra solutions on $[0, T]$ for Lipschitz vector fields on a set $D$,
proved via the weakly singular fractional Gronwall inequality. -/
theorem eqOn_of_isCaputoVolterraSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q T L : ℝ} {f : E → E} {x₀ : E} {D : Set E} {x y : ℝ → E}
    (hq : 0 < q) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hLip : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hx : IsCaputoVolterraSolOn q f x₀ T x) (hy : IsCaputoVolterraSolOn q f x₀ T y)
    (hxD : ∀ t ∈ Set.Icc 0 T, x t ∈ D) (hyD : ∀ t ∈ Set.Icc 0 T, y t ∈ D) :
    Set.EqOn x y (Set.Icc 0 T) := by
  have hf_cont : ContinuousOn f D := continuousOn_of_lipschitzOn hL hLip
  have hfx_cont : ContinuousOn (fun s ↦ f (x s)) (Set.Icc 0 T) := hf_cont.comp hx.1 hxD
  have hfy_cont : ContinuousOn (fun s ↦ f (y s)) (Set.Icc 0 T) := hf_cont.comp hy.1 hyD
  have hu_cont : ContinuousOn (fun s ↦ ‖x s - y s‖) (Set.Icc 0 T) := (hx.1.sub hy.1).norm
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  intro t ht
  have hgronwall := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable
    (β := q) (b := T) (a := fun _ ↦ (0 : ℝ)) (u := fun s ↦ ‖x s - y s‖)
    (g := fun _ ↦ L / Real.Gamma q) hq
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ norm_nonneg _)
    intervalIntegrable_const
    (hu_cont.intervalIntegrable_of_Icc hT)
    (fun _ _ ↦ div_nonneg hL hG.le)
    monotoneOn_const
    (by simp [hx.apply_zero hT, hy.apply_zero hT])
    (fun r hr ↦ by
      have hr_mem : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2⟩
      have hsub_eq : x r - y r =
          MeasureTheory.riemannLiouvilleIntegral q 0 (fun s ↦ f (x s) - f (y s)) r := by
        rw [hx.2 r hr_mem, hy.2 r hr_mem, add_sub_add_left_eq_sub,
          ← MeasureTheory.riemannLiouvilleIntegral_sub
            (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hq
              (hfx_cont.mono (Set.Icc_subset_Icc_right hr.2)))
            (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hq
              (hfy_cont.mono (Set.Icc_subset_Icc_right hr.2)))]
        rfl
      rw [hsub_eq, MeasureTheory.riemannLiouvilleIntegral_def, zero_add,
        intervalIntegral.integral_of_le hr.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      have hdom : MeasureTheory.IntegrableOn
          (fun s ↦ (L / Real.Gamma q) * ((r - s) ^ (q - 1) * ‖x s - y s‖)) (Set.Ioo 0 r) := by
        have hker : ContinuousOn (fun s ↦ (r - s) ^ (q - 1) * ‖x s - y s‖) (Set.Ioo 0 r) :=
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul (hu_cont.mono
              (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)))
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hu_cont.mono (Set.Icc_subset_Icc_right hr.2))
        have hint_rpow := MeasureTheory.riemannLiouvilleIntegrable_iff.mp
          (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hq (f := fun _ : ℝ ↦ (1 : ℝ))
            continuousOn_const (a := 0) (x := r))
        have hdom₀ : MeasureTheory.IntegrableOn
            (fun s ↦ (L * max C 0) * ((r - s) ^ (q - 1) / Real.Gamma q)) (Set.Ioo 0 r) :=
          MeasureTheory.IntegrableOn.congr_fun (hint_rpow.norm.const_mul (L * max C 0))
            (fun s hs ↦ by
              have hrs : 0 < r - s := sub_pos.mpr hs.2
              rw [smul_eq_mul, mul_one,
                Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hrs.le _) hG.le)])
            measurableSet_Ioo
        refine hdom₀.mono'
          ((hker.aestronglyMeasurable measurableSet_Ioo).const_mul (L / Real.Gamma q)) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
        have hrs : 0 < r - s := sub_pos.mpr hs.2
        have hxs : ‖x s - y s‖ ≤ max C 0 := by
          have hb := hC s (Set.Ioo_subset_Icc_self hs)
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
          exact hb.trans (le_max_left C 0)
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hL hG.le)
          (mul_nonneg (Real.rpow_nonneg hrs.le _) (norm_nonneg _)))]
        calc (L / Real.Gamma q) * ((r - s) ^ (q - 1) * ‖x s - y s‖)
            ≤ (L / Real.Gamma q) * ((r - s) ^ (q - 1) * max C 0) := by gcongr
          _ = (L * max C 0) * ((r - s) ^ (q - 1) / Real.Gamma q) := by ring
      refine (MeasureTheory.norm_integral_le_of_norm_le hdom ?_)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
      have hrs : 0 < r - s := sub_pos.mpr hs.2
      have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hrs.le _) hG.le)]
      calc (r - s) ^ (q - 1) / Real.Gamma q * ‖f (x s) - f (y s)‖
          ≤ (r - s) ^ (q - 1) / Real.Gamma q * (L * ‖x s - y s‖) :=
            mul_le_mul_of_nonneg_left (hLip (x s) (hxD s hs_mem) (y s) (hyD s hs_mem))
              (by positivity)
        _ = (L / Real.Gamma q) * ((r - s) ^ (q - 1) * ‖x s - y s‖) := by ring)
    ht
    (fun _ _ ↦ by simp [intervalIntegrable_const])
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgronwall
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgronwall)

/-- Local existence and uniqueness of Caputo–Volterra solutions on $[0, T]$ in a real Banach space
$E$ (Diethelm–Ford theorem), proved via Banach's contraction mapping theorem on
$\{g \in C([0, T], E) \mid \forall t,\ g(t) \in D\}$. -/
theorem exists_unique_caputoVolterraSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q T δ M L : ℝ} {f : E → E} {x₀ : E} {D : Set E}
    (hq0 : 0 < q) (hq1 : q < 1) (hD : IsClosed D)
    (hball : Metric.closedBall x₀ δ ⊆ D) (hδ : 0 < δ) (hM : 0 < M) (hL : 0 ≤ L)
    (hfM : ∀ u ∈ D, ‖f u‖ ≤ M) (hfLip : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hT : 0 < T) (hM_bd : M * T ^ q / Real.Gamma (q + 1) ≤ δ)
    (hL_lt : L * T ^ q / Real.Gamma (q + 1) < 1) :
    ∃ x : ℝ → E, IsCaputoVolterraSolOn q f x₀ T x ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ D) ∧
      ∀ y : ℝ → E, IsCaputoVolterraSolOn q f x₀ T y → (∀ t ∈ Set.Icc 0 T, y t ∈ D) →
        Set.EqOn y x (Set.Icc 0 T) := by
  have hq_mem : q ∈ Set.Ioo 0 1 := ⟨hq0, hq1⟩
  have hGq1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith [hq_mem.1])
  have hf_cont : ContinuousOn f D := continuousOn_of_lipschitzOn hL hfLip
  let I := Set.Icc (0 : ℝ) T
  let clamp : ℝ → I := fun t ↦
    ⟨max 0 (min T t), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_eq : ∀ {t : ℝ} (ht : t ∈ I), clamp t = ⟨t, ht⟩ := by
    intro t ht
    ext
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let S : Set C(I, E) := {g : C(I, E) | ∀ t : I, g t ∈ D}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ t : I, {g : C(I, E) | g t ∈ D} := by
      ext g; simp [S]
    rw [hS_eq]
    exact isClosed_iInter fun t ↦ hD.preimage (continuous_eval_const t)
  have hC_complete : CompleteSpace C(I, E) := by
    rw [completeSpace_iff_isComplete_range
        (ContinuousMap.isometryEquivBoundedOfCompact I E).isometry.isUniformInducing,
      (ContinuousMap.isometryEquivBoundedOfCompact I E).surjective.range_eq]
    exact isComplete_univ
  have hS_complete : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_nonempty : Nonempty S :=
    ⟨⟨ContinuousMap.const I x₀, fun _ ↦ hball (Metric.mem_closedBall_self hδ.le)⟩⟩
  let extG : C(I, E) → ℝ → E := fun g t ↦ g (clamp t)
  have hextG_cont : ∀ g : S, Continuous (fun s ↦ f (extG g.1 s)) := fun g ↦
    hf_cont.comp_continuous (g.1.continuous.comp hclamp_cont) fun s ↦ g.2 (clamp s)
  let op : S → ℝ → E := fun g t ↦
    x₀ + MeasureTheory.riemannLiouvilleIntegral q 0 (fun s ↦ f (extG g.1 s)) t
  have hop_cont : ∀ g : S, ContinuousOn (op g) I := fun g ↦
    continuousOn_const.add
      (MeasureTheory.continuousOn_riemannLiouvilleIntegral hq_mem.1 hT.le
        (hextG_cont g).continuousOn)
  let Φ₀ : S → C(I, E) := fun g ↦
    ⟨I.domRestrict (op g), continuousOn_iff_continuous_domRestrict.mp (hop_cont g)⟩
  have hΦ₀_mem : ∀ g : S, Φ₀ g ∈ S := by
    intro g t
    have ht0 : 0 ≤ t.1 := t.2.1
    have htT : t.1 ≤ T := t.2.2
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖op g t.1 - x₀‖ ≤ δ
    dsimp only [op]
    rw [add_sub_cancel_left]
    calc ‖MeasureTheory.riemannLiouvilleIntegral q 0 (fun s ↦ f (extG g.1 s)) t.1‖
        ≤ M * (t.1 - 0) ^ q / Real.Gamma (q + 1) :=
          MeasureTheory.norm_riemannLiouvilleIntegral_le hq_mem.1 ht0
            fun s _ ↦ hfM _ (g.2 (clamp s))
      _ ≤ M * T ^ q / Real.Gamma (q + 1) := by
          rw [sub_zero]
          gcongr
      _ ≤ δ := hM_bd
  let Φ : S → S := fun g ↦ ⟨Φ₀ g, hΦ₀_mem g⟩
  let K : ℝ≥0 := ⟨L * T ^ q / Real.Gamma (q + 1), by positivity⟩
  have hcontr : ContractingWith K Φ := by
    refine ⟨hL_lt, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    refine (ContinuousMap.dist_le (mul_nonneg K.2 dist_nonneg)).mpr fun t ↦ ?_
    have ht0 : 0 ≤ t.1 := t.2.1
    have htT : t.1 ≤ T := t.2.2
    rw [dist_eq_norm]
    change ‖op g₁ t.1 - op g₂ t.1‖ ≤ (K : ℝ) * dist g₁.1 g₂.1
    dsimp only [op]
    rw [add_sub_add_left_eq_sub, ← MeasureTheory.riemannLiouvilleIntegral_sub
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hq_mem.1 (hextG_cont g₁).continuousOn)
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hq_mem.1 (hextG_cont g₂).continuousOn)]
    calc ‖MeasureTheory.riemannLiouvilleIntegral q 0
            (fun s ↦ f (extG g₁.1 s) - f (extG g₂.1 s)) t.1‖
        ≤ (L * dist g₁.1 g₂.1) * (t.1 - 0) ^ q / Real.Gamma (q + 1) := by
          refine MeasureTheory.norm_riemannLiouvilleIntegral_le hq_mem.1 ht0 fun s _ ↦ ?_
          calc ‖f (extG g₁.1 s) - f (extG g₂.1 s)‖
              ≤ L * ‖extG g₁.1 s - extG g₂.1 s‖ := hfLip _ (g₁.2 (clamp s)) _ (g₂.2 (clamp s))
            _ = L * dist (g₁.1 (clamp s)) (g₂.1 (clamp s)) := by rw [dist_eq_norm]
            _ ≤ L * dist g₁.1 g₂.1 :=
                mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (clamp s)) hL
      _ ≤ (L * dist g₁.1 g₂.1) * T ^ q / Real.Gamma (q + 1) := by
          rw [sub_zero]
          gcongr
      _ = (K : ℝ) * dist g₁.1 g₂.1 := by
          change (L * dist g₁.1 g₂.1) * T ^ q / Real.Gamma (q + 1) =
            (L * T ^ q / Real.Gamma (q + 1)) * dist g₁.1 g₂.1
          ring
  let gStar : S := hcontr.fixedPoint Φ
  have hfix : Φ gStar = gStar := hcontr.fixedPoint_isFixedPt
  let x : ℝ → E := extG gStar.1
  have hx_sol : IsCaputoVolterraSolOn q f x₀ T x := by
    refine ⟨(gStar.1.continuous.comp hclamp_cont).continuousOn, fun t ht ↦ ?_⟩
    have hpt : (Φ gStar).1 ⟨t, ht⟩ = gStar.1 ⟨t, ht⟩ := congrFun (congrArg DFunLike.coe
      (congrArg Subtype.val hfix)) ⟨t, ht⟩
    have hxt : x t = gStar.1 ⟨t, ht⟩ := by dsimp only [x, extG]; rw [hclamp_eq ht]
    rw [hxt, ← hpt]
    rfl
  refine ⟨x, hx_sol, fun t ht ↦ gStar.2 (clamp t), fun y hy hyD ↦ ?_⟩
  exact eqOn_of_isCaputoVolterraSolOn hq_mem.1 hT.le hL hfLip hy hx_sol hyD
    (fun t _ ↦ gStar.2 (clamp t))

/-- **Finite-dimensional Volterra-to-classical Caputo upgrade**: on a finite-dimensional real
normed space $E$, every Caputo–Volterra solution `x` on $[0, T]$ ($T > 0$, $0 < q < 1$) taking
values in a set $D$ on which $f$ is Lipschitz admits a trajectory `x'` agreeing with `x` on
$[0, T]$ that is a classical differentiable Caputo solution (`IsCaputoClassicalSolOn`) on
$(0, T]$. -/
theorem IsCaputoVolterraSolOn.exists_eqOn_isCaputoClassicalSolOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {q T L : ℝ} {f : E → E} {x₀ : E} {D : Set E} {x : ℝ → E}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    (hLip : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hx : IsCaputoVolterraSolOn q f x₀ T x) (hxD : ∀ t ∈ Set.Icc 0 T, x t ∈ D) :
    ∃ x' : ℝ → E, Set.EqOn x' x (Set.Icc 0 T) ∧ IsCaputoClassicalSolOn q f x₀ T x' := by
  have hx0 : x 0 = x₀ := hx.apply_zero hT.le
  have hx_vol : ODE.IsVolterraCaputoSolutionOn q 0 (Set.Icc 0 T) D f x₀ x :=
    ⟨hx.1, hx0, fun t ht ↦ hxD t ht, fun t ht _ ↦ hx.2 t ht⟩
  have hLipOn : LipschitzOnWith (Real.toNNReal L) f D :=
    LipschitzOnWith.of_dist_le' fun u hu v hv ↦ by simpa only [dist_eq_norm] using hLip u hu v hv
  have hf_lip : LocallyLipschitzOn D f :=
    fun _ _ ↦ ⟨Real.toNNReal L, D, self_mem_nhdsWithin, hLipOn⟩
  have hx_cap : ODE.IsCaputoSolutionOn q 0 (Set.Icc 0 T) D f x₀ x :=
    (hx_vol.exists_norm_deriv_le_and_isCaputoSolutionOn_Icc hq0 hq1 hT hf_lip).2.2
  have hx_c1 : ContDiffOn ℝ 1 x (Set.Ioc 0 T) :=
    (hx_vol.contDiffOn_Ioc_and_norm_deriv_le hq0 hq1 hT hf_lip).1
  let v : E := derivWithin x (Set.Ioc 0 T) T
  have hv_ioc : HasDerivWithinAt x v (Set.Ioc 0 T) T :=
    (hx_c1.differentiableOn one_ne_zero T ⟨hT, le_rfl⟩).hasDerivWithinAt
  have hv_iic : HasDerivWithinAt x v (Set.Iic T) T :=
    hv_ioc.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hT, fun _ hy ↦ ⟨hy.1, hy.2⟩⟩)
  let x' : ℝ → E := fun t ↦ if t ≤ T then x t else x T + (t - T) • v
  have hx'_eq : Set.EqOn x' x (Set.Icc 0 T) := fun t ht ↦ by simp [x', ht.2]
  have hx'_iic : Set.EqOn x' x (Set.Iic T) := fun t ht ↦ by simp [x', show t ≤ T from ht]
  have hx'_ici : Set.EqOn x' (fun t ↦ x T + (t - T) • v) (Set.Ici T) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [x']
    · simp [x', not_le.mpr hlt]
  have hx'_iio : Set.EqOn x' x (Set.Iio T) := fun t ht ↦ by
    simp [x', le_of_lt ht]
  have hx'_diff : ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ x' t := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | htT
    · have hdx : DifferentiableAt ℝ x t :=
        (hx_c1.differentiableOn one_ne_zero t ht).differentiableAt (Ioc_mem_nhds ht.1 hlt)
      exact hdx.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ hx'_iio hs)
    · rw [htT]
      have hleft : HasDerivWithinAt x' v (Set.Iic T) T :=
        hv_iic.congr (fun s hs ↦ hx'_iic hs) (hx'_iic le_rfl)
      have hright_lin : HasDerivAt (fun t : ℝ ↦ x T + (t - T) • v) v T := by
        simpa using (((hasDerivAt_id T).sub_const T).smul_const v).const_add (x T)
      have hright : HasDerivWithinAt x' v (Set.Ici T) T :=
        hright_lin.hasDerivWithinAt.congr (fun s hs ↦ hx'_ici hs) (hx'_ici le_rfl)
      have huniv : HasDerivWithinAt x' v Set.univ T := by
        simpa [Set.Iic_union_Ici] using hleft.union hright
      exact (hasDerivWithinAt_univ.mp huniv).differentiableAt
  have hderiv_eqOn : ∀ t ∈ Set.Ioc 0 T, Set.EqOn (deriv x') (deriv x) (Set.Ioo 0 t) := by
    intro t ht s hs
    have hsT : s < T := hs.2.trans_le ht.2
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Iio_mem_nhds hsT) fun u hu ↦ hx'_iio hu)
  refine ⟨x', hx'_eq, hx.1.congr hx'_eq, by simpa [hx'_eq ⟨le_rfl, hT.le⟩] using hx0,
    hx'_diff, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrl := hx_cap.rlIntegrable_deriv t ⟨ht.1.le, ht.2⟩ ht.1
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl ⊢
    exact hrl.congr_fun (fun s hs ↦ by simp [hderiv_eqOn t ht hs]) measurableSet_Ioo
  · have hcap_eq : MeasureTheory.caputoDeriv q 0 x' t = MeasureTheory.caputoDeriv q 0 x t := by
      rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
      exact MeasureTheory.riemannLiouvilleIntegral_congr (hderiv_eqOn t ht)
    rw [hcap_eq, hx_cap.caputoDeriv_eq t ⟨ht.1.le, ht.2⟩ ht.1, hx'_eq ⟨ht.1.le, ht.2⟩]

/-- **Theorem 1 (Diethelm–Ford classical Caputo existence and uniqueness on $\mathbb{R}^n$)**:
on any finite-dimensional real normed space $E$, if $f$ is bounded by $M > 0$ and $L$-Lipschitz on
a closed set $D$ containing $\overline{B}(x_0, \delta)$ with
$M T^q / \Gamma(q + 1) \le \delta$ and $L T^q / \Gamma(q + 1) < 1$, then there exists a unique
classical differentiable Caputo solution `x` (`IsCaputoClassicalSolOn`) on $[0, T]$ remaining
in $D$ (and it is also the unique Caputo–Volterra solution in $D$ on $[0, T]$). -/
theorem exists_unique_caputoClassicalSolOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q T δ M L : ℝ} {f : E → E} {x₀ : E}
    {D : Set E} (hq0 : 0 < q) (hq1 : q < 1) (hD : IsClosed D)
    (hball : Metric.closedBall x₀ δ ⊆ D) (hδ : 0 < δ) (hM : 0 < M) (hL : 0 ≤ L)
    (hfM : ∀ u ∈ D, ‖f u‖ ≤ M) (hfLip : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hT : 0 < T) (hM_bd : M * T ^ q / Real.Gamma (q + 1) ≤ δ)
    (hL_lt : L * T ^ q / Real.Gamma (q + 1) < 1) :
    ∃ x : ℝ → E, IsCaputoClassicalSolOn q f x₀ T x ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ D) ∧
      (∀ y : ℝ → E, IsCaputoClassicalSolOn q f x₀ T y →
        (∀ t ∈ Set.Icc 0 T, y t ∈ D) → Set.EqOn y x (Set.Icc 0 T)) ∧
      (∀ y : ℝ → E, IsCaputoVolterraSolOn q f x₀ T y →
        (∀ t ∈ Set.Icc 0 T, y t ∈ D) → Set.EqOn y x (Set.Icc 0 T)) := by
  obtain ⟨x₀Sol, hx₀_vol, hx₀_D, hx₀_uniq⟩ := exists_unique_caputoVolterraSolOn hq0 hq1 hD hball
    hδ hM hL hfM hfLip hT hM_bd hL_lt
  obtain ⟨x, hx_eq, hx_class⟩ :=
    hx₀_vol.exists_eqOn_isCaputoClassicalSolOn hq0 hq1 hT hfLip hx₀_D
  have hf_cont : ContinuousOn f D := continuousOn_of_lipschitzOn hL hfLip
  have hx_D : ∀ t ∈ Set.Icc 0 T, x t ∈ D := fun t ht ↦ by
    rw [hx_eq ht]; exact hx₀_D t ht
  have huniq_vol : ∀ y : ℝ → E, IsCaputoVolterraSolOn q f x₀ T y →
      (∀ t ∈ Set.Icc 0 T, y t ∈ D) → Set.EqOn y x (Set.Icc 0 T) := fun y hy hyD t ht ↦ by
    rw [hx_eq ht]; exact hx₀_uniq y hy hyD ht
  refine ⟨x, hx_class, hx_D, fun y hy hyD ↦ ?_, huniq_vol⟩
  exact huniq_vol y (hy.isCaputoVolterraSolOn hq0 hq1 (hf_cont.comp hy.1 hyD)) hyD

/-- Counterexample showing that Theorem 1 in `arXiv:2408.08140v1` fails without a small-time
trapping constraint keeping trajectories inside $D$: for $f \equiv 1$, $D = [-1, 1]$, $x_0 = 0$,
$q = 1/2$, and $T = 4$, $f$ is smooth, bounded, and globally Lipschitz on $D$, yet no classical
Caputo or Caputo–Volterra solution on $[0, 4]$ remains in $D$. -/
theorem theorem1_counterexample_without_trapping :
    let f : ℝ → ℝ := fun _ ↦ 1
    let D : Set ℝ := Set.Icc (-1) 1
    IsClosed D ∧ Metric.closedBall (0 : ℝ) 1 ⊆ D ∧
      Differentiable ℝ f ∧ (∀ u ∈ D, ‖f u‖ ≤ 1) ∧
      (∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ 0 * ‖u - v‖) ∧
      (¬ ∃ x : ℝ → ℝ, IsCaputoVolterraSolOn (1 / 2) f 0 4 x ∧
        ∀ t ∈ Set.Icc 0 4, x t ∈ D) ∧
      (¬ ∃ x : ℝ → ℝ, IsCaputoClassicalSolOn (1 / 2) f 0 4 x ∧
        ∀ t ∈ Set.Icc 0 4, x t ∈ D) := by
  intro f D
  have hno_vol : ¬ ∃ x : ℝ → ℝ, IsCaputoVolterraSolOn (1 / 2) f 0 4 x ∧
      ∀ t ∈ Set.Icc 0 4, x t ∈ D := by
    rintro ⟨x, hx, hxD⟩
    have hx4 : x 4 = 0 + MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 f 4 :=
      hx.2 4 ⟨by norm_num, le_rfl⟩
    rw [zero_add, MeasureTheory.riemannLiouvilleIntegral_const (by norm_num) (by norm_num)] at hx4
    have hsqrt4 : (4 - 0 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [sub_zero, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hG : Real.Gamma ((1 / 2 : ℝ) + 1) = Real.sqrt Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hpi : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    have hx4_gt : 1 < x 4 := by
      rw [hx4, smul_eq_mul, mul_one, hsqrt4, hG, div_div_eq_mul_div,
        one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)]
      linarith
    exact absurd (hxD 4 ⟨by norm_num, le_rfl⟩).2 (not_le_of_gt hx4_gt)
  refine ⟨isClosed_Icc, fun u hu ↦ ?_, differentiable_const 1, fun _ _ ↦ by simp [f],
    fun _ _ _ _ ↦ by simp [f], hno_vol, ?_⟩
  · simpa [D, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] using hu
  · rintro ⟨x, hx, hxD⟩
    exact hno_vol ⟨x,
      hx.isCaputoVolterraSolOn (by norm_num) (by norm_num) continuous_const.continuousOn, hxD⟩

end DiethelmFord

/-! ### 3. Equilibrium States, Jacobian Matrix, and Matignon's Stability Criterion -/

section Stability

/-- A point $x_e \in E$ is an equilibrium point of $f : E \to E$ if $f(x_e) = 0$. -/
def IsEquilibriumPoint {E : Type*} [Zero E] (f : E → E) (xₑ : E) : Prop :=
  f xₑ = 0

/-- Unfolding equivalence for `IsEquilibriumPoint`. -/
@[simp, grind =] theorem isEquilibriumPoint_iff {E : Type*} [Zero E] {f : E → E} {xₑ : E} :
    IsEquilibriumPoint f xₑ ↔ f xₑ = 0 := Iff.rfl

/-- If $x_e$ is an equilibrium point of $f$, then the constant trajectory $t \mapsto x_e$
satisfies $({}^C D_{0^+}^q (t \mapsto x_e))(t) = f(x_e)$ for all $q, t \in \mathbb{R}$. -/
theorem caputoDeriv_const_of_isEquilibriumPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {xₑ : E} (hxₑ : IsEquilibriumPoint f xₑ) (q t : ℝ) :
    MeasureTheory.caputoDeriv q 0 (fun _ : ℝ ↦ xₑ) t = f xₑ := by
  rw [MeasureTheory.caputoDeriv_const, hxₑ]

/-- Jacobian matrix $J(x) = (\partial f_i / \partial x^j)_{i, j}$ of a map
$f : (\mathrm{Fin}\,n \to \mathbb{R}) \to (\mathrm{Fin}\,n \to \mathbb{R})$ at $x$. -/
@[expose] noncomputable def jacobianMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ f x (Pi.single j 1) i

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =] theorem jacobianMatrix_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i j : Fin n) :
    jacobianMatrix f x i j = fderiv ℝ f x (Pi.single j 1) i := rfl

/-- Matignon asymptotic stability criterion for a real $n \times n$ matrix $M$ at fractional
order $q$: every root $\mu \in \mathbb{C}$ of the characteristic polynomial of $M$ satisfies
$|\arg(\mu)| > q\pi / 2$. -/
def IsMatignonAsymptoticallyStable {n : ℕ} (q : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → q * Real.pi / 2 < |Complex.arg μ|

/-- Unfolding equivalence for `IsMatignonAsymptoticallyStable`. -/
@[grind =] theorem isMatignonAsymptoticallyStable_iff {n : ℕ} {q : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    IsMatignonAsymptoticallyStable q M ↔
      ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → q * Real.pi / 2 < |Complex.arg μ| :=
  Iff.rfl

/-- Matignon local stability criterion for a real $n \times n$ matrix $M$ at fractional order $q$:
every root $\mu \in \mathbb{C}$ of the characteristic polynomial of $M$ satisfies either
$|\arg(\mu)| > q\pi / 2$, or $|\arg(\mu)| = q\pi / 2$ with geometric multiplicity one. -/
def IsMatignonLocallyStable {n : ℕ} (q : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 →
    q * Real.pi / 2 < |Complex.arg μ| ∨
      (|Complex.arg μ| = q * Real.pi / 2 ∧
        Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ) = 1)

/-- Unfolding equivalence for `IsMatignonLocallyStable`. -/
@[grind =] theorem isMatignonLocallyStable_iff {n : ℕ} {q : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    IsMatignonLocallyStable q M ↔
      ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 →
        q * Real.pi / 2 < |Complex.arg μ| ∨
          (|Complex.arg μ| = q * Real.pi / 2 ∧
            Module.finrank ℂ
              (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ) = 1) :=
  Iff.rfl

/-- Instability in the sense of Matignon's criterion: failure of `IsMatignonLocallyStable`. -/
def IsMatignonUnstable {n : ℕ} (q : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ¬ IsMatignonLocallyStable q M

/-- Unfolding equivalence for `IsMatignonUnstable`. -/
@[simp, grind =] theorem isMatignonUnstable_iff {n : ℕ} {q : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    IsMatignonUnstable q M ↔ ¬ IsMatignonLocallyStable q M :=
  Iff.rfl

/-- Every Matignon asymptotically stable matrix is Matignon locally stable. -/
theorem IsMatignonAsymptoticallyStable.isMatignonLocallyStable {n : ℕ} {q : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsMatignonAsymptoticallyStable q M) :
    IsMatignonLocallyStable q M :=
  fun μ hμ ↦ Or.inl (hM μ hμ)

/-- If the characteristic polynomial of $M$ admits a complex root $\mu$ with
$|\arg(\mu)| < q\pi / 2$, then $M$ is Matignon unstable at order $q$. -/
theorem isMatignonUnstable_of_abs_arg_lt {n : ℕ} {q : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∃ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 ∧ |Complex.arg μ| < q * Real.pi / 2) :
    IsMatignonUnstable q M := by
  intro hstable
  obtain ⟨μ, hμ, hlt⟩ := h
  rcases hstable μ hμ with hgt | ⟨heq, _⟩ <;> linarith

/-- If $q > 0$ and the characteristic polynomial of $M$ has a nonnegative real root $r \ge 0$,
then $M$ is Matignon unstable at order $q$. -/
theorem isMatignonUnstable_of_nonneg_real_root {n : ℕ} {q r : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (hroot : Polynomial.aeval (r : ℂ) M.charpoly = 0) :
    IsMatignonUnstable q M := by
  refine isMatignonUnstable_of_abs_arg_lt ⟨(r : ℂ), hroot, ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hr, abs_zero]
  exact div_pos (mul_pos hq Real.pi_pos) two_pos

/-- If $q < 1$ and every complex root of the characteristic polynomial of $M$ is a strictly
negative real number, then $M$ is Matignon asymptotically stable at order $q$. -/
theorem isMatignonAsymptoticallyStable_of_neg_real_roots {n : ℕ} {q : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hq : q < 1)
    (hroots : ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → ∃ r : ℝ, r < 0 ∧ μ = (r : ℂ)) :
    IsMatignonAsymptoticallyStable q M := by
  intro μ hμ
  obtain ⟨r, hr, rfl⟩ := hroots μ hμ
  rw [Complex.arg_ofReal_of_neg hr, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

private lemma fderiv_eq_mulVecLin_jacobianMatrix {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    fderiv ℝ f x = LinearMap.toContinuousLinearMap (jacobianMatrix f x).mulVecLin := by
  ext v i
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [ContinuousLinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    jacobianMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasFDerivAt_conj_euclidean {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {xₑ : Fin n → ℝ} (hf : DifferentiableAt ℝ f xₑ) :
    let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
    HasFDerivAt (fun z ↦ e (f (e.symm z)))
      (jacobianMatrix f xₑ).toEuclideanLin.toContinuousLinearMap (e xₑ) := by
  intro e
  have hf' : HasFDerivAt f (fderiv ℝ f xₑ) (e.symm (e xₑ)) := by
    simpa [e.symm_apply_apply] using hf.hasFDerivAt
  have hcomp := (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp (e xₑ)
    (hf'.comp (e xₑ) (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).hasFDerivAt)
  have hlin :
      (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((fderiv ℝ f xₑ).comp
          (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))) =
      (jacobianMatrix f xₑ).toEuclideanLin.toContinuousLinearMap := by
    rw [fderiv_eq_mulVecLin_jacobianMatrix]
    ext v i
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rfl
  rw [hlin] at hcomp
  exact hcomp

/-- **Proposition 1(i) (nonlinear Matignon asymptotic stability)**: for an equilibrium point
$x_e \in \mathbb{R}^n$ of a vector field $f$ that is continuous on an open ball around $x_e$ and
differentiable at $x_e$, if the Jacobian matrix $J(x_e)$ satisfies Matignon's spectral condition
`IsMatignonAsymptoticallyStable q (jacobianMatrix f xₑ)` for $q \in (0, 1)$, then $x_e$ is
trajectory-level locally asymptotically stable (`ODE.IsCaputoLocallyAsymptoticallyStable`). -/
theorem isCaputoLocallyAsymptoticallyStable_of_isMatignonAsymptoticallyStable
    {n : ℕ} {q r : ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {xₑ : Fin n → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (hxₑ : IsEquilibriumPoint f xₑ)
    (hf_cont : ContinuousOn f (Metric.ball xₑ r))
    (hf_diff : DifferentiableAt ℝ f xₑ)
    (hmat : IsMatignonAsymptoticallyStable q (jacobianMatrix f xₑ)) :
    ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  rw [← ODE.isCaputoLocallyAsymptoticallyStable_conj_iff e]
  let C_e : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖ + 1
  have hCe : 0 < C_e := by positivity
  let r' : ℝ := r / C_e
  have hr' : 0 < r' := div_pos hr hCe
  have hf_conj_cont :
      ContinuousOn (fun z ↦ e (f (e.symm z))) (Metric.ball (e xₑ) r') := by
    refine e.continuous.comp_continuousOn (hf_cont.comp e.symm.continuous.continuousOn ?_)
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    calc ‖e.symm z - xₑ‖
        = ‖e.symm (z - e xₑ)‖ := by rw [map_sub, e.symm_apply_apply]
      _ ≤ ‖(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖ * ‖z - e xₑ‖ :=
          (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).le_opNorm _
      _ ≤ C_e * ‖z - e xₑ‖ := mul_le_mul_of_nonneg_right (by dsimp [C_e]; linarith)
          (norm_nonneg _)
      _ < C_e * r' := mul_lt_mul_of_pos_left hz hCe
      _ = r := mul_div_cancel₀ r hCe.ne'
  have hM : (jacobianMatrix f xₑ).IsMatignonStable q := by
    rw [Matrix.isMatignonStable_iff]
    intro z hz
    rw [mul_comm]
    exact hmat z hz
  have hxₑ_conj : e (f (e.symm (e xₑ))) = 0 := by
    rw [e.symm_apply_apply, hxₑ, map_zero]
  exact ODE.isCaputoLocallyAsymptoticallyStable_of_isMatignonStable
    hq0 hq1 hr' hM hf_conj_cont hxₑ_conj (hasFDerivAt_conj_euclidean hf_diff)

/-- **Nonlinear Matignon linearization instability**: for $q \in (0, 1)$ and a $C^2$ vector field
$f$ near an equilibrium $x_e \in \mathbb{R}^n$, if the Jacobian matrix $J(x_e)$ admits a nonzero
eigenvalue $\mu \ne 0$ in the unstable sector $|\arg(\mu)| < q\pi / 2$, then $x_e$ is not
Lyapunov stable (`¬ ODE.IsCaputoLyapunovStable q f xₑ`). -/
theorem not_isCaputoLyapunovStable_of_eigval_sector
    {n : ℕ} {q : ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {xₑ : Fin n → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hxₑ : IsEquilibriumPoint f xₑ)
    (hf_c2 : ContDiffAt ℝ 2 f xₑ)
    (heig : ∃ μ : ℂ, Polynomial.aeval μ (jacobianMatrix f xₑ).charpoly = 0 ∧
      μ ≠ 0 ∧ |Complex.arg μ| < q * Real.pi / 2) :
    ¬ ODE.IsCaputoLyapunovStable q f xₑ := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  rw [← ODE.isCaputoLyapunovStable_conj_iff e]
  have hf_diff : DifferentiableAt ℝ f xₑ := hf_c2.differentiableAt (by decide)
  have hf_conj_c2 : ContDiffAt ℝ 2 (fun z ↦ e (f (e.symm z))) (e xₑ) := by
    have he1 : ContDiffAt ℝ 2 (e : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) (f (e.symm (e xₑ))) :=
      e.toContinuousLinearMap.contDiff.contDiffAt
    have he2 : ContDiffAt ℝ 2 (e.symm : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) (e xₑ) :=
      e.symm.toContinuousLinearMap.contDiff.contDiffAt
    have hf' : ContDiffAt ℝ 2 f (e.symm (e xₑ)) := by simpa [e.symm_apply_apply] using hf_c2
    exact he1.comp (e xₑ) (hf'.comp (e xₑ) he2)
  have hxₑ_conj : e (f (e.symm (e xₑ))) = 0 := by
    rw [e.symm_apply_apply, hxₑ, map_zero]
  obtain ⟨μ, hμ, hμ_ne, harg⟩ := heig
  exact ODE.not_isCaputoLyapunovStable_of_contDiffAt hq0 hq1 hxₑ_conj hf_conj_c2
    (hasFDerivAt_conj_euclidean hf_diff) ⟨μ, hμ, hμ_ne, by simpa [mul_comm Real.pi q] using harg⟩

/-- Under the hypotheses of `not_isCaputoLyapunovStable_of_eigval_sector`, the equilibrium $x_e$
is also not locally asymptotically stable (`¬ ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ`). -/
theorem not_isCaputoLocallyAsymptoticallyStable_of_eigval_sector
    {n : ℕ} {q : ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {xₑ : Fin n → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hxₑ : IsEquilibriumPoint f xₑ)
    (hf_c2 : ContDiffAt ℝ 2 f xₑ)
    (heig : ∃ μ : ℂ, Polynomial.aeval μ (jacobianMatrix f xₑ).charpoly = 0 ∧
      μ ≠ 0 ∧ |Complex.arg μ| < q * Real.pi / 2) :
    ¬ ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ := fun h ↦
  not_isCaputoLyapunovStable_of_eigval_sector hq0 hq1 hxₑ hf_c2 heig h.isCaputoLyapunovStable

/-- **Lemma 1(i) (nonlinear instability for a strictly positive real eigenvalue)**: for
$q \in (0, 1)$ and a $C^2$ vector field $f$ near an equilibrium $x_e \in \mathbb{R}^n$, if the
Jacobian matrix $J(x_e)$ has a strictly positive real eigenvalue $r > 0$, then $x_e$ is not
Lyapunov stable (`¬ ODE.IsCaputoLyapunovStable q f xₑ`). -/
theorem not_isCaputoLyapunovStable_of_pos_root
    {n : ℕ} {q r : ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {xₑ : Fin n → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (hxₑ : IsEquilibriumPoint f xₑ)
    (hf_c2 : ContDiffAt ℝ 2 f xₑ)
    (hroot : Polynomial.aeval (r : ℂ) (jacobianMatrix f xₑ).charpoly = 0) :
    ¬ ODE.IsCaputoLyapunovStable q f xₑ := by
  refine not_isCaputoLyapunovStable_of_eigval_sector hq0 hq1 hxₑ hf_c2
    ⟨(r : ℂ), hroot, Complex.ofReal_ne_zero.mpr hr.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero]
  exact div_pos (mul_pos hq0 Real.pi_pos) two_pos

end Stability

end Papers.arxiv_2408_08140
