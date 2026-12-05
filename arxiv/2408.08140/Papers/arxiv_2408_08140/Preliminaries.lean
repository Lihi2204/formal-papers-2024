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

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Solution
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Preliminaries on Fractional Differential Systems

Formalizes Section 2 ("Preliminaries on fractional differential systems", lines 62–158 of
`Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`) for Mihai
Ivan, *"Dynamical behaviors of the special fractional-order Chen-Lee system"*, `arXiv:2408.08140`:

1. **Riemann–Liouville and Caputo operators**: reuses `MeasureTheory.riemannLiouvilleIntegral`,
   `MeasureTheory.caputoDeriv`, and `MeasureTheory.caputoDerivOrder`, defines Caputo–Volterra
   (`IsCaputoVolterraSolOn`) and classical Caputo (`IsCaputoClassicalSolOn`) solutions on $[0, T]$,
   and proves the classical-to-Volterra bridge `IsCaputoClassicalSolOn.isCaputoVolterraSolOn`.
2. **Diethelm–Ford existence and uniqueness**: establishes uniqueness on $[0, T]$ via the weakly
   singular fractional Gronwall inequality (`eqOn_of_isCaputoVolterraSolOn`) and local existence and
   uniqueness via Banach's contraction mapping theorem (`exists_unique_caputoVolterraSolOn`).
3. **Equilibrium points, Jacobian, Matignon's test, and spectral criteria**: defines equilibrium
   points (`IsEquilibriumPoint`), the Jacobian matrix (`jacobianMatrix`), Matignon asymptotic and
   local stability (`IsMatignonAsymptoticallyStable`, `IsMatignonLocallyStable`,
   `IsMatignonUnstable`), and proves the instability and asymptotic stability criteria for real
   eigenvalues (`isMatignonUnstable_of_nonneg_real_root`,
   `isMatignonAsymptoticallyStable_of_neg_real_roots`).

## Main declarations

- `Papers.arxiv_2408_08140.IsCaputoVolterraSolOn`,
  `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn`,
  `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn.isCaputoVolterraSolOn`: integral and
  differential formulations of the Caputo initial value problem on $[0, T]$.
- `Papers.arxiv_2408_08140.eqOn_of_isCaputoVolterraSolOn`,
  `Papers.arxiv_2408_08140.exists_unique_caputoVolterraSolOn`: uniqueness and local existence for
  nonlinear Caputo–Volterra systems on real Banach spaces.
- `Papers.arxiv_2408_08140.IsEquilibriumPoint`,
  `Papers.arxiv_2408_08140.caputoDeriv_const_of_isEquilibriumPoint`,
  `Papers.arxiv_2408_08140.jacobianMatrix`: equilibrium states and linearization.
- `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable`,
  `Papers.arxiv_2408_08140.IsMatignonLocallyStable`,
  `Papers.arxiv_2408_08140.IsMatignonUnstable`,
  `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable.isMatignonLocallyStable`,
  `Papers.arxiv_2408_08140.isMatignonUnstable_of_abs_arg_lt`,
  `Papers.arxiv_2408_08140.isMatignonUnstable_of_nonneg_real_root`,
  `Papers.arxiv_2408_08140.isMatignonAsymptoticallyStable_of_neg_real_roots`: Matignon's spectral
  stability criterion and real-eigenvalue stability/instability tests.

## Source correspondence

* `Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`
  (Section 2):
  - Equations `(1)`–`(4)` and Definition 1: `MeasureTheory.riemannLiouvilleIntegral`,
    `MeasureTheory.caputoDeriv`, `MeasureTheory.caputoDerivOrder`.
  - Equations `(5)`–`(8)`: `Papers.arxiv_2408_08140.IsCaputoVolterraSolOn`,
    `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn`,
    `Papers.arxiv_2408_08140.IsCaputoClassicalSolOn.isCaputoVolterraSolOn`.
  - Theorem 1: `Papers.arxiv_2408_08140.eqOn_of_isCaputoVolterraSolOn`,
    `Papers.arxiv_2408_08140.exists_unique_caputoVolterraSolOn`.
  - Equation `(9)`: `Papers.arxiv_2408_08140.IsEquilibriumPoint`,
    `Papers.arxiv_2408_08140.caputoDeriv_const_of_isEquilibriumPoint`,
    `Papers.arxiv_2408_08140.jacobianMatrix`.
  - Proposition 1 (Matignon's test) and Equation `(10)`:
    `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable`,
    `Papers.arxiv_2408_08140.IsMatignonLocallyStable`,
    `Papers.arxiv_2408_08140.IsMatignonUnstable`,
    `Papers.arxiv_2408_08140.IsMatignonAsymptoticallyStable.isMatignonLocallyStable`,
    `Papers.arxiv_2408_08140.isMatignonUnstable_of_abs_arg_lt`.
  - Lemma 1(i)–(ii): `Papers.arxiv_2408_08140.isMatignonUnstable_of_nonneg_real_root`,
    `Papers.arxiv_2408_08140.isMatignonAsymptoticallyStable_of_neg_real_roots`.

## Formalization Notes

None.
-/

@[expose] public section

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
@[simp, grind =] theorem isCaputoVolterraSolOn_iff {E : Type*} [NormedAddCommGroup E]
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
@[simp, grind =] theorem isCaputoClassicalSolOn_iff {E : Type*} [NormedAddCommGroup E]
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
noncomputable def jacobianMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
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
@[simp, grind =] theorem isMatignonAsymptoticallyStable_iff {n : ℕ} {q : ℝ}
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
@[simp, grind =] theorem isMatignonLocallyStable_iff {n : ℕ} {q : ℝ}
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

end Stability

end Papers.arxiv_2408_08140
