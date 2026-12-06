module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazbek Narbek, Samat A. Kassabek, Targyn
   Nauryz, "A collocation heat polynomials method for one-dimensional inverse Stefan problems",
   arXiv:2410.19397v1, https://arxiv.org/abs/2410.19397v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19397.BenchmarkExamples
public import Papers.arxiv_2410_19397.CollocationMethod
public import PaperLib.Analysis.PDE.HeatPolynomial.StripConvergence

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Convergence of the Collocation Heat Polynomials Method (Theorem 4.1)

Formalization of Theorem 4.1 of Orazbek Narbek, Samat A. Kassabek, and Targyn Nauryz,
*A collocation heat polynomials method for one-dimensional inverse Stefan problems*
(`arXiv:2410.19397v1`), proving convergence of the CHPM coefficients, uniform and $L^2$ convergence
of all spatial derivatives $\partial_x^k u_N \to \partial_x^k u$ on the moving Stefan domain, and
convergence of the reconstructed boundary heat flux $P_N(t) \to P(t)$.

## Main declarations

- `Papers.arxiv_2410_19397.stefanTraceOp` and
  `Papers.arxiv_2410_19397.stefanTraceTarget`: the lateral-and-initial trace operator
  $S u = (u(s(\cdot), \cdot),\, \partial_x u(s(\cdot), \cdot),\, u(\cdot, 0))$ and target data
  $r = (u^*, -\frac{L\gamma}{\lambda} s'(\cdot), f(\cdot))$ from Theorem 4.1.
- `Papers.arxiv_2410_19397.stefanTraceL2ResidualSq` and
  `Papers.arxiv_2410_19397.stefanTraceL2Norm`: product $L^2$ trace norm $\|S u_N - r\|$.
- `Papers.arxiv_2410_19397.theorem_4_1_convergence` and
  `Papers.arxiv_2410_19397.theorem_4_1_unit_params`: main convergence theorem proving:
  1. exact heat-polynomial series representation $u(x, t) = \sum_{n=0}^\infty b_n v_n(x, t; a)$
     on $\overline{D}$,
  2. coefficient convergence $\lim_{N \to \infty} a_n^{(N)} = b_n$ for every $n \in \mathbb{N}$,
  3. uniform convergence on $\overline{D}$ and $L^2(D)$ convergence of
     $\partial_x^k u_N \to \partial_x^k u$ for every $k \in \mathbb{N}$, and
  4. uniform and $L^2([0, T])$ convergence of the reconstructed boundary heat flux
     $P_N(t) = -\lambda \partial_x u_N(0, t) \to P(t) = -\lambda \partial_x u(0, t)$.
- `Papers.arxiv_2410_19397.theorem_4_1_example1_nonvacuous`: concrete instantiation of
  Theorem 4.1 on Example 4.1, confirming that all hypotheses are jointly satisfied on a
  non-degenerate inverse one-phase Stefan problem.

## Source correspondence

* `Solution_of_the_inverse_Stefan_problems_by_HPM.tex`:
  * Section 4, Theorem 4.1: `stefanTraceOp`, `stefanTraceTarget`, `stefanTraceL2ResidualSq`,
    `stefanTraceL2Norm`, `theorem_4_1_convergence`, `theorem_4_1_unit_params`,
    `theorem_4_1_example1_nonvacuous`.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2410_19397

/-! ### Section 4.3: Trace Operator $S$ and Product Trace Norm $\|S u - r\|$ -/

/-- Boundary-and-initial trace operator
$S u = \bigl(u(s(\cdot), \cdot),\, \partial_x u(s(\cdot), \cdot),\, u(\cdot, 0)\bigr)$
from Theorem 4.1 (line 678). -/
def stefanTraceOp (s : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ u (s t, t), fun t ↦ deriv (fun y ↦ u (y, t)) (s t), fun x ↦ u (x, 0))

theorem stefanTraceOp_def (s : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    stefanTraceOp s u =
      (fun t ↦ u (s t, t), fun t ↦ deriv (fun y ↦ u (y, t)) (s t), fun x ↦ u (x, 0)) := by
  rw [stefanTraceOp]

/-- Target boundary-and-initial data triple
$r = \bigl(u^*,\, -\frac{L\gamma}{\lambda} s'(\cdot),\, f(\cdot)\bigr)$
from Theorem 4.1 (line 678). -/
def stefanTraceTarget (lam L gamma uStar : ℝ) (s f : ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun _ ↦ uStar, fun t ↦ -(L * gamma / lam) * deriv s t, f)

theorem stefanTraceTarget_def (lam L gamma uStar : ℝ) (s f : ℝ → ℝ) :
    stefanTraceTarget lam L gamma uStar s f =
      (fun _ ↦ uStar, fun t ↦ -(L * gamma / lam) * deriv s t, f) := by
  rw [stefanTraceTarget]

/-- Squared product $L^2$ trace residual
$\|S u - r\|_{L^2}^2 = \int_0^T (S_1(t) - r_1(t))^2\, \mathrm{d}t
+ \int_0^T (S_2(t) - r_2(t))^2\, \mathrm{d}t
+ \int_0^{s(0)} (S_3(x) - r_3(x))^2\, \mathrm{d}x$. -/
def stefanTraceL2ResidualSq (T : ℝ) (s : ℝ → ℝ)
    (S r : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  (∫ t in (0 : ℝ)..T, (S.1 t - r.1 t) ^ 2) +
    (∫ t in (0 : ℝ)..T, (S.2.1 t - r.2.1 t) ^ 2) +
    (∫ x in (0 : ℝ)..(s 0), (S.2.2 x - r.2.2 x) ^ 2)

theorem stefanTraceL2ResidualSq_def (T : ℝ) (s : ℝ → ℝ)
    (S r : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :
    stefanTraceL2ResidualSq T s S r =
      (∫ t in (0 : ℝ)..T, (S.1 t - r.1 t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (S.2.1 t - r.2.1 t) ^ 2) +
        (∫ x in (0 : ℝ)..(s 0), (S.2.2 x - r.2.2 x) ^ 2) := by
  rw [stefanTraceL2ResidualSq]

/-- Product $L^2$ trace norm $\|S u - r\| = \sqrt{\|S u - r\|_{L^2}^2}$. -/
def stefanTraceL2Norm (T : ℝ) (s : ℝ → ℝ)
    (S r : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  Real.sqrt (stefanTraceL2ResidualSq T s S r)

theorem stefanTraceL2Norm_def (T : ℝ) (s : ℝ → ℝ)
    (S r : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :
    stefanTraceL2Norm T s S r = Real.sqrt (stefanTraceL2ResidualSq T s S r) := by
  rw [stefanTraceL2Norm]

theorem stefanTraceL2ResidualSq_nonneg {T : ℝ} (hT : 0 ≤ T) {s : ℝ → ℝ} (hs0 : 0 ≤ s 0)
    (S r : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :
    0 ≤ stefanTraceL2ResidualSq T s S r := by
  rw [stefanTraceL2ResidualSq_def]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..T, (S.1 t - r.1 t) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, (S.2.1 t - r.2.1 t) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..(s 0), (S.2.2 x - r.2.2 x) ^ 2 :=
    intervalIntegral.integral_nonneg hs0 fun _ _ ↦ sq_nonneg _
  linarith

/-! ### Auxiliary Uniform-to-$L^2$ Bridge Lemmas -/

private lemma tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn
    {a b : ℝ} (hab : a ≤ b) {g : ℕ → ℝ → ℝ} {g₀ h : ℝ → ℝ}
    (hg_unif : TendstoUniformlyOn g g₀ atTop (Set.Icc a b))
    (hg₀_cont : ContinuousOn g₀ (Set.Icc a b))
    (hh_cont : ContinuousOn h (Set.Icc a b))
    (hg_cont : ∀ j : ℕ, ContinuousOn (g j) (Set.Icc a b)) :
    Tendsto (fun j ↦ ∫ t in a..b, (g j t - h t) ^ 2) atTop
      (nhds (∫ t in a..b, (g₀ t - h t) ^ 2)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg₀_cont.sub hh_cont).norm
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min 1 (ε / ((b - a + 1) * (2 * M + 2)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hg_unif δ hδ_pos)
  refine ⟨N₀, fun j hj ↦ ?_⟩
  have h_int_j : IntervalIntegrable (fun t ↦ (g j t - h t) ^ 2) MeasureTheory.volume a b :=
    ((hg_cont j).sub hh_cont |>.pow 2).intervalIntegrable_of_Icc hab
  have h_int_0 : IntervalIntegrable (fun t ↦ (g₀ t - h t) ^ 2) MeasureTheory.volume a b :=
    ((hg₀_cont.sub hh_cont).pow 2).intervalIntegrable_of_Icc hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub h_int_j h_int_0]
  have h_ptwise : ∀ t ∈ Set.Icc a b,
      ‖(g j t - h t) ^ 2 - (g₀ t - h t) ^ 2‖ ≤ δ * (2 * M + 1) := fun t ht ↦ by
    have hdiff_lt : |g j t - g₀ t| < δ := by
      simpa [Real.dist_eq, abs_sub_comm] using hN₀ j hj t ht
    have hbase_le : |g₀ t - h t| ≤ M := by
      simpa [Real.norm_eq_abs] using hM t ht
    have hfac : (g j t - h t) ^ 2 - (g₀ t - h t) ^ 2 =
        (g j t - g₀ t) * ((g j t - g₀ t) + 2 * (g₀ t - h t)) := by ring
    rw [Real.norm_eq_abs, hfac, abs_mul]
    have hsum_le : |(g j t - g₀ t) + 2 * (g₀ t - h t)| ≤ 2 * M + 1 := by
      have hδ1 : δ ≤ 1 := min_le_left _ _
      calc
        |(g j t - g₀ t) + 2 * (g₀ t - h t)|
          ≤ |g j t - g₀ t| + |2 * (g₀ t - h t)| := abs_add_le _ _
        _ = |g j t - g₀ t| + 2 * |g₀ t - h t| := by
              rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        _ ≤ δ + 2 * M := add_le_add hdiff_lt.le (mul_le_mul_of_nonneg_left hbase_le zero_le_two)
        _ ≤ 1 + 2 * M := by linarith
        _ = 2 * M + 1 := by ring
    exact mul_le_mul hdiff_lt.le hsum_le (abs_nonneg _) hδ_pos.le
  have h_est := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht ↦ h_ptwise t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at ht)))
  rw [Real.norm_eq_abs] at h_est
  have h_bound : δ * (2 * M + 1) * |b - a| < ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have hδ_le : δ ≤ ε / ((b - a + 1) * (2 * M + 2)) := min_le_right _ _
    have h_denom_pos : 0 < (b - a + 1) * (2 * M + 2) := by positivity
    calc
      δ * (2 * M + 1) * (b - a)
        ≤ (ε / ((b - a + 1) * (2 * M + 2))) * ((b - a + 1) * (2 * M + 2)) -
            δ * (2 * M + 1) := by
          have h1 : δ * (2 * M + 1) * (b - a + 1) ≤
              (ε / ((b - a + 1) * (2 * M + 2))) * ((b - a + 1) * (2 * M + 2)) := by
            rw [div_mul_cancel₀ _ h_denom_pos.ne']
            calc
              δ * (2 * M + 1) * (b - a + 1)
                ≤ δ * ((b - a + 1) * (2 * M + 2)) := by
                  have hpos1 : 0 ≤ b - a + 1 := by linarith
                  nlinarith [hδ_pos]
              _ ≤ ε := (le_div_iff₀ h_denom_pos).mp hδ_le
          linarith
      _ < ε := by
          rw [div_mul_cancel₀ _ h_denom_pos.ne']
          linarith [mul_pos hδ_pos (by linarith : 0 < 2 * M + 1)]
  exact h_est.trans_lt h_bound

private lemma continuous_deriv_space_heatPolyApprox (a : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ heatPolyApprox a N c y p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ heatPolyApprox a N c y p.2) p.1) =
      fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range (N + 1),
        c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y p.2) p.1 := by
    ext p
    simp_rw [heatPolyApprox_apply]
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      exact deriv_const_mul (c 0)
        ((PaperLib.PDE.contDiff_heatPolynomial a 0).differentiable (by simp) |>.comp
          (differentiable_id.prodMk (differentiable_const p.2)) |>.differentiableAt)
    | succ k ih =>
      have hfun : (fun y ↦ ∑ n ∈ Finset.range (k + 1 + 1),
          c n * PaperLib.PDE.heatPolynomial a n y p.2) =
          fun y ↦ (∑ n ∈ Finset.range (k + 1), c n * PaperLib.PDE.heatPolynomial a n y p.2) +
            c (k + 1) * PaperLib.PDE.heatPolynomial a (k + 1) y p.2 :=
        funext fun y ↦ Finset.sum_range_succ
          (fun n ↦ c n * PaperLib.PDE.heatPolynomial a n y p.2) (k + 1)
      have hd1 : DifferentiableAt ℝ
          (fun y ↦ ∑ n ∈ Finset.range (k + 1), c n * PaperLib.PDE.heatPolynomial a n y p.2) p.1 :=
        DifferentiableAt.fun_sum fun n _ ↦
          ((PaperLib.PDE.contDiff_heatPolynomial a n).differentiable (by simp) |>.comp
            (differentiable_id.prodMk (differentiable_const p.2)) |>.differentiableAt).const_mul _
      have hd2 : DifferentiableAt ℝ
          (fun y ↦ c (k + 1) * PaperLib.PDE.heatPolynomial a (k + 1) y p.2) p.1 :=
        ((PaperLib.PDE.contDiff_heatPolynomial a (k + 1)).differentiable (by simp) |>.comp
          (differentiable_id.prodMk (differentiable_const p.2)) |>.differentiableAt).const_mul _
      rw [hfun, deriv_fun_add hd1 hd2, ih,
        Finset.sum_range_succ
          (fun n ↦ c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y p.2) p.1) (k + 1)]
      congr 1
      exact deriv_const_mul (c (k + 1))
        ((PaperLib.PDE.contDiff_heatPolynomial a (k + 1)).differentiable (by simp) |>.comp
          (differentiable_id.prodMk (differentiable_const p.2)) |>.differentiableAt)
  rw [heq]
  have hterm : ∀ n : ℕ, Continuous
      (fun p : ℝ × ℝ ↦ c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y p.2) p.1) := by
    intro n
    refine continuous_const.mul ?_
    cases n with
    | zero =>
      simp only [PaperLib.PDE.deriv_space_heatPolynomial_zero]
      exact continuous_const
    | succ m =>
      simp only [PaperLib.PDE.deriv_space_heatPolynomial_succ]
      exact continuous_const.mul (PaperLib.PDE.contDiff_heatPolynomial a m).continuous
  clear heq
  induction N with
  | zero =>
    simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] using hterm 0
  | succ k ih =>
    have hsplit : (fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range (k + 1 + 1),
        c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y p.2) p.1) =
        (fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range (k + 1),
          c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y p.2) p.1) +
        (fun p : ℝ × ℝ ↦
          c (k + 1) * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a (k + 1) y p.2) p.1) :=
      funext fun p ↦ Finset.sum_range_succ
        (fun n ↦ c n * deriv (fun y ↦ PaperLib.PDE.heatPolynomial a n y p.2) p.1) (k + 1)
    rw [hsplit]
    exact ih.add (hterm (k + 1))

private lemma eqOn_Icc_of_intervalIntegral_sq_eq_zero
    {a b : ℝ} (hab : a < b) {e : ℝ → ℝ}
    (he_cont : ContinuousOn e (Set.Icc a b))
    (he_int : (∫ t in a..b, e t ^ 2) = 0) :
    ∀ t ∈ Set.Icc a b, e t = 0 := by
  have hint : IntervalIntegrable (fun t ↦ e t ^ 2) MeasureTheory.volume a b :=
    (he_cont.pow 2).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint] at he_int
  have hempty : Set.Ioc b a = ∅ := Set.Ioc_eq_empty (not_lt.mpr hab.le)
  rw [hempty, Set.union_empty, Filter.EventuallyEq,
    MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at he_int
  intro t ht
  by_contra hne
  have hpos_t : 0 < e t ^ 2 := sq_pos_of_ne_zero hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (he_cont.pow 2) t ht (e t ^ 2 / 2)
    (by positivity)
  let c : ℝ := max a (t - δ / 2)
  let d : ℝ := min b (t + δ / 2)
  have hcd : c < d := by
    dsimp [c, d]
    refine max_lt (lt_min hab (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have hsub_ioc : Set.Ioo c d ⊆ Set.Ioc a b := fun x hx ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, (hx.2.trans_le (min_le_left _ _)).le⟩
  have hsub_icc : Set.Ioo c d ⊆ Set.Icc a b := hsub_ioc.trans Set.Ioc_subset_Icc_self
  have hvol_zero : MeasureTheory.volume (Set.Ioo c d) = 0 := by
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem]
    filter_upwards [he_int] with x hx hx_mem
    have hsq0 : e x ^ 2 = 0 := hx (hsub_ioc hx_mem)
    have hdist : dist x t < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx_mem.1
      have h2 : x < t + δ / 2 := hx_mem.2.trans_le (min_le_right _ _)
      constructor <;> linarith
    have hclose := hδ x (hsub_icc hx_mem) hdist
    dsimp only [Pi.pow_apply] at hclose
    rw [Real.dist_eq, hsq0, zero_sub, abs_neg, abs_of_pos hpos_t] at hclose
    linarith
  rw [Real.volume_Ioo] at hvol_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne' hvol_zero

private lemma tendsto_subseq_stefan_flux_trace_sq
    {a lam L gamma T t₀ C R : ℝ} {s : ℝ → ℝ} {coeff : ℕ → ℕ → ℝ}
    (hT : 0 < T) (ha : a ≠ 0) (ht₀ : T < t₀) (hC : 0 ≤ C) (hR : 0 < R)
    (hs_c1 : ContDiffOn ℝ 1 s (Set.Icc 0 T))
    (h_curve_mem : ∀ t ∈ Set.Icc 0 T, (s t, t) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T)
    {φ : ℕ → ℕ} {b' : ℕ → ℝ}
    (hb'_wid : PaperLib.PDE.IsWidderStripSeq a t₀ C b')
    (hb'_unif : ∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j (p : ℝ × ℝ) ↦
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b' y p.2) p.1)
        atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) :
    Tendsto
      (fun j ↦ ∫ t in (0 : ℝ)..T,
        (deriv (fun y ↦ heatPolyApprox a (φ j) (coeff (φ j)) y t) (s t) -
          -(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t) ^ 2)
      atTop
      (nhds (∫ t in (0 : ℝ)..T,
        (deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t) -
          -(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t) ^ 2)) := by
  have ht₀_pos : 0 < t₀ := hT.trans ht₀
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := hs_c1.continuousOn
  have hs'_cont : ContinuousOn (derivWithin s (Set.Icc 0 T)) (Set.Icc 0 T) :=
    hs_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hu1_unif := hb'_unif R T hR.le hT ht₀ 1
  simp only [iteratedDeriv_one] at hu1_unif
  have hS2_unif : TendstoUniformlyOn
      (fun j t ↦ deriv (fun y ↦ heatPolyApprox a (φ j) (coeff (φ j)) y t) (s t))
      (fun t ↦ deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t)) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu1_unif ⊢
    refine fun ε hε ↦ (hu1_unif ε hε).mono fun j hj t ht ↦ ?_
    simp only [heatPolyApprox_apply]
    exact hj (s t, t) (h_curve_mem t ht)
  have hS2_cont : ContinuousOn
      (fun t ↦ deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t)) (Set.Icc 0 T) := by
    have h1 := (PaperLib.PDE.continuousOn_iteratedDeriv_heatPolySeries ha ht₀_pos hC hb'_wid 1).comp
      (hs_cont.prodMk continuousOn_id) fun t (ht : t ∈ Set.Icc 0 T) ↦
        ⟨Set.mem_univ _, ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) ht.1, ht.2.trans_lt ht₀⟩⟩
    simpa only [iteratedDeriv_one, Function.comp_def, id_eq] using h1
  exact tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn hT.le hS2_unif hS2_cont
    (continuousOn_const.mul hs'_cont) fun j ↦
      (continuous_deriv_space_heatPolyApprox a (φ j) (coeff (φ j))).comp_continuousOn
        (hs_cont.prodMk continuousOn_id)

private lemma tendsto_subseq_stefan_dir_trace_sq
    {a uStar T t₀ C R : ℝ} {s : ℝ → ℝ} {coeff : ℕ → ℕ → ℝ}
    (hT : 0 < T) (ha : a ≠ 0) (ht₀ : T < t₀) (hC : 0 ≤ C) (hR : 0 < R)
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (h_curve_mem : ∀ t ∈ Set.Icc 0 T, (s t, t) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T)
    {φ : ℕ → ℕ} {b' : ℕ → ℝ}
    (hb'_wid : PaperLib.PDE.IsWidderStripSeq a t₀ C b')
    (hb'_unif : ∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j (p : ℝ × ℝ) ↦
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b' y p.2) p.1)
        atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) :
    Tendsto
      (fun j ↦ ∫ t in (0 : ℝ)..T, (heatPolyApprox a (φ j) (coeff (φ j)) (s t) t - uStar) ^ 2)
      atTop
      (nhds (∫ t in (0 : ℝ)..T, (PaperLib.PDE.heatPolySeries a b' (s t) t - uStar) ^ 2)) := by
  have ht₀_pos : 0 < t₀ := hT.trans ht₀
  have hu0_unif := hb'_unif R T hR.le hT ht₀ 0
  simp only [iteratedDeriv_zero] at hu0_unif
  have hS1_unif : TendstoUniformlyOn
      (fun j t ↦ heatPolyApprox a (φ j) (coeff (φ j)) (s t) t)
      (fun t ↦ PaperLib.PDE.heatPolySeries a b' (s t) t) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu0_unif ⊢
    refine fun ε hε ↦ (hu0_unif ε hε).mono fun j hj t ht ↦ ?_
    simp only [heatPolyApprox_apply]
    exact hj (s t, t) (h_curve_mem t ht)
  have h_curve_cont : ContinuousOn (fun t : ℝ ↦ (s t, t)) (Set.Icc 0 T) :=
    hs_cont.prodMk continuousOn_id
  have hS1_cont : ContinuousOn (fun t ↦ PaperLib.PDE.heatPolySeries a b' (s t) t) (Set.Icc 0 T) :=
    (PaperLib.PDE.contDiffOn_heatPolySeries ha ht₀_pos hC hb'_wid).continuousOn.comp
      h_curve_cont fun t (ht : t ∈ Set.Icc 0 T) ↦
        ⟨Set.mem_univ _, ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) ht.1, ht.2.trans_lt ht₀⟩⟩
  exact tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn hT.le hS1_unif hS1_cont
    (continuousOn_const (c := uStar)) fun j ↦
      (contDiff_heatPolyApprox a (φ j) (coeff (φ j))).continuous.comp_continuousOn h_curve_cont

private lemma tendsto_subseq_stefan_init_trace_sq
    {a T t₀ C R : ℝ} {s f : ℝ → ℝ} {coeff : ℕ → ℕ → ℝ}
    (hT : 0 < T) (ha : a ≠ 0) (ht₀ : T < t₀) (hC : 0 ≤ C) (hR : 0 < R)
    (hs0_pos : 0 < s 0) (hf_cont : ContinuousOn f (Set.Icc 0 (s 0)))
    (h_init_mem : ∀ x ∈ Set.Icc 0 (s 0), (x, (0 : ℝ)) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T)
    {φ : ℕ → ℕ} {b' : ℕ → ℝ}
    (hb'_wid : PaperLib.PDE.IsWidderStripSeq a t₀ C b')
    (hb'_unif : ∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j (p : ℝ × ℝ) ↦
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b' y p.2) p.1)
        atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) :
    Tendsto
      (fun j ↦ ∫ x in (0 : ℝ)..(s 0), (heatPolyApprox a (φ j) (coeff (φ j)) x 0 - f x) ^ 2)
      atTop
      (nhds (∫ x in (0 : ℝ)..(s 0), (PaperLib.PDE.heatPolySeries a b' x 0 - f x) ^ 2)) := by
  have ht₀_pos : 0 < t₀ := hT.trans ht₀
  have hu0_unif := hb'_unif R T hR.le hT ht₀ 0
  simp only [iteratedDeriv_zero] at hu0_unif
  have hS3_unif : TendstoUniformlyOn
      (fun j x ↦ heatPolyApprox a (φ j) (coeff (φ j)) x 0)
      (fun x ↦ PaperLib.PDE.heatPolySeries a b' x 0) atTop (Set.Icc 0 (s 0)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu0_unif ⊢
    refine fun ε hε ↦ (hu0_unif ε hε).mono fun j hj x hx ↦ ?_
    simp only [heatPolyApprox_apply]
    exact hj (x, 0) (h_init_mem x hx)
  have h_init_cont : ContinuousOn (fun x : ℝ ↦ (x, (0 : ℝ))) (Set.Icc 0 (s 0)) :=
    continuousOn_id.prodMk continuousOn_const
  have hS3_cont : ContinuousOn (fun x ↦ PaperLib.PDE.heatPolySeries a b' x 0) (Set.Icc 0 (s 0)) :=
    (PaperLib.PDE.contDiffOn_heatPolySeries ha ht₀_pos hC hb'_wid).continuousOn.comp
      h_init_cont fun _ _ ↦ ⟨Set.mem_univ _, ⟨neg_lt_zero.mpr ht₀_pos, ht₀_pos⟩⟩
  exact tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn
    hs0_pos.le hS3_unif hS3_cont hf_cont fun j ↦
      (contDiff_heatPolyApprox a (φ j) (coeff (φ j))).continuous.comp_continuousOn h_init_cont

private lemma subseq_heatPolySeries_trace_sq_eq_zero
    {a lam L gamma T s₀ uStar t₀ C : ℝ} {s f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {coeff : ℕ → ℕ → ℝ}
    (hu : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u)
    (ht₀ : T < t₀) (hC : 0 ≤ C)
    (htrace_sq : Tendsto
      (fun N ↦ stefanTraceL2ResidualSq T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2))
        (stefanTraceTarget lam L gamma uStar s f))
      atTop (nhds 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {b' : ℕ → ℝ}
    (hb'_wid : PaperLib.PDE.IsWidderStripSeq a t₀ C b')
    (hb'_unif : ∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j (p : ℝ × ℝ) ↦
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b' y p.2) p.1)
        atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) :
    (∫ t in (0 : ℝ)..T, (PaperLib.PDE.heatPolySeries a b' (s t) t - uStar) ^ 2) +
      (∫ t in (0 : ℝ)..T,
        (deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t) -
          -(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t) ^ 2) +
      (∫ x in (0 : ℝ)..(s 0), (PaperLib.PDE.heatPolySeries a b' x 0 - f x) ^ 2) = 0 := by
  rw [isInverseStefanSolution_def] at hu
  rcases hu with ⟨hT, ha, _, hs_c1, hs_pos, _, hu_cont, _, _, _, hu_init, _, _⟩
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := hs_c1.continuousOn
  have hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T) :=
    (hs_c1.differentiableOn one_ne_zero).mono Set.Ioo_subset_Icc_self
  have hs'_eq_Ioo : Set.EqOn (deriv s) (derivWithin s (Set.Icc 0 T)) (Set.Ioo 0 T) :=
    fun t ht ↦ by
      have hd := ((hs_diff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
      exact hd.deriv.trans (hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hT t (Set.Ioo_subset_Icc_self ht))).symm
  have hf_cont : ContinuousOn f (Set.Icc 0 (s 0)) := by
    refine (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ (mem_stefanClosedDomain).mpr ⟨⟨le_rfl, hT.le⟩, hx⟩).congr
      fun x hx ↦ (hu_init x hx).symm
  obtain ⟨Smax, hSmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont.norm
  simp only [Real.norm_eq_abs, abs_abs] at hSmax
  let R : ℝ := max Smax 0 + 1
  have hR_pos : 0 < R := by positivity
  have hSmax_le_R : Smax ≤ R := (le_max_left Smax 0).trans (le_add_of_nonneg_right zero_le_one)
  have hclosed_sub : stefanClosedDomain T s ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-T) T := by
    intro p hp
    rw [mem_stefanClosedDomain] at hp
    have hsp : s p.2 ≤ Smax := (le_abs_self (s p.2)).trans (hSmax p.2 hp.1)
    exact ⟨⟨by linarith [hp.2.1, hR_pos], by linarith [hp.2.2, hsp, hSmax_le_R]⟩,
      ⟨by linarith [hp.1.1], hp.1.2⟩⟩
  have h_curve_mem : ∀ t ∈ Set.Icc 0 T, (s t, t) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T :=
    fun t ht ↦ hclosed_sub ((mem_stefanClosedDomain).mpr ⟨ht, ⟨(hs_pos t ht).le, le_rfl⟩⟩)
  have h_init_mem : ∀ x ∈ Set.Icc 0 (s 0), (x, (0 : ℝ)) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T :=
    fun x hx ↦ hclosed_sub ((mem_stefanClosedDomain).mpr ⟨⟨le_rfl, hT.le⟩, hx⟩)
  have h_lim1 := tendsto_subseq_stefan_dir_trace_sq (uStar := uStar)
    hT ha ht₀ hC hR_pos hs_cont h_curve_mem hb'_wid hb'_unif
  have h_lim2 := tendsto_subseq_stefan_flux_trace_sq (L := L) (gamma := gamma) (lam := lam)
    hT ha ht₀ hC hR_pos hs_c1 h_curve_mem hb'_wid hb'_unif
  have h_lim3 := tendsto_subseq_stefan_init_trace_sq
    hT ha ht₀ hC hR_pos (hs_pos 0 ⟨le_rfl, hT.le⟩) hf_cont h_init_mem hb'_wid hb'_unif
  have h_lim_sq : Tendsto
      (fun j ↦ stefanTraceL2ResidualSq T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox a (φ j) (coeff (φ j)) p.1 p.2))
        (stefanTraceTarget lam L gamma uStar s f))
      atTop
      (nhds
        ((∫ t in (0 : ℝ)..T, (PaperLib.PDE.heatPolySeries a b' (s t) t - uStar) ^ 2) +
          (∫ t in (0 : ℝ)..T,
            (deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t) -
              -(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t) ^ 2) +
          (∫ x in (0 : ℝ)..(s 0), (PaperLib.PDE.heatPolySeries a b' x 0 - f x) ^ 2))) := by
    simp only [stefanTraceL2ResidualSq_def, stefanTraceOp_def, stefanTraceTarget_def]
    have h_int2_eq : ∀ j : ℕ,
        (∫ t in (0 : ℝ)..T,
          (deriv (fun y ↦ heatPolyApprox a (φ j) (coeff (φ j)) y t) (s t) -
            -(L * gamma / lam) * deriv s t) ^ 2) =
        ∫ t in (0 : ℝ)..T,
          (deriv (fun y ↦ heatPolyApprox a (φ j) (coeff (φ j)) y t) (s t) -
            -(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t) ^ 2 := fun j ↦ by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      have hneT : ∀ᵐ t ∂MeasureTheory.volume, t ≠ T :=
        MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
      filter_upwards [hneT] with t htT ht_ioc
      have ht_oo : t ∈ Set.Ioo 0 T := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htT⟩
      rw [hs'_eq_Ioo ht_oo]
    simp_rw [h_int2_eq]
    simpa only [Pi.add_apply] using (h_lim1.add h_lim2).add h_lim3
  have htrace_sub : Tendsto
      (fun j ↦ stefanTraceL2ResidualSq T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox a (φ j) (coeff (φ j)) p.1 p.2))
        (stefanTraceTarget lam L gamma uStar s f))
      atTop (nhds 0) :=
    htrace_sq.comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h_lim_sq htrace_sub

private lemma subseq_heatPolySeries_lateral_traces
    {a lam L gamma T s₀ uStar t₀ C : ℝ} {s f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {coeff : ℕ → ℕ → ℝ}
    (hu : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u)
    (ht₀ : T < t₀) (hC : 0 ≤ C)
    (htrace_sq : Tendsto
      (fun N ↦ stefanTraceL2ResidualSq T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2))
        (stefanTraceTarget lam L gamma uStar s f))
      atTop (nhds 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {b' : ℕ → ℝ}
    (hb'_wid : PaperLib.PDE.IsWidderStripSeq a t₀ C b')
    (hb'_unif : ∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j (p : ℝ × ℝ) ↦
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b' y p.2) p.1)
        atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) :
    (∀ t ∈ Set.Ioo 0 T, PaperLib.PDE.heatPolySeries a b' (s t) t = uStar) ∧
    (∀ t ∈ Set.Ioo 0 T,
      deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t) =
        -(L * gamma / lam) * deriv s t) := by
  have h_zero_sq :=
    subseq_heatPolySeries_trace_sq_eq_zero hu ht₀ hC htrace_sq hφ hb'_wid hb'_unif
  rw [isInverseStefanSolution_def] at hu
  rcases hu with ⟨hT, ha, _, hs_c1, hs_pos, _, _, _, _, _, _, _, _⟩
  have ht₀_pos : 0 < t₀ := hT.trans ht₀
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := hs_c1.continuousOn
  have hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T) :=
    (hs_c1.differentiableOn one_ne_zero).mono Set.Ioo_subset_Icc_self
  have hs'_cont : ContinuousOn (derivWithin s (Set.Icc 0 T)) (Set.Icc 0 T) :=
    hs_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hs'_eq_Ioo : Set.EqOn (deriv s) (derivWithin s (Set.Icc 0 T)) (Set.Ioo 0 T) :=
    fun t ht ↦ by
      have hd := ((hs_diff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
      exact hd.deriv.trans (hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hT t (Set.Ioo_subset_Icc_self ht))).symm
  have hS1_cont : ContinuousOn (fun t ↦ PaperLib.PDE.heatPolySeries a b' (s t) t) (Set.Icc 0 T) :=
    (PaperLib.PDE.contDiffOn_heatPolySeries ha ht₀_pos hC hb'_wid).continuousOn.comp
      (hs_cont.prodMk continuousOn_id) fun t (ht : t ∈ Set.Icc 0 T) ↦
        ⟨Set.mem_univ _, ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) ht.1, ht.2.trans_lt ht₀⟩⟩
  have hS2_cont : ContinuousOn
      (fun t ↦ deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t)) (Set.Icc 0 T) := by
    have h1 := (PaperLib.PDE.continuousOn_iteratedDeriv_heatPolySeries ha ht₀_pos hC hb'_wid 1).comp
      (hs_cont.prodMk continuousOn_id) fun t (ht : t ∈ Set.Icc 0 T) ↦
        ⟨Set.mem_univ _, ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) ht.1, ht.2.trans_lt ht₀⟩⟩
    simpa only [iteratedDeriv_one, Function.comp_def, id_eq] using h1
  have hI1_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (PaperLib.PDE.heatPolySeries a b' (s t) t - uStar) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hI2_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
      (deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t) -
        -(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hI3_nn : 0 ≤ ∫ x in (0 : ℝ)..(s 0), (PaperLib.PDE.heatPolySeries a b' x 0 - f x) ^ 2 :=
    intervalIntegral.integral_nonneg (hs_pos 0 ⟨le_rfl, hT.le⟩).le fun _ _ ↦ sq_nonneg _
  have hI1_0 : (∫ t in (0 : ℝ)..T, (PaperLib.PDE.heatPolySeries a b' (s t) t - uStar) ^ 2) = 0 := by
    linarith only [h_zero_sq, hI1_nn, hI2_nn, hI3_nn]
  have hI2_0 : (∫ t in (0 : ℝ)..T,
      (deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t) -
        -(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t) ^ 2) = 0 := by
    linarith only [h_zero_sq, hI1_nn, hI2_nn, hI3_nn]
  refine ⟨fun t ht ↦ sub_eq_zero.mp (eqOn_Icc_of_intervalIntegral_sq_eq_zero hT
      (hS1_cont.sub continuousOn_const) hI1_0 t (Set.Ioo_subset_Icc_self ht)),
    fun t ht ↦ ?_⟩
  have h1 := sub_eq_zero.mp (eqOn_Icc_of_intervalIntegral_sq_eq_zero hT
    (hS2_cont.sub (continuousOn_const.mul hs'_cont)) hI2_0 t (Set.Ioo_subset_Icc_self ht))
  dsimp only [Pi.mul_apply] at h1
  rwa [← hs'_eq_Ioo ht] at h1

private lemma subseq_heatPolySeries_eq_on_stefanClosedDomain
    {a lam L gamma T s₀ uStar t₀ C : ℝ} {s f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {coeff : ℕ → ℕ → ℝ}
    (hu : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u)
    (ht₀ : T < t₀) (hC : 0 ≤ C)
    (htrace_sq : Tendsto
      (fun N ↦ stefanTraceL2ResidualSq T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2))
        (stefanTraceTarget lam L gamma uStar s f))
      atTop (nhds 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {b' : ℕ → ℝ}
    (hb'_wid : PaperLib.PDE.IsWidderStripSeq a t₀ C b')
    (hb'_unif : ∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j (p : ℝ × ℝ) ↦
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b' y p.2) p.1)
        atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) :
    ∀ p ∈ stefanClosedDomain T s, u p = PaperLib.PDE.heatPolySeries a b' p.1 p.2 := by
  obtain ⟨hU'_dir, hU'_neu⟩ :=
    subseq_heatPolySeries_lateral_traces hu ht₀ hC htrace_sq hφ hb'_wid hb'_unif
  rw [isInverseStefanSolution_def] at hu
  rcases hu with ⟨hT, ha, _, hs_c1, hs_pos, _, hu_cont, hu_t, hu_x, hu_pde, _, hu_dir, hu_neu⟩
  have ht₀_pos : 0 < t₀ := hT.trans ht₀
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := hs_c1.continuousOn
  have hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T) :=
    (hs_c1.differentiableOn one_ne_zero).mono Set.Ioo_subset_Icc_self
  rw [stefanClosedDomain_def] at hu_cont ⊢
  rw [stefanOpenDomain_def] at hu_t hu_x hu_pde
  have hU'_cont : ContinuousOn
      (Function.uncurry fun x t ↦ PaperLib.PDE.heatPolySeries a b' x t)
      (PaperLib.PDE.movingClosedDomain s T) :=
    (PaperLib.PDE.contDiffOn_heatPolySeries ha ht₀_pos hC hb'_wid).continuousOn.mono
      fun p hp ↦ by
        rw [PaperLib.PDE.mem_movingClosedDomain] at hp
        exact ⟨Set.mem_univ _, ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) hp.1.1,
          hp.1.2.trans_lt ht₀⟩⟩
  have h_eq := PaperLib.PDE.eqOn_movingClosedDomain_of_lateral_cauchy hT ha hs_cont hs_diff
    hs_pos (u₁ := fun x t ↦ u (x, t)) (u₂ := fun x t ↦ PaperLib.PDE.heatPolySeries a b' x t)
    hu_cont hU'_cont
    hu_t
    (fun p hp ↦ by
      rw [PaperLib.PDE.mem_movingOpenDomain] at hp
      exact (PaperLib.PDE.hasDerivAt_time_heatPolySeries ha ht₀_pos hC hb'_wid p.1
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) hp.1.1.le,
          hp.1.2.trans ht₀⟩).differentiableAt)
    hu_x
    (fun p hp ↦ by
      rw [PaperLib.PDE.mem_movingOpenDomain] at hp
      exact PaperLib.PDE.contDiffAt_space_heatPolySeries ha ht₀_pos hC hb'_wid p.1
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) hp.1.1.le,
          hp.1.2.trans ht₀⟩)
    hu_pde
    (fun p hp ↦ by
      rw [PaperLib.PDE.mem_movingOpenDomain] at hp
      exact PaperLib.PDE.deriv_time_heatPolySeries_eq ha ht₀_pos hC hb'_wid p.1
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) hp.1.1.le,
          hp.1.2.trans ht₀⟩)
    (fun t ht ↦ (hu_dir t (Set.Ioo_subset_Ioc_self ht)).trans (hU'_dir t ht).symm)
    (fun t ht ↦ by
      have hs'_eq : deriv s t = derivWithin s (Set.Icc 0 T) t := by
        have hd := ((hs_diff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
        exact hd.deriv.trans (hd.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hT t (Set.Ioo_subset_Icc_self ht))).symm
      refine ⟨-(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t,
        hu_neu t (Set.Ioo_subset_Ioc_self ht), ?_⟩
      have hd_full : HasDerivAt (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t)
          (deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b' y t) (s t)) (s t) :=
        ((PaperLib.PDE.contDiffAt_space_heatPolySeries ha ht₀_pos hC hb'_wid (s t)
          ⟨lt_of_lt_of_le (neg_lt_zero.mpr ht₀_pos) ht.1.le,
            ht.2.trans ht₀⟩).differentiableAt two_ne_zero).hasDerivAt
      rw [hU'_neu t ht, hs'_eq] at hd_full
      exact hd_full.hasDerivWithinAt)
  exact fun p hp ↦ h_eq p hp

private lemma tendsto_l2_domain_and_flux_of_uniform
    {a lam T t₀ C R : ℝ} {s : ℝ → ℝ} {b : ℕ → ℝ} {coeff : ℕ → ℕ → ℝ}
    (hT : 0 < T) (ha : a ≠ 0) (hlam : lam ≠ 0) (ht₀ : T < t₀) (hC : 0 ≤ C) (hR : 0 < R)
    (hclosed_sub : stefanClosedDomain T s ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-T) T)
    (hb_wid : PaperLib.PDE.IsWidderStripSeq a t₀ C b)
    (hunif_all : ∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun N (p : ℝ × ℝ) ↦
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a N (coeff N) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1)
        atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) :
    (∀ k : ℕ, Tendsto
      (fun N ↦ ∫ p in stefanParabolicDomain T s,
        (iteratedDeriv k (fun y ↦ heatPolyApprox a N (coeff N) y p.2) p.1 -
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1) ^ 2)
      atTop (nhds 0)) ∧
    TendstoUniformlyOn
      (fun N t ↦ reconstructedHeatFlux lam (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2) t)
      (fun t ↦ reconstructedHeatFlux lam (fun p ↦ PaperLib.PDE.heatPolySeries a b p.1 p.2) t)
      atTop (Set.Icc 0 T) ∧
    Tendsto
      (fun N ↦ ∫ t in (0 : ℝ)..T,
        (reconstructedHeatFlux lam (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2) t -
          reconstructedHeatFlux lam (fun p ↦ PaperLib.PDE.heatPolySeries a b p.1 p.2) t) ^ 2)
      atTop (nhds 0) := by
  have ht₀_pos : 0 < t₀ := hT.trans ht₀
  have hflux_unif : TendstoUniformlyOn
      (fun N t ↦ reconstructedHeatFlux lam (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2) t)
      (fun t ↦ reconstructedHeatFlux lam (fun p ↦ PaperLib.PDE.heatPolySeries a b p.1 p.2) t)
      atTop (Set.Icc 0 T) := by
    have hunif_1 := hunif_all R T hR.le hT ht₀ 1
    simp only [iteratedDeriv_one] at hunif_1
    rw [Metric.tendstoUniformlyOn_iff] at hunif_1 ⊢
    intro ε hε
    have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif_1 (ε / |lam|) (div_pos hε hlam_pos))
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
    have h0_mem : ((0 : ℝ), t) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht.1], ht.2⟩⟩
    have h1 := hN₀ N hN ((0 : ℝ), t) h0_mem
    simp only [heatPolyApprox_apply, PaperLib.PDE.heatPolyCombo_def] at h1 ⊢
    rw [Real.dist_eq, reconstructedHeatFlux_apply, reconstructedHeatFlux_apply]
    have hfac : -lam * deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b y t) 0 -
        -lam * deriv (fun y ↦ ∑ n ∈ Finset.range (N + 1),
          coeff N n * PaperLib.PDE.heatPolynomial a n y t) 0 =
        -lam * (deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b y t) 0 -
          deriv (fun y ↦ ∑ n ∈ Finset.range (N + 1),
            coeff N n * PaperLib.PDE.heatPolynomial a n y t) 0) := by ring
    rw [hfac, abs_mul, abs_neg]
    rw [Real.dist_eq] at h1
    calc
      |lam| * |deriv (fun y ↦ PaperLib.PDE.heatPolySeries a b y t) 0 -
          deriv (fun y ↦ ∑ n ∈ Finset.range (N + 1),
            coeff N n * PaperLib.PDE.heatPolynomial a n y t) 0|
        < |lam| * (ε / |lam|) := mul_lt_mul_of_pos_left h1 hlam_pos
      _ = ε := mul_div_cancel₀ _ hlam_pos.ne'
  refine ⟨?_, hflux_unif, ?_⟩
  · intro k
    have hunif_k := hunif_all R T hR.le hT ht₀ k
    have hsub_dom : stefanParabolicDomain T s ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-T) T :=
      (stefanParabolicDomain_subset_stefanClosedDomain T s).trans hclosed_sub
    have h_meas_lt_top : MeasureTheory.volume (stefanParabolicDomain T s) < ⊤ := by
      refine lt_of_le_of_lt (MeasureTheory.measure_mono hsub_dom) ?_
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have h_meas_real_nonneg : 0 ≤ (MeasureTheory.volume (stefanParabolicDomain T s)).toReal :=
      ENNReal.toReal_nonneg
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Mvol : ℝ := (MeasureTheory.volume (stefanParabolicDomain T s)).toReal + 1
    let δ : ℝ := Real.sqrt (ε / Mvol)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_k δ hδ_pos)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg
      (μ := MeasureTheory.volume.restrict (stefanParabolicDomain T s)) fun _ ↦ sq_nonneg _)]
    have h_pt_le : ∀ p ∈ stefanParabolicDomain T s,
        ‖(iteratedDeriv k (fun y ↦ heatPolyApprox a N (coeff N) y p.2) p.1 -
            iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1) ^ 2‖ ≤
          δ ^ 2 := fun p hp ↦ by
      have hdist : |iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1 -
          iteratedDeriv k (fun y ↦ heatPolyApprox a N (coeff N) y p.2) p.1| < δ := by
        simp only [heatPolyApprox_apply, PaperLib.PDE.heatPolyCombo_def] at hN₀ ⊢
        simpa [Real.dist_eq] using hN₀ N hN p (hsub_dom hp)
      rw [Real.norm_eq_abs, abs_pow, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist.le 2
    have h_set_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const h_meas_lt_top h_pt_le
    have h_set_nn : 0 ≤ ∫ p in stefanParabolicDomain T s,
        (iteratedDeriv k (fun y ↦ heatPolyApprox a N (coeff N) y p.2) p.1 -
          iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1) ^ 2 :=
      MeasureTheory.integral_nonneg
        (μ := MeasureTheory.volume.restrict (stefanParabolicDomain T s)) fun _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg h_set_nn] at h_set_le
    have hδ_sq : δ ^ 2 = ε / Mvol := Real.sq_sqrt (div_nonneg hε.le (by positivity))
    rw [hδ_sq] at h_set_le
    calc
      (∫ p in stefanParabolicDomain T s,
          (iteratedDeriv k (fun y ↦ heatPolyApprox a N (coeff N) y p.2) p.1 -
            iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1) ^ 2)
        ≤ ε / Mvol * (MeasureTheory.volume (stefanParabolicDomain T s)).toReal := h_set_le
      _ < ε := by
          have hMvol_pos : 0 < Mvol := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hMvol_pos]
          nlinarith [hε]
  · have hflux_cont : ContinuousOn
        (fun t ↦ reconstructedHeatFlux lam (fun p ↦ PaperLib.PDE.heatPolySeries a b p.1 p.2) t)
        (Set.Icc 0 T) := by
      simp_rw [reconstructedHeatFlux_apply]
      have hc :=
        (PaperLib.PDE.continuousOn_iteratedDeriv_heatPolySeries ha ht₀_pos hC hb_wid 1).mono
        fun p (hp : p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T) ↦
          ⟨Set.mem_univ _, ⟨by linarith [hp.2.1], hp.2.2.trans_lt ht₀⟩⟩
      simp only [iteratedDeriv_one] at hc
      refine continuousOn_const.mul (hc.comp
        ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        fun t (ht : t ∈ Set.Icc 0 T) ↦ by
          simp only [id_eq]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht.1], ht.2⟩⟩)
    have hres := tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn hT.le hflux_unif hflux_cont
      hflux_cont fun N ↦ by
        simp_rw [reconstructedHeatFlux_apply]
        exact continuousOn_const.mul
          (((continuous_deriv_space_heatPolyApprox a N (coeff N)).comp
            (continuous_const.prodMk continuous_id)).continuousOn)
    simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero] using hres

/-! ### Section 4.4: Theorem 4.1 (Main Convergence Theorem) -/

/-- **Theorem 4.1 (Convergence of the Collocation Heat Polynomials Method)**:
Let $u(x, t)$ solve the one-dimensional one-phase inverse Stefan problem (Eqs. (3)–(8))
on $\overline{D} = \{(x, t) : 0 \le t \le T,\, 0 \le x \le s(t)\}$ with $a \neq 0$,
$\lambda \neq 0$, $T > 0$, $s \in C^1([0, T])$, and $s(t) > 0$ on $[0, T]$. Suppose
$u_N(x, t) = \sum_{n=0}^N a_n^{(N)} v_n(x, t; a)$ ($a_n^{(N)} = 0$ for $n > N$) satisfies:
- (a) $\lim_{N \to \infty} \|S u_N - r\|_{L^2} = 0$, and
- (b) $|a_0^{(N)}| \le C_0$ and $|a_n^{(N)}| \le C \bigl(\frac{e}{2 n a^2 t_0}\bigr)^{n/2}$ for all
  $n \ge 1$ and $N \in \mathbb{N}$, where $C_0, C \ge 0$ and $t_0 > T$.

Then there exists a unique Widder coefficient sequence $(b_n)_{n \in \mathbb{N}}$ such that:
1. $u(x, t) = \sum_{n=0}^\infty b_n v_n(x, t; a)$ for all $(x, t) \in \overline{D}$;
2. $\lim_{N \to \infty} a_n^{(N)} = b_n$ for every $n \in \mathbb{N}$;
3. $\lim_{N \to \infty} \sup_{(x, t) \in \overline{D}}
   \bigl|\partial_x^k u_N(x, t) - \partial_x^k u(x, t)\bigr| = 0$ and
   $\lim_{N \to \infty} \iint_D \bigl(\partial_x^k u_N(x, t) - \partial_x^k u(x, t)\bigr)^2\,
   \mathrm{d}x\, \mathrm{d}t = 0$ for every $k \in \mathbb{N}$;
4. $\lim_{N \to \infty} \sup_{t \in [0, T]} |P_N(t) - P(t)| = 0$ and
   $\lim_{N \to \infty} \int_0^T (P_N(t) - P(t))^2\, \mathrm{d}t = 0$ for the reconstructed
   boundary heat flux $P_N(t) = -\lambda \partial_x u_N(0, t)$. -/
theorem theorem_4_1_convergence
    {a lam L gamma T s₀ uStar t₀ C₀ C : ℝ} {s f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {coeff : ℕ → ℕ → ℝ}
    (hu : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u)
    (ht₀ : T < t₀) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hcoeff₀ : ∀ N : ℕ, |coeff N 0| ≤ C₀)
    (hcoeff : ∀ N : ℕ, PaperLib.PDE.IsWidderStripSeq a t₀ C (coeff N))
    (htrace : Tendsto
      (fun N ↦ stefanTraceL2Norm T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2))
        (stefanTraceTarget lam L gamma uStar s f))
      atTop (nhds 0)) :
    ∃ b : ℕ → ℝ,
      (|b 0| ≤ C₀ ∧ PaperLib.PDE.IsWidderStripSeq a t₀ C b) ∧
      (∀ p ∈ stefanClosedDomain T s, u p = PaperLib.PDE.heatPolySeries a b p.1 p.2) ∧
      (∀ n : ℕ, Tendsto (fun N ↦ coeff N n) atTop (nhds (b n))) ∧
      (∀ k : ℕ, TendstoUniformlyOn
        (fun N (p : ℝ × ℝ) ↦ iteratedDeriv k (fun y ↦ heatPolyApprox a N (coeff N) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1)
        atTop (stefanClosedDomain T s)) ∧
      (∀ k : ℕ, Tendsto
        (fun N ↦ ∫ p in stefanParabolicDomain T s,
          (iteratedDeriv k (fun y ↦ heatPolyApprox a N (coeff N) y p.2) p.1 -
            iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b y p.2) p.1) ^ 2)
        atTop (nhds 0)) ∧
      TendstoUniformlyOn
        (fun N t ↦ reconstructedHeatFlux lam (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2) t)
        (fun t ↦ reconstructedHeatFlux lam (fun p ↦ PaperLib.PDE.heatPolySeries a b p.1 p.2) t)
        atTop (Set.Icc 0 T) ∧
      Tendsto
        (fun N ↦ ∫ t in (0 : ℝ)..T,
          (reconstructedHeatFlux lam (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2) t -
            reconstructedHeatFlux lam (fun p ↦ PaperLib.PDE.heatPolySeries a b p.1 p.2) t) ^ 2)
        atTop (nhds 0) := by
  have hu_raw := hu
  rw [isInverseStefanSolution_def] at hu_raw
  rcases hu_raw with ⟨hT, ha, hlam, hs_c1, hs_pos, _, _, _, _, _, _, _, _⟩
  have ht₀_pos : 0 < t₀ := hT.trans ht₀
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := hs_c1.continuousOn
  obtain ⟨Smax, hSmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont.norm
  simp only [Real.norm_eq_abs, abs_abs] at hSmax
  let R : ℝ := max Smax 0 + 1
  have hR_pos : 0 < R := by positivity
  have hSmax_le_R : Smax ≤ R := (le_max_left Smax 0).trans (le_add_of_nonneg_right zero_le_one)
  have hclosed_sub : stefanClosedDomain T s ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-T) T := by
    intro p hp
    rw [mem_stefanClosedDomain] at hp
    have hsp : s p.2 ≤ Smax := (le_abs_self (s p.2)).trans (hSmax p.2 hp.1)
    exact ⟨⟨by linarith [hp.2.1, hR_pos], by linarith [hp.2.2, hsp, hSmax_le_R]⟩,
      ⟨by linarith [hp.1.1], hp.1.2⟩⟩
  have htrace_sq : Tendsto
      (fun N ↦ stefanTraceL2ResidualSq T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox a N (coeff N) p.1 p.2))
        (stefanTraceTarget lam L gamma uStar s f))
      atTop (nhds 0) := by
    have hsq := (continuous_pow 2).continuousAt.tendsto.comp htrace
    simp only [Function.comp_def, stefanTraceL2Norm_def, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun N ↦ ?_
    exact Real.sq_sqrt (stefanTraceL2ResidualSq_nonneg hT.le
      (hs_pos 0 ⟨le_rfl, hT.le⟩).le _ _)
  obtain ⟨ψ₀, b, hψ₀_mono, ⟨hb₀, hb_wid⟩, _, hb_unif⟩ :=
    PaperLib.PDE.exists_subseq_tendsto_of_isWidderStripSeq ha hC₀ hC hcoeff₀ hcoeff
      (φ := id) strictMono_id
  have hu_eq_b : ∀ p ∈ stefanClosedDomain T s, u p = PaperLib.PDE.heatPolySeries a b p.1 p.2 :=
    subseq_heatPolySeries_eq_on_stefanClosedDomain hu ht₀ hC htrace_sq hψ₀_mono hb_wid hb_unif
  have h_uniq : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (b' : ℕ → ℝ),
      |b' 0| ≤ C₀ → PaperLib.PDE.IsWidderStripSeq a t₀ C b' →
      (∀ n : ℕ, Tendsto (fun j ↦ coeff (φ j) n) atTop (nhds (b' n))) →
      (∀ (R₁ T₁ : ℝ), 0 ≤ R₁ → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun j (p : ℝ × ℝ) ↦
            iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
          (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries a b' y p.2) p.1)
          atTop (Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-T₁) T₁)) →
      b' = b := by
    intro φ hφ b' _ hb'_wid _ hb'_unif
    have hu_eq_b' :=
      subseq_heatPolySeries_eq_on_stefanClosedDomain hu ht₀ hC htrace_sq hφ hb'_wid hb'_unif
    refine PaperLib.PDE.eq_of_isWidderStripSeq_of_eqOn_zero_time ha ht₀_pos hC hC hb'_wid hb_wid
      (hs₀ := hs_pos 0 ⟨le_rfl, hT.le⟩) fun x hx ↦ ?_
    have hmem : (x, (0 : ℝ)) ∈ stefanClosedDomain T s :=
      (mem_stefanClosedDomain).mpr ⟨⟨le_rfl, hT.le⟩, hx⟩
    exact (hu_eq_b' (x, 0) hmem).symm.trans (hu_eq_b (x, 0) hmem)
  obtain ⟨hcoeff_lim, hunif_all⟩ :=
    PaperLib.PDE.tendsto_coeff_and_uniform_of_unique_limit ha hC₀ hC hcoeff₀ hcoeff hb₀ hb_wid
      h_uniq
  obtain ⟨hl2_dom, hflux_unif, hflux_l2⟩ :=
    tendsto_l2_domain_and_flux_of_uniform hT ha hlam ht₀ hC hR_pos hclosed_sub hb_wid
      hunif_all
  refine ⟨b, ⟨hb₀, hb_wid⟩, hu_eq_b, hcoeff_lim, fun k ↦ ?_, hl2_dom, hflux_unif, hflux_l2⟩
  have hk := (hunif_all R T hR_pos.le hT ht₀ k).mono hclosed_sub
  simpa only [heatPolyApprox_apply, PaperLib.PDE.heatPolyCombo_def] using hk

/-- **Unit-parameter specialization of Theorem 4.1** ($a = \lambda = L = \gamma = 1$, matching
Section 4, line 309 and lines 667–680). -/
theorem theorem_4_1_unit_params
    {T s₀ uStar t₀ C₀ C : ℝ} {s f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {coeff : ℕ → ℕ → ℝ}
    (hu : IsInverseStefanSolution 1 1 1 1 T s₀ uStar s f u)
    (ht₀ : T < t₀) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hcoeff₀ : ∀ N : ℕ, |coeff N 0| ≤ C₀)
    (hcoeff : ∀ N : ℕ, PaperLib.PDE.IsWidderStripSeq 1 t₀ C (coeff N))
    (htrace : Tendsto
      (fun N ↦ stefanTraceL2Norm T s
        (stefanTraceOp s (fun p ↦ heatPolyApprox 1 N (coeff N) p.1 p.2))
        (stefanTraceTarget 1 1 1 uStar s f))
      atTop (nhds 0)) :
    ∃ b : ℕ → ℝ,
      (|b 0| ≤ C₀ ∧ PaperLib.PDE.IsWidderStripSeq 1 t₀ C b) ∧
      (∀ p ∈ stefanClosedDomain T s, u p = PaperLib.PDE.heatPolySeries 1 b p.1 p.2) ∧
      (∀ n : ℕ, Tendsto (fun N ↦ coeff N n) atTop (nhds (b n))) ∧
      (∀ k : ℕ, TendstoUniformlyOn
        (fun N (p : ℝ × ℝ) ↦ iteratedDeriv k (fun y ↦ heatPolyApprox 1 N (coeff N) y p.2) p.1)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ PaperLib.PDE.heatPolySeries 1 b y p.2) p.1)
        atTop (stefanClosedDomain T s)) := by
  obtain ⟨b, hb1, hb2, hb3, hb4, _⟩ :=
    theorem_4_1_convergence hu ht₀ hC₀ hC hcoeff₀ hcoeff htrace
  exact ⟨b, hb1, hb2, hb3, hb4⟩

/-- **Joint non-vacuity of Theorem 4.1 on Example 4.1**: the exact inverse Stefan solution
`example1Temp` with truncated Appell–Widder partial sums $a_n^{(N)} = b_n$ ($n \le N$) satisfies
every hypothesis of `theorem_4_1_unit_params` with $T = 1$, $t_0 = 2 > 1$, yielding full
convergence to `example1Coeffs` and `example1Temp`. -/
theorem theorem_4_1_example1_nonvacuous :
    ∃ (C₀ C : ℝ) (coeff : ℕ → ℕ → ℝ),
      0 ≤ C₀ ∧ 0 ≤ C ∧
      (∀ N : ℕ, |coeff N 0| ≤ C₀) ∧
      (∀ N : ℕ, PaperLib.PDE.IsWidderStripSeq 1 2 C (coeff N)) ∧
      Tendsto
        (fun N ↦ stefanTraceL2Norm 1 example1Boundary
          (stefanTraceOp example1Boundary (fun p ↦ heatPolyApprox 1 N (coeff N) p.1 p.2))
          (stefanTraceTarget 1 1 1 0 example1Boundary example1Init))
        atTop (nhds 0) := by
  obtain ⟨C, hC, hwid⟩ := example1Coeffs_isWidderStripSeq (t₀ := 2) zero_lt_two
  let coeff : ℕ → ℕ → ℝ := fun N n ↦ if n ≤ N then example1Coeffs n else 0
  refine ⟨|example1Coeffs 0|, C, coeff, abs_nonneg _, hC,
    fun N ↦ by simp [coeff],
    fun N ↦ ?_,
    ?_⟩
  · rw [PaperLib.PDE.isWidderStripSeq_iff]
    intro n hn
    dsimp [coeff]; split_ifs
    · exact (PaperLib.PDE.isWidderStripSeq_iff 1 2 C example1Coeffs).mp hwid n hn
    · rw [abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg (Real.exp_nonneg 1) (by positivity)) _)
  · have hcombo_pt : ∀ (N : ℕ) (x t : ℝ),
        heatPolyApprox 1 N (coeff N) x t = PaperLib.PDE.heatPolyCombo 1 N example1Coeffs x t :=
      fun N x t ↦ by
        rw [heatPolyApprox_apply, PaperLib.PDE.heatPolyCombo_def]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        dsimp [coeff]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hcoeff_tendsto : ∀ n : ℕ, Tendsto (fun N ↦ coeff N n) atTop (nhds (example1Coeffs n)) :=
      fun n ↦ tendsto_atTop_of_eventually_const fun N (hN : n ≤ N) ↦ by
        dsimp [coeff]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h]
    have hcoeff0_all : ∀ N : ℕ, |coeff N 0| ≤ |example1Coeffs 0| := fun N ↦ by simp [coeff]
    have hcoeff_all : ∀ N : ℕ, PaperLib.PDE.IsWidderStripSeq 1 2 C (coeff N) := by
      intro N; rw [PaperLib.PDE.isWidderStripSeq_iff]; intro n hn
      dsimp [coeff]; split_ifs
      · exact (PaperLib.PDE.isWidderStripSeq_iff 1 2 C example1Coeffs).mp hwid n hn
      · rw [abs_zero]
        exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg (Real.exp_nonneg 1) (by positivity)) _)
    have hu0 := PaperLib.PDE.tendstoUniformlyOn_heatPolyCombo_of_tendsto_coeff one_ne_zero
      (abs_nonneg _) hC hcoeff0_all hcoeff_all le_rfl hwid tendsto_id hcoeff_tendsto
      zero_le_two zero_lt_one one_lt_two 0
    have hu1 := PaperLib.PDE.tendstoUniformlyOn_heatPolyCombo_of_tendsto_coeff one_ne_zero
      (abs_nonneg _) hC hcoeff0_all hcoeff_all le_rfl hwid tendsto_id hcoeff_tendsto
      zero_le_two zero_lt_one one_lt_two 1
    simp only [iteratedDeriv_zero, iteratedDeriv_one,
      heatPolySeries_example1Coeffs_eq, id_eq] at hu0 hu1
    have h_curve : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (example1Boundary t, t) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1 := fun t ht ↦ by
      rw [example1Boundary_def]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
      refine ⟨⟨?_, ?_⟩, ⟨by linarith [ht.1], ht.2⟩⟩
      · have : 0 ≤ t / Real.sqrt 2 := div_nonneg ht.1 (Real.sqrt_nonneg 2)
        linarith
      · have : t / Real.sqrt 2 ≤ 1 := (div_le_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
          (ht.2.trans hsq1)
        linarith
    have h_init : ∀ x ∈ Set.Icc (0 : ℝ) (example1Boundary 0),
        (x, (0 : ℝ)) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ by
      rw [example1Boundary_zero] at hx
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by norm_num, zero_le_one⟩⟩
    have hcombo_eq : ∀ (N : ℕ) (x t : ℝ),
        PaperLib.PDE.heatPolyCombo 1 N (coeff N) x t =
          PaperLib.PDE.heatPolyCombo 1 N example1Coeffs x t :=
      fun N x t ↦ (heatPolyApprox_apply 1 N (coeff N) x t).symm.trans (hcombo_pt N x t)
    have hS1 : TendstoUniformlyOn
        (fun N t ↦ heatPolyApprox 1 N (coeff N) (example1Boundary t) t)
        (fun t ↦ example1Temp (example1Boundary t, t)) atTop (Set.Icc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff] at hu0 ⊢
      refine fun ε hε ↦ (hu0 ε hε).mono fun N hN t ht ↦ ?_
      rw [hcombo_pt]; simpa only [hcombo_eq] using hN (example1Boundary t, t) (h_curve t ht)
    have hS2 : TendstoUniformlyOn
        (fun N t ↦ deriv (fun y ↦ heatPolyApprox 1 N (coeff N) y t) (example1Boundary t))
        (fun t ↦ deriv (fun y ↦ example1Temp (y, t)) (example1Boundary t)) atTop (Set.Icc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff] at hu1 ⊢
      refine fun ε hε ↦ (hu1 ε hε).mono fun N hN t ht ↦ ?_
      simp_rw [hcombo_pt]; simpa only [hcombo_eq] using hN (example1Boundary t, t) (h_curve t ht)
    have hS3 : TendstoUniformlyOn
        (fun N x ↦ heatPolyApprox 1 N (coeff N) x 0)
        (fun x ↦ example1Temp (x, 0)) atTop (Set.Icc 0 (example1Boundary 0)) := by
      rw [Metric.tendstoUniformlyOn_iff] at hu0 ⊢
      refine fun ε hε ↦ (hu0 ε hε).mono fun N hN x hx ↦ ?_
      rw [hcombo_pt]; simpa only [hcombo_eq] using hN (x, 0) (h_init x hx)
    have hb_cont : Continuous example1Boundary := example1Boundary_contDiff.continuous
    have hS1_cont : ContinuousOn (fun t ↦ example1Temp (example1Boundary t, t)) (Set.Icc 0 1) :=
      (example1Temp_contDiff.continuous.comp
        (hb_cont.prodMk continuous_id)).continuousOn
    have hS2_cont : ContinuousOn
        (fun t ↦ deriv (fun y ↦ example1Temp (y, t)) (example1Boundary t)) (Set.Icc 0 1) := by
      have heq : (fun t ↦ deriv (fun y ↦ example1Temp (y, t)) (example1Boundary t)) =
          fun t ↦ -1 / Real.sqrt 2 * Real.exp
            (1 - 1 / Real.sqrt 2 + t / 2 - example1Boundary t / Real.sqrt 2) :=
        funext fun t ↦ deriv_space_example1Temp (example1Boundary t) t
      rw [heq]; fun_prop
    have hS3_cont : ContinuousOn (fun x ↦ example1Temp (x, 0)) (Set.Icc 0 (example1Boundary 0)) :=
      (example1Temp_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hI1 : Tendsto
        (fun N ↦ ∫ t in (0 : ℝ)..1,
          (heatPolyApprox 1 N (coeff N) (example1Boundary t) t - 0) ^ 2)
        atTop (nhds 0) := by
      have h := tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn zero_le_one hS1 hS1_cont
        (continuousOn_const (c := (0 : ℝ))) fun N ↦
          ((contDiff_heatPolyApprox 1 N (coeff N)).continuous.comp
            (hb_cont.prodMk continuous_id)).continuousOn
      have h0 : (∫ t in (0 : ℝ)..1, (example1Temp (example1Boundary t, t) - 0) ^ 2) = 0 := by
        simp [example1Temp_dirichlet]
      rwa [h0] at h
    have hI2 : Tendsto
        (fun N ↦ ∫ t in (0 : ℝ)..1,
          (deriv (fun y ↦ heatPolyApprox 1 N (coeff N) y t) (example1Boundary t) -
            -(1 * 1 / 1) * deriv example1Boundary t) ^ 2)
        atTop (nhds 0) := by
      have h := tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn zero_le_one hS2 hS2_cont
        ((continuousOn_const (c := -(1 * 1 / 1))).mul
          (example1Boundary_contDiff.continuous_deriv le_top).continuousOn)
        fun N ↦ ((continuous_deriv_space_heatPolyApprox 1 N (coeff N)).comp
          (hb_cont.prodMk continuous_id)).continuousOn
      have h0 : (∫ t in (0 : ℝ)..1,
          (deriv (fun y ↦ example1Temp (y, t)) (example1Boundary t) -
            -(1 * 1 / 1) * deriv example1Boundary t) ^ 2) = 0 := by
        have hfn : ∀ t : ℝ, deriv (fun y ↦ example1Temp (y, t)) (example1Boundary t) -
            -(1 * 1 / 1) * deriv example1Boundary t = 0 := fun t ↦ by
          linarith [example1Temp_stefan t]
        simp only [hfn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          intervalIntegral.integral_zero]
      have h' : Tendsto
          (fun N ↦ ∫ t in (0 : ℝ)..1,
            (deriv (fun y ↦ heatPolyApprox 1 N (coeff N) y t) (example1Boundary t) -
              -(1 * 1 / 1) * deriv example1Boundary t) ^ 2)
          atTop
          (nhds (∫ t in (0 : ℝ)..1,
            (deriv (fun y ↦ example1Temp (y, t)) (example1Boundary t) -
              -(1 * 1 / 1) * deriv example1Boundary t) ^ 2)) := h
      rwa [h0] at h'
    have hI3 : Tendsto
        (fun N ↦ ∫ x in (0 : ℝ)..(example1Boundary 0),
          (heatPolyApprox 1 N (coeff N) x 0 - example1Init x) ^ 2)
        atTop (nhds 0) := by
      have h := tendsto_intervalIntegral_sq_sub_of_tendstoUniformlyOn
        (example1Boundary_pos le_rfl).le hS3 hS3_cont
        (hS3_cont.congr fun x _ ↦ (example1Temp_initial x).symm)
        fun N ↦ ((contDiff_heatPolyApprox 1 N (coeff N)).continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn
      have h0 : (∫ x in (0 : ℝ)..(example1Boundary 0),
          (example1Temp (x, 0) - example1Init x) ^ 2) = 0 := by
        simp [example1Temp_initial]
      rwa [h0] at h
    have hres_sq : Tendsto
        (fun N ↦ stefanTraceL2ResidualSq 1 example1Boundary
          (stefanTraceOp example1Boundary (fun p ↦ heatPolyApprox 1 N (coeff N) p.1 p.2))
          (stefanTraceTarget 1 1 1 0 example1Boundary example1Init))
        atTop (nhds 0) := by
      simp only [stefanTraceL2ResidualSq_def, stefanTraceOp_def, stefanTraceTarget_def]
      simpa using (hI1.add hI2).add hI3
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hres_sq)
    simpa [stefanTraceL2Norm_def, Function.comp_def] using hsqrt

end Papers.arxiv_2410_19397
