module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Necoara, "Higher-order tensor methods
   for minimizing difference of convex functions", arXiv:2401.05063,
   https://arxiv.org/abs/2401.05063. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05063.ModelSubproblem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Source Discrepancies and Sharp Repairs (`arXiv:2401.05063v1`, Part I)

Formalization of Discrepancy 1 and Discrepancy 3 in the compiled source of Ion Necoara,
*"Higher-order tensor methods for minimizing difference of convex functions"* (`arXiv:2401.05063v1`,
`higherorderDC_0.tex`), together with concrete counterexamples on
genuine models satisfying all standing assumptions of the paper and sharp repaired statements
(Discrepancy 2 on Theorem 5.2 is formalized in `Papers.arxiv_2401_05063.Theorem4Erratum`):

1. **Iteration index range in Theorem 4.2 (Eq. (17), line 367)**:
   Display Eq. (17) writes `min_{i=0:k-1} S_F(x_i)` instead of
   `min_{i=1:k} S_F(x_i)`. The proof sums `S_F(x_{i+1})` for `i = 0, …, k - 1`, which bounds
   iterates `x_1, …, x_k` and does not control `S_F(x_0)`. We construct a one-dimensional convex
   instance (`erratum1_theorem2_counterexample`) where `k = 1` gives `S_F(x_0) = 1 > 6 / 10` on
   the right-hand side of Eq. (17), and prove the sharp rate bound over
   `i ∈ Finset.Icc 1 k` for all `1 ≤ k` (`erratum1_theorem2_repair`).
3. **Sufficient regularization threshold in Section 6 line-search termination (line 577)**:
   Line 577 states that `M_p^k ≥ γ + L_p^f` and `M_q^k ≥ γ + L_q^g` imply the adaptive descent
   condition Eq. (30) via Theorem 4.1 (Eq. (15)). Theorem 4.1 actually produces the
   coefficient `2 * sqrt(((M_p - L_p) / (p + 1)!) * ((M_q - L_q) / (q + 1)!))`, which equals
   `2 * γ / sqrt((p + 1)! * (q + 1)!) < γ` whenever `(p + 1)! * (q + 1)! > 4`. We verify this for
   `p = q = 2`, `L_p = L_q = 1`, `γ = 1` (`erratum3_adaptive_hodc_counterexample`) and establish
   the sharp threshold `L_p + ((p + 1)! / 2) * γ ≤ M_p` and `L_q + ((q + 1)! / 2) * γ ≤ M_q`
   restoring finite termination of Algorithm AHO-DC (`erratum3_adaptive_hodc_repair`).

## Main declarations

- `erratum1GradConst`, `erratum1RateRhs`, `erratum1_theorem2_counterexample`,
  `erratum1_theorem2_repair`.
- `erratum3_adaptive_hodc_counterexample`, `erratum3_adaptive_hodc_repair`,
  `erratum3_adaptive_hodc_finite_termination`.

## Source correspondence

`higherorderDC_0.tex` (`arXiv:2401.05063v1`):
- Section 4, Theorem 4.2 (Eq. (17), line 367):
  `erratum1_theorem2_counterexample`, `erratum1_theorem2_repair`.
- Section 6, Algorithm AHO-DC line search (Eq. (30), line 577):
  `erratum3_adaptive_hodc_counterexample`, `erratum3_adaptive_hodc_repair`,
  `erratum3_adaptive_hodc_finite_termination`.

## Formalization Notes

Discrepancies 1 and 3 and their sharp repaired statements are formalized in this module;
Discrepancy 2 is formalized in `Papers.arxiv_2401_05063.Theorem4Erratum`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2401_05063

/-! ### Common Algebraic & Variational Helpers -/

private lemma two_mul_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  rw [Real.sqrt_mul ha]
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma frechetSubdiff_congr_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ₁ φ₂ : E → EReal} {x : E} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    VariationalAnalysis.frechetSubdiff φ₁ x = VariationalAnalysis.frechetSubdiff φ₂ x := by
  ext ξ
  simp only [VariationalAnalysis.mem_frechetSubdiff_iff, h.self_of_nhds]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  exact eventually_congr (h.mono fun y hy ↦ by rw [hy])

private lemma limitingSubdiff_congr_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ₁ φ₂ : E → EReal} {x : E} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    VariationalAnalysis.limitingSubdiff φ₁ x = VariationalAnalysis.limitingSubdiff φ₂ x := by
  suffices hsub : ∀ {ψ₁ ψ₂ : E → EReal}, ψ₁ =ᶠ[𝓝 x] ψ₂ →
      VariationalAnalysis.limitingSubdiff ψ₁ x ⊆ VariationalAnalysis.limitingSubdiff ψ₂ x from
    Subset.antisymm (hsub h) (hsub h.symm)
  intro ψ₁ ψ₂ heq ξ hξ
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp heq
  rcases hξ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hx_eq : ψ₁ x = ψ₂ x := hU_sub hxU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (hU_open.mem_nhds hxU))
  refine ⟨hx_eq ▸ hbot, hx_eq ▸ htop, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    (tendsto_add_atTop_iff_nat N).mpr hu, ?_, (tendsto_add_atTop_iff_nat N).mpr hη⟩
  · have hunU : u (n + N) ∈ U := hN (n + N) (Nat.le_add_left N n)
    have heq_y : ψ₁ =ᶠ[𝓝 (u (n + N))] ψ₂ :=
      eventually_of_mem (hU_open.mem_nhds hunU) fun y hy ↦ hU_sub hy
    rw [← frechetSubdiff_congr_of_eventuallyEq heq_y]
    exact hmem (n + N)
  · have hval' : Tendsto (fun n ↦ (ψ₁ (u (n + N))).toReal) atTop (𝓝 (ψ₁ x).toReal) :=
      (tendsto_add_atTop_iff_nat N).mpr hval
    rw [← hx_eq]
    refine hval'.congr fun n ↦ ?_
    rw [hU_sub (hN (n + N) (Nat.le_add_left N n))]

/-- A differentiable function `f : ℝ → ℝ` with `L`-Lipschitz derivative `f'` has `L`-Lipschitz
first-order directional derivative. -/
theorem hasLipschitzIteratedDeriv1_real_of_deriv_bound {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hlip : ∀ x y : ℝ, |f' x - f' y| ≤ L * |x - y|) :
    Optimization.HasLipschitzIteratedDeriv f 1 L := by
  refine ⟨hL, fun x y h hh ↦ ?_⟩
  rw [Optimization.iteratedDirectionalDeriv_one, Optimization.iteratedDirectionalDeriv_one,
    (hf x).hasFDerivAt.fderiv, (hf y).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [← mul_sub, abs_mul, mul_comm]
  have hh' : |h| ≤ 1 := by simpa [Real.norm_eq_abs] using hh
  calc |f' x - f' y| * |h| ≤ (L * |x - y|) * 1 :=
        mul_le_mul (hlip x y) hh' (abs_nonneg h) (mul_nonneg hL (abs_nonneg _))
    _ = L * |x - y| := mul_one _

/-! ### Discrepancy 1: Iteration Index Range in Theorem 4.2 (Eq. (17)) -/

section Erratum1

/-- Gradient-bound constant `C_p^q` defined prior to Theorem 4.2 (Eq. (17), line 349). -/
@[expose, nolint defsWithUnderscore]
def erratum1GradConst (p q : ℕ) (L_p L_q M_p M_q C_x : ℝ) : ℝ :=
  max (((L_p + M_p) / (p.factorial : ℝ)) * C_x ^ ((p : ℤ) - (q : ℤ)) +
        (L_q + M_q) / (q.factorial : ℝ))
    ((L_p + M_p) / (p.factorial : ℝ) +
      ((L_q + M_q) / (q.factorial : ℝ)) * C_x ^ ((q : ℤ) - (p : ℤ)))

/-- Right-hand side of the global subgradient convergence rate Eq. (17) (line 368). -/
@[expose, nolint defsWithUnderscore]
def erratum1RateRhs (p q : ℕ) (L_p L_q M_p M_q C_x F_0 F_star : ℝ) (k : ℕ) : ℝ :=
  (erratum1GradConst p q L_p L_q M_p M_q C_x /
      (4 * ((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) ^
        ((min p q : ℝ) / ((p + q + 2 : ℕ) : ℝ))) *
    (((F_0 - F_star) ^ ((2 * min p q : ℝ) / ((p + q + 2 : ℕ) : ℝ))) /
      ((k : ℝ) ^ ((2 * min p q : ℝ) / ((p + q + 2 : ℕ) : ℝ))))

/-- Definitional unfolding of `erratum1RateRhs`. -/
theorem erratum1RateRhs_def (p q : ℕ) (L_p L_q M_p M_q C_x F_0 F_star : ℝ) (k : ℕ) :
    erratum1RateRhs p q L_p L_q M_p M_q C_x F_0 F_star k =
      (erratum1GradConst p q L_p L_q M_p M_q C_x /
          (4 * ((M_p - L_p) / ((p + 1).factorial : ℝ)) *
            ((M_q - L_q) / ((q + 1).factorial : ℝ))) ^
            ((min p q : ℝ) / ((p + q + 2 : ℕ) : ℝ))) *
        (((F_0 - F_star) ^ ((2 * min p q : ℝ) / ((p + q + 2 : ℕ) : ℝ))) /
          ((k : ℝ) ^ ((2 * min p q : ℝ) / ((p + q + 2 : ℕ) : ℝ)))) := rfl

/-- **Counterexample to Eq. (17) with index range `i = 0 : k - 1` (line 367)**:
On `E = ℝ` with `p = q = 1`, `f = 0`, `g = 0`, `ψ(t) = |t|`, `L_p = L_q = 1`, `M_p = M_q = 2`,
`x 0 = 1 / 100`, and `x (k + 1) = 0`, all standing assumptions and HO-DC conditions hold with
step bound `C_x = 1 / 100` and global minimum `F^* = 0`. At `k = 1`, the minimum over
`i ∈ {0}` equals `S_F(x 0) = 1`, exceeding the right-hand side `6 / 10` of Eq. (17). -/
theorem erratum1_theorem2_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 0
    let ψ : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
    let x : ℕ → ℝ := fun k ↦ match k with | 0 => 1 / 100 | _ + 1 => 0
    Assumption1 f ψ g 1 1 1 1 ∧
      IsHODCSequence f ψ g 1 1 2 2 x ∧
      (∀ k, ‖x (k + 1) - x k‖ ≤ 1 / 100) ∧
      Metric.infDist (0 : ℝ →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x 0)) = 1 ∧
      erratum1RateRhs 1 1 1 1 2 2 (1 / 100) (dcObj f ψ g (x 0)).toReal 0 1 = 6 / 10 ∧
      erratum1RateRhs 1 1 1 1 2 2 (1 / 100) (dcObj f ψ g (x 0)).toReal 0 1 <
        Metric.infDist (0 : ℝ →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x 0)) := by
  intro f g ψ x
  have hψ_lsc : LowerSemicontinuous ψ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    induction a with
    | bot =>
      have heq : ψ ⁻¹' Set.Ioi ⊥ = Set.univ := by ext t; simp [ψ, EReal.bot_lt_coe]
      rw [heq]; exact isOpen_univ
    | top =>
      have heq : ψ ⁻¹' Set.Ioi ⊤ = ∅ := by ext t; simp [ψ]
      rw [heq]; exact isOpen_empty
    | coe r =>
      have heq : ψ ⁻¹' Set.Ioi (r : EReal) = {t : ℝ | r < |t|} := by
        ext t; simp [ψ, EReal.coe_lt_coe_iff]
      rw [heq]; exact isOpen_lt continuous_const continuous_abs
  have hψ_conv : Convex ℝ {z : ℝ × ℝ | ψ z.1 ≤ (z.2 : EReal)} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb _
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, ψ, EReal.coe_le_coe_iff] at hz₁ hz₂ ⊢
    calc |a * z₁.1 + b * z₂.1| ≤ |a * z₁.1| + |b * z₂.1| := abs_add_le _ _
      _ = a * |z₁.1| + b * |z₂.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * z₁.2 + b * z₂.2 := by nlinarith
  have h_as1 : Assumption1 f ψ g 1 1 1 1 :=
    { hp := le_rfl, hq := le_rfl, hf_contDiff := contDiff_const,
      hf_convex := convexOn_const 0 convex_univ,
      hf_lip := hasLipschitzIteratedDeriv1_real_of_deriv_bound zero_le_one
        (fun t ↦ hasDerivAt_const t (0 : ℝ)) (fun _ _ ↦ by simp [abs_nonneg]),
      hg_contDiff := contDiff_const, hg_convex := convexOn_const 0 convex_univ,
      hg_lip := hasLipschitzIteratedDeriv1_real_of_deriv_bound zero_le_one
        (fun t ↦ hasDerivAt_const t (0 : ℝ)) (fun _ _ ↦ by simp [abs_nonneg]),
      hψ_ne_bot := fun _ ↦ EReal.coe_ne_bot _, hψ_lsc := hψ_lsc, hψ_convex := hψ_conv,
      hψ_dom_closed := by
        have heq : {t : ℝ | ψ t ≠ ⊤} = Set.univ := by ext t; simp [ψ, EReal.coe_ne_top]
        rw [heq]; exact isClosed_univ,
      h_sol := ⟨0, EReal.coe_ne_top _, fun y ↦ by
        simp only [dcObj_def, f, g, ψ, sub_self, EReal.coe_zero, zero_add, abs_zero]
        exact EReal.coe_nonneg.mpr (abs_nonneg y)⟩ }
  have hx_bound : ∀ k : ℕ, |x k| ≤ 1 / 100 := fun k ↦ by
    cases k with | zero => norm_num [x] | succ k => norm_num [x]
  have hm_eq : ∀ (k : ℕ) (y : ℝ),
      hoDcModel f ψ g 1 1 2 2 (x k) y = ((2 * (y - x k) ^ 2 + |y| : ℝ) : EReal) := fun k y ↦ by
    simp only [hoDcModel_def, hoDcSmoothModel_def, Optimization.highOrderTaylorPoly_def,
      Finset.Icc_self, Finset.sum_singleton, Optimization.iteratedDirectionalDeriv_one,
      fderiv_const_apply, zero_apply, f, g, ψ, Nat.factorial_one, Nat.cast_one, Real.norm_eq_abs]
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; norm_num; ring
  have hm_min : ∀ (k : ℕ) (y : ℝ),
      hoDcModel f ψ g 1 1 2 2 (x k) 0 ≤ hoDcModel f ψ g 1 1 2 2 (x k) y := fun k y ↦ by
    rw [hm_eq, hm_eq, EReal.coe_le_coe_iff]
    have hxk := abs_le.mp (hx_bound k)
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, abs_zero]; nlinarith [sq_nonneg y]
    · rw [abs_of_nonpos hy, abs_zero]; nlinarith [sq_nonneg y]
  have h_hodc : IsHODCSequence f ψ g 1 1 2 2 x := by
    refine ⟨EReal.coe_ne_top _, fun k ↦ ?_, fun k ↦ ?_⟩
    · change IsStationaryPoint (hoDcModel f ψ g 1 1 2 2 (x k)) 0
      exact isStationaryPoint_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (Filter.Eventually.of_forall (hm_min k))
    · change hoDcModel f ψ g 1 1 2 2 (x k) 0 ≤ dcObj f ψ g (x k)
      rw [← hoDcModel_self f ψ g 1 1 2 2 (x k)]; exact hm_min k (x k)
  have h_step : ∀ k, ‖x (k + 1) - x k‖ ≤ 1 / 100 := fun k ↦ by
    cases k with | zero => norm_num [x, Real.norm_eq_abs] | succ k => norm_num [x, Real.norm_eq_abs]
  have hsubdiff : VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x 0) =
      {ContinuousLinearMap.id ℝ ℝ} := by
    have heq : dcObj f ψ g =ᶠ[𝓝 (x 0)] fun t : ℝ ↦ ((id t : ℝ) : EReal) := by
      filter_upwards [Ioi_mem_nhds (by norm_num [x] : (0 : ℝ) < x 0)] with t ht
      simp only [dcObj_def, f, g, ψ, sub_self, EReal.coe_zero, zero_add, id_eq, abs_of_pos ht]
    rw [limitingSubdiff_congr_of_eventuallyEq heq,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiff_id.contDiffAt,
      fderiv_id]
  have h_infDist : Metric.infDist (0 : ℝ →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x 0)) = 1 := by
    rw [hsubdiff, Metric.infDist_singleton, dist_zero_left, ContinuousLinearMap.norm_id]
  have h_rhs :
      erratum1RateRhs 1 1 1 1 2 2 (1 / 100) (dcObj f ψ g (x 0)).toReal 0 1 = 6 / 10 := by
    have hF0 : (dcObj f ψ g (x 0)).toReal = 1 / 100 := by
      simp only [dcObj_def, f, g, ψ, x, sub_self, EReal.coe_zero, zero_add, EReal.toReal_coe]
      norm_num
    rw [hF0]
    simp only [erratum1RateRhs, erratum1GradConst, min_self, Nat.factorial_one,
      Nat.cast_one, sub_self, zpow_zero, mul_one, sub_zero, Real.one_rpow, div_one]
    have hbase : 4 * ((2 - 1) / ((1 + 1).factorial : ℝ)) *
        ((2 - 1) / ((1 + 1).factorial : ℝ)) = 1 := by norm_num
    have hexp : (2 : ℝ) / ((1 + 1 + 2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have hsqrt : ((1 / 100 : ℝ)) ^ ((1 : ℝ) / 2) = 1 / 10 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hbase, Real.one_rpow, div_one, hexp, hsqrt]; norm_num
  refine ⟨h_as1, h_hodc, h_step, h_infDist, h_rhs, ?_⟩
  rw [h_infDist, h_rhs]; norm_num

private lemma min_pow_grad_bound {p q : ℕ} {L_p L_q M_p M_q C_x d : ℝ}
    (hLp : 0 ≤ L_p) (hLq : 0 ≤ L_q) (hMp : 0 ≤ M_p) (hMq : 0 ≤ M_q)
    (hd0 : 0 ≤ d) (hdCx : d ≤ C_x) :
    ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p + ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q ≤
      erratum1GradConst p q L_p L_q M_p M_q C_x * d ^ min p q := by
  by_cases hqp : q ≤ p
  · have hpow : d ^ p = d ^ (p - q) * d ^ q := by rw [← pow_add, Nat.sub_add_cancel hqp]
    have hd_pow : d ^ (p - q) ≤ C_x ^ ((p : ℤ) - (q : ℤ)) := by
      have hz : ((p : ℤ) - (q : ℤ)) = ((p - q : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast]; exact pow_le_pow_left₀ hd0 hdCx (p - q)
    have hcoeff : ((L_p + M_p) / (p.factorial : ℝ)) * d ^ (p - q) +
        (L_q + M_q) / (q.factorial : ℝ) ≤ erratum1GradConst p q L_p L_q M_p M_q C_x := by
      refine le_trans ?_ (le_max_left _ _); gcongr
    rw [min_eq_right hqp]
    calc ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p + ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q
        = (((L_p + M_p) / (p.factorial : ℝ)) * d ^ (p - q) +
            (L_q + M_q) / (q.factorial : ℝ)) * d ^ q := by rw [hpow]; ring
      _ ≤ erratum1GradConst p q L_p L_q M_p M_q C_x * d ^ q :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hd0 q)
  · have hpq : p ≤ q := by omega
    have hpow : d ^ q = d ^ (q - p) * d ^ p := by rw [← pow_add, Nat.sub_add_cancel hpq]
    have hd_pow : d ^ (q - p) ≤ C_x ^ ((q : ℤ) - (p : ℤ)) := by
      have hz : ((q : ℤ) - (p : ℤ)) = ((q - p : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast]; exact pow_le_pow_left₀ hd0 hdCx (q - p)
    have hcoeff : (L_p + M_p) / (p.factorial : ℝ) +
        ((L_q + M_q) / (q.factorial : ℝ)) * d ^ (q - p) ≤
        erratum1GradConst p q L_p L_q M_p M_q C_x := by
      refine le_trans ?_ (le_max_right _ _); gcongr
    rw [min_eq_left hpq]
    calc ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p + ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q
        = ((L_p + M_p) / (p.factorial : ℝ) +
            ((L_q + M_q) / (q.factorial : ℝ)) * d ^ (q - p)) * d ^ p := by rw [hpow]; ring
      _ ≤ erratum1GradConst p q L_p L_q M_p M_q C_x * d ^ p :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hd0 p)

/-- Stationarity residual bound at `x (j + 1)` in terms of `‖x (j + 1) - x j‖ ^ min p q`
under a uniform step bound `C_x`. -/
theorem subgradient_bound_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q C_x : ℝ} {x : ℕ → E}
    (h_as1 : Assumption1 f ψ g p q L_p L_q)
    (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hstep : ∀ k, ‖x (k + 1) - x k‖ ≤ C_x) (j : ℕ) :
    Metric.infDist (0 : E →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x (j + 1))) ≤
      erratum1GradConst p q L_p L_q M_p M_q C_x * ‖x (j + 1) - x j‖ ^ min p q := by
  have hp := h_as1.hp
  have hq := h_as1.hq
  have hf_cd1 : ContDiff ℝ 1 f := h_as1.hf_contDiff.of_le (by exact_mod_cast hp)
  have hg_cd1 : ContDiff ℝ 1 g := h_as1.hg_contDiff.of_le (by exact_mod_cast hq)
  let ξ : E →L[ℝ] ℝ :=
    fderiv ℝ f (x (j + 1)) - fderiv ℝ g (x (j + 1)) -
      fderiv ℝ (hoDcSmoothModel f g p q M_p M_q (x j)) (x (j + 1))
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x (j + 1)) :=
    fderiv_sub_fderiv_hoDcSmoothModel_mem_limitingSubdiff_dcObj hp hq
      hf_cd1.contDiffAt hg_cd1.contDiffAt (hx.2.1 j)
  let d : ℝ := ‖x (j + 1) - x j‖
  have hf_tay := (h_as1.hf_lip.hasLipschitzIteratedFDeriv
    h_as1.hf_contDiff).norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp
      h_as1.hf_contDiff (x j) (x (j + 1))
  have hg_tay := (h_as1.hg_lip.hasLipschitzIteratedFDeriv
    h_as1.hg_contDiff).norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hq
      h_as1.hg_contDiff (x j) (x (j + 1))
  have hm_fd := (hasFDerivAt_hoDcSmoothModel hp hq M_p M_q (x := x j)
    h_as1.hf_contDiff.contDiffAt h_as1.hg_contDiff.contDiffAt (x (j + 1))).fderiv
  have hξ_split : ξ =
      (fderiv ℝ f (x (j + 1)) -
        fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly f p (x j) y) (x (j + 1))) -
      (fderiv ℝ g (x (j + 1)) -
        fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly g q (x j) y) (x (j + 1))) -
      (M_p / (p.factorial : ℝ) * d ^ (p - 1)) • innerSL ℝ (x (j + 1) - x j) -
      (M_q / (q.factorial : ℝ) * d ^ (q - 1)) • innerSL ℝ (x (j + 1) - x j) := by
    dsimp only [ξ]; rw [hm_fd]; abel
  have hpf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hqf : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hMp_pos : 0 < M_p := lt_of_le_of_lt h_as1.hf_lip.nonneg hMp
  have hMq_pos : 0 < M_q := lt_of_le_of_lt h_as1.hg_lip.nonneg hMq
  have hnorm_p : ‖(M_p / (p.factorial : ℝ) * d ^ (p - 1)) • innerSL ℝ (x (j + 1) - x j)‖ =
      (M_p / (p.factorial : ℝ)) * d ^ p := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hp]
  have hnorm_q : ‖(M_q / (q.factorial : ℝ) * d ^ (q - 1)) • innerSL ℝ (x (j + 1) - x j)‖ =
      (M_q / (q.factorial : ℝ)) * d ^ q := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hq]
  have hξ_bound : ‖ξ‖ ≤
      ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p + ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q := by
    rw [hξ_split]
    calc ‖fderiv ℝ f (x (j + 1)) -
            fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly f p (x j) y) (x (j + 1)) -
            (fderiv ℝ g (x (j + 1)) -
              fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly g q (x j) y) (x (j + 1))) -
            (M_p / (p.factorial : ℝ) * d ^ (p - 1)) • innerSL ℝ (x (j + 1) - x j) -
            (M_q / (q.factorial : ℝ) * d ^ (q - 1)) • innerSL ℝ (x (j + 1) - x j)‖
        ≤ ‖fderiv ℝ f (x (j + 1)) -
              fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly f p (x j) y) (x (j + 1)) -
              (fderiv ℝ g (x (j + 1)) -
                fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly g q (x j) y) (x (j + 1))) -
              (M_p / (p.factorial : ℝ) * d ^ (p - 1)) • innerSL ℝ (x (j + 1) - x j)‖ +
            ‖(M_q / (q.factorial : ℝ) * d ^ (q - 1)) • innerSL ℝ (x (j + 1) - x j)‖ :=
          norm_sub_le _ _
      _ ≤ (‖fderiv ℝ f (x (j + 1)) -
              fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly f p (x j) y) (x (j + 1)) -
              (fderiv ℝ g (x (j + 1)) -
                fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly g q (x j) y) (x (j + 1)))‖ +
            ‖(M_p / (p.factorial : ℝ) * d ^ (p - 1)) • innerSL ℝ (x (j + 1) - x j)‖) +
            ‖(M_q / (q.factorial : ℝ) * d ^ (q - 1)) • innerSL ℝ (x (j + 1) - x j)‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ ((‖fderiv ℝ f (x (j + 1)) -
              fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly f p (x j) y) (x (j + 1))‖ +
            ‖fderiv ℝ g (x (j + 1)) -
              fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly g q (x j) y) (x (j + 1))‖) +
            ‖(M_p / (p.factorial : ℝ) * d ^ (p - 1)) • innerSL ℝ (x (j + 1) - x j)‖) +
            ‖(M_q / (q.factorial : ℝ) * d ^ (q - 1)) • innerSL ℝ (x (j + 1) - x j)‖ :=
          add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
      _ ≤ ((L_p / (p.factorial : ℝ) * d ^ p + L_q / (q.factorial : ℝ) * d ^ q) +
            M_p / (p.factorial : ℝ) * d ^ p) + M_q / (q.factorial : ℝ) * d ^ q := by
          rw [hnorm_p, hnorm_q]
          exact add_le_add_left (add_le_add_left (add_le_add hf_tay hg_tay) _) _
      _ = ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p +
            ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q := by ring
  calc Metric.infDist (0 : E →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x (j + 1)))
      ≤ dist (0 : E →L[ℝ] ℝ) ξ := Metric.infDist_le_dist_of_mem hξ_mem
    _ = ‖ξ‖ := dist_zero_left ξ
    _ ≤ ((L_p + M_p) / (p.factorial : ℝ)) * d ^ p +
          ((L_q + M_q) / (q.factorial : ℝ)) * d ^ q := hξ_bound
    _ ≤ erratum1GradConst p q L_p L_q M_p M_q C_x * d ^ min p q :=
          min_pow_grad_bound h_as1.hf_lip.nonneg h_as1.hg_lip.nonneg
            hMp_pos.le hMq_pos.le (norm_nonneg _) (hstep j)

/-- Two-term real-valued descent inequality implied by `hoDcModel f ψ g p q M_p M_q y z ≤
dcObj f ψ g y` under `Assumption1`. -/
theorem two_term_descent_toReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q : ℝ} {y z : E}
    (h_as1 : Assumption1 f ψ g p q L_p L_q) (hψy : ψ y ≠ ⊤)
    (hdesc : hoDcModel f ψ g p q M_p M_q y z ≤ dcObj f ψ g y) :
    ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖z - y‖ ^ (p + 1) +
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖z - y‖ ^ (q + 1) ≤
      (dcObj f ψ g y).toReal - (dcObj f ψ g z).toReal := by
  have hmaj := sub_add_dcObj_le_hoDcModel (ψ := ψ) (M_p := M_p) (M_q := M_q)
    h_as1.hp h_as1.hq h_as1.hf_contDiff h_as1.hg_contDiff h_as1.hf_lip h_as1.hg_lip y z
  have hle := hmaj.trans hdesc
  have hFy_top : dcObj f ψ g y ≠ ⊤ := (dcObj_ne_top_iff f ψ g y).mpr hψy
  have hFz_bot : dcObj f ψ g z ≠ ⊥ := dcObj_ne_bot (h_as1.hψ_ne_bot z)
  have hFz_top : dcObj f ψ g z ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle
    exact hFy_top (top_le_iff.mp hle)
  have htoReal := EReal.toReal_le_toReal hle (by
    rw [← EReal.coe_toReal hFz_top hFz_bot, ← EReal.coe_add]; exact EReal.coe_ne_bot _) hFy_top
  rw [← EReal.coe_toReal hFz_top hFz_bot, ← EReal.coe_add, EReal.toReal_coe] at htoReal
  linarith

private lemma geom_descent_toReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q : ℝ} {y z : E}
    (h_as1 : Assumption1 f ψ g p q L_p L_q)
    (hMp : L_p < M_p) (hMq : L_q < M_q) (hψy : ψ y ≠ ⊤)
    (hdesc : hoDcModel f ψ g p q M_p M_q y z ≤ dcObj f ψ g y) :
    2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) *
      ‖z - y‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) ≤
      (dcObj f ψ g y).toReal - (dcObj f ψ g z).toReal := by
  let a : ℝ := (M_p - L_p) / ((p + 1).factorial : ℝ)
  let b : ℝ := (M_q - L_q) / ((q + 1).factorial : ℝ)
  let d : ℝ := ‖z - y‖
  have ha : 0 < a := div_pos (sub_pos.mpr hMp) (Nat.cast_pos.mpr (Nat.factorial_pos (p + 1)))
  have hb : 0 < b := div_pos (sub_pos.mpr hMq) (Nat.cast_pos.mpr (Nat.factorial_pos (q + 1)))
  have hd : 0 ≤ d := norm_nonneg _
  have hprod : (a * d ^ (p + 1)) * (b * d ^ (q + 1)) = (a * b) * d ^ (p + q + 2) := by
    have hexp : p + 1 + (q + 1) = p + q + 2 := by omega
    calc (a * d ^ (p + 1)) * (b * d ^ (q + 1))
        = (a * b) * (d ^ (p + 1) * d ^ (q + 1)) := by ring
      _ = (a * b) * d ^ (p + 1 + (q + 1)) := by rw [← pow_add]
      _ = (a * b) * d ^ (p + q + 2) := by rw [hexp]
  have hsqrt_pow : Real.sqrt (d ^ (p + q + 2)) = d ^ (((p + q + 2 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd]; ring_nf
  calc 2 * Real.sqrt (a * b) * d ^ (((p + q + 2 : ℕ) : ℝ) / 2)
      = 2 * (Real.sqrt (a * b) * Real.sqrt (d ^ (p + q + 2))) := by rw [hsqrt_pow]; ring
    _ = 2 * Real.sqrt ((a * b) * d ^ (p + q + 2)) := by
        rw [Real.sqrt_mul (mul_nonneg ha.le hb.le)]
    _ = 2 * Real.sqrt ((a * d ^ (p + 1)) * (b * d ^ (q + 1))) := by rw [hprod]
    _ ≤ a * d ^ (p + 1) + b * d ^ (q + 1) :=
        two_mul_sqrt_mul_le_add (by positivity) (by positivity)
    _ ≤ (dcObj f ψ g y).toReal - (dcObj f ψ g z).toReal :=
        two_term_descent_toReal h_as1 hψy hdesc

/-- **Sharp repair of Theorem 4.2 (Eq. (17), line 367)**:
Under `Assumption1` and Algorithm HO-DC with `M_p > L_p`, `M_q > L_q`, step bound
`‖x (k + 1) - x k‖ ≤ C_x`, and finite lower bound `F_star ≤ F(y)` on `dom ψ`, for every `1 ≤ k`
the minimum stationarity residual over `i ∈ Finset.Icc 1 k` (`i = 1, …, k`) satisfies
Eq. (17). -/
theorem erratum1_theorem2_repair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q C_x F_star : ℝ}
    {x : ℕ → E}
    (h_as1 : Assumption1 f ψ g p q L_p L_q)
    (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hstep : ∀ k, ‖x (k + 1) - x k‖ ≤ C_x)
    (hF_star : ∀ y : E, ψ y ≠ ⊤ → F_star ≤ (dcObj f ψ g y).toReal)
    {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 k).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
        (fun i ↦ Metric.infDist (0 : E →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x i))) ≤
      erratum1RateRhs p q L_p L_q M_p M_q C_x (dcObj f ψ g (x 0)).toReal F_star k := by
  let hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  let m : ℝ := (Finset.Icc 1 k).inf' hne
    (fun i ↦ Metric.infDist (0 : E →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x i)))
  let C : ℝ := erratum1GradConst p q L_p L_q M_p M_q C_x
  let s : ℕ := min p q
  let N : ℕ := p + q + 2
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : 1 ≤ s := le_min h_as1.hp h_as1.hq
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_nonneg : 0 ≤ m := Finset.le_inf' hne _ fun i _ ↦ Metric.infDist_nonneg
  have hC_nonneg : 0 ≤ C := by
    have hLp : 0 ≤ L_p := h_as1.hf_lip.nonneg
    have hLq : 0 ≤ L_q := h_as1.hg_lip.nonneg
    have hMp0 : 0 ≤ M_p := by linarith
    have hMq0 : 0 ≤ M_q := by linarith
    have hCx : 0 ≤ C_x := (norm_nonneg (x 1 - x 0)).trans (hstep 0)
    have hpf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hqf : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hterm : 0 ≤ ((L_p + M_p) / (p.factorial : ℝ)) * C_x ^ ((p : ℤ) - (q : ℤ)) +
        (L_q + M_q) / (q.factorial : ℝ) := by
      have : 0 ≤ C_x ^ ((p : ℤ) - (q : ℤ)) := zpow_nonneg hCx _
      positivity
    exact hterm.trans (le_max_left _ _)
  let a : ℝ := (M_p - L_p) / ((p + 1).factorial : ℝ)
  let b : ℝ := (M_q - L_q) / ((q + 1).factorial : ℝ)
  let K_desc : ℝ := 2 * Real.sqrt (a * b)
  have ha : 0 < a := div_pos (sub_pos.mpr hMp) (Nat.cast_pos.mpr (Nat.factorial_pos (p + 1)))
  have hb : 0 < b := div_pos (sub_pos.mpr hMq) (Nat.cast_pos.mpr (Nat.factorial_pos (q + 1)))
  have hK : 0 < K_desc := by positivity
  let α : ℝ := (N : ℝ) / (2 * (s : ℝ))
  let β : ℝ := (2 * (s : ℝ)) / (N : ℝ)
  have hα_pos : 0 < α := div_pos hN_pos (by positivity)
  have hβ_pos : 0 < β := div_pos (by positivity) hN_pos
  have hαβ : α * β = 1 := by dsimp only [α, β]; field_simp [hN_pos.ne', hs_pos.ne']
  have hj_bound : ∀ j ∈ Finset.range k,
      K_desc * m ^ α ≤ C ^ α * ((dcObj f ψ g (x j)).toReal - (dcObj f ψ g (x (j + 1))).toReal) := by
    intro j hj
    have hj1 : j + 1 ∈ Finset.Icc 1 k :=
      Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
    have hm_le : m ≤ C * ‖x (j + 1) - x j‖ ^ s :=
      (Finset.inf'_le _ hj1).trans (subgradient_bound_succ h_as1 hMp hMq hx hstep j)
    have hrpow := Real.rpow_le_rpow hm_nonneg hm_le hα_pos.le
    rw [Real.mul_rpow hC_nonneg (pow_nonneg (norm_nonneg _) s), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _),
      show (s : ℝ) * α = (N : ℝ) / 2 by dsimp only [α]; field_simp [hs_pos.ne']] at hrpow
    have hdesc := geom_descent_toReal h_as1 hMp hMq (hx.psi_ne_top j) (hx.2.2 j)
    calc K_desc * m ^ α ≤ K_desc * (C ^ α * ‖x (j + 1) - x j‖ ^ ((N : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hrpow hK.le
      _ = C ^ α * (K_desc * ‖x (j + 1) - x j‖ ^ ((N : ℝ) / 2)) := by ring
      _ ≤ C ^ α * ((dcObj f ψ g (x j)).toReal - (dcObj f ψ g (x (j + 1))).toReal) :=
          mul_le_mul_of_nonneg_left hdesc (Real.rpow_nonneg hC_nonneg α)
  have hsum_le : (k : ℝ) * (K_desc * m ^ α) ≤
      C ^ α * ((dcObj f ψ g (x 0)).toReal - (dcObj f ψ g (x k)).toReal) := by
    have hsum := Finset.sum_le_sum hj_bound
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun j ↦ (dcObj f ψ g (x j)).toReal) k] at hsum
    exact hsum
  have hFk_ge : F_star ≤ (dcObj f ψ g (x k)).toReal := hF_star (x k) (hx.psi_ne_top k)
  have hF0_ge : F_star ≤ (dcObj f ψ g (x 0)).toReal := hF_star (x 0) (hx.psi_ne_top 0)
  have hsum_Fstar : (k : ℝ) * (K_desc * m ^ α) ≤
      C ^ α * ((dcObj f ψ g (x 0)).toReal - F_star) :=
    hsum_le.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hC_nonneg α))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmα_le : m ^ α ≤ (C ^ α / K_desc) * (((dcObj f ψ g (x 0)).toReal - F_star) / (k : ℝ)) := by
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hK hk_pos)]; linarith
  have hm_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hm_nonneg α) hmα_le hβ_pos.le
  rw [← Real.rpow_mul hm_nonneg, hαβ, Real.rpow_one,
    Real.mul_rpow (div_nonneg (Real.rpow_nonneg hC_nonneg α) hK.le)
      (div_nonneg (sub_nonneg.mpr hF0_ge) hk_pos.le),
    Real.div_rpow (Real.rpow_nonneg hC_nonneg α) hK.le,
    ← Real.rpow_mul hC_nonneg, hαβ, Real.rpow_one,
    Real.div_rpow (sub_nonneg.mpr hF0_ge) hk_pos.le] at hm_rpow
  have hK_rpow : K_desc ^ β = (4 * a * b) ^ ((s : ℝ) / (N : ℝ)) := by
    have hK_eq : K_desc = (4 * a * b) ^ ((1 : ℝ) / 2) := by
      rw [show (4 : ℝ) * a * b = 2 ^ 2 * (a * b) by ring, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hK_eq, ← Real.rpow_mul (by positivity)]
    congr 1; dsimp only [β]; field_simp [hN_pos.ne']
  rw [hK_rpow] at hm_rpow
  dsimp only [m, C, a, b, s, N, β, erratum1RateRhs] at hm_rpow ⊢
  rw [Nat.cast_min] at hm_rpow ⊢
  exact hm_rpow

end Erratum1

/-! ### Discrepancy 3: Sufficient Regularization Threshold in Section 6 Line Search (line 577) -/

section Erratum3

/-- **Counterexample to the line-search sufficiency threshold in Section 6 (line 577)**:
Line 577 claims that `M_p^k ≥ γ + L_p^f` and `M_q^k ≥ γ + L_q^g` imply the adaptive descent
condition Eq. (30) (`F(x_{k+1}) ≤ F(x_k) - γ ‖x_{k+1} - x_k‖^{(p+q+2)/2}`) via Theorem 4.1
(Eq. (15)). For `p = q = 2`, `L_p = L_q = 1`, `γ = 1`, setting `M_p = γ + L_p = 2` and
`M_q = γ + L_q = 2` yields the Theorem 4.1 descent coefficient `1 / 3 < 1 = γ`. -/
theorem erratum3_adaptive_hodc_counterexample :
    let p : ℕ := 2
    let q : ℕ := 2
    let L_p : ℝ := 1
    let L_q : ℝ := 1
    let γ : ℝ := 1
    let M_p : ℝ := γ + L_p
    let M_q : ℝ := γ + L_q
    2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) = 1 / 3 ∧
      2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) < γ := by
  intro p q L_p L_q γ M_p M_q
  have hval : 2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
      ((M_q - L_q) / ((q + 1).factorial : ℝ))) = 1 / 3 := by
    dsimp only [M_p, M_q, L_p, L_q, γ, p, q]
    have hfact : ((2 + 1).factorial : ℝ) = 6 := by norm_num
    rw [hfact]
    have harg : ((1 + 1 - 1) / (6 : ℝ)) * ((1 + 1 - 1) / (6 : ℝ)) = (1 / 6 : ℝ) ^ 2 := by norm_num
    rw [harg, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hval, by rw [hval]; dsimp only [γ]; norm_num⟩

/-- **Sharp repair of the Section 6 sufficient regularization threshold (line 577)**:
Requiring `L_p + ((p + 1)! / 2) * γ ≤ M_p` and `L_q + ((q + 1)! / 2) * γ ≤ M_q` (for `0 ≤ γ`)
ensures that the Theorem 4.1 descent coefficient satisfies
`γ ≤ 2 * sqrt(((M_p - L_p) / (p + 1)!) * ((M_q - L_q) / (q + 1)!))`, and hence any step
satisfying `m_p^q(z; y) ≤ F(y)` unconditionally satisfies the adaptive descent inequality
Eq. (30). -/
theorem erratum3_adaptive_hodc_repair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q γ : ℝ}
    (h_as1 : Assumption1 f ψ g p q L_p L_q)
    (hγ : 0 ≤ γ)
    (hMp : L_p + (((p + 1).factorial : ℝ) / 2) * γ ≤ M_p)
    (hMq : L_q + (((q + 1).factorial : ℝ) / 2) * γ ≤ M_q) :
    γ ≤ 2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) ∧
      ∀ (y z : E), ψ y ≠ ⊤ → hoDcModel f ψ g p q M_p M_q y z ≤ dcObj f ψ g y →
        (dcObj f ψ g z).toReal ≤
          (dcObj f ψ g y).toReal - γ * ‖z - y‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (p + 1))
  have hq_pos : (0 : ℝ) < ((q + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (q + 1))
  have h1 : γ / 2 ≤ (M_p - L_p) / ((p + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hp_pos]; linarith
  have h2 : γ / 2 ≤ (M_q - L_q) / ((q + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hq_pos]; linarith
  have hγ2 : 0 ≤ γ / 2 := div_nonneg hγ zero_le_two
  have hrhs1 : 0 ≤ (M_p - L_p) / ((p + 1).factorial : ℝ) := hγ2.trans h1
  have hcoeff : γ ≤ 2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
      ((M_q - L_q) / ((q + 1).factorial : ℝ))) := by
    have hprod : (γ / 2) ^ 2 ≤ ((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) := by
      rw [sq]; exact mul_le_mul h1 h2 hγ2 hrhs1
    have hsqrt : γ / 2 ≤ Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
        ((M_q - L_q) / ((q + 1).factorial : ℝ))) := by
      rw [← Real.sqrt_sq hγ2]; exact Real.sqrt_le_sqrt hprod
    linarith
  refine ⟨hcoeff, fun y z hψy hdesc ↦ ?_⟩
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp only [zero_mul, sub_zero]
    have hsum := two_term_descent_toReal h_as1 hψy hdesc
    have ha_nonneg : 0 ≤ (M_p - L_p) / ((p + 1).factorial : ℝ) := le_trans (by norm_num) h1
    have hb_nonneg : 0 ≤ (M_q - L_q) / ((q + 1).factorial : ℝ) := le_trans (by norm_num) h2
    have hnonneg : 0 ≤ ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖z - y‖ ^ (p + 1) +
        ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖z - y‖ ^ (q + 1) := by positivity
    linarith
  · have hMp_lt : L_p < M_p := by nlinarith
    have hMq_lt : L_q < M_q := by nlinarith
    have hgeom := geom_descent_toReal h_as1 hMp_lt hMq_lt hψy hdesc
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (Real.rpow_nonneg (norm_nonneg (z - y)) (((p + q + 2 : ℕ) : ℝ) / 2))
    linarith

/-- **Finite line-search termination of Algorithm AHO-DC (Section 6, lines 566–577)**:
For any positive initial parameters `M_p0 > 0`, `M_q0 > 0`, and `γ > 0`, there exists a doubling
count `i : ℕ` such that `M_p = 2 ^ i * M_p0` and `M_q = 2 ^ i * M_q0` satisfy the repaired
threshold of `erratum3_adaptive_hodc_repair` and hence guarantee Eq. (30) for every
subproblem step satisfying Eq. (13). -/
theorem erratum3_adaptive_hodc_finite_termination {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p0 M_q0 γ : ℝ}
    (h_as1 : Assumption1 f ψ g p q L_p L_q)
    (hMp0 : 0 < M_p0) (hMq0 : 0 < M_q0) (hγ : 0 < γ) :
    ∃ i : ℕ,
      L_p + (((p + 1).factorial : ℝ) / 2) * γ ≤ 2 ^ i * M_p0 ∧
      L_q + (((q + 1).factorial : ℝ) / 2) * γ ≤ 2 ^ i * M_q0 ∧
      ∀ (y z : E), ψ y ≠ ⊤ →
        hoDcModel f ψ g p q (2 ^ i * M_p0) (2 ^ i * M_q0) y z ≤ dcObj f ψ g y →
        (dcObj f ψ g z).toReal ≤
          (dcObj f ψ g y).toReal - γ * ‖z - y‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) := by
  let T_p : ℝ := L_p + (((p + 1).factorial : ℝ) / 2) * γ
  let T_q : ℝ := L_q + (((q + 1).factorial : ℝ) / 2) * γ
  obtain ⟨i₁, hi₁⟩ := pow_unbounded_of_one_lt (T_p / M_p0) one_lt_two
  obtain ⟨i₂, hi₂⟩ := pow_unbounded_of_one_lt (T_q / M_q0) one_lt_two
  let i : ℕ := max i₁ i₂
  have hpow1 : (2 : ℝ) ^ i₁ ≤ (2 : ℝ) ^ i :=
    pow_le_pow_right₀ one_le_two (le_max_left i₁ i₂)
  have hpow2 : (2 : ℝ) ^ i₂ ≤ (2 : ℝ) ^ i :=
    pow_le_pow_right₀ one_le_two (le_max_right i₁ i₂)
  have hMp : T_p ≤ 2 ^ i * M_p0 := by rw [← div_le_iff₀ hMp0]; exact hi₁.le.trans hpow1
  have hMq : T_q ≤ 2 ^ i * M_q0 := by rw [← div_le_iff₀ hMq0]; exact hi₂.le.trans hpow2
  exact ⟨i, hMp, hMq, (erratum3_adaptive_hodc_repair h_as1 hγ.le hMp hMq).2⟩

end Erratum3

end Papers.arxiv_2401_05063
