module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Francois Glineur, Ion
   Necoara, "Proximal gradient methods with inexact oracle of degree q for composite
   optimization", arXiv:2401.10624, https://arxiv.org/abs/2401.10624. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, François Glineur, and Ion Necoara,
"Proximal gradient methods with inexact oracle of degree q for composite optimization",
arXiv:2401.10624 (arXiv:2401.10624v1), https://arxiv.org/abs/2401.10624 (Optimization Letters,
2024). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_10624/README.md.
-/

public import Papers.arxiv_2401_10624.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonconvex Convergence Analysis of the Inexact Proximal Gradient Method (I-PGM)

Global nonconvex convergence theory for the Inexact Proximal Gradient Method (I-PGM) on a real
Hilbert space `H` using an inexact first-order `(δ, L)`-oracle of degree `q ∈ [0, 2)`: one-step
sufficient descent, telescoping gradient-mapping bounds, polynomial-decay and constant-stepsize
complexity estimates, inexact zeroth-order oracle extensions, convex zeroth-order rigidity, and the
adaptive doubling scheme when a lower bound `f_inf` is unknown.

## Main declarations

* **One-step descent and telescoping bounds**:
  `Papers.arxiv_2401_10624.compositeObj_ipgmIter_succ_le`,
  `Papers.arxiv_2401_10624.sum_half_mul_norm_ipgm_gradMapping_sq_le`,
  `Papers.arxiv_2401_10624.sum_mul_norm_ipgm_gradMapping_sq_le`,
  `Papers.arxiv_2401_10624.exists_subgrad_sum_half_mul_norm_sq_le`,
  `Papers.arxiv_2401_10624.not_unhalved_sum_ipgm_gradMapping_sq_le_counterexample`.
* **Inexact zeroth-order extension and convex rigidity**:
  `Papers.arxiv_2401_10624.IsZerothInexactOracleOfDegree`,
  `Papers.arxiv_2401_10624.isZerothInexactOracleOfDegree_def`,
  `Papers.arxiv_2401_10624.isZerothInexactOracleOfDegree_iff`,
  `Papers.arxiv_2401_10624.sum_half_mul_norm_ipgm_gradMapping_sq_le_of_zerothInexact`,
  `Papers.arxiv_2401_10624.eq_of_convex_zerothInexact_pos_degree`.
* **Best-iterate gradient-mapping squared norm and power-sum inequalities**:
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_def`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_zero`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_nonneg`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le`,
  `Papers.arxiv_2401_10624.exists_mem_range_eq_minIpgmGradMappingSq`,
  `Papers.arxiv_2401_10624.one_sub_mul_rpow_le_sum_rpow_neg`,
  `Papers.arxiv_2401_10624.sum_rpow_neg_le_rpow_div_one_sub`.
* **Polynomial-decay and constant-stepsize convergence rates**:
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_poly_rate`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_degree_one_opt_rho`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_rho_eq_L`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho_expanded`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho`,
  `Papers.arxiv_2401_10624.not_minIpgmGradMappingSq_le_paper_col1_item2_counterexample`.
* **Adaptive doubling when `f_inf` is unknown**:
  `Papers.arxiv_2401_10624.exists_pow_two_mul_eps_ge_sub_inf`,
  `Papers.arxiv_2401_10624.adaptiveDelta_le_add_min_sub_inf`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2401.10624v1`):

* Section 4.1, Theorem 1 (`\label{th:2}`, lines 349–378):
  `Papers.arxiv_2401_10624.compositeObj_ipgmIter_succ_le`,
  `Papers.arxiv_2401_10624.sum_half_mul_norm_ipgm_gradMapping_sq_le`,
  `Papers.arxiv_2401_10624.sum_mul_norm_ipgm_gradMapping_sq_le`,
  `Papers.arxiv_2401_10624.exists_subgrad_sum_half_mul_norm_sq_le`, and
  `Papers.arxiv_2401_10624.not_unhalved_sum_ipgm_gradMapping_sq_le_counterexample`.
* Section 4.1, Theorem 2 (`\label{th:1}`, lines 382–434):
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq`,
  `Papers.arxiv_2401_10624.one_sub_mul_rpow_le_sum_rpow_neg`,
  `Papers.arxiv_2401_10624.sum_rpow_neg_le_rpow_div_one_sub`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_poly_rate`, and
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_degree_one_opt_rho`.
* Section 4.1, Corollary 1 (`\label{eq:col1}`, lines 444–478):
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_rho_eq_L`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho_expanded`,
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho`, and
  `Papers.arxiv_2401_10624.not_minIpgmGradMappingSq_le_paper_col1_item2_counterexample`.
* Section 4.1, Algorithm 2 (lines 493–520):
  `Papers.arxiv_2401_10624.exists_pow_two_mul_eps_ge_sub_inf` and
  `Papers.arxiv_2401_10624.adaptiveDelta_le_add_min_sub_inf`.
* Section 4.2, Remark 5 (lines 703–722):
  `Papers.arxiv_2401_10624.IsZerothInexactOracleOfDegree`,
  `Papers.arxiv_2401_10624.sum_half_mul_norm_ipgm_gradMapping_sq_le_of_zerothInexact`, and
  `Papers.arxiv_2401_10624.eq_of_convex_zerothInexact_pos_degree`.

## Formalization Notes

* In `\label{th:2}` (`\label{eq:th}`, lines 351–353) and the Remark 5 display (lines 712–714),
  the factor `1 / 2` on the left-hand sum `\sum_{j=0}^k (\alpha_j / 2) \|g_j + p_{j+1}\|^2`
  derived in the proof (lines 374–376) is omitted from the stated inequality.
  `Papers.arxiv_2401_10624.not_unhalved_sum_ipgm_gradMapping_sq_le_counterexample` exhibits a 1D
  quadratic refuting the un-halved bound (`1 > 1 / 2`), and the sharp factor `1 / 2` (equivalently,
  factor `2` on the right-hand side) is proved in
  `Papers.arxiv_2401_10624.sum_half_mul_norm_ipgm_gradMapping_sq_le` and
  `Papers.arxiv_2401_10624.sum_mul_norm_ipgm_gradMapping_sq_le`.
* In `\label{eq:col1}` item 2 (lines 457–461 and 472–476), substituting the optimal `ρ` into
  `2 q ρ Δ_0 / (k + 1)` omits the leading factor `q` from the first term of the middle numerator
  (printing `L^{(2-q)/2} (2 Δ_0)^{q/2} δ` instead of `q L^{(2-q)/2} (2 Δ_0)^{q/2} δ`, which sums
  with `(2 - q) δ L^{1 - q/2} (2 Δ_0)^{q/2}` to `2 L^{(2-q)/2} (2 Δ_0)^{q/2} δ`).
  `Papers.arxiv_2401_10624.not_minIpgmGradMappingSq_le_paper_col1_item2_counterexample` refutes
  the printed un-`q`-multiplied bound on a 1D `C^{1, 1/2}` objective at `q = 3 / 2`, and the
  repaired bound is proved in
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho_expanded` and
  `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2401_10624

/-! ### One-step sufficient descent and telescoping bounds -/

section NonconvexDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma compositeObj_ipgmIter_succ_le_of_quad_upper
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {α : ℕ → ℝ} {L_eff c : ℝ} {x₀ : H} {k : ℕ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hα_pos : ∀ j, 0 < α j) (hLeff_pos : 0 < L_eff) (hα_le : α k ≤ 1 / L_eff)
    (hquad : F (ipgmIter g h α x₀ (k + 1)) ≤
      F (ipgmIter g h α x₀ k) +
        ⟪g k (ipgmIter g h α x₀ k), ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k⟫_ℝ +
        (L_eff / 2) * ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ^ 2 + c) :
    TauCeti.compositeObj F h (ipgmIter g h α x₀ (k + 1)) ≤
      TauCeti.compositeObj F h (ipgmIter g h α x₀ k) -
        (α k / 2) * ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ ^ 2 + c := by
  set xk := ipgmIter g h α x₀ k; set xk1 := ipgmIter g h α x₀ (k + 1)
  set pk1 := ipgmSubgrad g h α x₀ k
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (ipgmSubgrad_mem_subdifferential g hh hlsc hconv x₀ (hα_pos k))
    (ipgmIter_ne_top g hh hlsc hconv hx₀ hα_pos k)
  change (h xk1).toReal + ⟪xk - xk1, pk1⟫_ℝ ≤ (h xk).toReal at hsub
  have hinner_p : ⟪xk - xk1, pk1⟫_ℝ = -⟪pk1, xk1 - xk⟫_ℝ := by
    rw [real_inner_comm, show xk - xk1 = -(xk1 - xk) by abel, inner_neg_right]
  have hinner_gp : ⟪g k xk + pk1, xk1 - xk⟫_ℝ = -(α k) * ‖g k xk + pk1‖ ^ 2 := by
    rw [ipgmIter_succ_sub_eq g h x₀ (hα_pos k).ne', real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hnorm_sq : ‖xk1 - xk‖ ^ 2 = (α k) ^ 2 * ‖g k xk + pk1‖ ^ 2 := by
    rw [norm_ipgmIter_succ_sub_eq g h x₀ (hα_pos k), mul_pow]
  have hinner_split : ⟪g k xk, xk1 - xk⟫_ℝ =
      ⟪g k xk + pk1, xk1 - xk⟫_ℝ - ⟪pk1, xk1 - xk⟫_ℝ := by
    rw [inner_add_left, add_sub_cancel_right]
  have hαL_le : L_eff * α k ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hα_le hLeff_pos.le
    rwa [mul_one_div_cancel hLeff_pos.ne'] at h1
  have hquad_term :
      -(α k) * ‖g k xk + pk1‖ ^ 2 + (L_eff / 2) * ((α k) ^ 2 * ‖g k xk + pk1‖ ^ 2) ≤
        -(α k / 2) * ‖g k xk + pk1‖ ^ 2 := by
    have : -α k + L_eff / 2 * (α k) ^ 2 ≤ -(α k / 2) := by nlinarith [hα_pos k]
    nlinarith [sq_nonneg ‖g k xk + pk1‖]
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  rw [hinner_p] at hsub; rw [hinner_split, hinner_gp, hnorm_sq] at hquad; linarith

/-- **One-step sufficient-descent inequality for I-PGM:** under Hilbert proximal hypotheses on `h`,
an inexact `(δ k, L k)`-oracle of degree `q` for `F` on `{x | h x ≠ ⊤}`, `0 < L k`, `0 < ρ`, and
`0 < α j` with `α k ≤ 1 / (L k + q * ρ)`, one step of I-PGM satisfies
`compositeObj F h x_{k+1} ≤ compositeObj F h x_k - (α k / 2) * ‖g k x_k + p_{k+1}‖ ^ 2 +
  (2 - q) * (δ k) ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))`. -/
theorem compositeObj_ipgmIter_succ_le
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {α δ L : ℕ → ℝ} {q ρ : ℝ} {x₀ : H} {k : ℕ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hα_pos : ∀ j, 0 < α j)
    (horacle : IsInexactOracleOfDegree F {x | h x ≠ ⊤} (δ k) (L k) q (g k))
    (hL_pos : 0 < L k) (hρ : 0 < ρ) (hα_le : α k ≤ 1 / (L k + q * ρ)) :
    TauCeti.compositeObj F h (ipgmIter g h α x₀ (k + 1)) ≤
      TauCeti.compositeObj F h (ipgmIter g h α x₀ k) -
        (α k / 2) * ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ ^ 2 +
        (2 - q) * (δ k) ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) :=
  compositeObj_ipgmIter_succ_le_of_quad_upper hh hlsc hconv hx₀ hα_pos
    (by linarith [mul_nonneg horacle.q_nonneg hρ.le]) hα_le
    (horacle.apply_le_quad_add hρ
      (ipgmIter_ne_top g hh hlsc hconv hx₀ hα_pos k)
      (ipgmIter_ne_top g hh hlsc hconv hx₀ hα_pos (k + 1)))

/-- **Telescoping gradient-mapping bound for I-PGM (halved-step form):** summing the one-step
descent inequality over `j = 0, …, k` when `f_inf` is a finite lower bound for `compositeObj F h`
on `{x | h x ≠ ⊤}` gives
`∑ j ∈ Finset.range (k + 1), (α j / 2) * ‖g j x_j + p_{j+1}‖ ^ 2 ≤
  compositeObj F h x₀ - f_inf + (∑ j ∈ Finset.range (k + 1), (2 - q) * (δ j) ^ (2 / (2 - q))) /
    (2 * ρ ^ (q / (2 - q)))`. -/
theorem sum_half_mul_norm_ipgm_gradMapping_sq_le
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {α δ L : ℕ → ℝ} {q ρ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (horacle : ∀ j, IsInexactOracleOfDegree F {x | h x ≠ ⊤} (δ j) (L j) q (g j))
    (hL_pos : ∀ j, 0 < L j) (hρ : 0 < ρ) (hα_pos : ∀ j, 0 < α j)
    (hα_le : ∀ j, α j ≤ 1 / (L j + q * ρ)) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (α j / 2) * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 ≤
      TauCeti.compositeObj F h x₀ - f_inf +
        (∑ j ∈ Finset.range (k + 1), (2 - q) * (δ j) ^ (2 / (2 - q))) /
          (2 * ρ ^ (q / (2 - q))) := by
  have htel : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
          (α j / 2) * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 ≤
        TauCeti.compositeObj F h x₀ - TauCeti.compositeObj F h (ipgmIter g h α x₀ n) +
          (∑ j ∈ Finset.range n, (2 - q) * (δ j) ^ (2 / (2 - q))) /
            (2 * ρ ^ (q / (2 - q))) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_div]
      linarith [compositeObj_ipgmIter_succ_le (k := m) hh hlsc hconv hx₀ hα_pos (horacle m)
        (hL_pos m) hρ (hα_le m)]
  linarith [htel (k + 1), hinf _ (ipgmIter_ne_top g hh hlsc hconv hx₀ hα_pos (k + 1))]

/-- **Telescoping gradient-mapping bound for I-PGM (doubled right-hand side):** equivalent
multiplied-by-2 form of `sum_half_mul_norm_ipgm_gradMapping_sq_le`. -/
theorem sum_mul_norm_ipgm_gradMapping_sq_le
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {α δ L : ℕ → ℝ} {q ρ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (horacle : ∀ j, IsInexactOracleOfDegree F {x | h x ≠ ⊤} (δ j) (L j) q (g j))
    (hL_pos : ∀ j, 0 < L j) (hρ : 0 < ρ) (hα_pos : ∀ j, 0 < α j)
    (hα_le : ∀ j, α j ≤ 1 / (L j + q * ρ)) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        α j * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 ≤
      2 * (TauCeti.compositeObj F h x₀ - f_inf) +
        (∑ j ∈ Finset.range (k + 1), (2 - q) * (δ j) ^ (2 / (2 - q))) /
          ρ ^ (q / (2 - q)) := by
  have h1 := sum_half_mul_norm_ipgm_gradMapping_sq_le hh hlsc hconv hx₀ hinf horacle hL_pos hρ
    hα_pos hα_le k
  have hlhs : 2 * (∑ j ∈ Finset.range (k + 1),
      (α j / 2) * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2) =
      ∑ j ∈ Finset.range (k + 1),
        α j * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : 2 * ((∑ j ∈ Finset.range (k + 1), (2 - q) * (δ j) ^ (2 / (2 - q))) /
      (2 * ρ ^ (q / (2 - q)))) =
      (∑ j ∈ Finset.range (k + 1), (2 - q) * (δ j) ^ (2 / (2 - q))) / ρ ^ (q / (2 - q)) := by
    field_simp [(Real.rpow_pos_of_pos hρ _).ne']
  linarith

/-- **Existential subgradient form of the I-PGM telescoping bound:** there exists a sequence of
limiting subgradients `p : ℕ → H` with `p j ∈ VariationalAnalysis.innerLimitingSubdiff h x_{j+1}`
for every `j` satisfying the halved-step telescoping inequality for every `k : ℕ`. -/
theorem exists_subgrad_sum_half_mul_norm_sq_le
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {α δ L : ℕ → ℝ} {q ρ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (horacle : ∀ j, IsInexactOracleOfDegree F {x | h x ≠ ⊤} (δ j) (L j) q (g j))
    (hL_pos : ∀ j, 0 < L j) (hρ : 0 < ρ) (hα_pos : ∀ j, 0 < α j)
    (hα_le : ∀ j, α j ≤ 1 / (L j + q * ρ)) :
    ∃ p : ℕ → H,
      (∀ j, p j ∈ VariationalAnalysis.innerLimitingSubdiff h (ipgmIter g h α x₀ (j + 1))) ∧
      ∀ k : ℕ,
        ∑ j ∈ Finset.range (k + 1),
            (α j / 2) * ‖g j (ipgmIter g h α x₀ j) + p j‖ ^ 2 ≤
          TauCeti.compositeObj F h x₀ - f_inf +
            (∑ j ∈ Finset.range (k + 1), (2 - q) * (δ j) ^ (2 / (2 - q))) /
              (2 * ρ ^ (q / (2 - q))) :=
  ⟨ipgmSubgrad g h α x₀,
    fun j ↦ ipgmSubgrad_mem_innerLimitingSubdiff g hh hlsc hconv x₀ (hα_pos j),
    fun k ↦ sum_half_mul_norm_ipgm_gradMapping_sq_le hh hlsc hconv hx₀ hinf horacle hL_pos hρ
      hα_pos hα_le k⟩

end NonconvexDescent

/-! ### Sharpness counterexample for the factor `1 / 2` in the telescoping bound -/

section CounterexampleFactorTwo

private lemma convex_epigraph_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    Convex ℝ {p : E × ℝ | (0 : E → EReal) p.1 ≤ p.2} := by
  intro p hp p' hp' a b ha hb _
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hp' ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hp')

/-- **Counterexample to the un-halved telescoping inequality:** on `EuclideanSpace ℝ (Fin 1)` with
`F x = (1 / 2) * ‖x‖ ^ 2`, `h = 0`, `f_inf = 0`, `q = 0`, `δ = 0`, `L = 1`, `ρ = 1`, `α = 1`,
exact gradient `g _ x = x`, `x₀ = e₀`, and `k = 0`, all nonconvex I-PGM hypotheses hold, yet for
every `p₁ ∈ VariationalAnalysis.innerLimitingSubdiff h x₁`, the un-halved bound fails (`1 > 1 / 2`).
-/
theorem not_unhalved_sum_ipgm_gradMapping_sq_le_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 1) → EReal := 0
    let f_inf : ℝ := 0
    let q : ℝ := 0
    let δ : ℕ → ℝ := fun _ ↦ 0
    let L : ℕ → ℝ := fun _ ↦ 1
    let ρ : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ 1
    let g : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} ∧ h x₀ ≠ ⊤ ∧
      (∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x) ∧
      (∀ j, IsInexactOracleOfDegree F {x | h x ≠ ⊤} (δ j) (L j) q (g j)) ∧
      (∀ j, 0 < L j) ∧ 0 < ρ ∧ (∀ j, 0 < α j) ∧ (∀ j, α j ≤ 1 / (L j + q * ρ)) ∧
      ∀ p₁ ∈ VariationalAnalysis.innerLimitingSubdiff h (ipgmIter g h α x₀ 1),
        ¬ (∑ j ∈ Finset.range 1,
            α j * ‖g j (ipgmIter g h α x₀ j) + p₁‖ ^ 2 ≤
          TauCeti.compositeObj F h x₀ - f_inf +
            (∑ j ∈ Finset.range 1, (2 - q) * (δ j) ^ (2 / (2 - q))) /
              (2 * ρ ^ (q / (2 - q)))) := by
  intro F h f_inf q δ L ρ α g x₀
  have horacle : ∀ j, IsInexactOracleOfDegree F {x | h x ≠ ⊤} (δ j) (L j) q (g j) := fun _ ↦ by
    refine ⟨le_rfl, zero_le_one, le_rfl, zero_lt_two, fun y _ x _ ↦ ?_⟩
    have h1 := norm_add_sq_real (x - y) y
    rw [sub_add_cancel, real_inner_comm] at h1
    simp only [F, g, δ, L, q, zero_mul, add_zero]; linarith
  have hnx₀ : ‖x₀‖ = 1 := by simp [x₀]
  refine ⟨TauCeti.isProper_coe (fun _ ↦ (0 : ℝ)), lowerSemicontinuous_const, convex_epigraph_zero,
    by simp [h],
    fun x _ ↦ by
      change (0 : ℝ) ≤ TauCeti.compositeObj F 0 x
      rw [TauCeti.compositeObj_zero_right]; dsimp only [F]; positivity,
    horacle, fun _ ↦ zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ by norm_num [α, L, q, ρ], ?_⟩
  intro p₁ hp₁ hle
  rw [innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph convex_epigraph_zero] at hp₁
  have hp₁_zero : p₁ = 0 := by
    have hdom : (0 : EuclideanSpace ℝ (Fin 1) → EReal) (ipgmIter g h α x₀ 1 + p₁) ≠ ⊤ := by simp
    have hneg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hp₁ hdom
    simp only [Pi.zero_apply, EReal.toReal_zero, zero_add, add_sub_cancel_left,
      innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hneg
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg p₁])
  have hobj0 : TauCeti.compositeObj F h x₀ = 1 / 2 := by
    change TauCeti.compositeObj F 0 x₀ = 1 / 2
    rw [TauCeti.compositeObj_zero_right]; simp [F, hnx₀]
  rw [hobj0] at hle
  simp only [Finset.sum_range_one, ipgmIter_zero, hp₁_zero, add_zero, g, α, f_inf, δ, q, ρ,
    sub_zero, hnx₀, one_pow, mul_one, zero_div, add_zero] at hle
  norm_num at hle

end CounterexampleFactorTwo

/-! ### Inexact zeroth-order extension and convex rigidity -/

section ZerothInexact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An *inexact zeroth- and first-order `(δ₀, δ, L)`-oracle of degree `q`* for `F : H → ℝ` on
`S : Set H` consists of an approximate value map `F₀ : H → ℝ` and gradient map `g : H → H` with
`0 ≤ δ₀`, `0 ≤ δ`, `0 ≤ L`, `0 ≤ q < 2`, `F₀ x - F x ≤ δ₀` for all `x ∈ S`, and
`F x - (F₀ y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q` for all `x, y ∈ S`. -/
def IsZerothInexactOracleOfDegree (F F₀ : H → ℝ) (S : Set H) (δ₀ δ L q : ℝ) (g : H → H) : Prop :=
  0 ≤ δ₀ ∧ 0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧ (∀ x ∈ S, F₀ x - F x ≤ δ₀) ∧
    ∀ y ∈ S, ∀ x ∈ S, F x - (F₀ y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

/-- Definitional unfolding of `Papers.arxiv_2401_10624.IsZerothInexactOracleOfDegree`. -/
theorem isZerothInexactOracleOfDegree_def (F F₀ : H → ℝ) (S : Set H) (δ₀ δ L q : ℝ) (g : H → H) :
    IsZerothInexactOracleOfDegree F F₀ S δ₀ δ L q g =
      (0 ≤ δ₀ ∧ 0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧ (∀ x ∈ S, F₀ x - F x ≤ δ₀) ∧
        ∀ y ∈ S, ∀ x ∈ S,
          F x - (F₀ y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2401_10624.IsZerothInexactOracleOfDegree`. -/
@[simp, grind =]
theorem isZerothInexactOracleOfDegree_iff {F F₀ : H → ℝ} {S : Set H} {δ₀ δ L q : ℝ} {g : H → H} :
    IsZerothInexactOracleOfDegree F F₀ S δ₀ δ L q g ↔
      0 ≤ δ₀ ∧ 0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧ (∀ x ∈ S, F₀ x - F x ≤ δ₀) ∧
        ∀ y ∈ S, ∀ x ∈ S,
          F x - (F₀ y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := Iff.rfl

/-- **Convex zeroth-order rigidity at positive degree `0 < q`:** if `y ∈ S` and the two-sided
inequality `0 ≤ F x - (F₀ y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q` holds for
all `x ∈ S`, then evaluating at `x = y` forces exact zeroth-order agreement `F y = F₀ y`. -/
theorem eq_of_convex_zerothInexact_pos_degree {F F₀ : H → ℝ} {S : Set H} {δ L q : ℝ} {g : H → H}
    {y : H} (hq0 : 0 < q) (hy : y ∈ S)
    (hbounds : ∀ x ∈ S,
      0 ≤ F x - (F₀ y + ⟪g y, x - y⟫_ℝ) ∧
        F x - (F₀ y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) :
    F y = F₀ y := by
  have ⟨hlow, hup⟩ := hbounds y hy
  simp only [sub_self, inner_zero_right, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Real.zero_rpow hq0.ne'] at hlow hup
  linarith

/-- **Telescoping bound for I-PGM with an inexact zeroth-order oracle:** adding per-step
zeroth-order error `δ₀ j` yields the additional `∑ j ∈ Finset.range (k + 1), δ₀ j` term on the
right-hand side of the halved-step telescoping inequality. -/
theorem sum_half_mul_norm_ipgm_gradMapping_sq_le_of_zerothInexact [CompleteSpace H]
    {F : H → ℝ} {F₀ : ℕ → H → ℝ} {g : ℕ → H → H} {h : H → EReal} {α δ₀ δ L : ℕ → ℝ}
    {q ρ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (horacle : ∀ j, IsZerothInexactOracleOfDegree F (F₀ j) {x | h x ≠ ⊤} (δ₀ j) (δ j) (L j) q (g j))
    (hL_pos : ∀ j, 0 < L j) (hρ : 0 < ρ) (hα_pos : ∀ j, 0 < α j)
    (hα_le : ∀ j, α j ≤ 1 / (L j + q * ρ)) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (α j / 2) * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 ≤
      TauCeti.compositeObj F h x₀ - f_inf +
        (∑ j ∈ Finset.range (k + 1), (2 - q) * (δ j) ^ (2 / (2 - q))) /
          (2 * ρ ^ (q / (2 - q))) +
        ∑ j ∈ Finset.range (k + 1), δ₀ j := by
  have hstep_le : ∀ m : ℕ,
      TauCeti.compositeObj F h (ipgmIter g h α x₀ (m + 1)) ≤
        TauCeti.compositeObj F h (ipgmIter g h α x₀ m) -
          (α m / 2) * ‖g m (ipgmIter g h α x₀ m) + ipgmSubgrad g h α x₀ m‖ ^ 2 +
          ((2 - q) * (δ m) ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) + δ₀ m) := fun m ↦ by
    rcases horacle m with ⟨_, hδ_nn, _, hq0, hq2, hF₀_le, hup⟩
    have hxm := ipgmIter_ne_top g hh hlsc hconv hx₀ hα_pos m
    have hxm1 := ipgmIter_ne_top g hh hlsc hconv hx₀ hα_pos (m + 1)
    have hquad : F (ipgmIter g h α x₀ (m + 1)) ≤
        F (ipgmIter g h α x₀ m) +
          ⟪g m (ipgmIter g h α x₀ m), ipgmIter g h α x₀ (m + 1) - ipgmIter g h α x₀ m⟫_ℝ +
          ((L m + q * ρ) / 2) * ‖ipgmIter g h α x₀ (m + 1) - ipgmIter g h α x₀ m‖ ^ 2 +
          ((2 - q) * (δ m) ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) + δ₀ m) := by
      linarith [hF₀_le _ hxm, hup _ hxm _ hxm1, inexactOracle_rpow_le_quad_add hδ_nn hρ hq0 hq2
        (ipgmIter g h α x₀ (m + 1)) (ipgmIter g h α x₀ m)]
    exact compositeObj_ipgmIter_succ_le_of_quad_upper hh hlsc hconv hx₀ hα_pos
      (by linarith [hL_pos m, mul_nonneg hq0 hρ.le]) (hα_le m) hquad
  have htel : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
          (α j / 2) * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 ≤
        TauCeti.compositeObj F h x₀ - TauCeti.compositeObj F h (ipgmIter g h α x₀ n) +
          (∑ j ∈ Finset.range n, (2 - q) * (δ j) ^ (2 / (2 - q))) /
            (2 * ρ ^ (q / (2 - q))) +
          ∑ j ∈ Finset.range n, δ₀ j := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_div]
      linarith [hstep_le m]
  linarith [htel (k + 1), hinf _ (ipgmIter_ne_top g hh hlsc hconv hx₀ hα_pos (k + 1))]

end ZerothInexact

/-! ### Minimum gradient-mapping squared norm and power-sum comparison inequalities -/

section MinGradAndPowerSums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Minimum squared gradient-mapping norm achieved over iterations `j ∈ {0, …, k}` of I-PGM:
`min_{0 ≤ j ≤ k} ‖g j (x_j) + p_{j+1}‖ ^ 2`. -/
def minIpgmGradMappingSq (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) : ℝ :=
  ((Finset.range (k + 1)).image
    (fun j ↦ ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2)).min' (by simp)

/-- Definitional unfolding of `Papers.arxiv_2401_10624.minIpgmGradMappingSq`. -/
theorem minIpgmGradMappingSq_def (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    minIpgmGradMappingSq g h α x₀ k =
      ((Finset.range (k + 1)).image
        (fun j ↦ ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2)).min' (by simp) := rfl

/-- At `k = 0`, `minIpgmGradMappingSq` equals `‖g 0 x₀ + ipgmSubgrad g h α x₀ 0‖ ^ 2`. -/
@[simp, grind =]
theorem minIpgmGradMappingSq_zero (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) :
    minIpgmGradMappingSq g h α x₀ 0 = ‖g 0 x₀ + ipgmSubgrad g h α x₀ 0‖ ^ 2 := by
  rw [minIpgmGradMappingSq_def]
  simp only [Nat.reduceAdd, Finset.range_one, Finset.image_singleton, Finset.min'_singleton,
    ipgmIter_zero]

/-- `minIpgmGradMappingSq g h α x₀ k` is nonnegative for every `k : ℕ`. -/
theorem minIpgmGradMappingSq_nonneg (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H)
    (k : ℕ) : 0 ≤ minIpgmGradMappingSq g h α x₀ k := by
  rw [minIpgmGradMappingSq_def]
  exact Finset.le_min' _ _ _ fun _ hy ↦ by rcases Finset.mem_image.1 hy with ⟨_, _, rfl⟩; positivity

/-- For every `j ≤ k`, `minIpgmGradMappingSq g h α x₀ k ≤ ‖g j x_j + p_{j+1}‖ ^ 2`. -/
theorem minIpgmGradMappingSq_le (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H)
    {j k : ℕ} (hjk : j ≤ k) :
    minIpgmGradMappingSq g h α x₀ k ≤
      ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hjk)))

/-- `minIpgmGradMappingSq g h α x₀ k` is attained at some index `j ∈ Finset.range (k + 1)`. -/
theorem exists_mem_range_eq_minIpgmGradMappingSq (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ)
    (x₀ : H) (k : ℕ) :
    ∃ j ∈ Finset.range (k + 1),
      ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 =
        minIpgmGradMappingSq g h α x₀ k := by
  rcases Finset.mem_image.1 (Finset.min'_mem
    ((Finset.range (k + 1)).image
      (fun j ↦ ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2)) (by simp)) with
    ⟨j, hj, hjeq⟩
  exact ⟨j, hj, hjeq⟩

end MinGradAndPowerSums

section PowerSums

/-- **Lower power-sum bound:** for `0 ≤ ζ < 1` and `k : ℕ`,
`(1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ) ≤ ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ (-ζ)`. -/
theorem one_sub_mul_rpow_le_sum_rpow_neg {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (k : ℕ) :
    (1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ) ≤ ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ (-ζ) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum_ge : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-ζ) ≤
      ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ (-ζ) := by
    have hconst : ∑ _j ∈ Finset.Icc 1 (k + 1), ((k : ℝ) + 1) ^ (-ζ) =
        ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-ζ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; push_cast; rfl
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (Finset.mem_Icc.1 hj).1
    rw [Real.rpow_neg hk1_pos.le, Real.rpow_neg hj_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hj_pos ζ)
      (Real.rpow_le_rpow hj_pos.le (by exact_mod_cast (Finset.mem_Icc.1 hj).2) hζ0)
  have hrpow : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-ζ) = ((k : ℝ) + 1) ^ (1 - ζ) := by
    rw [Real.rpow_sub hk1_pos, Real.rpow_one, Real.rpow_neg hk1_pos.le, div_eq_mul_inv]
  have : 0 < 1 - ζ := sub_pos.2 hζ1
  nlinarith [Real.rpow_pos_of_pos hk1_pos (1 - ζ)]

/-- **Upper power-sum bound:** for `0 ≤ ζ < 1` and `k : ℕ`,
`∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ (-ζ) ≤ ((k : ℝ) + 1) ^ (1 - ζ) / (1 - ζ)`. -/
theorem sum_rpow_neg_le_rpow_div_one_sub {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ (-ζ) ≤ ((k : ℝ) + 1) ^ (1 - ζ) / (1 - ζ) := by
  have h1z_pos : 0 < 1 - ζ := sub_pos.2 hζ1
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      Real.one_rpow]
    exact (le_div_iff₀ h1z_pos).2 (by linarith)
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    set a : ℝ := (m : ℝ) + 1; set b : ℝ := (m : ℝ) + 2
    have ha_pos : 0 < a := by positivity
    have hab : a < b := by dsimp [a, b]; linarith
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - ζ))
      (fun u ↦ (1 - ζ) * u ^ (1 - ζ - 1)) hab
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ha_pos.trans_le hu.1).ne')
      (fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hu.1).ne'))
    rw [show b - a = 1 by dsimp [a, b]; ring, div_one, show 1 - ζ - 1 = -ζ by ring] at hmv
    have hc_pos : 0 < c := ha_pos.trans hc.1
    have hb_pos : 0 < b := ha_pos.trans hab
    have hpow_ge : b ^ (-ζ) ≤ c ^ (-ζ) := by
      rw [Real.rpow_neg hb_pos.le, Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos ζ) (Real.rpow_le_rpow hc_pos.le hc.2.le hζ0)
    have hstep : b ^ (-ζ) ≤ (b ^ (1 - ζ) - a ^ (1 - ζ)) / (1 - ζ) := by
      rw [le_div_iff₀ h1z_pos, ← hmv, mul_comm]
      exact mul_le_mul_of_nonneg_left hpow_ge h1z_pos.le
    rw [sub_div] at hstep
    rw [show ((m + 2 : ℕ) : ℝ) = b by dsimp [b]; push_cast; rfl,
      show ((m + 1 : ℕ) : ℝ) + 1 = b by dsimp [b]; push_cast; ring]
    linarith

end PowerSums

/-! ### Polynomial-decay and constant-stepsize convergence rates -/

section ConvergenceRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sum_range_shift_rpow (e : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (((j : ℝ) + 1) ^ e) =
      ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ e :=
  Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le j),
      Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hj; omega),
      by have := Finset.mem_Icc.1 hj; omega⟩)
    (fun _ _ ↦ by push_cast; rfl)

private lemma self_div_rpow {x a : ℝ} (hx : 0 < x) : x / x ^ a = x ^ (1 - a) := by
  rw [Real.rpow_sub hx, Real.rpow_one]

/-- **Polynomial-decay convergence rate for I-PGM:** for constant curvature `L > 0`, polynomially
decaying oracle error `δ j = δ / (j + 1) ^ (β * (2 - q) / 2)`, stepsizes
`α j = 1 / ((L + q * ρ) * (j + 1) ^ ζ)` with `β, ζ ∈ [0, 1)`, `0 ≤ δ`, and `0 < ρ`,
`minIpgmGradMappingSq g h α x₀ k ≤
  2 * (L + q * ρ) * (compositeObj F h x₀ - f_inf) / ((1 - ζ) * (k + 1) ^ (1 - ζ)) +
  (2 - q) * (L + q * ρ) * δ ^ (2 / (2 - q)) /
    ((1 - ζ) * (1 - β) * ρ ^ (q / (2 - q)) * (k + 1) ^ (β - ζ))`. -/
theorem minIpgmGradMappingSq_le_poly_rate
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {L δ q ρ β ζ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (horacle : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤}
      (δ / ((j : ℝ) + 1) ^ (β * (2 - q) / 2)) L q (g j)) (k : ℕ) :
    let α : ℕ → ℝ := fun j ↦ 1 / ((L + q * ρ) * ((j : ℝ) + 1) ^ ζ)
    minIpgmGradMappingSq g h α x₀ k ≤
      2 * (L + q * ρ) * (TauCeti.compositeObj F h x₀ - f_inf) /
          ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) +
        (2 - q) * (L + q * ρ) * δ ^ (2 / (2 - q)) /
          ((1 - ζ) * (1 - β) * ρ ^ (q / (2 - q)) * ((k : ℝ) + 1) ^ (β - ζ)) := by
  intro α
  have h2q : 0 < 2 - q := (horacle 0).two_sub_q_pos
  have hLq_pos : 0 < L + q * ρ := by linarith [mul_nonneg (horacle 0).q_nonneg hρ.le]
  have hα_pos : ∀ j : ℕ, 0 < α j := fun j ↦
    one_div_pos.2 (mul_pos hLq_pos (Real.rpow_pos_of_pos (by positivity) ζ))
  have hα_le : ∀ j : ℕ, α j ≤ 1 / (L + q * ρ) := fun j ↦
    one_div_le_one_div_of_le hLq_pos (le_mul_of_one_le_right hLq_pos.le
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) hζ0))
  have hsum := sum_mul_norm_ipgm_gradMapping_sq_le hh hlsc hconv hx₀ hinf horacle
    (fun _ ↦ hL) hρ hα_pos hα_le k
  have hmin_le : minIpgmGradMappingSq g h α x₀ k * (∑ j ∈ Finset.range (k + 1), α j) ≤
      ∑ j ∈ Finset.range (k + 1),
        α j * ‖g j (ipgmIter g h α x₀ j) + ipgmSubgrad g h α x₀ j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm (minIpgmGradMappingSq g h α x₀ k) (α j)]
    exact mul_le_mul_of_nonneg_left
      (minIpgmGradMappingSq_le g h α x₀ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      (hα_pos j).le
  set Sζ : ℝ := ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ (-ζ)
  set Sβ : ℝ := ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ^ (-β)
  have hα_sum : ∑ j ∈ Finset.range (k + 1), α j = (1 / (L + q * ρ)) * Sζ := by
    have hterm : ∀ j : ℕ, α j = (1 / (L + q * ρ)) * ((j : ℝ) + 1) ^ (-ζ) := fun j ↦ by
      dsimp [α]; rw [Real.rpow_neg (by positivity), one_div, one_div, mul_inv]
    simp_rw [hterm, ← Finset.mul_sum, sum_range_shift_rpow]; rfl
  have hδ_sum : ∑ j ∈ Finset.range (k + 1),
      (2 - q) * (δ / ((j : ℝ) + 1) ^ (β * (2 - q) / 2)) ^ (2 / (2 - q)) =
      (2 - q) * δ ^ (2 / (2 - q)) * Sβ := by
    have hterm : ∀ j : ℕ,
        (2 - q) * (δ / ((j : ℝ) + 1) ^ (β * (2 - q) / 2)) ^ (2 / (2 - q)) =
          ((2 - q) * δ ^ (2 / (2 - q))) * ((j : ℝ) + 1) ^ (-β) := fun j ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [Real.div_rpow hδ (Real.rpow_nonneg hj_pos.le _), ← Real.rpow_mul hj_pos.le,
        show β * (2 - q) / 2 * (2 / (2 - q)) = β by field_simp [h2q.ne'],
        div_eq_mul_inv, ← Real.rpow_neg hj_pos.le]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_range_shift_rpow]; rfl
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1z_pos : 0 < 1 - ζ := sub_pos.2 hζ1; have h1b_pos : 0 < 1 - β := sub_pos.2 hβ1
  have hSζ_low := one_sub_mul_rpow_le_sum_rpow_neg hζ0 hζ1 k
  have hSβ_up := sum_rpow_neg_le_rpow_div_one_sub hβ0 hβ1 k
  have hSζ_pos : 0 < Sζ :=
    lt_of_lt_of_le (mul_pos h1z_pos (Real.rpow_pos_of_pos hk1_pos _)) hSζ_low
  have hbound1 : minIpgmGradMappingSq g h α x₀ k ≤
      (2 * (TauCeti.compositeObj F h x₀ - f_inf) +
        ((2 - q) * δ ^ (2 / (2 - q)) * Sβ) / ρ ^ (q / (2 - q))) /
        ((1 / (L + q * ρ)) * Sζ) := by
    rw [le_div_iff₀ (mul_pos (one_div_pos.2 hLq_pos) hSζ_pos), ← hα_sum, ← hδ_sum]
    exact hmin_le.trans hsum
  have hΔ_nn : 0 ≤ TauCeti.compositeObj F h x₀ - f_inf := sub_nonneg.2 (hinf x₀ hx₀)
  have hρ_pow_pos : 0 < ρ ^ (q / (2 - q)) := Real.rpow_pos_of_pos hρ _
  have hpart1 : 2 * (TauCeti.compositeObj F h x₀ - f_inf) / ((1 / (L + q * ρ)) * Sζ) ≤
      2 * (L + q * ρ) * (TauCeti.compositeObj F h x₀ - f_inf) /
        ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) := by
    rw [show 2 * (TauCeti.compositeObj F h x₀ - f_inf) / ((1 / (L + q * ρ)) * Sζ) =
        2 * (L + q * ρ) * (TauCeti.compositeObj F h x₀ - f_inf) / Sζ by
      field_simp [hLq_pos.ne', hSζ_pos.ne']]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos h1z_pos (Real.rpow_pos_of_pos hk1_pos _)) hSζ_low
  have hpart2 : ((2 - q) * δ ^ (2 / (2 - q)) * Sβ / ρ ^ (q / (2 - q))) /
      ((1 / (L + q * ρ)) * Sζ) ≤
      (2 - q) * (L + q * ρ) * δ ^ (2 / (2 - q)) /
        ((1 - ζ) * (1 - β) * ρ ^ (q / (2 - q)) * ((k : ℝ) + 1) ^ (β - ζ)) := by
    have hcoeff_nn : 0 ≤ (2 - q) * (L + q * ρ) * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q)) := by
      positivity
    have hratio : Sβ / Sζ ≤ 1 / ((1 - ζ) * (1 - β) * ((k : ℝ) + 1) ^ (β - ζ)) := by
      have h1 : Sβ / Sζ ≤
          (((k : ℝ) + 1) ^ (1 - β) / (1 - β)) / ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) :=
        (div_le_div_of_nonneg_right hSβ_up hSζ_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity)
            (mul_pos h1z_pos (Real.rpow_pos_of_pos hk1_pos _)) hSζ_low)
      refine h1.trans_eq ?_
      have hpow_comb : ((k : ℝ) + 1) ^ (1 - β) * ((k : ℝ) + 1) ^ (β - ζ) =
          ((k : ℝ) + 1) ^ (1 - ζ) := by rw [← Real.rpow_add hk1_pos]; congr 1; ring
      rw [div_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
      calc ((k : ℝ) + 1) ^ (1 - β) * ((1 - ζ) * (1 - β) * ((k : ℝ) + 1) ^ (β - ζ))
          = (1 - β) * ((1 - ζ) * (((k : ℝ) + 1) ^ (1 - β) * ((k : ℝ) + 1) ^ (β - ζ))) := by ring
        _ = (1 - β) * ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) := by rw [hpow_comb]
    rw [show ((2 - q) * δ ^ (2 / (2 - q)) * Sβ / ρ ^ (q / (2 - q))) / ((1 / (L + q * ρ)) * Sζ) =
        ((2 - q) * (L + q * ρ) * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q))) * (Sβ / Sζ) by
      field_simp [hLq_pos.ne', hSζ_pos.ne', hρ_pow_pos.ne']]
    refine (mul_le_mul_of_nonneg_left hratio hcoeff_nn).trans_eq ?_
    field_simp [hρ_pow_pos.ne', h1z_pos.ne', h1b_pos.ne',
      (Real.rpow_pos_of_pos hk1_pos (β - ζ)).ne']
  rw [add_div] at hbound1; linarith

/-- **Degree `q = 1` polynomial-decay rate with optimal `ρ`:** specializing the polynomial-decay
rate to `q = 1` and choosing `ρ = δ * √L / √(2 * Δ₀ * (1 - β)) * (k + 1) ^ ((1 - β) / 2)` for
`Δ₀ = compositeObj F h x₀ - f_inf > 0` and `δ > 0` gives the three-term bound
`2 * L * Δ₀ / ((1 - ζ) * (k + 1) ^ (1 - ζ)) +
  2 * δ * √(2 * L * Δ₀) / ((1 - ζ) * √(1 - β) * (k + 1) ^ ((1 + β) / 2 - ζ)) +
  δ ^ 2 / ((1 - ζ) * (1 - β) * (k + 1) ^ (β - ζ))`. -/
theorem minIpgmGradMappingSq_le_degree_one_opt_rho
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {L δ β ζ f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hL : 0 < L) (hδ : 0 < δ) (hΔ : 0 < TauCeti.compositeObj F h x₀ - f_inf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (horacle : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤}
      (δ / ((j : ℝ) + 1) ^ (β * (2 - 1) / 2)) L 1 (g j)) (k : ℕ) :
    let Δ₀ : ℝ := TauCeti.compositeObj F h x₀ - f_inf
    let ρ : ℝ := (δ * Real.sqrt L / Real.sqrt (2 * Δ₀ * (1 - β))) *
      ((k : ℝ) + 1) ^ ((1 - β) / 2)
    let α : ℕ → ℝ := fun j ↦ 1 / ((L + 1 * ρ) * ((j : ℝ) + 1) ^ ζ)
    minIpgmGradMappingSq g h α x₀ k ≤
      2 * L * Δ₀ / ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) +
        2 * δ * Real.sqrt (2 * L * Δ₀) /
          (((1 - ζ) * Real.sqrt (1 - β)) * ((k : ℝ) + 1) ^ ((1 + β) / 2 - ζ)) +
        δ ^ 2 / ((1 - ζ) * (1 - β) * ((k : ℝ) + 1) ^ (β - ζ)) := by
  intro Δ₀ ρ α
  have h1z : 0 < 1 - ζ := sub_pos.2 hζ1; have h1b : 0 < 1 - β := sub_pos.2 hβ1
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  refine (minIpgmGradMappingSq_le_poly_rate hh hlsc hconv hx₀ hinf hL hδ.le hρ_pos hβ0 hβ1
    hζ0 hζ1 horacle k).trans_eq ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, div_one, Real.rpow_two, Real.rpow_one, one_mul,
    one_mul]
  have hpow1 : ((k : ℝ) + 1) ^ ((1 - β) / 2) * ((k : ℝ) + 1) ^ ((1 + β) / 2 - ζ) =
      ((k : ℝ) + 1) ^ (1 - ζ) := by rw [← Real.rpow_add hk1]; congr 1; ring
  have hpow2 : ((k : ℝ) + 1) ^ ((1 - β) / 2) * ((k : ℝ) + 1) ^ (β - ζ) =
      ((k : ℝ) + 1) ^ ((1 + β) / 2 - ζ) := by rw [← Real.rpow_add hk1]; congr 1; ring
  have hsqrt_prod : Real.sqrt (2 * Δ₀ * (1 - β)) = Real.sqrt (2 * Δ₀) * Real.sqrt (1 - β) :=
    Real.sqrt_mul (by positivity) (1 - β)
  have hsqrt_2LΔ : Real.sqrt (2 * L * Δ₀) = Real.sqrt L * Real.sqrt (2 * Δ₀) := by
    rw [show 2 * L * Δ₀ = L * (2 * Δ₀) by ring, Real.sqrt_mul hL.le]
  have hs1 : Real.sqrt (2 * Δ₀) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs2 : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.2 h1b).ne'
  have hp1 : ((k : ℝ) + 1) ^ ((1 - β) / 2) ≠ 0 := (Real.rpow_pos_of_pos hk1 _).ne'
  have hp3 : ((k : ℝ) + 1) ^ ((1 + β) / 2 - ζ) ≠ 0 := (Real.rpow_pos_of_pos hk1 _).ne'
  have hmid1 : 2 * ρ * Δ₀ / ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) =
      δ * Real.sqrt (2 * L * Δ₀) /
        (((1 - ζ) * Real.sqrt (1 - β)) * ((k : ℝ) + 1) ^ ((1 + β) / 2 - ζ)) := by
    dsimp [ρ]; rw [hsqrt_prod, hsqrt_2LΔ, ← hpow1]
    field_simp [hs1, hs2, h1z.ne', hp1, hp3]
    nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Δ₀)]
  have hmid2 : L * δ ^ 2 / ((1 - ζ) * (1 - β) * ρ * ((k : ℝ) + 1) ^ (β - ζ)) =
      δ * Real.sqrt (2 * L * Δ₀) /
        (((1 - ζ) * Real.sqrt (1 - β)) * ((k : ℝ) + 1) ^ ((1 + β) / 2 - ζ)) := by
    dsimp [ρ]; rw [hsqrt_prod, hsqrt_2LΔ, div_eq_div_iff (by positivity) (by positivity)]
    have hcancel : (1 - ζ) * (1 - β) * (δ * Real.sqrt L / (Real.sqrt (2 * Δ₀) * Real.sqrt (1 - β)) *
          ((k : ℝ) + 1) ^ ((1 - β) / 2)) * ((k : ℝ) + 1) ^ (β - ζ) =
        (1 - ζ) * Real.sqrt (1 - β) * (δ * Real.sqrt L / Real.sqrt (2 * Δ₀)) *
          ((k : ℝ) + 1) ^ ((1 + β) / 2 - ζ) := by
      rw [← hpow2]; field_simp [hs1, hs2]; nlinarith [Real.mul_self_sqrt h1b.le]
    rw [hcancel]; field_simp [hs1]; nlinarith [Real.mul_self_sqrt hL.le]
  rw [show 2 * (L + ρ) * Δ₀ / ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) =
      2 * L * Δ₀ / ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) +
        2 * ρ * Δ₀ / ((1 - ζ) * ((k : ℝ) + 1) ^ (1 - ζ)) by ring,
    show (L + ρ) * δ ^ 2 / ((1 - ζ) * (1 - β) * ρ * ((k : ℝ) + 1) ^ (β - ζ)) =
      L * δ ^ 2 / ((1 - ζ) * (1 - β) * ρ * ((k : ℝ) + 1) ^ (β - ζ)) +
        δ ^ 2 / ((1 - ζ) * (1 - β) * ((k : ℝ) + 1) ^ (β - ζ)) by
      field_simp [h1z.ne', h1b.ne', hρ_pos.ne', (Real.rpow_pos_of_pos hk1 (β - ζ)).ne'],
    hmid1, hmid2]; ring

/-- **Constant-stepsize I-PGM convergence rate with `ρ = L` (`0 ≤ q < 2`):** taking `ζ = β = 0`
and `ρ = L` yields stepsize `α = 1 / (L + q * L)` and
`minIpgmGradMappingSq g h α x₀ k ≤
  2 * (q + 1) * L * Δ₀ / (k + 1) + (q + 1) * (2 - q) * L ^ ((2 - 2 * q) / (2 - q)) *
    δ ^ (2 / (2 - q))`. -/
theorem minIpgmGradMappingSq_le_const_step_rho_eq_L
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {L δ q f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hL : 0 < L) (hδ : 0 ≤ δ)
    (horacle : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q (g j)) (k : ℕ) :
    let Δ₀ : ℝ := TauCeti.compositeObj F h x₀ - f_inf
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * L)
    minIpgmGradMappingSq g h α x₀ k ≤
      2 * (q + 1) * L * Δ₀ / ((k : ℝ) + 1) +
        (q + 1) * (2 - q) * L ^ ((2 - 2 * q) / (2 - q)) * δ ^ (2 / (2 - q)) := by
  intro Δ₀ α
  have h2q : 0 < 2 - q := (horacle 0).two_sub_q_pos
  have hbase := minIpgmGradMappingSq_le_poly_rate (β := 0) (ζ := 0) (ρ := L)
    hh hlsc hconv hx₀ hinf hL hδ hL le_rfl zero_lt_one le_rfl zero_lt_one
    (fun j ↦ by simpa only [zero_mul, zero_div, Real.rpow_zero, div_one] using horacle j) k
  rw [show (fun j : ℕ ↦ (1 : ℝ) / ((L + q * L) * ((j : ℝ) + 1) ^ (0 : ℝ))) = α from
    funext fun _ ↦ by simp [α]] at hbase
  refine hbase.trans_eq ?_
  simp only [sub_zero, one_mul, Real.rpow_one, Real.rpow_zero, mul_one]
  have hLpow : L / L ^ (q / (2 - q)) = L ^ ((2 - 2 * q) / (2 - q)) := by
    rw [self_div_rpow hL]; congr 1; field_simp [h2q.ne']; ring
  rw [show 2 * (L + q * L) * Δ₀ / ((k : ℝ) + 1) = 2 * (q + 1) * L * Δ₀ / ((k : ℝ) + 1) by ring,
    show (2 - q) * (L + q * L) * δ ^ (2 / (2 - q)) / L ^ (q / (2 - q)) =
      (q + 1) * (2 - q) * (L / L ^ (q / (2 - q))) * δ ^ (2 / (2 - q)) by ring, hLpow]

/-- **Constant-stepsize I-PGM convergence rate with optimal `ρ` (`0 ≤ q < 2`, expanded middle
term):** for fixed horizon `k`, `0 < L`, `0 < δ`, `0 < Δ₀`, and
`ρ = L ^ ((2 - q) / 2) * δ / (2 * Δ₀) ^ ((2 - q) / 2) * (k + 1) ^ ((2 - q) / 2)`,
`minIpgmGradMappingSq g h α x₀ k ≤
  2 * L * Δ₀ / (k + 1) +
  (q * L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ +
    (2 - q) * δ * L ^ (1 - q / 2) * (2 * Δ₀) ^ (q / 2)) / (k + 1) ^ (q / 2) +
  q * (2 - q) * δ ^ 2 * L ^ (1 - q) * (2 * Δ₀) ^ (q - 1) / (k + 1) ^ (q - 1)`. -/
theorem minIpgmGradMappingSq_le_const_step_opt_rho_expanded
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {L δ q f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hL : 0 < L) (hδ : 0 < δ) (hΔ : 0 < TauCeti.compositeObj F h x₀ - f_inf)
    (horacle : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q (g j)) (k : ℕ) :
    let Δ₀ : ℝ := TauCeti.compositeObj F h x₀ - f_inf
    let ρ : ℝ := L ^ ((2 - q) / 2) * δ / (2 * Δ₀) ^ ((2 - q) / 2) *
      ((k : ℝ) + 1) ^ ((2 - q) / 2)
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    minIpgmGradMappingSq g h α x₀ k ≤
      2 * L * Δ₀ / ((k : ℝ) + 1) +
        (q * L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ +
          (2 - q) * δ * L ^ (1 - q / 2) * (2 * Δ₀) ^ (q / 2)) / ((k : ℝ) + 1) ^ (q / 2) +
        q * (2 - q) * δ ^ 2 * L ^ (1 - q) * (2 * Δ₀) ^ (q - 1) / ((k : ℝ) + 1) ^ (q - 1) := by
  intro Δ₀ ρ α
  have h2q : 0 < 2 - q := (horacle 0).two_sub_q_pos
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2Δ : 0 < 2 * Δ₀ := by positivity
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hbase := minIpgmGradMappingSq_le_poly_rate (β := 0) (ζ := 0) (ρ := ρ)
    hh hlsc hconv hx₀ hinf hL hδ.le hρ_pos le_rfl zero_lt_one le_rfl zero_lt_one
    (fun j ↦ by simpa only [zero_mul, zero_div, Real.rpow_zero, div_one] using horacle j) k
  rw [show (fun j : ℕ ↦ (1 : ℝ) / ((L + q * ρ) * ((j : ℝ) + 1) ^ (0 : ℝ))) = α from
    funext fun _ ↦ by simp [α]] at hbase
  refine hbase.trans_eq ?_
  simp only [sub_zero, one_mul, Real.rpow_one, Real.rpow_zero, mul_one]
  have hρ_pow : ∀ e : ℝ, ρ ^ e =
      L ^ ((2 - q) / 2 * e) * δ ^ e / (2 * Δ₀) ^ ((2 - q) / 2 * e) *
        ((k : ℝ) + 1) ^ ((2 - q) / 2 * e) := fun e ↦ by
    dsimp [ρ]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hδ.le,
      ← Real.rpow_mul hL.le, ← Real.rpow_mul h2Δ.le, ← Real.rpow_mul hk1.le]
  have hterm_t2 : 2 * q * ρ * Δ₀ / ((k : ℝ) + 1) =
      q * L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ / ((k : ℝ) + 1) ^ (q / 2) := by
    dsimp [ρ]
    have hΔ_pow : (2 * Δ₀) / (2 * Δ₀) ^ ((2 - q) / 2) = (2 * Δ₀) ^ (q / 2) := by
      rw [self_div_rpow h2Δ]; congr 1; ring
    have hk_pow : ((k : ℝ) + 1) ^ ((2 - q) / 2) / ((k : ℝ) + 1) =
        (((k : ℝ) + 1) ^ (q / 2))⁻¹ := by
      rw [← Real.rpow_neg hk1.le, show ((k : ℝ) + 1) ^ ((2 - q) / 2) / ((k : ℝ) + 1) =
        ((k : ℝ) + 1) ^ ((2 - q) / 2) / ((k : ℝ) + 1) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hk1]; congr 1; ring
    calc 2 * q * (L ^ ((2 - q) / 2) * δ / (2 * Δ₀) ^ ((2 - q) / 2) *
              ((k : ℝ) + 1) ^ ((2 - q) / 2)) * Δ₀ / ((k : ℝ) + 1)
        = q * L ^ ((2 - q) / 2) * ((2 * Δ₀) / (2 * Δ₀) ^ ((2 - q) / 2)) * δ *
            (((k : ℝ) + 1) ^ ((2 - q) / 2) / ((k : ℝ) + 1)) := by ring
      _ = q * L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ * (((k : ℝ) + 1) ^ (q / 2))⁻¹ := by
          rw [hΔ_pow, hk_pow]
      _ = q * L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ / ((k : ℝ) + 1) ^ (q / 2) :=
          (div_eq_mul_inv _ _).symm
  have hterm_t3 : (2 - q) * L * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q)) =
      (2 - q) * δ * L ^ (1 - q / 2) * (2 * Δ₀) ^ (q / 2) / ((k : ℝ) + 1) ^ (q / 2) := by
    rw [hρ_pow (q / (2 - q)), show (2 - q) / 2 * (q / (2 - q)) = q / 2 by field_simp [h2q.ne']]
    have hδ_comb : δ ^ (2 / (2 - q)) / δ ^ (q / (2 - q)) = δ := by
      rw [← Real.rpow_sub hδ, show 2 / (2 - q) - q / (2 - q) = 1 by field_simp [h2q.ne'],
        Real.rpow_one]
    calc (2 - q) * L * δ ^ (2 / (2 - q)) /
            (L ^ (q / 2) * δ ^ (q / (2 - q)) / (2 * Δ₀) ^ (q / 2) * ((k : ℝ) + 1) ^ (q / 2))
        = (2 - q) * (δ ^ (2 / (2 - q)) / δ ^ (q / (2 - q))) * (L / L ^ (q / 2)) *
            (2 * Δ₀) ^ (q / 2) / ((k : ℝ) + 1) ^ (q / 2) := by
          field_simp [(Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos hδ _).ne',
            (Real.rpow_pos_of_pos h2Δ _).ne', (Real.rpow_pos_of_pos hk1 _).ne']
      _ = (2 - q) * δ * L ^ (1 - q / 2) * (2 * Δ₀) ^ (q / 2) / ((k : ℝ) + 1) ^ (q / 2) := by
          rw [hδ_comb, self_div_rpow hL]
  have hterm_t4 : (2 - q) * (q * ρ) * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q)) =
      q * (2 - q) * δ ^ 2 * L ^ (1 - q) * (2 * Δ₀) ^ (q - 1) / ((k : ℝ) + 1) ^ (q - 1) := by
    have hρ_comb : ρ / ρ ^ (q / (2 - q)) = ρ ^ ((2 - 2 * q) / (2 - q)) := by
      rw [self_div_rpow hρ_pos]; congr 1; field_simp [h2q.ne']; ring
    have he1 : (2 - q) / 2 * ((2 - 2 * q) / (2 - q)) = 1 - q := by field_simp [h2q.ne']
    have hδ_comb : δ ^ (2 / (2 - q)) * δ ^ ((2 - 2 * q) / (2 - q)) = δ ^ 2 := by
      rw [← Real.rpow_add hδ,
        show 2 / (2 - q) + (2 - 2 * q) / (2 - q) = 2 by field_simp [h2q.ne']; ring, Real.rpow_two]
    have h2Δ_neg : ((2 * Δ₀) ^ (1 - q))⁻¹ = (2 * Δ₀) ^ (q - 1) := by
      rw [← Real.rpow_neg h2Δ.le]; congr 1; ring
    have hk_neg : ((k : ℝ) + 1) ^ (1 - q) = (((k : ℝ) + 1) ^ (q - 1))⁻¹ := by
      rw [← Real.rpow_neg hk1.le]; congr 1; ring
    calc (2 - q) * (q * ρ) * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q))
        = q * (2 - q) * (δ ^ (2 / (2 - q)) * (ρ / ρ ^ (q / (2 - q)))) := by ring
      _ = q * (2 - q) * (δ ^ (2 / (2 - q)) * (L ^ (1 - q) * δ ^ ((2 - 2 * q) / (2 - q)) /
            (2 * Δ₀) ^ (1 - q) * ((k : ℝ) + 1) ^ (1 - q))) := by rw [hρ_comb, hρ_pow, he1]
      _ = q * (2 - q) * (δ ^ (2 / (2 - q)) * δ ^ ((2 - 2 * q) / (2 - q))) * L ^ (1 - q) *
            ((2 * Δ₀) ^ (1 - q))⁻¹ * ((k : ℝ) + 1) ^ (1 - q) := by rw [div_eq_mul_inv]; ring
      _ = q * (2 - q) * δ ^ 2 * L ^ (1 - q) * (2 * Δ₀) ^ (q - 1) / ((k : ℝ) + 1) ^ (q - 1) := by
          rw [hδ_comb, h2Δ_neg, hk_neg, div_eq_mul_inv]
  rw [show 2 * (L + q * ρ) * Δ₀ / ((k : ℝ) + 1) +
        (2 - q) * (L + q * ρ) * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q)) =
        2 * L * Δ₀ / ((k : ℝ) + 1) +
          (2 * q * ρ * Δ₀ / ((k : ℝ) + 1) +
            (2 - q) * L * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q))) +
          (2 - q) * (q * ρ) * δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q)) by ring,
    hterm_t2, hterm_t3, hterm_t4, add_div]

/-- **Constant-stepsize I-PGM convergence rate with optimal `ρ` (`0 ≤ q < 2`, simplified form):**
combining `q + (2 - q) = 2` in `minIpgmGradMappingSq_le_const_step_opt_rho_expanded` yields
`minIpgmGradMappingSq g h α x₀ k ≤
  2 * L * Δ₀ / (k + 1) +
  2 * L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ / (k + 1) ^ (q / 2) +
  q * (2 - q) * δ ^ 2 * L ^ (1 - q) * (2 * Δ₀) ^ (q - 1) / (k + 1) ^ (q - 1)`. -/
theorem minIpgmGradMappingSq_le_const_step_opt_rho
    {F : H → ℝ} {g : ℕ → H → H} {h : H → EReal} {L δ q f_inf : ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x)
    (hL : 0 < L) (hδ : 0 < δ) (hΔ : 0 < TauCeti.compositeObj F h x₀ - f_inf)
    (horacle : ∀ j : ℕ, IsInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q (g j)) (k : ℕ) :
    let Δ₀ : ℝ := TauCeti.compositeObj F h x₀ - f_inf
    let ρ : ℝ := L ^ ((2 - q) / 2) * δ / (2 * Δ₀) ^ ((2 - q) / 2) *
      ((k : ℝ) + 1) ^ ((2 - q) / 2)
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    minIpgmGradMappingSq g h α x₀ k ≤
      2 * L * Δ₀ / ((k : ℝ) + 1) +
        2 * L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ / ((k : ℝ) + 1) ^ (q / 2) +
        q * (2 - q) * δ ^ 2 * L ^ (1 - q) * (2 * Δ₀) ^ (q - 1) / ((k : ℝ) + 1) ^ (q - 1) := by
  intro Δ₀ ρ α
  refine (minIpgmGradMappingSq_le_const_step_opt_rho_expanded hh hlsc hconv hx₀ hinf hL hδ
    hΔ horacle k).trans_eq ?_
  rw [show (2 - q) / 2 = 1 - q / 2 by ring]; ring

end ConvergenceRates

/-! ### Sharpness counterexample for the omitted factor `q` in Corollary 1 item 2 -/

section CounterexampleCorollaryOne

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = (Real.sqrt x) ^ 3 := by
  conv_lhs => rw [← Real.sq_sqrt hx]
  rw [← Real.rpow_two, ← Real.rpow_mul (Real.sqrt_nonneg x),
    show (2 : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

private lemma counterexample_F_nonneg (t : ℝ) :
    0 ≤ 1 / 2 - (18711 / 10000 : ℝ) * t + (1 / 2) * t ^ 2 + max t 0 ^ (3 / 2 : ℝ) := by
  by_cases ht : t ≤ 0
  · rw [max_eq_right ht, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), add_zero]; nlinarith
  · push Not at ht
    rw [max_eq_left ht.le, rpow_three_halves_eq_sqrt_cube ht.le]
    set u : ℝ := Real.sqrt t; have hu : 0 ≤ u := Real.sqrt_nonneg t
    rw [← Real.sq_sqrt ht.le]
    have hpoly : 2 * (1 / 2 - (18711 / 10000 : ℝ) * u ^ 2 + (1 / 2) * (u ^ 2) ^ 2 + u ^ 3) =
        3809179 / 100000000 +
          (u - 81 / 100) ^ 2 * (u ^ 2 + 181 / 50 * u + 14661 / 10000) := by ring
    have : 0 ≤ u ^ 2 + 181 / 50 * u + 14661 / 10000 := by positivity
    nlinarith [sq_nonneg (u - 81 / 100)]

private lemma counterexample_rpow_upper_bound (t s : ℝ) :
    max t 0 ^ (3 / 2 : ℝ) - max s 0 ^ (3 / 2 : ℝ) -
        (3 / 2 : ℝ) * max s 0 ^ (1 / 2 : ℝ) * (t - s) ≤
      |t - s| ^ (3 / 2 : ℝ) := by
  set a : ℝ := Real.sqrt (max t 0); set b : ℝ := Real.sqrt (max s 0)
  have ha : 0 ≤ a := Real.sqrt_nonneg _; have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = max t 0 := Real.sq_sqrt (le_max_right t 0)
  have hb2 : b ^ 2 = max s 0 := Real.sq_sqrt (le_max_right s 0)
  have ha3 : max t 0 ^ (3 / 2 : ℝ) = a ^ 3 := rpow_three_halves_eq_sqrt_cube (le_max_right t 0)
  have hb3 : max s 0 ^ (3 / 2 : ℝ) = b ^ 3 := rpow_three_halves_eq_sqrt_cube (le_max_right s 0)
  have hb1 : max s 0 ^ (1 / 2 : ℝ) = b := by
    rw [← hb2, ← Real.rpow_two, ← Real.rpow_mul hb,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [ha3, hb3, hb1]
  by_cases hs : s ≤ 0
  · rw [show b = 0 by simp [b, max_eq_right hs]]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
      zero_mul]
    by_cases ht : t ≤ 0
    · rw [show a = 0 by simp [a, max_eq_right ht], zero_pow (by norm_num : 3 ≠ 0)]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · push Not at ht
      rw [← ha3, max_eq_left ht.le]
      exact Real.rpow_le_rpow ht.le (by rw [abs_of_pos (by linarith)]; linarith) (by norm_num)
  · push Not at hs
    have hs_eq : b ^ 2 = s := by rw [hb2, max_eq_left hs.le]
    have hrhs_nn : 0 ≤ |t - s| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    by_cases ht : t ≤ 0
    · rw [show a = 0 by simp [a, max_eq_right ht], zero_pow (by norm_num : 3 ≠ 0), zero_sub]
      set c : ℝ := Real.sqrt (-t); have hc2 : c ^ 2 = -t := Real.sq_sqrt (by linarith)
      have hts_eq : |t - s| = b ^ 2 + c ^ 2 := by rw [abs_of_neg (by linarith), hs_eq, hc2]; ring
      have hrhs_sq : (|t - s| ^ (3 / 2 : ℝ)) ^ 2 = (b ^ 2 + c ^ 2) ^ 3 := by
        rw [hts_eq, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
          show (3 / 2 : ℝ) * 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [show -b ^ 3 - 3 / 2 * b * (t - s) = (1 / 2) * b * (b ^ 2 + 3 * c ^ 2) by
        rw [← hs_eq, show t = -c ^ 2 by linarith]; ring]
      have hlhs_nn : 0 ≤ (1 / 2) * b * (b ^ 2 + 3 * c ^ 2) := by positivity
      have hsq_le : ((1 / 2) * b * (b ^ 2 + 3 * c ^ 2)) ^ 2 ≤ (|t - s| ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [hrhs_sq]
        have : (b ^ 2 + c ^ 2) ^ 3 - ((1 / 2) * b * (b ^ 2 + 3 * c ^ 2)) ^ 2 =
            (3 / 4) * b ^ 6 + (3 / 2) * b ^ 4 * c ^ 2 + (3 / 4) * b ^ 2 * c ^ 4 + c ^ 6 := by ring
        have : 0 ≤ (3 / 4) * b ^ 6 + (3 / 2) * b ^ 4 * c ^ 2 +
            (3 / 4) * b ^ 2 * c ^ 4 + c ^ 6 := by positivity
        linarith
      nlinarith
    · push Not at ht
      have ht_eq : a ^ 2 = t := by rw [ha2, max_eq_left ht.le]
      rw [show a ^ 3 - b ^ 3 - 3 / 2 * b * (t - s) = (1 / 2) * (a - b) ^ 2 * (2 * a + b) by
        rw [← ht_eq, ← hs_eq]; ring]
      have hlhs_nn : 0 ≤ (1 / 2) * (a - b) ^ 2 * (2 * a + b) := by positivity
      have hts_abs : |t - s| = |a - b| * (a + b) := by
        rw [← ht_eq, ← hs_eq, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ a + b)]
      have hrhs_sq : (|t - s| ^ (3 / 2 : ℝ)) ^ 2 = |a - b| ^ 3 * (a + b) ^ 3 := by
        rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
          show (3 / 2 : ℝ) * 2 = (3 : ℕ) by norm_num, Real.rpow_natCast, hts_abs, mul_pow]
      have hsq_le : ((1 / 2) * (a - b) ^ 2 * (2 * a + b)) ^ 2 ≤ (|t - s| ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [hrhs_sq]
        have hfac : (a - b) ^ 4 = |a - b| ^ 3 * |a - b| := by
          calc (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 := by ring
            _ = (|a - b| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |a - b| ^ 3 * |a - b| := by ring
        have hinner : |a - b| * (2 * a + b) ^ 2 ≤ 4 * (a + b) ^ 3 := by
          rcases le_or_gt b a with hba | hab
          · rw [abs_of_nonneg (sub_nonneg.2 hba)]
            have : 4 * (a + b) ^ 3 - (a - b) * (2 * a + b) ^ 2 =
                12 * a ^ 2 * b + 15 * a * b ^ 2 + 5 * b ^ 3 := by ring
            have : 0 ≤ 12 * a ^ 2 * b + 15 * a * b ^ 2 + 5 * b ^ 3 := by positivity
            linarith
          · rw [abs_of_neg (sub_neg.2 hab), neg_sub]
            have : 4 * (a + b) ^ 3 - (b - a) * (2 * a + b) ^ 2 =
                8 * a ^ 3 + 12 * a ^ 2 * b + 9 * a * b ^ 2 + 3 * b ^ 3 := by ring
            have : 0 ≤ 8 * a ^ 3 + 12 * a ^ 2 * b + 9 * a * b ^ 2 + 3 * b ^ 3 := by positivity
            linarith
        have := mul_le_mul_of_nonneg_left hinner (pow_nonneg (abs_nonneg (a - b)) 3)
        nlinarith [hfac]
      nlinarith

/-- **Counterexample to the un-`q`-multiplied middle numerator in the optimal-`ρ` constant-stepsize
rate (`1 ≤ q < 2`):** on `EuclideanSpace ℝ (Fin 1)` with `G_val = 18711 / 10000`,
`F x = 1 / 2 - G_val * x 0 + (1 / 2) * (x 0) ^ 2 + max (x 0) 0 ^ (3 / 2)`, `h = 0`, `f_inf = 0`,
`x₀ = 0`, `q = 3 / 2`, `L = 1`, `δ = 1`, exact gradient
`g _ x = single 0 (-G_val + x 0 + (3 / 2) * max (x 0) 0 ^ (1 / 2))`, and `k = 0`, all hypotheses
hold (`F x ≥ 0`, `F` has a `(1, 1)`-oracle of degree `3 / 2`, `Δ₀ = 1 / 2`), yet
`minIpgmGradMappingSq g h α x₀ 0 = G_val ^ 2 = 3.50101521 > 13 / 4 = 3.25`, refuting the bound
obtained by omitting the factor `q` from the first term of the middle numerator. -/
theorem not_minIpgmGradMappingSq_le_paper_col1_item2_counterexample :
    let G_val : ℝ := 18711 / 10000
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      1 / 2 - G_val * x 0 + (1 / 2) * (x 0) ^ 2 + max (x 0) 0 ^ (3 / 2 : ℝ)
    let h : EuclideanSpace ℝ (Fin 1) → EReal := 0
    let f_inf : ℝ := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let q : ℝ := 3 / 2
    let L : ℝ := 1
    let δ : ℝ := 1
    let g : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦
      EuclideanSpace.single 0 (-G_val + x 0 + (3 / 2 : ℝ) * max (x 0) 0 ^ (1 / 2 : ℝ))
    let Δ₀ : ℝ := TauCeti.compositeObj F h x₀ - f_inf
    let ρ : ℝ := L ^ ((2 - q) / 2) * δ / (2 * Δ₀) ^ ((2 - q) / 2) *
      (((0 : ℕ) : ℝ) + 1) ^ ((2 - q) / 2)
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} ∧ h x₀ ≠ ⊤ ∧
      (∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x) ∧
      1 ≤ q ∧ 0 < L ∧ 0 < δ ∧ 0 < Δ₀ ∧
      (∀ j, IsInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q (g j)) ∧
      ¬ (minIpgmGradMappingSq g h α x₀ 0 ≤
        2 * L * Δ₀ / (((0 : ℕ) : ℝ) + 1) +
          (L ^ ((2 - q) / 2) * (2 * Δ₀) ^ (q / 2) * δ +
            (2 - q) * δ * L ^ (1 - q / 2) * (2 * Δ₀) ^ (q / 2)) /
            (((0 : ℕ) : ℝ) + 1) ^ (q / 2) +
          q * (2 - q) * δ ^ 2 * L ^ (1 - q) * (2 * Δ₀) ^ (q - 1) /
            (((0 : ℕ) : ℝ) + 1) ^ (q - 1)) := by
  intro G_val F h f_inf x₀ q L δ g Δ₀ ρ α
  have hΔ_eq : Δ₀ = 1 / 2 := by
    change TauCeti.compositeObj F 0 x₀ - 0 = 1 / 2
    rw [TauCeti.compositeObj_zero_right]; simp [F, x₀]
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  have horacle : ∀ j, IsInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q (g j) := fun _ ↦ by
    refine ⟨zero_le_one, zero_le_one, by norm_num [q], by norm_num [q], fun y _ x _ ↦ ?_⟩
    have hinner : ⟪g 0 y, x - y⟫_ℝ =
        (-G_val + y 0 + (3 / 2 : ℝ) * max (y 0) 0 ^ (1 / 2 : ℝ)) * (x 0 - y 0) := by
      rw [real_inner_comm]; simp [g, EuclideanSpace.inner_single_right]
    have hnx : ‖x - y‖ = |x 0 - y 0| := by simpa [PiLp.sub_apply] using hnorm_eq (x - y)
    have hquad : (1 / 2 : ℝ) * (x 0) ^ 2 - (1 / 2) * (y 0) ^ 2 - y 0 * (x 0 - y 0) =
        (1 / 2) * |x 0 - y 0| ^ 2 := by rw [sq_abs]; ring
    have hup := counterexample_rpow_upper_bound (x 0) (y 0)
    simp only [F, L, δ, q, one_mul]; rw [hinner, hnx]; linarith
  refine ⟨TauCeti.isProper_coe (fun _ ↦ (0 : ℝ)), lowerSemicontinuous_const, convex_epigraph_zero,
    by simp [h],
    fun x _ ↦ by
      change (0 : ℝ) ≤ TauCeti.compositeObj F 0 x
      rw [TauCeti.compositeObj_zero_right]; exact counterexample_F_nonneg (x 0),
    by norm_num [q], zero_lt_one, zero_lt_one, by rw [hΔ_eq]; norm_num, horacle, ?_⟩
  have hρ_eq : ρ = 1 := by simp [ρ, L, δ, hΔ_eq]
  have hα_pos : 0 < α 0 := by dsimp [α]; rw [hρ_eq]; norm_num [L, q]
  have hsub0 : ipgmSubgrad g h α x₀ 0 = 0 := by
    rw [ipgmSubgrad_eq_gradMapping_sub g h x₀ hα_pos, ipgmIter_zero,
      TauCeti.gradMapping_zero_regularizer (g 0) (Real.toNNReal_pos.2 hα_pos) x₀, sub_self]
  have hg0_norm : ‖g 0 x₀‖ = G_val := by
    rw [hnorm_eq, show (g 0 x₀) 0 = -G_val by simp [g, x₀, EuclideanSpace.single], abs_neg]
    exact abs_of_pos (by norm_num [G_val])
  rw [minIpgmGradMappingSq_zero, hsub0, add_zero, hg0_norm, hΔ_eq]
  simp only [Nat.cast_zero, zero_add, L, δ, q, Real.one_rpow, div_one, mul_one,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num]
  norm_num [G_val]

end CounterexampleCorollaryOne

/-! ### Adaptive doubling when the objective lower bound `f_inf` is unknown -/

section AdaptiveDoubling

variable {H : Type*}

/-- **Finite termination of the adaptive doubling loop:** if `0 < ε` and `f_inf` is a lower bound
for `TauCeti.compositeObj F h` on `{x | h x ≠ ⊤}`, then for any reference value `f_min : ℝ` there
exists `m : ℕ` such that `f_min - f_inf ≤ 2 ^ m * ε`; consequently, for every `x_next : H` with
`h x_next ≠ ⊤`, `f_min - 2 ^ m * ε ≤ TauCeti.compositeObj F h x_next` and
`TauCeti.compositeObj F h x₀ - TauCeti.compositeObj F h x_next ≤
  TauCeti.compositeObj F h x₀ - (f_min - 2 ^ m * ε)`. -/
theorem exists_pow_two_mul_eps_ge_sub_inf {F : H → ℝ} {h : H → EReal} {ε f_inf f_min : ℝ}
    (hε : 0 < ε) (hinf : ∀ x, h x ≠ ⊤ → f_inf ≤ TauCeti.compositeObj F h x) (x₀ : H) :
    ∃ m : ℕ,
      f_min - f_inf ≤ (2 : ℝ) ^ m * ε ∧
      ∀ x_next : H, h x_next ≠ ⊤ →
        f_min - (2 : ℝ) ^ m * ε ≤ TauCeti.compositeObj F h x_next ∧
        TauCeti.compositeObj F h x₀ - TauCeti.compositeObj F h x_next ≤
          TauCeti.compositeObj F h x₀ - (f_min - (2 : ℝ) ^ m * ε) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((f_min - f_inf) / ε)
  have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hge : f_min - f_inf ≤ (2 : ℝ) ^ m * ε := by
    have : f_min - f_inf < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hm
    nlinarith
  exact ⟨m, hge, fun x_next hx ↦ ⟨by linarith [hinf x_next hx], by linarith [hinf x_next hx]⟩⟩

/-- **Upper bound on the adaptive surrogate gap `Δ_0^k`:** if `f_best_k = f_min - ε_k` with
`ε_k ≤ 2 * (f_min - f_inf)`, then
`TauCeti.compositeObj F h x₀ - (f_min - ε_k) ≤
  (TauCeti.compositeObj F h x₀ - f_inf) + (f_min - f_inf)`. -/
theorem adaptiveDelta_le_add_min_sub_inf {F : H → ℝ} {h : H → EReal}
    {f_min f_inf ε_k : ℝ} (x₀ : H) (hε : ε_k ≤ 2 * (f_min - f_inf)) :
    TauCeti.compositeObj F h x₀ - (f_min - ε_k) ≤
      (TauCeti.compositeObj F h x₀ - f_inf) + (f_min - f_inf) := by
  linarith

end AdaptiveDoubling

end Papers.arxiv_2401_10624
