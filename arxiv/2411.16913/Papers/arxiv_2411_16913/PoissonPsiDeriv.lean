module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2411_16913.PoissonBasic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Differentiability, Mixed Partial Derivatives, and Monotonicity of `poissonPsi`

This module proves the first and second partial derivatives and joint $C^1$ and $C^2$ regularity
of the Poisson power-sum functional $\psi(\alpha, \lambda)$ on $(0, \infty)^2$, the logarithmic
derivative formulas for the one-parameter generalized Rényi and Shannon entropies, the mixed
partial derivative identity for $\lambda \mapsto H_{GR}(\alpha, \lambda)$, and strict monotonicity
and floor-based power bounds for $\lambda \mapsto \psi(\alpha, \lambda)$ in `arXiv:2411.16913v1`.
All results are proved under standard Lean axioms.

## Main declarations
- `hasDerivAt_poissonPsi_alpha`, `deriv_poissonPsi_alpha`, `hasDerivAt_poissonPsi_lam`,
  `deriv_poissonPsi_lam`, `contDiffOn_two_poissonPsi`, `contDiffOn_one_poissonPsi`.
- `hasDerivAt_deriv_lam_poissonPsi_alpha`, `hasDerivAt_deriv_alpha_poissonPsi_lam`,
  `mixed_deriv_poissonPsi_comm`, `continuousOn_mixed_deriv_poissonPsi`.
- `hasDerivAt_log_poissonPsi_alpha`, `poissonGenRenyiOne_eq_neg_deriv_log_poissonPsi`,
  `hasDerivAt_log_poissonPsi_one`, `poissonShannonEntropy_eq_neg_deriv_log_poissonPsi_one`,
  `deriv_lam_poissonGenRenyiOne_eq_neg_deriv_alpha_log_poissonPsi`,
  `continuousOn_deriv_lam_poissonGenRenyiOne`.
- `poissonPsi_strictMonoOn`, `poissonPsi_ge_two_pi_floor_rpow`, `poissonPsi_strictAntiOn`,
  `poissonPsi_le_two_pi_floor_rpow`, `poissonShannonEntropy_strictMonoOn`.

## Source correspondence
In `entropies.tex`:
- `\label{l:der-psi}`, `\label{rem:mixed-der}`: `hasDerivAt_poissonPsi_alpha`,
  `hasDerivAt_poissonPsi_lam`, `mixed_deriv_poissonPsi_comm`, `contDiffOn_two_poissonPsi`.
- `\label{eq:entGR-psi}`, `\label{eq:entSH-psi}`: `poissonGenRenyiOne_eq_neg_deriv_log_poissonPsi`,
  `poissonShannonEntropy_eq_neg_deriv_log_poissonPsi_one`,
  `deriv_lam_poissonGenRenyiOne_eq_neg_deriv_alpha_log_poissonPsi`.
- `\label{prop:psi-monot}` (`(i)`--`(ii)`): `poissonPsi_strictMonoOn`,
  `poissonPsi_ge_two_pi_floor_rpow`, `poissonPsi_strictAntiOn`, `poissonPsi_le_two_pi_floor_rpow`.

## Formalization Notes
None.
-/

public section
noncomputable section

open scoped BigOperators Topology ContDiff
open Filter Set

namespace Papers.arxiv_2411_16913

/-! ### 1. Partial derivatives, mixed partial symmetry, and $C^2$ regularity of `poissonPsi` -/

private def psiLogTerm (i : ℕ) (lam : ℝ) : ℝ :=
  -lam + (i : ℝ) * Real.log lam - Real.log (i.factorial : ℝ)
private def psiExpTerm (i : ℕ) (q : ℝ × ℝ) : ℝ := Real.exp (q.1 * psiLogTerm i q.2)
private def psiScoreTerm (i : ℕ) (lam : ℝ) : ℝ := ((i : ℝ) - lam) / lam

private lemma ioi_prod_mem_nhds {q : ℝ × ℝ} (hq1 : 0 < q.1) (hq2 : 0 < q.2) :
    Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 q :=
  (isOpen_Ioi.prod isOpen_Ioi).mem_nhds (show q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hq1, hq2⟩)

private lemma psiLogTerm_eq_log {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    psiLogTerm i lam = Real.log (poissonProb lam i) := (log_poissonProb hlam i).symm

private lemma psiExpTerm_eq_rpow {q : ℝ × ℝ} (hlam : 0 < q.2) (i : ℕ) :
    psiExpTerm i q = poissonProb q.2 i ^ q.1 := by
  rw [psiExpTerm, psiLogTerm_eq_log hlam i, mul_comm,
    ← Real.rpow_def_of_pos (poissonProb_pos hlam i)]

private lemma norm_linComb_fst_snd_le (A B : ℝ) :
    ‖A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |A| + |B| := by
  have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_fst_le v
  have h2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_snd_le v
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg A))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg B))).trans_eq (by ring)

private lemma hasDerivAt_fst_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {A B α lam : ℝ}
    (hF : HasFDerivAt F
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, lam)) :
    HasDerivAt (fun a ↦ F (a, lam)) A α :=
  (HasFDerivAt.comp_hasDerivAt_of_eq α hF
    ((hasDerivAt_id α).prodMk (hasDerivAt_const α lam)) rfl).congr_deriv (by simp)

private lemma hasDerivAt_snd_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {A B α lam : ℝ}
    (hF : HasFDerivAt F
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, lam)) :
    HasDerivAt (fun l ↦ F (α, l)) B lam :=
  (HasFDerivAt.comp_hasDerivAt_of_eq lam hF
    ((hasDerivAt_const lam α).prodMk (hasDerivAt_id lam)) rfl).congr_deriv (by simp)

private lemma poissonProb_rpow_le_geom_box {a₁ l₂ α lam : ℝ} (ha₁ : 0 < a₁) (hl₂ : 0 < l₂)
    (hα : a₁ ≤ α) (hlam0 : 0 < lam) (hlam2 : lam ≤ l₂) (i : ℕ) :
    poissonProb lam i ^ α ≤ Real.exp (2 * l₂) ^ a₁ * ((2⁻¹ : ℝ) ^ a₁) ^ i := by
  have hle_a1 := Real.rpow_le_rpow_of_exponent_ge (poissonProb_pos hlam0 i)
    (poissonProb_lt_one hlam0 i).le hα
  have hp_le : poissonProb lam i ≤ l₂ ^ i / (i.factorial : ℝ) := by
    rw [poissonProb_def]
    have hmul := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith : -lam ≤ 0))
      (pow_le_pow_left₀ hlam0.le hlam2 i) (by positivity) zero_le_one
    rw [one_mul] at hmul; exact div_le_div_of_nonneg_right hmul (by positivity)
  have h2l : poissonProb (2 * l₂) i ≤ 1 := (poissonProb_lt_one (by positivity) i).le
  rw [poissonProb_def, mul_pow] at h2l
  have hbase : l₂ ^ i / (i.factorial : ℝ) ≤ Real.exp (2 * l₂) * (2⁻¹ : ℝ) ^ i := by
    have hmul : Real.exp (-(2 * l₂)) * ((2 : ℝ) ^ i * (l₂ ^ i / (i.factorial : ℝ))) ≤ 1 := by
      simpa [mul_div_assoc, mul_assoc] using h2l
    have h := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (2 * l₂))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at h
    refine (show l₂ ^ i / (i.factorial : ℝ) =
        ((2 : ℝ) ^ i * (l₂ ^ i / (i.factorial : ℝ))) * (2⁻¹ : ℝ) ^ i by
      rw [inv_pow]; field_simp [show ((2 : ℝ) ^ i) ≠ 0 by positivity]).trans_le
      (mul_le_mul_of_nonneg_right h (by positivity))
  have hrhs : (Real.exp (2 * l₂) * (2⁻¹ : ℝ) ^ i) ^ a₁ =
      Real.exp (2 * l₂) ^ a₁ * ((2⁻¹ : ℝ) ^ a₁) ^ i := by
    rw [Real.mul_rpow (Real.exp_nonneg _) (by positivity), ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ a₁),
      ← Real.rpow_mul (by positivity), mul_comm a₁ (i : ℝ), Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  exact hle_a1.trans ((Real.rpow_le_rpow (poissonProb_nonneg hlam0.le i)
    (hp_le.trans hbase) ha₁.le).trans_eq hrhs)

private lemma abs_log_poissonProb_le_box {l₁ l₂ lam : ℝ} (hl₁ : 0 < l₁) (hlam1 : l₁ ≤ lam)
    (hlam2 : lam ≤ l₂) (i : ℕ) :
    |Real.log (poissonProb lam i)| ≤ (l₂ + |Real.log l₁| + 1) * ((i : ℝ) + 1) ^ 2 := by
  have hlam0 : 0 < lam := hl₁.trans_le hlam1
  rw [abs_of_neg (Real.log_neg (poissonProb_pos hlam0 i) (poissonProb_lt_one hlam0 i)),
    log_poissonProb hlam0 i]
  have hlog_term : -(i : ℝ) * Real.log lam ≤ |Real.log l₁| * (i : ℝ) := by
    have h1 := (neg_le_neg (Real.log_le_log hl₁ hlam1)).trans (neg_le_abs _)
    exact (by ring : -(i : ℝ) * Real.log lam = (-Real.log lam) * (i : ℝ)).trans_le
      (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg i))
  have hfac_sq : Real.log (i.factorial : ℝ) ≤ (i : ℝ) ^ 2 := by
    have hle := Real.log_le_log (by positivity) (show (i.factorial : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ i by
      exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left (Nat.le_succ i) i))
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hle
    have hlog_succ : Real.log ((i : ℝ) + 1) ≤ (i : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    exact hle.trans ((mul_le_mul_of_nonneg_left hlog_succ (Nat.cast_nonneg i)).trans_eq
      (sq (i : ℝ)).symm)
  nlinarith [Nat.cast_nonneg (α := ℝ) i, hlam0.le.trans hlam2, abs_nonneg (Real.log l₁)]

private lemma abs_psiScoreTerm_le_box {l₁ lam : ℝ} (hl₁ : 0 < l₁) (hlam1 : l₁ ≤ lam) (i : ℕ) :
    |psiScoreTerm i lam| ≤ (l₁⁻¹ + 1) * ((i : ℝ) + 1) := by
  have hlam0 : 0 < lam := hl₁.trans_le hlam1
  rw [show psiScoreTerm i lam = (i : ℝ) / lam - 1 by rw [psiScoreTerm, sub_div, div_self hlam0.ne']]
  have hdiv : (i : ℝ) / lam ≤ l₁⁻¹ * (i : ℝ) := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (inv_anti₀ hl₁ hlam1) (Nat.cast_nonneg i)
  have habs : |(i : ℝ) / lam - 1| ≤ (i : ℝ) / lam + 1 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_one])
  nlinarith [Nat.cast_nonneg (α := ℝ) i, inv_nonneg.mpr hl₁.le]

private lemma summable_pow4_geom {a₁ : ℝ} (ha₁ : 0 < a₁) :
    Summable (fun i : ℕ ↦ (((i : ℝ) + 1) ^ 4) * ((2⁻¹ : ℝ) ^ a₁) ^ i) := by
  set r : ℝ := (2⁻¹ : ℝ) ^ a₁
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha₁
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_pos.le]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one 4 hr_norm).add
      (summable_geometric_of_lt_one hr_pos.le hr_lt)).mul_left 8)
  have hpoly : ((i : ℝ) + 1) ^ 4 ≤ 8 * ((i : ℝ) ^ 4 + 1) := by
    linarith [mul_nonneg (sq_nonneg ((i : ℝ) - 1))
      (by positivity : 0 ≤ 7 * (i : ℝ) ^ 2 + 10 * (i : ℝ) + 7)]
  exact (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_psiLogTerm {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    HasDerivAt (psiLogTerm i) (psiScoreTerm i lam) lam :=
  ((((hasDerivAt_id lam).neg).add ((Real.hasDerivAt_log hlam.ne').const_mul (i : ℝ))).sub
    (hasDerivAt_const lam (Real.log (i.factorial : ℝ)))).congr_deriv
    (by rw [psiScoreTerm]; field_simp [hlam.ne']; ring)

private lemma hasDerivAt_psiScoreTerm {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    HasDerivAt (psiScoreTerm i) (-(i : ℝ) / lam ^ 2) lam := by
  have heq : psiScoreTerm i =ᶠ[𝓝 lam] fun l : ℝ ↦ (i : ℝ) * l⁻¹ - 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with l (hl : 0 < l)
    rw [psiScoreTerm, sub_div, div_self hl.ne', div_eq_mul_inv]
  exact ((((hasDerivAt_inv hlam.ne').const_mul (i : ℝ)).sub
    (hasDerivAt_const lam 1)).congr_of_eventuallyEq heq).congr_deriv (by ring)

private lemma hasFDerivAt_psiExpTerm {q : ℝ × ℝ} (hα : 0 < q.1) (hlam : 0 < q.2) (i : ℕ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ poissonProb p.2 i ^ p.1)
      ((poissonProb q.2 i ^ q.1 * Real.log (poissonProb q.2 i)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.1 * psiScoreTerm i q.2 * poissonProb q.2 i ^ q.1) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hL := (hasDerivAt_psiLogTerm hlam i).comp_hasFDerivAt q
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q)
  have hexp := (Real.hasDerivAt_exp _).comp_hasFDerivAt q (hasFDerivAt_fst.mul hL)
  have heq : (fun p : ℝ × ℝ ↦ poissonProb p.2 i ^ p.1) =ᶠ[𝓝 q] psiExpTerm i := by
    filter_upwards [ioi_prod_mem_nhds hα hlam] with p hp; exact (psiExpTerm_eq_rpow hp.2 i).symm
  refine (hexp.congr_of_eventuallyEq heq).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Pi.mul_apply, Function.comp_apply]
  rw [show Real.exp (q.1 * psiLogTerm i q.2) = poissonProb q.2 i ^ q.1 from
    psiExpTerm_eq_rpow hlam i, psiLogTerm_eq_log hlam i]; ring

private lemma hasFDerivAt_psiAlphaTerm {q : ℝ × ℝ} (hα : 0 < q.1) (hlam : 0 < q.2) (i : ℕ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ poissonProb p.2 i ^ p.1 * Real.log (poissonProb p.2 i))
      ((poissonProb q.2 i ^ q.1 * Real.log (poissonProb q.2 i) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (psiScoreTerm i q.2 * (1 + q.1 * Real.log (poissonProb q.2 i)) *
            poissonProb q.2 i ^ q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hL := (hasDerivAt_psiLogTerm hlam i).comp_hasFDerivAt q
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q)
  have heq : (fun p : ℝ × ℝ ↦ poissonProb p.2 i ^ p.1 * Real.log (poissonProb p.2 i)) =ᶠ[𝓝 q]
      fun p : ℝ × ℝ ↦ poissonProb p.2 i ^ p.1 * psiLogTerm i p.2 := by
    filter_upwards [ioi_prod_mem_nhds hα hlam] with p hp; rw [psiLogTerm_eq_log hp.2 i]
  refine (((hasFDerivAt_psiExpTerm hα hlam i).mul hL).congr_of_eventuallyEq heq).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Function.comp_apply, psiLogTerm_eq_log hlam i]; ring

private lemma hasFDerivAt_psiLamTerm {q : ℝ × ℝ} (hα : 0 < q.1) (hlam : 0 < q.2) (i : ℕ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * psiScoreTerm i p.2 * poissonProb p.2 i ^ p.1)
      ((psiScoreTerm i q.2 * (1 + q.1 * Real.log (poissonProb q.2 i)) *
          poissonProb q.2 i ^ q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((q.1 ^ 2 * psiScoreTerm i q.2 ^ 2 - q.1 * (i : ℝ) / q.2 ^ 2) *
          poissonProb q.2 i ^ q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hS := (hasDerivAt_psiScoreTerm hlam i).comp_hasFDerivAt q
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q)
  refine ((hasFDerivAt_fst.mul hS).mul (hasFDerivAt_psiExpTerm hα hlam i)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Pi.mul_apply, Function.comp_apply]; ring

private def domTerm (a₁ : ℝ) (i : ℕ) : ℝ := (((i : ℝ) + 1) ^ 4) * ((2⁻¹ : ℝ) ^ a₁) ^ i

private lemma box_bound_all_orders {a₁ a₂ l₁ l₂ : ℝ} (ha₁ : 0 < a₁) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    ∃ C ≥ 0, ∀ i (q : ℝ × ℝ), q ∈ Ioo a₁ a₂ ×ˢ Ioo l₁ l₂ →
      |poissonProb q.2 i ^ q.1 * Real.log (poissonProb q.2 i)| ≤ C * domTerm a₁ i ∧
      |q.1 * psiScoreTerm i q.2 * poissonProb q.2 i ^ q.1| ≤ C * domTerm a₁ i ∧
      |poissonProb q.2 i ^ q.1 * Real.log (poissonProb q.2 i) ^ 2| ≤ C * domTerm a₁ i ∧
      |psiScoreTerm i q.2 * (1 + q.1 * Real.log (poissonProb q.2 i)) * poissonProb q.2 i ^ q.1| ≤
        C * domTerm a₁ i ∧
      |(q.1 ^ 2 * psiScoreTerm i q.2 ^ 2 - q.1 * (i : ℝ) / q.2 ^ 2) * poissonProb q.2 i ^ q.1| ≤
        C * domTerm a₁ i := by
  let A : ℝ := max a₂ 0; let C_L : ℝ := l₂ + |Real.log l₁| + 1; let C_S : ℝ := l₁⁻¹ + 1
  have hA_nn : 0 ≤ A := le_max_right _ _
  have hCL_nn : 0 ≤ C_L := add_nonneg (add_nonneg hl₂.le (abs_nonneg _)) (by norm_num)
  have hCS_nn : 0 ≤ C_S := add_nonneg (inv_nonneg.mpr hl₁.le) (by norm_num)
  have ht2_nn : 0 ≤ A * C_S := mul_nonneg hA_nn hCS_nn
  have ht4_nn : 0 ≤ C_S * (1 + A * C_L) :=
    mul_nonneg hCS_nn (add_nonneg (by norm_num) (mul_nonneg hA_nn hCL_nn))
  have ht5_nn : 0 ≤ A ^ 2 * C_S ^ 2 + A * l₁⁻¹ ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg A) (sq_nonneg C_S)) (mul_nonneg hA_nn (by positivity))
  let K : ℝ := C_L + A * C_S + C_L ^ 2 + C_S * (1 + A * C_L) + (A ^ 2 * C_S ^ 2 + A * l₁⁻¹ ^ 2)
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith [sq_nonneg C_L]
  refine ⟨K * Real.exp (2 * l₂) ^ a₁, by positivity, fun i q hq ↦ ?_⟩
  have hq1 : 0 < q.1 := ha₁.trans hq.1.1; have hq2 : 0 < q.2 := hl₁.trans hq.2.1
  have hq1_le : q.1 ≤ A := hq.1.2.le.trans (le_max_left _ _)
  have hE := poissonProb_rpow_le_geom_box ha₁ hl₂ hq.1.1.le hq2 hq.2.2.le i
  have hL : |Real.log (poissonProb q.2 i)| ≤ C_L * ((i : ℝ) + 1) ^ 2 :=
    abs_log_poissonProb_le_box hl₁ hq.2.1.le hq.2.2.le i
  have hS : |psiScoreTerm i q.2| ≤ C_S * ((i : ℝ) + 1) := abs_psiScoreTerm_le_box hl₁ hq.2.1.le i
  have hrpow_pos : 0 < poissonProb q.2 i ^ q.1 := Real.rpow_pos_of_pos (poissonProb_pos hq2 i) _
  have hi1_ge : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have h14 : (i : ℝ) + 1 ≤ ((i : ℝ) + 1) ^ 4 :=
    by simpa using pow_le_pow_right₀ hi1_ge (show 1 ≤ 4 by omega)
  have h24 : ((i : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + 1) ^ 4 :=
    pow_le_pow_right₀ hi1_ge (show 2 ≤ 4 by omega)
  have h34 : ((i : ℝ) + 1) * ((i : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + 1) ^ 4 := by
    have h := pow_le_pow_right₀ hi1_ge (show 3 ≤ 4 by omega); rwa [pow_succ'] at h
  have hstep : ∀ {X M : ℝ}, X ≤ M * ((i : ℝ) + 1) ^ 4 → M ≤ K →
      X * poissonProb q.2 i ^ q.1 ≤ (K * Real.exp (2 * l₂) ^ a₁) * domTerm a₁ i := fun hXM hMK ↦
    (mul_le_mul (hXM.trans (mul_le_mul_of_nonneg_right hMK (by positivity))) hE
      hrpow_pos.le (mul_nonneg hK_nn (by positivity))).trans_eq (by dsimp [domTerm]; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hrpow_pos, mul_comm (poissonProb q.2 i ^ q.1)]
    exact hstep (hL.trans (mul_le_mul_of_nonneg_left h24 hCL_nn))
      (by dsimp [K]; linarith [sq_nonneg C_L])
  · rw [abs_mul, abs_mul, abs_of_pos hq1, abs_of_pos hrpow_pos]
    exact hstep (((mul_le_mul hq1_le hS (abs_nonneg _) hA_nn).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left h14 ht2_nn)) (by dsimp [K]; linarith [sq_nonneg C_L])
  · rw [abs_mul, abs_of_pos hrpow_pos, abs_sq, mul_comm (poissonProb q.2 i ^ q.1)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hL 2; rw [sq_abs] at hsq
    exact hstep (M := C_L ^ 2) (hsq.trans_eq (by ring)) (by dsimp [K]; linarith)
  · rw [abs_mul, abs_mul, abs_of_pos hrpow_pos]
    have hmid : |1 + q.1 * Real.log (poissonProb q.2 i)| ≤ (1 + A * C_L) * ((i : ℝ) + 1) ^ 2 := by
      have h1 := (abs_add_le 1 (q.1 * Real.log (poissonProb q.2 i))).trans
        (by rw [abs_one, abs_mul, abs_of_pos hq1])
      nlinarith [mul_le_mul hq1_le hL (abs_nonneg _) hA_nn, one_le_pow₀ hi1_ge (n := 2)]
    exact hstep (((mul_le_mul hS hmid (abs_nonneg _)
      (mul_nonneg hCS_nn (by positivity))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left h34 ht4_nn)) (by dsimp [K]; linarith [sq_nonneg C_L])
  · rw [abs_mul, abs_of_pos hrpow_pos]
    have htri := (abs_sub (q.1 ^ 2 * psiScoreTerm i q.2 ^ 2) (q.1 * (i : ℝ) / q.2 ^ 2)).trans
      (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have ht1 : q.1 ^ 2 * psiScoreTerm i q.2 ^ 2 ≤ A ^ 2 * C_S ^ 2 * ((i : ℝ) + 1) ^ 4 := by
      rw [← sq_abs (psiScoreTerm i q.2)]
      exact (((mul_le_mul (pow_le_pow_left₀ hq1.le hq1_le 2) (pow_le_pow_left₀ (abs_nonneg _) hS 2)
        (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left h24 (mul_nonneg (sq_nonneg A) (sq_nonneg C_S))))
    have ht2 : q.1 * (i : ℝ) / q.2 ^ 2 ≤ A * l₁⁻¹ ^ 2 * ((i : ℝ) + 1) ^ 4 := by
      have hinv : (q.2 ^ 2)⁻¹ ≤ l₁⁻¹ ^ 2 := by
        rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hl₁) (pow_le_pow_left₀ hl₁.le hq.2.1.le 2)
      have h1 : q.1 * (i : ℝ) / q.2 ^ 2 ≤ A * l₁⁻¹ ^ 2 * ((i : ℝ) + 1) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul (mul_le_mul hq1_le (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)
          (Nat.cast_nonneg i) hA_nn) hinv
          (by positivity) (mul_nonneg hA_nn (by positivity))).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_left h14 (mul_nonneg hA_nn (by positivity)))
    exact hstep (M := A ^ 2 * C_S ^ 2 + A * l₁⁻¹ ^ 2)
      (htri.trans ((add_le_add ht1 ht2).trans_eq (by ring)))
      (by dsimp [K]; linarith [sq_nonneg C_L])

private lemma hasFDerivAt_tsum_Ioi_prod {g g₁ g₂ : ℕ → ℝ × ℝ → ℝ}
    (hg_deriv : ∀ i {q : ℝ × ℝ}, 0 < q.1 → 0 < q.2 →
      HasFDerivAt (g i)
        (g₁ i q • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ i q • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hg_bound : ∀ {a₁ a₂ l₁ l₂ : ℝ}, 0 < a₁ → 0 < l₁ → 0 < l₂ →
      ∃ C ≥ 0, ∀ i q, q ∈ Ioo a₁ a₂ ×ˢ Ioo l₁ l₂ →
        |g₁ i q| ≤ C * domTerm a₁ i ∧ |g₂ i q| ≤ C * domTerm a₁ i)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsum0 : Summable (fun i : ℕ ↦ g i (α, lam))) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∑' i : ℕ, g i q)
      ((∑' i : ℕ, g₁ i (α, lam)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' i : ℕ, g₂ i (α, lam)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, lam) := by
  let a₁ := α / 2; let a₂ := α + 1; let l₁ := lam / 2; let l₂ := lam + 1
  have ha₁ : 0 < a₁ := (by positivity); have hl₁ : 0 < l₁ := (by positivity)
  let U : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo l₁ l₂
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_pre : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hqU : (α, lam) ∈ U := ⟨⟨by dsimp [a₁]; linarith, by dsimp [a₂]; linarith⟩,
    ⟨by dsimp [l₁]; linarith, by dsimp [l₂]; linarith⟩⟩
  obtain ⟨C, _, hC⟩ := hg_bound (a₂ := a₂) ha₁ hl₁ (by positivity : 0 < l₂)
  have hu1 : Summable (fun i : ℕ ↦ C * domTerm a₁ i) := (summable_pow4_geom ha₁).mul_left C
  have hu2 : Summable (fun i : ℕ ↦ (2 * C) * domTerm a₁ i) :=
    (summable_pow4_geom ha₁).mul_left (2 * C)
  have ht := hasFDerivAt_tsum_of_isPreconnected hu2 hU_open hU_pre
    (fun i p hp ↦ hg_deriv i (ha₁.trans hp.1.1) (hl₁.trans hp.2.1))
    (fun i p hp ↦ (norm_linComb_fst_snd_le _ _).trans
      ((add_le_add (hC i p hp).1 (hC i p hp).2).trans_eq (by ring))) hqU hsum0 hqU
  have hsA : Summable (fun i : ℕ ↦ g₁ i (α, lam)) :=
    Summable.of_norm_bounded hu1 fun i ↦ by rw [Real.norm_eq_abs]; exact (hC i (α, lam) hqU).1
  have hsB : Summable (fun i : ℕ ↦ g₂ i (α, lam)) :=
    Summable.of_norm_bounded hu1 fun i ↦ by rw [Real.norm_eq_abs]; exact (hC i (α, lam) hqU).2
  exact ht.congr_fderiv (((hsA.hasSum.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hsB.hasSum.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).tsum_eq)

private lemma continuousOn_tsum_Ioi_prod {g : ℕ → ℝ × ℝ → ℝ}
    (hg_cont : ∀ i, ContinuousOn (g i) (Ioi 0 ×ˢ Ioi 0))
    (hg_bound : ∀ {a₁ a₂ l₁ l₂ : ℝ}, 0 < a₁ → 0 < l₁ → 0 < l₂ →
      ∃ C ≥ 0, ∀ i q, q ∈ Ioo a₁ a₂ ×ˢ Ioo l₁ l₂ → |g i q| ≤ C * domTerm a₁ i) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∑' i : ℕ, g i q) (Ioi 0 ×ˢ Ioi 0) := fun q hq ↦ by
  have hq1 : 0 < q.1 := hq.1; have hq2 : 0 < q.2 := hq.2
  let a₁ := q.1 / 2; let a₂ := q.1 + 1; let l₁ := q.2 / 2; let l₂ := q.2 + 1
  have ha₁ : 0 < a₁ := (by positivity); have hl₁ : 0 < l₁ := (by positivity)
  let U : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo l₁ l₂
  have hqU : q ∈ U := ⟨⟨by dsimp [a₁]; linarith, by dsimp [a₂]; linarith⟩,
    ⟨by dsimp [l₁]; linarith, by dsimp [l₂]; linarith⟩⟩
  have hU_sub : U ⊆ Ioi 0 ×ˢ Ioi 0 := fun p hp ↦ ⟨ha₁.trans hp.1.1, hl₁.trans hp.2.1⟩
  obtain ⟨C, _, hC⟩ := hg_bound (a₂ := a₂) ha₁ hl₁ (by positivity : 0 < l₂)
  have hcontU : ContinuousOn (fun p : ℝ × ℝ ↦ ∑' i : ℕ, g i p) U :=
    continuousOn_tsum (fun i ↦ (hg_cont i).mono hU_sub) ((summable_pow4_geom ha₁).mul_left C)
      fun i p hp ↦ by rw [Real.norm_eq_abs]; exact hC i p hp
  exact (hcontU.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hqU)).continuousWithinAt

private lemma hasFDerivAt_poissonPsi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ poissonPsi q.1 q.2)
      ((∑' i : ℕ, poissonProb lam i ^ α * Real.log (poissonProb lam i)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' i : ℕ, α * (((i : ℝ) - lam) / lam) * poissonProb lam i ^ α) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (α, lam) := by
  rw [show (fun q : ℝ × ℝ ↦ poissonPsi q.1 q.2) = fun q ↦ ∑' i : ℕ, poissonProb q.2 i ^ q.1 by
    ext q; rw [poissonPsi_def, discretePsi_def]]
  exact hasFDerivAt_tsum_Ioi_prod (fun i {_} hq1 hq2 ↦ hasFDerivAt_psiExpTerm hq1 hq2 i)
    (fun {a₁ a₂ l₁ l₂} ha₁ hl₁ hl₂ ↦ by
      obtain ⟨C, hC_nn, hC⟩ := box_bound_all_orders (a₂ := a₂) ha₁ hl₁ hl₂
      exact ⟨C, hC_nn, fun i q hq ↦ ⟨(hC i q hq).1, (hC i q hq).2.1⟩⟩)
    hα hlam (summable_poissonProb_rpow hα hlam)

private lemma poissonProb_rpow_eq_exp_mul {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) (i : ℕ) :
    poissonProb lam i ^ α =
      Real.exp (-lam * α) * (lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) := by
  rw [poissonProb_def, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.exp_nonneg _) (pow_nonneg hlam i), ← Real.exp_mul,
    Real.rpow_mul hlam, Real.rpow_natCast, mul_div_assoc]

/-- Summability of `∑' i, α * (((i : ℝ) - lam) / lam) * poissonProb lam i ^ α` (`0 < α, lam`). -/
theorem summable_poissonPsi_lam_deriv_term {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦ α * (((i : ℝ) - lam) / lam) * poissonProb lam i ^ α) := by
  have hs1 := (summable_nat_mul_rpow_div_factorial_rpow hα hlam.le).mul_left
    (α * lam⁻¹ * Real.exp (-lam * α))
  have hs2 := (summable_rpow_div_factorial_rpow hα hlam.le).mul_left (α * Real.exp (-lam * α))
  refine (hs1.sub hs2).congr fun i ↦ ?_
  rw [poissonProb_rpow_eq_exp_mul hlam.le α i, sub_div, div_self hlam.ne', div_eq_inv_mul]; ring

/-- Partial derivative of `poissonPsi` with respect to `α` on `(0, ∞)` (`0 < α`, `0 < lam`). -/
theorem hasDerivAt_poissonPsi_alpha {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun a ↦ poissonPsi a lam)
      (∑' i : ℕ, poissonProb lam i ^ α * Real.log (poissonProb lam i)) α :=
  hasDerivAt_fst_of_hasFDerivAt (hasFDerivAt_poissonPsi hα hlam)

/-- Formula for `deriv (fun a ↦ poissonPsi a lam) α` (`0 < α`, `0 < lam`). -/
theorem deriv_poissonPsi_alpha {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    deriv (fun a ↦ poissonPsi a lam) α =
      ∑' i : ℕ, poissonProb lam i ^ α * Real.log (poissonProb lam i) :=
  (hasDerivAt_poissonPsi_alpha hα hlam).deriv

/-- Unfactored series form of the `λ`-partial derivative of `poissonPsi` (`0 < α`, `0 < lam`). -/
theorem hasDerivAt_poissonPsi_lam_tsum {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ poissonPsi α l)
      (∑' i : ℕ, α * (((i : ℝ) - lam) / lam) * poissonProb lam i ^ α) lam :=
  hasDerivAt_snd_of_hasFDerivAt (hasFDerivAt_poissonPsi hα hlam)

/-- Unfactored `deriv` formula for `l ↦ poissonPsi α l` (`0 < α`, `0 < lam`). -/
theorem deriv_poissonPsi_lam_eq_tsum {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    deriv (fun l ↦ poissonPsi α l) lam =
      ∑' i : ℕ, α * (((i : ℝ) - lam) / lam) * poissonProb lam i ^ α :=
  (hasDerivAt_poissonPsi_lam_tsum hα hlam).deriv

/-- Factored partial derivative of `poissonPsi` with respect to `lam` (`0 < α`, `0 < lam`). -/
theorem hasDerivAt_poissonPsi_lam {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ poissonPsi α l)
      (α * Real.exp (-α * lam) *
        ∑' i : ℕ, ((i : ℝ) - lam) * (lam ^ (α * (i : ℝ) - 1) / (i.factorial : ℝ) ^ α)) lam := by
  refine (hasDerivAt_poissonPsi_lam_tsum hα hlam).congr_deriv ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [poissonProb_rpow_eq_exp_mul hlam.le α i, show -lam * α = -α * lam by ring,
    mul_comm (i : ℝ) α, Real.rpow_sub hlam, Real.rpow_one]
  field_simp [hlam.ne', show (i.factorial : ℝ) ^ α ≠ 0 by positivity]

/-- Factored `deriv` formula for `l ↦ poissonPsi α l` (`0 < α`, `0 < lam`). -/
theorem deriv_poissonPsi_lam {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    deriv (fun l ↦ poissonPsi α l) lam =
      α * Real.exp (-α * lam) *
        ∑' i : ℕ, ((i : ℝ) - lam) * (lam ^ (α * (i : ℝ) - 1) / (i.factorial : ℝ) ^ α) :=
  (hasDerivAt_poissonPsi_lam hα hlam).deriv

private lemma hasFDerivAt_deriv_alpha_poissonPsi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ deriv (fun a ↦ poissonPsi a q.2) q.1)
      ((∑' i : ℕ, poissonProb lam i ^ α * Real.log (poissonProb lam i) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' i : ℕ, (((i : ℝ) - lam) / lam) *
            (1 + α * Real.log (poissonProb lam i)) * poissonProb lam i ^ α) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (α, lam) := by
  refine (hasFDerivAt_tsum_Ioi_prod (fun i {_} hq1 hq2 ↦ hasFDerivAt_psiAlphaTerm hq1 hq2 i)
    (fun {a₁ a₂ l₁ l₂} ha₁ hl₁ hl₂ ↦ by
      obtain ⟨C, hC_nn, hC⟩ := box_bound_all_orders (a₂ := a₂) ha₁ hl₁ hl₂
      exact ⟨C, hC_nn, fun i q hq ↦ ⟨(hC i q hq).2.2.1, (hC i q hq).2.2.2.1⟩⟩)
    hα hlam (summable_poissonProb_rpow_mul_log hα hlam)).congr_of_eventuallyEq ?_
  filter_upwards [ioi_prod_mem_nhds hα hlam] with q hq; exact deriv_poissonPsi_alpha hq.1 hq.2

private lemma hasFDerivAt_deriv_lam_poissonPsi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ deriv (fun l ↦ poissonPsi q.1 l) q.2)
      ((∑' i : ℕ, (((i : ℝ) - lam) / lam) *
          (1 + α * Real.log (poissonProb lam i)) * poissonProb lam i ^ α) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' i : ℕ, (α ^ 2 * (((i : ℝ) - lam) / lam) ^ 2 - α * (i : ℝ) / lam ^ 2) *
          poissonProb lam i ^ α) • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, lam) := by
  refine (hasFDerivAt_tsum_Ioi_prod (fun i {_} hq1 hq2 ↦ hasFDerivAt_psiLamTerm hq1 hq2 i)
    (fun {a₁ a₂ l₁ l₂} ha₁ hl₁ hl₂ ↦ by
      obtain ⟨C, hC_nn, hC⟩ := box_bound_all_orders (a₂ := a₂) ha₁ hl₁ hl₂
      exact ⟨C, hC_nn, fun i q hq ↦ ⟨(hC i q hq).2.2.2.1, (hC i q hq).2.2.2.2⟩⟩)
    hα hlam (summable_poissonPsi_lam_deriv_term hα hlam)).congr_of_eventuallyEq ?_
  filter_upwards [ioi_prod_mem_nhds hα hlam] with q hq; exact deriv_poissonPsi_lam_eq_tsum hq.1 hq.2

/-- Term-by-term `α`-derivative of `deriv (fun l ↦ poissonPsi a l) lam` (`0 < α`, `0 < lam`). -/
theorem hasDerivAt_deriv_lam_poissonPsi_alpha {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun a ↦ deriv (fun l ↦ poissonPsi a l) lam)
      (∑' i : ℕ, (((i : ℝ) - lam) / lam) *
        (1 + α * Real.log (poissonProb lam i)) * poissonProb lam i ^ α) α :=
  hasDerivAt_fst_of_hasFDerivAt (hasFDerivAt_deriv_lam_poissonPsi hα hlam)

/-- Term-by-term `λ`-derivative of `deriv (fun a ↦ poissonPsi a l) α` (`0 < α`, `0 < lam`). -/
theorem hasDerivAt_deriv_alpha_poissonPsi_lam {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ deriv (fun a ↦ poissonPsi a l) α)
      (∑' i : ℕ, (((i : ℝ) - lam) / lam) *
        (1 + α * Real.log (poissonProb lam i)) * poissonProb lam i ^ α) lam :=
  hasDerivAt_snd_of_hasFDerivAt (hasFDerivAt_deriv_alpha_poissonPsi hα hlam)

/-- Symmetry of mixed second partial derivatives of `poissonPsi` on `(0, ∞)^2`. -/
theorem mixed_deriv_poissonPsi_comm {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    deriv (fun a ↦ deriv (fun l ↦ poissonPsi a l) lam) α =
      deriv (fun l ↦ deriv (fun a ↦ poissonPsi a l) α) lam := by
  rw [(hasDerivAt_deriv_lam_poissonPsi_alpha hα hlam).deriv,
    (hasDerivAt_deriv_alpha_poissonPsi_lam hα hlam).deriv]

private lemma continuousOn_rpow_poissonProb (i : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ poissonProb q.2 i ^ q.1) (Ioi 0 ×ˢ Ioi 0) :=
  fun _ hq ↦ (hasFDerivAt_psiExpTerm hq.1 hq.2 i).continuousAt.continuousWithinAt

private lemma continuousOn_psiLogTerm_Ioi_prod (i : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ Real.log (poissonProb q.2 i)) (Ioi 0 ×ˢ Ioi 0) :=
  (((continuousOn_snd.neg.add (continuousOn_const.mul
    (Real.continuousOn_log.comp (s := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) continuousOn_snd
      fun q hq ↦ (show (0 : ℝ) < q.2 from hq.2).ne'))).sub continuousOn_const).congr
    fun _ hq ↦ log_poissonProb hq.2 i)

private lemma continuousOn_psiScoreTerm_Ioi_prod (i : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ psiScoreTerm i q.2) (Ioi 0 ×ˢ Ioi 0) :=
  (continuousOn_const.sub continuousOn_snd).div continuousOn_snd
    fun q hq ↦ (show (0 : ℝ) < q.2 from hq.2).ne'

private lemma continuousOn_mixed_series_poissonPsi :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∑' i : ℕ, (((i : ℝ) - q.2) / q.2) *
      (1 + q.1 * Real.log (poissonProb q.2 i)) * poissonProb q.2 i ^ q.1) (Ioi 0 ×ˢ Ioi 0) :=
  continuousOn_tsum_Ioi_prod
    (fun i ↦ ((continuousOn_psiScoreTerm_Ioi_prod i).mul
      (continuousOn_const.add (continuousOn_fst.mul (continuousOn_psiLogTerm_Ioi_prod i)))).mul
      (continuousOn_rpow_poissonProb i)) fun {a₁ a₂ l₁ l₂} ha₁ hl₁ hl₂ ↦ by
      obtain ⟨C, hC_nn, hC⟩ := box_bound_all_orders (a₂ := a₂) ha₁ hl₁ hl₂
      exact ⟨C, hC_nn, fun i q hq ↦ (hC i q hq).2.2.2.1⟩

private lemma contDiffOn_one_of_hasFDerivAt {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    {g g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : ContinuousOn g₁ s) (hg₂ : ContinuousOn g₂ s)
    (hderiv : ∀ q ∈ s, HasFDerivAt g
      (g₁ q • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ q • ContinuousLinearMap.snd ℝ ℝ ℝ) q) :
    ContDiffOn ℝ 1 g s := by
  change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) g s
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn]
  refine ⟨by simp, fun q ↦ g₁ q • ContinuousLinearMap.fst ℝ ℝ ℝ +
    g₂ q • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, fun q hq ↦ (hderiv q hq).hasFDerivWithinAt⟩
  rw [contDiffOn_zero]; exact (hg₁.smul continuousOn_const).add (hg₂.smul continuousOn_const)

private lemma contDiffOn_one_deriv_poissonPsi_alpha :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun a ↦ poissonPsi a q.2) q.1) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_one_of_hasFDerivAt (isOpen_Ioi.prod isOpen_Ioi)
    (continuousOn_tsum_Ioi_prod (fun i ↦ (continuousOn_rpow_poissonProb i).mul
      ((continuousOn_psiLogTerm_Ioi_prod i).pow 2)) fun {a₁ a₂ l₁ l₂} ha₁ hl₁ hl₂ ↦ by
        obtain ⟨C, hC_nn, hC⟩ := box_bound_all_orders (a₂ := a₂) ha₁ hl₁ hl₂
        exact ⟨C, hC_nn, fun i q hq ↦ (hC i q hq).2.2.1⟩)
    continuousOn_mixed_series_poissonPsi fun _ hq ↦ hasFDerivAt_deriv_alpha_poissonPsi hq.1 hq.2

private lemma contDiffOn_one_deriv_poissonPsi_lam :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun l ↦ poissonPsi q.1 l) q.2) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_one_of_hasFDerivAt (isOpen_Ioi.prod isOpen_Ioi) continuousOn_mixed_series_poissonPsi
    (continuousOn_tsum_Ioi_prod
      (fun i ↦ (((continuousOn_fst.pow 2).mul ((continuousOn_psiScoreTerm_Ioi_prod i).pow 2)).sub
        ((continuousOn_fst.mul continuousOn_const).div (continuousOn_snd.pow 2)
          fun q hq ↦ pow_ne_zero 2 (show (0 : ℝ) < q.2 from hq.2).ne')).mul
        (continuousOn_rpow_poissonProb i)) fun {a₁ a₂ l₁ l₂} ha₁ hl₁ hl₂ ↦ by
        obtain ⟨C, hC_nn, hC⟩ := box_bound_all_orders (a₂ := a₂) ha₁ hl₁ hl₂
        exact ⟨C, hC_nn, fun i q hq ↦ (hC i q hq).2.2.2.2⟩)
    fun _ hq ↦ hasFDerivAt_deriv_lam_poissonPsi hq.1 hq.2

/-- Joint $C^2$ regularity of `(α, lam) ↦ poissonPsi α lam` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_two_poissonPsi :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ poissonPsi q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  change ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (fun q : ℝ × ℝ ↦ poissonPsi q.1 q.2) (Ioi 0 ×ˢ Ioi 0)
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (isOpen_Ioi.prod isOpen_Ioi).uniqueDiffOn]
  refine ⟨by simp, fun q ↦
    (deriv (fun a ↦ poissonPsi a q.2) q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (deriv (fun l ↦ poissonPsi q.1 l) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ,
    (contDiffOn_one_deriv_poissonPsi_alpha.smul contDiffOn_const).add
      (contDiffOn_one_deriv_poissonPsi_lam.smul contDiffOn_const), fun q hq ↦ ?_⟩
  dsimp only; rw [deriv_poissonPsi_alpha hq.1 hq.2, deriv_poissonPsi_lam_eq_tsum hq.1 hq.2]
  exact (hasFDerivAt_poissonPsi hq.1 hq.2).hasFDerivWithinAt

/-- Joint $C^1$ regularity of `(α, lam) ↦ poissonPsi α lam` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_one_poissonPsi :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ poissonPsi q.1 q.2) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_two_poissonPsi.of_le (by norm_num)

/-- Joint continuity of `(α, lam) ↦ poissonPsi α lam` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_poissonPsi :
    ContinuousOn (fun q : ℝ × ℝ ↦ poissonPsi q.1 q.2) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_one_poissonPsi.continuousOn

/-- Joint continuity of `(α, lam) ↦ deriv (fun a ↦ poissonPsi a lam) α` on `(0, ∞)^2`. -/
theorem continuousOn_deriv_poissonPsi_alpha :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun a ↦ poissonPsi a q.2) q.1) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_one_deriv_poissonPsi_alpha.continuousOn

/-- Joint continuity of `(α, lam) ↦ deriv (fun l ↦ poissonPsi α l) lam` on `(0, ∞)^2`. -/
theorem continuousOn_deriv_poissonPsi_lam :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun l ↦ poissonPsi q.1 l) q.2) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_one_deriv_poissonPsi_lam.continuousOn

/-- Joint continuity of `(α, lam) ↦ deriv (fun l ↦ deriv (fun a ↦ poissonPsi a l) α) lam`. -/
theorem continuousOn_mixed_deriv_poissonPsi :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun l ↦ deriv (fun a ↦ poissonPsi a l) q.1) q.2)
      (Ioi 0 ×ˢ Ioi 0) :=
  continuousOn_mixed_series_poissonPsi.congr fun _ hq ↦
    (hasDerivAt_deriv_alpha_poissonPsi_lam hq.1 hq.2).deriv

/-- Joint continuity of `(α, lam) ↦ deriv (fun a ↦ deriv (fun l ↦ poissonPsi a l) lam) α`. -/
theorem continuousOn_deriv_alpha_deriv_lam_poissonPsi :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun a ↦ deriv (fun l ↦ poissonPsi a l) q.2) q.1)
      (Ioi 0 ×ˢ Ioi 0) :=
  continuousOn_mixed_deriv_poissonPsi.congr fun _ hq ↦ mixed_deriv_poissonPsi_comm hq.1 hq.2

/-! ### 2. Logarithmic derivative formulas for `poissonGenRenyiOne` and `poissonShannonEntropy` -/

/-- Logarithmic derivative of `a ↦ poissonPsi a lam` equals `-poissonGenRenyiOne α lam`. -/
theorem hasDerivAt_log_poissonPsi_alpha {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun a ↦ Real.log (poissonPsi a lam)) (-poissonGenRenyiOne α lam) α := by
  refine ((hasDerivAt_poissonPsi_alpha hα hlam).log (poissonPsi_pos hα hlam).ne').congr_deriv ?_
  rw [poissonGenRenyiOne_def, genRenyiEntropyOne_def, ← poissonPsi_def, neg_div, neg_neg]

/-- Representation `H_GR(α, λ) = -∂/∂α log ψ(α, λ)` for `0 < α` and `0 < lam`. -/
theorem poissonGenRenyiOne_eq_neg_deriv_log_poissonPsi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    poissonGenRenyiOne α lam = -deriv (fun a ↦ Real.log (poissonPsi a lam)) α := by
  rw [(hasDerivAt_log_poissonPsi_alpha hα hlam).deriv, neg_neg]

/-- Logarithmic derivative of `a ↦ poissonPsi a lam` at `α = 1` is `-poissonShannonEntropy lam`. -/
theorem hasDerivAt_log_poissonPsi_one {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun a ↦ Real.log (poissonPsi a lam)) (-poissonShannonEntropy lam) 1 := by
  simpa [poissonGenRenyiOne_one hlam] using hasDerivAt_log_poissonPsi_alpha zero_lt_one hlam

/-- Representation `H_SH(λ) = -(∂/∂α log ψ(α, λ))|_{α = 1}` for `0 < lam`. -/
theorem poissonShannonEntropy_eq_neg_deriv_log_poissonPsi_one {lam : ℝ} (hlam : 0 < lam) :
    poissonShannonEntropy lam = -deriv (fun a ↦ Real.log (poissonPsi a lam)) 1 := by
  rw [(hasDerivAt_log_poissonPsi_one hlam).deriv, neg_neg]

/-- Logarithmic derivative of `l ↦ poissonPsi α l` on `(0, ∞)` (`0 < α`, `0 < lam`). -/
theorem hasDerivAt_log_poissonPsi_lam {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ Real.log (poissonPsi α l))
      (deriv (fun l ↦ poissonPsi α l) lam / poissonPsi α lam) lam :=
  (hasDerivAt_poissonPsi_lam hα hlam).differentiableAt.hasDerivAt.log (poissonPsi_pos hα hlam).ne'

private lemma hasDerivAt_deriv_lam_log_poissonPsi_alpha {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (fun a ↦ deriv (fun l ↦ Real.log (poissonPsi a l)) lam)
      (((∑' i : ℕ, (((i : ℝ) - lam) / lam) *
            (1 + α * Real.log (poissonProb lam i)) * poissonProb lam i ^ α) * poissonPsi α lam -
          deriv (fun l ↦ poissonPsi α l) lam * deriv (fun a ↦ poissonPsi a lam) α) /
        poissonPsi α lam ^ 2) α := by
  have heq : (fun a ↦ deriv (fun l ↦ Real.log (poissonPsi a l)) lam) =ᶠ[𝓝 α]
      fun a ↦ deriv (fun l ↦ poissonPsi a l) lam / poissonPsi a lam := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with a ha
    exact (hasDerivAt_log_poissonPsi_lam ha hlam).deriv
  exact ((hasDerivAt_deriv_lam_poissonPsi_alpha hα hlam).div
    (hasDerivAt_poissonPsi_alpha hα hlam).differentiableAt.hasDerivAt
    (poissonPsi_pos hα hlam).ne').congr_of_eventuallyEq heq

/-- Differentiability and mixed-partial identity for `lam ↦ poissonGenRenyiOne α lam`:
`∂/∂λ H_GR(α, λ) = -∂/∂α (∂/∂λ log ψ(α, λ))` for `0 < α` and `0 < lam`. -/
theorem deriv_lam_poissonGenRenyiOne_eq_neg_deriv_alpha_log_poissonPsi {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (poissonGenRenyiOne α)
      (-deriv (fun a ↦ deriv (fun l ↦ Real.log (poissonPsi a l)) lam) α) lam := by
  have heq : poissonGenRenyiOne α =ᶠ[𝓝 lam]
      fun l ↦ -(deriv (fun a ↦ poissonPsi a l) α) / poissonPsi α l := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with l hl
    rw [poissonGenRenyiOne_def, genRenyiEntropyOne_def, ← poissonPsi_def,
      deriv_poissonPsi_alpha hα hl]
  refine (((hasDerivAt_deriv_alpha_poissonPsi_lam hα hlam).neg.div
    (hasDerivAt_poissonPsi_lam hα hlam).differentiableAt.hasDerivAt
    (poissonPsi_pos hα hlam).ne').congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Pi.neg_apply]; rw [(hasDerivAt_deriv_lam_log_poissonPsi_alpha hα hlam).deriv]
  set M := ∑' i : ℕ, (((i : ℝ) - lam) / lam) *
    (1 + α * Real.log (poissonProb lam i)) * poissonProb lam i ^ α; ring

/-- Differentiability of `lam ↦ poissonGenRenyiOne α lam` on `(0, ∞)` for `0 < α`. -/
theorem differentiableOn_poissonGenRenyiOne_lam {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℝ (poissonGenRenyiOne α) (Ioi 0) := fun _ hl ↦
  (deriv_lam_poissonGenRenyiOne_eq_neg_deriv_alpha_log_poissonPsi hα
    hl).differentiableAt.differentiableWithinAt

/-- Joint continuity of `(α, lam) ↦ deriv (poissonGenRenyiOne α) lam` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_deriv_lam_poissonGenRenyiOne :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (poissonGenRenyiOne q.1) q.2) (Ioi 0 ×ˢ Ioi 0) :=
  ((((continuousOn_mixed_deriv_poissonPsi.mul continuousOn_poissonPsi).sub
    (continuousOn_deriv_poissonPsi_lam.mul continuousOn_deriv_poissonPsi_alpha)).div
    (continuousOn_poissonPsi.pow 2)
    fun _ hq ↦ pow_ne_zero 2 (poissonPsi_pos hq.1 hq.2).ne').neg).congr fun _ hq ↦ by
    rw [(deriv_lam_poissonGenRenyiOne_eq_neg_deriv_alpha_log_poissonPsi hq.1 hq.2).deriv,
      (hasDerivAt_deriv_lam_log_poissonPsi_alpha hq.1 hq.2).deriv,
      ← (hasDerivAt_deriv_alpha_poissonPsi_lam hq.1 hq.2).deriv]; rfl

/-! ### 3. Convolution concavity/convexity, strict monotonicity, and floor bounds -/

private lemma strictMonoOn_tsum_poissonProb_of_strictConcaveOn {φ : ℝ → ℝ}
    (hφ : StrictConcaveOn ℝ (Ici 0) φ) (hφ0 : φ 0 = 0)
    (hsum : ∀ {lam : ℝ}, 0 < lam → Summable (fun i : ℕ ↦ ‖φ (poissonProb lam i)‖)) :
    StrictMonoOn (fun lam ↦ ∑' i : ℕ, φ (poissonProb lam i)) (Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt; dsimp only
  let δ : ℝ := l₂ - l₁; have hδ : 0 < δ := sub_pos.mpr hlt
  have hf_norm : Summable (fun k : ℕ ↦ ‖poissonProb δ k‖) :=
    (hasSum_poissonProb δ).summable.congr fun k ↦
      (Real.norm_of_nonneg (poissonProb_nonneg hδ.le k)).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm (hsum hl₁)
  rw [tsum_poissonProb δ, one_mul] at hcauchy
  have hterm_lt : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), poissonProb δ k * φ (poissonProb l₁ (n - k))) <
        φ (poissonProb l₂ n) := fun n ↦ by
    let w : ℕ → ℝ := fun k ↦
      if k ≤ n then poissonProb δ k else 1 - ∑ j ∈ Finset.range (n + 1), poissonProb δ j
    let x : ℕ → ℝ := fun k ↦ if k ≤ n then poissonProb l₁ (n - k) else 0
    have hrem_pos : 0 < 1 - ∑ j ∈ Finset.range (n + 1), poissonProb δ j := by
      have hsub : (∑ j ∈ Finset.range (n + 1), poissonProb δ j) + poissonProb δ (n + 1) ≤ 1 := by
        rw [← Finset.sum_range_succ, ← tsum_poissonProb δ]
        exact (hasSum_poissonProb δ).summable.sum_le_tsum (Finset.range (n + 2))
          fun j _ ↦ poissonProb_nonneg hδ.le j
      linarith [poissonProb_pos hδ (n + 1)]
    have hw_pos : ∀ k ∈ Finset.range (n + 2), 0 < w k := fun k _ ↦ by
      dsimp [w]; split_ifs <;> [exact poissonProb_pos hδ k; exact hrem_pos]
    have hw_sum : (∑ k ∈ Finset.range (n + 2), w k) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_congr (g := fun k ↦ poissonProb δ k) rfl
        fun k hk ↦ by simp [w, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]]; simp [w]
    have hx_mem : ∀ k ∈ Finset.range (n + 2), x k ∈ Ici (0 : ℝ) := fun k _ ↦ by
      dsimp [x]; split_ifs <;> [exact poissonProb_nonneg hl₁.le _; exact le_rfl]
    have hx_ne : ∃ j ∈ Finset.range (n + 2), ∃ k ∈ Finset.range (n + 2), x j ≠ x k :=
      ⟨0, Finset.mem_range.mpr (by omega), n + 1, Finset.mem_range.mpr (by omega),
        by simpa [x] using (poissonProb_pos hl₁ n).ne'⟩
    have hjensen := hφ.lt_map_sum hw_pos hw_sum hx_mem hx_ne
    have hwx : (∑ k ∈ Finset.range (n + 2), w k • x k) = poissonProb l₂ n := by
      rw [Finset.sum_range_succ, Finset.sum_congr
        (g := fun k ↦ poissonProb δ k * poissonProb l₁ (n - k)) rfl
        fun k hk ↦ by simp [w, x, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]]
      simp [x, sum_poissonProb_mul, show δ + l₁ = l₂ by dsimp [δ]; ring]
    have hwφ : (∑ k ∈ Finset.range (n + 2), w k • φ (x k)) =
        ∑ k ∈ Finset.range (n + 1), poissonProb δ k * φ (poissonProb l₁ (n - k)) := by
      rw [Finset.sum_range_succ, Finset.sum_congr
        (g := fun k ↦ poissonProb δ k * φ (poissonProb l₁ (n - k))) rfl
        fun k hk ↦ by simp [w, x, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]]; simp [x, hφ0]
    rwa [hwx, hwφ] at hjensen
  rw [← hcauchy.tsum_eq]
  exact hcauchy.summable.tsum_lt_tsum (fun n ↦ (hterm_lt n).le) (hterm_lt 0) (hsum hl₂).of_norm

/-- For `0 < α < 1`, `lam ↦ poissonPsi α lam` is strictly increasing on `(0, ∞)`. -/
theorem poissonPsi_strictMonoOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (poissonPsi α) (Ioi 0) := by
  have hmono := strictMonoOn_tsum_poissonProb_of_strictConcaveOn
    (Real.strictConcaveOn_rpow hα0 hα1) (Real.zero_rpow hα0.ne') fun {lam} hlam ↦
      (summable_poissonProb_rpow hα0 hlam).congr fun i ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg (poissonProb_nonneg hlam.le i) α)).symm
  intro l₁ hl₁ l₂ hl₂ hlt; simpa [poissonPsi_def, discretePsi_def] using hmono hl₁ hl₂ hlt

private lemma two_pi_floor_pos {lam : ℝ} (hlam : 1 ≤ lam) :
    0 < 2 * Real.pi * (Nat.floor lam : ℝ) := by
  have hn : (0 : ℝ) < Nat.floor lam := by
    exact_mod_cast (Nat.le_floor (by exact_mod_cast hlam) : 1 ≤ Nat.floor lam)
  positivity

/-- Floor lower bound `(2 * π * ⌊λ⌋₊) ^ ((1 - α) / 2) ≤ ψ(α, λ)` for `0 < α < 1` and `1 ≤ lam`. -/
theorem poissonPsi_ge_two_pi_floor_rpow {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 1 ≤ lam) :
    (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - α) / 2) ≤ poissonPsi α lam := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have h2pi := (two_pi_floor_pos hlam).le
  have hrpow := Real.rpow_le_rpow_of_nonpos (poissonMode_pos hlam_pos)
    (poissonMode_lt_inv_sqrt_floor hlam).le (sub_nonpos.mpr hα1.le)
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi, ← Real.rpow_mul h2pi,
    show -(1 / 2 : ℝ) * (α - 1) = (1 - α) / 2 by ring] at hrpow
  exact hrpow.trans (poissonMode_rpow_le_poissonPsi hα0 hα1 hlam_pos)

/-- For `1 < α`, `lam ↦ poissonPsi α lam` is strictly decreasing on `(0, ∞)`. -/
theorem poissonPsi_strictAntiOn {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (poissonPsi α) (Ioi 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmono := strictMonoOn_tsum_poissonProb_of_strictConcaveOn (strictConvexOn_rpow hα).neg
    (by simp [Real.zero_rpow hα0.ne']) fun {lam} hlam ↦
      (summable_poissonProb_rpow hα0 hlam).congr fun i ↦ by
        rw [Pi.neg_apply, norm_neg,
          Real.norm_of_nonneg (Real.rpow_nonneg (poissonProb_nonneg hlam.le i) α)]
  intro l₁ hl₁ l₂ hl₂ hlt
  have hlt_neg := hmono hl₁ hl₂ hlt; dsimp only [Pi.neg_apply] at hlt_neg
  rw [tsum_neg, tsum_neg, neg_lt_neg_iff] at hlt_neg
  simpa [poissonPsi_def, discretePsi_def] using hlt_neg

/-- Floor upper bound `ψ(α, λ) ≤ (2 * π * ⌊λ⌋₊) ^ (-(α - 1) / 2)` for `1 < α` and `1 ≤ lam`. -/
theorem poissonPsi_le_two_pi_floor_rpow {α lam : ℝ} (hα : 1 < α) (hlam : 1 ≤ lam) :
    poissonPsi α lam ≤ (2 * Real.pi * (Nat.floor lam : ℝ)) ^ (-(α - 1) / 2) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have h2pi := (two_pi_floor_pos hlam).le
  have hrpow := Real.rpow_le_rpow (poissonMode_pos hlam_pos).le
    (poissonMode_lt_inv_sqrt_floor hlam).le (sub_nonneg.mpr hα.le)
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi, ← Real.rpow_mul h2pi,
    show -(1 / 2 : ℝ) * (α - 1) = -(α - 1) / 2 by ring] at hrpow
  exact (poissonPsi_le_poissonMode_rpow hα hlam_pos).trans hrpow

/-- Strict monotonicity of the Poisson Shannon entropy `poissonShannonEntropy` on `(0, ∞)`. -/
theorem poissonShannonEntropy_strictMonoOn :
    StrictMonoOn poissonShannonEntropy (Ioi 0) := by
  have hmono := strictMonoOn_tsum_poissonProb_of_strictConcaveOn
    Real.strictConcaveOn_negMulLog Real.negMulLog_zero fun {lam} hlam ↦
      (summable_poissonProb_mul_log hlam).neg.congr fun i ↦ by
        rw [Real.norm_of_nonneg (Real.negMulLog_nonneg (poissonProb_nonneg hlam.le i)
          (poissonProb_lt_one hlam i).le), Real.negMulLog, neg_mul]
  have heq : ∀ l : ℝ, (∑' i : ℕ, Real.negMulLog (poissonProb l i)) = poissonShannonEntropy l :=
    fun l ↦ by
      rw [poissonShannonEntropy_def, shannonEntropy_def, ← tsum_neg]
      exact tsum_congr fun i ↦ by rw [Real.negMulLog, neg_mul]
  intro l₁ hl₁ l₂ hl₂ hlt; have hlt' := hmono hl₁ hl₂ hlt; dsimp only at hlt'
  rwa [heq l₁, heq l₂] at hlt'

end Papers.arxiv_2411_16913
