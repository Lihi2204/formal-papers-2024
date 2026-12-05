module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05564.FluidDuality
public import Papers.arxiv_2407_05564.PsiSensitivity
public import Papers.arxiv_2407_05564.RegretExecutionBridge
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Single-Epoch Regret Error Bounds for Algorithm 3

Establishes parameter bounds derived from Assumptions (A1)–(A3) (including `1 ≤ N, 1 ≤ K`,
`χ₀ ≤ √N (1 + A₀) (1 + B₀)`, and the initial-horizon benchmark gap) together with the per-epoch
conditional expectation identity and error bounds (`error1`, `error3`, `error4a`, `error4b`) on the
good tracking event `PreGood` used in Section 4.3 of `arXiv:2407.05564`.

## Main declarations

- `Papers.arxiv_2407_05564.assumptions_one_le_NK`,
  `Papers.arxiv_2407_05564.fluidRevenue_le_one_and_mnlDenom_le`,
  `Papers.arxiv_2407_05564.head_gap_bound`: structural parameter and head-gap bounds.
- `Papers.arxiv_2407_05564.setIntegral_preGood_epochProfit_eq_psiOptVal`: conditional expectation
  of epoch profit equals `psiOptVal` on `PreGood`.
- `Papers.arxiv_2407_05564.error1_stepFit_le`, `Papers.arxiv_2407_05564.error3_martS_le`,
  `Papers.arxiv_2407_05564.error4a_martGamma_le`,
  `Papers.arxiv_2407_05564.error4b_driftGamma_le`: first-order and `StepFit` per-epoch errors.

## Source correspondence

- Section 4.3 (`\label{sec:complete}`, `\label{eq:proof-complete-2}`–`\label{eq:proof-complete-5}`)
  of `arxiv.tex`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Preorder MeasureTheory ProbabilityTheory

section ParameterAndBenchmarkHelpers

/-- Positivity and scaling consequences of Assumptions (A1)–(A3): `1 ≤ N`, `1 ≤ K`, `ρ₀ < B₀ K`,
and `1 ≤ (1 + B₀ K) / ρ₀`. -/
lemma assumptions_one_le_NK {N M : ℕ} {model : MNLAssortmentModel N M}
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    1 ≤ N ∧ 1 ≤ K ∧ ρ₀ < B₀ * (K : ℝ) ∧ 1 ≤ (1 + B₀ * (K : ℝ)) / ρ₀ ∧
      1 ≤ (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 := by
  have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
  have hx01 := ((fluidFeasible_iff model K γ₀ xF).mp hfl).1
  have hxK := ((fluidFeasible_iff model K γ₀ xF).mp hfl).2.1
  have hN_pos : 0 < N := by
    by_contra hle
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hle
    subst hN0
    have h0 : ∑ i : Fin 0, model.v i * xF i = 0 := Finset.sum_empty
    linarith [hA.denom_slack_gt_ρ₀, hA.ρ₀_pos]
  have hsum_le : ∑ i : Fin N, model.v i * xF i ≤ B₀ * (K : ℝ) := by
    calc ∑ i : Fin N, model.v i * xF i
        ≤ ∑ i : Fin N, B₀ * xF i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hA.v_le_B₀ i) (hx01 i).1
      _ = B₀ * ∑ i : Fin N, xF i := by rw [← Finset.mul_sum]
      _ ≤ B₀ * (K : ℝ) := mul_le_mul_of_nonneg_left hxK hA.B₀_pos.le
  have hρ_lt : ρ₀ < B₀ * (K : ℝ) := lt_of_lt_of_le hA.denom_slack_gt_ρ₀ hsum_le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    by_contra hle
    push Not at hle
    have hK0 : (K : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hK0, mul_zero] at hρ_lt
    linarith [hA.ρ₀_pos]
  have h1_div : 1 ≤ (1 + B₀ * (K : ℝ)) / ρ₀ := by
    rw [one_le_div hA.ρ₀_pos]
    linarith [hA.ρ₀_pos]
  have h2_div : 1 ≤ (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hA.ρ₀_pos)]
    exact pow_le_pow_left₀ hA.ρ₀_pos.le (by linarith) 2
  exact ⟨Nat.succ_le_of_lt hN_pos, Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos), hρ_lt, h1_div,
    h2_div⟩

/-- Upper bound `χ₀ ≤ √N (1 + A₀) (1 + B₀)` implied by Assumption (A3) on the active basis. -/
lemma assumptions_chi0_le {N M : ℕ} {model : MNLAssortmentModel N M}
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    χ₀ ≤ Real.sqrt N * (1 + A₀) * (1 + B₀) := by
  have hN1 := (assumptions_one_le_NK hA).1
  have hA₀_nn := hA.A₀_nonneg
  have hB₀_nn := hA.B₀_pos.le
  obtain ⟨_, hbind, _, hσ⟩ := hA.local_stability 0 0
    (fun _ ↦ by simp [hA.ρ₀_pos.le]) (by simp [hA.ρ₀_pos.le])
  simp only [add_zero] at hbind hσ
  let Bmat : Matrix (Fin N) (Fin N) ℝ := (psiStdMatrix model γ₀).submatrix B id
  have hσ_T : χ₀ ≤ (Matrix.transpose Bmat).singularValue (N - 1) := by
    rw [Matrix.singularValue_transpose]
    exact hσ hN1
  let r₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN1⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single r₀ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, Real.norm_eq_abs, sq_abs, Pi.single_apply]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e₀])
  have hmul_le : χ₀ ≤ ‖(Matrix.transpose Bmat).toEuclideanLin e₀‖ := by
    have hst := Matrix.singularValue_min_mul_norm_le_norm_apply hN1 (Matrix.transpose Bmat) e₀
    rw [he₀_norm, mul_one] at hst
    exact hσ_T.trans hst
  have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
  have hx01 := ((fluidFeasible_iff model K γ₀ xF).mp hfl).1
  have hbind_xF := hbind xF (hA.xF_opt.isPsiOptimal model)
  have hcol_le : ∀ i : Fin N, |psiStdMatrix model γ₀ (B r₀) i| ≤ (1 + A₀) * (1 + B₀) := by
    intro i
    have h1B : 1 ≤ (1 + A₀) * (1 + B₀) := by nlinarith
    cases hB : B r₀ with
    | cap =>
      simp only [psiStdMatrix_apply, abs_one]
      exact h1B
    | denom =>
      rw [psiStdMatrix_apply, abs_of_pos (model.v_pos i)]
      exact (hA.v_le_B₀ i).trans (by nlinarith)
    | upper i' =>
      simp only [psiStdMatrix_apply]
      split_ifs
      · simpa only [abs_one] using h1B
      · simpa only [abs_zero] using (by positivity : (0 : ℝ) ≤ (1 + A₀) * (1 + B₀))
    | lower i' =>
      simp only [psiStdMatrix_apply]
      split_ifs
      · simpa only [abs_neg, abs_one] using h1B
      · simpa only [abs_zero] using (by positivity : (0 : ℝ) ≤ (1 + A₀) * (1 + B₀))
    | resource j =>
      have hmem : PsiConstraintIdx.resource j ∈ Set.range B := ⟨r₀, hB⟩
      rw [← hbind_xF] at hmem
      have heq : Matrix.mulVec (psiStdMatrix model γ₀) xF (.resource j) =
          psiStdRhs K γ₀ (mnlDenom model xF) (.resource j) := hmem
      rw [(psiStdMatrix_mulVec_eq model γ₀ xF).2.1 j, psiStdRhs_apply] at heq
      dsimp only at heq
      have hden_pos : 0 < mnlDenom model xF := mnlDenom_pos model fun i' ↦ (hx01 i').1
      have hγ_mul : γ₀ j * mnlDenom model xF =
          ∑ i' : Fin N, model.A i' j * (model.v i' * xF i') := by
        rw [mnlDenom_def]
        have hsub : ∑ i' : Fin N, (model.A i' j - γ₀ j) * model.v i' * xF i' =
            (∑ i' : Fin N, model.A i' j * (model.v i' * xF i')) -
              γ₀ j * ∑ i' : Fin N, model.v i' * xF i' := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring
        linarith
      have hsumA_le : ∑ i' : Fin N, model.A i' j * (model.v i' * xF i') ≤
          A₀ * mnlDenom model xF := by
        rw [mnlDenom_def]
        have hvx_nn : 0 ≤ ∑ i' : Fin N, model.v i' * xF i' :=
          Finset.sum_nonneg fun i' _ ↦ mul_nonneg (model.v_pos i').le (hx01 i').1
        calc ∑ i' : Fin N, model.A i' j * (model.v i' * xF i')
            ≤ ∑ i' : Fin N, A₀ * (model.v i' * xF i') := Finset.sum_le_sum fun i' _ ↦
              mul_le_mul_of_nonneg_right (hA.A_le_A₀ i' j)
                (mul_nonneg (model.v_pos i').le (hx01 i').1)
          _ = A₀ * ∑ i' : Fin N, model.v i' * xF i' := by rw [← Finset.mul_sum]
          _ ≤ A₀ * (1 + ∑ i' : Fin N, model.v i' * xF i') := by nlinarith
      have hγ_le_A₀ : γ₀ j ≤ A₀ := by
        have h1 : γ₀ j * mnlDenom model xF ≤ A₀ * mnlDenom model xF := by linarith
        exact le_of_mul_le_mul_right h1 hden_pos
      have hγ_nn : 0 ≤ γ₀ j := le_trans hA.γmin_pos.le (hA.γmin_le_γ₀ j)
      have hdiff_abs : |model.A i j - γ₀ j| ≤ A₀ := by
        rw [abs_le]
        constructor <;> linarith [model.A_nonneg i j, hA.A_le_A₀ i j]
      rw [psiStdMatrix_apply, abs_mul, abs_of_pos (model.v_pos i)]
      exact (mul_le_mul hdiff_abs (hA.v_le_B₀ i) (model.v_pos i).le hA₀_nn).trans
        (by nlinarith)
  have hnorm_sq : ‖(Matrix.transpose Bmat).toEuclideanLin e₀‖ ^ 2 ≤
      (Real.sqrt N * (1 + A₀) * (1 + B₀)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcomp : ∀ i : Fin N, ‖((Matrix.transpose Bmat).toEuclideanLin e₀).ofLp i‖ ^ 2 ≤
        ((1 + A₀) * (1 + B₀)) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      have hval : ((Matrix.transpose Bmat).toEuclideanLin e₀).ofLp i =
          psiStdMatrix model γ₀ (B r₀) i := by
        change Matrix.mulVec (Matrix.transpose Bmat) e₀.ofLp i = _
        simp [Bmat, Matrix.mulVec, dotProduct, e₀, Pi.single_apply]
      rw [hval, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcol_le i) 2
    calc ∑ i : Fin N, ‖((Matrix.transpose Bmat).toEuclideanLin e₀).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin N, ((1 + A₀) * (1 + B₀)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (N : ℝ) * ((1 + A₀) * (1 + B₀)) ^ 2 := by simp
      _ = Real.sqrt N ^ 2 * ((1 + A₀) * (1 + B₀)) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg N)]
      _ = (Real.sqrt N * (1 + A₀) * (1 + B₀)) ^ 2 := by ring
  have hnorm_le : ‖(Matrix.transpose Bmat).toEuclideanLin e₀‖ ≤
      Real.sqrt N * (1 + A₀) * (1 + B₀) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  exact hmul_le.trans hnorm_le

/-- Bounds on `fluidRevenue` and `mnlDenom` at a fluid-optimal solution `xF`. -/
lemma fluidRevenue_le_one_and_mnlDenom_le {N M : ℕ} {model : MNLAssortmentModel N M}
    {K : ℕ} {γ₀ : Fin M → ℝ} {B₀ : ℝ} {xF : Fin N → ℝ}
    (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) (hxF : IsFluidOptimal model K γ₀ xF) :
    0 ≤ fluidRevenue model xF ∧ fluidRevenue model xF ≤ 1 ∧
      mnlDenom model xF ≤ 1 + B₀ * (K : ℝ) := by
  have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hxF).1
  have hx01 := ((fluidFeasible_iff model K γ₀ xF).mp hfl).1
  have hxK := ((fluidFeasible_iff model K γ₀ xF).mp hfl).2.1
  have hden_pos : 0 < mnlDenom model xF := mnlDenom_pos model fun i ↦ (hx01 i).1
  have hrev_nn : 0 ≤ fluidRevenue model xF := fluidRevenue_nonneg model fun i ↦ (hx01 i).1
  have hrev_le : fluidRevenue model xF ≤ 1 := by
    rw [fluidRevenue_def, div_le_one hden_pos, mnlDenom_def]
    have hnum : ∑ i : Fin N, model.r i * model.v i * xF i ≤ ∑ i : Fin N, model.v i * xF i :=
      Finset.sum_le_sum fun i _ ↦ by
        nlinarith [model.r_le_one i, mul_nonneg (model.v_pos i).le (hx01 i).1]
    linarith
  have hden_le : mnlDenom model xF ≤ 1 + B₀ * (K : ℝ) := by
    rw [mnlDenom_def]
    have hsum : ∑ i : Fin N, model.v i * xF i ≤ B₀ * (K : ℝ) := by
      calc ∑ i : Fin N, model.v i * xF i
          ≤ ∑ i : Fin N, B₀ * xF i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hB₀ i) (hx01 i).1
        _ = B₀ * ∑ i : Fin N, xF i := by rw [← Finset.mul_sum]
        _ ≤ B₀ * (K : ℝ) := mul_le_mul_of_nonneg_left hxK hB₀_nn
    linarith
  exact ⟨hrev_nn, hrev_le, hden_le⟩

/-- Upper bound on the final `Bcut + 1` benchmark epochs relative to `1 / ρ₀²`. -/
lemma head_gap_bound {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    ((Bcut A₀ γmin : ℝ) + 1) * mnlDenom model xF * fluidRevenue model xF ≤
      5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 3 / ρ₀ ^ 2 := by
  have hA₀_nn := hA.A₀_nonneg
  have hB₀_nn := hA.B₀_pos.le
  have hρ₀_pos := hA.ρ₀_pos
  obtain ⟨_, _, _, h1_div_ρ, _⟩ := assumptions_one_le_NK hA
  obtain ⟨hfr0, hfr1, hden_le⟩ := fluidRevenue_le_one_and_mnlDenom_le hB₀_nn hA.v_le_B₀ hA.xF_opt
  have hBcut := Bcut_le_real hA₀_nn hA.γmin_pos
  have h4Aγ : 4 * A₀ / γmin ≤ 4 * A₀ / ρ₀ :=
    div_le_div_of_nonneg_left (by linarith) hρ₀_pos hA.ρ₀_lt_γmin.le
  have hB_le : (Bcut A₀ γmin : ℝ) + 1 ≤ 5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) / ρ₀ := by
    have h45 : (Bcut A₀ γmin : ℝ) + 1 ≤ 4 * A₀ / ρ₀ + 5 := by linarith
    have h5_mul : 4 * A₀ / ρ₀ + 5 ≤ (4 * A₀ + 5 * (1 + B₀ * (K : ℝ))) / ρ₀ := by
      have h5 : 5 ≤ 5 * ((1 + B₀ * (K : ℝ)) / ρ₀) := by linarith
      linarith [show 4 * A₀ / ρ₀ + 5 * ((1 + B₀ * (K : ℝ)) / ρ₀) =
        (4 * A₀ + 5 * (1 + B₀ * (K : ℝ))) / ρ₀ by ring]
    have hnum : 4 * A₀ + 5 * (1 + B₀ * (K : ℝ)) ≤ 5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) := by
      have h1BK : 1 ≤ 1 + B₀ * (K : ℝ) := by
        linarith [mul_nonneg hB₀_nn (Nat.cast_nonneg (α := ℝ) K)]
      nlinarith
    exact h45.trans (h5_mul.trans (div_le_div_of_nonneg_right hnum hρ₀_pos.le))
  have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
  have hden_pos : 0 < mnlDenom model xF :=
    mnlDenom_pos model fun i ↦ (((fluidFeasible_iff model K γ₀ xF).mp hfl).1 i).1
  have hs_rev : mnlDenom model xF * fluidRevenue model xF ≤ 1 + B₀ * (K : ℝ) :=
    (mul_le_of_le_one_right hden_pos.le hfr1).trans hden_le
  have hprod : ((Bcut A₀ γmin : ℝ) + 1) * (mnlDenom model xF * fluidRevenue model xF) ≤
      (5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) / ρ₀) * (1 + B₀ * (K : ℝ)) :=
    mul_le_mul hB_le hs_rev (mul_nonneg hden_pos.le hfr0) (by positivity)
  have hmul_rho : (5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀) * 1 ≤
      (5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀) * ((1 + B₀ * (K : ℝ)) / ρ₀) :=
    mul_le_mul_of_nonneg_left h1_div_ρ (by positivity)
  linarith [show ((5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) / ρ₀) * (1 + B₀ * (K : ℝ))) =
      (5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀) * 1 by ring,
    show (5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀) * ((1 + B₀ * (K : ℝ)) / ρ₀) =
      5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 3 / ρ₀ ^ 2 by ring,
    show ((Bcut A₀ γmin : ℝ) + 1) * mnlDenom model xF * fluidRevenue model xF =
      ((Bcut A₀ γmin : ℝ) + 1) * (mnlDenom model xF * fluidRevenue model xF) by ring]

end ParameterAndBenchmarkHelpers

section SingleEpochErrorBounds

private lemma one_div_mul_le_one_div_min_sq {ρ₀ χ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hχ₀ : 0 < χ₀) :
    1 / (ρ₀ * χ₀) ≤ 1 / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
  have hmin_pos : 0 < min (ρ₀ ^ 2) (χ₀ ^ 2) := lt_min (sq_pos_of_pos hρ₀) (sq_pos_of_pos hχ₀)
  refine div_le_div_of_nonneg_left zero_le_one hmin_pos ?_
  rcases le_total ρ₀ χ₀ with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

private lemma sqrt_nat_le_self (n : ℕ) (hn : 1 ≤ n) : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith

/-- On `PreGood`, the set integral of epoch `k + 1` profit equals the set integral of
`psiOptVal model K (epochGamma k) (epochS k)`. -/
lemma setIntegral_preGood_epochProfit_eq_psiOptVal {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    let E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
    ∫ ω in E, epochProfit model (ω (k + 1)).purchases ∂P =
      ∫ ω in E, psiOptVal model K (epochGamma model T C₀ k ω) (epochS T τ₀ k ω) ∂P := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set P := resolveMeasure model K T C₀ τ₀
  set E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
  have hk_lt : k < τ₀ := by omega
  obtain ⟨hInt_ep, hcond⟩ := epochProfit_integrable_and_condExp model K T C₀ hk_lt
    hA.B₀_pos.le hA.v_le_B₀
  have hE_pi : MeasurableSet[Filtration.piLE k] E :=
    preGood_measurableSet model K T C₀ τ₀ A₀ B₀ ρ₀ k
  have hE_meas : MeasurableSet E := Filtration.piLE.le k _ hE_pi
  have hcond_eq := setIntegral_condExp (Filtration.piLE.le k) hInt_ep hE_pi
  rw [← hcond_eq]
  refine setIntegral_congr_ae hE_meas ?_
  filter_upwards [hcond] with ω hω hωE
  rw [hω]
  have hact := (preGood_implies_activePrefix_and_tracking model hA T hk hωE).1 k le_rfl
  have hpsi := hact.isPsiOptimal
  have heq_g : epochGammaHist model T C₀ k (frestrictLe k ω) = epochGamma model T C₀ k ω := by
    ext j; exact (epochGamma_def model T C₀ k ω j).symm
  rw [heq_g, ← epochS_def, ← epochX_def] at hpsi
  exact isPsiOptimal_eq_psiOptVal model hpsi

private lemma setIntegral_preGood_compl_mart_abs_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) {f : EpochTraj N → ℝ} {E : Set (EpochTraj N)}
    (hE : MeasurableSet E)
    (hf_int : Integrable f (resolveMeasure model K T C₀ τ₀))
    (hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) (resolveMeasure model K T C₀ τ₀)) :
    let P := resolveMeasure model K T C₀ τ₀
    |∫ ω in Eᶜ, f ω ∂P| ≤
      Real.sqrt (P.real Eᶜ) * Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  dsimp only
  set P := resolveMeasure model K T C₀ τ₀
  have hEc : MeasurableSet Eᶜ := hE.compl
  have h1 : |∫ ω in Eᶜ, f ω ∂P| ≤ ∫ ω in Eᶜ, |f ω| ∂P := abs_integral_le_integral_abs
  have hind : ∫ ω in Eᶜ, |f ω| ∂P =
      ∫ ω, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * |f ω| ∂P := by
    rw [← integral_indicator hEc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ Eᶜ
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hg_sq : (fun ω ↦ (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
      Eᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ Eᶜ <;> simp [hω]
  have hg_int : Integrable (fun ω ↦ (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) P := by
    rw [hg_sq]; exact (integrable_const (1 : ℝ)).indicator hEc
  have hf_abs2 : Integrable (fun ω ↦ (|f ω|) ^ 2) P := by
    simpa only [sq_abs] using hf2_int
  have hprod_int : Integrable (fun ω ↦ Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * |f ω|) P := by
    have heq : (fun ω ↦ Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * |f ω|) =
        Eᶜ.indicator (fun ω ↦ |f ω|) := by
      ext ω; by_cases hω : ω ∈ Eᶜ <;> simp [hω]
    rw [heq]; exact hf_int.abs.indicator hEc
  have hcs := integral_mul_le_sqrt hg_int hf_abs2 hprod_int
  have hid_g : ∫ ω, (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real Eᶜ := by
    rw [hg_sq, integral_indicator_const (1 : ℝ) hEc, smul_eq_mul, mul_one]
  have hid_f : ∫ ω, (|f ω|) ^ 2 ∂P = ∫ ω, (f ω) ^ 2 ∂P := by simp only [sq_abs]
  rw [hid_g, hid_f] at hcs
  exact h1.trans (hind.trans_le hcs)

private lemma setIntegral_preGood_mart_eq_neg {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) {X : ℕ → EpochTraj N → ℝ}
    (hmart : Martingale X Filtration.piLE (resolveMeasure model K T C₀ τ₀))
    (hX0 : ∀ ω, X 0 ω = 0) {k : ℕ} {E : Set (EpochTraj N)} (hE : MeasurableSet E) :
    let P := resolveMeasure model K T C₀ τ₀
    ∫ ω in E, X k ω ∂P = - ∫ ω in Eᶜ, X k ω ∂P := by
  dsimp only
  set P := resolveMeasure model K T C₀ τ₀
  have hwhole : ∫ ω, X k ω ∂P = 0 := by
    have heq := hmart.setIntegral_eq (Nat.zero_le k) MeasurableSet.univ
    simp only [Measure.restrict_univ] at heq
    rw [← heq]
    simp [hX0]
  have hadd := integral_add_compl hE (hmart.integrable k)
  linarith

private lemma epochPrep {N M : ℕ} {model : MNLAssortmentModel N M}
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
    0 ≤ A₀ ∧ 0 ≤ B₀ ∧ 0 < ρ₀ ∧ 0 < χ₀ ∧
      k < τ₀ ∧ (0 : ℝ) < ((τ₀ - k : ℕ) : ℝ) ∧ MeasurableSet E := by
  have hBcut := two_le_Bcut A₀ γmin
  have hk_lt : k < resolveNumEpochs model T xF := by omega
  refine ⟨hA.A₀_nonneg, hA.B₀_pos.le, hA.ρ₀_pos, hA.χ₀_pos, hk_lt, ?_, ?_⟩
  · exact_mod_cast (by omega : 0 < resolveNumEpochs model T xF - k)
  · exact Filtration.piLE.le k _
      (preGood_measurableSet model K T (fun j ↦ (T : ℝ) * γ₀ j)
        (resolveNumEpochs model T xF) A₀ B₀ ρ₀ k)

/-- Upper bound on the epoch-`k` profit loss from `PreGood ∧ ¬ StepFit`. -/
lemma error1_stepFit_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    let E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
    let Fset : Set (EpochTraj N) := {ω | StepFit K T τ₀ A₀ γmin k ω}
    ∫ ω in E ∩ Fsetᶜ, epochProfit model (ω (k + 1)).purchases ∂P ≤
      240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (ρ₀ ^ 2 * (((τ₀ - k : ℕ) : ℝ) ^ 2)) := by
  extract_lets C₀ τ₀ P E Fset
  set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
  obtain ⟨hA₀_nn, hB₀_nn, hρ₀_pos, -, hk_lt, hu_pos, hE_meas⟩ := epochPrep hA T hk
  have hγmin_pos := hA.γmin_pos
  have hF_meas : MeasurableSet Fset := stepFit_measurableSet K T τ₀ A₀ γmin k
  have hEF_meas : MeasurableSet (E ∩ Fsetᶜ) := hE_meas.inter hF_meas.compl
  have hInt_ep : Integrable (fun ω ↦ epochProfit model (ω (k + 1)).purchases) P :=
    (epochProfit_integrable_and_condExp model K T C₀ hk_lt hB₀_nn hA.v_le_B₀).1
  obtain ⟨hInt_ep2, hBd_ep2⟩ :=
    epochProfit_sq_integrable_and_integral_le model K T C₀ hk_lt hB₀_nn hA.v_le_B₀
  obtain ⟨_, _, _, _, h2_div_ρ⟩ := assumptions_one_le_NK hA
  have hA1_ge1 : (1 : ℝ) ≤ 1 + A₀ := by linarith
  have hBK1_ge1 : (1 : ℝ) ≤ 1 + B₀ * (K : ℝ) := by
    linarith [mul_nonneg hB₀_nn (Nat.cast_nonneg (α := ℝ) K)]
  have hind_eq : ∫ ω in E ∩ Fsetᶜ, epochProfit model (ω (k + 1)).purchases ∂P =
      ∫ ω, (E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) ω *
        epochProfit model (ω (k + 1)).purchases ∂P := by
    rw [← integral_indicator hEF_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ E ∩ Fsetᶜ <;> simp [hω]
  have hg_sq : (fun ω ↦ ((E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
      (E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ E ∩ Fsetᶜ <;> simp [hω]
  have hg_int : Integrable (fun ω ↦ ((E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) P := by
    rw [hg_sq]; exact (integrable_const (1 : ℝ)).indicator hEF_meas
  have hprod_int : Integrable (fun ω ↦ (E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) ω *
      epochProfit model (ω (k + 1)).purchases) P := by
    have heq : (fun ω ↦ (E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) ω *
        epochProfit model (ω (k + 1)).purchases) =
        (E ∩ Fsetᶜ).indicator (fun ω ↦ epochProfit model (ω (k + 1)).purchases) := by
      ext ω; by_cases hω : ω ∈ E ∩ Fsetᶜ <;> simp [hω]
    rw [heq]; exact hInt_ep.indicator hEF_meas
  have hcs := integral_mul_le_sqrt hg_int hInt_ep2 hprod_int
  have hid_g : ∫ ω, ((E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real (E ∩ Fsetᶜ) := by
    rw [hg_sq, integral_indicator_const (1 : ℝ) hEF_meas, smul_eq_mul, mul_one]
  rw [hid_g] at hcs
  have hprob := preGood_and_not_stepFit_prob_le model hA T hk
  have hsq1 : Real.sqrt (P.real (E ∩ Fsetᶜ)) ≤
      80 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (ρ₀ ^ 2 * u ^ 2) := by
    have hpow_le : 1 + (2 * A₀ / γmin) ^ 2 ≤
        4 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 := by
      have hdiv_le : 2 * A₀ / γmin ≤ 2 * A₀ / ρ₀ :=
        div_le_div_of_nonneg_left (by linarith) hρ₀_pos hA.ρ₀_lt_γmin.le
      have hsq_le : (2 * A₀ / γmin) ^ 2 ≤ 4 * A₀ ^ 2 / ρ₀ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdiv_le 2
        linarith [show (2 * A₀ / ρ₀) ^ 2 = 4 * A₀ ^ 2 / ρ₀ ^ 2 by ring]
      calc 1 + (2 * A₀ / γmin) ^ 2
          ≤ (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 + 4 * A₀ ^ 2 / ρ₀ ^ 2 := add_le_add h2_div_ρ hsq_le
        _ = ((1 + B₀ * (K : ℝ)) ^ 2 + 4 * A₀ ^ 2) / ρ₀ ^ 2 := by ring
        _ ≤ 4 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have h1A : 1 ≤ (1 + A₀) ^ 2 := one_le_pow₀ hA1_ge1
            have hA4 : 4 * A₀ ^ 2 ≤ 4 * (1 + A₀) ^ 2 := by nlinarith
            have hBK2 : 1 ≤ (1 + B₀ * (K : ℝ)) ^ 2 := one_le_pow₀ hBK1_ge1
            nlinarith
    have h384 : (384 : ℝ) * (1 + B₀ * (K : ℝ)) ^ 4 * (1 + (2 * A₀ / γmin) ^ 4) / u ^ 4 ≤
        (80 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (ρ₀ ^ 2 * u ^ 2)) ^ 2 := by
      have hrhs : (80 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (ρ₀ ^ 2 * u ^ 2)) ^ 2 =
          400 * (1 + B₀ * (K : ℝ)) ^ 4 *
            (4 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2) ^ 2 / u ^ 4 := by ring
      rw [hrhs]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1_4 : 1 + (2 * A₀ / γmin) ^ 4 ≤
          (4 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2) ^ 2 :=
        (by nlinarith [sq_nonneg (2 * A₀ / γmin)] :
          1 + (2 * A₀ / γmin) ^ 4 ≤ (1 + (2 * A₀ / γmin) ^ 2) ^ 2).trans
          (pow_le_pow_left₀ (by positivity) hpow_le 2)
      have h384_400 : (384 : ℝ) * (1 + B₀ * (K : ℝ)) ^ 4 ≤ 400 * (1 + B₀ * (K : ℝ)) ^ 4 := by
        nlinarith [pow_nonneg (zero_le_one.trans hBK1_ge1) 4]
      exact mul_le_mul h384_400 h1_4 (by positivity) (by positivity)
    exact (Real.sqrt_le_sqrt (hprob.trans h384)).trans_eq (Real.sqrt_sq (by positivity))
  have hsq2 : Real.sqrt (∫ ω, (epochProfit model (ω (k + 1)).purchases) ^ 2 ∂P) ≤
      3 * (1 + B₀ * (K : ℝ)) := by
    have h59 : 5 * (1 + B₀ * (K : ℝ)) ^ 2 ≤ (3 * (1 + B₀ * (K : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg (1 + B₀ * (K : ℝ))]
    exact (Real.sqrt_le_sqrt (hBd_ep2.trans h59)).trans_eq (Real.sqrt_sq (by positivity))
  calc ∫ ω in E ∩ Fsetᶜ, epochProfit model (ω (k + 1)).purchases ∂P
      = ∫ ω, (E ∩ Fsetᶜ).indicator (fun _ ↦ (1 : ℝ)) ω *
          epochProfit model (ω (k + 1)).purchases ∂P := hind_eq
    _ ≤ Real.sqrt (P.real (E ∩ Fsetᶜ)) *
          Real.sqrt (∫ ω, (epochProfit model (ω (k + 1)).purchases) ^ 2 ∂P) := hcs
    _ ≤ (80 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (ρ₀ ^ 2 * u ^ 2)) *
          (3 * (1 + B₀ * (K : ℝ))) := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
    _ = 240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (ρ₀ ^ 2 * u ^ 2) := by ring

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (add_nonneg hx hy), add_sq (Real.sqrt x) (Real.sqrt y),
    Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private lemma sqrt_preGood_compl_mul_le {p s2 M A₀ B₀ K u ρ₀ C : ℝ}
    (hM_nn : 0 ≤ M) (hA_nn : 0 ≤ A₀) (hBK_nn : 0 ≤ B₀ * K)
    (hu_pos : 0 < u) (hρ_pos : 0 < ρ₀) (hC_nn : 0 ≤ C)
    (hp : p ≤ 160 * (M + 1) * (1 + A₀) ^ 2 * (1 + B₀ * K) ^ 4 / (u * ρ₀ ^ 2) +
      384 * (1 + B₀ * K) ^ 4 / u ^ 3)
    (hs2 : s2 ≤ 4 * C ^ 2 * (1 + B₀ * K) ^ 2 / u) :
    Real.sqrt p * Real.sqrt s2 ≤
      26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀) +
        40 * C * (1 + B₀ * K) ^ 3 / u ^ 2 := by
  set a : ℝ := 160 * (M + 1) * (1 + A₀) ^ 2 * (1 + B₀ * K) ^ 4 / (u * ρ₀ ^ 2)
  set b : ℝ := 384 * (1 + B₀ * K) ^ 4 / u ^ 3
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have hsqrt_add : Real.sqrt p ≤ Real.sqrt a + Real.sqrt b :=
    (Real.sqrt_le_sqrt hp).trans (sqrt_add_le_add_sqrt ha_nn hb_nn)
  have h1 : Real.sqrt a * Real.sqrt s2 ≤
      26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀) := by
    rw [← Real.sqrt_mul ha_nn]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    have hm := mul_le_mul_of_nonneg_left hs2 ha_nn
    have hrew : a * (4 * C ^ 2 * (1 + B₀ * K) ^ 2 / u) =
        640 * (M + 1) * C ^ 2 * (1 + A₀) ^ 2 * (1 + B₀ * K) ^ 6 / (u * ρ₀) ^ 2 := by
      dsimp only [a]; ring
    have hsqM : Real.sqrt (M + 1) ^ 2 = M + 1 := Real.sq_sqrt (by positivity)
    have hrhs : (26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀)) ^ 2 =
        676 * (M + 1) * C ^ 2 * (1 + A₀) ^ 2 * (1 + B₀ * K) ^ 6 / (u * ρ₀) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsqM]; ring
    rw [hrhs]
    refine hm.trans (hrew.le.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
    have hnn : 0 ≤ (M + 1) * C ^ 2 * (1 + A₀) ^ 2 * (1 + B₀ * K) ^ 6 := by positivity
    linarith only [hnn]
  have h2 : Real.sqrt b * Real.sqrt s2 ≤ 40 * C * (1 + B₀ * K) ^ 3 / u ^ 2 := by
    rw [← Real.sqrt_mul hb_nn]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    have hm := mul_le_mul_of_nonneg_left hs2 hb_nn
    have hrew : b * (4 * C ^ 2 * (1 + B₀ * K) ^ 2 / u) =
        1536 * C ^ 2 * (1 + B₀ * K) ^ 6 / (u ^ 2) ^ 2 := by dsimp only [b]; ring
    have hrhs : (40 * C * (1 + B₀ * K) ^ 3 / u ^ 2) ^ 2 =
        1600 * C ^ 2 * (1 + B₀ * K) ^ 6 / (u ^ 2) ^ 2 := by ring
    rw [hrhs]
    refine hm.trans (hrew.le.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
    have hnn : 0 ≤ C ^ 2 * (1 + B₀ * K) ^ 6 := by positivity
    linarith only [hnn]
  calc Real.sqrt p * Real.sqrt s2
      ≤ (Real.sqrt a + Real.sqrt b) * Real.sqrt s2 :=
        mul_le_mul_of_nonneg_right hsqrt_add (Real.sqrt_nonneg _)
    _ = Real.sqrt a * Real.sqrt s2 + Real.sqrt b * Real.sqrt s2 := add_mul _ _ _
    _ ≤ _ := add_le_add h1 h2

private lemma linear_error_chi0_combine {S M M1 N A₀ B₀ K u ρ₀ χ₀ C W : ℝ}
    (hM_nn : 0 ≤ M) (hM1_nn : 0 ≤ M1) (hM1_le : M1 ≤ M + 1)
    (hN_ge1 : 1 ≤ N) (hA_nn : 0 ≤ A₀) (hB_nn : 0 ≤ B₀) (hBK_nn : 0 ≤ B₀ * K)
    (hu_ge1 : 1 ≤ u) (hρ_pos : 0 < ρ₀) (hχ_pos : 0 < χ₀)
    (hC_nn : 0 ≤ C) (hW_nn : 0 ≤ W)
    (hχ_le : χ₀ ≤ Real.sqrt N * (1 + A₀) * (1 + B₀))
    (hS_le : S ≤ Real.sqrt M1 * Real.sqrt N * B₀ * W / χ₀) :
    S * (26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀) +
        40 * C * (1 + B₀ * K) ^ 3 / u ^ 2) ≤
      66 * (M + 1) * N * C * (1 + A₀) * (1 + B₀) ^ 2 * W * (1 + B₀ * K) ^ 3 /
        (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge1
  have hmin_pos : 0 < min (ρ₀ ^ 2) (χ₀ ^ 2) :=
    lt_min (sq_pos_of_pos hρ_pos) (sq_pos_of_pos hχ_pos)
  have hsqN : Real.sqrt N ≤ N := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) hN_pos.le).mp ?_
    rw [Real.sq_sqrt hN_pos.le]
    nlinarith only [hN_ge1]
  have hsqN_sq : Real.sqrt N * Real.sqrt N = N := by
    rw [← sq, Real.sq_sqrt hN_pos.le]
  have hsqM1_prod : Real.sqrt M1 * Real.sqrt (M + 1) ≤ M + 1 := by
    have h1 : Real.sqrt M1 ≤ Real.sqrt (M + 1) := Real.sqrt_le_sqrt hM1_le
    calc Real.sqrt M1 * Real.sqrt (M + 1)
        ≤ Real.sqrt (M + 1) * Real.sqrt (M + 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (M + 1) ^ 2 := by ring
      _ = M + 1 := Real.sq_sqrt (by positivity)
  have hsqM1 : Real.sqrt M1 ≤ M + 1 := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt hM1_nn]
    nlinarith only [hM_nn, hM1_le]
  have hB_sq : B₀ ≤ (1 + B₀) ^ 2 := by nlinarith only [hB_nn]
  have hB1_sq : B₀ * (1 + B₀) ≤ (1 + B₀) ^ 2 := by nlinarith only [hB_nn]
  have hinv_u2 : 1 / u ^ 2 ≤ 1 / u :=
    div_le_div_of_nonneg_left zero_le_one hu_pos (by nlinarith only [hu_ge1])
  have hinv_ρχ : 1 / (ρ₀ * χ₀) ≤ 1 / min (ρ₀ ^ 2) (χ₀ ^ 2) :=
    one_div_mul_le_one_div_min_sq hρ_pos hχ_pos
  have hinv_χ : 1 / χ₀ ≤ Real.sqrt N * (1 + A₀) * (1 + B₀) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
    calc 1 / χ₀ = χ₀ / χ₀ ^ 2 := by field_simp [hχ_pos.ne']
      _ ≤ (Real.sqrt N * (1 + A₀) * (1 + B₀)) / χ₀ ^ 2 :=
          div_le_div_of_nonneg_right hχ_le (sq_nonneg χ₀)
      _ ≤ (Real.sqrt N * (1 + A₀) * (1 + B₀)) / min (ρ₀ ^ 2) (χ₀ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right _ _)
  have hmul : S * (26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀) +
        40 * C * (1 + B₀ * K) ^ 3 / u ^ 2) ≤
      (Real.sqrt M1 * Real.sqrt N * B₀ * W / χ₀) *
        (26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀)) +
      (Real.sqrt M1 * Real.sqrt N * B₀ * W / χ₀) *
        (40 * C * (1 + B₀ * K) ^ 3 / u ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hS_le (by positivity :
      0 ≤ 26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀) +
        40 * C * (1 + B₀ * K) ^ 3 / u ^ 2)
    exact h1.trans_eq (mul_add _ _ _)
  have hterm1 : (Real.sqrt M1 * Real.sqrt N * B₀ * W / χ₀) *
        (26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀)) ≤
      26 * (M + 1) * N * C * (1 + A₀) * (1 + B₀) ^ 2 * W * (1 + B₀ * K) ^ 3 /
        (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
    have hn1 : (Real.sqrt M1 * Real.sqrt (M + 1)) * Real.sqrt N ≤ (M + 1) * N :=
      mul_le_mul hsqM1_prod hsqN (Real.sqrt_nonneg _) (by positivity)
    have hn2 : (Real.sqrt M1 * Real.sqrt (M + 1)) * Real.sqrt N * B₀ ≤
        (M + 1) * N * (1 + B₀) ^ 2 :=
      mul_le_mul hn1 hB_sq hB_nn (by positivity)
    have hnum : (26 * ((Real.sqrt M1 * Real.sqrt (M + 1)) * Real.sqrt N * B₀) *
          (C * (1 + A₀) * W * (1 + B₀ * K) ^ 3) / u) ≤
        (26 * ((M + 1) * N * (1 + B₀) ^ 2) *
          (C * (1 + A₀) * W * (1 + B₀ * K) ^ 3) / u) := by
      refine div_le_div_of_nonneg_right ?_ hu_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 (by norm_num)) (by positivity)
    have hmul' := mul_le_mul hnum hinv_ρχ (by positivity) (by positivity)
    have hrew1 : (Real.sqrt M1 * Real.sqrt N * B₀ * W / χ₀) *
          (26 * Real.sqrt (M + 1) * C * (1 + A₀) * (1 + B₀ * K) ^ 3 / (u * ρ₀)) =
        (26 * ((Real.sqrt M1 * Real.sqrt (M + 1)) * Real.sqrt N * B₀) *
          (C * (1 + A₀) * W * (1 + B₀ * K) ^ 3) / u) * (1 / (ρ₀ * χ₀)) := by ring
    have hrew2 : (26 * ((M + 1) * N * (1 + B₀) ^ 2) *
          (C * (1 + A₀) * W * (1 + B₀ * K) ^ 3) / u) * (1 / min (ρ₀ ^ 2) (χ₀ ^ 2)) =
        26 * (M + 1) * N * C * (1 + A₀) * (1 + B₀) ^ 2 * W * (1 + B₀ * K) ^ 3 /
          (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by ring
    exact hrew1.le.trans (hmul'.trans_eq hrew2)
  have hterm2 : (Real.sqrt M1 * Real.sqrt N * B₀ * W / χ₀) *
        (40 * C * (1 + B₀ * K) ^ 3 / u ^ 2) ≤
      40 * (M + 1) * N * C * (1 + A₀) * (1 + B₀) ^ 2 * W * (1 + B₀ * K) ^ 3 /
        (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
    have hprod1 : (40 * Real.sqrt M1 * Real.sqrt N * B₀ * C * W * (1 + B₀ * K) ^ 3) *
          (1 / u ^ 2) * (1 / χ₀) ≤
        (40 * Real.sqrt M1 * Real.sqrt N * B₀ * C * W * (1 + B₀ * K) ^ 3) *
          (1 / u) * (Real.sqrt N * (1 + A₀) * (1 + B₀) / min (ρ₀ ^ 2) (χ₀ ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv_u2 (by positivity)) hinv_χ
        (by positivity) (by positivity)
    have hn1 : Real.sqrt M1 * (B₀ * (1 + B₀)) ≤ (M + 1) * (1 + B₀) ^ 2 :=
      mul_le_mul hsqM1 hB1_sq (by positivity) (by positivity)
    have hrew_mid : (40 * Real.sqrt M1 * Real.sqrt N * B₀ * C * W * (1 + B₀ * K) ^ 3) *
          (1 / u) * (Real.sqrt N * (1 + A₀) * (1 + B₀) / min (ρ₀ ^ 2) (χ₀ ^ 2)) =
        (40 * (Real.sqrt M1 * (B₀ * (1 + B₀))) * ((Real.sqrt N * Real.sqrt N) *
          C * (1 + A₀) * W * (1 + B₀ * K) ^ 3)) / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by ring
    rw [hrew_mid, hsqN_sq] at hprod1
    have hnum2 : (40 * (Real.sqrt M1 * (B₀ * (1 + B₀))) *
          (N * C * (1 + A₀) * W * (1 + B₀ * K) ^ 3)) / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) ≤
        (40 * ((M + 1) * (1 + B₀) ^ 2) *
          (N * C * (1 + A₀) * W * (1 + B₀ * K) ^ 3)) / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 (by norm_num)) (by positivity)
    have hrew1 : (Real.sqrt M1 * Real.sqrt N * B₀ * W / χ₀) *
          (40 * C * (1 + B₀ * K) ^ 3 / u ^ 2) =
        (40 * Real.sqrt M1 * Real.sqrt N * B₀ * C * W * (1 + B₀ * K) ^ 3) *
          (1 / u ^ 2) * (1 / χ₀) := by ring
    have hrew2 : (40 * ((M + 1) * (1 + B₀) ^ 2) *
          (N * C * (1 + A₀) * W * (1 + B₀ * K) ^ 3)) / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) =
        40 * (M + 1) * N * C * (1 + A₀) * (1 + B₀) ^ 2 * W * (1 + B₀ * K) ^ 3 /
          (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by ring
    exact hrew1.le.trans ((hprod1.trans hnum2).trans_eq hrew2)
  exact (hmul.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- Upper bound on the linear `martS` error term restricted to `PreGood`. -/
lemma error3_martS_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) {η_s : ℝ}
    (hηs_nn : 0 ≤ η_s) (hηs_le : η_s ≤ Real.sqrt N * B₀ / χ₀) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    let E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
    ∫ ω in E, η_s * martS model K T C₀ τ₀ k ω ∂P ≤
      66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 3 / (((τ₀ - k : ℕ) : ℝ) * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
  extract_lets C₀ τ₀ P E
  set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
  obtain ⟨hA₀_nn, hB₀_nn, hρ₀_pos, hχ₀_pos, hk_lt, hu_pos, hE_meas⟩ := epochPrep hA T hk
  have hBcut := two_le_Bcut A₀ γmin
  have hu_ge1 : (1 : ℝ) ≤ u := by dsimp only [u]; exact_mod_cast (by omega : 1 ≤ τ₀ - k)
  have hS_mart := martS_martingale_and_sq_le model K T C₀ τ₀ hB₀_nn hA.v_le_B₀
  have hP_fail := preGood_failure_prob_le model hA T hk
  obtain ⟨hN1, _, _, _, _⟩ := assumptions_one_le_NK hA
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hBK_nn : 0 ≤ B₀ * (K : ℝ) := mul_nonneg hB₀_nn (Nat.cast_nonneg K)
  have hS2_bd : ∫ ω, (martS model K T C₀ τ₀ k ω) ^ 2 ∂P ≤
      4 * (1 : ℝ) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 / u := by
    refine (hS_mart.2.2.2 hk_lt).trans (div_le_div_of_nonneg_right ?_ hu_pos.le)
    nlinarith only [hBK_nn]
  have hsqrt_le := sqrt_preGood_compl_mul_le (Nat.cast_nonneg M) hA₀_nn hBK_nn hu_pos hρ₀_pos
    zero_le_one hP_fail hS2_bd
  have habs := setIntegral_preGood_compl_mart_abs_le model K T C₀ τ₀ hE_meas
    (hS_mart.1.integrable k) (hS_mart.2.2.1 k)
  rw [integral_const_mul, setIntegral_preGood_mart_eq_neg model K T C₀ τ₀ hS_mart.1
    (fun ω ↦ martS_zero model K T C₀ τ₀ ω) hE_meas]
  have hneg_le := (neg_le_abs _).trans (habs.trans hsqrt_le)
  have hη_mul := mul_le_mul_of_nonneg_left hneg_le hηs_nn
  have hS_le : η_s ≤ Real.sqrt (1 : ℝ) * Real.sqrt N * B₀ * (1 : ℝ) / χ₀ := by
    simpa only [Real.sqrt_one, one_mul, mul_one] using hηs_le
  have hcomb := linear_error_chi0_combine (Nat.cast_nonneg M) zero_le_one
    (le_add_of_nonneg_of_le (Nat.cast_nonneg M) le_rfl) hN_ge1 hA₀_nn hB₀_nn hBK_nn
    hu_ge1 hρ₀_pos hχ₀_pos zero_le_one zero_le_one (assumptions_chi0_le hA) hS_le
  exact (hη_mul.trans hcomb).trans_eq (by ring)

private lemma sum_etaGamma_le {N M : ℕ} {η_γ : Fin M → ℝ} {B₀ K χ₀ : ℝ}
    (hηγ_nn : ∀ j, 0 ≤ η_γ j)
    (hηγ_norm : ‖WithLp.toLp 2 η_γ‖ ≤ Real.sqrt N * B₀ * (1 + B₀ * K) / χ₀) :
    ∑ j : Fin M, η_γ j ≤ Real.sqrt M * Real.sqrt N * B₀ * (1 + B₀ * K) / χ₀ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ η_γ (fun _ ↦ (1 : ℝ))
  have hnorm_sq : ∑ j : Fin M, (η_γ j) ^ 2 = ‖WithLp.toLp 2 η_γ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hcs
  rw [hnorm_sq] at hcs
  have hsum_nn : 0 ≤ ∑ j : Fin M, η_γ j := Finset.sum_nonneg fun j _ ↦ hηγ_nn j
  have hsq : (∑ j : Fin M, η_γ j) ^ 2 ≤ (‖WithLp.toLp 2 η_γ‖ * Real.sqrt M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    exact hcs
  have hle : ∑ j : Fin M, η_γ j ≤ ‖WithLp.toLp 2 η_γ‖ * Real.sqrt M :=
    (sq_le_sq₀ hsum_nn (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp hsq
  calc ∑ j : Fin M, η_γ j
      ≤ ‖WithLp.toLp 2 η_γ‖ * Real.sqrt M := hle
    _ ≤ (Real.sqrt N * B₀ * (1 + B₀ * K) / χ₀) * Real.sqrt M :=
        mul_le_mul_of_nonneg_right hηγ_norm (Real.sqrt_nonneg _)
    _ = Real.sqrt M * Real.sqrt N * B₀ * (1 + B₀ * K) / χ₀ := by ring

/-- Upper bound on the linear `martGamma` error term restricted to `PreGood`. -/
lemma error4a_martGamma_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) {η_γ : Fin M → ℝ}
    (hηγ_nn : ∀ j, 0 ≤ η_γ j)
    (hηγ_norm : ‖WithLp.toLp 2 η_γ‖ ≤ Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    let E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
    ∫ ω in E, (∑ j : Fin M, η_γ j * martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ∂P ≤
      66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / (((τ₀ - k : ℕ) : ℝ) * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
  extract_lets C₀ τ₀ P E
  set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
  obtain ⟨hA₀_nn, hB₀_nn, hρ₀_pos, hχ₀_pos, hk_lt, hu_pos, hE_meas⟩ := epochPrep hA T hk
  have hBcut := two_le_Bcut A₀ γmin
  have hu_ge1 : (1 : ℝ) ≤ u := by dsimp only [u]; exact_mod_cast (by omega : 1 ≤ τ₀ - k)
  have hG_mart := fun j : Fin M ↦
    martGamma_martingale_and_sq_le model K T C₀ τ₀ hA₀_nn hB₀_nn hA.A_le_A₀ hA.v_le_B₀ j
  have hP_fail := preGood_failure_prob_le model hA T hk
  obtain ⟨hN1, _, _, _, _⟩ := assumptions_one_le_NK hA
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hBK_nn : 0 ≤ B₀ * (K : ℝ) := mul_nonneg hB₀_nn (Nat.cast_nonneg K)
  set C : ℝ := A₀ * (1 + B₀ * (K : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  have hterm : ∀ j : Fin M,
      ∫ ω in E, η_γ j * martGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P ≤
        η_γ j * (26 * Real.sqrt ((M : ℝ) + 1) * C * (1 + A₀) *
          (1 + B₀ * (K : ℝ)) ^ 3 / (u * ρ₀) +
          40 * C * (1 + B₀ * (K : ℝ)) ^ 3 / u ^ 2) := by
    intro j
    rw [integral_const_mul,
      setIntegral_preGood_mart_eq_neg model K T C₀ τ₀ (hG_mart j).1
        (fun ω ↦ martGamma_zero model K T C₀ τ₀ A₀ B₀ j ω) hE_meas]
    have habs := setIntegral_preGood_compl_mart_abs_le model K T C₀ τ₀ hE_meas
      ((hG_mart j).1.integrable k) ((hG_mart j).2.2.1 k)
    have hG2_bd : ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P ≤
        4 * C ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 / u := by
      refine ((hG_mart j).2.2.2 hk_lt).trans (div_le_div_of_nonneg_right ?_ hu_pos.le)
      have h1 : 2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 =
          2 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 * (B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) := by
        ring
      have h2 : B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) ≤ 2 * (1 + B₀ * (K : ℝ)) ^ 2 := by
        nlinarith only [hBK_nn]
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by dsimp only [C]; ring)
    have hsqrt_le := sqrt_preGood_compl_mul_le (Nat.cast_nonneg M) hA₀_nn hBK_nn hu_pos hρ₀_pos
      hC_nn hP_fail hG2_bd
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (habs.trans hsqrt_le)) (hηγ_nn j)
  rw [integral_finsetSum _ fun j _ ↦ ((hG_mart j).1.integrable k).integrableOn.const_mul (η_γ j)]
  have hsum_le : ∑ j : Fin M, ∫ ω in E, η_γ j * martGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P ≤
      (∑ j : Fin M, η_γ j) *
        (26 * Real.sqrt ((M : ℝ) + 1) * C * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 3 / (u * ρ₀) +
          40 * C * (1 + B₀ * (K : ℝ)) ^ 3 / u ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have hη_sum := sum_etaGamma_le hηγ_nn hηγ_norm
  have hcomb := linear_error_chi0_combine (Nat.cast_nonneg M) (Nat.cast_nonneg M)
    (le_add_of_le_of_nonneg le_rfl zero_le_one) hN_ge1 hA₀_nn hB₀_nn hBK_nn hu_ge1 hρ₀_pos
    hχ₀_pos hC_nn (by positivity) (assumptions_chi0_le hA) hη_sum
  have hA_le : A₀ ≤ 1 + A₀ := by linarith only
  have hfin : 66 * ((M : ℝ) + 1) * (N : ℝ) * C * (1 + A₀) * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 3 / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) ≤
      66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : 66 * ((M : ℝ) + 1) * (N : ℝ) * A₀ *
          ((1 + A₀) * (1 + B₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5) ≤
        66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) *
          ((1 + A₀) * (1 + B₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by positivity)) (by positivity)
    exact (by dsimp only [C]; ring :
      66 * ((M : ℝ) + 1) * (N : ℝ) * C * (1 + A₀) * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 3 =
      66 * ((M : ℝ) + 1) * (N : ℝ) * A₀ *
        ((1 + A₀) * (1 + B₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5)).le.trans (h1.trans_eq (by ring))
  exact hsum_le.trans (hcomb.trans hfin)

/-- Upper bound on the linear `driftGamma` error term restricted to `PreGood`. -/
lemma error4b_driftGamma_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) {η_γ : Fin M → ℝ}
    (hηγ_nn : ∀ j, 0 ≤ η_γ j)
    (hηγ_norm : ‖WithLp.toLp 2 η_γ‖ ≤ Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    let E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
    ∫ ω in E, (∑ j : Fin M, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ∂P ≤
      12 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 4 / (((τ₀ - k : ℕ) : ℝ) * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
  extract_lets C₀ τ₀ P E
  set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
  obtain ⟨hA₀_nn, hB₀_nn, hρ₀_pos, hχ₀_pos, hk_lt, hu_pos, hE_meas⟩ := epochPrep hA T hk
  have hD_mom := fun j : Fin M ↦
    driftGamma_integrable_and_moments model K T C₀ τ₀ hA₀_nn hB₀_nn hA.A_le_A₀ hA.v_le_B₀ j
  obtain ⟨hN1, _, _, _, _⟩ := assumptions_one_le_NK hA
  have hterm : ∀ j : Fin M,
      ∫ ω in E, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P ≤
        η_γ j * (12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / u) := by
    intro j
    rw [integral_const_mul]
    have hset_le : ∫ ω in E, driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P ≤
        ∫ ω, driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P :=
      setIntegral_le_integral ((hD_mom j).1 k)
        (Filter.Eventually.of_forall fun ω ↦ driftGamma_nonneg model K T C₀ τ₀ A₀ B₀ k j ω)
    exact mul_le_mul_of_nonneg_left (hset_le.trans ((hD_mom j).2.2.1 hk_lt)) (hηγ_nn j)
  rw [integral_finsetSum _ fun j _ ↦ ((hD_mom j).1 k).integrableOn.const_mul (η_γ j)]
  have hsum_le : ∑ j : Fin M, ∫ ω in E, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P ≤
      (∑ j : Fin M, η_γ j) * (12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / u) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have hη_sum := sum_etaGamma_le hηγ_nn hηγ_norm
  have hmul := mul_le_mul_of_nonneg_right hη_sum (by positivity :
    0 ≤ 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / u)
  have hχ_le := assumptions_chi0_le hA
  have hinv_χ : 1 / χ₀ ≤ Real.sqrt N * (1 + A₀) * (1 + B₀) / χ₀ ^ 2 := by
    have h1 : 1 / χ₀ = χ₀ / χ₀ ^ 2 := by field_simp [hχ₀_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right hχ_le (sq_nonneg χ₀)
  have hχ_min : 1 / χ₀ ^ 2 ≤ 1 / min (ρ₀ ^ 2) (χ₀ ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one
      (lt_min (sq_pos_of_pos hρ₀_pos) (sq_pos_of_pos hχ₀_pos)) (min_le_right _ _)
  have hsqM : Real.sqrt M ≤ (M : ℝ) + 1 := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg M)]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hsqN_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := by
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hA_le : A₀ ≤ 1 + A₀ := by linarith
  have hB_le : B₀ ≤ 1 + B₀ := by linarith
  have hrhs1 : (Real.sqrt M * Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀) *
        (12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / u) =
      (12 * Real.sqrt M * Real.sqrt N * A₀ * B₀ * (1 + B₀ * (K : ℝ)) ^ 4 / u) * (1 / χ₀) := by
    ring
  have hrhs2 : (12 * Real.sqrt M * Real.sqrt N * A₀ * B₀ * (1 + B₀ * (K : ℝ)) ^ 4 / u) *
        (1 / χ₀) ≤
      (12 * Real.sqrt M * (Real.sqrt N * Real.sqrt N) * A₀ * (1 + A₀) * B₀ * (1 + B₀) *
        (1 + B₀ * (K : ℝ)) ^ 4 / u) * (1 / χ₀ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_χ (by positivity :
      0 ≤ 12 * Real.sqrt M * Real.sqrt N * A₀ * B₀ * (1 + B₀ * (K : ℝ)) ^ 4 / u)
    exact h1.trans_eq (by ring)
  have hrhs3 : (12 * Real.sqrt M * (Real.sqrt N * Real.sqrt N) * A₀ * (1 + A₀) * B₀ * (1 + B₀) *
        (1 + B₀ * (K : ℝ)) ^ 4 / u) * (1 / χ₀ ^ 2) ≤
      (12 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 4 / u) * (1 / min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
    rw [hsqN_sq]
    refine mul_le_mul ?_ hχ_min (by positivity) (by positivity)
    refine div_le_div_of_nonneg_right ?_ hu_pos.le
    calc 12 * Real.sqrt M * (N : ℝ) * A₀ * (1 + A₀) * B₀ * (1 + B₀) * (1 + B₀ * (K : ℝ)) ^ 4
        ≤ 12 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) * (1 + A₀) * (1 + B₀) * (1 + B₀) *
            (1 + B₀ * (K : ℝ)) ^ 4 := by gcongr
      _ = 12 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 4 := by ring
  exact hsum_le.trans (hmul.trans ((hrhs1.le.trans (hrhs2.trans hrhs3)).trans_eq (by ring)))

end SingleEpochErrorBounds

end

end Papers.arxiv_2407_05564
