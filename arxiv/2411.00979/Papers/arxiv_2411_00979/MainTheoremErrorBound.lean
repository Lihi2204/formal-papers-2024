module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.GapAnalysis

import PaperLib.Optimization.FirstOrder.BregmanMartingale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Papers.arxiv_2411_00979.MainTheoremSetup

/-!
# Zero-Gamma Summed Error Bound for Theorem 1 Case 2 (`arXiv:2411.00979`)

Formalizes the `3`-factor zero-`γ` summed stochastic error estimate
`sum_integral_remErr_zero_three_le` using the sharpened `3 / q_j` recursive variance bound
(`integral_qNorm_sub_remFtildeEntry_sq_le_three`), together with the martingale inner-product
vanishing lemma `integral_inner_remMartingaleInc_eq_zero_loc` and the variance/step-norm
abbreviations `varDecayInner`, `stepNormSqTerm`, `errBoundZeroRHS`, `DualCsHyp`, and `DualVarHyp`.

## Main declarations

- `varDecayInner`, `varDecayInner_apply`, `stepNormSqTerm`, `stepNormSqTerm_apply`,
  `errBoundZeroRHS`, `errBoundZeroRHS_apply`: recursive variance-decay, step-difference norm, and
  zero-`γ` summed error RHS terms.
- `DualCsHyp`, `DualVarHyp`: parameterized centered-sample and recursive-variance hypotheses.
- `integral_inner_remMartingaleInc_eq_zero_loc`: conditional zero-mean orthogonality of
  `remMartingaleInc` against `ℱ i`-measurable integrable vectors.
- `sum_integral_remErr_zero_three_le`: summed `γ = 0` error bound with `3`-factor variance term.

## Source correspondence (`arXiv:2411.00979v2`)

- Zero-`γ` error estimate for Theorem 1 Case 2 (`main.tex:440–468`):
  `integral_inner_remMartingaleInc_eq_zero_loc`, `sum_integral_remErr_zero_three_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section ErrorBoundZero

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable (μ : Measure Ω) (domG : Set E) (F : E → E) {m : ℕ} (Fcomp : Fin m → E → E)
  (pNorm qNorm g ψ : E → ℝ) (x₀ : E) (p q : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)

/-- Recursive geometric variance-decay sum term at step `i`. -/
noncomputable abbrev varDecayInner (i : ℕ) : ℝ := ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 i,
  ((1 - q j / 2) ^ (i - i') / (p j * q j)) * ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J
    J' i' ω) - Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ

lemma varDecayInner_apply (i : ℕ) :
    varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i =
      ∑ j : Fin m, ∑ i' ∈ Finset.Icc 1 i, ((1 - q j / 2) ^ (i - i') / (p j * q j)) *
        ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ := rfl

/-- Squared step-difference norm integral `E[pNorm (X_i - X_{i-1})^2]`. -/
noncomputable abbrev stepNormSqTerm (i : ℕ) : ℝ := ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a
  J J' i ω - remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) ^ 2 ∂μ

lemma stepNormSqTerm_apply (i : ℕ) :
    stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i =
      ∫ ω, pNorm (remX domG Fcomp g ψ x₀ p a J J' i ω -
        remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) ^ 2 ∂μ := rfl

/-- Summed `γ = 0` error bound RHS with variance-decay coefficient `C`. -/
noncomputable abbrev errBoundZeroRHS (x : Ω → E) (k : ℕ) (C : ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 k, (C * a i ^ 2) * varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i) +
    (1 / 4 : ℝ) * ∫ ω, pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ -
    (∑ i ∈ Finset.Icc 1 k, (1 / 4 : ℝ) * stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i) +
    ∑ i ∈ Finset.Icc 1 k, ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, x ω⟫_ℝ ∂μ

lemma errBoundZeroRHS_apply (x : Ω → E) (k : ℕ) (C : ℝ) :
    errBoundZeroRHS μ domG F Fcomp pNorm qNorm g ψ x₀ p q a J J' x k C =
      (∑ i ∈ Finset.Icc 1 k, (C * a i ^ 2) *
          varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i) +
        (1 / 4 : ℝ) * ∫ ω, pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ -
        (∑ i ∈ Finset.Icc 1 k, (1 / 4 : ℝ) *
          stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i) +
        ∑ i ∈ Finset.Icc 1 k,
          ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, x ω⟫_ℝ ∂μ := rfl

end

section

variable {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m] {p q : Fin m → ℝ}
  {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
  {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} {pNorm qNorm g ψ : E → ℝ} {x₀ : E}

/-- Parameterized centered-sample second-moment bound with constant `c₁`. -/
noncomputable abbrev DualCsHyp (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (domG : Set E)
    (F : E → E) {m : ℕ} (Fcomp : Fin m → E → E) (qNorm g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ)
    (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m) (c₁ : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (∀ j, StronglyMeasurable[ℱ (r + 1)] (fun ω ↦ qNorm (remCenteredSample F
    Fcomp p (remX domG Fcomp g ψ x₀ p a J J' r ω) (fun s ↦ remFtildeEntry domG Fcomp g ψ x₀ p a
    J J' (r - 1) s ω) j) ^ 2)) →
    (∀ j, Integrable (fun ω ↦ qNorm (remCenteredSample F Fcomp p (remX domG Fcomp g ψ x₀ p a J J'
      r ω) (fun s ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) s ω) j) ^ 2) μ) →
    (∀ j, Integrable (fun ω ↦ qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' r ω) -
      remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) j ω) ^ 2) μ) →
    ∫ ω, qNorm (remCenteredSample F Fcomp p (remX domG Fcomp g ψ x₀ p a J J' r ω)
      (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) j ω) (J (r + 1) ω)) ^ 2 ∂μ ≤
      c₁ * ∑ j : Fin m, (p j)⁻¹ * ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' r ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) j ω) ^ 2 ∂μ

/-- Parameterized recursive table-entry variance bound with constant `c₂`. -/
noncomputable abbrev DualVarHyp (μ : Measure Ω) (domG : Set E) {m : ℕ}
    (Fcomp : Fin m → E → E) (qNorm g ψ : E → ℝ) (x₀ : E) (p q : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (c₂ : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ j : Fin m,
    ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' r ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) j ω) ^ 2 ∂μ ≤
      (c₂ / q j) * ∑ i' ∈ Finset.Icc 1 r, (1 - q j / 2) ^ (r - i') *
        ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ

include hs

lemma integral_inner_remMartingaleInc_eq_zero_loc
    (hsum : IsFiniteSumDecomp domG F Fcomp) (hx₀ : x₀ ∈ domG) (hp_pos : ∀ j, 0 < p j)
    {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {i : ℕ} (hi : 1 ≤ i) {y : Ω → E} (hy_m : StronglyMeasurable[ℱ i] y) (hy_i : Integrable y μ) :
    ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, y ω⟫_ℝ ∂μ = 0 := by
  rcases i with _ | n; · omega
  have := hs.isProbabilityMeasure; let X := remX domG Fcomp g ψ x₀ p a J J'
  let FT := remFtildeEntry domG Fcomp g ψ x₀ p a J J'; let G : Fin m → Ω → ℝ := fun j ω ↦
    a n * ⟪remCenteredSample F Fcomp p (X n ω) (fun r ↦ FT (n - 1) r ω) j, y ω⟫_ℝ
  have hG_i (j) : Integrable (G j) μ := (int_inner_histMid hs _ y _ (preStep_factor domG Fcomp g ψ
    x₀ p a J J' n (fun u ft ↦ remCenteredSample F Fcomp p u ft j)).choose_spec hy_i).const_mul _
  have hJ_m : Measurable (J (n + 1)) := (hs.measurable_J (n + 1)).mono (ℱp.le (n + 1)) le_rfl
  have hsum_p := sum_law_eq_one hJ_m (hs.law_J (n + 1))
  rw [show (fun ω ↦ ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, y ω⟫_ℝ) =
      fun ω ↦ G (J (n + 1) ω) ω from funext fun ω ↦ by simp only [G, remMartingaleInc_apply,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        show n + 1 - 2 = n - 1 by omega, real_inner_smul_left]; rfl,
    integral_real_comp_indep_fin (ℱ.le (n + 1)) hJ_m (hs.indep_J (n + 1)) (hs.law_J (n + 1))
      (fun j ↦ ((sm_preStep hs domG Fcomp g ψ x₀ a n
        (fun u ft ↦ remCenteredSample F Fcomp p u ft j)).inner hy_m).const_mul _) hG_i,
    show ∑ j : Fin m, p j * ∫ ω, G j ω ∂μ = ∫ ω, ∑ j : Fin m, p j * G j ω ∂μ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hG_i j).const_mul (p j)]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
  have hc : ∑ j : Fin m, p j • remCenteredSample F Fcomp p (X n ω)
      (fun r ↦ FT (n - 1) r ω) j = 0 := by
    rw [show ∑ j : Fin m, p j • remCenteredSample F Fcomp p (X n ω) (fun r ↦ FT (n - 1) r ω) j =
        (∑ j : Fin m, (Fcomp j (X n ω) - FT (n - 1) j ω)) -
        ∑ j : Fin m, p j • (F (X n ω) - ∑ r : Fin m, FT (n - 1) r ω) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [remCenteredSample_apply, smul_sub, smul_smul, mul_inv_cancel₀ (hp_pos j).ne',
          one_smul], ← Finset.sum_smul, hsum_p, one_smul, Finset.sum_sub_distrib,
      ← isFiniteSumDecomp_iff.mp hsum _ (remX_mem_domG Fcomp hx₀ p ha_nn hex J J' n ω), sub_self]
  change ∑ j : Fin m, p j * G j ω = 0
  rw [show ∑ j : Fin m, p j * G j ω = a n * ⟪∑ j : Fin m, p j • remCenteredSample F Fcomp p
      (X n ω) (fun r ↦ FT (n - 1) r ω) j, y ω⟫_ℝ by
    rw [sum_inner, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [G]; rw [real_inner_smul_left]; ring, hc, inner_zero_left, mul_zero]

omit mΩ [NeZero m] hs in
private lemma remErr_zero_pw_le (hd : TauCeti.IsDualNormPair pNorm qNorm) (hp_pos : ∀ j, 0 < p j)
    {a : ℕ → ℝ} (x : Ω → E) {n : ℕ} (ha_ne : a (n + 1) ≠ 0) (ω : Ω) :
    remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' x (n + 1) ω ≤
      (a (n + 1) * ⟪F (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) - remFtilde domG Fcomp g ψ x₀ p
          a J J' n ω, remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω - x ω⟫_ℝ - a n * ⟪F (remX domG
          Fcomp g ψ x₀ p a J J' n ω) - remFtilde domG Fcomp g ψ x₀ p a J J' (n - 1) ω,
          remX domG Fcomp g ψ x₀ p a J J' n ω - x ω⟫_ℝ) +
      (a n ^ 2 / p (J (n + 1) ω) ^ 2) * qNorm (Fcomp (J (n + 1) ω) (remX domG Fcomp g ψ x₀ p a J
        J' n ω) - remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n - 1) (J (n + 1) ω) ω) ^ 2 -
      (1 / 4 : ℝ) * pNorm (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω -
        remX domG Fcomp g ψ x₀ p a J J' n ω) ^ 2 -
      ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω,
        remX domG Fcomp g ψ x₀ p a J J' n ω⟫_ℝ +
      ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, x ω⟫_ℝ := by
  let x1 := remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω
  let x0 := remX domG Fcomp g ψ x₀ p a J J' n ω; let j1 := J (n + 1) ω
  let diff := Fcomp j1 x0 - remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n - 1) j1 ω
  have hfhat : a (n + 1) • (F x1 - remFhat domG Fcomp g ψ x₀ p a J J' (n + 1) ω) =
      a (n + 1) • (F x1 - remFtilde domG Fcomp g ψ x₀ p a J J' n ω) - (a n / p j1) • diff := by
    rw [remFhat_apply, remFhatDet_succ, ← remFtilde_apply, ← remX_apply, ← remFtildeEntry_apply,
      sub_add_eq_sub_sub, smul_sub, smul_smul, show a (n + 1) * (a n / (a (n + 1) * p j1)) =
      a n / p j1 by field_simp [ha_ne, (hp_pos j1).ne']]
  have hhy := Optimization.isDualNormPair_inner_le_young hd (by norm_num : (0 : ℝ) < 1 / 2)
    ((a n / p j1) • diff) (x0 - x1)
  rw [hd.smul_right, mul_pow, sq_abs, div_pow, real_inner_smul_left, show pNorm (x0 - x1) =
    pNorm (x1 - x0) by rw [show x0 - x1 = -(x1 - x0) by abel, hd.neg_left]] at hhy
  have herr_eq : remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' x (n + 1) ω =
      a (n + 1) * ⟪F x1 - remFtilde domG Fcomp g ψ x₀ p a J J' n ω, x1 - x ω⟫_ℝ -
      (a n / p j1) * ⟪diff, x0 - x ω⟫_ℝ + (a n / p j1) * ⟪diff, x0 - x1⟫_ℝ -
      (1 / 2 : ℝ) * pNorm (x1 - x0) ^ 2 := by
    rw [remErr_apply, remErrDet_apply, Nat.add_sub_cancel, mul_zero, zero_add]
    change a (n + 1) * ⟪F x1 - remFhat domG Fcomp g ψ x₀ p a J J' (n + 1) ω, x1 - x ω⟫_ℝ -
      (1 / 2 : ℝ) * pNorm (x1 - x0) ^ 2 = _
    rw [← real_inner_smul_left, hfhat, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      show ⟪diff, x1 - x ω⟫_ℝ = ⟪diff, x0 - x ω⟫_ℝ - ⟪diff, x0 - x1⟫_ℝ by
        rw [← inner_sub_right]; congr 1; abel]; ring
  have hmart : ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, x ω⟫_ℝ -
        ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, x0⟫_ℝ =
      a n * ⟪F x0 - remFtilde domG Fcomp g ψ x₀ p a J J' (n - 1) ω, x0 - x ω⟫_ℝ -
        (a n / p j1) * ⟪diff, x0 - x ω⟫_ℝ := by
    have hm := remMartingaleInc_eq_sub_remFtilde domG F Fcomp g ψ x₀ p a J J' (Nat.succ_pos n) ω
    simp only [show n + 1 - 2 = n - 1 by omega] at hm; rw [← inner_sub_right, hm]
    change ⟪a n • ((p j1)⁻¹ • diff -
      (F x0 - remFtilde domG Fcomp g ψ x₀ p a J J' (n - 1) ω)), x ω - x0⟫_ℝ = _
    rw [show x ω - x0 = -(x0 - x ω) by abel, inner_neg_right, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, div_eq_mul_inv]; ring
  dsimp only [x1, x0, j1, diff] at *; linarith

private lemma sum_p_inv_qNorm_sub_ft_le_three (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) (a : ℕ → ℝ) (r : ℕ) :
    ∑ j : Fin m, (a r ^ 2 / p j) * ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' r ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (r - 1) j ω) ^ 2 ∂μ ≤
      (3 * a r ^ 2) * varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' r := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rcases r with _ | n
  · simp [remX_apply, remFtildeEntry_apply, hd.map_zero_right]
  refine (mul_le_mul_of_nonneg_left (integral_qNorm_sub_remFtildeEntry_sq_le_three hs domG Fcomp g
    ψ x₀ a hd (Nat.succ_pos n) (hq_pos j)) (div_nonneg (sq_nonneg _) (hp_pos j).le)).trans_eq ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ ↦ by field_simp [(hp_pos j).ne', (hq_pos j).ne']

lemma sum_integral_remErr_zero_three_le (hsum : IsFiniteSumDecomp domG F Fcomp)
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hx₀ : x₀ ∈ domG) (hp_pos : ∀ j, 0 < p j)
    (hq_pos : ∀ j, 0 < q j) {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u) {k : ℕ}
    (hk : 1 ≤ k) (ha_ne : ∀ i ∈ Finset.Icc 1 k, a i ≠ 0) {x : Ω → E} (hx_int : Integrable x μ)
    (hx_pSq : Integrable (fun ω ↦ pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ) :
    ∑ i ∈ Finset.Icc 1 k, ∫ ω, remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' x i ω ∂μ ≤
      errBoundZeroRHS μ domG F Fcomp pNorm qNorm g ψ x₀ p q a J J' x k 3 := by
  have := hs.isProbabilityMeasure; let X := remX domG Fcomp g ψ x₀ p a J J'
  let FT := remFtildeEntry domG Fcomp g ψ x₀ p a J J'
  let V : ℕ → ℝ := fun r ↦ (3 * a r ^ 2) * varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' r
  let T : ℕ → Ω → ℝ := fun r ω ↦ a r *
    ⟪F (X r ω) - remFtilde domG Fcomp g ψ x₀ p a J J' (r - 1) ω, X r ω - x ω⟫_ℝ
  have hT_int (r : ℕ) : Integrable (T r) μ := by
    let pX := padX domG Fcomp g ψ x₀ p a (max 1 r); let pFt : HistType m (max 1 r) → E :=
      fun u ↦ F (pX u r) - ∑ j : Fin m, padFtEntry domG Fcomp g ψ x₀ p a (max 1 r) u (r - 1) j
    have hf (ω) : F (X r ω) - remFtilde domG Fcomp g ψ x₀ p a J J' (r - 1) ω =
        pFt (histMid (max 1 r) J J' ω) := by
      dsimp only [X, pFt]; rw [((remDet_padMid (max 1 r) ω).1 (le_max_right 1 r)).1,
        ((remDet_padMid (max 1 r) ω).2 (by omega)).2]
    exact (((int_of_histMid hs (k := max 1 r) (fun ω ↦ ⟪F (X r ω) - remFtilde domG Fcomp g ψ x₀
      p a J J' (r - 1) ω, X r ω⟫_ℝ) (fun u ↦ ⟪pFt u, pX u r⟫_ℝ) fun ω ↦ by
        dsimp only [X]; rw [hf ω, ((remDet_padMid (max 1 r) ω).1 (le_max_right 1 r)).1]).sub
      (int_inner_histMid hs _ x pFt hf hx_int)).const_mul (a r)).congr (Eventually.of_forall fun ω
      ↦ by simp only [T, Pi.sub_apply, inner_sub_right, mul_sub])
  have hstep (i) (hi : i ∈ Finset.Icc 1 k) : ∫ ω, remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' x i
      ω ∂μ ≤ (∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ) + V (i - 1) - (1 / 4 : ℝ) *
      stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i +
      ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω, x ω⟫_ℝ ∂μ := by
    rcases i with _ | n; · exact absurd (Finset.mem_Icc.mp hi).1 (by omega)
    simp only [Nat.add_sub_cancel]
    let fG : Fin m → E → (Fin m → E) → ℝ := fun j u ft ↦ (a n ^ 2 / p j ^ 2) * qNorm (Fcomp j u
      - ft j) ^ 2; let D2 : Ω → ℝ := fun ω ↦ fG (J (n + 1) ω) (X n ω) (fun r ↦ FT (n - 1) r ω)
    let P3 : Ω → ℝ := fun ω ↦ (1 / 4 : ℝ) * pNorm (X (n + 1) ω - X n ω) ^ 2
    let M4 : Ω → ℝ := fun ω ↦ ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (n + 1) ω, X n ω⟫_ℝ
    have hD2_i : Integrable D2 μ := by
      rcases n with _ | r; · exact (integrable_const 0).congr (Eventually.of_forall fun ω ↦ by
        simp [D2, fG, X, FT, remX_apply, remFtildeEntry_apply, hd.map_zero_right])
      exact int_of_histMid hs (k := r + 2) D2 (fun u ↦ fG (u.1 ⟨r + 2, Nat.lt_succ_self _⟩)
        (padX domG Fcomp g ψ x₀ p a (r + 2) u (r + 1)) (fun s ↦ padFtEntry domG Fcomp g ψ x₀ p a
        (r + 2) u r s)) fun ω ↦ by dsimp only [D2, fG, X, FT]; rw [Nat.add_sub_cancel,
          ((remDet_padMid (r + 2) ω).1 (Nat.le_succ _)).1]; congr 4; exact
          ((remDet_padMid (r + 2) ω).2 (by omega)).1 _
    have hP3_i : Integrable P3 μ := (int_pairX hs domG Fcomp g ψ x₀ a (n + 1) (n + 1) n le_rfl
      (Nat.le_succ n) fun u v ↦ pNorm (u - v) ^ 2).const_mul _
    obtain ⟨fm, hfm⟩ := remMartingaleInc_factor domG F Fcomp g ψ x₀ p a J J'
      (Nat.succ_pos n : 0 < n + 1)
    have hM4_i : Integrable M4 μ := int_of_histMid hs (k := n + 1) M4 (fun u ↦
      ⟪fm u, padX domG Fcomp g ψ x₀ p a (n + 1) u n⟫_ℝ) fun ω ↦ by dsimp only [M4, X]; rw [hfm ω,
        ((remDet_padMid (n + 1) ω).1 (Nat.le_succ n)).1]
    have hM5_i := int_inner_histMid hs _ x fm hfm hx_int
    have hT1 := (hT_int (n + 1)).sub (hT_int n)
    have hmono := integral_mono (int_remErr hs domG F Fcomp pNorm g ψ 0 x₀ a hx_int (n + 1))
      ((((hT1.add hD2_i).sub hP3_i).sub hM4_i).add hM5_i) fun ω ↦ remErr_zero_pw_le hd hp_pos x
      (ha_ne (n + 1) hi) ω
    have h1 := integral_add (((hT1.add hD2_i).sub hP3_i).sub hM4_i) hM5_i
    have h2 := integral_sub ((hT1.add hD2_i).sub hP3_i) hM4_i
    have h3 := integral_sub (hT1.add hD2_i) hP3_i; have h4 := integral_add hT1 hD2_i
    have h5 := integral_sub (hT_int (n + 1)) (hT_int n)
    simp only [Pi.add_apply, Pi.sub_apply] at hmono h1 h2 h3 h4 h5
    have hM4_0 : ∫ ω, M4 ω ∂μ = 0 := integral_inner_remMartingaleInc_eq_zero_loc hs hsum hx₀
      hp_pos ha_nn hex (Nat.succ_pos n) ((stronglyMeasurable_remX hs domG Fcomp g ψ x₀ a n).mono
        (hs.plus_le n)) ((memLp_remX hs domG Fcomp g ψ x₀ a n 1).integrable le_rfl)
    have hD2_le : ∫ ω, D2 ω ∂μ ≤ V n := by
      rw [integral_real_comp_indep_fin (ℱ.le (n + 1)) ((hs.measurable_J (n + 1)).mono
          (ℱp.le (n + 1)) le_rfl) (hs.indep_J (n + 1)) (hs.law_J (n + 1))
          (fun j ↦ sm_preStep hs domG Fcomp g ψ x₀ a n (fG j))
          (fun j ↦ int_preStep hs domG Fcomp g ψ x₀ a n (fG j))]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le (sum_p_inv_qNorm_sub_ft_le_three hs hd
        hp_pos hq_pos a n); dsimp only [fG]; rw [integral_const_mul, ← mul_assoc]; congr 1
      field_simp [(hp_pos j).ne']
    have hP3_eq : ∫ ω, P3 ω ∂μ = (1 / 4 : ℝ) * stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J
      J' (n + 1) := integral_const_mul _ _; linarith
  have hsum_err := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_err
  have htele : ∑ i ∈ Finset.Icc 1 k, (∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ) = ∫ ω, T k ω ∂μ := by
    have hg (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (∫ ω, T i ω ∂μ - ∫ ω, T (i - 1) ω ∂μ) = ∫ ω, T n ω
        ∂μ - ∫ ω, T 0 ω ∂μ := by induction n with | zero => simp | succ n ih => rw [icc_one_succ,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.add_sub_cancel, ih]; ring
    rw [hg k, show ∫ ω, T 0 ω ∂μ = 0 by simp [T, ha0], sub_zero]
  have hV_shift : ∑ i ∈ Finset.Icc 1 k, V (i - 1) + V k = ∑ i ∈ Finset.Icc 1 k, V i := by
    suffices ∀ n, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, V (i - 1) + V n = ∑ i ∈ Finset.Icc 1 n, V i from
      this k hk
    intro n _; induction n with | zero => omega | succ n ih =>
      have hi1 : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [icc_one_succ, Finset.sum_insert hi1, Finset.sum_insert hi1, Nat.add_sub_cancel]
      rcases n with _ | r; · simp [V, ha0]
      linarith [ih (by omega)]
  have hTk_le : ∫ ω, T k ω ∂μ ≤ V k + (1 / 4 : ℝ) * ∫ ω, pNorm (x ω - X k ω) ^ 2 ∂μ := by
    have hsum_p := sum_law_eq_one ((hs.measurable_J 0).mono (ℱp.le 0) le_rfl) (hs.law_J 0)
    have hq_int (j : Fin m) : Integrable (fun ω ↦ (a k ^ 2 / p j) * qNorm (Fcomp j (X k ω) - FT
        (k - 1) j ω) ^ 2) μ := int_of_histMid hs (k := k) _ (fun u ↦ (a k ^ 2 / p j) * qNorm
      (Fcomp j (padX domG Fcomp g ψ x₀ p a k u k) - padFtEntry domG Fcomp g ψ x₀ p a k u (k - 1)
      j) ^ 2) fun ω ↦ by dsimp only [X, FT]; rw [((remDet_padMid k ω).1 le_rfl).1,
        ((remDet_padMid k ω).2 (by omega)).1]
    have hsum_int := integrable_finsetSum Finset.univ fun j _ ↦ hq_int j
    have hmono := integral_mono (hT_int k) (hsum_int.add (hx_pSq.const_mul (1 / 4 : ℝ))) fun ω ↦ by
      have hT_sum : T k ω = ∑ j : Fin m, a k * ⟪Fcomp j (X k ω) - FT (k - 1) j ω, X k ω - x ω⟫_ℝ
          := by
        dsimp only [T, X, FT]
        rw [isFiniteSumDecomp_iff.mp hsum _ (remX_mem_domG Fcomp hx₀ p ha_nn hex J J' k ω),
          remFtilde_apply, remFtildeDet_apply, ← Finset.sum_sub_distrib, sum_inner,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [remFtildeEntry_apply]
      have hbound (j : Fin m) : a k * ⟪Fcomp j (X k ω) - FT (k - 1) j ω, X k ω - x ω⟫_ℝ ≤
          (a k ^ 2 / p j) * qNorm (Fcomp j (X k ω) - FT (k - 1) j ω) ^ 2 +
          p j * ((1 / 4 : ℝ) * pNorm (x ω - X k ω) ^ 2) := by
        have hy := Optimization.isDualNormPair_inner_le_young hd (half_pos (hp_pos j))
          (a k • (Fcomp j (X k ω) - FT (k - 1) j ω)) (X k ω - x ω)
        rw [real_inner_smul_left, hd.smul_right, mul_pow, sq_abs, show pNorm (X k ω - x ω) = pNorm
          (x ω - X k ω) by rw [show X k ω - x ω = -(x ω - X k ω) by abel, hd.neg_left]] at hy
        exact hy.trans_eq (by field_simp [(hp_pos j).ne']; ring)
      exact hT_sum ▸ (Finset.sum_le_sum fun j _ ↦ hbound j).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p, one_mul]; rfl)
    simp only [Pi.add_apply] at hmono
    rw [integral_add hsum_int (hx_pSq.const_mul (1 / 4 : ℝ)), integral_finsetSum _ fun j _ ↦
      hq_int j, integral_const_mul (1 / 4 : ℝ), show ∑ j : Fin m, ∫ ω, (a k ^ 2 / p j) * qNorm
      (Fcomp j (X k ω) - FT (k - 1) j ω) ^ 2 ∂μ = ∑ j : Fin m, (a k ^ 2 / p j) * ∫ ω, qNorm
      (Fcomp j (X k ω) - FT (k - 1) j ω) ^ 2 ∂μ from Finset.sum_congr rfl fun j _ ↦
      integral_const_mul ..] at hmono
    exact hmono.trans (add_le_add (sum_p_inv_qNorm_sub_ft_le_three hs hd hp_pos hq_pos a k) le_rfl)
  rw [← Finset.sum_sub_distrib, htele] at hsum_err; dsimp only [errBoundZeroRHS, V] at *; linarith

end

end ErrorBoundZero

end Papers.arxiv_2411_00979
