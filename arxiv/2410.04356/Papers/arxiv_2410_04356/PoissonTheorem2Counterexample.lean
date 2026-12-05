module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.StatisticalTheory
public import Papers.arxiv_2410_04356.RscWitnessAndErratum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Unscaled Poisson Error Bound Counterexample for Theorem 2(i)

This module formalizes `erratum_thm_main_1_poisson_unscaled_counterexample`: for the Poisson
categorical response model (`arXivDraft_main.tex:936-940`), omitting `√Λ` from the RHS estimation
bound (`L938`) and from the regularity conditions (`L936`) makes the literal bound fail by an
arbitrarily large prescribed factor `M_err > 0` for large `Λ` even under unit weights `w_g = 1`
and all side conditions (both unscaled and `√Λ`-scaled).
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory Optimization ProbabilityTheory Real
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal

section PoissonUnscaledCounterexample

private abbrev J₂ : Fin 2 → ℕ := ![2, 2]

private noncomputable def U₂ : (k : Fin 2) → Matrix (Fin (J₂ k)) (Fin (J₂ k - 1)) ℝ :=
  fun k ↦ helmertContrast (J₂ k)

private abbrev pBlk₁ : Fin 1 → ℕ := ![1]

private lemma hU₂ : ∀ k : Fin 2, IsContrastBasis (U₂ k) := fun k ↦
  isContrastBasis_helmertContrast (by fin_cases k <;> decide)

private lemma card_G_twoTwo : Fintype.card ({S // S ∈ assocSpace 2 1} × Fin 1) = 3 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_one, assocSpace_def]
  decide

private lemma interactionParamCount_twoTwo (S : Finset (Fin 2)) :
    interactionParamCount J₂ S = 1 := by
  rw [interactionParamCount_def]
  exact Finset.prod_eq_one fun k _ ↦ by fin_cases k <;> split_ifs <;> rfl

private lemma m_twoTwo :
    (Finset.univ.sup fun g : {S // S ∈ assocSpace 2 1} × Fin 1 ↦
      interactionParamCount J₂ g.1.1 * pBlk₁ g.2) = 1 := by
  let g₀ : {S // S ∈ assocSpace 2 1} × Fin 1 := ⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, 0⟩
  refine le_antisymm (Finset.sup_le fun g _ ↦ ?_) ?_
  · have hj : g.2 = 0 := Fin.ext (by omega)
    rw [interactionParamCount_twoTwo, hj]; simp [pBlk₁]
  · have hle := Finset.le_sup (f := fun g : {S // S ∈ assocSpace 2 1} × Fin 1 ↦
      interactionParamCount J₂ g.1.1 * pBlk₁ g.2) (Finset.mem_univ g₀)
    simpa [g₀, pBlk₁, interactionParamCount_twoTwo] using hle

private lemma sum_fin_pBlk₁ {M : Type*} [AddCommMonoid M] (f : Fin (∑ l, pBlk₁ l) → M) :
    (∑ j, f j) = f ⟨0, by decide⟩ :=
  Finset.sum_eq_single ⟨0, by decide⟩
    (fun b _ hb ↦ False.elim (hb (Fin.ext (by
      have h1 : (∑ l, pBlk₁ l) = 1 := by decide
      have hb1 := b.isLt; omega))))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))

private lemma abs_entry_le_frobenius_norm {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℝ) (r : R) (c : C) : |M r c| ≤ ‖M‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have h1 : M r c * M r c ≤ ∑ c' : C, M r c' * M r c' :=
    Finset.single_le_sum (fun c' _ ↦ mul_self_nonneg (M r c')) (Finset.mem_univ c)
  have h2 : (∑ c' : C, M r c' * M r c') ≤ ∑ r' : R, ∑ c' : C, M r' c' * M r' c' :=
    Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun c' _ ↦ mul_self_nonneg (M r' c'))
      (Finset.mem_univ r)
  linarith [sq (M r c)]

private lemma sum_interactionBasis_ne_empty_eq_zero (S : Finset (Fin 2)) (hS : S ≠ ∅)
    (c : Fin (interactionParamCount J₂ S)) :
    (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S k c) = 0 := by
  have hid := congrArg (fun M ↦ M ⟨0, by decide⟩ c)
    (identifiabilityProj_mul_interactionBasis_of_ne_empty (J := J₂) (U := U₂) hU₂ hS)
  change (identifiabilityProj (∏ l, J₂ l) *ᵥ
    fun k ↦ interactionBasis J₂ U₂ S k c) ⟨0, by decide⟩ = _ at hid
  rw [identifiabilityProj_mulVec_apply] at hid
  have hcard : ((∏ l : Fin 2, J₂ l : ℕ) : ℝ) ≠ 0 := by norm_num [J₂]
  have hdiv : (∑ j : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S j c) /
      ((∏ l : Fin 2, J₂ l : ℕ) : ℝ) = 0 := by
    rw [div_eq_mul_inv, mul_comm]; linarith
  exact (div_eq_zero_iff.mp hdiv).resolve_right hcard

private lemma hasPredictorScaling_const_one {n : ℕ} {w : Finset (Fin 2) → Fin 1 → ℝ}
    {C : ℝ} (hwC : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 1 ≤ w S j * C) :
    HasPredictorScaling (q := 2) (d :=
      1) pBlk₁ w C (fun (_ : Fin n) (_ : Fin (∑ j, pBlk₁ j)) ↦ 1) :=
  hasPredictorScaling_iff.mpr fun _ j S hS ↦ by
    have hj : j = 0 := Fin.ext (by omega); subst hj
    have hnorm : ‖WithLp.toLp 2 (predSubvec pBlk₁ (fun _ : Fin (∑ j, pBlk₁ j) ↦ (1 : ℝ)) 0)‖ =
        1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      let c₀ : Fin (pBlk₁ 0) := ⟨0, by decide⟩
      rw [Finset.sum_eq_single c₀
        (fun b _ hb ↦ False.elim (hb (Fin.ext (by
          have h1 : pBlk₁ 0 = 1 := by decide
          have hb1 := b.isLt; omega))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [predSubvec_apply]
    exact hnorm.le.trans (hwC S hS 0)

private noncomputable def H_empty_twoTwo :
    Matrix (Fin (∏ k, J₂ k)) (Fin (∑ j, pBlk₁ j)) ℝ :=
  interactionBasis J₂ U₂ ∅ *
    Matrix.of fun (_ : Fin (interactionParamCount J₂ ∅)) (_ : Fin (∑ j, pBlk₁ j)) ↦ (1 : ℝ)

private lemma H_empty_twoTwo_apply (r : Fin (∏ k, J₂ k)) (j : Fin (∑ l, pBlk₁ l)) :
    H_empty_twoTwo r j = 1 / 2 := by
  let c₀ : Fin (interactionParamCount J₂ ∅) :=
    ⟨0, (interactionParamCount_twoTwo ∅).symm ▸ zero_lt_one⟩
  rw [H_empty_twoTwo, Matrix.mul_apply, Finset.sum_eq_single c₀ (fun b _ hb ↦ False.elim (hb
    (Fin.ext (by
      have h1 : interactionParamCount J₂ ∅ = 1 := interactionParamCount_twoTwo ∅
      have hb1 := b.isLt; omega))))
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Matrix.of_apply, mul_one,
    interactionBasis_empty_apply]
  have hprod : ((∏ k : Fin 2, J₂ k : ℕ) : ℝ) = 4 := by norm_num [J₂]
  rw [hprod, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]

private lemma interactionBasis_transpose_mul_H_empty_twoTwo (S : Finset (Fin 2))
    (c : Fin (interactionParamCount J₂ S)) (j : Fin (∑ l, pBlk₁ l)) :
    ((interactionBasis J₂ U₂ S)ᵀ * H_empty_twoTwo) c j = if S = ∅ then 1 else 0 := by
  rw [H_empty_twoTwo, ← Matrix.mul_assoc]
  by_cases hS : S = ∅
  · subst hS
    rw [Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_interactionBasis hU₂ ∅),
      Matrix.one_mul]
    simp
  · rw [interactionBasis_transpose_mul_eq_zero hU₂ hS, Matrix.zero_mul]
    simp [hS]

private lemma betaDag_smul_H_empty_twoTwo_apply (α : ℝ)
    (sc : Σ S : {S // S ∈ assocSpace 2 2}, Fin (interactionParamCount J₂ S.1))
    (j : Fin (∑ l, pBlk₁ l)) :
    betaDag J₂ U₂ 1 (α • H_empty_twoTwo) sc j = if sc.1.1 = ∅ then α else 0 := by
  rw [← betaSlice_apply (betaDag J₂ U₂ 1 (α • H_empty_twoTwo)) sc.1 sc.2 j,
    betaDag_def, thetaDag_def, Matrix.one_mul, betaSlice_transpose_stackedBasis_mul,
    Matrix.mul_smul, Matrix.smul_apply, interactionBasis_transpose_mul_H_empty_twoTwo]
  split_ifs <;> simp

private lemma groupSupport_smul_H_empty_twoTwo {α : ℝ} (hα : α ≠ 0) :
    let S₀ : {S // S ∈ assocSpace 2 2} := ⟨∅, mem_assocSpace.mpr (by simp)⟩
    groupSupport J₂ pBlk₁ (betaDag J₂ U₂ 1 (α • H_empty_twoTwo)) = {(S₀, (0 : Fin 1))} := by
  intro S₀; ext ⟨S, j⟩
  simp only [mem_groupSupport, Finset.mem_singleton, Prod.mk.injEq]
  have hj : j = 0 := Fin.ext (by omega)
  subst hj; simp only [and_true]; constructor
  · intro hne; by_contra hS
    have hS1 : S.1 ≠ ∅ := fun h ↦ hS (Subtype.ext h)
    apply hne; ext c k
    rw [colBlock_apply, betaSlice_apply, betaDag_smul_H_empty_twoTwo_apply]; simp [hS1]
  · rintro rfl h0
    let c₀ : Fin (interactionParamCount J₂ ∅) :=
      ⟨0, (interactionParamCount_twoTwo ∅).symm ▸ zero_lt_one⟩
    have h1 := congrArg (fun M ↦ M c₀ ⟨0, by decide⟩) h0
    rw [colBlock_apply, betaSlice_apply, betaDag_smul_H_empty_twoTwo_apply] at h1
    simp only [S₀, ↓reduceIte] at h1; exact hα h1

private lemma card_groupSupport_smul_H_empty_twoTwo {α : ℝ} (hα : α ≠ 0) :
    (groupSupport J₂ pBlk₁ (betaDag J₂ U₂ 1 (α • H_empty_twoTwo))).card = 1 := by
  rw [groupSupport_smul_H_empty_twoTwo hα, Finset.card_singleton]

private lemma trueMaxOrder_smul_H_empty_twoTwo {α : ℝ} (hα : α ≠ 0) :
    trueMaxOrder J₂ pBlk₁ (betaDag J₂ U₂ 1 (α • H_empty_twoTwo)) = 0 := by
  rw [trueMaxOrder_def, groupSupport_smul_H_empty_twoTwo hα, Finset.sup_singleton]; simp

private lemma satisfiesRSC_poisson_nonneg_mean {n : ℕ} (hn : 0 < n)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (_hw : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 0 < w S j)
    {A C α : ℝ} (hA : 0 ≤ A) (_hα0 : 0 ≤ α) (hα1 : α ≤ 2) (y : Fin n → Fin (∏ k, J₂ k) → ℝ) :
    let x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ := fun _ _ ↦ 1
    SatisfiesRSC (n := n) J₂ U₂ 1 pBlk₁ w 1 (poissonLoss x y) (poissonLossGrad x y)
      ((-α) • H_empty_twoTwo) 1 A C (Real.exp (-2)) := by
  intro x; rw [satisfiesRSC_iff]; intro G_card m Δθ _ hR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _ : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
  have hG_ge : (1 : ℝ) ≤ G_card := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (G_card : ℝ) := Real.log_nonneg hG_ge
  have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
      {Δθ' | (1 : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ) * Δθ =
        (1 : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ) * Δθ'}) :=
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
  have hpen_nn : 0 ≤ A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
      sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
        {Δθ' | (1 : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ) * Δθ =
          (1 : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ) * Δθ'}) := by positivity
  have hnorm_vec : ∀ i : Fin n, ‖WithLp.toLp 2 (Δθ *ᵥ x i)‖ = ‖Δθ‖ := fun _ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, sum_fin_pBlk₁, x, mul_one]
    simp_rw [sq]
  have hbreg : (Real.exp (-2) / 2) *
      ‖(1 : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ) * Δθ‖ ^ 2 ≤
      bregmanRem (poissonLoss x y) (poissonLossGrad x y) ((-α) • H_empty_twoTwo) Δθ := by
    rw [bregmanRem_poissonLoss, Matrix.one_mul]
    have hunit : ∀ i : Fin n, (Real.exp (-2) / 2) * ‖Δθ‖ ^ 2 ≤
        ∑ k : Fin (∏ l, J₂ l), Real.exp ((((-α) • H_empty_twoTwo) *ᵥ x i) k) *
          (Real.exp ((Δθ *ᵥ x i) k) - 1 - (Δθ *ᵥ x i) k) := fun i ↦ by
      have hη : ∀ k : Fin (∏ l, J₂ l),
          -(1 : ℝ) ≤ (((-α) • H_empty_twoTwo) *ᵥ x i) k := fun k ↦ by
        have hk : (((-α) • H_empty_twoTwo) *ᵥ x i) k = -(α / 2) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, x, mul_one,
            sum_fin_pBlk₁, H_empty_twoTwo_apply]
          ring
        rw [hk]; linarith
      have hlow := bregmanUnitPois_ge_of_bdd (M := 1) (T := 1) zero_le_one hη
        ((hnorm_vec i).trans_le hR)
      rw [hnorm_vec i, show (-(1 : ℝ) - 1) = -2 by ring] at hlow
      exact hlow
    calc (Real.exp (-2) / 2) * ‖Δθ‖ ^ 2
        = (n : ℝ)⁻¹ * ∑ _ : Fin n, (Real.exp (-2) / 2) * ‖Δθ‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
            Real.exp ((((-α) • H_empty_twoTwo) *ᵥ x i) k) *
              (Real.exp ((Δθ *ᵥ x i) k) - 1 - (Δθ *ᵥ x i) k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hunit i)
            (inv_nonneg.mpr hn_pos.le)
  linarith

private lemma reparamPoissonLossGrad_neg_bound {n : ℕ} (hn : 0 < n)
    (y : Fin n → Fin (∏ k, J₂ k) → ℝ) {α₀ lam : ℝ} (hα : 0 ≤ α₀) (_hlam : 0 < lam)
    (hα_le : α₀ ≤ (1 / 3 : ℝ) * lam)
    (hscore :
      have : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
      groupLassoDualNorm (G := {S // S ∈ assocSpace 2 1} × Fin 1) (fun _ ↦ (1 : ℝ))
        (scoreBlockMatrix J₂ U₂ pBlk₁ (fun _ _ ↦ 1)
          (fun _ ↦ poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1))) y) ≤ lam / 2)
    (S : {S // S ∈ assocSpace 2 1}) (c : Fin (interactionParamCount J₂ S.1))
    (j : Fin (∑ l, pBlk₁ l)) :
    let x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ := fun _ _ ↦ 1
    |reparamPoissonLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j| ≤
      if S.1 = ∅ then (5 / 6 : ℝ) * lam else lam / 2 := by
  intro x
  have _ : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean_val : ∀ (k : Fin (∏ l, J₂ l)),
      poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1)) k = Real.exp (-(α₀ / 2)) := fun k ↦ by
    rw [poissonMean_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_one,
      sum_fin_pBlk₁, H_empty_twoTwo_apply]
    ring
  let j0 : Fin 1 := 0
  let c0 : Fin (pBlk₁ j0) := ⟨0, by decide⟩
  have hsb_eq : scoreBlockMatrix J₂ U₂ pBlk₁ x
      (fun i ↦ poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1))) y (S, j0) c c0 =
      (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c * Real.exp (-(α₀ / 2))) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
        interactionBasis J₂ U₂ S.1 k c * y i k := by
    rw [scoreBlockMatrix_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, predSubvec_apply,
      Pi.sub_apply, j0, c0]
    simp_rw [hmean_val]
    have hx1 : ∀ i : Fin n, x i (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) = 1 := fun _ ↦ rfl
    simp_rw [hx1, mul_one, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, Finset.sum_comm]
  have hgrad_eq : reparamPoissonLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j =
      (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
        interactionBasis J₂ U₂ S.1 k c * y i k := by
    rw [reparamPoissonLossGrad_apply, Matrix.mul_zero, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, stackedBasis_apply, poissonLossGrad_apply,
      poissonUnitLossGrad_apply, poissonMean_apply, Matrix.zero_mulVec, Pi.zero_apply,
      Real.exp_zero, x, mul_one]
    have hterm : ∀ k : Fin (∏ l, J₂ l),
        interactionBasis J₂ U₂ S.1 k c * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 - y i k)) =
        interactionBasis J₂ U₂ S.1 k c -
          ∑ i : Fin n, (n : ℝ)⁻¹ * (interactionBasis J₂ U₂ S.1 k c * y i k) := fun k ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, mul_sub, mul_one,
        Finset.mul_sum, Finset.mul_sum]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    simp_rw [hterm, Finset.sum_sub_distrib]
    refine congrArg (_ - ·) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hdiff_eq : reparamPoissonLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j =
      scoreBlockMatrix J₂ U₂ pBlk₁ x
        (fun _ ↦ poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1))) y (S, j0) c c0 +
      (1 - Real.exp (-(α₀ / 2))) * ∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c := by
    have hsum1 : (∑ k : Fin (∏ l, J₂ l),
        interactionBasis J₂ U₂ S.1 k c * Real.exp (-(α₀ / 2))) =
        Real.exp (-(α₀ / 2)) * ∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c := by
      rw [← Finset.sum_mul, mul_comm]
    linarith
  have hsb_bd : |scoreBlockMatrix J₂ U₂ pBlk₁ x
      (fun _ ↦ poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1))) y (S, j0) c c0| ≤
      lam / 2 := by
    have hdu := (groupLassoDualNorm_le_iff (G := {S // S ∈ assocSpace 2 1} × Fin 1)
      (fun _ ↦ zero_lt_one)).mp hscore (S, j0)
    rw [mul_one] at hdu
    exact (abs_entry_le_frobenius_norm _ c c0).trans hdu
  by_cases hS : S.1 = ∅
  · simp only [hS, ↓reduceIte]
    have hsum_empty : (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c) = 2 := by
      obtain ⟨S1, hS1⟩ := S
      simp only at hS
      subst hS
      have hterm : ∀ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ ∅ k c =
          (Real.sqrt ((∏ k : Fin 2, J₂ k : ℕ) : ℝ))⁻¹ := fun k ↦
        interactionBasis_empty_apply (J := J₂) (U := U₂) k c
      simp_rw [hterm]
      have hprod : ((∏ k : Fin 2, J₂ k : ℕ) : ℝ) = 4 := by norm_num [J₂]
      rw [hprod, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    have hexp_nn : 0 ≤ 1 - Real.exp (-(α₀ / 2)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hexp_le : 1 - Real.exp (-(α₀ / 2)) ≤ α₀ / 2 := by
      linarith [Real.add_one_le_exp (-(α₀ / 2))]
    have htri : |reparamPoissonLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j| ≤
        |scoreBlockMatrix J₂ U₂ pBlk₁ x
          (fun i ↦ poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1))) y (S, j0) c c0| +
        |(1 - Real.exp (-(α₀ / 2))) *
          ∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c| := by
      rw [hdiff_eq]; exact abs_add_le _ _
    rw [hsum_empty, abs_of_nonneg (mul_nonneg hexp_nn zero_le_two)] at htri
    linarith
  · simp only [hS, ↓reduceIte]
    rw [sum_interactionBasis_ne_empty_eq_zero S.1 hS c, mul_zero, add_zero] at hdiff_eq
    rwa [hdiff_eq]

private lemma bhat_empty_entry_of_isMinOn_poisson {n : ℕ} (hn : 0 < n)
    (y : Fin n → Fin (∏ k, J₂ k) → ℝ) {α₀ lam : ℝ} (hα : 0 ≤ α₀) (hlam : 0 < lam)
    (hα_le : α₀ ≤ (1 / 3 : ℝ) * lam)
    (hscore :
      have : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
      groupLassoDualNorm (G := {S // S ∈ assocSpace 2 1} × Fin 1) (fun _ ↦ (1 : ℝ))
        (scoreBlockMatrix J₂ U₂ pBlk₁ (fun _ _ ↦ 1)
          (fun _ ↦ poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1))) y) ≤ lam / 2)
    {BHat : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ j, pBlk₁ j)) ℝ}
    (hmin : IsMinOn (fun B ↦ reparamPoissonLoss J₂ U₂ (fun _ _ ↦ 1) y B +
      lam * groupLassoPenalty J₂ pBlk₁ (fun _ _ ↦ 1) (betaSlice B))
      Set.univ BHat)
    (j : Fin (∑ l, pBlk₁ l)) :
    BHat ⟨⟨∅, mem_assocSpace.mpr (by simp)⟩,
      ⟨0, (interactionParamCount_twoTwo ∅).symm ▸ zero_lt_one⟩⟩ j = 0 := by
  let x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ := fun _ _ ↦ 1
  let w : Finset (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
  let B0 : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ j, pBlk₁ j)) ℝ := 0
  have hbreg_nn : 0 ≤ reparamPoissonLoss J₂ U₂ x y BHat -
      reparamPoissonLoss J₂ U₂ x y B0 -
      ⟪reparamPoissonLossGrad J₂ U₂ x y B0, BHat⟫_ℝ := by
    have hb := bregmanRem_reparamPoissonLoss J₂ U₂ x y B0 BHat
    rw [show B0 + BHat = BHat from zero_add BHat] at hb
    rw [hb]
    exact bregmanRem_poissonLoss_nonneg x y _ _
  have hmin0 := hmin (Set.mem_univ B0)
  have hpen0 : groupLassoPenalty J₂ pBlk₁ w (betaSlice B0) = 0 := by
    simp [B0, groupLassoPenalty_apply]
  change reparamPoissonLoss J₂ U₂ x y BHat +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice BHat) ≤
    reparamPoissonLoss J₂ U₂ x y B0 +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice B0) at hmin0
  rw [hpen0, mul_zero, add_zero] at hmin0
  have hineq : ⟪reparamPoissonLossGrad J₂ U₂ x y B0, BHat⟫_ℝ +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice BHat) ≤ 0 := by linarith
  let cOf : (S : {S // S ∈ assocSpace 2 1}) → Fin (interactionParamCount J₂ S.1) :=
    fun S ↦ ⟨0, (interactionParamCount_twoTwo S.1).symm ▸ zero_lt_one⟩
  have hc_uniq : ∀ (S : {S // S ∈ assocSpace 2 1}) (c : Fin (interactionParamCount J₂ S.1)),
      c = cOf S := fun S c ↦ Fin.ext (by
    have h1 : interactionParamCount J₂ S.1 = 1 := interactionParamCount_twoTwo S.1
    have hc1 := c.isLt
    omega)
  have hinner_eq : ⟪reparamPoissonLossGrad J₂ U₂ x y B0, BHat⟫_ℝ =
      ∑ S : {S // S ∈ assocSpace 2 1},
        reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j * BHat ⟨S, cOf S⟩ j := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single (cOf S) (fun c _ hc ↦ False.elim (hc (hc_uniq S c)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    exact Finset.sum_eq_single j (fun b _ hb ↦ False.elim (hb (Fin.ext (by
      have h1 : (∑ l, pBlk₁ l) = 1 := by decide
      have hb1 := b.isLt; have hj1 := j.isLt; omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  have hpen_eq : groupLassoPenalty J₂ pBlk₁ w (betaSlice BHat) =
      ∑ S : {S // S ∈ assocSpace 2 1}, |BHat ⟨S, cOf S⟩ j| := by
    rw [groupLassoPenalty_apply]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fin.sum_univ_one]
    dsimp [w]
    rw [one_mul]
    have hnorm_col : ‖colBlock pBlk₁ (betaSlice BHat S) 0‖ = |BHat ⟨S, cOf S⟩ j| := by
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, sq_abs]
      rw [Finset.sum_eq_single (cOf S) (fun c _ hc ↦ False.elim (hc (hc_uniq S c)))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      let c₀ : Fin (pBlk₁ 0) := ⟨0, by decide⟩
      have hj_eq : finSigmaFinEquiv ⟨0, c₀⟩ = j := Fin.ext (by
        have h1 : (∑ l, pBlk₁ l) = 1 := by decide
        have hj1 := j.isLt; omega)
      rw [Finset.sum_eq_single c₀
        (fun b _ hb ↦ False.elim (hb (Fin.ext (by
          have h1 : pBlk₁ 0 = 1 := by decide
          have hb1 := b.isLt; omega))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [colBlock_apply, betaSlice_apply, hj_eq]
      exact (sq (BHat ⟨S, cOf S⟩ j)).symm
    exact hnorm_col
  rw [hinner_eq, hpen_eq, Finset.mul_sum, ← Finset.sum_add_distrib] at hineq
  have hterm_nn : ∀ S : {S // S ∈ assocSpace 2 1},
      0 ≤ reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j * BHat ⟨S, cOf S⟩ j +
        lam * |BHat ⟨S, cOf S⟩ j| := fun S ↦ by
    have hbd := reparamPoissonLossGrad_neg_bound hn y hα hlam hα_le hscore S (cOf S) j
    have hbd' : |reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j| ≤ lam := by
      have h0 : reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j =
          reparamPoissonLossGrad J₂ U₂ x y 0 ⟨S, cOf S⟩ j := rfl
      rw [h0]
      split_ifs at hbd <;> linarith
    have habs : -(reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j * BHat ⟨S, cOf S⟩ j) ≤
        lam * |BHat ⟨S, cOf S⟩ j| := by
      rw [← neg_mul]
      calc -reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j * BHat ⟨S, cOf S⟩ j
          ≤ |-reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j * BHat ⟨S, cOf S⟩ j| :=
            le_abs_self _
        _ = |reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S, cOf S⟩ j| * |BHat ⟨S, cOf S⟩ j| := by
            rw [abs_mul, abs_neg]
        _ ≤ lam * |BHat ⟨S, cOf S⟩ j| :=
            mul_le_mul_of_nonneg_right hbd' (abs_nonneg _)
    linarith
  let S₀ : {S // S ∈ assocSpace 2 1} := ⟨∅, mem_assocSpace.mpr (by simp)⟩
  have hS₀_le : reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S₀, cOf S₀⟩ j * BHat ⟨S₀, cOf S₀⟩ j +
      lam * |BHat ⟨S₀, cOf S₀⟩ j| ≤ 0 :=
    (Finset.single_le_sum (fun S _ ↦ hterm_nn S) (Finset.mem_univ S₀)).trans hineq
  have hbd0 := reparamPoissonLossGrad_neg_bound hn y hα hlam hα_le hscore S₀ (cOf S₀) j
  simp only [S₀, ↓reduceIte] at hbd0
  have habs0 : -(reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S₀, cOf S₀⟩ j * BHat ⟨S₀, cOf S₀⟩ j) ≤
      (5 / 6 : ℝ) * lam * |BHat ⟨S₀, cOf S₀⟩ j| := by
    rw [← neg_mul]
    calc -reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S₀, cOf S₀⟩ j * BHat ⟨S₀, cOf S₀⟩ j
        ≤ |-reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S₀, cOf S₀⟩ j * BHat ⟨S₀, cOf S₀⟩ j| :=
          le_abs_self _
      _ = |reparamPoissonLossGrad J₂ U₂ x y B0 ⟨S₀, cOf S₀⟩ j| * |BHat ⟨S₀, cOf S₀⟩ j| := by
          rw [abs_mul, abs_neg]
      _ ≤ ((5 / 6 : ℝ) * lam) * |BHat ⟨S₀, cOf S₀⟩ j| :=
          mul_le_mul_of_nonneg_right hbd0 (abs_nonneg _)
  have h16 : (1 / 6 : ℝ) * lam * |BHat ⟨S₀, cOf S₀⟩ j| ≤ 0 := by linarith
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h16 (by positivity))

private lemma exists_isMinOn_poisson_twoTwo {n : ℕ} (_hn : 0 < n)
    (x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ) (y_nat : Fin n → Fin (∏ k, J₂ k) → ℕ)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (hw : ∀ S ∈ assocSpace 2 1, ∀ j, 1 ≤ w S j)
    {lam : ℝ} (hlam : 0 < lam) :
    let y : Fin n → Fin (∏ k, J₂ k) → ℝ := fun i k ↦ (y_nat i k : ℝ)
    ∃ B_min : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
        (Fin (∑ j, pBlk₁ j)) ℝ,
      IsMinOn (fun B ↦ reparamPoissonLoss J₂ U₂ x y B +
        lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice B)) Set.univ B_min := by
  intro y
  let R_m := Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)
  let C_m := Fin (∑ j, pBlk₁ j)
  let N := Fintype.card (R_m × C_m)
  let e : R_m × C_m ≃ Fin N := Fintype.equivFin (R_m × C_m)
  let toMat : EuclideanSpace ℝ (Fin N) → Matrix R_m C_m ℝ := fun v r c ↦ v (e (r, c))
  let toVec : Matrix R_m C_m ℝ → EuclideanSpace ℝ (Fin N) :=
    fun M ↦ WithLp.toLp 2 fun idx ↦ M (e.symm idx).1 (e.symm idx).2
  have htoMat_toVec : ∀ M, toMat (toVec M) = M := fun M ↦ by
    ext r c; simp [toMat, toVec]
  have hnorm_vec : ∀ v, ‖v‖ = ‖toMat v‖ := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [Real.norm_eq_abs, sq_abs, sq]
    exact (e.sum_comp fun idx ↦ v idx * v idx).symm.trans (Fintype.sum_prod_type _)
  let C_y : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
    (y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)
  have hcont_eta : ∀ (i : Fin n) (k : Fin (∏ l, J₂ l)),
      Continuous fun v : EuclideanSpace ℝ (Fin N) ↦
        ((stackedBasis J₂ U₂ 1 * toMat v) *ᵥ x i) k := fun i k ↦ by
    simp only [Matrix.mulVec, dotProduct, toMat]
    refine continuous_multiset_sum Finset.univ.val fun j _ ↦
      (continuous_multiset_sum Finset.univ.val fun sc _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (e (sc, j)))).mul
        continuous_const
  have hcont_loss : Continuous fun v : EuclideanSpace ℝ (Fin N) ↦
      reparamPoissonLoss J₂ U₂ x y (toMat v) := by
    simp only [reparamPoissonLoss_apply, poissonLoss_apply, poissonUnitLoss_apply, dotProduct]
    refine continuous_const.mul (continuous_multiset_sum Finset.univ.val fun i _ ↦
      Continuous.add
        (continuous_multiset_sum Finset.univ.val fun k _ ↦
          continuous_const.mul (hcont_eta i k)).neg
        (continuous_multiset_sum Finset.univ.val fun k _ ↦
          Real.continuous_exp.comp (hcont_eta i k)))
  have hcont_pen : Continuous fun v : EuclideanSpace ℝ (Fin N) ↦
      groupLassoPenalty J₂ pBlk₁ w (betaSlice (toMat v)) := by
    simp only [groupLassoPenalty_apply]
    refine continuous_multiset_sum Finset.univ.val fun S _ ↦
      continuous_multiset_sum Finset.univ.val fun j _ ↦ continuous_const.mul ?_
    have hnorm_eq : ∀ M : Matrix (Fin (interactionParamCount J₂ S.1)) (Fin (pBlk₁ j)) ℝ,
        ‖M‖ = Real.sqrt (∑ r, ∑ c, (M r c) ^ 2) := fun M ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Real.sq_sqrt (by positivity)]
      simp_rw [sq]
    simp_rw [hnorm_eq]
    refine Continuous.sqrt (continuous_multiset_sum Finset.univ.val fun r _ ↦
      continuous_multiset_sum Finset.univ.val fun c _ ↦ ?_)
    have hentry_cont : Continuous fun v : EuclideanSpace ℝ (Fin N) ↦
        colBlock pBlk₁ (betaSlice (toMat v) S) j r c := by
      simp_rw [colBlock_apply, betaSlice_apply]
      exact PiLp.continuous_apply 2 (fun _ ↦ ℝ) (e (⟨S, r⟩, finSigmaFinEquiv ⟨j, c⟩))
    exact hentry_cont.pow 2
  have hnorm_le : ∀ B : Matrix R_m C_m ℝ,
      ‖B‖ ≤ groupLassoPenalty J₂ pBlk₁ w (betaSlice B) := fun B ↦ by
    let a : {S // S ∈ assocSpace 2 1} × Fin 1 → ℝ :=
      fun g ↦ ‖colBlock pBlk₁ (betaSlice B g.1) g.2‖
    have ha_nn : ∀ g, 0 ≤ a g := fun _ ↦ norm_nonneg _
    have hsq : ‖B‖ ^ 2 ≤ (∑ g : {S // S ∈ assocSpace 2 1} × Fin 1, a g) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fintype.sum_sigma]
      let j₀ : Fin (∑ l, pBlk₁ l) := ⟨0, by decide⟩
      have hj0_eq : finSigmaFinEquiv ⟨(0 : Fin 1), ⟨0, by decide⟩⟩ = j₀ := Fin.ext (by
        have h1 : (∑ l, pBlk₁ l) = 1 := by decide
        omega)
      have hterm : ∀ g : {S // S ∈ assocSpace 2 1} × Fin 1,
          (∑ c : Fin (interactionParamCount J₂ g.1.1), B ⟨g.1, c⟩ j₀ * B ⟨g.1, c⟩ j₀) ≤
          a g * ∑ g' : {S // S ∈ assocSpace 2 1} × Fin 1, a g' := fun g ↦ by
        rcases g with ⟨S, j⟩
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        have hcol_sq : (∑ c : Fin (interactionParamCount J₂ S.1),
            B ⟨S, c⟩ j₀ * B ⟨S, c⟩ j₀) = a (S, 0) ^ 2 := by
          dsimp only [a]
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          let c₀ : Fin (pBlk₁ 0) := ⟨0, by decide⟩
          rw [Finset.sum_eq_single c₀
            (fun b _ hb ↦ False.elim (hb (by revert b; decide)))
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          simp only [colBlock_apply, betaSlice_apply]
          have hc_eq : B ⟨S, c⟩ j₀ = B ⟨S, c⟩ (finSigmaFinEquiv ⟨0, c₀⟩) :=
            congrArg (B ⟨S, c⟩) hj0_eq.symm
          rw [hc_eq]
        rw [hcol_sq, sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun g' _ ↦ ha_nn g') (Finset.mem_univ (S, (0 : Fin 1))))
          (ha_nn (S, 0))
      have hLHS : (∑ S : {S // S ∈ assocSpace 2 1},
          ∑ c : Fin (interactionParamCount J₂ S.1),
          ∑ j : Fin (∑ l, pBlk₁ l), B ⟨S, c⟩ j * B ⟨S, c⟩ j) =
          ∑ g : {S // S ∈ assocSpace 2 1} × Fin 1,
            (∑ c : Fin (interactionParamCount J₂ g.1.1), B ⟨g.1, c⟩ j₀ * B ⟨g.1, c⟩ j₀) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fin.sum_univ_one]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        exact sum_fin_pBlk₁ (fun j ↦ B ⟨S, c⟩ j * B ⟨S, c⟩ j)
      rw [hLHS]
      exact (Finset.sum_le_sum fun g _ ↦ hterm g).trans_eq (by rw [← Finset.sum_mul, sq])
    refine ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun g _ ↦ ha_nn g)).mp hsq).trans ?_
    rw [Fintype.sum_prod_type, groupLassoPenalty_apply]
    exact Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun j _ ↦
      le_mul_of_one_le_left (norm_nonneg _) (hw S.1 S.2 j)
  have hloss_lb : ∀ B : Matrix R_m C_m ℝ, -C_y ≤ reparamPoissonLoss J₂ U₂ x y B := fun B ↦ by
    rw [reparamPoissonLoss_apply, poissonLoss_apply]
    have hunit : ∀ (m : ℕ) (η : ℝ),
        -((m : ℝ) * Real.log ((m : ℝ) + 1)) ≤ -(m : ℝ) * η + Real.exp η := fun m η ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [(Real.exp_pos η).le]
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have h1 : (m : ℝ) * (1 - Real.log m + η) ≤ Real.exp η := by
          calc (m : ℝ) * (1 - Real.log m + η)
              = Real.exp (Real.log m) * ((η - Real.log m) + 1) := by
                rw [Real.exp_log hm_pos]; ring
            _ ≤ Real.exp (Real.log m) * Real.exp (η - Real.log m) :=
                mul_le_mul_of_nonneg_left (Real.add_one_le_exp (η - Real.log m))
                  (Real.exp_pos _).le
            _ = Real.exp η := by rw [← Real.exp_add, add_sub_cancel]
        have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
          Real.log_le_log hm_pos (by linarith)
        have hmul_le : (m : ℝ) * Real.log m ≤ (m : ℝ) * Real.log ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_le hm_pos.le
        linarith
    have hrow : ∀ i : Fin n,
        -(∑ k : Fin (∏ l, J₂ l), (y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)) ≤
          poissonUnitLoss ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) (y i) := fun i ↦ by
      rw [poissonUnitLoss_apply, dotProduct, ← Finset.sum_neg_distrib]
      have hsub_add : -(∑ k : Fin (∏ l, J₂ l), y i k * ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k) +
          ∑ k : Fin (∏ l, J₂ l), Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k) =
          ∑ k : Fin (∏ l, J₂ l),
            (-(y i k * ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k) +
              Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      rw [hsub_add]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change -((y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)) ≤
        -(y i k * ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k) +
          Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k)
      have hy_eq : y i k = (y_nat i k : ℝ) := rfl
      rw [hy_eq]
      nlinarith [hunit (y_nat i k) (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k)]
    calc -C_y = (n : ℝ)⁻¹ * ∑ i : Fin n,
            -(∑ k : Fin (∏ l, J₂ l), (y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)) := by
          dsimp [C_y]; rw [← mul_neg, ← Finset.sum_neg_distrib]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            poissonUnitLoss ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) (y i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun v ↦
    reparamPoissonLoss J₂ U₂ x y (toMat v) +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice (toMat v))
  have hg_cont : Continuous g := hcont_loss.add (continuous_const.mul hcont_pen)
  have hcoerc : ∀ v, lam * ‖v‖ - C_y ≤ g v := fun v ↦ by
    rw [hnorm_vec v]
    have h1 := hloss_lb (toMat v)
    have h2 := mul_le_mul_of_nonneg_left (hnorm_le (toMat v)) hlam.le
    dsimp only [g]; linarith
  let rad : ℝ := (g 0 + C_y) / lam + 1
  have h0_le : 0 ≤ g 0 + C_y := by have := hcoerc 0; simp at this; linarith
  have hrad_pos : 0 < rad := by positivity
  have h0_mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.closedBall 0 rad :=
    Metric.mem_closedBall_self hrad_pos.le
  obtain ⟨v_min, _, hv_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) rad).exists_isMinOn ⟨0, h0_mem⟩
      hg_cont.continuousOn
  have hv_all : IsMinOn g Set.univ v_min := fun v _ ↦ by
    by_cases hv : v ∈ Metric.closedBall 0 rad
    · exact hv_min hv
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      have h1 : g v_min ≤ g 0 := hv_min h0_mem
      have h2 := hcoerc v
      have h3 : g 0 + C_y < lam * ‖v‖ := by rw [← div_lt_iff₀' hlam]; linarith
      have h4 : g 0 < lam * ‖v‖ - C_y := by linarith
      have hlt : g v_min < g v := lt_of_le_of_lt h1 (lt_of_lt_of_le h4 h2)
      exact hlt.le
  exact ⟨toMat v_min, fun B _ ↦ by
    have h1 : g v_min ≤ g (toVec B) := hv_all (Set.mem_univ (toVec B))
    dsimp only [g] at h1; rwa [htoMat_toVec] at h1⟩

/-- Counterexample showing that the literal Poisson error bound in Theorem 2(i)
(`arXivDraft_main.tex:936-938`), which omits `√Λ` from `√(Λ m / n) + √(Λ log|G| / n)`, fails by an
arbitrarily large prescribed factor `M_err > 0` for large `Λ` even under unit weights `w_g = 1`
and all side conditions (both unscaled and `√Λ`-scaled). -/
theorem erratum_thm_main_1_poisson_unscaled_counterexample
    {M_err : ℝ} (hM : 0 < M_err) :
    let q : ℕ := 2
    let d : ℕ := 1
    let t : ℕ := 1
    let J : Fin 2 → ℕ := ![2, 2]
    let U : (k : Fin 2) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ :=
      fun k ↦ helmertContrast (J k)
    let pBlk : Fin 1 → ℕ := ![1]
    let w : Finset (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
    ∃ (n : ℕ) (C Λ R A kappaPois B B' xi p_rsc : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x : Fin n → Fin (∑ j, pBlk j) → ℝ)
      (Y : Fin n → Ω → Fin (∏ k, J k) → ℝ)
      (Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ)
      (BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
        (Fin (∑ j, pBlk j)) ℝ)
      (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ),
      let G := {S // S ∈ assocSpace q d} × Fin t
      let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
      let θDag := thetaDag 1 θStar
      let bDag := betaDag J U 1 θStar
      let SCard : ℕ := (groupSupport J pBlk bDag).card
      let lam : ℝ := xi * B * C *
        (Real.sqrt (Λ * (m : ℝ) / (n : ℝ)) +
          Real.sqrt (Λ * Real.log (Fintype.card G : ℝ) / (n : ℝ)))
      let literalBound : ℝ :=
        (6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaPois) *
          (Real.sqrt ((m : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
      (∀ k, IsContrastBasis (U k)) ∧ 0 < n ∧ (∀ j, 0 < pBlk j) ∧
      0 < C ∧ 0 < Λ ∧ 0 < R ∧ 0 < kappaPois ∧ 24 ≤ B ∧ B' ≤ 2 ∧ 1 ≤ xi ∧
      (∀ ω i k, Y i ω k = (Y_nat i ω k : ℝ)) ∧
      HasPredictorScaling (q := q) (d := d) pBlk w C x ∧
      (∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag *ᵥ x i) k ≤ Λ) ∧
      iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y_nat ik.1 ω ik.2) P ∧
      (∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y_nat i ω k)
        (poissonMeasure ⟨poissonMean (θDag *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P) ∧
      1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d pBlk w 1
        (poissonLoss x (fun i ↦ Y i ω)) (poissonLossGrad x (fun i ↦ Y i ω))
        θDag R A C kappaPois} ∧
      (∀ ω, IsMinOn (fun B_cand ↦ reparamPoissonLoss J U x (fun i ↦ Y i ω) B_cand +
        lam * groupLassoPenalty J pBlk w (betaSlice B_cand)) Set.univ (BHat ω)) ∧
      trueMaxOrder J pBlk bDag ≤ d ∧
      (xi - 1) * (Real.sqrt ((m : ℝ) / (n : ℝ)) +
        Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ))) ≤ 1 / 8 ∧
      (xi - 1) * (Real.sqrt ((m : ℝ) / (n : ℝ)) +
        Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ))) ≤ (1 / 8 : ℝ) * Real.sqrt Λ ∧
      (m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ) ≤ 1 / 128 ∧
      (m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ) ≤ (1 / 128 : ℝ) * Λ ∧
      lam * Real.sqrt (SCard : ℝ) ≤ R * kappaPois / 6 ∧
      96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ))) 0 *
        (SCard : ℝ) ≤ kappaPois ∧
      SCard = 1 ∧
      0 < 1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ∧
      P.real {ω |
        ‖stackedBasis J U d * BHat ω - θDag‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
        ‖embedBeta (BHat ω) - bDag‖ ≤ M_err * literalBound} <
        1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 *
          ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) := by
  intro q d t J U pBlk w
  let C : ℝ := 1
  let R : ℝ := 1
  let A : ℝ := 1
  let kappaPois : ℝ := Real.exp (-2)
  let B : ℝ := 24
  let B' : ℝ := 2
  let xi : ℝ := 2
  let p_rsc : ℝ := 0
  have hkappa_pos : 0 < kappaPois := by positivity
  let L_sqrt : ℝ := 18 * M_err / kappaPois + 2
  let Λ : ℝ := L_sqrt ^ 2
  have hL_ge2 : 2 ≤ L_sqrt := by
    have : 0 < 18 * M_err / kappaPois := by positivity
    linarith
  have hΛ_ge4 : 4 ≤ Λ := by
    dsimp [Λ]; nlinarith
  have hΛ_ge1 : 1 ≤ Λ := by linarith
  have hΛ_pos : 0 < Λ := by positivity
  have hsqrtΛ : Real.sqrt Λ = L_sqrt := Real.sqrt_sq (by linarith)
  let K_n : ℝ := max (384 : ℝ) (max (6 * (48 * L_sqrt / (kappaPois / 6)) ^ 2)
    (96 * 3 / kappaPois))
  obtain ⟨n, hn_gt⟩ := exists_nat_gt K_n
  have hn_gt_384 : (384 : ℝ) < n := lt_of_le_of_lt (le_max_left 384 _) hn_gt
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn_gt_384
    norm_num at hn_gt_384
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog3_lt2 : Real.log 3 < 2 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (by norm_num) (by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let u_n : ℝ := Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / n)
  have hu_pos : 0 < u_n := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_nonneg _)
  have hu_sq : u_n ^ 2 ≤ 6 / (n : ℝ) := by
    have h1 : u_n ^ 2 ≤ 2 * ((1 : ℝ) / n + Real.log 3 / n) := by
      dsimp [u_n]
      nlinarith [sq_nonneg (Real.sqrt ((1 : ℝ) / n) - Real.sqrt (Real.log 3 / n)),
        Real.sq_sqrt (by positivity : 0 ≤ (1 : ℝ) / n),
        Real.sq_sqrt (by positivity : 0 ≤ Real.log 3 / n)]
    have h2 : (1 : ℝ) / n + Real.log 3 / n ≤ 3 / (n : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    calc u_n ^ 2 ≤ 2 * ((1 : ℝ) / n + Real.log 3 / n) := h1
      _ ≤ 2 * (3 / (n : ℝ)) := by gcongr
      _ = 6 / (n : ℝ) := by ring
  have hu_le_18 : u_n ≤ 1 / 8 := by
    refine (sq_le_sq₀ hu_pos.le (by norm_num)).mp (hu_sq.trans ?_)
    rw [div_le_iff₀ hn_pos]; linarith
  have hsum3_128 : (1 : ℝ) / n + Real.log 3 / (n : ℝ) ≤ 1 / 128 := by
    have h1 : (1 : ℝ) / n + Real.log 3 / (n : ℝ) ≤ 3 / (n : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h2 : (3 : ℝ) / (n : ℝ) ≤ 1 / 128 := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  let lam : ℝ := xi * B * C * (Real.sqrt Λ * u_n)
  have hlam_eq : lam = 48 * L_sqrt * u_n := by dsimp [lam, xi, B, C]; rw [hsqrtΛ]; ring
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_kap : lam ≤ R * kappaPois / 6 := by
    have hn1 : 6 * (48 * L_sqrt / (kappaPois / 6)) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt
    have hu_le : u_n ≤ (kappaPois / 6) / (48 * L_sqrt) := by
      refine (sq_le_sq₀ hu_pos.le (by positivity)).mp (hu_sq.trans ?_)
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hn1' : 6 * (48 * L_sqrt) ^ 2 < (kappaPois / 6) ^ 2 * (n : ℝ) := by
        calc 6 * (48 * L_sqrt) ^ 2
            = (6 * (48 * L_sqrt / (kappaPois / 6)) ^ 2) * (kappaPois / 6) ^ 2 := by
              field_simp
          _ < (n : ℝ) * (kappaPois / 6) ^ 2 :=
              mul_lt_mul_of_pos_right hn1 (by positivity)
          _ = (kappaPois / 6) ^ 2 * (n : ℝ) := mul_comm _ _
      have hmul : (6 : ℝ) / (n : ℝ) * (48 * L_sqrt) ^ 2 = (6 * (48 * L_sqrt) ^ 2) / (n : ℝ) := by
        ring
      rw [hmul, div_le_iff₀ hn_pos]
      exact hn1'.le
    rw [hlam_eq, show R * kappaPois / 6 = kappaPois / 6 by dsimp [R]; ring]
    calc 48 * L_sqrt * u_n ≤ (48 * L_sqrt) * ((kappaPois / 6) / (48 * L_sqrt)) :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = kappaPois / 6 := mul_div_cancel₀ _ (by positivity)
  have hcompat_bd : 96 * max (A * C ^ 2 * (Real.log 3 / (n : ℝ) + (1 : ℝ) / n)) 0 ≤ kappaPois := by
    have hn2 : 96 * 3 / kappaPois < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt
    have hmax : max (A * C ^ 2 * (Real.log 3 / (n : ℝ) + (1 : ℝ) / n)) 0 =
        Real.log 3 / (n : ℝ) + (1 : ℝ) / n := by
      dsimp [A, C]; rw [one_pow, one_mul, one_mul, max_eq_left (by positivity)]
    rw [hmax]
    have hsum3 : Real.log 3 / (n : ℝ) + (1 : ℝ) / n ≤ 3 / (n : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [div_lt_iff₀ hkappa_pos] at hn2
    calc 96 * (Real.log 3 / (n : ℝ) + (1 : ℝ) / n) ≤ 96 * (3 / (n : ℝ)) := by gcongr
      _ = (96 * 3) / (n : ℝ) := by ring
      _ ≤ kappaPois := (div_le_iff₀ hn_pos).mpr (by linarith)
  let α₀ : ℝ := (1 / 3 : ℝ) * lam
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_le2 : α₀ ≤ 2 := by
    have hkap_le1 : kappaPois ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h1 : lam ≤ 1 / 6 := by
      have : R * kappaPois / 6 ≤ 1 / 6 := by dsimp [R]; linarith
      linarith
    dsimp [α₀]; linarith
  let θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ := (-α₀) • H_empty_twoTwo
  let θDag := thetaDag 1 θStar
  have hθDag_eq : θDag = (-α₀) • H_empty_twoTwo := by
    simp [θDag, thetaDag_def, θStar]
  let x : Fin n → Fin (∑ j, pBlk j) → ℝ := fun _ _ ↦ 1
  let μ_pois : Fin n × Fin (∏ l, J l) → Measure ℕ := fun ik ↦
    poissonMeasure ⟨poissonMean (θDag *ᵥ x ik.1) ik.2, (poissonMean_pos _ _).le⟩
  have hμ_prob : ∀ ik, IsProbabilityMeasure (μ_pois ik) := fun ik ↦
    isProbabilityMeasure_iff.mpr <| by
      let r : ℝ≥0 := ⟨poissonMean (θDag *ᵥ x ik.1) ik.2, (poissonMean_pos _ _).le⟩
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      rw [h1]
      have hsum : HasSum
          (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) * (1 : ℝ))
          1 := by
        have h0 := TauCeti.Probability.hasSum_pow_poissonMeasure r 1
        simpa only [one_pow, mul_one, sub_self, zero_mul, Real.exp_zero] using h0
      have hlin := TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ zero_le_one) r hsum
      simpa only [ENNReal.ofReal_one, lintegral_one] using hlin
  let Ω := Fin n × Fin (∏ l, J l) → ℕ
  let P : Measure Ω := Measure.pi μ_pois
  have hP_prob : IsProbabilityMeasure P :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ_pois hμ_prob
  let Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ := fun i ω k ↦ ω (i, k)
  let Y : Fin n → Ω → Fin (∏ k, J k) → ℝ := fun i ω k ↦ (Y_nat i ω k : ℝ)
  have hY_cast : ∀ ω i k, Y i ω k = (Y_nat i ω k : ℝ) := fun _ _ _ ↦ rfl
  have hex_min : ∀ ω, ∃ B_min, IsMinOn (fun B_cand ↦
      reparamPoissonLoss J U x (fun i ↦ Y i ω) B_cand +
        lam * groupLassoPenalty J pBlk w (betaSlice B_cand)) Set.univ B_min := fun ω ↦
    exists_isMinOn_poisson_twoTwo hn x (fun i ↦ Y_nat i ω) (fun _ _ _ ↦ le_rfl) hlam_pos
  let BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ := fun ω ↦ (hex_min ω).choose
  have hmin : ∀ ω, IsMinOn (fun B_cand ↦
      reparamPoissonLoss J U x (fun i ↦ Y i ω) B_cand +
        lam * groupLassoPenalty J pBlk w (betaSlice B_cand)) Set.univ (BHat ω) := fun ω ↦
    (hex_min ω).choose_spec
  refine ⟨n, C, Λ, R, A, kappaPois, B, B', xi, p_rsc, Ω, inferInstance, P, hP_prob,
    x, Y, Y_nat, BHat, θStar, ?_⟩
  intro G m θDag' bDag SCard lam' literalBound
  have hm_eq : m = 1 := m_twoTwo
  have hG_eq : Fintype.card G = 3 := card_G_twoTwo
  have hlam'_eq : lam' = lam := by
    dsimp [lam', lam, u_n]
    rw [hm_eq, hG_eq, Nat.cast_one, mul_one, mul_div_assoc Λ, Real.sqrt_mul hΛ_pos.le,
      mul_div_assoc Λ, Real.sqrt_mul hΛ_pos.le]
    ring_nf
  have hSCard_eq : SCard = 1 :=
    card_groupSupport_smul_H_empty_twoTwo (neg_ne_zero.mpr hα₀_pos.ne')
  have hd_le : trueMaxOrder J pBlk bDag ≤ d := by
    change trueMaxOrder J₂ pBlk₁ (betaDag J₂ U₂ 1 ((-α₀) • H_empty_twoTwo)) ≤ d
    rw [trueMaxOrder_smul_H_empty_twoTwo (neg_ne_zero.mpr hα₀_pos.ne')]
    exact Nat.zero_le d
  have hx_sc : HasPredictorScaling (q := q) (d := d) pBlk w C x :=
    hasPredictorScaling_const_one fun _ _ _ ↦ by norm_num [w, C]
  have hpois_bd : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag' *ᵥ x i) k ≤ Λ :=
    fun i k ↦ by
      rw [poissonMean_apply]
      have hk : (θDag' *ᵥ x i) k = -(α₀ / 2) := by
        simp only [θDag', thetaDag_def, θStar, Matrix.one_mul, Matrix.mulVec, dotProduct,
          Matrix.smul_apply, smul_eq_mul, x, mul_one]
        let j₀ : Fin (∑ l, pBlk₁ l) := ⟨0, by decide⟩
        have hj_eq : (∑ j : Fin (∑ l, pBlk₁ l), -α₀ * H_empty_twoTwo k j) =
            -α₀ * H_empty_twoTwo k j₀ :=
          Finset.sum_eq_single j₀
            (fun b _ hb ↦ False.elim (hb (by revert b; decide)))
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
        rw [hj_eq, H_empty_twoTwo_apply]
        ring
      rw [hk]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans hΛ_ge1
  have hindep :
      iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y_nat ik.1 ω ik.2) P :=
    @ProbabilityTheory.iIndepFun_pi (Fin n × Fin (∏ l, J l)) _ (fun _ ↦ ℕ) _ μ_pois hμ_prob
      (fun _ ↦ ℕ) _ (fun _ (m : ℕ) ↦ m) fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y_nat i ω k)
      (poissonMeasure ⟨poissonMean (θDag' *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P :=
    fun i k ↦ (@MeasureTheory.measurePreserving_eval (Fin n × Fin (∏ l, J l))
      (fun _ ↦ ℕ) _ _ μ_pois hμ_prob (i, k)).hasLaw
  have hrsc_prob : 1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d pBlk w 1
      (poissonLoss x (fun i ↦ Y i ω)) (poissonLossGrad x (fun i ↦ Y i ω))
      θDag' R A C kappaPois} := by
    have hall : ∀ ω, SatisfiesRSC (n := n) J U d pBlk w 1
        (poissonLoss x (fun i ↦ Y i ω)) (poissonLossGrad x (fun i ↦ Y i ω))
        θDag' R A C kappaPois := fun ω ↦ by
      have hθ' : θDag' = (-α₀) • H_empty_twoTwo := by
        simp [θDag', thetaDag_def, θStar]
      change SatisfiesRSC (n := n) J₂ U₂ 1 pBlk₁ w 1
        (poissonLoss x (fun i ↦ Y i ω)) (poissonLossGrad x (fun i ↦ Y i ω))
        θDag' 1 A C (Real.exp (-2))
      rw [hθ']
      exact satisfiesRSC_poisson_nonneg_mean hn (fun _ _ _ ↦ zero_lt_one) zero_le_one
        hα₀_pos.le hα₀_le2 (fun i ↦ Y i ω)
    rw [show {ω | SatisfiesRSC (n := n) J U d pBlk w 1
        (poissonLoss x (fun i ↦ Y i ω)) (poissonLossGrad x (fun i ↦ Y i ω))
        θDag' R A C kappaPois} = Set.univ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hall ω, probReal_univ]
    linarith
  have hreg1_unsc : (xi - 1) * (Real.sqrt ((m : ℝ) / (n : ℝ)) +
      Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ))) ≤ 1 / 8 := by
    rw [hm_eq, hG_eq]
    dsimp [xi]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h21, one_mul, Nat.cast_one]
    exact hu_le_18
  have hreg1_sc : (xi - 1) * (Real.sqrt ((m : ℝ) / (n : ℝ)) +
      Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ))) ≤ (1 / 8 : ℝ) * Real.sqrt Λ := by
    have h1 : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt Λ := by
      rw [hsqrtΛ]; linarith
    exact hreg1_unsc.trans h1
  have hreg2_unsc : (m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ) ≤ 1 / 128 := by
    rw [hm_eq, hG_eq]; simpa using hsum3_128
  have hreg2_sc : (m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ) ≤
      (1 / 128 : ℝ) * Λ := by
    have h1 : (1 / 128 : ℝ) ≤ (1 / 128 : ℝ) * Λ := by linarith
    exact hreg2_unsc.trans h1
  have hlam_le_sqrt : lam' * Real.sqrt (SCard : ℝ) ≤ R * kappaPois / 6 := by
    rw [hlam'_eq, hSCard_eq, Nat.cast_one, Real.sqrt_one, mul_one]; exact hlam_le_kap
  have hcompat_sqrt : 96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) +
      (m : ℝ) / (n : ℝ))) 0 * (SCard : ℝ) ≤ kappaPois := by
    rw [hG_eq, hm_eq, hSCard_eq, Nat.cast_one, mul_one]
    simpa [A, C] using hcompat_bd
  have hexp_lt : Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) <
      1 / 2 := by
    have harg : -B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)) < -1 := by
      rw [hm_eq, hG_eq]; dsimp [B', xi]; norm_num; linarith
    have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    exact (Real.exp_lt_exp.mpr harg).trans hexp1
  have hprob_pos : 0 < 1 - (p_rsc +
      Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) := by
    have hpr : p_rsc = 0 := rfl
    rw [hpr, zero_add]
    exact sub_pos.mpr (hexp_lt.trans (by norm_num))
  have hfail_prob : P.real {ω |
      ‖stackedBasis J U d * BHat ω - θDag'‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
      ‖embedBeta (BHat ω) - bDag‖ ≤ M_err * literalBound} <
      1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) := by
    have _ : Nonempty G := nonempty_assocGroup Nat.one_pos
    have hreg1_m : (xi - 1) * (Real.sqrt (((1 : ℕ) : ℝ) / (n : ℝ)) +
        Real.sqrt (Real.log (Fintype.card ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ))) ≤
        (1 / 8 : ℝ) * Real.sqrt Λ := by
      have hG' : Fintype.card ({S // S ∈ assocSpace q d} × Fin t) = Fintype.card G := rfl
      have h1' : (((1 : ℕ) : ℝ) / (n : ℝ)) = ((m : ℝ) / (n : ℝ)) := by rw [hm_eq]
      rw [hG', h1']
      exact hreg1_sc
    have hreg2_m : ((1 : ℕ) : ℝ) / (n : ℝ) +
        Real.log (Fintype.card ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ) ≤
        (1 / 128 : ℝ) * Λ := by
      have hG' : Fintype.card ({S // S ∈ assocSpace q d} × Fin t) = Fintype.card G := rfl
      have h1' : (((1 : ℕ) : ℝ) / (n : ℝ)) = ((m : ℝ) / (n : ℝ)) := by rw [hm_eq]
      rw [hG', h1']
      exact hreg2_sc
    have hscore := probReal_poissonScore_matrix_dualNorm_le (q := q) (d := d) (t := t) (m := 1)
      (n := n) (J := J) (U := U) (pBlk := pBlk) (x := x) (θDag := θDag') (Y := Y_nat)
      (w := w) (C := C) (Λ := Λ) (B := B) (B' := B') (xi := xi)
      (fun g ↦ by rw [interactionParamCount_twoTwo]; simp [pBlk]) hn zero_lt_one hΛ_pos
      (fun _ _ _ ↦ zero_lt_one) le_rfl le_rfl (by norm_num)
      (fun S _ ↦ isOrthonormalCols_interactionBasis hU₂ S)
      (fun i S hS j ↦ hasPredictorScaling_iff.mp hx_sc i j S hS)
      hpois_bd hindep hlaw
      hreg1_m hreg2_m
    dsimp only at hscore
    let E_good : Set Ω := {ω | groupLassoDualNorm (G := G) (fun g ↦ w g.1.1 g.2)
      (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag' *ᵥ x i))
        (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2}
    have hE_good_prob : 1 - Real.exp (-B' * (xi - 1) ^ 2 *
        ((m : ℝ) + Real.log (Fintype.card G : ℝ))) ≤ P.real E_good := by
      have hlam_sc : xi * B * C * (Real.sqrt (Λ * ((1 : ℕ) : ℝ) / n) +
          Real.sqrt (Λ * Real.log (Fintype.card G : ℝ) / n)) = lam := by
        dsimp [lam, u_n, C]
        rw [hG_eq, Nat.cast_one, mul_one, mul_div_assoc Λ, Real.sqrt_mul hΛ_pos.le,
          mul_div_assoc Λ, Real.sqrt_mul hΛ_pos.le, mul_add]
        ring_nf
      rw [hm_eq]
      change 1 - Real.exp (-B' * (xi - 1) ^ 2 * (((1 : ℕ) : ℝ) + Real.log (Fintype.card G : ℝ))) ≤
        P.real E_good
      rwa [hlam_sc] at hscore
    have hsub : {ω | ‖stackedBasis J U d * BHat ω - θDag'‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
        ‖embedBeta (BHat ω) - bDag‖ ≤ M_err * literalBound} ⊆ E_goodᶜ := by
      intro ω ⟨_, hle⟩ hω_good
      have hscore_ω : groupLassoDualNorm (G := {S // S ∈ assocSpace 2 1} × Fin 1)
          (fun _ ↦ (1 : ℝ)) (scoreBlockMatrix J₂ U₂ pBlk₁ (fun _ _ ↦ 1)
            (fun i ↦ poissonMean (((-α₀) • H_empty_twoTwo) *ᵥ (fun _ ↦ 1))) (fun i ↦ Y i ω)) ≤
          lam / 2 := by
        have hθ' : θDag' = (-α₀) • H_empty_twoTwo := hθDag_eq
        change groupLassoDualNorm (G := G) (fun g ↦ w g.1.1 g.2)
          (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag' *ᵥ x i))
            (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2 at hω_good
        rwa [hθ'] at hω_good
      have hmin_ω : IsMinOn (fun B_cand ↦
          reparamPoissonLoss J₂ U₂ (fun _ _ ↦ 1) (fun i ↦ Y i ω) B_cand +
            lam * groupLassoPenalty J₂ pBlk₁ (fun _ _ ↦ 1)
              (betaSlice B_cand)) Set.univ (BHat ω) := hmin ω
      let S₀_d : {S // S ∈ assocSpace 2 1} := ⟨∅, mem_assocSpace.mpr (by simp)⟩
      let S₀_f : {S // S ∈ assocSpace 2 2} := ⟨∅, mem_assocSpace.mpr (by simp)⟩
      let c₀_f : Fin (interactionParamCount J S₀_f.1) :=
        ⟨0, (interactionParamCount_twoTwo ∅).symm ▸ zero_lt_one⟩
      let c0_p : Fin (∑ j, pBlk j) := ⟨0, by decide⟩
      have hb0 := bhat_empty_entry_of_isMinOn_poisson hn (fun i ↦ Y i ω)
        hα₀_pos.le hlam_pos le_rfl hscore_ω hmin_ω c0_p
      have hembed0 : embedBeta (BHat ω) ⟨S₀_f, c₀_f⟩ c0_p = 0 := by
        rw [embedBeta_apply, dite_eq_iff.mpr (Or.inl ⟨S₀_d.2, rfl⟩)]
        exact hb0
      have hbDag_val : bDag ⟨S₀_f, c₀_f⟩ c0_p = -α₀ := by
        change betaDag J₂ U₂ 1 ((-α₀) • H_empty_twoTwo) ⟨S₀_f, c₀_f⟩ c0_p = -α₀
        rw [betaDag_smul_H_empty_twoTwo_apply]
        split_ifs with h
        · rfl
        · exact False.elim (h rfl)
      have hnorm_ge : α₀ ≤ ‖embedBeta (BHat ω) - bDag‖ := by
        have hentry := abs_entry_le_frobenius_norm (embedBeta (BHat ω) - bDag) ⟨S₀_f, c₀_f⟩ c0_p
        rw [Matrix.sub_apply, hembed0, hbDag_val, zero_sub, neg_neg, abs_of_pos hα₀_pos] at hentry
        exact hentry
      have hlit_eq : literalBound = (288 / kappaPois) * u_n := by
        dsimp [literalBound, u_n]
        rw [hSCard_eq, hm_eq, hG_eq]; dsimp [xi, B, C]; norm_num
      have hα₀_eq : α₀ = 16 * L_sqrt * u_n := by
        dsimp [α₀]; rw [hlam_eq]; ring
      have hlt_α₀ : M_err * literalBound < α₀ := by
        rw [hlit_eq, hα₀_eq]
        have h1 : M_err * (288 / kappaPois) < 16 * L_sqrt := by
          calc M_err * (288 / kappaPois) = 16 * (18 * M_err / kappaPois) := by ring
            _ < 16 * L_sqrt := by dsimp [L_sqrt]; linarith
        calc M_err * ((288 / kappaPois) * u_n)
            = (M_err * (288 / kappaPois)) * u_n := by ring
          _ < (16 * L_sqrt) * u_n := mul_lt_mul_of_pos_right h1 hu_pos
          _ = 16 * L_sqrt * u_n := by ring
      linarith
    have hE_meas : NullMeasurableSet E_good P := by
      have hY_meas : ∀ i k, AEMeasurable (fun ω ↦ (Y_nat i ω k : ℝ)) P := fun i k ↦
        measurable_from_nat.comp_aemeasurable (hlaw i k).aemeasurable
      have hae : ∀ g : G, AEMeasurable (fun ω ↦ ‖poissonScoreVec J U pBlk x θDag' Y_nat ω g‖) P :=
        fun g ↦ by
          rw [show (fun ω ↦ ‖poissonScoreVec J U pBlk x θDag' Y_nat ω g‖) =
              fun ω ↦ Real.sqrt (∑ idx, (poissonScoreVec J U pBlk x θDag' Y_nat ω g idx) ^ 2) from
            funext fun ω ↦ by
              rw [EuclideanSpace.norm_eq]; congr 1
              exact Finset.sum_congr rfl fun idx _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
          refine continuous_sqrt.measurable.comp_aemeasurable
            (Finset.aemeasurable_fun_sum Finset.univ fun idx _ ↦ AEMeasurable.pow_const ?_ 2)
          have hexpr : (fun ω ↦ poissonScoreVec J U pBlk x θDag' Y_nat ω g idx) =
              fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin (∏ l, J l),
                (interactionBasis J U g.1.1) k (finProdFinEquiv.symm idx).1 *
                  (poissonMean (θDag' *ᵥ x i) k - (Y_nat i ω k : ℝ))) *
                predSubvec pBlk (x i) g.2 (finProdFinEquiv.symm idx).2 := funext fun ω ↦ by
            simp only [poissonScoreVec_apply, scoreBlockMatrix_apply, Matrix.mulVec,
              Matrix.transpose_apply, dotProduct, Pi.sub_apply]
          rw [hexpr]
          refine .const_mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_) _
          exact (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
            .const_mul (.const_sub (hY_meas i k) _) _).mul_const _
      have hE_eq : E_good = (⋃ g : G, {ω | (lam / 2) * w g.1.1 g.2 <
          ‖poissonScoreVec J U pBlk x θDag' Y_nat ω g‖})ᶜ := by
        ext ω; simp only [E_good, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
          not_lt]
        rw [show (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag' *ᵥ x i))
            (fun i k ↦ (Y_nat i ω k : ℝ))) =
            fun g ↦ scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag' *ᵥ x i))
              (fun i k ↦ (Y_nat i ω k : ℝ)) g from rfl,
          groupLassoDualNorm_scoreBlock_eq,
          groupLassoDualNorm_le_iff (fun g ↦ by norm_num [w])]
        refine forall_congr' fun g ↦ ?_
        rw [poissonScoreVec_def]
      rw [hE_eq]
      exact (NullMeasurableSet.iUnion fun g ↦
        (hae g).nullMeasurable measurableSet_Ioi).compl
    have hcompl_le : P.real E_goodᶜ ≤
        Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) := by
      rw [probReal_compl_eq_one_sub₀ hE_meas]; linarith
    have hlt_exp : Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) <
        1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 *
          ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) := by
      have hpr : p_rsc = 0 := rfl
      rw [hpr, zero_add, lt_sub_iff_add_lt]
      exact (add_lt_add hexp_lt hexp_lt).trans_eq (by norm_num)
    exact (measureReal_mono hsub (measure_ne_top P _)).trans_lt (hcompl_le.trans_lt hlt_exp)
  exact ⟨hU₂, hn, fun j ↦ by fin_cases j; decide, zero_lt_one, hΛ_pos, zero_lt_one, hkappa_pos,
    le_rfl, le_rfl, by norm_num, hY_cast, hx_sc, hpois_bd, hindep, hlaw, hrsc_prob,
    fun ω ↦ hlam'_eq ▸ hmin ω, hd_le, hreg1_unsc, hreg1_sc, hreg2_unsc, hreg2_sc,
    hlam_le_sqrt, hcompat_sqrt, hSCard_eq, hprob_pos, hfail_prob⟩

end PoissonUnscaledCounterexample

end Papers.arxiv_2410_04356
