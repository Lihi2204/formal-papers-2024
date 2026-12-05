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
# Joint Non-Vacuity Witness for Theorem 2 (`thm:main_1`) and Corollary 1

This module constructs a concrete joint non-vacuity witness `thm_main_1_nonvacuity` on a genuine
`2 × 2` categorical response model (`J = ![2, 2]`, Helmert contrast basis, `pBlk = ![1]`,
`θStar ≠ 0`, `SCard = 1`) simultaneously satisfying every single hypothesis and conclusion of
`thm_main_1_poisson`, `thm_main_1_multinomial`, and `corol_1_global`.
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory Optimization ProbabilityTheory Real
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. `2 × 2` Model Helpers, RSC, and Minimizer Existence -/

section NonVacuityHelpers

private abbrev J₂ : Fin 2 → ℕ := ![2, 2]

private noncomputable abbrev U₂ : (k : Fin 2) → Matrix (Fin (J₂ k)) (Fin (J₂ k - 1)) ℝ :=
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

private def zeroFinIPC (S : Finset (Fin 2)) : Fin (interactionParamCount J₂ S) :=
  ⟨0, Eq.mpr (congrArg (0 < ·) (interactionParamCount_twoTwo S)) Nat.zero_lt_one⟩

private lemma finIPC_eq_zero (S : Finset (Fin 2)) (c : Fin (interactionParamCount J₂ S)) :
    c = zeroFinIPC S :=
  Fin.ext (Nat.lt_one_iff.mp (Eq.mp (congrArg (c.1 < ·) (interactionParamCount_twoTwo S)) c.isLt))

private lemma sum_finIPC {M : Type*} [AddCommMonoid M] (S : Finset (Fin 2))
    (f : Fin (interactionParamCount J₂ S) → M) : (∑ c, f c) = f (zeroFinIPC S) :=
  Finset.sum_eq_single (zeroFinIPC S) (fun c _ hc ↦ False.elim (hc (finIPC_eq_zero S c)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))

private noncomputable def H0_twoTwo : Matrix (Fin (∏ k, J₂ k)) (Fin (∑ j, pBlk₁ j)) ℝ :=
  interactionBasis J₂ U₂ {0} *
    Matrix.of fun (_ : Fin (interactionParamCount J₂ {0})) (_ : Fin (∑ j, pBlk₁ j)) ↦ (1 : ℝ)

private lemma identifiabilityProj_mul_H0_twoTwo :
    identifiabilityProj (∏ k, J₂ k) * H0_twoTwo = H0_twoTwo := by
  rw [H0_twoTwo, ← Matrix.mul_assoc]
  exact congrArg (· * _) (identifiabilityProj_mul_interactionBasis_of_ne_empty
    (J := J₂) (U := U₂) hU₂ (by decide))

private lemma norm_H0_twoTwo : ‖H0_twoTwo‖ = 1 := by
  rw [H0_twoTwo, frobenius_norm_mul_left_eq_of_isOrthonormalCols
    (isOrthonormalCols_interactionBasis hU₂ _)]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    sum_finIPC {0}, sum_fin_pBlk₁]
  simp

private lemma H0_twoTwo_colMajor (i : (k : Fin 2) → Fin (J₂ k)) (j : Fin (∑ l, pBlk₁ l)) :
    H0_twoTwo (Matrix.colMajorEquiv J₂ i) j = if (i 0).1 = 0 then 1 / 2 else -(1 / 2) := by
  rw [H0_twoTwo, Matrix.mul_apply, sum_finIPC {0}, Matrix.of_apply, mul_one, interactionBasis_apply]
  have hprod : (∏ k, if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1) = 1 := by simp [J₂]
  have hf : finCongr (interactionParamCount_def J₂ {0}) (zeroFinIPC {0}) =
      Matrix.colMajorEquiv (fun k ↦ if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1)
        (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩) := Fin.ext (by
    have h1 := lt_of_lt_of_eq (finCongr (interactionParamCount_def J₂ {0})
      (zeroFinIPC {0})).isLt hprod
    have h2 := lt_of_lt_of_eq (Matrix.colMajorEquiv
      (fun k ↦ if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1)
      (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩)).isLt hprod; omega)
  rw [hf, colMajorKron_colMajorEquiv, Fin.prod_univ_two]
  simp only [interactionFactor_def, Finset.mem_singleton, ↓reduceDIte]
  rw [dite_eq_right (by decide : (1 : Fin 2) ≠ 0), Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply]
  have hc0 : ∀ {h : J₂ 0 - 1 = if (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) then J₂ 0 - 1 else 1}
      (x : Fin (if (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) then J₂ 0 - 1 else 1)),
      (finCongr h).symm x = ⟨0, by simp [J₂]⟩ := fun x ↦ Fin.ext (by
    have hlt : x.1 < 1 := by simpa [J₂] using x.isLt
    change x.1 = 0; omega)
  have hU2_0 : U₂ 0 ⟨0, by simp [J₂]⟩ ⟨0, by simp [J₂]⟩ = (√2)⁻¹ := by
    change helmertContrast 2 0 0 = (√2)⁻¹; rw [helmertContrast_two]; simp
  have hU2_1 : U₂ 0 ⟨1, by simp [J₂]⟩ ⟨0, by simp [J₂]⟩ = -(√2)⁻¹ := by
    change helmertContrast 2 1 0 = -(√2)⁻¹; rw [helmertContrast_two]; simp [neg_div]
  have hi0 : i 0 = ⟨0, by simp [J₂]⟩ ∨ i 0 = ⟨1, by simp [J₂]⟩ := by
    have hlt : (i 0).1 < 2 := by simpa [J₂] using (i 0).isLt
    rcases (by omega : (i 0).1 = 0 ∨ (i 0).1 = 1) with h | h <;> [left; right] <;> exact Fin.ext h
  have h2inv : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rcases hi0 with h0 | h0 <;> rw [h0, hc0]
  · rw [hU2_0, show (J₂ 1 : ℝ) = 2 by simp [J₂]]
    simp only [↓reduceIte, one_div, h2inv]
  · rw [hU2_1, show (J₂ 1 : ℝ) = 2 by simp [J₂]]
    simp only [one_ne_zero, ↓reduceIte, one_div, neg_mul, h2inv]

private lemma H0_twoTwo_cases (r : Fin (∏ k, J₂ k)) (j : Fin (∑ l, pBlk₁ l)) :
    H0_twoTwo r j = 1 / 2 ∨ H0_twoTwo r j = -(1 / 2) := by
  obtain ⟨i, rfl⟩ := (Matrix.colMajorEquiv J₂).surjective r
  rw [H0_twoTwo_colMajor]; split_ifs <;> simp

private lemma interactionBasis_transpose_mul_H0_twoTwo (S : Finset (Fin 2))
    (c : Fin (interactionParamCount J₂ S)) (j : Fin (∑ l, pBlk₁ l)) :
    ((interactionBasis J₂ U₂ S)ᵀ * H0_twoTwo) c j = if S = {0} then 1 else 0 := by
  rw [H0_twoTwo, ← Matrix.mul_assoc]
  by_cases hS : S = {0}
  · subst hS
    rw [Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_interactionBasis hU₂ {0}),
      Matrix.one_mul]
    simp
  · rw [interactionBasis_transpose_mul_eq_zero hU₂ hS, Matrix.zero_mul]; simp [hS]

private lemma thetaDag_smul_H0_twoTwo
    {P_V : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J₂ k)) (α : ℝ) :
    thetaDag P_V (α • H0_twoTwo) = α • H0_twoTwo := by
  rw [thetaDag_def, Matrix.mul_smul]
  rcases hPV with rfl | rfl
  · rw [Matrix.one_mul]
  · rw [identifiabilityProj_mul_H0_twoTwo]

private lemma betaDag_smul_H0_twoTwo_apply
    {P_V : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J₂ k)) (α : ℝ)
    (sc : Σ S : {S // S ∈ assocSpace 2 2}, Fin (interactionParamCount J₂ S.1))
    (j : Fin (∑ l, pBlk₁ l)) :
    betaDag J₂ U₂ P_V (α • H0_twoTwo) sc j = if sc.1.1 = {0} then α else 0 := by
  rw [← betaSlice_apply (betaDag J₂ U₂ P_V (α • H0_twoTwo)) sc.1 sc.2 j,
    betaDag_def, thetaDag_smul_H0_twoTwo hPV, betaSlice_transpose_stackedBasis_mul,
    Matrix.mul_smul, Matrix.smul_apply, interactionBasis_transpose_mul_H0_twoTwo]
  split_ifs <;> simp

private lemma groupSupport_smul_H0_twoTwo
    {P_V : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J₂ k)) {α : ℝ} (hα : α ≠ 0) :
    let S₀ : {S // S ∈ assocSpace 2 2} := ⟨{0}, mem_assocSpace.mpr (by decide)⟩
    groupSupport J₂ pBlk₁ (betaDag J₂ U₂ P_V (α • H0_twoTwo)) = {(S₀, (0 : Fin 1))} := by
  intro S₀; ext ⟨S, j⟩
  simp only [mem_groupSupport, Finset.mem_singleton, Prod.mk.injEq]
  have hj : j = 0 := Fin.ext (by omega)
  subst hj; simp only [and_true]; constructor
  · intro hne; by_contra hS
    have hS1 : S.1 ≠ {0} := fun h ↦ hS (Subtype.ext h)
    apply hne; ext c k
    rw [colBlock_apply, betaSlice_apply, betaDag_smul_H0_twoTwo_apply hPV]; simp [hS1]
  · rintro rfl h0
    have h1 := congrArg (fun M ↦ M (zeroFinIPC {0}) ⟨0, by decide⟩) h0
    rw [colBlock_apply, betaSlice_apply, betaDag_smul_H0_twoTwo_apply hPV] at h1
    simp only [S₀, ↓reduceIte] at h1; exact hα h1

private lemma hasPredictorScaling_const_one {n : ℕ} {w : Finset (Fin 2) → Fin 1 → ℝ}
    {C : ℝ} (hwC : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 1 ≤ w S j * C) :
    HasPredictorScaling (q := 2) (d := 1) pBlk₁ w C
      (fun (_ : Fin n) (_ : Fin (∑ j, pBlk₁ j)) ↦ 1) :=
  hasPredictorScaling_iff.mpr fun _ j S hS ↦ by
    have hj : j = 0 := Fin.ext (by omega); subst hj
    have hnorm : ‖WithLp.toLp 2 (predSubvec pBlk₁ (fun _ ↦ (1 : ℝ)) 0)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : (∑ c : Fin (pBlk₁ 0),
          ‖predSubvec pBlk₁ (fun _ : Fin (∑ j, pBlk₁ j) ↦ (1 : ℝ)) 0 c‖ ^ 2) =
          ‖predSubvec pBlk₁ (fun _ : Fin (∑ j, pBlk₁ j) ↦ (1 : ℝ)) 0 ⟨0, by decide⟩‖ ^ 2 :=
        Finset.sum_eq_single ⟨0, by decide⟩
          (fun b _ hb ↦ False.elim (hb (Fin.ext (by
            have h1 : pBlk₁ 0 = 1 := by decide
            have hb1 := b.isLt; omega))))
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      rw [hsum, predSubvec_apply]; norm_num
    exact hnorm.le.trans (hwC S hS 0)

private lemma satisfiesRSC_poisson_const_one {n : ℕ} (hn : 0 < n)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (_hw : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 0 < w S j)
    {A C α : ℝ} (hA : 0 ≤ A) (hα : |α| ≤ 1) (y : Fin n → Fin (∏ k, J₂ k) → ℝ) :
    let x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ := fun _ _ ↦ 1
    SatisfiesRSC (n := n) J₂ U₂ 1 pBlk₁ w 1 (poissonLoss x y) (poissonLossGrad x y)
      (α • H0_twoTwo) 1 A C (Real.exp (-3 / 2)) := by
  intro x; rw [satisfiesRSC_iff]; intro G_card m Δθ _ hR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _ : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
  have hlog_nn : 0 ≤ Real.log (G_card : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  let P_id : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ := 1
  have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
      {Δθ' | P_id * Δθ = P_id * Δθ'}) :=
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
  have hpen_nn : 0 ≤ A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
      sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
        {Δθ' | P_id * Δθ = P_id * Δθ'}) := by
    positivity
  have hnorm_vec : ∀ i : Fin n, ‖WithLp.toLp 2 (Δθ *ᵥ x i)‖ = ‖Δθ‖ := fun i ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, sum_fin_pBlk₁, x, mul_one]
    simp_rw [sq]
  have hbreg : (Real.exp (-3 / 2) / 2) *
      ‖(1 : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ) * Δθ‖ ^ 2 ≤
      bregmanRem (poissonLoss x y) (poissonLossGrad x y) (α • H0_twoTwo) Δθ := by
    rw [bregmanRem_poissonLoss, Matrix.one_mul]
    have hunit : ∀ i : Fin n, (Real.exp (-3 / 2) / 2) * ‖Δθ‖ ^ 2 ≤
        ∑ k : Fin (∏ l, J₂ l), Real.exp (((α • H0_twoTwo) *ᵥ x i) k) *
          (Real.exp ((Δθ *ᵥ x i) k) - 1 - (Δθ *ᵥ x i) k) := fun i ↦ by
      have hη : ∀ k : Fin (∏ l, J₂ l), -(1 / 2 : ℝ) ≤ ((α • H0_twoTwo) *ᵥ x i) k := fun k ↦ by
        have hk : ((α • H0_twoTwo) *ᵥ x i) k = α * H0_twoTwo k ⟨0, by decide⟩ := by
          simp [x, Matrix.mulVec, dotProduct, sum_fin_pBlk₁]
        have habs : |α * H0_twoTwo k ⟨0, by decide⟩| ≤ 1 / 2 := by
          rw [abs_mul]
          rcases H0_twoTwo_cases k ⟨0, by decide⟩ with h | h <;> rw [h] <;> norm_num <;> linarith
        exact (abs_le.mp (hk ▸ habs)).1
      have hlow := bregmanUnitPois_ge_of_bdd (M := 1 / 2) (T := 1) zero_le_one hη
        ((hnorm_vec i).trans_le hR)
      rw [hnorm_vec i, show (-(1 / 2 : ℝ) - 1) = -3 / 2 by ring] at hlow
      exact hlow
    calc (Real.exp (-3 / 2) / 2) * ‖Δθ‖ ^ 2
        = (n : ℝ)⁻¹ * ∑ _ : Fin n, (Real.exp (-3 / 2) / 2) * ‖Δθ‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
            Real.exp (((α • H0_twoTwo) *ᵥ x i) k) *
              (Real.exp ((Δθ *ᵥ x i) k) - 1 - (Δθ *ᵥ x i) k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hunit i)
            (inv_nonneg.mpr hn_pos.le)
  linarith

private lemma satisfiesRSC_multinomial_const_one {n : ℕ} (hn : 0 < n)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (_hw : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 0 < w S j)
    {A C α : ℝ} (hA : 0 ≤ A) (hα : |α| ≤ 1) {y : Fin n → Fin (∏ k, J₂ k) → ℝ}
    (hy : ∀ i : Fin n, (∑ k : Fin (∏ l, J₂ l), y i k) = 1) :
    let x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ := fun _ _ ↦ 1
    SatisfiesRSC (n := n) J₂ U₂ 1 pBlk₁ w (identifiabilityProj (∏ k, J₂ k))
      (multinomialLoss x y) (multinomialLossGrad x y)
      (α • H0_twoTwo) 1 A C ((1 / 4 : ℝ) * Real.exp (-3)) := by
  intro x; rw [satisfiesRSC_iff]; intro G_card m Δθ _ hR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _ : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
  have hlog_nn : 0 ≤ Real.log (G_card : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
      {Δθ' | identifiabilityProj (∏ k, J₂ k) * Δθ = identifiabilityProj (∏ k, J₂ k) * Δθ'}) :=
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
  have hpen_nn : 0 ≤ A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
      sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
        {Δθ' | identifiabilityProj (∏ k, J₂ k) * Δθ = identifiabilityProj (∏ k, J₂ k) * Δθ'}) := by
    positivity
  have hnorm_proj : ∀ i : Fin n,
      ‖WithLp.toLp 2 (identifiabilityProj (∏ k, J₂ k) *ᵥ (Δθ *ᵥ x i))‖ =
        ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ := fun i ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mulVec_mulVec]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, sum_fin_pBlk₁, x, mul_one]
    simp_rw [sq]
  have hbreg : (((1 / 4 : ℝ) * Real.exp (-3)) / 2) *
      ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ ^ 2 ≤
      bregmanRem (multinomialLoss x y) (multinomialLossGrad x y) (α • H0_twoTwo) Δθ := by
    rw [bregmanRem_multinomialLoss]
    have hunit : ∀ i : Fin n,
        (((1 / 4 : ℝ) * Real.exp (-3)) / 2) * ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ ^ 2 ≤
        Real.log (∑ k : Fin (∏ l, J₂ l), Real.exp (((α • H0_twoTwo + Δθ) *ᵥ x i) k)) -
          Real.log (∑ k : Fin (∏ l, J₂ l), Real.exp (((α • H0_twoTwo) *ᵥ x i) k)) -
          softmaxProb ((α • H0_twoTwo) *ᵥ x i) ⬝ᵥ (Δθ *ᵥ x i) := fun i ↦ by
      have hη : ∀ k : Fin (∏ l, J₂ l), |((α • H0_twoTwo) *ᵥ x i) k| ≤ 1 / 2 := fun k ↦ by
        have hk : ((α • H0_twoTwo) *ᵥ x i) k = α * H0_twoTwo k ⟨0, by decide⟩ := by
          simp [x, Matrix.mulVec, dotProduct, sum_fin_pBlk₁]
        rw [hk, abs_mul]
        rcases H0_twoTwo_cases k ⟨0, by decide⟩ with h | h <;> rw [h] <;> norm_num <;> linarith
      have hδ : ‖WithLp.toLp 2 (identifiabilityProj (∏ k, J₂ k) *ᵥ (Δθ *ᵥ x i))‖ ≤ 1 :=
        (hnorm_proj i).trans_le ((norm_proj_mul_le hU₂ (Or.inr rfl) Δθ).trans hR)
      have hlow := bregmanUnitMult_ge_of_bdd (by decide : 0 < ∏ k, J₂ k) hη hδ
      rw [hnorm_proj i] at hlow
      have hconst : (1 / (2 * ((∏ k, J₂ k : ℕ) : ℝ))) * Real.exp (-2 * (1 / 2 : ℝ) - 2 * 1) =
          ((1 / 4 : ℝ) * Real.exp (-3)) / 2 := by
        rw [show (∏ k, J₂ k : ℕ) = 4 by decide]; norm_num; ring
      simpa only [Matrix.add_mulVec, Pi.add_apply, hconst] using hlow
    calc (((1 / 4 : ℝ) * Real.exp (-3)) / 2) * ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ ^ 2
        = (n : ℝ)⁻¹ * ∑ _ : Fin n,
            (((1 / 4 : ℝ) * Real.exp (-3)) / 2) *
              ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin (∏ l, J₂ l), y i k) *
            (Real.log (∑ k : Fin (∏ l, J₂ l), Real.exp (((α • H0_twoTwo + Δθ) *ᵥ x i) k)) -
              Real.log (∑ k : Fin (∏ l, J₂ l), Real.exp (((α • H0_twoTwo) *ᵥ x i) k)) -
              softmaxProb ((α • H0_twoTwo) *ᵥ x i) ⬝ᵥ (Δθ *ᵥ x i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hn_pos.le)
          rw [hy i, one_mul]; exact hunit i
  linarith

private noncomputable def matToEuclid {R C : Type*} [Fintype R] [Fintype C] :
    Matrix R C ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (R × C))) :=
  let e := Fintype.equivFin (R × C)
  { toFun := fun A ↦ WithLp.toLp 2 fun k ↦ A (e.symm k).1 (e.symm k).2
    invFun := fun v ↦ Matrix.of fun r c ↦ v (e (r, c))
    left_inv := fun A ↦ by ext r c; simp
    right_inv := fun v ↦ by ext k; simp
    map_add' := fun A B ↦ by ext k; simp
    map_smul' := fun c A ↦ by ext k; simp
    norm_map' := fun A ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, ← e.sum_comp, Fintype.sum_prod_type]
      simp [sq] }

@[simp] private lemma matToEuclid_symm_apply {R C : Type*} [Fintype R] [Fintype C]
    (v : EuclideanSpace ℝ (Fin (Fintype.card (R × C)))) (r : R) (c : C) :
    (matToEuclid (R := R) (C := C)).symm v r c = v (Fintype.equivFin (R × C) (r, c)) := rfl

private lemma exists_isMinOn_euclid {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : Continuous g) {a b : ℝ} (ha : 0 < a) (hcoerc : ∀ v, a * ‖v‖ - b ≤ g v) :
    ∃ v_min, IsMinOn g Set.univ v_min := by
  let rad : ℝ := (g 0 + b) / a + 1
  have h0_le : 0 ≤ g 0 + b := by have := hcoerc 0; simp at this; linarith
  have hrad_pos : 0 < rad := by positivity
  have h0_mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.closedBall 0 rad :=
    Metric.mem_closedBall_self hrad_pos.le
  obtain ⟨v_min, _, hv_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) rad).exists_isMinOn ⟨0, h0_mem⟩
      hg.continuousOn
  refine ⟨v_min, fun v _ ↦ ?_⟩
  by_cases hv : v ∈ Metric.closedBall 0 rad
  · exact hv_min hv
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    have h1 : g v_min ≤ g 0 := hv_min h0_mem
    have h2 := hcoerc v
    have h3 : g 0 + b < a * ‖v‖ := by rw [← div_lt_iff₀' ha]; linarith
    exact le_of_lt ((h1.trans_lt (by linarith [h3])).trans_le h2)

private lemma norm_le_groupLassoPenalty {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S ∈ assocSpace q d, ∀ j, 1 ≤ w S j)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    ‖B‖ ≤ groupLassoPenalty J pBlk w (betaSlice B) := by
  let a : {S // S ∈ assocSpace q d} × Fin t → ℝ :=
    fun g ↦ ‖colBlock pBlk (betaSlice B g.1) g.2‖
  have ha_nn : ∀ g, 0 ≤ a g := fun _ ↦ norm_nonneg _
  have hsq : ‖B‖ ^ 2 ≤ (∑ g, a g) ^ 2 := by
    rw [← stackBeta_betaSlice B, frobenius_norm_sq_stackBeta]
    simp_rw [frobenius_norm_sq_eq_sum_colBlock pBlk]
    rw [(Fintype.sum_prod_type (fun g ↦ a g ^ 2)).symm]
    have hterm : ∀ g, a g ^ 2 ≤ a g * ∑ g', a g' := fun g ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun g' _ ↦ ha_nn g')
        (Finset.mem_univ g)) (ha_nn g)
    exact (Finset.sum_le_sum fun g _ ↦ hterm g).trans_eq (by rw [← Finset.sum_mul, sq])
  refine ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun g _ ↦ ha_nn g)).mp hsq).trans ?_
  rw [Fintype.sum_prod_type, groupLassoPenalty_apply]
  exact Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun j _ ↦
    le_mul_of_one_le_left (norm_nonneg _) (hw S.1 S.2 j)

private lemma continuous_linear_eta {n : ℕ} (x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ)
    (i : Fin n) (k : Fin (∏ l, J₂ l)) :
    let R := Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)
    let C := Fin (∑ j, pBlk₁ j)
    Continuous fun v : EuclideanSpace ℝ (Fin (Fintype.card (R × C))) ↦
      ((stackedBasis J₂ U₂ 1 * (matToEuclid (R := R) (C := C)).symm v) *ᵥ x i) k := by
  intro R C
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, matToEuclid_symm_apply]
  refine continuous_multiset_sum Finset.univ.val fun j _ ↦
    (continuous_multiset_sum Finset.univ.val fun sc _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ)
        (Fintype.equivFin (R × C) (sc, j)))).mul continuous_const

private lemma continuous_groupLassoPenalty {w : Finset (Fin 2) → Fin 1 → ℝ} :
    let R := Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)
    let C := Fin (∑ j, pBlk₁ j)
    Continuous fun v : EuclideanSpace ℝ (Fin (Fintype.card (R × C))) ↦
      groupLassoPenalty J₂ pBlk₁ w
        (betaSlice ((matToEuclid (R := R) (C := C)).symm v)) := by
  intro R C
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
  simp only [colBlock_apply, betaSlice_apply, matToEuclid_symm_apply]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) _).pow 2

private lemma exists_isMinOn_multinomial {n : ℕ} (_hn : 0 < n)
    (x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ) {y : Fin n → Fin (∏ k, J₂ k) → ℝ}
    (hy_nn : ∀ i k, 0 ≤ y i k) (hy_sum : ∀ i, (∑ k, y i k) = 1)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (hw : ∀ S ∈ assocSpace 2 1, ∀ j, 1 ≤ w S j)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ B_min : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
        (Fin (∑ j, pBlk₁ j)) ℝ,
      IsMinOn (fun B ↦ reparamMultinomialLoss J₂ U₂ x y B +
        lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice B)) Set.univ B_min := by
  let R := Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)
  let C := Fin (∑ j, pBlk₁ j)
  let φ := matToEuclid (R := R) (C := C)
  let g : EuclideanSpace ℝ (Fin (Fintype.card (R × C))) → ℝ := fun v ↦
    reparamMultinomialLoss J₂ U₂ x y (φ.symm v) +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice (φ.symm v))
  have hg_cont : Continuous g := by
    refine Continuous.add ?_ (continuous_const.mul continuous_groupLassoPenalty)
    simp only [reparamMultinomialLoss_apply, multinomialLoss_apply, multinomialUnitLoss_apply]
    refine continuous_const.mul (continuous_multiset_sum Finset.univ.val fun i _ ↦ Continuous.add
      (continuous_multiset_sum Finset.univ.val fun k _ ↦
        continuous_const.mul (continuous_linear_eta x i k)).neg
      (continuous_const.mul (Continuous.log (continuous_multiset_sum Finset.univ.val fun k _ ↦
        Real.continuous_exp.comp (continuous_linear_eta x i k))
        fun v ↦ (Finset.sum_pos (fun k _ ↦ Real.exp_pos _)
          ⟨⟨0, by decide⟩, Finset.mem_univ _⟩).ne')))
  have hcoerc : ∀ v, lam * ‖v‖ - 0 ≤ g v := fun v ↦ by
    rw [sub_zero, ← φ.symm.norm_map v]
    have hloss_nn : 0 ≤ reparamMultinomialLoss J₂ U₂ x y (φ.symm v) := by
      rw [reparamMultinomialLoss_apply, multinomialLoss_apply]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
      have hlog_le : ∀ k : Fin (∏ l, J₂ l), ((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) k ≤
          Real.log (∑ j, Real.exp (((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) j)) := fun k ↦ by
        rw [← Real.log_exp (((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) k)]
        exact Real.log_le_log (Real.exp_pos _)
          (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k))
      have hsum_le : y i ⬝ᵥ ((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) ≤
          (∑ k, y i k) *
            Real.log (∑ j, Real.exp (((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) j)) := by
        rw [dotProduct, Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlog_le k) (hy_nn i k)
      rw [hy_sum i, one_mul] at hsum_le
      rw [multinomialUnitLoss_apply, hy_sum i, one_mul]; linarith
    have hpen_ge := mul_le_mul_of_nonneg_left
      (norm_le_groupLassoPenalty (d := 1) (J := J₂) (pBlk := pBlk₁) hw (φ.symm v)) hlam.le
    dsimp only [g]; linarith
  obtain ⟨v_min, hv_min⟩ := exists_isMinOn_euclid hg_cont hlam hcoerc
  exact ⟨φ.symm v_min, fun B _ ↦ by
    have h1 : g v_min ≤ g (φ B) := hv_min (Set.mem_univ (φ B))
    dsimp only [g] at h1; rwa [φ.symm_apply_apply] at h1⟩

private lemma exists_isMinOn_poisson {n : ℕ} (_hn : 0 < n)
    (x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ) (y_nat : Fin n → Fin (∏ k, J₂ k) → ℕ)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (hw : ∀ S ∈ assocSpace 2 1, ∀ j, 1 ≤ w S j)
    {lam : ℝ} (hlam : 0 < lam) :
    let y : Fin n → Fin (∏ k, J₂ k) → ℝ := fun i k ↦ (y_nat i k : ℝ)
    ∃ B_min : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
        (Fin (∑ j, pBlk₁ j)) ℝ,
      IsMinOn (fun B ↦ reparamPoissonLoss J₂ U₂ x y B +
        lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice B)) Set.univ B_min := by
  intro y
  let R := Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)
  let C := Fin (∑ j, pBlk₁ j)
  let φ := matToEuclid (R := R) (C := C)
  let g : EuclideanSpace ℝ (Fin (Fintype.card (R × C))) → ℝ := fun v ↦
    reparamPoissonLoss J₂ U₂ x y (φ.symm v) +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice (φ.symm v))
  have hg_cont : Continuous g := by
    refine Continuous.add ?_ (continuous_const.mul continuous_groupLassoPenalty)
    simp only [reparamPoissonLoss_apply, poissonLoss_apply, poissonUnitLoss_apply, dotProduct]
    refine continuous_const.mul (continuous_multiset_sum Finset.univ.val fun i _ ↦ Continuous.add
      (continuous_multiset_sum Finset.univ.val fun k _ ↦
        continuous_const.mul (continuous_linear_eta x i k)).neg
      (continuous_multiset_sum Finset.univ.val fun k _ ↦
        Real.continuous_exp.comp (continuous_linear_eta x i k)))
  let C_y : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
    (y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)
  have hcoerc : ∀ v, lam * ‖v‖ - C_y ≤ g v := fun v ↦ by
    rw [← φ.symm.norm_map v]
    have hloss_ge : -C_y ≤ reparamPoissonLoss J₂ U₂ x y (φ.symm v) := by
      rw [reparamPoissonLoss_apply, poissonLoss_apply]
      have hunit : ∀ i : Fin n,
          -(∑ k : Fin (∏ l, J₂ l), (y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)) ≤
          poissonUnitLoss ((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) (y i) := fun i ↦ by
        rw [poissonUnitLoss_apply, dotProduct]
        simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        let η : ℝ := ((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) k
        change -((y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)) ≤ -(y i k * η) + Real.exp η
        rcases Nat.eq_zero_or_pos (y_nat i k) with hk0 | hkpos
        · simp [y, hk0, (Real.exp_pos η).le]
        · have hr : (0 : ℝ) < (y_nat i k : ℝ) := Nat.cast_pos.mpr hkpos
          have hexp := Real.add_one_le_exp (η - Real.log (y_nat i k : ℝ))
          rw [Real.exp_sub, Real.exp_log hr, le_div_iff₀ hr] at hexp
          have hmul : (y_nat i k : ℝ) * Real.log (y_nat i k : ℝ) ≤
              (y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hr (by linarith)) hr.le
          have hy_eq : y i k = (y_nat i k : ℝ) := rfl
          rw [hy_eq]; linarith
      calc -C_y = (n : ℝ)⁻¹ * ∑ i : Fin n,
              -(∑ k : Fin (∏ l, J₂ l), (y_nat i k : ℝ) * Real.log ((y_nat i k : ℝ) + 1)) := by
            dsimp [C_y]; rw [← mul_neg, ← Finset.sum_neg_distrib]
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              poissonUnitLoss ((stackedBasis J₂ U₂ 1 * φ.symm v) *ᵥ x i) (y i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hunit i)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hpen_ge := mul_le_mul_of_nonneg_left
      (norm_le_groupLassoPenalty (d := 1) (J := J₂) (pBlk := pBlk₁) hw (φ.symm v)) hlam.le
    dsimp only [g]; linarith
  obtain ⟨v_min, hv_min⟩ := exists_isMinOn_euclid hg_cont hlam hcoerc
  exact ⟨φ.symm v_min, fun B _ ↦ by
    have h1 : g v_min ≤ g (φ B) := hv_min (Set.mem_univ (φ B))
    dsimp only [g] at h1; rwa [φ.symm_apply_apply] at h1⟩

end NonVacuityHelpers

/-! ### 2. Joint Non-Vacuity Witness -/

section JointNonVacuity

/-- Concrete joint non-vacuity witness on a `2 × 2` categorical response model (`J = ![2, 2]`,
Helmert contrast basis, `pBlk = ![1]`, `θStar ≠ 0`, `SCard = 1`) simultaneously satisfying every
single hypothesis and conclusion of `thm_main_1_poisson`, `thm_main_1_multinomial`, and
`corol_1_global`. -/
theorem thm_main_1_nonvacuity :
    let q : ℕ := 2
    let d : ℕ := 1
    let t : ℕ := 1
    let J : Fin 2 → ℕ := ![2, 2]
    let U : (k : Fin 2) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ :=
      fun k ↦ helmertContrast (J k)
    let pBlk : Fin 1 → ℕ := ![1]
    ∃ (n : ℕ) (C Λ R A kappaPois kappaMult B B' xi p_rsc : ℝ)
      (x : Fin n → Fin (∑ j, pBlk j) → ℝ)
      (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
      (Ω_pois : Type) (_ : MeasurableSpace Ω_pois)
      (P_pois : Measure Ω_pois) (_ : IsProbabilityMeasure P_pois)
      (Y_pois : Fin n → Ω_pois → Fin (∏ k, J k) → ℝ)
      (Y_nat_pois : Fin n → Ω_pois → Fin (∏ k, J k) → ℕ)
      (BHat_pois : Ω_pois →
        Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
          (Fin (∑ j, pBlk j)) ℝ)
      (Ω_mult : Type) (_ : MeasurableSpace Ω_mult)
      (P_mult : Measure Ω_mult) (_ : IsProbabilityMeasure P_mult)
      (Y_mult : Fin n → Ω_mult → Fin (∏ k, J k) → ℝ)
      (Y_nat_mult : Fin n → Ω_mult → Fin (∏ k, J k) → ℕ)
      (BHat_mult : Ω_mult →
        Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
          (Fin (∑ j, pBlk j)) ℝ),
      let G := {S // S ∈ assocSpace q d} × Fin t
      let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
      let θDag_pois := thetaDag 1 θStar
      let bDag_pois := betaDag J U 1 θStar
      let SCard_pois : ℕ := (groupSupport J pBlk bDag_pois).card
      let lam_pois : ℝ := xi * B * C * (Real.sqrt (Λ * (m : ℝ) / (n : ℝ)) +
        Real.sqrt (Λ * Real.log (Fintype.card G : ℝ) / (n : ℝ)))
      let P_V := identifiabilityProj (∏ k, J k)
      let θDag_mult := thetaDag P_V θStar
      let bDag_mult := betaDag J U P_V θStar
      let SCard_mult : ℕ := (groupSupport J pBlk bDag_mult).card
      let lam_mult : ℝ := xi * B * C * (Real.sqrt ((m : ℝ) / (n : ℝ)) +
        Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
      (∀ k, IsContrastBasis (U k)) ∧ 0 < n ∧ 0 < t ∧ (∀ j, 0 < pBlk j) ∧
      d ≤ q ∧ (∀ k, 2 ≤ J k) ∧ (Antitone fun l : Fin q ↦ J (Equiv.refl (Fin q) l) - 1) ∧
      0 < C ∧ 0 < Λ ∧ 0 < R ∧ 0 < kappaPois ∧ 0 < kappaMult ∧ 24 ≤ B ∧ 6 ≤ B ∧ B' ≤ 2 ∧ 1 ≤ xi ∧
      θStar ≠ 0 ∧ SCard_pois = 1 ∧ SCard_mult = 1 ∧
      HasPredictorScaling (q := q) (d := d) pBlk (fun _ _ ↦ 1) C x ∧
      0 < 1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ∧
      -- All hypotheses & conclusion of `thm_main_1_poisson`:
      (∀ ω i k, Y_pois i ω k = (Y_nat_pois i ω k : ℝ)) ∧
      (∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag_pois *ᵥ x i) k ≤ Λ) ∧
      iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y_nat_pois ik.1 ω ik.2) P_pois ∧
      (∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y_nat_pois i ω k)
        (poissonMeasure ⟨poissonMean (θDag_pois *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P_pois) ∧
      1 - p_rsc ≤ P_pois.real {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) 1
        (poissonLoss x (fun i ↦ Y_pois i ω)) (poissonLossGrad x (fun i ↦ Y_pois i ω))
        θDag_pois R A C kappaPois} ∧
      (∀ ω, IsMinOn (fun B_cand ↦ reparamPoissonLoss J U x (fun i ↦ Y_pois i ω) B_cand +
        lam_pois * groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand))
        Set.univ (BHat_pois ω)) ∧
      trueMaxOrder J pBlk bDag_pois ≤ d ∧
      (xi - 1) * (Real.sqrt ((m : ℝ) / (n : ℝ)) +
        Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ))) ≤ (1 / 8 : ℝ) * Real.sqrt Λ ∧
      (m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ) ≤ (1 / 128 : ℝ) * Λ ∧
      lam_pois * Real.sqrt (SCard_pois : ℝ) ≤ R * kappaPois / 6 ∧
      96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ))) 0 *
        (SCard_pois : ℝ) ≤ kappaPois ∧
      1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ≤
        P_pois.real {ω |
          ‖stackedBasis J U d * BHat_pois ω - θDag_pois‖ =
            ‖embedBeta (BHat_pois ω) - bDag_pois‖ ∧
          ‖embedBeta (BHat_pois ω) - bDag_pois‖ ≤
            (6 * xi * B * C * Real.sqrt (SCard_pois : ℝ) / kappaPois) *
              (Real.sqrt (Λ * (m : ℝ) / (n : ℝ)) +
                Real.sqrt (Λ * Real.log (Fintype.card G : ℝ) / (n : ℝ)))} ∧
      -- All hypotheses & conclusions of `thm_main_1_multinomial` and `corol_1_global`:
      (∀ ω i k, Y_mult i ω k = (Y_nat_mult i ω k : ℝ)) ∧
      (∀ ω i, (∑ k : Fin (∏ l, J l), Y_mult i ω k) = 1) ∧
      iIndepFun Y_nat_mult P_mult ∧
      (∀ i : Fin n, HasLaw (Y_nat_mult i) (TauCeti.Probability.multinomialMeasure 1
        (multinomialSimplex (by decide : 0 < ∏ k, J k) (θDag_mult *ᵥ x i))) P_mult) ∧
      1 - p_rsc ≤ P_mult.real {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) P_V
        (multinomialLoss x (fun i ↦ Y_mult i ω)) (multinomialLossGrad x (fun i ↦ Y_mult i ω))
        θDag_mult R A C kappaMult} ∧
      (∀ ω, IsMinOn (fun B_cand ↦ reparamMultinomialLoss J U x (fun i ↦ Y_mult i ω) B_cand +
        lam_mult * groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand))
        Set.univ (BHat_mult ω)) ∧
      trueMaxOrder J pBlk bDag_mult ≤ d ∧
      lam_mult * Real.sqrt (SCard_mult : ℝ) ≤ R * kappaMult / 6 ∧
      96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ))) 0 *
        (SCard_mult : ℝ) ≤ kappaMult ∧
      1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ≤
        P_mult.real {ω |
          ‖stackedBasis J U d * BHat_mult ω - θDag_mult‖ =
            ‖embedBeta (BHat_mult ω) - bDag_mult‖ ∧
          ‖embedBeta (BHat_mult ω) - bDag_mult‖ ≤
            (6 * xi * B * C * Real.sqrt (SCard_mult : ℝ) / kappaMult) *
              (Real.sqrt ((m : ℝ) / (n : ℝ)) +
                Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))} ∧
      1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ≤
        P_mult.real {ω |
          ‖stackedBasis J U d * BHat_mult ω - θDag_mult‖ =
            ‖embedBeta (BHat_mult ω) - bDag_mult‖ ∧
          ‖embedBeta (BHat_mult ω) - bDag_mult‖ ≤
            (6 * xi * B * C * Real.sqrt (SCard_mult : ℝ) / kappaMult) *
              (Real.sqrt (((1 * ∏ l : Fin d, (J ⟨l.1, by omega⟩ - 1) : ℕ) : ℝ) / (n : ℝ)) +
                Real.sqrt (Real.log ((∑ l ∈ Finset.range (d + 1), Nat.choose q l : ℕ) : ℝ) /
                  (n : ℝ)))} := by
  intro q d t J U pBlk
  let n : ℕ := 10 ^ 12
  let C : ℝ := 1
  let Λ : ℝ := 2
  let R : ℝ := 1
  let A : ℝ := 1
  let kappaPois : ℝ := Real.exp (-3 / 2)
  let kappaMult : ℝ := (1 / 4 : ℝ) * Real.exp (-3)
  let B : ℝ := 24
  let B' : ℝ := 2
  let xi : ℝ := 2
  let p_rsc : ℝ := 0
  have hn : 0 < n := by decide
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkappaPois_pos : 0 < kappaPois := by positivity
  have hkappaMult_pos : 0 < kappaMult := by positivity
  have hexp3_lt : Real.exp 3 < 27 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hinv27_lt_km : (1 / 27 : ℝ) < Real.exp (-3) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 3)]; exact hexp3_lt
  have hinv27_lt_kp : (1 / 27 : ℝ) < kappaPois :=
    hinv27_lt_km.trans (Real.exp_lt_exp.mpr (by norm_num))
  have hlog3_lt2 : Real.log 3 < 2 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (by norm_num) (by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let x : Fin n → Fin (∑ j, pBlk j) → ℝ := fun _ _ ↦ 1
  let θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ := H0_twoTwo
  have hθStar_ne : θStar ≠ 0 := fun h ↦ by
    have h1 := norm_H0_twoTwo
    change ‖θStar‖ = 1 at h1; rw [h, norm_zero] at h1; norm_num at h1
  let μ_pois : Fin n × Fin (∏ l, J l) → Measure ℕ := fun ik ↦
    poissonMeasure ⟨poissonMean (thetaDag 1 θStar *ᵥ x ik.1) ik.2, (poissonMean_pos _ _).le⟩
  have hμ_pois : ∀ ik, IsProbabilityMeasure (μ_pois ik) := fun ik ↦
    isProbabilityMeasure_iff.mpr <| by
      let r : ℝ≥0 := ⟨poissonMean (thetaDag 1 θStar *ᵥ x ik.1) ik.2, (poissonMean_pos _ _).le⟩
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      rw [h1]
      have hsum : HasSum
          (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) * (1 : ℝ))
          1 := by
        have h0 := TauCeti.Probability.hasSum_pow_poissonMeasure r 1
        simpa only [one_pow, mul_one, sub_self, zero_mul, Real.exp_zero] using h0
      have hlin := TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ zero_le_one) r hsum
      simpa only [ENNReal.ofReal_one, lintegral_one] using hlin
  let Ω_pois := Fin n × Fin (∏ l, J l) → ℕ
  let P_pois : Measure Ω_pois := Measure.pi μ_pois
  have hP_pois : IsProbabilityMeasure P_pois :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ_pois hμ_pois
  let Y_nat_pois : Fin n → Ω_pois → Fin (∏ k, J k) → ℕ := fun i ω k ↦ ω (i, k)
  let Y_pois : Fin n → Ω_pois → Fin (∏ k, J k) → ℝ := fun i ω k ↦ (Y_nat_pois i ω k : ℝ)
  let hK : 0 < ∏ k, J k := by decide
  let p₀ : Convexity.StdSimplex ℝ≥0 (Fin (∏ k, J k)) :=
    multinomialSimplex hK (thetaDag (identifiabilityProj (∏ k, J k)) θStar *ᵥ (fun _ ↦ 1))
  have hp₀ : IsProbabilityMeasure (TauCeti.Probability.categoricalMeasure p₀) :=
    TauCeti.Probability.isProbabilityMeasure_categoricalMeasure p₀
  let Ω_mult := Fin n → Fin (∏ k, J k)
  let P_mult : Measure Ω_mult := Measure.pi fun _ ↦ TauCeti.Probability.categoricalMeasure p₀
  have hP_mult : IsProbabilityMeasure P_mult :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _
      (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p₀) (fun _ ↦ hp₀)
  let Y_nat_mult : Fin n → Ω_mult → Fin (∏ k, J k) → ℕ := fun i ω ↦ Pi.single (ω i) 1
  let Y_mult : Fin n → Ω_mult → Fin (∏ k, J k) → ℝ := fun i ω k ↦ (Y_nat_mult i ω k : ℝ)
  let lam_pois_val : ℝ := xi * B * C * (Real.sqrt (Λ * (1 : ℝ) / n) +
    Real.sqrt (Λ * Real.log 3 / n))
  let lam_mult_val : ℝ := xi * B * C * (Real.sqrt ((1 : ℝ) / n) +
    Real.sqrt (Real.log 3 / n))
  have hlam_pois_pos : 0 < lam_pois_val := by positivity
  have hlam_mult_pos : 0 < lam_mult_val := by positivity
  have hex_pois : ∀ ω, ∃ B_min, IsMinOn (fun B_cand ↦
      reparamPoissonLoss J U x (fun i ↦ Y_pois i ω) B_cand +
        lam_pois_val * groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand))
      Set.univ B_min := fun ω ↦
    exists_isMinOn_poisson hn x (fun i ↦ Y_nat_pois i ω) (fun _ _ _ ↦ le_rfl) hlam_pois_pos
  let BHat_pois : Ω_pois →
      Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
        (Fin (∑ j, pBlk j)) ℝ := fun ω ↦ (hex_pois ω).choose
  have hY_sum_mult : ∀ ω i, (∑ k : Fin (∏ l, J l), Y_mult i ω k) = 1 := fun ω i ↦ by
    dsimp [Y_mult, Y_nat_mult]
    rw [← Nat.cast_sum, Finset.sum_pi_single']
    simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_one]
  have hex_mult : ∀ ω, ∃ B_min, IsMinOn (fun B_cand ↦
      reparamMultinomialLoss J U x (fun i ↦ Y_mult i ω) B_cand +
        lam_mult_val * groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand))
      Set.univ B_min := fun ω ↦
    exists_isMinOn_multinomial hn x (fun i k ↦ Nat.cast_nonneg _) (hY_sum_mult ω)
      (fun _ _ _ ↦ le_rfl) hlam_mult_pos
  let BHat_mult : Ω_mult →
      Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
        (Fin (∑ j, pBlk j)) ℝ := fun ω ↦ (hex_mult ω).choose
  refine ⟨n, C, Λ, R, A, kappaPois, kappaMult, B, B', xi, p_rsc, x, θStar,
    Ω_pois, inferInstance, P_pois, hP_pois, Y_pois, Y_nat_pois, BHat_pois,
    Ω_mult, inferInstance, P_mult, hP_mult, Y_mult, Y_nat_mult, BHat_mult, ?_⟩
  intro G m θDag_pois bDag_pois SCard_pois lam_pois P_V θDag_mult bDag_mult SCard_mult lam_mult
  have hm_eq : m = 1 := m_twoTwo
  have hG_eq : Fintype.card G = 3 := card_G_twoTwo
  have hlam_pois_eq : lam_pois = lam_pois_val := by
    dsimp [lam_pois, lam_pois_val]; rw [hm_eq, hG_eq]; norm_num
  have hlam_mult_eq : lam_mult = lam_mult_val := by
    dsimp [lam_mult, lam_mult_val]; rw [hm_eq, hG_eq]; norm_num
  have hsupp_pois :
      let S₀ : {S // S ∈ assocSpace 2 2} := ⟨{0}, mem_assocSpace.mpr (by decide)⟩
      groupSupport J pBlk bDag_pois = {(S₀, (0 : Fin 1))} := by
    dsimp only [bDag_pois, θStar]; rw [← one_smul ℝ H0_twoTwo]
    change groupSupport J₂ pBlk₁ (betaDag J₂ U₂ 1 ((1 : ℝ) • H0_twoTwo)) = _
    exact groupSupport_smul_H0_twoTwo (Or.inl rfl) one_ne_zero
  have hsupp_mult :
      let S₀ : {S // S ∈ assocSpace 2 2} := ⟨{0}, mem_assocSpace.mpr (by decide)⟩
      groupSupport J pBlk bDag_mult = {(S₀, (0 : Fin 1))} := by
    dsimp only [bDag_mult, P_V, θStar]; rw [← one_smul ℝ H0_twoTwo]
    change groupSupport J₂ pBlk₁
      (betaDag J₂ U₂ (identifiabilityProj (∏ k, J₂ k)) ((1 : ℝ) • H0_twoTwo)) = _
    exact groupSupport_smul_H0_twoTwo (Or.inr rfl) one_ne_zero
  have hS_pois : SCard_pois = 1 := by
    change (groupSupport J pBlk bDag_pois).card = 1; rw [hsupp_pois, Finset.card_singleton]
  have hS_mult : SCard_mult = 1 := by
    change (groupSupport J pBlk bDag_mult).card = 1; rw [hsupp_mult, Finset.card_singleton]
  have hd_pois : trueMaxOrder J pBlk bDag_pois ≤ d := by
    rw [trueMaxOrder_def, hsupp_pois, Finset.sup_singleton]; dsimp [d]; decide
  have hd_mult : trueMaxOrder J pBlk bDag_mult ≤ d := by
    rw [trueMaxOrder_def, hsupp_mult, Finset.sup_singleton]; dsimp [d]; decide
  have hx_sc : HasPredictorScaling (q := q) (d := d) pBlk (fun _ _ ↦ 1) C x :=
    hasPredictorScaling_const_one fun _ _ _ ↦ by norm_num [C]
  have hprob_pos : 0 < 1 - (p_rsc +
      Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) := by
    rw [hm_eq, hG_eq]; dsimp [B', xi, p_rsc]
    norm_num only [Nat.cast_one, Nat.cast_ofNat]
    have harg : -2 * (1 + Real.log 3) < -1 := by linarith [hlog3_nn]
    have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith [Real.exp_lt_exp.mpr harg, hexp1]
  have hpois_bd : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag_pois *ᵥ x i) k ≤ Λ :=
    fun i k ↦ by
      rw [poissonMean_apply]
      have hk : (θDag_pois *ᵥ x i) k = H0_twoTwo k ⟨0, by decide⟩ := by
        simp only [θDag_pois, thetaDag_def, Matrix.one_mul, Matrix.mulVec, dotProduct, θStar, x,
          mul_one]
        exact sum_fin_pBlk₁ _
      have hle : (θDag_pois *ᵥ x i) k ≤ 1 / 2 := by
        rw [hk]; rcases H0_twoTwo_cases k ⟨0, by decide⟩ with h | h <;> rw [h]; norm_num
      have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp ?_
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact (Real.exp_le_exp.mpr hle).trans hexp_le
  have hindep_pois :
      iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y_nat_pois ik.1 ω ik.2) P_pois :=
    @ProbabilityTheory.iIndepFun_pi (Fin n × Fin (∏ l, J l)) _ (fun _ ↦ ℕ) _ μ_pois hμ_pois
      (fun _ ↦ ℕ) _ (fun _ (m : ℕ) ↦ m) fun _ ↦ measurable_id.aemeasurable
  have hlaw_pois : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y_nat_pois i ω k)
      (poissonMeasure ⟨poissonMean (θDag_pois *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P_pois :=
    fun i k ↦ (@MeasureTheory.measurePreserving_eval (Fin n × Fin (∏ l, J l))
      (fun _ ↦ ℕ) _ _ μ_pois hμ_pois (i, k)).hasLaw
  have hrsc_pois : 1 - p_rsc ≤ P_pois.real {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) 1
      (poissonLoss x (fun i ↦ Y_pois i ω)) (poissonLossGrad x (fun i ↦ Y_pois i ω))
      θDag_pois R A C kappaPois} := by
    have hall : ∀ ω, SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) 1
        (poissonLoss x (fun i ↦ Y_pois i ω)) (poissonLossGrad x (fun i ↦ Y_pois i ω))
        θDag_pois R A C kappaPois := fun ω ↦ by
      have hsub := satisfiesRSC_poisson_const_one (C := 1) (α := 1) hn (fun _ _ _ ↦ zero_lt_one)
        zero_le_one (by norm_num) (fun i ↦ Y_pois i ω)
      rwa [← thetaDag_smul_H0_twoTwo (Or.inl rfl) 1, one_smul] at hsub
    have huniv : {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) 1
        (poissonLoss x (fun i ↦ Y_pois i ω)) (poissonLossGrad x (fun i ↦ Y_pois i ω))
        θDag_pois R A C kappaPois} = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, probReal_univ]; linarith
  have hsqrt_n_eq : Real.sqrt ((1 : ℝ) / n) = (10 ^ 6 : ℝ)⁻¹ := by
    rw [one_div, Real.sqrt_inv, show (n : ℝ) = (10 ^ 6 : ℝ) ^ 2 by dsimp [n]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt_log_le : Real.sqrt (Real.log 3 / n) ≤ 2 * (10 ^ 6 : ℝ)⁻¹ := by
    calc Real.sqrt (Real.log 3 / n) ≤ Real.sqrt (4 / n) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      _ = 2 * (10 ^ 6 : ℝ)⁻¹ := by
          rw [show (4 : ℝ) / n = (2 * (10 ^ 6 : ℝ)⁻¹) ^ 2 by dsimp [n]; norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsqrt_2log_le : Real.sqrt (2 * Real.log 3 / n) ≤ 2 * (10 ^ 6 : ℝ)⁻¹ := by
    calc Real.sqrt (2 * Real.log 3 / n) ≤ Real.sqrt (4 / n) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      _ = 2 * (10 ^ 6 : ℝ)⁻¹ := by
          rw [show (4 : ℝ) / n = (2 * (10 ^ 6 : ℝ)⁻¹) ^ 2 by dsimp [n]; norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsqrt_2_le : Real.sqrt (2 * (1 : ℝ) / n) ≤ 2 * (10 ^ 6 : ℝ)⁻¹ := by
    calc Real.sqrt (2 * (1 : ℝ) / n) ≤ Real.sqrt (4 / n) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) hn_pos.le)
      _ = 2 * (10 ^ 6 : ℝ)⁻¹ := by
          rw [show (4 : ℝ) / n = (2 * (10 ^ 6 : ℝ)⁻¹) ^ 2 by dsimp [n]; norm_num,
            Real.sqrt_sq (by norm_num)]
  have hreg1 : (xi - 1) * (Real.sqrt ((m : ℝ) / (n : ℝ)) +
      Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ))) ≤ (1 / 8 : ℝ) * Real.sqrt Λ := by
    rw [hm_eq, hG_eq]
    have hsum_le : Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / n) ≤ 3 * (10 ^ 6 : ℝ)⁻¹ := by
      linarith [hsqrt_n_eq, hsqrt_log_le]
    have h1 : (1 : ℝ) ≤ Real.sqrt Λ := by
      dsimp [Λ]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    dsimp [xi]; nlinarith
  have hreg2 : (m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ) ≤ (1 / 128 : ℝ) * Λ := by
    rw [hm_eq, hG_eq]
    have hdiv : (1 : ℝ) / n + Real.log 3 / n ≤ 3 / (n : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h3n : (3 : ℝ) / n ≤ 1 / 64 := by dsimp [n]; norm_num
    dsimp [Λ]; linarith
  have hlam_le_pois : lam_pois * Real.sqrt (SCard_pois : ℝ) ≤ R * kappaPois / 6 := by
    rw [hlam_pois_eq, hS_pois, Nat.cast_one, Real.sqrt_one, mul_one]
    dsimp [lam_pois_val, xi, B, C, Λ, R]
    have h1 : 48 * (Real.sqrt (2 * 1 / (n : ℝ)) + Real.sqrt (2 * Real.log 3 / (n : ℝ))) ≤
        192 * (10 ^ 6 : ℝ)⁻¹ := by linarith [hsqrt_2_le, hsqrt_2log_le]
    have h2 : (192 : ℝ) * (10 ^ 6 : ℝ)⁻¹ ≤ (1 / 27 : ℝ) / 6 := by norm_num
    linarith
  have hcompat_pois : 96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) +
      (m : ℝ) / (n : ℝ))) 0 * (SCard_pois : ℝ) ≤ kappaPois := by
    rw [hG_eq, hm_eq, hS_pois]
    have hmax : max (A * C ^ 2 * (Real.log ((3 : ℕ) : ℝ) / (n : ℝ) +
        ((1 : ℕ) : ℝ) / (n : ℝ))) 0 * ((1 : ℕ) : ℝ) =
        Real.log 3 / (n : ℝ) + (1 : ℝ) / n := by
      dsimp [A, C]
      rw [one_pow, one_mul, one_mul, Nat.cast_one, mul_one, max_eq_left (by positivity)]
    rw [mul_assoc, hmax]
    have h1 : 96 * (Real.log 3 / (n : ℝ) + (1 : ℝ) / n) ≤ 288 / (n : ℝ) := by
      rw [← add_div]; linarith [div_le_div_of_nonneg_right (by linarith : Real.log 3 + 1 ≤ 3)
        hn_pos.le]
    have h2 : (288 : ℝ) / n ≤ 1 / 27 := by dsimp [n]; norm_num
    linarith
  have hmin_pois : ∀ ω, IsMinOn (fun B_cand ↦
      reparamPoissonLoss J U x (fun i ↦ Y_pois i ω) B_cand +
        lam_pois * groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand))
      Set.univ (BHat_pois ω) := fun ω ↦ hlam_pois_eq ▸ (hex_pois ω).choose_spec
  have hthm_pois := thm_main_1_poisson hU₂ hn Nat.one_pos (fun j ↦ by fin_cases j; decide)
    zero_lt_one (by norm_num) zero_lt_one hkappaPois_pos le_rfl le_rfl (by norm_num)
    x Y_pois Y_nat_pois (fun _ _ _ ↦ rfl) BHat_pois θStar p_rsc hx_sc hpois_bd
    hindep_pois hlaw_pois hrsc_pois hmin_pois hd_pois hreg1 hreg2 hlam_le_pois hcompat_pois
  have hindep_mult : iIndepFun Y_nat_mult P_mult :=
    iIndepFun_pi (X := fun _ (k : Fin (∏ l, J l)) ↦ Pi.single k (1 : ℕ))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hlaw_mult : ∀ i : Fin n, HasLaw (Y_nat_mult i) (TauCeti.Probability.multinomialMeasure 1
      (multinomialSimplex (by decide : 0 < ∏ k, J k) (θDag_mult *ᵥ x i))) P_mult := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦
      TauCeti.Probability.categoricalMeasure p₀) i).hasLaw
    exact (TauCeti.Probability.hasLaw_piSingle_categoricalMeasure p₀).comp hmp
  have hrsc_mult : 1 - p_rsc ≤ P_mult.real {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) P_V
      (multinomialLoss x (fun i ↦ Y_mult i ω)) (multinomialLossGrad x (fun i ↦ Y_mult i ω))
      θDag_mult R A C kappaMult} := by
    have hall : ∀ ω, SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) P_V
        (multinomialLoss x (fun i ↦ Y_mult i ω)) (multinomialLossGrad x (fun i ↦ Y_mult i ω))
        θDag_mult R A C kappaMult := fun ω ↦ by
      have hsub := satisfiesRSC_multinomial_const_one (C := 1) (α := 1) hn
        (fun _ _ _ ↦ zero_lt_one) zero_le_one (by norm_num) (hY_sum_mult ω)
      rwa [← thetaDag_smul_H0_twoTwo (Or.inr rfl) 1, one_smul] at hsub
    have huniv : {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) P_V
        (multinomialLoss x (fun i ↦ Y_mult i ω)) (multinomialLossGrad x (fun i ↦ Y_mult i ω))
        θDag_mult R A C kappaMult} = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, probReal_univ]; linarith
  have hlam_le_mult : lam_mult * Real.sqrt (SCard_mult : ℝ) ≤ R * kappaMult / 6 := by
    rw [hlam_mult_eq, hS_mult, Nat.cast_one, Real.sqrt_one, mul_one]
    dsimp [lam_mult_val, xi, B, C, R, kappaMult]
    have h1 : 48 * (Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / (n : ℝ))) ≤
        144 * (10 ^ 6 : ℝ)⁻¹ := by linarith [hsqrt_n_eq, hsqrt_log_le]
    have h2 : (144 : ℝ) * (10 ^ 6 : ℝ)⁻¹ ≤ (1 / 4 : ℝ) * (1 / 27) / 6 := by norm_num
    linarith
  have hcompat_mult : 96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) +
      (m : ℝ) / (n : ℝ))) 0 * (SCard_mult : ℝ) ≤ kappaMult := by
    rw [hG_eq, hm_eq, hS_mult]
    have hmax : max (A * C ^ 2 * (Real.log ((3 : ℕ) : ℝ) / (n : ℝ) +
        ((1 : ℕ) : ℝ) / (n : ℝ))) 0 * ((1 : ℕ) : ℝ) =
        Real.log 3 / (n : ℝ) + (1 : ℝ) / n := by
      dsimp [A, C]
      rw [one_pow, one_mul, one_mul, Nat.cast_one, mul_one, max_eq_left (by positivity)]
    rw [mul_assoc, hmax]
    have h1 : 96 * (Real.log 3 / (n : ℝ) + (1 : ℝ) / n) ≤ 288 / (n : ℝ) := by
      rw [← add_div]; linarith [div_le_div_of_nonneg_right (by linarith : Real.log 3 + 1 ≤ 3)
        hn_pos.le]
    have h2 : (288 : ℝ) / n ≤ (1 / 4 : ℝ) * (1 / 27) := by dsimp [n]; norm_num
    dsimp [kappaMult]; linarith
  have hmin_mult : ∀ ω, IsMinOn (fun B_cand ↦
      reparamMultinomialLoss J U x (fun i ↦ Y_mult i ω) B_cand +
        lam_mult * groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand))
      Set.univ (BHat_mult ω) := fun ω ↦ hlam_mult_eq ▸ (hex_mult ω).choose_spec
  have hthm_mult := thm_main_1_multinomial hU₂ hn Nat.one_pos (fun j ↦ by fin_cases j; decide)
    zero_lt_one zero_lt_one hkappaMult_pos (by norm_num) le_rfl (by norm_num)
    x Y_mult Y_nat_mult (fun _ _ _ ↦ rfl) hY_sum_mult BHat_mult θStar p_rsc hx_sc
    hindep_mult hlaw_mult hrsc_mult hmin_mult hd_mult hlam_le_mult hcompat_mult
  have hcor_global := corol_1_global (by decide : d ≤ q) Nat.one_pos hn
    (fun k ↦ by fin_cases k <;> decide) hU₂ (Equiv.refl (Fin q))
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    zero_lt_one zero_lt_one hkappaMult_pos (by norm_num) le_rfl (by norm_num)
    x Y_mult Y_nat_mult (fun _ _ _ ↦ rfl) hY_sum_mult BHat_mult θStar p_rsc hx_sc
    hindep_mult hlaw_mult hrsc_mult hmin_mult hd_mult hlam_le_mult hcompat_mult
  exact ⟨hU₂, hn, Nat.one_pos, fun j ↦ by fin_cases j; decide, by decide,
    fun k ↦ by fin_cases k <;> decide, fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide,
    zero_lt_one, by norm_num, zero_lt_one, hkappaPois_pos, hkappaMult_pos, le_rfl, by norm_num,
    le_rfl, by norm_num, hθStar_ne, hS_pois, hS_mult, hx_sc, hprob_pos,
    fun _ _ _ ↦ rfl, hpois_bd, hindep_pois, hlaw_pois, hrsc_pois, hmin_pois,
    hd_pois, hreg1, hreg2, hlam_le_pois, hcompat_pois, hthm_pois,
    fun _ _ _ ↦ rfl, hY_sum_mult, hindep_mult, hlaw_mult, hrsc_mult, hmin_mult,
    hd_mult, hlam_le_mult, hcompat_mult, hthm_mult, hcor_global⟩

end JointNonVacuity

end Papers.arxiv_2410_04356
