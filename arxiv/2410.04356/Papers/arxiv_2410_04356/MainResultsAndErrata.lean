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
# Counterexample for Theorem 2 (`thm:main_1`) under Non-Unit Weights

This module formalizes
`Papers.«arxiv-2410.04356».erratum_thm_main_1_unweighted_weights_counterexample`: when non-unit
weights `w_g` are permitted under Assumption 1 (`‖x_{i(j)}‖_2 ≤ w_g C`), replacing the subspace
of Theorem 2 (`thm:main_1` in `arXivDraft_main.tex:936-945`) false by an arbitrarily large
prescribed factor `M_err > 0`, even when all side conditions hold with both `√|S|` and `Ψ(S)`.

See `Papers/arxiv-2410.04356/PoissonTheorem2Counterexample.lean` for the companion Poisson
unscaled-rate counterexample `erratum_thm_main_1_poisson_unscaled_counterexample`.
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory Optimization ProbabilityTheory Real
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. `2 × 2` Model Helpers and Minimizer Existence -/

section ErratumHelpers

private abbrev J₂ : Fin 2 → ℕ := ![2, 2]

private noncomputable def U₂ : (k : Fin 2) → Matrix (Fin (J₂ k)) (Fin (J₂ k - 1)) ℝ :=
  fun k ↦ helmertContrast (J₂ k)

private abbrev pBlk₁ : Fin 1 → ℕ := ![1]

private lemma hU₂ : ∀ k : Fin 2, IsContrastBasis (U₂ k) := fun k ↦
  isContrastBasis_helmertContrast (by fin_cases k <;> decide)

private lemma card_G_twoTwo : Fintype.card ({S // S ∈ assocSpace 2 1} × Fin 1) = 3 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_one, assocSpace_def]; decide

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

private lemma U₂_colMajor (k : Fin 2) (r : Fin (J₂ k)) (c : Fin (J₂ k - 1)) :
    U₂ k r c = if r.1 = 0 then (√2)⁻¹ else -(√2)⁻¹ := by
  have hc : c = ⟨0, by fin_cases k <;> decide⟩ :=
    Fin.ext (by have := c.isLt; fin_cases k <;> simp [J₂] at this ⊢ <;> omega)
  have hr : r = ⟨0, by fin_cases k <;> decide⟩ ∨ r = ⟨1, by fin_cases k <;> decide⟩ := by
    have hlt : r.1 < 2 := by fin_cases k <;> exact r.isLt
    rcases (by omega : r.1 = 0 ∨ r.1 = 1) with h | h <;> [left; right] <;> exact Fin.ext h
  fin_cases k <;> rw [hc]
  · rcases hr with h0 | h0 <;> rw [h0]
    · change helmertContrast 2 0 0 = (√2)⁻¹; simp
    · change helmertContrast 2 1 0 = -(√2)⁻¹; simp [neg_div]
  · rcases hr with h0 | h0 <;> rw [h0]
    · change helmertContrast 2 0 0 = (√2)⁻¹; simp
    · change helmertContrast 2 1 0 = -(√2)⁻¹; simp [neg_div]

private lemma interactionBasis_singleton_colMajor (s : Fin 2)
    (i : (k : Fin 2) → Fin (J₂ k)) (c : Fin (interactionParamCount J₂ {s})) :
    interactionBasis J₂ U₂ {s} (Matrix.colMajorEquiv J₂ i) c =
      if (i s).1 = 0 then 1 / 2 else -(1 / 2) := by
  obtain rfl : c = zeroFinIPC {s} := finIPC_eq_zero {s} c
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rcases s with ⟨s, hs⟩
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · rw [interactionBasis_apply]
    have hprod : (∏ k, if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1) = 1 := by simp [J₂]
    have hf : finCongr (interactionParamCount_def J₂ {0}) (zeroFinIPC {0}) =
        Matrix.colMajorEquiv (fun k ↦ if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1)
          (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩) := Fin.ext (by
      have h1 := lt_of_lt_of_eq (finCongr (interactionParamCount_def J₂ {0})
        (zeroFinIPC {0})).isLt hprod
      have h2' := lt_of_lt_of_eq (Matrix.colMajorEquiv
        (fun k ↦ if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1)
        (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩)).isLt hprod; omega)
    change colMajorKron (interactionFactor J₂ U₂ {0}) ((Matrix.colMajorEquiv J₂) i)
        ((finCongr _) (zeroFinIPC {0})) = if (i 0).1 = 0 then 1 / 2 else -(1 / 2)
    rw [hf, colMajorKron_colMajorEquiv, Fin.prod_univ_two]
    simp only [interactionFactor_def, Finset.mem_singleton, ↓reduceDIte]
    rw [dite_eq_right (by decide : (1 : Fin 2) ≠ 0), Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply, U₂_colMajor,
      show (J₂ 1 : ℝ) = 2 by simp [J₂]]
    split_ifs <;> [rw [← mul_inv, h2]; rw [neg_mul, ← mul_inv, h2]] <;> norm_num
  · rw [interactionBasis_apply]
    have hprod : (∏ k, if k ∈ ({1} : Finset (Fin 2)) then J₂ k - 1 else 1) = 1 := by simp [J₂]
    have hf : finCongr (interactionParamCount_def J₂ {1}) (zeroFinIPC {1}) =
        Matrix.colMajorEquiv (fun k ↦ if k ∈ ({1} : Finset (Fin 2)) then J₂ k - 1 else 1)
          (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩) := Fin.ext (by
      have h1 := lt_of_lt_of_eq (finCongr (interactionParamCount_def J₂ {1})
        (zeroFinIPC {1})).isLt hprod
      have h2' := lt_of_lt_of_eq (Matrix.colMajorEquiv
        (fun k ↦ if k ∈ ({1} : Finset (Fin 2)) then J₂ k - 1 else 1)
        (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩)).isLt hprod; omega)
    change colMajorKron (interactionFactor J₂ U₂ {1}) ((Matrix.colMajorEquiv J₂) i)
        ((finCongr _) (zeroFinIPC {1})) = if (i 1).1 = 0 then 1 / 2 else -(1 / 2)
    rw [hf, colMajorKron_colMajorEquiv, Fin.prod_univ_two]
    simp only [interactionFactor_def, Finset.mem_singleton, ↓reduceDIte]
    rw [dite_eq_right (by decide : (0 : Fin 2) ≠ 1), Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply, U₂_colMajor,
      show (J₂ 0 : ℝ) = 2 by simp [J₂]]
    split_ifs <;> [rw [← mul_inv, h2]; rw [mul_neg, ← mul_inv, h2]] <;> norm_num

private lemma H0_twoTwo_colMajor (i : (k : Fin 2) → Fin (J₂ k)) (j : Fin (∑ l, pBlk₁ l)) :
    H0_twoTwo (Matrix.colMajorEquiv J₂ i) j = if (i 0).1 = 0 then 1 / 2 else -(1 / 2) := by
  rw [H0_twoTwo, Matrix.mul_apply, sum_finIPC {0}, Matrix.of_apply, mul_one]
  exact interactionBasis_singleton_colMajor 0 i (zeroFinIPC {0})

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
        Finset.sum_eq_single ⟨0, by decide⟩ (fun b _ hb ↦ False.elim (hb (Fin.ext (by
          have := b.isLt; simp [pBlk₁] at this; omega))))
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      rw [hsum, predSubvec_apply]; norm_num
    exact hnorm.le.trans (hwC S hS 0)

private lemma satisfiesRSC_twoTwo_const_one {n : ℕ} (hn : 0 < n)
    (P_V : Matrix (Fin (∏ k, J₂ k)) (Fin (∏ k, J₂ k)) ℝ)
    (loss : Matrix (Fin (∏ k, J₂ k)) (Fin (∑ j, pBlk₁ j)) ℝ → ℝ)
    (grad : Matrix (Fin (∏ k, J₂ k)) (Fin (∑ j, pBlk₁ j)) ℝ →
      Matrix (Fin (∏ k, J₂ k)) (Fin (∑ j, pBlk₁ j)) ℝ)
    (θDag : Matrix (Fin (∏ k, J₂ k)) (Fin (∑ j, pBlk₁ j)) ℝ)
    {w : Finset (Fin 2) → Fin 1 → ℝ} {A C kap : ℝ} (hA : 0 ≤ A)
    (hbreg : ∀ Δθ, ‖Δθ‖ ≤ 1 →
      (kap / 2) * ‖P_V * Δθ‖ ^ 2 ≤ bregmanRem loss grad θDag Δθ) :
    SatisfiesRSC (n := n) J₂ U₂ 1 pBlk₁ w P_V loss grad θDag 1 A C kap := by
  rw [satisfiesRSC_iff]; intro G_card m Δθ _ hR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _ : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
  have hlog_nn : 0 ≤ Real.log (G_card : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
      {Δθ' | P_V * Δθ = P_V * Δθ'}) := Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
  have hpen_nn : 0 ≤ A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
      sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J₂ U₂ 1 pBlk₁ w Δθ' ^ 2) ''
        {Δθ' | P_V * Δθ = P_V * Δθ'}) := by positivity
  linarith [hbreg Δθ hR]

private lemma norm_mulVec_const_one {n : ℕ}
    (M : Matrix (Fin (∏ k, J₂ k)) (Fin (∑ j, pBlk₁ j)) ℝ) (_i : Fin n) :
    ‖WithLp.toLp 2 (M *ᵥ fun _ : Fin (∑ j, pBlk₁ j) ↦ (1 : ℝ))‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mulVec, dotProduct, sum_fin_pBlk₁, mul_one, sq]

private lemma satisfiesRSC_multinomial_const_one {n : ℕ} (hn : 0 < n)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (_hw : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 0 < w S j)
    {A C α : ℝ} (hA : 0 ≤ A) (hα : |α| ≤ 1) {y : Fin n → Fin (∏ k, J₂ k) → ℝ}
    (hy : ∀ i : Fin n, (∑ k : Fin (∏ l, J₂ l), y i k) = 1) :
    let x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ := fun _ _ ↦ 1
    SatisfiesRSC (n := n) J₂ U₂ 1 pBlk₁ w (identifiabilityProj (∏ k, J₂ k))
      (multinomialLoss x y) (multinomialLossGrad x y)
      (α • H0_twoTwo) 1 A C ((1 / 4 : ℝ) * Real.exp (-3)) := by
  intro x
  refine satisfiesRSC_twoTwo_const_one hn _ _ _ _ hA fun Δθ hR ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [bregmanRem_multinomialLoss,
    show (((1 / 4 : ℝ) * Real.exp (-3)) / 2) * ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ _ : Fin n, (((1 / 4 : ℝ) * Real.exp (-3)) / 2) *
        ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ ^ 2 from by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr hn_pos.le)
  rw [hy i, one_mul]
  have hη : ∀ k : Fin (∏ l, J₂ l), |((α • H0_twoTwo) *ᵥ x i) k| ≤ 1 / 2 := fun k ↦ by
    have hk : ((α • H0_twoTwo) *ᵥ x i) k = α * H0_twoTwo k ⟨0, by decide⟩ := by
      simp [x, Matrix.mulVec, dotProduct, sum_fin_pBlk₁]
    rw [hk, abs_mul]
    rcases H0_twoTwo_cases k ⟨0, by decide⟩ with h | h <;> rw [h] <;> norm_num <;> linarith
  have hnp : ‖WithLp.toLp 2 (identifiabilityProj (∏ k, J₂ k) *ᵥ (Δθ *ᵥ x i))‖ =
      ‖identifiabilityProj (∏ k, J₂ k) * Δθ‖ := by
    rw [Matrix.mulVec_mulVec]; exact norm_mulVec_const_one _ i
  have hlow := bregmanUnitMult_ge_of_bdd (by decide : 0 < ∏ k, J₂ k) hη
    (hnp.trans_le ((norm_proj_mul_le hU₂ (Or.inr rfl) Δθ).trans hR))
  have hconst : (1 / (2 * ((∏ k, J₂ k : ℕ) : ℝ))) * Real.exp (-2 * (1 / 2 : ℝ) - 2 * 1) =
      ((1 / 4 : ℝ) * Real.exp (-3)) / 2 := by
    rw [show (∏ k, J₂ k : ℕ) = 4 by decide]; norm_num; ring
  rw [hnp, hconst] at hlow
  simpa only [Matrix.add_mulVec, Pi.add_apply] using hlow

private noncomputable def matToEuclid {R C : Type*} [Fintype R] [Fintype C] :
    Matrix R C ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (R × C))) :=
  let e := Fintype.equivFin (R × C)
  { toFun := fun A ↦ WithLp.toLp 2 fun k ↦ A (e.symm k).1 (e.symm k).2
    invFun := fun v ↦ Matrix.of fun r c ↦ v (e (r, c))
    left_inv := fun _ ↦ by ext _ _; simp
    right_inv := fun _ ↦ by ext _; simp
    map_add' := fun _ _ ↦ by ext _; simp
    map_smul' := fun _ _ ↦ by ext _; simp
    norm_map' := fun A ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, ← e.sum_comp, Fintype.sum_prod_type]
      simp [sq]) }

@[simp] private lemma matToEuclid_symm_apply {R C : Type*} [Fintype R] [Fintype C]
    (v : EuclideanSpace ℝ (Fin (Fintype.card (R × C)))) (r : R) (c : C) :
    (matToEuclid (R := R) (C := C)).symm v r c = v (Fintype.equivFin (R × C) (r, c)) := rfl

private lemma exists_isMinOn_euclid {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : Continuous g) {a b : ℝ} (ha : 0 < a) (hcoerc : ∀ v, a * ‖v‖ - b ≤ g v) :
    ∃ v_min, IsMinOn g Set.univ v_min := by
  let rad : ℝ := (g 0 + b) / a + 1
  have h0_le : 0 ≤ g 0 + b := by have := hcoerc 0; simp at this; linarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.closedBall 0 rad :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨v_min, _, hv_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) rad).exists_isMinOn ⟨0, h0_mem⟩
      hg.continuousOn
  refine ⟨v_min, fun v _ ↦ ?_⟩
  by_cases hv : v ∈ Metric.closedBall 0 rad
  · exact hv_min hv
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    have h3 : g 0 + b < a * ‖v‖ := by rw [← div_lt_iff₀' ha]; linarith
    exact le_of_lt (((hv_min h0_mem).trans_lt (by linarith [h3])).trans_le (hcoerc v))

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
    have h1 : (∑ g, a g ^ 2) ≤ ∑ g, a g * ∑ g', a g' :=
      Finset.sum_le_sum fun g _ ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun g' _ ↦ ha_nn g') (Finset.mem_univ g)) (ha_nn g)
    exact h1.trans_eq (by rw [← Finset.sum_mul, ← sq])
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
      ‖M‖ = Real.sqrt (∑ r, ∑ c, (M r c) ^ 2) := fun M ↦
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Real.sq_sqrt (by positivity)]; simp_rw [sq])
  simp_rw [hnorm_eq]
  refine Continuous.sqrt (continuous_multiset_sum Finset.univ.val fun r _ ↦
    continuous_multiset_sum Finset.univ.val fun c _ ↦ ?_)
  simp only [colBlock_apply, betaSlice_apply, matToEuclid_symm_apply]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) _).pow 2

private lemma exists_isMinOn_twoTwo
    (loss : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ j, pBlk₁ j)) ℝ → ℝ)
    (hcont : Continuous fun v : EuclideanSpace ℝ (Fin (Fintype.card
      ((Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)) ×
        Fin (∑ j, pBlk₁ j)))) ↦ loss (matToEuclid.symm v))
    {b : ℝ} (hloss_lb : ∀ B, -b ≤ loss B)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (hw : ∀ S ∈ assocSpace 2 1, ∀ j, 1 ≤ w S j)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ B_min, IsMinOn (fun B ↦ loss B +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice B)) Set.univ B_min := by
  let R := Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)
  let C := Fin (∑ j, pBlk₁ j)
  let φ := matToEuclid (R := R) (C := C)
  let g : EuclideanSpace ℝ (Fin (Fintype.card (R × C))) → ℝ := fun v ↦
    loss (φ.symm v) + lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice (φ.symm v))
  have hcoerc : ∀ v, lam * ‖v‖ - b ≤ g v := fun v ↦ by
    rw [← φ.symm.norm_map v]
    have h2 := mul_le_mul_of_nonneg_left
      (norm_le_groupLassoPenalty (d := 1) (J := J₂) (pBlk := pBlk₁) hw (φ.symm v)) hlam.le
    dsimp only [g]; linarith [hloss_lb (φ.symm v)]
  obtain ⟨v_min, hv_min⟩ := exists_isMinOn_euclid
    (hcont.add (continuous_const.mul continuous_groupLassoPenalty)) hlam hcoerc
  exact ⟨φ.symm v_min, fun B _ ↦ by
    have h1 : g v_min ≤ g (φ B) := hv_min (Set.mem_univ (φ B))
    dsimp only [g] at h1; simpa using h1⟩

private lemma exists_isMinOn_multinomial {n : ℕ} (_hn : 0 < n)
    (x : Fin n → Fin (∑ j, pBlk₁ j) → ℝ) {y : Fin n → Fin (∏ k, J₂ k) → ℝ}
    (hy_nn : ∀ i k, 0 ≤ y i k) (hy_sum : ∀ i, (∑ k, y i k) = 1)
    {w : Finset (Fin 2) → Fin 1 → ℝ} (hw : ∀ S ∈ assocSpace 2 1, ∀ j, 1 ≤ w S j)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ B_min : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
        (Fin (∑ j, pBlk₁ j)) ℝ,
      IsMinOn (fun B ↦ reparamMultinomialLoss J₂ U₂ x y B +
        lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice B)) Set.univ B_min := by
  refine exists_isMinOn_twoTwo _ ?_ (b := 0) (fun B ↦ ?_) hw hlam
  · simp only [reparamMultinomialLoss_apply, multinomialLoss_apply, multinomialUnitLoss_apply,
      dotProduct]
    refine continuous_const.mul (continuous_multiset_sum Finset.univ.val fun i _ ↦ Continuous.add
      (continuous_multiset_sum Finset.univ.val fun k _ ↦
        continuous_const.mul (continuous_linear_eta x i k)).neg
      (continuous_const.mul (Continuous.log (continuous_multiset_sum Finset.univ.val fun k _ ↦
        Real.continuous_exp.comp (continuous_linear_eta x i k))
        fun v ↦ (Finset.sum_pos (fun k _ ↦ Real.exp_pos _)
          ⟨⟨0, by decide⟩, Finset.mem_univ _⟩).ne')))
  · rw [neg_zero, reparamMultinomialLoss_apply, multinomialLoss_apply]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hlog_le : ∀ k : Fin (∏ l, J₂ l), ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k ≤
        Real.log (∑ j, Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) j)) := fun k ↦ by
      rw [← Real.log_exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k)]
      exact Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k))
    have hsum_le : (∑ k, y i k * ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k) ≤
        Real.log (∑ j, Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) j)) := by
      calc ∑ k, y i k * ((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) k
          ≤ ∑ k, y i k * Real.log (∑ j, Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) j)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlog_le k) (hy_nn i k)
        _ = (∑ k, y i k) * Real.log (∑ j, Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) j)) := by
            rw [Finset.sum_mul]
        _ = Real.log (∑ j, Real.exp (((stackedBasis J₂ U₂ 1 * B) *ᵥ x i) j)) := by
            rw [hy_sum i, one_mul]
    rw [multinomialUnitLoss_apply, dotProduct, hy_sum i, one_mul]
    linarith

private lemma log_three_lt_two : Real.log 3 < 2 :=
  Real.log_exp 2 ▸ Real.log_lt_log (by norm_num) (by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)

private lemma sqrt_sum_sq_le {n : ℕ} (hn : 0 < n) :
    (Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / n)) ^ 2 ≤ 6 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / n)) ^ 2 ≤
      2 * ((1 : ℝ) / n + Real.log 3 / n) :=
    by nlinarith [sq_nonneg (Real.sqrt ((1 : ℝ) / n) - Real.sqrt (Real.log 3 / n)),
      Real.sq_sqrt (by positivity : 0 ≤ (1 : ℝ) / n),
      Real.sq_sqrt (by positivity : 0 ≤ Real.log 3 / n)]
  have h2 : 2 * ((1 : ℝ) / n + Real.log 3 / n) ≤ 6 / (n : ℝ) := by
    rw [← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [log_three_lt_two]) hn_pos.le
  exact h1.trans h2

private lemma lam_mul_le_of_nat_gt {n : ℕ} (hn : 0 < n) {c W kap : ℝ}
    (hc : 0 < c) (hW : 0 < W) (hkap : 0 < kap)
    (hn_gt : 6 * (c * W / (kap / 6)) ^ 2 < (n : ℝ)) :
    c * (Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / n)) * W ≤ kap / 6 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u : ℝ := Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / n)
  have hu_pos : 0 < u := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_nonneg _)
  have hu_le : u ≤ (kap / 6) / (c * W) := by
    refine (sq_le_sq₀ hu_pos.le (by positivity)).mp ((sqrt_sum_sq_le hn).trans ?_)
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn_gt
    rw [div_pow, div_le_div_iff₀ hn_pos (by positivity)]; linarith
  calc c * u * W = (c * W) * u := by ring
    _ ≤ (c * W) * ((kap / 6) / (c * W)) := mul_le_mul_of_nonneg_left hu_le (by positivity)
    _ = kap / 6 := mul_div_cancel₀ _ (by positivity)

private lemma compat_twoTwo_le {n : ℕ} (hn : 0 < n) {W kap : ℝ} (hkap : 0 < kap)
    (hn_gt : 96 * 3 * W ^ 2 / kap < (n : ℝ)) :
    96 * max ((1 : ℝ) * 1 ^ 2 * (Real.log ((3 : ℕ) : ℝ) / (n : ℝ) +
      ((1 : ℕ) : ℝ) / (n : ℝ))) 0 * W ^ 2 ≤ kap := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [one_pow, one_mul, one_mul, Nat.cast_one, Nat.cast_ofNat, max_eq_left (by positivity)]
  have hsum3 : Real.log 3 / (n : ℝ) + (1 : ℝ) / n ≤ 3 / (n : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [log_three_lt_two]) hn_pos.le
  rw [div_lt_iff₀ hkap] at hn_gt
  calc 96 * (Real.log 3 / (n : ℝ) + (1 : ℝ) / n) * W ^ 2
      ≤ 96 * (3 / (n : ℝ)) * W ^ 2 := by gcongr
    _ = (96 * 3 * W ^ 2) / (n : ℝ) := by ring
    _ ≤ kap := (div_le_iff₀ hn_pos).mpr (by linarith [hn_gt])

private lemma exp_neg_two_log_three_lt_half :
    Real.exp (-2 * (2 - 1) ^ 2 * ((1 : ℕ) + Real.log (3 : ℕ))) < 1 / 2 := by
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  exact (Real.exp_lt_exp.mpr (by norm_num; linarith)).trans hexp1

private lemma probReal_lt_one_sub_log_three {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A E : Set Ω} (hE : NullMeasurableSet E P)
    (hsub : A ⊆ Eᶜ) {B' xi : ℝ} {m G_card : ℕ}
    (hB' : B' = 2) (hxi : xi = 2) (hm : m = 1) (hG : G_card = 3)
    (hE_prob : 1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (G_card : ℝ))) ≤
      P.real E) :
    0 < 1 - ((0 : ℝ) + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (G_card : ℝ)))) ∧
    P.real A < 1 - ((0 : ℝ) + Real.exp (-B' * (xi - 1) ^ 2 *
      ((m : ℝ) + Real.log (G_card : ℝ)))) := by
  subst hB' hxi hm hG
  let e : ℝ := Real.exp (-2 * (2 - 1) ^ 2 * (((1 : ℕ) : ℝ) + Real.log ((3 : ℕ) : ℝ)))
  have he : e < 1 / 2 := exp_neg_two_log_three_lt_half
  have hcompl : P.real Eᶜ = 1 - P.real E := probReal_compl_eq_one_sub₀ hE
  have hmono : P.real A ≤ P.real Eᶜ := measureReal_mono hsub (measure_ne_top P _)
  have hE' : 1 - e ≤ P.real E := hE_prob
  change 0 < 1 - (0 + e) ∧ P.real A < 1 - (0 + e)
  exact ⟨by linarith, by linarith⟩

private lemma bhat_entry_eq_zero_of_bregman
    {L : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ l, pBlk₁ l)) ℝ → ℝ}
    {G : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ l, pBlk₁ l)) ℝ →
      Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
        (Fin (∑ l, pBlk₁ l)) ℝ}
    {w : Finset (Fin 2) → Fin 1 → ℝ} {lam c₀ : ℝ} (hc₀ : c₀ < 1)
    (S₀ : {S // S ∈ assocSpace 2 1}) (hw0_pos : 0 < lam * w S₀.1 0)
    {BHat : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ l, pBlk₁ l)) ℝ}
    (hbreg : 0 ≤ L BHat - L 0 - ⟪G 0, BHat⟫_ℝ)
    (hmin0 : L BHat + lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice BHat) ≤
      L (0 : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
        (Fin (∑ l, pBlk₁ l)) ℝ) +
      lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice (0 : Matrix
        (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
        (Fin (∑ l, pBlk₁ l)) ℝ)))
    (j : Fin (∑ l, pBlk₁ l))
    (hgrad : ∀ S : {S // S ∈ assocSpace 2 1},
      |G 0 ⟨S, zeroFinIPC S.1⟩ j| ≤ if S = S₀ then c₀ * (lam * w S₀.1 0) else lam * w S.1 0) :
    BHat ⟨S₀, zeroFinIPC S₀.1⟩ j = 0 := by
  have hpen0 : groupLassoPenalty J₂ pBlk₁ w (betaSlice (0 : Matrix
      (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ l, pBlk₁ l)) ℝ)) = 0 := by simp [groupLassoPenalty_apply]
  rw [hpen0, mul_zero, add_zero] at hmin0
  have hineq : ⟪G 0, BHat⟫_ℝ + lam * groupLassoPenalty J₂ pBlk₁ w (betaSlice BHat) ≤ 0 := by
    linarith
  obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by
    have h1 : (∑ l, pBlk₁ l) = 1 := by decide
    have := j.isLt; omega)
  have hinner_eq : ⟪G 0, BHat⟫_ℝ = ∑ S : {S // S ∈ assocSpace 2 1},
      G 0 ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩ * BHat ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [sum_finIPC S.1, sum_fin_pBlk₁]
  have hpen_eq : groupLassoPenalty J₂ pBlk₁ w (betaSlice BHat) =
      ∑ S : {S // S ∈ assocSpace 2 1}, w S.1 0 * |BHat ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩| := by
    rw [groupLassoPenalty_apply]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fin.sum_univ_one]; congr 1
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, sq_abs,
      sum_finIPC S.1, Finset.sum_eq_single ⟨0, by decide⟩
        (fun b _ hb ↦ False.elim (hb (Fin.ext (by have := b.isLt; simp [pBlk₁] at this; omega))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    have hj_eq : finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩ = (⟨0, by decide⟩ : Fin (∑ l, pBlk₁ l)) :=
      Fin.ext rfl
    rw [colBlock_apply, betaSlice_apply, hj_eq, sq]
  rw [hinner_eq, hpen_eq, Finset.mul_sum, ← Finset.sum_add_distrib] at hineq
  have hneg_mul : ∀ a b : ℝ, -(a * b) ≤ |a| * |b| := fun a b ↦ by
    rw [← neg_mul, ← abs_neg]; exact (le_abs_self _).trans_eq (abs_mul _ _)
  have hterm_nn : ∀ S : {S // S ∈ assocSpace 2 1},
      0 ≤ G 0 ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩ * BHat ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩ +
        lam * (w S.1 0 * |BHat ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩|) := fun S ↦ by
    have hbd := hgrad S
    have hbd' : |G 0 ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩| ≤ lam * w S.1 0 := by
      split_ifs at hbd with h0
      · subst h0; nlinarith
      · exact hbd
    linarith [(hneg_mul _ (BHat ⟨S, zeroFinIPC S.1⟩ ⟨0, by decide⟩)).trans
      (mul_le_mul_of_nonneg_right hbd' (abs_nonneg _))]
  have hS₀_le := (Finset.single_le_sum (fun S _ ↦ hterm_nn S) (Finset.mem_univ S₀)).trans hineq
  have hbd0 := hgrad S₀; simp only [↓reduceIte] at hbd0
  have hgap : (1 - c₀) * (lam * w S₀.1 0) * |BHat ⟨S₀, zeroFinIPC S₀.1⟩ ⟨0, by decide⟩| ≤ 0 := by
    linarith [(hneg_mul _ (BHat ⟨S₀, zeroFinIPC S₀.1⟩ ⟨0, by decide⟩)).trans
      (mul_le_mul_of_nonneg_right hbd0 (abs_nonneg _))]
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hgap (mul_pos (sub_pos.mpr hc₀) hw0_pos))

end ErratumHelpers

/-! ### 2. Erratum 2 Counterexample -/

section Erratum2

private lemma abs_entry_le_frobenius_norm {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℝ) (r : R) (c : C) : |M r c| ≤ ‖M‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]
  exact (Finset.single_le_sum (fun c' _ ↦ sq_nonneg (M r c')) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun c' _ ↦ sq_nonneg (M r' c'))
      (Finset.mem_univ r))

private lemma exp_sub_exp_neg_le_mul {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp u - Real.exp (-u) ∧
      Real.exp u - Real.exp (-u) ≤ u * (Real.exp u + Real.exp (-u)) := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)), ?_⟩
  let f : ℝ → ℝ := fun t ↦ t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hf : ∀ t, HasDerivAt f (t * (Real.exp t - Real.exp (-t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp t + Real.exp (-t)) (Real.exp t - Real.exp (-t)) t := by
      convert (Real.hasDerivAt_exp t).add ((hasDerivAt_neg t).exp) using 1; ring
    have h2 : HasDerivAt (fun t ↦ Real.exp t - Real.exp (-t)) (Real.exp t + Real.exp (-t)) t := by
      convert (Real.hasDerivAt_exp t).sub ((hasDerivAt_neg t).exp) using 1; ring
    convert ((hasDerivAt_id' t).mul h1).sub h2 using 1; ring
  have h0 := (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hf t).deriv]; exact mul_nonneg ht0 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))))
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [f, zero_mul, Real.exp_zero, neg_zero, sub_self] at h0; linarith

private lemma sum_interactionBasis_ne_empty_eq_zero (S : Finset (Fin 2)) (hS : S ≠ ∅)
    (c : Fin (interactionParamCount J₂ S)) :
    (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S k c) = 0 := by
  have hid := congrArg (fun M ↦ M ⟨0, by decide⟩ c)
    (identifiabilityProj_mul_interactionBasis_of_ne_empty (J := J₂) (U := U₂) hU₂ hS)
  change (identifiabilityProj (∏ l, J₂ l) *ᵥ
    fun k ↦ interactionBasis J₂ U₂ S k c) ⟨0, by decide⟩ = _ at hid
  rw [identifiabilityProj_mulVec_apply, sub_eq_self, mul_eq_zero] at hid
  exact hid.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by decide)))

private lemma twoTwo_eq_empty_or_zero_or_one (S : Finset (Fin 2)) (hS : S ∈ assocSpace 2 1) :
    S = ∅ ∨ S = {0} ∨ S = {1} := by
  rw [assocSpace_def] at hS; revert S hS; decide

private lemma abs_sum_interactionBasis_mul_softmaxProb {α₀ : ℝ} (hα : 0 ≤ α₀)
    (S : Finset (Fin 2)) (hS : S ∈ assocSpace 2 1) (hSne : S ≠ ∅)
    (c : Fin (interactionParamCount J₂ S)) :
    |∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S k c *
        softmaxProb ((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k| ≤
      if S = {0} then α₀ / 4 else 0 := by
  let e2 : Fin 2 × Fin 2 ≃ ((k : Fin 2) → Fin (J₂ k)) :=
    { toFun := fun p (k : Fin 2) ↦ if hk : k = 0 then ⟨p.1.1, hk ▸ p.1.isLt⟩
        else ⟨p.2.1, by have := p.2.isLt; fin_cases k <;> simp_all [J₂]⟩
      invFun := fun i ↦ (i 0, i 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun i ↦ by ext k; fin_cases k <;> rfl }
  let e4 : Fin 2 × Fin 2 ≃ Fin (∏ l, J₂ l) := e2.trans (Matrix.colMajorEquiv J₂)
  have hη : ∀ a b : Fin 2, ((α₀ • H0_twoTwo) *ᵥ fun _ ↦ (1 : ℝ)) (e4 (a, b)) =
      if a.1 = 0 then α₀ / 2 else -(α₀ / 2) := fun a b ↦ by
    have h1 : ((α₀ • H0_twoTwo) *ᵥ fun _ ↦ (1 : ℝ)) (e4 (a, b)) =
        α₀ * H0_twoTwo (Matrix.colMajorEquiv J₂ (e2 (a, b))) ⟨0, by decide⟩ := by
      simp [e4, Matrix.mulVec, dotProduct, sum_fin_pBlk₁]
    rw [h1, H0_twoTwo_colMajor]
    have ha0 : (e2 (a, b) 0).1 = a.1 := rfl
    rw [ha0]; split_ifs <;> ring
  have hden : (∑ k : Fin (∏ l, J₂ l), Real.exp (((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k)) =
      2 * (Real.exp (α₀ / 2) + Real.exp (-(α₀ / 2))) := by
    rw [← e4.sum_comp, Fintype.sum_prod_type]; simp_rw [hη, Fin.sum_univ_two]; norm_num; ring
  have hsoft : ∀ k : Fin (∏ l, J₂ l), softmaxProb ((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k =
      Real.exp (((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k) /
        (2 * (Real.exp (α₀ / 2) + Real.exp (-(α₀ / 2)))) := fun k ↦ by
    rw [softmaxProb_apply, hden, div_eq_mul_inv]
  rcases twoTwo_eq_empty_or_zero_or_one S hS with rfl | rfl | rfl
  · exact False.elim (hSne rfl)
  · simp only [↓reduceIte]; simp_rw [hsoft, ← mul_div_assoc, ← Finset.sum_div]
    have hnum : (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ {0} k c *
        Real.exp (((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k)) =
        Real.exp (α₀ / 2) - Real.exp (-(α₀ / 2)) := by
      rw [← e4.sum_comp, Fintype.sum_prod_type]
      have hib0 : ∀ a b : Fin 2, interactionBasis J₂ U₂ {0} (e4 (a, b)) c =
          if a.1 = 0 then (1 / 2 : ℝ) else -(1 / 2) := fun a b ↦ by
        have h := interactionBasis_singleton_colMajor 0 (e2 (a, b)) c
        have ha : (e2 (a, b) 0).1 = a.1 := rfl
        rwa [ha] at h
      simp_rw [hib0, hη, Fin.sum_univ_two]; norm_num; ring
    rw [hnum]
    obtain ⟨h0, hle⟩ := exp_sub_exp_neg_le_mul (by positivity : 0 ≤ α₀ / 2)
    have hden_pos : 0 < Real.exp (α₀ / 2) + Real.exp (-(α₀ / 2)) := by positivity
    rw [abs_of_nonneg (div_nonneg h0 (by positivity))]
    exact (div_le_div_of_nonneg_right hle (by positivity)).trans_eq (by
      field_simp [hden_pos.ne']; ring)
  · have hne0 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    simp only [hne0, ↓reduceIte]; simp_rw [hsoft, ← mul_div_assoc, ← Finset.sum_div]
    have hnum : (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ {1} k c *
        Real.exp (((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k)) = 0 := by
      rw [← e4.sum_comp, Fintype.sum_prod_type]
      have hib1 : ∀ a b : Fin 2, interactionBasis J₂ U₂ {1} (e4 (a, b)) c =
          if b.1 = 0 then (1 / 2 : ℝ) else -(1 / 2) := fun a b ↦ by
        have h := interactionBasis_singleton_colMajor 1 (e2 (a, b)) c
        have hb : (e2 (a, b) 1).1 = b.1 := rfl
        rwa [hb] at h
      simp_rw [hib1, hη, Fin.sum_univ_two]; norm_num
    rw [hnum, zero_div, abs_zero]

private lemma reparamMultinomialLossGrad_zero_bound {n : ℕ} (hn : 0 < n)
    {y : Fin n → Fin (∏ k, J₂ k) → ℝ} (hy : ∀ i : Fin n, (∑ k, y i k) = 1)
    {α₀ lam W : ℝ} (hα : 0 ≤ α₀) (hlam : 0 < lam) (hW : 2 ≤ W)
    (hα_le : α₀ ≤ (1 / 2) * lam * W)
    (hscore :
      have : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
      groupLassoDualNorm (G := {S // S ∈ assocSpace 2 1} × Fin 1) (fun _ ↦ (1 : ℝ))
        (scoreBlockMatrix J₂ U₂ pBlk₁ (fun _ _ ↦ 1)
          (fun _ ↦ softmaxProb ((α₀ • H0_twoTwo) *ᵥ (fun _ ↦ 1))) y) ≤ lam / 2)
    (S : {S // S ∈ assocSpace 2 1}) (c : Fin (interactionParamCount J₂ S.1))
    (j : Fin (∑ l, pBlk₁ l)) :
    let x : Fin n → Fin (∑ l, pBlk₁ l) → ℝ := fun _ _ ↦ 1
    let w : Finset (Fin 2) → Fin 1 → ℝ := fun T _ ↦ if T = {0} then W else 1
    |reparamMultinomialLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j| ≤
      if S.1 = {0} then (3 / 8 : ℝ) * (lam * W) else lam * w S.1 0 := by
  intro x w
  have _ : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgrad_eq : reparamMultinomialLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
        interactionBasis J₂ U₂ S.1 k c * (softmaxProb 0 k - y i k) := by
    rw [reparamMultinomialLossGrad_apply, Matrix.mul_zero, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, stackedBasis_apply, multinomialLossGrad_apply,
      multinomialUnitLossGrad_apply, hy, one_mul, Matrix.zero_mulVec, x, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  by_cases hS : S.1 = ∅
  · have hne0 : S.1 ≠ {0} := by rw [hS]; decide
    simp only [hne0, ↓reduceIte]
    have hzero : reparamMultinomialLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j = 0 := by
      rw [hgrad_eq]; obtain ⟨S1, hS1⟩ := S; simp only at hS; subst hS
      simp_rw [interactionBasis_empty_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_softmaxProb (by decide : 0 < ∏ l, J₂ l) 0, hy, sub_self, mul_zero]
    rw [hzero, abs_zero]
    exact mul_nonneg hlam.le (by dsimp [w]; split_ifs <;> linarith)
  · have hsoft0 :
        (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c * softmaxProb 0 k) = 0 := by
      have hconst : ∀ k : Fin (∏ l, J₂ l), softmaxProb (0 : Fin (∏ l, J₂ l) → ℝ) k =
          ((∏ l, J₂ l : ℕ) : ℝ)⁻¹ := fun k ↦ by simp [softmaxProb_apply]
      simp_rw [hconst, ← Finset.sum_mul, sum_interactionBasis_ne_empty_eq_zero S.1 hS c, zero_mul]
    let j₀ : Fin 1 := 0; let c₀ : Fin (pBlk₁ j₀) := ⟨0, by decide⟩
    have hsb : scoreBlockMatrix J₂ U₂ pBlk₁ x
        (fun _ ↦ softmaxProb ((α₀ • H0_twoTwo) *ᵥ (fun _ ↦ 1))) y (S, j₀) c c₀ =
        (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c *
          softmaxProb ((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
          interactionBasis J₂ U₂ S.1 k c * y i k := by
      simp only [scoreBlockMatrix_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        predSubvec_apply, x, mul_one, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    have hgrad_sub : reparamMultinomialLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j =
        scoreBlockMatrix J₂ U₂ pBlk₁ x
          (fun _ ↦ softmaxProb ((α₀ • H0_twoTwo) *ᵥ (fun _ ↦ 1))) y (S, j₀) c c₀ -
        (∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c *
          softmaxProb ((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k) := by
      rw [hgrad_eq]
      have hsplit : ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
          interactionBasis J₂ U₂ S.1 k c * (softmaxProb 0 k - y i k)) =
          -((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin (∏ l, J₂ l),
            interactionBasis J₂ U₂ S.1 k c * y i k) := by
        have h1 : ∀ i : Fin n, (∑ k : Fin (∏ l, J₂ l),
            interactionBasis J₂ U₂ S.1 k c * (softmaxProb 0 k - y i k)) =
            -(∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c * y i k) := fun i ↦ by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hsoft0, zero_sub]
        simp_rw [h1, Finset.sum_neg_distrib, mul_neg]
      rw [hsplit, hsb]; ring
    have hsb_bd : |scoreBlockMatrix J₂ U₂ pBlk₁ x
        (fun _ ↦ softmaxProb ((α₀ • H0_twoTwo) *ᵥ (fun _ ↦ 1))) y (S, j₀) c c₀| ≤ lam / 2 :=
      (abs_entry_le_frobenius_norm _ c c₀).trans (by
        have hdu := (groupLassoDualNorm_le_iff (G := {S // S ∈ assocSpace 2 1} × Fin 1)
          (fun _ ↦ zero_lt_one)).mp hscore (S, j₀); rwa [mul_one] at hdu)
    have htri : |reparamMultinomialLossGrad J₂ U₂ x y 0 ⟨S, c⟩ j| ≤
        lam / 2 + |∑ k : Fin (∏ l, J₂ l), interactionBasis J₂ U₂ S.1 k c *
          softmaxProb ((α₀ • H0_twoTwo) *ᵥ fun _ ↦ 1) k| :=
      hgrad_sub ▸ (abs_sub _ _).trans (add_le_add_left hsb_bd _)
    have hsoft_bd := abs_sum_interactionBasis_mul_softmaxProb hα S.1 S.2 hS c
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hsoft_bd; nlinarith
    · simp only [h0, ↓reduceIte] at hsoft_bd
      have hw1 : w S.1 0 = 1 := by simp only [w, h0, ↓reduceIte]
      rw [hw1, mul_one]; linarith

private lemma bhat_zero_entry_of_isMinOn {n : ℕ} (hn : 0 < n)
    {y : Fin n → Fin (∏ k, J₂ k) → ℝ} (hy_sum : ∀ i : Fin n, (∑ k, y i k) = 1)
    {α₀ lam W : ℝ} (hα : 0 ≤ α₀) (hlam : 0 < lam) (hW : 2 ≤ W)
    (hα_le : α₀ ≤ (1 / 2) * lam * W)
    (hscore :
      have : Nonempty ({S // S ∈ assocSpace 2 1} × Fin 1) := nonempty_assocGroup Nat.one_pos
      groupLassoDualNorm (G := {S // S ∈ assocSpace 2 1} × Fin 1) (fun _ ↦ (1 : ℝ))
        (scoreBlockMatrix J₂ U₂ pBlk₁ (fun _ _ ↦ 1)
          (fun _ ↦ softmaxProb ((α₀ • H0_twoTwo) *ᵥ (fun _ ↦ 1))) y) ≤ lam / 2)
    {BHat : Matrix (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1))
      (Fin (∑ j, pBlk₁ j)) ℝ}
    (hmin : IsMinOn (fun B ↦ reparamMultinomialLoss J₂ U₂ (fun _ _ ↦ 1) y B +
      lam * groupLassoPenalty J₂ pBlk₁ (fun T _ ↦ if T = {0} then W else 1) (betaSlice B))
      Set.univ BHat)
    (j : Fin (∑ l, pBlk₁ l)) :
    BHat ⟨⟨{0}, mem_assocSpace.mpr (by decide)⟩,
      ⟨0, (interactionParamCount_twoTwo {0}).symm ▸ zero_lt_one⟩⟩ j = 0 := by
  let x : Fin n → Fin (∑ l, pBlk₁ l) → ℝ := fun _ _ ↦ 1
  let w : Finset (Fin 2) → Fin 1 → ℝ := fun T _ ↦ if T = {0} then W else 1
  let S₀ : {S // S ∈ assocSpace 2 1} := ⟨{0}, mem_assocSpace.mpr (by decide)⟩
  have hbreg : 0 ≤ reparamMultinomialLoss (d := 1) J₂ U₂ x y BHat -
      reparamMultinomialLoss (d := 1) J₂ U₂ x y 0 -
      ⟪reparamMultinomialLossGrad (d := 1) J₂ U₂ x y 0, BHat⟫_ℝ := by
    have hb := bregmanRem_reparamMultinomialLoss (d := 1) J₂ U₂ x y 0 BHat
    rw [zero_add] at hb; rw [hb]
    exact bregmanRem_multinomialLoss_nonneg (by decide : 0 < ∏ k, J₂ k) x
      (fun i ↦ (hy_sum i).symm ▸ zero_le_one) _ _
  have hw0_pos : 0 < lam * w S₀.1 0 := by
    have : w S₀.1 0 = W := by simp [w, S₀]
    rw [this]; exact mul_pos hlam (by linarith)
  refine bhat_entry_eq_zero_of_bregman (c₀ := 3 / 8) (by norm_num) S₀ hw0_pos hbreg
    (hmin (Set.mem_univ 0)) j fun S ↦ ?_
  have h := reparamMultinomialLossGrad_zero_bound hn hy_sum hα hlam hW hα_le hscore S
    (zeroFinIPC S.1) j
  by_cases hS : S = S₀
  · subst hS; exact h
  · have hS1 : S.1 ≠ {0} := fun h1 ↦ hS (Subtype.ext h1)
    have h1 : |reparamMultinomialLossGrad J₂ U₂ x y 0 ⟨S, zeroFinIPC S.1⟩ j| ≤ lam * 1 := by
      simpa only [hS1, ↓reduceIte, w] using h
    have hw1 : w S.1 0 = 1 := by simp [w, hS1]
    rw [ite_eq_right (fun h0 ↦ False.elim (hS h0)), hw1]; exact h1

/-- Erratum 2 counterexample: in Theorem 2 (`thm:main_1`), if non-unit weights `w_g` are allowed
under Assumption 1 (`‖x_{i(j)}‖_2 ≤ w_g C`), replacing `Ψ(S) = √(∑_{g ∈ S} w_g^2)` by `√|S|` makes
the literal bound false by an arbitrarily large prescribed factor `M_err > 0`, even when all side
conditions hold with both `√|S|` and `Ψ(S)`. -/
theorem erratum_thm_main_1_unweighted_weights_counterexample
    {M_err : ℝ} (hM : 0 < M_err) :
    let q : ℕ := 2
    let d : ℕ := 1
    let t : ℕ := 1
    let J : Fin 2 → ℕ := ![2, 2]
    let U : (k : Fin 2) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ :=
      fun k ↦ helmertContrast (J k)
    let pBlk : Fin 1 → ℕ := ![1]
    ∃ (n : ℕ) (w : Finset (Fin 2) → Fin 1 → ℝ)
      (C R A kappaMult B B' xi p_rsc : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x : Fin n → Fin (∑ j, pBlk j) → ℝ)
      (Y : Fin n → Ω → Fin (∏ k, J k) → ℝ)
      (Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ)
      (BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
        (Fin (∑ j, pBlk j)) ℝ)
      (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ),
      let G := {S // S ∈ assocSpace q d} × Fin t
      let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
      let P_V := identifiabilityProj (∏ k, J k)
      let θDag := thetaDag P_V θStar
      let bDag := betaDag J U P_V θStar
      let SCard : ℕ := (groupSupport J pBlk bDag).card
      let lam : ℝ := xi * B * C *
        (Real.sqrt ((m : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
      let literalBound : ℝ :=
        (6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaMult) *
          (Real.sqrt ((m : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
      (∀ k, IsContrastBasis (U k)) ∧ 0 < n ∧ (∀ j, 0 < pBlk j) ∧
      (∀ S ∈ assocSpace q d, ∀ j, 0 < w S j) ∧
      0 < C ∧ 0 < R ∧ 0 < kappaMult ∧ 6 ≤ B ∧ B' ≤ 2 ∧ 1 ≤ xi ∧
      (∀ ω i k, Y i ω k = (Y_nat i ω k : ℝ)) ∧
      (∀ ω i, (∑ k : Fin (∏ l, J l), Y i ω k) = 1) ∧
      HasPredictorScaling (q := q) (d := d) pBlk w C x ∧
      iIndepFun Y_nat P ∧
      (∀ i : Fin n, HasLaw (Y_nat i) (TauCeti.Probability.multinomialMeasure 1
        (multinomialSimplex (by decide : 0 < ∏ k, J k) (θDag *ᵥ x i))) P) ∧
      1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d pBlk w P_V
        (multinomialLoss x (fun i ↦ Y i ω)) (multinomialLossGrad x (fun i ↦ Y i ω))
        θDag R A C kappaMult} ∧
      (∀ ω, IsMinOn (fun B_cand ↦ reparamMultinomialLoss J U x (fun i ↦ Y i ω) B_cand +
        lam * groupLassoPenalty J pBlk w (betaSlice B_cand)) Set.univ (BHat ω)) ∧
      trueMaxOrder J pBlk bDag ≤ d ∧
      lam * Real.sqrt (SCard : ℝ) ≤ R * kappaMult / 6 ∧
      lam * groupCompatibility (groupSupport J pBlk bDag) (fun g ↦ w g.1.1 g.2) ≤
        R * kappaMult / 6 ∧
      96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ))) 0 *
        (SCard : ℝ) ≤ kappaMult ∧
      96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ))) 0 *
        groupCompatibility (groupSupport J pBlk bDag) (fun g ↦ w g.1.1 g.2) ^ 2 ≤ kappaMult ∧
      SCard = 1 ∧
      0 < 1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ∧
      P.real {ω |
        ‖stackedBasis J U d * BHat ω - θDag‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
        ‖embedBeta (BHat ω) - bDag‖ ≤ M_err * literalBound} <
        1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 *
          ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) := by
  intro q d t J U pBlk
  let C : ℝ := 1; let R : ℝ := 1; let A : ℝ := 1; let kappaMult : ℝ := (1 / 4 : ℝ) * Real.exp (-3)
  let B : ℝ := 6; let B' : ℝ := 2; let xi : ℝ := 2; let p_rsc : ℝ := 0
  have hkappa_pos : 0 < kappaMult := by positivity
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let W : ℝ := 2 * M_err * (6 / kappaMult) + 2
  have hW_ge2 : 2 ≤ W := by linarith [show 0 < 2 * M_err * (6 / kappaMult) by positivity]
  have hW_ge1 : 1 ≤ W := by linarith
  let w : Finset (Fin 2) → Fin 1 → ℝ := fun S _ ↦ if S = {0} then W else 1
  have hw_ge1 : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 1 ≤ w S j := fun S _ _ ↦ by
    dsimp [w]; split_ifs <;> linarith
  have hw_pos : ∀ S ∈ assocSpace 2 1, ∀ j : Fin 1, 0 < w S j := fun S hS j ↦
    zero_lt_one.trans_le (hw_ge1 S hS j)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (1 : ℝ)
    (max (6 * (12 * W / (kappaMult / 6)) ^ 2) (96 * 3 * W ^ 2 / kappaMult)))
  have hn : 0 < n := Nat.cast_pos.mp (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hn_gt))
  let u_n : ℝ := Real.sqrt ((1 : ℝ) / n) + Real.sqrt (Real.log 3 / n)
  have hu_pos : 0 < u_n :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  let lam : ℝ := xi * B * C * u_n
  have hlam_eq : lam = 12 * u_n := by dsimp [lam, xi, B, C]; ring
  have hlam_pos : 0 < lam := by positivity
  have hlam_W_le : lam * W ≤ R * kappaMult / 6 := by
    rw [hlam_eq, show R * kappaMult / 6 = kappaMult / 6 by dsimp [R]; ring]
    exact lam_mul_le_of_nat_gt hn (by norm_num) (by linarith) hkappa_pos
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt)
  have hcompat_W : 96 * max (A * C ^ 2 * (Real.log ((3 : ℕ) : ℝ) / (n : ℝ) +
      ((1 : ℕ) : ℝ) / (n : ℝ))) 0 * W ^ 2 ≤ kappaMult :=
    compat_twoTwo_le hn hkappa_pos
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt)
  let α₀ : ℝ := (1 / 2) * lam * W
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_le1 : |α₀| ≤ 1 := by
    rw [abs_of_pos hα₀_pos]
    have hkap_lt : kappaMult < 1 := by
      dsimp [kappaMult]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 : ℝ) < 0)]
    dsimp only [α₀]; linarith [show R * kappaMult / 6 < 1 / 6 by dsimp [R]; linarith]
  let θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ := α₀ • H0_twoTwo
  let P_V := identifiabilityProj (∏ k, J k)
  let θDag := thetaDag P_V θStar
  have hθDag_eq : θDag = α₀ • H0_twoTwo := thetaDag_smul_H0_twoTwo (P_V := P_V) (Or.inr rfl) α₀
  let x : Fin n → Fin (∑ j, pBlk j) → ℝ := fun _ _ ↦ 1
  let hK : 0 < ∏ k, J k := by decide
  let p₀ : Convexity.StdSimplex ℝ≥0 (Fin (∏ k, J k)) := multinomialSimplex hK (θDag *ᵥ (fun _ ↦ 1))
  have _ : IsProbabilityMeasure (TauCeti.Probability.categoricalMeasure p₀) :=
    TauCeti.Probability.isProbabilityMeasure_categoricalMeasure p₀
  let Ω := Fin n → Fin (∏ k, J k)
  let P : Measure Ω := Measure.pi fun _ ↦ TauCeti.Probability.categoricalMeasure p₀
  have hP_prob : IsProbabilityMeasure P :=
    Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p₀)
  let Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ := fun i ω ↦ Pi.single (ω i) 1
  let Y : Fin n → Ω → Fin (∏ k, J k) → ℝ := fun i ω k ↦ (Y_nat i ω k : ℝ)
  have hY_sum : ∀ ω i, (∑ k : Fin (∏ l, J l), Y i ω k) = 1 := fun ω i ↦ by
    dsimp [Y, Y_nat]; rw [← Nat.cast_sum, Finset.sum_pi_single']
    simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_one]
  have hindep : iIndepFun Y_nat P :=
    iIndepFun_pi (X := fun _ (k : Fin (∏ l, J l)) ↦ Pi.single k (1 : ℕ))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hlaw : ∀ i : Fin n, HasLaw (Y_nat i) (TauCeti.Probability.multinomialMeasure 1
      (multinomialSimplex (by decide : 0 < ∏ k, J k) (θDag *ᵥ x i))) P := fun i ↦
    (TauCeti.Probability.hasLaw_piSingle_categoricalMeasure p₀).comp
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p₀) i).hasLaw
  have hex_min := fun ω ↦ exists_isMinOn_multinomial hn x (fun i k ↦ Nat.cast_nonneg _)
    (hY_sum ω) hw_ge1 hlam_pos
  let BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ := fun ω ↦ (hex_min ω).choose
  have hmin := fun ω ↦ (hex_min ω).choose_spec
  refine ⟨n, w, C, R, A, kappaMult, B, B', xi, p_rsc, Ω, inferInstance, P, hP_prob,
    x, Y, Y_nat, BHat, θStar, ?_⟩
  intro G m P_V' θDag' bDag SCard lam' literalBound
  have hm_eq : m = 1 := m_twoTwo; have hG_eq : Fintype.card G = 3 := card_G_twoTwo
  have hlam'_eq : lam' = lam := by dsimp [lam', lam, u_n]; rw [hm_eq, hG_eq]; norm_num
  have hsupp := groupSupport_smul_H0_twoTwo (Or.inr rfl) hα₀_pos.ne'
  have hbDag_eq : bDag = betaDag J₂ U₂ (identifiabilityProj (∏ k, J₂ k)) (α₀ • H0_twoTwo) := rfl
  have hSCard_eq : SCard = 1 := by
    change (groupSupport J₂ pBlk₁ bDag).card = 1; rw [hbDag_eq, hsupp, Finset.card_singleton]
  have hd_le : trueMaxOrder J pBlk bDag ≤ d := by
    change trueMaxOrder J₂ pBlk₁ bDag ≤ d
    rw [hbDag_eq, trueMaxOrder_def, hsupp, Finset.sup_singleton]; dsimp [d]; decide
  have hΨ_eq : groupCompatibility (groupSupport J pBlk bDag) (fun g ↦ w g.1.1 g.2) = W := by
    change groupCompatibility (groupSupport J₂ pBlk₁ bDag) (fun g ↦ w g.1.1 g.2) = W
    rw [hbDag_eq, hsupp, groupCompatibility_def, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    dsimp [w]; exact abs_of_pos (by linarith)
  have hx_sc : HasPredictorScaling (q := q) (d := d) pBlk w C x :=
    hasPredictorScaling_const_one fun S hS j ↦ by rw [mul_one]; exact hw_ge1 S hS j
  have hrsc_prob : 1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d pBlk w P_V'
      (multinomialLoss x (fun i ↦ Y i ω)) (multinomialLossGrad x (fun i ↦ Y i ω))
      θDag' R A C kappaMult} := by
    have huniv : {ω | SatisfiesRSC (n := n) J U d pBlk w P_V'
        (multinomialLoss x (fun i ↦ Y i ω)) (multinomialLossGrad x (fun i ↦ Y i ω))
        θDag' R A C kappaMult} = Set.univ := Set.eq_univ_iff_forall.mpr fun ω ↦ by
      simp only [Set.mem_ofPred_eq]
      have hsub := satisfiesRSC_multinomial_const_one (A := 1) (C := 1) (α := α₀)
        hn hw_pos zero_le_one hα₀_le1 (hY_sum ω)
      have hθ' : θDag' = α₀ • H0_twoTwo := thetaDag_smul_H0_twoTwo (P_V := P_V') (Or.inr rfl) α₀
      rw [hθ']
      exact hsub
    rw [huniv, probReal_univ]; linarith
  have hlam_le_W : lam' * groupCompatibility (groupSupport J pBlk bDag) (fun g ↦ w g.1.1 g.2) ≤
      R * kappaMult / 6 := hlam'_eq ▸ hΨ_eq ▸ hlam_W_le
  have hlam_le_sqrt : lam' * Real.sqrt (SCard : ℝ) ≤ R * kappaMult / 6 := by
    rw [hSCard_eq, Nat.cast_one, Real.sqrt_one, mul_one, hlam'_eq]
    exact (le_mul_of_one_le_right hlam_pos.le hW_ge1).trans hlam_W_le
  have hcompat_W' : 96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) +
      (m : ℝ) / (n : ℝ))) 0 *
      groupCompatibility (groupSupport J pBlk bDag) (fun g ↦ w g.1.1 g.2) ^ 2 ≤ kappaMult := by
    rw [hG_eq, hm_eq, hΨ_eq]; exact hcompat_W
  have hcompat_sqrt : 96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) +
      (m : ℝ) / (n : ℝ))) 0 * (SCard : ℝ) ≤ kappaMult := by
    rw [hSCard_eq, Nat.cast_one, mul_one]
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hΨ_eq ▸ hW_ge1))).trans hcompat_W'
  have _ : Nonempty G := nonempty_assocGroup Nat.one_pos
  have hscore := probReal_multinomialScore_matrix_dualNorm_le (q := q) (d := d) (t := t) (m := 1)
    (n := n) (J := J) (U := U) (pBlk := pBlk) (x := x) (θDag := θDag) (Y := Y_nat)
    (w := fun _ _ ↦ 1) (C := C) (B := B) (B' := B') (xi := xi)
    (fun g ↦ by rw [interactionParamCount_twoTwo]; simp [pBlk])
    hn hK zero_lt_one (fun _ _ _ ↦ zero_lt_one) le_rfl le_rfl (by norm_num)
    (fun S _ ↦ isOrthonormalCols_interactionBasis hU₂ S)
    (fun i S hS j ↦ hasPredictorScaling_iff.mp (hasPredictorScaling_const_one (n := n)
      (w := fun _ _ ↦ (1 : ℝ)) (C := 1) (fun _ _ _ ↦ by norm_num)) i j S hS)
    hindep hlaw
  dsimp only at hscore
  let E_good : Set Ω := {ω | groupLassoDualNorm (G := G) (fun _ ↦ (1 : ℝ))
    (scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i))
      (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2}
  have hE_good_prob : 1 - Real.exp (-B' * (xi - 1) ^ 2 *
      ((m : ℝ) + Real.log (Fintype.card G : ℝ))) ≤ P.real E_good := by
    have hlam_rw : xi * B * C * (Real.sqrt (((1 : ℕ) : ℝ) / n) +
        Real.sqrt (Real.log (Fintype.card ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / n)) = lam := by
      dsimp [lam, u_n]; rw [show Fintype.card ({S // S ∈ assocSpace q d} × Fin t) = 3 from hG_eq]
      norm_num
    rw [hm_eq]
    change 1 - Real.exp (-B' * (xi - 1) ^ 2 * (((1 : ℕ) : ℝ) + Real.log (Fintype.card G : ℝ))) ≤
      P.real E_good
    rwa [hlam_rw] at hscore
  have hsub : {ω | ‖stackedBasis J U d * BHat ω - θDag'‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
      ‖embedBeta (BHat ω) - bDag‖ ≤ M_err * literalBound} ⊆ E_goodᶜ := by
    intro ω ⟨_, hle⟩ hω_good
    have hscore_ω : groupLassoDualNorm (G := {S // S ∈ assocSpace 2 1} × Fin 1)
        (fun _ ↦ (1 : ℝ)) (scoreBlockMatrix J₂ U₂ pBlk₁ (fun _ _ ↦ 1)
          (fun i ↦ softmaxProb ((α₀ • H0_twoTwo) *ᵥ (fun _ ↦ 1))) (fun i ↦ Y i ω)) ≤
        lam / 2 := by
      change groupLassoDualNorm (G := G) (fun _ ↦ (1 : ℝ))
        (scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i))
          (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2 at hω_good
      rwa [hθDag_eq] at hω_good
    let j₀ : Fin (∑ l, pBlk l) := ⟨0, by decide⟩
    let S₀_f : {S // S ∈ assocSpace 2 2} := ⟨{0}, mem_assocSpace.mpr (by decide)⟩
    let c₀_f : Fin (interactionParamCount J S₀_f.1) :=
      ⟨0, (interactionParamCount_twoTwo {0}).symm ▸ zero_lt_one⟩
    have hembed0 : embedBeta (BHat ω) ⟨S₀_f, c₀_f⟩ j₀ = 0 := by
      rw [embedBeta_apply]; split_ifs with hmem
      · exact bhat_zero_entry_of_isMinOn hn (hY_sum ω)
          hα₀_pos.le hlam_pos hW_ge2 le_rfl hscore_ω (hmin ω) j₀
      · exact False.elim (hmem (mem_assocSpace.mpr (by decide)))
    have hbDag_val : bDag ⟨S₀_f, c₀_f⟩ j₀ = α₀ := by
      change betaDag J₂ U₂ (identifiabilityProj (∏ k, J₂ k)) (α₀ • H0_twoTwo) ⟨S₀_f, c₀_f⟩ j₀ = α₀
      rw [betaDag_smul_H0_twoTwo_apply (Or.inr rfl)]
      split_ifs with h
      · rfl
      · exact False.elim (h rfl)
    have hentry := abs_entry_le_frobenius_norm (embedBeta (BHat ω) - bDag) ⟨S₀_f, c₀_f⟩ j₀
    rw [Matrix.sub_apply, hembed0, hbDag_val, zero_sub, abs_neg, abs_of_pos hα₀_pos] at hentry
    have hlit_eq : literalBound = (6 / kappaMult) * lam := by
      dsimp [literalBound, lam, u_n]; rw [hSCard_eq, hm_eq, hG_eq]; norm_num; ring
    have hlt_α₀ : M_err * literalBound < α₀ := by rw [hlit_eq]; dsimp [α₀, W]; linarith
    linarith
  have ⟨hprob_pos, hfail_prob⟩ := probReal_lt_one_sub_log_three P
    MeasurableSet.of_discrete.nullMeasurableSet hsub rfl rfl hm_eq hG_eq hE_good_prob
  exact ⟨hU₂, hn, fun j ↦ by fin_cases j; decide, hw_pos, zero_lt_one, zero_lt_one, hkappa_pos,
    le_rfl, le_rfl, by norm_num, fun _ _ _ ↦ rfl, hY_sum, hx_sc, hindep, hlaw, hrsc_prob,
    fun ω ↦ hlam'_eq ▸ hmin ω, hd_le, hlam_le_sqrt, hlam_le_W, hcompat_sqrt, hcompat_W',
    hSCard_eq, hprob_pos, hfail_prob⟩

end Erratum2

end Papers.arxiv_2410_04356
