module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.TaskFeatureLinearTerms

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quadratic Signal Expectation for Task-Feature Alignment

Evaluates the signal fourth-moment expectations `(a) = E[(βᵀ W Xᵀ X β)²]` and
`(b) = E[(gᵀ W Xᵀ X β)²]` and combines them into `integral_tfa_signal_quad` for
`IsTfaLinearData` (`app/proof_feature.tex` lines 86–141).

## Main declarations

* `Papers.arxiv_2407_10005.integral_tfa_signal_quad`: exact closed form
  `α² * tfaB1True n d α * traceN1 W + (α² * tfaB2True n d α + tfaB3True n d α) * traceN2 W`.

## Source correspondence

* `app/proof_feature.tex`: lines 86–141 (terms `(a)` and `(b)`).

## Formalization Notes

* Uses the repaired fourth cross-moment identity (`tfaB1True`, `tfaB2True`) and the consistent
  `α⁰` term `n(d + n + 1)` in `tfaB3True` (`app/proof_feature.tex:140`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_10005

section TfaSignalQuad

/-! ### 1. Signal term `(a)`: `E[(βᵀ W Xᵀ X β)²]` -/

private def tfaSigAOut {d : ℕ} (n : ℕ) (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n : ℝ) * (α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
    5 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
    α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) +
    (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) +
    2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2)) +
  ((n : ℝ) * ((n : ℝ) - 1) *
    (α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
      2 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
      (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2))

private lemma integral_tfa_signal_a_inner {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μG := Measure.pi fun _ : Fin n ↦ μE
    (∫ G : Fin n → EuclideanSpace ℝ (Fin d),
      (β₀.ofLp ⬝ᵥ (W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ^ 2 ∂μG) =
      tfaSigAOut n α W β₀ := by
  intro μE μG
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun g' ↦
    (α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ g'.ofLp) *
      (α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (Wᵀ.mulVec β₀.ofLp) ⬝ᵥ g'.ofLp)
  have hq_meas : Measurable q :=
    (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (EuclideanSpace.proj k).continuous.measurable)).mul
      (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (EuclideanSpace.proj k).continuous.measurable))
  have hq_mem4 : MemLp q 4 μE := by
    have hm1 : MemLp (fun g' : EuclideanSpace ℝ (Fin d) ↦
        α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ g'.ofLp) 8 μE :=
      (memLp_const _).add (memLp_dot_stdG β₀.ofLp 8 (by simp))
    have hm2 : MemLp (fun g' : EuclideanSpace ℝ (Fin d) ↦
        α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (Wᵀ.mulVec β₀.ofLp) ⬝ᵥ g'.ofLp) 8 μE :=
      (memLp_const _).add (memLp_dot_stdG (Wᵀ.mulVec β₀.ofLp) 8 (by simp))
    exact hm1.fun_mul hm2 (r := 4) (hpqr := holderTriple_eight_eight_four)
  have hexp (G : Fin n → EuclideanSpace ℝ (Fin d)) :
      (β₀.ofLp ⬝ᵥ (W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, q (G i) * q (G j) := by
    have hlin : β₀.ofLp ⬝ᵥ (W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
          Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp =
        ∑ i : Fin n, q (G i) := by
      rw [gram_mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]; dsimp [q]
      have hrow_of : (Matrix.of fun j k ↦ α * β₀ k + G j k) i = α • β₀.ofLp + (G i).ofLp := rfl
      rw [hrow_of]
      have h1 : (α • β₀.ofLp + (G i).ofLp) ⬝ᵥ β₀.ofLp =
          α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ (G i).ofLp := by
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (G i).ofLp]
      have h2 : β₀.ofLp ⬝ᵥ W.mulVec (α • β₀.ofLp + (G i).ofLp) =
          α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (Wᵀ.mulVec β₀.ofLp) ⬝ᵥ (G i).ofLp := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul, dot_W_mulVec W β₀.ofLp (G i).ofLp]
      rw [h1, h2]
    rw [hlin, sq, Finset.sum_mul_sum]
  have hij_int (i j : Fin n) : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
      q (G i) * q (G j)) μG :=
    ((hq_mem4.mono_exponent (p := 2) (by norm_num)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).integrable_mul
      ((hq_mem4.mono_exponent (p := 2) (by norm_num)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μE) j))
  let D : ℝ := α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
    5 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
    α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) +
    (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) +
    2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2
  let O : ℝ := α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
    2 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
    (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2
  have hterm (i j : Fin n) :
      (∫ G : Fin n → EuclideanSpace ℝ (Fin d), q (G i) * q (G j) ∂μG) =
        if i = j then D else O := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have heq : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), q (G i) * q (G i) ∂μG) =
          ∫ g' : EuclideanSpace ℝ (Fin d), q g' ^ 2 ∂μE := by
        simp_rw [← sq]
        exact tfa_integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μE) i)
          (hq_meas.pow_const 2).aestronglyMeasurable
      rw [heq]
      dsimp [q, μE]
      simp_rw [mul_pow]
      rw [integral_affSq_mul_affSq_stdG, wt_mulVec_dot_wt_mulVec,
        dotProduct_comm β₀.ofLp (Wᵀ.mulVec β₀.ofLp), ← dot_W_mulVec W β₀.ofLp β₀.ofLp]
      dsimp [D]; ring
    · simp only [hij, ↓reduceIte]
      have hind : IndepFun (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦ G i)
          (fun G ↦ G j) μG := (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun hij
      have hmul : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), q (G i) * q (G j) ∂μG) =
          (∫ G, q (G i) ∂μG) * (∫ G, q (G j) ∂μG) :=
        (hind.comp hq_meas hq_meas).integral_fun_mul_eq_mul_integral
          (hq_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
          (hq_meas.comp (measurable_pi_apply j)).aestronglyMeasurable
      have hsingle (r : Fin n) : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), q (G r) ∂μG) =
          (α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) + 1) * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) := by
        rw [tfa_integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μE) r)
          hq_meas.aestronglyMeasurable]
        dsimp [q, μE]
        rw [integral_affDot_mul_affDot_stdG, dotProduct_comm β₀.ofLp (Wᵀ.mulVec β₀.ofLp),
          ← dot_W_mulVec W β₀.ofLp β₀.ofLp]; ring
      rw [hmul, hsingle i, hsingle j]; dsimp [O]; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
  have hrow (i : Fin n) : (∫ G : Fin n → EuclideanSpace ℝ (Fin d),
      ∑ j : Fin n, q (G i) * q (G j) ∂μG) = D + ((n : ℝ) - 1) * O := by
    rw [integral_finsetSum _ fun j _ ↦ hij_int i j]
    simp_rw [hterm i]
    have heq : (fun j : Fin n ↦ if i = j then D else O) =
        fun j ↦ O + if i = j then D - O else 0 := funext fun j ↦ by split_ifs <;> ring
    rw [heq, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [D, O, tfaSigAOut]; ring

private lemma tfaSigAOut_eq {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    tfaSigAOut n α W β₀ =
      ((n : ℝ) ^ 2 * α ^ 4) * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        ((n : ℝ) * α ^ 2 * (2 * n + 3)) *
          ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp)) +
        ((n : ℝ) * α ^ 2) * ((β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        (n : ℝ) * ((β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp)) +
        ((n : ℝ) * (n + 1)) * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 := by
  dsimp [tfaSigAOut]; ring

private lemma integrable_quad_sq_mul_norm_pow4_stdG {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 * (u.ofLp ⬝ᵥ u.ofLp) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmW : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ W.mulVec u.ofLp) 4 μE :=
    memLp_quad_matrix_stdG W
  have hmW2 : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2) 2 μE := by
    simpa [sq] using hmW.fun_mul hmW (r := 2) (hpqr := holderTriple_four_four_two)
  have hmN : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ u.ofLp) 8 μE :=
    memLp_normSq_stdG
  have hmN2 : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ u.ofLp) ^ 2) 4 μE := by
    simpa [sq] using hmN.fun_mul hmN (r := 4) (hpqr := holderTriple_eight_eight_four)
  exact hmW2.integrable_mul (hmN2.mono_exponent (p := 2) (by norm_num))

private lemma integrable_quad_sq_mul_norm_sq_stdG {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 * (u.ofLp ⬝ᵥ u.ofLp))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmW : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ W.mulVec u.ofLp) 4 μE :=
    memLp_quad_matrix_stdG W
  have hmW2 : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2) 2 μE := by
    simpa [sq] using hmW.fun_mul hmW (r := 2) (hpqr := holderTriple_four_four_two)
  have hmN : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ u.ofLp) 8 μE :=
    memLp_normSq_stdG
  exact hmW2.integrable_mul (hmN.mono_exponent (p := 2) (by norm_num))

private lemma integrable_quad_mul_norm_pow4_stdG {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ A.mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmA : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ A.mulVec u.ofLp) 4 μE :=
    memLp_quad_matrix_stdG A
  have hmN : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ u.ofLp) 8 μE :=
    memLp_normSq_stdG
  have hmN2 : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ u.ofLp) ^ 2) 4 μE := by
    simpa [sq] using hmN.fun_mul hmN (r := 4) (hpqr := holderTriple_eight_eight_four)
  exact (hmA.mono_exponent (p := 2) (by norm_num)).integrable_mul
    (hmN2.mono_exponent (p := 2) (by norm_num))

private lemma integrable_tfaSigAOut {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦ tfaSigAOut n α W β₀)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have h1 := integrable_quad_sq_mul_norm_pow4_stdG W
  have h2 := integrable_quad_sq_mul_norm_sq_stdG W
  have h3 := integrable_quad_mul_norm_pow4_stdG (W * Wᵀ)
  have h4 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp)) μE := by
    simpa [Matrix.one_mulVec] using integrable_quad_mul_quad_stdGaussian (W * Wᵀ) 1
  have h5 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2) μE := by
    simpa [sq] using integrable_quad_mul_quad_stdGaussian W W
  simp_rw [tfaSigAOut_eq]
  exact (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
    (h4.const_mul _) |>.add (h5.const_mul _)

private lemma integral_tfa_signal_a_outer {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ β₀ : EuclideanSpace ℝ (Fin d), tfaSigAOut n α W β₀
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      tfaB1True n d α * traceN1 W + tfaB2True n d α * traceN2 W := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have h1 := integrable_quad_sq_mul_norm_pow4_stdG W
  have h2 := integrable_quad_sq_mul_norm_sq_stdG W
  have h3 := integrable_quad_mul_norm_pow4_stdG (W * Wᵀ)
  have h4 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp)) μE := by
    simpa [Matrix.one_mulVec] using integrable_quad_mul_quad_stdGaussian (W * Wᵀ) 1
  have h5 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2) μE := by
    simpa [sq] using integrable_quad_mul_quad_stdGaussian W W
  let c1 : ℝ := (n : ℝ) ^ 2 * α ^ 4
  let c2 : ℝ := (n : ℝ) * α ^ 2 * (2 * n + 3)
  let c3 : ℝ := (n : ℝ) * α ^ 2
  let c4 : ℝ := n
  let c5 : ℝ := (n : ℝ) * (n + 1)
  simp_rw [tfaSigAOut_eq]
  have hsum12 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        c2 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp))) μE :=
    (h1.const_mul c1).add (h2.const_mul c2)
  have hsum123 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        c2 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp)) +
        c3 * ((β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2)) μE :=
    hsum12.add (h3.const_mul c3)
  have hsum1234 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        c2 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp)) +
        c3 * ((β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        c4 * ((β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp))) μE :=
    hsum123.add (h4.const_mul c4)
  dsimp only [μE] at h1 h2 h3 h4 h5 hsum12 hsum123 hsum1234 ⊢
  rw [integral_add hsum1234 (h5.const_mul c5), integral_add hsum123 (h4.const_mul c4),
    integral_add hsum12 (h3.const_mul c3), integral_add (h1.const_mul c1) (h2.const_mul c2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_quad_sq_norm_pow_four_stdGaussian, integral_quad_sq_norm_sq_stdGaussian,
    integral_quad_norm_pow_four_stdGaussian,
    show (∫ u : EuclideanSpace ℝ (Fin d),
        (u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = (d + 2 : ℝ) * (W * Wᵀ).trace by
      simpa [Matrix.one_mulVec] using integral_quad_mul_quad_stdGaussian (W * Wᵀ) 1,
    integral_quad_sq_stdGaussian]
  rw [tfaB1True_def, tfaB2True_def, traceN2_def]; dsimp [c1, c2, c3, c4, c5]; ring

/-! ### 2. Signal term `(b)`: `E[(gᵀ W Xᵀ X β)²]` and full signal quadratic term -/

private def tfaSigBOut {d : ℕ} (n : ℕ) (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n : ℝ) * (α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
    5 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
    α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * traceN2 W +
    (β₀.ofLp ⬝ᵥ β₀.ofLp) * traceN2 W +
    2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp))) +
  ((n : ℝ) * ((n : ℝ) - 1) *
    (α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
      2 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
      (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp)))

private lemma integral_tfa_signal_b_inner {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μG := Measure.pi fun _ : Fin n ↦ μE
    (∫ G : Fin n → EuclideanSpace ℝ (Fin d),
      ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ⬝ᵥ
      ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ∂μG) =
      tfaSigBOut n α W β₀ := by
  intro μE μG
  let r : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun g' k ↦
    (α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ g'.ofLp) *
      (α * (W.mulVec β₀.ofLp k) + (W k) ⬝ᵥ g'.ofLp)
  have hr_meas (k : Fin d) : Measurable (fun g' ↦ r g' k) :=
    (measurable_const.add (Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul (EuclideanSpace.proj l).continuous.measurable)).mul
      (measurable_const.add (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul (EuclideanSpace.proj l).continuous.measurable))
  have hr_mem (k : Fin d) : MemLp (fun g' ↦ r g' k) 4 μE := by
    have hm1 : MemLp (fun g' : EuclideanSpace ℝ (Fin d) ↦
        α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ g'.ofLp) 8 μE :=
      (memLp_const _).add (memLp_dot_stdG β₀.ofLp 8 (by simp))
    have hm2 : MemLp (fun g' : EuclideanSpace ℝ (Fin d) ↦
        α * (W.mulVec β₀.ofLp k) + (W k) ⬝ᵥ g'.ofLp) 8 μE :=
      (memLp_const _).add (memLp_dot_stdG (W k) 8 (by simp))
    exact hm1.fun_mul hm2 (r := 4) (hpqr := holderTriple_eight_eight_four)
  have hvec (G : Fin n → EuclideanSpace ℝ (Fin d)) :
      (W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp =
        ∑ i : Fin n, r (G i) := by
    rw [gram_mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext k
    have hrow_of : (Matrix.of fun j m ↦ α * β₀ m + G j m) i = α • β₀.ofLp + (G i).ofLp := rfl
    rw [hrow_of]
    have h1 : (α • β₀.ofLp + (G i).ofLp) ⬝ᵥ β₀.ofLp =
        α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ (G i).ofLp := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (G i).ofLp]
    have h2 : W.mulVec (α • β₀.ofLp + (G i).ofLp) k =
        α * (W.mulVec β₀.ofLp k) + (W k) ⬝ᵥ (G i).ofLp := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
    change ((α • β₀.ofLp + (G i).ofLp) ⬝ᵥ β₀.ofLp) *
        (W.mulVec (α • β₀.ofLp + (G i).ofLp) k) = r (G i) k
    rw [h1, h2]
  have hexp (G : Fin n → EuclideanSpace ℝ (Fin d)) :
      ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ⬝ᵥ
      ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, r (G i) k * r (G j) k := by
    rw [hvec, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  have hijk_int (i j : Fin n) (k : Fin d) : Integrable
      (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦ r (G i) k * r (G j) k) μG :=
    (((hr_mem k).mono_exponent (p := 2) (by norm_num)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).integrable_mul
      (((hr_mem k).mono_exponent (p := 2) (by norm_num)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μE) j))
  let D : ℝ := α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
    5 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
    α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * traceN2 W +
    (β₀.ofLp ⬝ᵥ β₀.ofLp) * traceN2 W +
    2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp)
  let O : ℝ := α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
    2 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
    (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp)
  have hW_dot (k : Fin d) : β₀.ofLp ⬝ᵥ W k = W.mulVec β₀.ofLp k := by
    rw [dotProduct_comm]; rfl
  have hsum_W_dot : (∑ k : Fin d, (W.mulVec β₀.ofLp k) ^ 2) =
      β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp := by
    calc ∑ k : Fin d, (W.mulVec β₀.ofLp k) ^ 2
        = W.mulVec β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp := by simp [dotProduct, sq]
      _ = β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp := w_mulVec_dot_w_mulVec W β₀.ofLp
  have hsum_rows : (∑ k : Fin d, W k ⬝ᵥ W k) = traceN2 W := by
    simp [traceN2_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct]
  have hterm (i j : Fin n) :
      (∫ G : Fin n → EuclideanSpace ℝ (Fin d), ∑ k : Fin d, r (G i) k * r (G j) k ∂μG) =
        if i = j then D else O := by
    rw [integral_finsetSum _ fun k _ ↦ hijk_int i j k]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hk (k : Fin d) :
          (∫ G : Fin n → EuclideanSpace ℝ (Fin d), r (G i) k * r (G i) k ∂μG) =
            (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) ^ 2 * (α * W.mulVec β₀.ofLp k) ^ 2 +
            (α * W.mulVec β₀.ofLp k) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) +
            (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) ^ 2 * (W k ⬝ᵥ W k) +
            4 * (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) * (α * W.mulVec β₀.ofLp k) * (W.mulVec β₀.ofLp k) +
            (β₀.ofLp ⬝ᵥ β₀.ofLp) * (W k ⬝ᵥ W k) + 2 * (W.mulVec β₀.ofLp k) ^ 2 := by
        have heq : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), r (G i) k * r (G i) k ∂μG) =
            ∫ g' : EuclideanSpace ℝ (Fin d), (r g' k) ^ 2 ∂μE := by
          simp_rw [← sq]
          exact tfa_integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μE) i)
            ((hr_meas k).pow_const 2).aestronglyMeasurable
        rw [heq]; dsimp [r, μE]; simp_rw [mul_pow]
        rw [integral_affSq_mul_affSq_stdG, hW_dot]; ring
      simp_rw [hk, Finset.sum_add_distrib]
      have s1 : (∑ k : Fin d, (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) ^ 2 *
          (α * W.mulVec β₀.ofLp k) ^ 2) =
          α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) := by
        have hp : ∀ k : Fin d, (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) ^ 2 *
            (α * W.mulVec β₀.ofLp k) ^ 2 =
            α ^ 4 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * (W.mulVec β₀.ofLp k) ^ 2 := fun _ ↦ by ring
        simp_rw [hp, ← Finset.mul_sum, hsum_W_dot]
      have s2 : (∑ k : Fin d, (α * W.mulVec β₀.ofLp k) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp)) =
          α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) := by
        have hp : ∀ k : Fin d, (α * W.mulVec β₀.ofLp k) ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) =
            α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (W.mulVec β₀.ofLp k) ^ 2 := fun _ ↦ by ring
        simp_rw [hp, ← Finset.mul_sum, hsum_W_dot]
      have s3 : (∑ k : Fin d, (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) ^ 2 * (W k ⬝ᵥ W k)) =
          α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 * traceN2 W := by
        rw [← Finset.mul_sum, hsum_rows]; ring
      have s4 : (∑ k : Fin d, 4 * (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) *
          (α * W.mulVec β₀.ofLp k) * (W.mulVec β₀.ofLp k)) =
          4 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) := by
        have hp : ∀ k : Fin d, 4 * (α * (β₀.ofLp ⬝ᵥ β₀.ofLp)) * (α * W.mulVec β₀.ofLp k) *
            (W.mulVec β₀.ofLp k) =
            4 * α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) * (W.mulVec β₀.ofLp k) ^ 2 := fun _ ↦ by ring
        simp_rw [hp, ← Finset.mul_sum, hsum_W_dot]
      have s5 : (∑ k : Fin d, (β₀.ofLp ⬝ᵥ β₀.ofLp) * (W k ⬝ᵥ W k)) =
          (β₀.ofLp ⬝ᵥ β₀.ofLp) * traceN2 W := by rw [← Finset.mul_sum, hsum_rows]
      have s6 : (∑ k : Fin d, 2 * (W.mulVec β₀.ofLp k) ^ 2) =
          2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) := by rw [← Finset.mul_sum, hsum_W_dot]
      rw [s1, s2, s3, s4, s5, s6]; dsimp [D]; ring
    · simp only [hij, ↓reduceIte]
      have hind : IndepFun (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦ G i)
          (fun G ↦ G j) μG := (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun hij
      have hk (k : Fin d) :
          (∫ G : Fin n → EuclideanSpace ℝ (Fin d), r (G i) k * r (G j) k ∂μG) =
            (α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) + 1) ^ 2 * (W.mulVec β₀.ofLp k) ^ 2 := by
        have hmul : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), r (G i) k * r (G j) k ∂μG) =
            (∫ G, r (G i) k ∂μG) * (∫ G, r (G j) k ∂μG) :=
          (hind.comp (hr_meas k) (hr_meas k)).integral_fun_mul_eq_mul_integral
            ((hr_meas k).comp (measurable_pi_apply i)).aestronglyMeasurable
            ((hr_meas k).comp (measurable_pi_apply j)).aestronglyMeasurable
        have hsingle (m : Fin n) : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), r (G m) k ∂μG) =
            (α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) + 1) * W.mulVec β₀.ofLp k := by
          rw [tfa_integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μE) m)
            (hr_meas k).aestronglyMeasurable]
          dsimp [r, μE]
          rw [integral_affDot_mul_affDot_stdG, hW_dot]; ring
        rw [hmul, hsingle i, hsingle j]; ring
      simp_rw [hk, ← Finset.mul_sum, hsum_W_dot]; dsimp [O]; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hijk_int i j k]
  have hrow (i : Fin n) : (∫ G : Fin n → EuclideanSpace ℝ (Fin d),
      ∑ j : Fin n, ∑ k : Fin d, r (G i) k * r (G j) k ∂μG) = D + ((n : ℝ) - 1) * O := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hijk_int i j k]
    simp_rw [hterm i]
    have heq : (fun j : Fin n ↦ if i = j then D else O) =
        fun j ↦ O + if i = j then D - O else 0 := funext fun j ↦ by split_ifs <;> ring
    rw [heq, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [D, O, tfaSigBOut]; ring

private lemma tfaSigBOut_eq {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    tfaSigBOut n α W β₀ =
      ((n : ℝ) ^ 2 * α ^ 4) * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) *
          (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        ((n : ℝ) * α ^ 2 * (2 * n + 3)) * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) *
          (β₀.ofLp ⬝ᵥ β₀.ofLp)) +
        ((n : ℝ) * α ^ 2 * traceN2 W) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 +
        ((n : ℝ) * traceN2 W) * (β₀.ofLp ⬝ᵥ β₀.ofLp) +
        ((n : ℝ) * (n + 1)) * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) := by
  dsimp [tfaSigBOut]; ring

private lemma integrable_tfaSigBOut {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦ tfaSigBOut n α W β₀)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have h1 := integrable_quad_mul_norm_pow4_stdG (Wᵀ * W)
  have h2 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ (Wᵀ * W).mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp)) μE := by
    simpa [Matrix.one_mulVec] using integrable_quad_mul_quad_stdGaussian (Wᵀ * W) 1
  have h3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ u.ofLp) ^ 2) μE := by
    simpa [Matrix.one_mulVec, sq] using integrable_quad_mul_quad_stdGaussian (d := d) 1 1
  have h4 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ u.ofLp) μE := by
    simpa [Matrix.one_mulVec] using integrable_quad_stdGaussian (d := d) 1
  have h5 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      u.ofLp ⬝ᵥ (Wᵀ * W).mulVec u.ofLp) μE := integrable_quad_stdGaussian (Wᵀ * W)
  simp_rw [tfaSigBOut_eq]
  exact (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
    (h4.const_mul _) |>.add (h5.const_mul _)

private lemma integral_tfa_signal_b_outer {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ β₀ : EuclideanSpace ℝ (Fin d), tfaSigBOut n α W β₀
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      tfaB3True n d α * traceN2 W := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have h1 := integrable_quad_mul_norm_pow4_stdG (Wᵀ * W)
  have h2 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ (Wᵀ * W).mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp)) μE := by
    simpa [Matrix.one_mulVec] using integrable_quad_mul_quad_stdGaussian (Wᵀ * W) 1
  have h3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ u.ofLp) ^ 2) μE := by
    simpa [Matrix.one_mulVec, sq] using integrable_quad_mul_quad_stdGaussian (d := d) 1 1
  have h4 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ u.ofLp) μE := by
    simpa [Matrix.one_mulVec] using integrable_quad_stdGaussian (d := d) 1
  have h5 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      u.ofLp ⬝ᵥ (Wᵀ * W).mulVec u.ofLp) μE := integrable_quad_stdGaussian (Wᵀ * W)
  let c1 : ℝ := (n : ℝ) ^ 2 * α ^ 4
  let c2 : ℝ := (n : ℝ) * α ^ 2 * (2 * n + 3)
  let c3 : ℝ := (n : ℝ) * α ^ 2 * traceN2 W
  let c4 : ℝ := (n : ℝ) * traceN2 W
  let c5 : ℝ := (n : ℝ) * (n + 1)
  simp_rw [tfaSigBOut_eq]
  have hsum12 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        c2 * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp))) μE :=
    (h1.const_mul c1).add (h2.const_mul c2)
  have hsum123 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        c2 * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp)) +
        c3 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) μE :=
    hsum12.add (h3.const_mul c3)
  have hsum1234 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) +
        c2 * ((β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp)) +
        c3 * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2 + c4 * (β₀.ofLp ⬝ᵥ β₀.ofLp)) μE :=
    hsum123.add (h4.const_mul c4)
  dsimp only [μE] at h1 h2 h3 h4 h5 hsum12 hsum123 hsum1234 ⊢
  have hI3 : (∫ u : EuclideanSpace ℝ (Fin d), (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = (d : ℝ) * (d + 2 : ℝ) := by
    have hq := integral_quad_sq_stdGaussian (1 : Matrix (Fin d) (Fin d) ℝ)
    simp only [Matrix.one_mulVec, traceN1_def, Matrix.trace_one, Fintype.card_fin, Matrix.mul_one,
      Matrix.transpose_one] at hq
    rw [hq]; ring
  have hI4 : (∫ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ u.ofLp
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
    simpa [Matrix.one_mulVec, Matrix.trace_one] using
      integral_quad_stdGaussian (1 : Matrix (Fin d) (Fin d) ℝ)
  rw [integral_add hsum1234 (h5.const_mul c5), integral_add hsum123 (h4.const_mul c4),
    integral_add hsum12 (h3.const_mul c3), integral_add (h1.const_mul c1) (h2.const_mul c2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_quad_norm_pow_four_stdGaussian,
    show (∫ u : EuclideanSpace ℝ (Fin d),
        (u.ofLp ⬝ᵥ (Wᵀ * W).mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = (d + 2 : ℝ) * (Wᵀ * W).trace by
      simpa [Matrix.one_mulVec] using integral_quad_mul_quad_stdGaussian (Wᵀ * W) 1,
    hI3, hI4, integral_quad_stdGaussian, Matrix.trace_mul_comm Wᵀ W, ← traceN2_def]
  rw [tfaB3True_def]; dsimp [c1, c2, c3, c4, c5]; ring

private def tfaSigQuadU {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (p : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ)) : ℝ :=
  (p.1.2.1 ⬝ᵥ (W * p.1.1ᵀ * p.1.1).mulVec p.1.2.2) ^ 2

private def tfaSigQuadV {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) : ℝ :=
  ((fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ (W *
    (Matrix.of fun i k ↦ α * s.1 k + s.2.2 i k)ᵀ *
    (Matrix.of fun i k ↦ α * s.1 k + s.2.2 i k)).mulVec s.1.ofLp) ^ 2

private lemma integral_tfa_signal_mid {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)),
      tfaSigQuadV α W (β₀, p)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))) =
      α ^ 2 * tfaSigAOut n α W β₀ + tfaSigBOut n α W β₀ := by
  dsimp only [tfaSigQuadV]
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μG := Measure.pi fun _ : Fin n ↦ μE
  have hm_Xp : ∀ i k, MemLp (fun p : EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * β₀ k + p.2 i k) 8 (μE.prod μG) := fun i k ↦
    (memLp_const (α * β₀ k)).add
      (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).comp_measurePreserving
        measurePreserving_snd)
  have hm_xp : ∀ k, MemLp (fun p : EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * β₀ k + p.1 k) 8 (μE.prod μG) := fun k ↦
    (memLp_const (α * β₀ k)).add
      ((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving measurePreserving_fst)
  have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ((fun k ↦ α * β₀ k + p.1 k) ⬝ᵥ (W *
        (Matrix.of fun i k ↦ α * β₀ k + p.2 i k)ᵀ *
        (Matrix.of fun i k ↦ α * β₀ k + p.2 i k)).mulVec β₀.ofLp) ^ 2) (μE.prod μG) :=
    (memLp_two_quad_gram_mul hm_Xp hm_xp (fun k ↦ memLp_const (β₀ k)) W).integrable_sq
  change (∫ p, _ ∂(μE.prod μG)) = _
  rw [integral_prod_symm _ hp_int]
  have hg_int (G : Fin n → EuclideanSpace ℝ (Fin d)) :
      (∫ g : EuclideanSpace ℝ (Fin d),
        ((fun k ↦ α * β₀ k + g k) ⬝ᵥ (W *
          (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
          (Matrix.of fun i k ↦ α * β₀ k + G i k)).mulVec β₀.ofLp) ^ 2 ∂μE) =
        α ^ 2 * (β₀.ofLp ⬝ᵥ (W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
          Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ^ 2 +
        ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
          Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ⬝ᵥ
        ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
          Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) := by
    let z : Fin d → ℝ := (W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
      Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp
    have hdot (g : EuclideanSpace ℝ (Fin d)) :
        ((fun k ↦ α * β₀ k + g k) ⬝ᵥ z) ^ 2 =
          (α * (β₀.ofLp ⬝ᵥ z) + z ⬝ᵥ g.ofLp) * (α * (β₀.ofLp ⬝ᵥ z) + z ⬝ᵥ g.ofLp) := by
      have hsum : (fun k ↦ α * β₀ k + g k) ⬝ᵥ z = α * (β₀.ofLp ⬝ᵥ z) + z ⬝ᵥ g.ofLp := by
        simp only [dotProduct, add_mul, Finset.sum_add_distrib]
        simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (g.ofLp _)]
      rw [hsum, sq]
    change (∫ g : EuclideanSpace ℝ (Fin d), ((fun k ↦ α * β₀ k + g k) ⬝ᵥ z) ^ 2 ∂μE) = _
    simp_rw [hdot]; dsimp only [μE]; rw [integral_affDot_mul_affDot_stdG]; ring
  have hm_XG : ∀ i k, MemLp (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
      α * β₀ k + G i k) 8 μG := fun i k ↦
    (memLp_const _).add ((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ μE) i))
  have ha_G : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
      α ^ 2 * (β₀.ofLp ⬝ᵥ (W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ^ 2) μG :=
    (memLp_two_quad_gram_mul hm_XG (fun k ↦ memLp_const (β₀ k))
      (fun k ↦ memLp_const (β₀ k)) W).integrable_sq.const_mul _
  have hb_G : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ⬝ᵥ
      ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
        Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp)) μG := by
    have he_int (k : Fin d) : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((fun m ↦ if m = k then (1 : ℝ) else 0) ⬝ᵥ
          (W * (Matrix.of fun i m ↦ α * β₀ m + G i m)ᵀ *
            Matrix.of fun i m ↦ α * β₀ m + G i m).mulVec β₀.ofLp) ^ 2) μG :=
      (memLp_two_quad_gram_mul hm_XG (fun m ↦ memLp_const (if m = k then 1 else 0))
        (fun m ↦ memLp_const (β₀ m)) W).integrable_sq
    have hrew (G : Fin n → EuclideanSpace ℝ (Fin d)) :
        ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
          Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) ⬝ᵥ
        ((W * (Matrix.of fun i k ↦ α * β₀ k + G i k)ᵀ *
          Matrix.of fun i k ↦ α * β₀ k + G i k).mulVec β₀.ofLp) =
          ∑ k : Fin d, ((fun m ↦ if m = k then (1 : ℝ) else 0) ⬝ᵥ
            (W * (Matrix.of fun i m ↦ α * β₀ m + G i m)ᵀ *
              Matrix.of fun i m ↦ α * β₀ m + G i m).mulVec β₀.ofLp) ^ 2 := by
      simp [dotProduct, sq]
    simp_rw [hrew]
    exact integrable_finsetSum _ fun k _ ↦ he_int k
  simp_rw [hg_int]
  rw [integral_add ha_G hb_G, integral_const_mul,
    integral_tfa_signal_a_inner α W β₀, integral_tfa_signal_b_inner α W β₀]

private lemma integral_tfa_signal_outer_comb {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ β₀ : EuclideanSpace ℝ (Fin d), (α ^ 2 * tfaSigAOut n α W β₀ + tfaSigBOut n α W β₀)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      α ^ 2 * tfaB1True n d α * traceN1 W +
        (α ^ 2 * tfaB2True n d α + tfaB3True n d α) * traceN2 W := by
  rw [integral_add ((integrable_tfaSigAOut α W).const_mul (α ^ 2)) (integrable_tfaSigBOut α W),
    integral_const_mul, integral_tfa_signal_a_outer α W, integral_tfa_signal_b_outer α W]
  ring

private lemma measurable_tfa_signal_quad_U {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (tfaSigQuadU (n := n) W) := by
  unfold tfaSigQuadU
  exact (Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
      (Finset.measurable_sum Finset.univ fun m _ ↦
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
            (measurable_matrix_entry measurable_fst.fst i l)).mul
            (measurable_matrix_entry measurable_fst.fst i m)).mul
          ((measurable_pi_apply m).comp measurable_fst.snd.snd))).pow_const 2

private lemma integrable_tfa_signal_quad_V {n d : ℕ} (α : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (tfaSigQuadV (n := n) α W) (tfaLatentDataLaw n d) := by
  unfold tfaSigQuadV
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hm_β : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ s.1 k) 8 (tfaLatentDataLaw n d) := fun k ↦ by
    rw [tfaLatentDataLaw_def]
    exact (memLp_coord_stdG k 8 (by simp)).comp_measurePreserving measurePreserving_fst
  have hm_x : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * s.1 k + s.2.1 k) 8 (tfaLatentDataLaw n d) :=
    fun k ↦ by
      rw [tfaLatentDataLaw_def]
      exact (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
        measurePreserving_fst).const_mul α).add
        (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
          measurePreserving_fst).comp_measurePreserving measurePreserving_snd)
  have hm_X : ∀ i k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * s.1 k + s.2.2 i k) 8 (tfaLatentDataLaw n d) :=
    fun i k ↦ by
      rw [tfaLatentDataLaw_def]
      exact (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
        measurePreserving_fst).const_mul α).add
        ((((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).comp_measurePreserving
          measurePreserving_snd).comp_measurePreserving measurePreserving_snd)
  exact (memLp_two_quad_gram_mul hm_X hm_x hm_β W).integrable_sq

/-- Exact closed form of the signal quadratic expectation `E[(xᵀ W Xᵀ X β)²]` under
`IsTfaLinearData`:
$$\mathbb{E}\big[(x^\top W X^\top X \beta)^2\big]
= \alpha^2 B_1^{\mathrm{true}} N_1(W) + (\alpha^2 B_2^{\mathrm{true}} + B_3^{\mathrm{true}})
N_2(W).$$ -/
theorem integral_tfa_signal_quad {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) =
      α ^ 2 * tfaB1True n d α * traceN1 W +
        (α ^ 2 * tfaB2True n d α + tfaB3True n d α) * traceN2 W := by
  have hU : Measurable (tfaSigQuadU (n := n) W) := measurable_tfa_signal_quad_U W
  have hV_int : Integrable (tfaSigQuadV (n := n) α W) (tfaLatentDataLaw n d) :=
    integrable_tfa_signal_quad_V α W
  have hrew : (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2) =
      fun ω ↦ tfaSigQuadU W ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) := by
    ext ω; simp only [tfaSigQuadU]
  have hcomp : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦
      tfaSigQuadU W (Prod.map (tfaSignalMap α) id q)) = fun q ↦ tfaSigQuadV α W q.1 := by
    ext q; simp only [tfaSigQuadU, tfaSigQuadV, Prod.map_fst, tfaSignalMap_def]
  have h1 : (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) =
      ∫ s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)), tfaSigQuadV α W s ∂tfaLatentDataLaw n d := by
    rw [hrew, integral_tfa_obs h_tfa hU, hcomp, tfaCanonicalMeasure_def,
      tfa_integral_comp_mp
        (measurePreserving_fst (μ := tfaLatentDataLaw n d) (ν := tfaNoiseLaw n σ))
        hV_int.aestronglyMeasurable]
  rw [h1, tfaLatentDataLaw_def, integral_prod _ hV_int,
    integral_congr_ae (ae_of_all _ (integral_tfa_signal_mid α W))]
  exact integral_tfa_signal_outer_comb α W

end TfaSignalQuad

end Papers.arxiv_2407_10005
