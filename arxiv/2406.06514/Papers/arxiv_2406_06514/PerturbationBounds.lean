module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v2),
   https://arxiv.org/abs/2406.06514v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06514.PosteriorAnalysis

/-!
# Posterior Perturbation Bounds and Repaired Proposition 2 Helpers

Formalization of the deterministic Proposition 2 perturbation building blocks of Appendix B.3
(, Proposition , `root.tex:855–938`) of
`arXiv:2406.06514v2`
(*Random Features Approximation for Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024)
under standard Lean axioms:

1. **Euclidean resolvent and Gram/vector perturbation bounds (Appendix B.3, Steps 3–4)**:
   `l2_opNorm_le_frobenius`, `l2_opNorm_inv_gram_add_smul_one_le`, `inv_gram_sub_inv_gram_eq`,
   `l2_opNorm_inv_gram_sub_le`, `l2_opNorm_gram_sub_le_of_controlAffine`, and
   `norm_evalVec_sub_le_of_controlAffine`.
2. **Counterexamples to Appendix B.3 Steps 3 and 5 (`erratum_prop2_*`)**:
   - `erratum_prop2_frobenius_vs_spectral_counterexample`: exhibits `U = I₂` (`N = m = 2`,
     `‖U‖ = 1`, `‖U‖_F = √2`) where `‖U‖² + N = 3 < 4` and
     `‖U‖ ‖u_x‖ + √N = 2√2 < 2 + √2`, showing that Frobenius norm `‖U‖_F` is required in
     place of the spectral norm `‖U‖`.
   - `erratum_prop2_std_diff_reversed_sum_counterexample`: exhibits `σ = 1/2, σ̂ = 0` satisfying
     `σ + σ̂ ≤ 1` with `|σ - σ̂| = 1/2 > 1/4 = |σ² - σ̂²|`, showing that Step 5's stated
     reversed condition `σ_x(u) + σ̂_x(u) ≤ 1` reverses the required inequality
     `σ_x(u) + σ̂_x(u) ≥ 1`.
3. **Posterior perturbation bounds and Proposition 2 building blocks**:
   `abs_gpPosteriorMean_sub_le`, `abs_gpPosteriorVar_sub_le`, `abs_sqrt_sub_sqrt_le_sqrt_abs_sub`,
   `abs_sqrt_sub_sqrt_le_of_one_le_add`, `prop2DeltaMean`, `prop2DeltaVar`,
   `prop2_mean_var_pert`, `prop2_mean_var_pert_joint_witness`, `prop2_target_le_of_mean_std`,
   and `sqrt_norm_sq_add_one_le`.
   The assembled Proposition 2 bounds and end-to-end probabilistic safety theorems live in
   `Papers/arxiv_2406_06514/SafetyBounds.lean`.

## Main declarations

* `Papers.arxiv_2406_06514.l2_opNorm_le_frobenius`,
  `Papers.arxiv_2406_06514.l2_opNorm_inv_gram_add_smul_one_le`,
  `Papers.arxiv_2406_06514.inv_gram_sub_inv_gram_eq`,
  `Papers.arxiv_2406_06514.l2_opNorm_inv_gram_sub_le`.
* `Papers.arxiv_2406_06514.l2_opNorm_gram_sub_le_of_controlAffine`,
  `Papers.arxiv_2406_06514.norm_evalVec_sub_le_of_controlAffine`,
  `Papers.arxiv_2406_06514.erratum_prop2_frobenius_vs_spectral_counterexample`.
* `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_le`,
  `Papers.arxiv_2406_06514.abs_gpPosteriorVar_sub_le`,
  `Papers.arxiv_2406_06514.erratum_prop2_std_diff_reversed_sum_counterexample`,
  `Papers.arxiv_2406_06514.abs_sqrt_sub_sqrt_le_sqrt_abs_sub`,
  `Papers.arxiv_2406_06514.abs_sqrt_sub_sqrt_le_of_one_le_add`.
* `Papers.arxiv_2406_06514.prop2DeltaMean`, `Papers.arxiv_2406_06514.prop2DeltaVar`,
  `Papers.arxiv_2406_06514.prop2_mean_var_pert`,
  `Papers.arxiv_2406_06514.prop2_mean_var_pert_joint_witness`,
  `Papers.arxiv_2406_06514.prop2_target_le_of_mean_std`,
  `Papers.arxiv_2406_06514.sqrt_norm_sq_add_one_le`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v2`), Appendix B.3
  (`sec:errorbounds`, `proposition_one`).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06514

open Finset InnerProductSpace Matrix Real
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Euclidean Operator Norm, Resolvent Identity, and Kernel Perturbations -/

section ResolventAndGram

private lemma toEuclideanLin_clm_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v =
      WithLp.toLp 2 (A *ᵥ v.ofLp) :=
  rfl

private lemma norm_toLp_mulVec_le {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 (E *ᵥ v)‖ ≤ ‖E‖ * ‖WithLp.toLp 2 v‖ :=
  Matrix.l2_opNorm_mulVec E (WithLp.toLp 2 v)

/-- Frobenius-norm upper bound on the Euclidean `L2` operator norm of a real `N × N` matrix:
`‖E‖ ≤ √(∑ i, ∑ j, (E i j) ^ 2)`. -/
theorem l2_opNorm_le_frobenius {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ) :
    ‖E‖ ≤ Real.sqrt (∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hfrob_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E) v‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2) * ‖v‖) ^ 2 := by
    rw [toEuclideanLin_clm_apply, mul_pow,
      EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (E *ᵥ v.ofLp)),
      EuclideanSpace.norm_sq_eq v, Real.sq_sqrt hfrob_nn, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E i j) (fun j ↦ v.ofLp j)
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E) v),
    mul_nonneg (Real.sqrt_nonneg (∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2)) (norm_nonneg v)]

/-- For a positive semidefinite matrix `K` and `reg > 0`, the Euclidean operator norm of
`(K + reg • 1)⁻¹` is at most `reg⁻¹`. -/
theorem l2_opNorm_inv_gram_add_smul_one_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    ‖(K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖ ≤ reg⁻¹ := by
  let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hM : M.PosDef := posDef_gram_add_smul_one hK hreg
  have hInvM : Invertible M := hM.isUnit.invertible
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hreg.le) fun w ↦ ?_
  let x : Fin N → ℝ := M⁻¹ *ᵥ w.ofLp
  have hMx : M *ᵥ x = w.ofLp := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
  have hk0 : 0 ≤ dotProduct x (K *ᵥ x) := hK.dotProduct_mulVec_nonneg x
  have hquad : reg * dotProduct x x ≤ dotProduct x (M *ᵥ x) := by
    dsimp [M]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith
  have hcs : dotProduct x (M *ᵥ x) ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (M *ᵥ x)‖ := by
    have hinner := real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x))
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      using hinner
  have hnorm_sq : dotProduct x x = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hstep : reg * ‖WithLp.toLp 2 x‖ ≤ ‖w‖ := by
    by_cases hx0 : ‖WithLp.toLp 2 x‖ = 0
    · rw [hx0, mul_zero]; exact norm_nonneg w
    · have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      have hmul : reg * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ * ‖w‖ := by
        calc reg * ‖WithLp.toLp 2 x‖ ^ 2 = reg * dotProduct x x := by rw [hnorm_sq]
          _ ≤ dotProduct x (M *ᵥ x) := hquad
          _ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (M *ᵥ x)‖ := hcs
          _ = ‖WithLp.toLp 2 x‖ * ‖w‖ := by rw [hMx]
      nlinarith
  rw [toEuclideanLin_clm_apply, inv_mul_eq_div, le_div_iff₀' hreg]
  exact hstep

/-- Second resolvent identity `(K + reg • 1)⁻¹ - (KHat + reg • 1)⁻¹ =`
`(KHat + reg • 1)⁻¹ * (KHat - K) * (K + reg • 1)⁻¹` for PSD matrices `K, KHat` and `reg > 0`. -/
theorem inv_gram_sub_inv_gram_eq {N : ℕ} {K KHat : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hKHat : KHat.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    (K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ -
        (KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      (KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (KHat - K) *
        (K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
  let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  let MHat := KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hM : M.PosDef := posDef_gram_add_smul_one hK hreg
  have hMHat : MHat.PosDef := posDef_gram_add_smul_one hKHat hreg
  have hInvM : Invertible M := hM.isUnit.invertible
  have hInvMHat : Invertible MHat := hMHat.isUnit.invertible
  have hdiff : KHat - K = MHat - M := by dsimp [M, MHat]; abel
  calc M⁻¹ - MHat⁻¹
      = (MHat⁻¹ * MHat) * M⁻¹ - MHat⁻¹ * (M * M⁻¹) := by
          rw [← Matrix.invOf_eq_nonsing_inv M, ← Matrix.invOf_eq_nonsing_inv MHat,
            invOf_mul_self, mul_invOf_self, Matrix.one_mul, Matrix.mul_one]
    _ = MHat⁻¹ * (MHat - M) * M⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]
    _ = MHat⁻¹ * (KHat - K) * M⁻¹ := by rw [hdiff]

/-- Operator-norm resolvent bound:
`‖(K + reg • 1)⁻¹ - (KHat + reg • 1)⁻¹‖ ≤ reg⁻¹ ^ 2 * ‖KHat - K‖`. -/
theorem l2_opNorm_inv_gram_sub_le {N : ℕ} {K KHat : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hKHat : KHat.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    ‖(K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ -
        (KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖ ≤
      reg⁻¹ ^ 2 * ‖KHat - K‖ := by
  rw [inv_gram_sub_inv_gram_eq hK hKHat hreg]
  have h1 := l2_opNorm_inv_gram_add_smul_one_le hKHat hreg
  have h2 := l2_opNorm_inv_gram_add_smul_one_le hK hreg
  have hmul1 : ‖(KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (KHat - K) *
        (K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖ ≤
      ‖(KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (KHat - K)‖ *
        ‖(K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖ := norm_mul_le _ _
  have hmul2 : ‖(KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (KHat - K)‖ ≤
      ‖(KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖ * ‖KHat - K‖ := norm_mul_le _ _
  calc ‖(KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (KHat - K) *
          (K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖
      ≤ (‖(KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖ * ‖KHat - K‖) *
          ‖(K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹‖ :=
        hmul1.trans (mul_le_mul_of_nonneg_right hmul2 (norm_nonneg _))
    _ ≤ (reg⁻¹ * ‖KHat - K‖) * reg⁻¹ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _) ?_
        exact mul_nonneg (inv_nonneg.mpr hreg.le) (norm_nonneg _)
    _ = reg⁻¹ ^ 2 * ‖KHat - K‖ := by ring

/-- Gram-matrix Euclidean operator-norm bound under control-affine pointwise kernel error
`|k (x i, u i) (x j, u j) - kHat (x i, u i) (x j, u j)| ≤ ε * √(‖u i‖² + 1) * √(‖u j‖² + 1)`:
`‖kernelGramMatrix k s - kernelGramMatrix kHat s‖ ≤ ε * ((∑ i, ‖u i‖ ^ 2) + N)`. -/
theorem l2_opNorm_gram_sub_le_of_controlAffine {X : Type*} {N m : ℕ}
    (k kHat : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ i j,
      |k (x i, u i) (x j, u j) - kHat (x i, u i) (x j, u j)| ≤
        ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) :
    ‖kernelGramMatrix k (fun i ↦ (x i, u i)) - kernelGramMatrix kHat (fun i ↦ (x i, u i))‖ ≤
      ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) := by
  let E := kernelGramMatrix k (fun i ↦ (x i, u i)) - kernelGramMatrix kHat (fun i ↦ (x i, u i))
  have hfrob : ∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2 ≤
      (ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ))) ^ 2 := by
    have hterm : ∀ i j : Fin N,
        (E i j) ^ 2 ≤ ε ^ 2 * (‖u i‖ ^ 2 + 1) * (‖u j‖ ^ 2 + 1) := by
      intro i j
      have habs : |E i j| ≤ ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1) := by
        simpa only [E, Matrix.sub_apply, kernelGramMatrix_apply] using happrox i j
      have hsq : |E i j| ^ 2 ≤ (ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      calc (E i j) ^ 2
          ≤ ε ^ 2 * (Real.sqrt (‖u i‖ ^ 2 + 1)) ^ 2 * (Real.sqrt (‖u j‖ ^ 2 + 1)) ^ 2 := by
            linarith [show (ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ^ 2 =
              ε ^ 2 * (Real.sqrt (‖u i‖ ^ 2 + 1)) ^ 2 * (Real.sqrt (‖u j‖ ^ 2 + 1)) ^ 2 by ring]
        _ = ε ^ 2 * (‖u i‖ ^ 2 + 1) * (‖u j‖ ^ 2 + 1) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, ε ^ 2 * (‖u i‖ ^ 2 + 1) * (‖u j‖ ^ 2 + 1) =
        (ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ))) ^ 2 := by
      have h1 : ∑ i : Fin N, (‖u i‖ ^ 2 + 1) = (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      calc ∑ i : Fin N, ∑ j : Fin N, ε ^ 2 * (‖u i‖ ^ 2 + 1) * (‖u j‖ ^ 2 + 1)
          = ∑ i : Fin N, (ε ^ 2 * (‖u i‖ ^ 2 + 1)) * (∑ j : Fin N, (‖u j‖ ^ 2 + 1)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
        _ = (∑ i : Fin N, ε ^ 2 * (‖u i‖ ^ 2 + 1)) * (∑ i : Fin N, (‖u i‖ ^ 2 + 1)) :=
            (Finset.sum_mul Finset.univ (fun i ↦ ε ^ 2 * (‖u i‖ ^ 2 + 1))
              (∑ j : Fin N, (‖u j‖ ^ 2 + 1))).symm
        _ = ε ^ 2 * (∑ i : Fin N, (‖u i‖ ^ 2 + 1)) * (∑ i : Fin N, (‖u i‖ ^ 2 + 1)) := by
            rw [← Finset.mul_sum]
        _ = (ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ))) ^ 2 := by rw [h1]; ring
    calc ∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N, ε ^ 2 * (‖u i‖ ^ 2 + 1) * (‖u j‖ ^ 2 + 1) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ))) ^ 2 := hsum_eq
  calc ‖E‖ ≤ Real.sqrt (∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2) := l2_opNorm_le_frobenius E
    _ ≤ ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hfrob⟩

/-- Kernel evaluation vector Euclidean norm bound under control-affine pointwise error:
`‖WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest) - kernelEvalVec kHat s (xTest, uTest))‖ ≤`
`ε * √((∑ i, ‖u i‖ ^ 2) + N) * √(‖uTest‖ ^ 2 + 1)`. -/
theorem norm_evalVec_sub_le_of_controlAffine {X : Type*} {N m : ℕ}
    (k kHat : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ i,
      |k (x i, u i) (xTest, uTest) - kHat (x i, u i) (xTest, uTest)| ≤
        ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) :
    ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest) -
        kernelEvalVec kHat (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤
      ε * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) * Real.sqrt (‖uTest‖ ^ 2 + 1) := by
  let v := WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest) -
    kernelEvalVec kHat (fun i ↦ (x i, u i)) (xTest, uTest))
  have hsq : ‖v‖ ^ 2 ≤
      (ε * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin N, (‖u i‖ ^ 2 + 1) = (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    calc ∑ i : Fin N, ‖v.ofLp i‖ ^ 2
        ≤ ∑ i : Fin N, ε ^ 2 * (‖u i‖ ^ 2 + 1) * (‖uTest‖ ^ 2 + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have habs : |v.ofLp i| ≤ ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1) := by
            simpa only [v, WithLp.ofLp_toLp, Pi.sub_apply, kernelEvalVec_apply] using happrox i
          have hp : |v.ofLp i| ^ 2 ≤
              (ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hp
          calc (v.ofLp i) ^ 2
              ≤ ε ^ 2 * (Real.sqrt (‖u i‖ ^ 2 + 1)) ^ 2 * (Real.sqrt (‖uTest‖ ^ 2 + 1)) ^ 2 := by
                linarith [show (ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ^ 2 =
                  ε ^ 2 * (Real.sqrt (‖u i‖ ^ 2 + 1)) ^ 2 *
                    (Real.sqrt (‖uTest‖ ^ 2 + 1)) ^ 2 by ring]
            _ = ε ^ 2 * (‖u i‖ ^ 2 + 1) * (‖uTest‖ ^ 2 + 1) := by
                rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = (∑ i : Fin N, ε ^ 2 * (‖u i‖ ^ 2 + 1)) * (‖uTest‖ ^ 2 + 1) :=
          (Finset.sum_mul _ _ _).symm
      _ = (ε ^ 2 * ∑ i : Fin N, (‖u i‖ ^ 2 + 1)) * (‖uTest‖ ^ 2 + 1) := by
          rw [Finset.mul_sum]
      _ = (ε * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) *
            Real.sqrt (‖uTest‖ ^ 2 + 1)) ^ 2 := by
          rw [hsum, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg v, show 0 ≤ ε * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) *
    Real.sqrt (‖uTest‖ ^ 2 + 1) by positivity]

/-- Spectral-norm vs. Frobenius-norm counterexample for the control-norm matrix bound:
for `N = 2`, `m = 2`, and `U = I₂` (whose largest singular value is `σ_max = 1`, while
`‖U‖_F² = 2`), both `σ_max² + N = 3 < 4` and `σ_max ‖u_x‖ + √N = 2√2 < 2 + √2` strictly
underestimate the true norms of `[‖u_i‖ ‖u_j‖ + 1]_{i,j}` and `[‖u_x‖ ‖u_i‖ + 1]_i`. -/
theorem erratum_prop2_frobenius_vs_spectral_counterexample :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let uTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (u i).ofLp j
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ ‖u i‖ * ‖u j‖ + 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ ‖uTest‖ * ‖u i‖ + 1)
    ‖U‖ = 1 ∧ ‖U‖ ^ 2 + 2 < ‖M‖ ∧ ‖U‖ * ‖uTest‖ + Real.sqrt 2 < ‖b‖ := by
  dsimp only
  have hu0 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hu1 : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have huTest : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
      Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
    norm_num
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (u i).ofLp j
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ ‖u i‖ * ‖u j‖ + 1
  have hU_one : U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hU_norm : ‖U‖ = 1 := by
    rw [hU_one, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  have hM_norm : (4 : ℝ) ≤ ‖M‖ := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hv_ne : v ≠ 0 := by
      intro h
      have := congrFun (congrArg WithLp.ofLp h) 0
      simp [v] at this
    have hMv : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) v = (4 : ℝ) • v := by
      rw [toEuclideanLin_clm_apply]
      ext i
      fin_cases i <;>
        simp [M, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0, hu1] <;>
        norm_num
    have hle := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm v
    rw [Matrix.l2_opNorm_def M]
    rw [hMv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv_ne)
  have hb_norm : ‖WithLp.toLp 2 (fun i : Fin 2 ↦
      ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ * ‖u i‖ + 1)‖ = 2 + Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hu0, hu1, huTest, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hU_norm, ?_, ?_⟩
  · change ‖U‖ ^ 2 + 2 < ‖M‖
    rw [hU_norm]
    linarith [show (1 : ℝ) ^ 2 + 2 = 3 by norm_num]
  · change ‖U‖ * ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ + Real.sqrt 2 <
        ‖WithLp.toLp 2 (fun i : Fin 2 ↦
          ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ * ‖u i‖ + 1)‖
    rw [hU_norm, hb_norm, huTest]
    linarith

end ResolventAndGram

/-! ### 2. Posterior Mean, Variance, and Standard-Deviation Perturbation Bounds -/

section PosteriorPerturbations

/-- General GP posterior mean perturbation bound: for PSD kernels `k`, `kHat` and `reg > 0`,
`|gpPosteriorMean k s z reg sTest - gpPosteriorMean kHat s z reg sTest| ≤`
`‖z‖₂ reg⁻¹ ‖k_s - k̂_s‖₂ + ‖z‖₂ ‖k_s‖₂ reg⁻² ‖K̂ - K‖_op`. -/
theorem abs_gpPosteriorMean_sub_le {S : Type*} {N : ℕ} (k kHat : S → S → ℝ)
    (hk : Matrix.PosSemidef k) (hkHat : Matrix.PosSemidef kHat) (s : Fin N → S)
    (z : Fin N → ℝ) {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    |gpPosteriorMean k s z reg sTest - gpPosteriorMean kHat s z reg sTest| ≤
      ‖WithLp.toLp 2 z‖ * reg⁻¹ *
          ‖WithLp.toLp 2 (kernelEvalVec k s sTest - kernelEvalVec kHat s sTest)‖ +
        ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 (kernelEvalVec k s sTest)‖ * reg⁻¹ ^ 2 *
          ‖kernelGramMatrix kHat s - kernelGramMatrix k s‖ := by
  let K := kernelGramMatrix k s
  let KHat := kernelGramMatrix kHat s
  let ks := kernelEvalVec k s sTest
  let ksHat := kernelEvalVec kHat s sTest
  let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  let MHat := KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hK_psd : K.PosSemidef := hk.submatrix s
  have hKHat_psd : KHat.PosSemidef := hkHat.submatrix s
  have hsplit : gpPosteriorMean k s z reg sTest - gpPosteriorMean kHat s z reg sTest =
      ⟪WithLp.toLp 2 z, WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ +
        ⟪WithLp.toLp 2 z, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ := by
    simp only [gpPosteriorMean_def, K, KHat, ks, ksHat, M, MHat,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec_sub, Matrix.sub_mulVec,
      dotProduct_sub, dotProduct_comm]
    ring
  have hterm1 : |⟪WithLp.toLp 2 z, WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ| ≤
      ‖WithLp.toLp 2 z‖ * reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖ := by
    calc |⟪WithLp.toLp 2 z, WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ|
        ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 z‖ * (‖MHat⁻¹‖ * ‖WithLp.toLp 2 (ks - ksHat)‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le MHat⁻¹ (ks - ksHat)) (norm_nonneg _)
      _ ≤ ‖WithLp.toLp 2 z‖ * (reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (l2_opNorm_inv_gram_add_smul_one_le hKHat_psd hreg) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 z‖ * reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖ := by ring
  have hterm2 : |⟪WithLp.toLp 2 z, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ| ≤
      ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 ks‖ * reg⁻¹ ^ 2 * ‖KHat - K‖ := by
    calc |⟪WithLp.toLp 2 z, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ|
        ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 z‖ * (‖M⁻¹ - MHat⁻¹‖ * ‖WithLp.toLp 2 ks‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le (M⁻¹ - MHat⁻¹) ks) (norm_nonneg _)
      _ ≤ ‖WithLp.toLp 2 z‖ * ((reg⁻¹ ^ 2 * ‖KHat - K‖) * ‖WithLp.toLp 2 ks‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (l2_opNorm_inv_gram_sub_le hK_psd hKHat_psd hreg) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 ks‖ * reg⁻¹ ^ 2 * ‖KHat - K‖ := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- General GP posterior variance perturbation bound:
`|gpPosteriorVar k s reg sTest - gpPosteriorVar kHat s reg sTest| ≤`
`|k sTest sTest - kHat sTest sTest| +`
`(‖k_s‖₂ + ‖k̂_s‖₂) reg⁻¹ ‖k_s - k̂_s‖₂ + ‖k_s‖₂² reg⁻² ‖K̂ - K‖_op`. -/
theorem abs_gpPosteriorVar_sub_le {S : Type*} {N : ℕ} (k kHat : S → S → ℝ)
    (hk : Matrix.PosSemidef k) (hkHat : Matrix.PosSemidef kHat) (s : Fin N → S)
    {reg : ℝ} (hreg : 0 < reg) (sTest : S) :
    |gpPosteriorVar k s reg sTest - gpPosteriorVar kHat s reg sTest| ≤
      |k sTest sTest - kHat sTest sTest| +
        (‖WithLp.toLp 2 (kernelEvalVec k s sTest)‖ + ‖WithLp.toLp 2 (kernelEvalVec kHat s sTest)‖) *
          reg⁻¹ * ‖WithLp.toLp 2 (kernelEvalVec k s sTest - kernelEvalVec kHat s sTest)‖ +
        ‖WithLp.toLp 2 (kernelEvalVec k s sTest)‖ ^ 2 * reg⁻¹ ^ 2 *
          ‖kernelGramMatrix kHat s - kernelGramMatrix k s‖ := by
  let K := kernelGramMatrix k s
  let KHat := kernelGramMatrix kHat s
  let ks := kernelEvalVec k s sTest
  let ksHat := kernelEvalVec kHat s sTest
  let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  let MHat := KHat + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hK_psd : K.PosSemidef := hk.submatrix s
  have hKHat_psd : KHat.PosSemidef := hkHat.submatrix s
  have hMHat_symm : MHat⁻¹.IsSymm := by
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun (posDef_gram_add_smul_one hKHat_psd hreg).inv.isHermitian.eq i) j
  have hsym_quad : dotProduct ks (MHat⁻¹ *ᵥ ksHat) = dotProduct ksHat (MHat⁻¹ *ᵥ ks) := by
    calc dotProduct ks (MHat⁻¹ *ᵥ ksHat)
        = dotProduct (ks ᵥ* MHat⁻¹) ksHat := Matrix.dotProduct_mulVec ks MHat⁻¹ ksHat
      _ = dotProduct (MHat⁻¹ᵀ *ᵥ ks) ksHat := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (MHat⁻¹ *ᵥ ks) ksHat := by rw [hMHat_symm.eq]
      _ = dotProduct ksHat (MHat⁻¹ *ᵥ ks) := dotProduct_comm _ _
  have hsplit : gpPosteriorVar k s reg sTest - gpPosteriorVar kHat s reg sTest =
      (k sTest sTest - kHat sTest sTest) -
        (⟪WithLp.toLp 2 (ks + ksHat), WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ +
          ⟪WithLp.toLp 2 ks, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ) := by
    have hquad_id : dotProduct ks (M⁻¹ *ᵥ ks) - dotProduct ksHat (MHat⁻¹ *ᵥ ksHat) =
        dotProduct (ks + ksHat) (MHat⁻¹ *ᵥ (ks - ksHat)) +
          dotProduct ks ((M⁻¹ - MHat⁻¹) *ᵥ ks) := by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec, add_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_sub, hsym_quad]
      ring
    simp only [gpPosteriorVar_def, K, KHat, ks, ksHat, M, MHat,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hquad_id ⊢
    linarith
  have hterm1 :
      |⟪WithLp.toLp 2 (ks + ksHat), WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ| ≤
        (‖WithLp.toLp 2 ks‖ + ‖WithLp.toLp 2 ksHat‖) * reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖ := by
    have hadd_norm : ‖WithLp.toLp 2 (ks + ksHat)‖ ≤ ‖WithLp.toLp 2 ks‖ + ‖WithLp.toLp 2 ksHat‖ :=
      norm_add_le (WithLp.toLp 2 ks) (WithLp.toLp 2 ksHat)
    calc |⟪WithLp.toLp 2 (ks + ksHat), WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ|
        ≤ ‖WithLp.toLp 2 (ks + ksHat)‖ * ‖WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖WithLp.toLp 2 ks‖ + ‖WithLp.toLp 2 ksHat‖) *
            (‖MHat⁻¹‖ * ‖WithLp.toLp 2 (ks - ksHat)‖) :=
          mul_le_mul hadd_norm (norm_toLp_mulVec_le MHat⁻¹ (ks - ksHat))
            (norm_nonneg _) (by positivity)
      _ ≤ (‖WithLp.toLp 2 ks‖ + ‖WithLp.toLp 2 ksHat‖) *
            (reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (l2_opNorm_inv_gram_add_smul_one_le hKHat_psd hreg) (norm_nonneg _)
      _ = (‖WithLp.toLp 2 ks‖ + ‖WithLp.toLp 2 ksHat‖) * reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖ := by
          ring
  have hterm2 : |⟪WithLp.toLp 2 ks, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ| ≤
      ‖WithLp.toLp 2 ks‖ ^ 2 * reg⁻¹ ^ 2 * ‖KHat - K‖ := by
    calc |⟪WithLp.toLp 2 ks, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ|
        ≤ ‖WithLp.toLp 2 ks‖ * ‖WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 ks‖ * (‖M⁻¹ - MHat⁻¹‖ * ‖WithLp.toLp 2 ks‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le (M⁻¹ - MHat⁻¹) ks) (norm_nonneg _)
      _ ≤ ‖WithLp.toLp 2 ks‖ * ((reg⁻¹ ^ 2 * ‖KHat - K‖) * ‖WithLp.toLp 2 ks‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (l2_opNorm_inv_gram_sub_le hK_psd hKHat_psd hreg) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 ks‖ ^ 2 * reg⁻¹ ^ 2 * ‖KHat - K‖ := by ring
  rw [hsplit]
  calc |(k sTest sTest - kHat sTest sTest) -
          (⟪WithLp.toLp 2 (ks + ksHat), WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ +
            ⟪WithLp.toLp 2 ks, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ)|
      ≤ |k sTest sTest - kHat sTest sTest| +
          |⟪WithLp.toLp 2 (ks + ksHat), WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ +
            ⟪WithLp.toLp 2 ks, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ| :=
        abs_sub _ _
    _ ≤ |k sTest sTest - kHat sTest sTest| +
          ((‖WithLp.toLp 2 ks‖ + ‖WithLp.toLp 2 ksHat‖) * reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖ +
            ‖WithLp.toLp 2 ks‖ ^ 2 * reg⁻¹ ^ 2 * ‖KHat - K‖) := by
        linarith [abs_add_le
          ⟪WithLp.toLp 2 (ks + ksHat), WithLp.toLp 2 (MHat⁻¹ *ᵥ (ks - ksHat))⟫_ℝ
          ⟪WithLp.toLp 2 ks, WithLp.toLp 2 ((M⁻¹ - MHat⁻¹) *ᵥ ks)⟫_ℝ]
    _ = |k sTest sTest - kHat sTest sTest| +
          (‖WithLp.toLp 2 ks‖ + ‖WithLp.toLp 2 ksHat‖) * reg⁻¹ * ‖WithLp.toLp 2 (ks - ksHat)‖ +
          ‖WithLp.toLp 2 ks‖ ^ 2 * reg⁻¹ ^ 2 * ‖KHat - K‖ := by ring

/-- Counterexample showing that the stated reversed condition `σ + σHat ≤ 1` fails to yield
`|σ - σHat| ≤ |σ² - σHat²|`: for `σ = 1/2` and `σHat = 0`, `σ + σHat ≤ 1` holds (`1/2 ≤ 1`),
yet `|σ - σHat| = 1/2 > 1/4 = |σ² - σHat²|` because `|σ² - σHat²| = |σ - σHat| (σ + σHat)`
requires `σ + σHat ≥ 1` rather than `σ + σHat ≤ 1`. -/
theorem erratum_prop2_std_diff_reversed_sum_counterexample :
    let σ : ℝ := 1 / 2
    let σHat : ℝ := 0
    σ + σHat ≤ 1 ∧ |σ ^ 2 - σHat ^ 2| < |σ - σHat| := by
  norm_num

/-- Unconditional square-root perturbation inequality: for all `a, b ≥ 0`,
`|√a - √b| ≤ √|a - b|`. -/
theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : Real.sqrt b ≤ Real.sqrt (a + |a - b|) :=
      Real.sqrt_le_sqrt (by linarith [neg_abs_le (a - b)])
    have h2 : Real.sqrt (a + |a - b|) ≤ Real.sqrt a + Real.sqrt |a - b| := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (abs_nonneg (a - b)),
        Real.sqrt_nonneg a, Real.sqrt_nonneg |a - b|]
    linarith
  · have h1 : Real.sqrt a ≤ Real.sqrt (b + |a - b|) :=
      Real.sqrt_le_sqrt (by linarith [le_abs_self (a - b)])
    have h2 : Real.sqrt (b + |a - b|) ≤ Real.sqrt b + Real.sqrt |a - b| := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hb, Real.sq_sqrt (abs_nonneg (a - b)),
        Real.sqrt_nonneg b, Real.sqrt_nonneg |a - b|]
    linarith

/-- Corrected linear variance-to-standard-deviation bound: for `a, b ≥ 0`, if `1 ≤ √a + √b`, then
`|√a - √b| ≤ |a - b|`. -/
theorem abs_sqrt_sub_sqrt_le_of_one_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : 1 ≤ Real.sqrt a + Real.sqrt b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| := by
  have hprod : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    have hdiff : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hnn : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
    rw [hdiff, abs_mul, abs_of_nonneg hnn]
  rw [hprod]
  nlinarith [abs_nonneg (Real.sqrt a - Real.sqrt b)]

end PosteriorPerturbations

/-! ### 3. Proposition 2 Mean and Variance Perturbation Building Blocks -/

section RepairedPropositionTwo

/-- Posterior mean perturbation bound `Δ_mean` using the Frobenius norm
`B_U = ∑ i, ‖u i‖ ^ 2`. -/
noncomputable def prop2DeltaMean {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (uTest : EuclideanSpace ℝ (Fin m)) (reg ε B_z κ : ℝ) : ℝ :=
  let B_U := ∑ i : Fin N, ‖u i‖ ^ 2
  let γ_u := Real.sqrt (‖uTest‖ ^ 2 + 1)
  let δ_K := ε * (B_U + (N : ℝ))
  let δ_k := ε * Real.sqrt (B_U + (N : ℝ)) * γ_u
  B_z * reg⁻¹ * δ_k + B_z * κ * reg⁻¹ ^ 2 * δ_K

/-- Unfolding equation for `prop2DeltaMean`. -/
lemma prop2DeltaMean_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (uTest : EuclideanSpace ℝ (Fin m)) (reg ε B_z κ : ℝ) :
    prop2DeltaMean u uTest reg ε B_z κ =
      let B_U := ∑ i : Fin N, ‖u i‖ ^ 2
      let γ_u := Real.sqrt (‖uTest‖ ^ 2 + 1)
      let δ_K := ε * (B_U + (N : ℝ))
      let δ_k := ε * Real.sqrt (B_U + (N : ℝ)) * γ_u
      B_z * reg⁻¹ * δ_k + B_z * κ * reg⁻¹ ^ 2 * δ_K := rfl

/-- Posterior variance perturbation bound `Δ_var` using the Frobenius norm
`B_U = ∑ i, ‖u i‖ ^ 2`. -/
noncomputable def prop2DeltaVar {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (uTest : EuclideanSpace ℝ (Fin m)) (reg ε κ : ℝ) : ℝ :=
  let B_U := ∑ i : Fin N, ‖u i‖ ^ 2
  let γ_u := Real.sqrt (‖uTest‖ ^ 2 + 1)
  let δ_K := ε * (B_U + (N : ℝ))
  let δ_k := ε * Real.sqrt (B_U + (N : ℝ)) * γ_u
  ε * γ_u ^ 2 + (2 * κ + δ_k) * reg⁻¹ * δ_k + κ ^ 2 * reg⁻¹ ^ 2 * δ_K

/-- Unfolding equation for `prop2DeltaVar`. -/
lemma prop2DeltaVar_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (uTest : EuclideanSpace ℝ (Fin m)) (reg ε κ : ℝ) :
    prop2DeltaVar u uTest reg ε κ =
      let B_U := ∑ i : Fin N, ‖u i‖ ^ 2
      let γ_u := Real.sqrt (‖uTest‖ ^ 2 + 1)
      let δ_K := ε * (B_U + (N : ℝ))
      let δ_k := ε * Real.sqrt (B_U + (N : ℝ)) * γ_u
      ε * γ_u ^ 2 + (2 * κ + δ_k) * reg⁻¹ * δ_k + κ ^ 2 * reg⁻¹ ^ 2 * δ_K := rfl

/-- Combined GP/RF posterior nonnegativity and mean/variance perturbation bound in terms of
`prop2DeltaMean` and `prop2DeltaVar`. -/
theorem prop2_mean_var_pert {X H : Type*} {N m D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X × EuclideanSpace ℝ (Fin m) → H)
    (k : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) {reg ε B_z κ : ℝ}
    (hreg : 0 < reg) (hε : 0 ≤ ε) (hz : ‖WithLp.toLp 2 z‖ ≤ B_z)
    (hκ : ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1)) :
    let s := fun i ↦ (x i, u i)
    0 ≤ gpPosteriorVar k s reg (xTest, uTest) ∧
      0 ≤ rfPosteriorVar φHat s reg (xTest, uTest) ∧
      |gpPosteriorMean k s z reg (xTest, uTest) - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
        prop2DeltaMean u uTest reg ε B_z κ ∧
      |gpPosteriorVar k s reg (xTest, uTest) - rfPosteriorVar φHat s reg (xTest, uTest)| ≤
        prop2DeltaVar u uTest reg ε κ := by
  intro s
  let B_U := ∑ i : Fin N, ‖u i‖ ^ 2
  let γ_u := Real.sqrt (‖uTest‖ ^ 2 + 1)
  let δ_K := ε * (B_U + (N : ℝ))
  let δ_k := ε * Real.sqrt (B_U + (N : ℝ)) * γ_u
  let kHat : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun a b ↦ ⟪φHat a, φHat b⟫_ℝ
  have hk_psd : Matrix.PosSemidef k := TauCeti.posSemidef_of_inner_eq hk
  have hkHat_psd : Matrix.PosSemidef kHat := TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl
  have hB_z : 0 ≤ B_z := (norm_nonneg _).trans hz
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have hδ_k0 : 0 ≤ δ_k := mul_nonneg (mul_nonneg hε (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hmean_eq : rfPosteriorMean φHat s z reg (xTest, uTest) =
    gpPosteriorMean kHat s z reg (xTest, uTest) :=
    rfPosteriorMean_eq_gpPosteriorMean φHat kHat (fun _ _ ↦ rfl) s z hreg (xTest, uTest)
  have hvar_eq : rfPosteriorVar φHat s reg (xTest, uTest) =
    gpPosteriorVar kHat s reg (xTest, uTest) :=
    rfPosteriorVar_eq_gpPosteriorVar φHat kHat (fun _ _ ↦ rfl) s hreg (xTest, uTest)
  have hgram_le : ‖kernelGramMatrix kHat s - kernelGramMatrix k s‖ ≤ δ_K := by
    rw [norm_sub_rev]; exact l2_opNorm_gram_sub_le_of_controlAffine k kHat x u hε happrox_train
  have heval_le : ‖WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest) -
    kernelEvalVec kHat s (xTest, uTest))‖ ≤
      δ_k := norm_evalVec_sub_le_of_controlAffine k kHat x u xTest uTest hε happrox_cross
  have hksHat_le : ‖WithLp.toLp 2 (kernelEvalVec kHat s (xTest, uTest))‖ ≤ κ + δ_k := by
    have heq : WithLp.toLp 2 (kernelEvalVec kHat s (xTest, uTest)) =
        WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest)) -
          WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest) -
            kernelEvalVec kHat s (xTest, uTest)) := by
      ext i; simp
    have htri := heq ▸ norm_sub_le (WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest)))
      (WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest) - kernelEvalVec kHat s (xTest, uTest)))
    linarith
  have hmean_pert : |gpPosteriorMean k s z reg (xTest, uTest) -
    rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      prop2DeltaMean u uTest reg ε B_z κ := by
    rw [hmean_eq, prop2DeltaMean_def]
    have hbase := abs_gpPosteriorMean_sub_le k kHat hk_psd hkHat_psd s z hreg (xTest, uTest)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr hreg.le)) heval_le
      (norm_nonneg _) (mul_nonneg hB_z (inv_nonneg.mpr hreg.le))
    have h2 : ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest))‖ * reg⁻¹ ^ 2 *
        ‖kernelGramMatrix kHat s - kernelGramMatrix k s‖ ≤ B_z * κ * reg⁻¹ ^ 2 * δ_K :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hz hκ (norm_nonneg _) hB_z)
        (sq_nonneg reg⁻¹))
        hgram_le (norm_nonneg _) (mul_nonneg (mul_nonneg hB_z hκ0) (sq_nonneg reg⁻¹))
    exact hbase.trans (add_le_add h1 h2)
  have hvar_pert : |gpPosteriorVar k s reg (xTest, uTest) -
    rfPosteriorVar φHat s reg (xTest, uTest)| ≤
      prop2DeltaVar u uTest reg ε κ := by
    rw [hvar_eq, prop2DeltaVar_def]
    have hbase := abs_gpPosteriorVar_sub_le k kHat hk_psd hkHat_psd s hreg (xTest, uTest)
    have hself : |k (xTest, uTest) (xTest, uTest) - kHat (xTest, uTest) (xTest, uTest)| ≤
      ε * γ_u ^ 2 := by
      dsimp only [γ_u]; rw [Real.sq_sqrt (by positivity)]; exact happrox_self
    have hsum_ks : ‖WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest))‖ +
        ‖WithLp.toLp 2 (kernelEvalVec kHat s (xTest, uTest))‖ ≤ 2 * κ + δ_k := by linarith
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hsum_ks (inv_nonneg.mpr hreg.le)) heval_le
      (norm_nonneg _) (mul_nonneg (by linarith) (inv_nonneg.mpr hreg.le))
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hκ 2)
      (sq_nonneg reg⁻¹)) hgram_le (norm_nonneg _) (mul_nonneg (sq_nonneg κ) (sq_nonneg reg⁻¹))
    exact hbase.trans (add_le_add (add_le_add hself h1) h2)
  refine ⟨gpPosteriorVar_nonneg hk_psd s hreg (xTest, uTest), ?_, hmean_pert, hvar_pert⟩
  rw [hvar_eq]; exact gpPosteriorVar_nonneg hkHat_psd s hreg (xTest, uTest)

/-- Triangle inequality combining a GP confidence bound with posterior mean and standard-deviation
perturbation bounds. -/
theorem prop2_target_le_of_mean_std {X H : Type*} {N m D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X × EuclideanSpace ℝ (Fin m) → H)
    (k : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (φHat : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (s : Fin N → X × EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) (w : H) {reg β E_std E_mean : ℝ} (hβ : 0 ≤ β)
    (hgp_ci : |⟪w, φ (xTest, uTest)⟫_ℝ - gpPosteriorMean k s z reg (xTest, uTest)| ≤
      β * gpPosteriorStd k s reg (xTest, uTest))
    (hstd_pert : |gpPosteriorStd k s reg (xTest, uTest) -
      rfPosteriorStd φHat s reg (xTest, uTest)| ≤ E_std)
    (hmean_pert : |gpPosteriorMean k s z reg (xTest, uTest) -
      rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      E_mean) :
    |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      β * rfPosteriorStd φHat s reg (xTest, uTest) + β * E_std + E_mean := by
  have htri : |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      |⟪w, φ (xTest, uTest)⟫_ℝ - gpPosteriorMean k s z reg (xTest, uTest)| +
        |gpPosteriorMean k s z reg (xTest, uTest) -
          rfPosteriorMean φHat s z reg (xTest, uTest)| := by
    have heq : ⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest) =
        (⟪w, φ (xTest, uTest)⟫_ℝ - gpPosteriorMean k s z reg (xTest, uTest)) +
          (gpPosteriorMean k s z reg (xTest, uTest) -
            rfPosteriorMean φHat s z reg (xTest, uTest)) := by ring
    rw [heq]; exact abs_add_le _ _
  have hstd_split : gpPosteriorStd k s reg (xTest, uTest) ≤
    rfPosteriorStd φHat s reg (xTest, uTest) +
      |gpPosteriorStd k s reg (xTest, uTest) - rfPosteriorStd φHat s reg (xTest, uTest)| := by
    linarith [le_abs_self (gpPosteriorStd k s reg (xTest, uTest) -
      rfPosteriorStd φHat s reg (xTest, uTest))]
  have hstep1 := htri.trans (add_le_add hgp_ci le_rfl)
  have hstep2 : β * gpPosteriorStd k s reg (xTest, uTest) ≤
      β * rfPosteriorStd φHat s reg (xTest, uTest) +
        β * |gpPosteriorStd k s reg (xTest, uTest) - rfPosteriorStd φHat s reg (xTest, uTest)| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hstd_split hβ
  have hstep3 := hstep1.trans (add_le_add hstep2 le_rfl)
  have hstep4 : β * |gpPosteriorStd k s reg (xTest, uTest) -
      rfPosteriorStd φHat s reg (xTest, uTest)| ≤ β * E_std :=
    mul_le_mul_of_nonneg_left hstd_pert hβ
  linarith

/-- Elementary inequality `√(‖u‖ ^ 2 + 1) ≤ ‖u‖ + 1`. -/
lemma sqrt_norm_sq_add_one_le {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt (‖u‖ ^ 2 + 1) ≤ ‖u‖ + 1 := by
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith [norm_nonneg u]

/-- Unconditional non-degenerate joint-hypothesis witness for `prop2_mean_var_pert` with `N = 2`,
non-zero controls, and positive regularization and approximation error parameters. -/
theorem prop2_mean_var_pert_joint_witness :
    ∃ (N m D : ℕ)
      (φ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 2))
      (k : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
      (φHat : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
      (x : Fin N → ℝ) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
      (xTest : ℝ) (uTest : EuclideanSpace ℝ (Fin m)) (reg ε B_z κ : ℝ),
      2 ≤ N ∧ (∀ i, u i ≠ 0) ∧ uTest ≠ 0 ∧ 0 < reg ∧ 0 ≤ ε ∧ 0 < ε ∧
      (∀ a b, ⟪φ a, φ b⟫_ℝ = k a b) ∧
      ‖WithLp.toLp 2 z‖ ≤ B_z ∧
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ ∧
      (∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
        ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ∧
      (∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
        ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ∧
      |k (xTest, uTest) (xTest, uTest) - ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
        ε * (‖uTest‖ ^ 2 + 1) ∧
      let s := fun i ↦ (x i, u i)
      0 ≤ gpPosteriorVar k s reg (xTest, uTest) ∧
        0 ≤ rfPosteriorVar φHat s reg (xTest, uTest) ∧
        |gpPosteriorMean k s z reg (xTest, uTest) -
          rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
          prop2DeltaMean u uTest reg ε B_z κ ∧
        |gpPosteriorVar k s reg (xTest, uTest) -
          rfPosteriorVar φHat s reg (xTest, uTest)| ≤
          prop2DeltaVar u uTest reg ε κ := by
  let φ : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![p.1, p.2.ofLp 0]
  let k : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun a b ↦ a.1 * b.1 + a.2.ofLp 0 * b.2.ofLp 0
  let φHat : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![p.1 / 2, p.2.ofLp 0]
  let x : Fin 2 → ℝ := ![1, -1]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
  let z : Fin 2 → ℝ := ![1, 2]
  let xTest : ℝ := 1 / 2
  let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
  have hu_ne : ∀ i : Fin 2, u i ≠ 0 := by
    intro i h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    fin_cases i <;> simp [u] at h0
  have huTest_ne : uTest ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [uTest] at h0
  have hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b := by
    intro a b
    simp [φ, k, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
    ring
  have hz : ‖WithLp.toLp 2 z‖ ≤ (3 : ℝ) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [z]
    norm_num
  have hκ :
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ (10 : ℝ) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [k, x, u, xTest, uTest]
    norm_num
  have hprod_ge_one : ∀ v w : EuclideanSpace ℝ (Fin 1),
      (1 : ℝ) ≤ 1 * Real.sqrt (‖v‖ ^ 2 + 1) * Real.sqrt (‖w‖ ^ 2 + 1) := by
    intro v w
    have hv : (1 : ℝ) ≤ Real.sqrt (‖v‖ ^ 2 + 1) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])
    have hw : (1 : ℝ) ≤ Real.sqrt (‖w‖ ^ 2 + 1) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖w‖])
    nlinarith
  have hdiff_pt : ∀ a b : ℝ × EuclideanSpace ℝ (Fin 1),
      |a.1| ≤ 1 → |b.1| ≤ 1 → |k a b - ⟪φHat a, φHat b⟫_ℝ| ≤ 1 := by
    intro a b ha hb
    have hinner : ⟪φHat a, φHat b⟫_ℝ = (a.1 / 2) * (b.1 / 2) + a.2.ofLp 0 * b.2.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [φHat, RCLike.inner_apply, mul_comm]
    have hsub : k a b - ⟪φHat a, φHat b⟫_ℝ = (3 / 4 : ℝ) * (a.1 * b.1) := by
      rw [hinner]
      dsimp [k]
      ring
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    nlinarith [abs_nonneg a.1, abs_nonneg b.1]
  have hx_le : ∀ i : Fin 2, |(x i, u i).1| ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [x]
  have hxTest_le : |(xTest, uTest).1| ≤ 1 := by
    dsimp [xTest]
    norm_num
  have happrox_train : ∀ i j : Fin 2,
      |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
        1 * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1) := fun i j ↦
    (hdiff_pt _ _ (hx_le i) (hx_le j)).trans (hprod_ge_one (u i) (u j))
  have happrox_cross : ∀ i : Fin 2,
      |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
        1 * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1) := fun i ↦
    (hdiff_pt _ _ (hx_le i) hxTest_le).trans (hprod_ge_one (u i) uTest)
  have happrox_self :
      |k (xTest, uTest) (xTest, uTest) - ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
        1 * (‖uTest‖ ^ 2 + 1) := by
    have hdiff := hdiff_pt _ _ hxTest_le hxTest_le
    linarith [sq_nonneg ‖uTest‖]
  exact ⟨2, 1, 2, φ, k, φHat, x, u, z, xTest, uTest, 1, 1, 3, 10,
    by norm_num, hu_ne, huTest_ne, by norm_num, by norm_num, by norm_num, hk, hz, hκ,
    happrox_train, happrox_cross, happrox_self,
    prop2_mean_var_pert φ k hk φHat x u z xTest uTest
      (by norm_num) (by norm_num) hz hκ happrox_train happrox_cross happrox_self⟩

end RepairedPropositionTwo

end Papers.arxiv_2406_06514
