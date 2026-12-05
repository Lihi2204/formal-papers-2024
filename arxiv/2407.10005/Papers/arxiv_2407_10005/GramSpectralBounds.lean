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

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2407_10005.RiskConvexity
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Moments.Covariance

/-!
# Gram Matrix, Spectral Bounds, and Centering Helpers for Lemma 2

Provides the matrix covariance, spectral/Frobenius lower bounds, independence rearrangement, and
$L^2$-orthogonality building blocks used in `DecompStrongConvexity.lean` to prove Lemma 2.

## Main declarations

* `Papers.arxiv_2407_10005.rowCenteredGramMatrix`,
  `Papers.arxiv_2407_10005.posSemidef_rowCenteredGramMatrix`,
  `Papers.arxiv_2407_10005.posDef_rowCenteredGramMatrix_of_stacked`.
* `Papers.arxiv_2407_10005.trace_mul_mul_transpose_ge`,
  `Papers.arxiv_2407_10005.trace_mul_mul_mul_mul_transpose_ge`.
* `Papers.arxiv_2407_10005.integral_quad_split_left`,
  `Papers.arxiv_2407_10005.integral_dot_mulVec_sq_indep`.

## Source correspondence

* `sec/setup.tex`: `\label{lemma cvx 2}`.
* `app/simplified.tex`: Proof of Lemma 2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2407_10005

section GramSpectralHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-! ### 1. Row centered Gram matrix and stacked full-rankness -/

/-- The summed row covariance matrix $\bar{\Sigma}_{X_1} = \sum_{i=1}^n \mathrm{Cov}(X_{1,i}) \in
\mathbb{R}^{d \times d}$ of a random matrix $X_1 : \Omega \to \mathbb{R}^{n \times d}$. -/
def rowCenteredGramMatrix (P : Measure Ω) (X₁ : Ω → Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i))

theorem rowCenteredGramMatrix_def (P : Measure Ω) (X₁ : Ω → Matrix (Fin n) (Fin d) ℝ) :
    rowCenteredGramMatrix P X₁ =
      ∑ i : Fin n, TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i)) := rfl

@[simp, grind =]
theorem rowCenteredGramMatrix_apply (P : Measure Ω) (X₁ : Ω → Matrix (Fin n) (Fin d) ℝ)
    (a b : Fin d) :
    rowCenteredGramMatrix P X₁ a b =
      ∑ i : Fin n,
        TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i)) a b := by
  simp [rowCenteredGramMatrix_def, Matrix.sum_apply]

private lemma aemeasurable_toLp_vec {P : Measure Ω} {u : Ω → Fin d → ℝ}
    (hu : ∀ k : Fin d, AEMeasurable (fun ω ↦ u ω k) P) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 (u ω)) P :=
  (by fun_prop : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
    |>.comp_aemeasurable (aemeasurable_pi_iff.mpr hu)

private lemma aemeasurable_toLp_stacked {P : Measure Ω} {X₁ : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX₁ : ∀ (i : Fin n) (k : Fin d), AEMeasurable (fun ω ↦ X₁ ω i k) P) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2)) P :=
  (by fun_prop : Measurable (WithLp.toLp 2 :
      (Fin n × Fin d → ℝ) → EuclideanSpace ℝ (Fin n × Fin d)))
    |>.comp_aemeasurable (aemeasurable_pi_iff.mpr fun p ↦ hX₁ p.1 p.2)

private lemma memLp_two_toLp_vec {P : Measure Ω} {u : Ω → Fin d → ℝ}
    (hu : ∀ k : Fin d, MemLp (fun ω ↦ u ω k) 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 2 P := by
  have hm := aemeasurable_toLp_vec fun k ↦ (hu k).aestronglyMeasurable.aemeasurable
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  have heq : (fun ω ↦ ‖WithLp.toLp 2 (u ω)‖ ^ 2) = fun ω ↦ ∑ k : Fin d, (u ω k) ^ 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (hu k).integrable_sq

private lemma covMatrix_map_vec_apply {P : Measure Ω} {u : Ω → Fin d → ℝ}
    (hu : ∀ k : Fin d, MemLp (fun ω ↦ u ω k) 2 P) (a b : Fin d) :
    TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (u ω)) a b =
      cov[fun ω ↦ u ω a, fun ω ↦ u ω b; P] := by
  have hm := aemeasurable_toLp_vec fun k ↦ (hu k).aestronglyMeasurable.aemeasurable
  rw [TauCeti.covMatrix_apply]
  exact covariance_map
    (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z a)).aestronglyMeasurable
    (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z b)).aestronglyMeasurable hm

private lemma covMatrix_map_stacked_apply {P : Measure Ω}
    {X₁ : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX₁ : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 2 P)
    (p q : Fin n × Fin d) :
    TauCeti.covMatrix
        (P.map fun ω ↦ WithLp.toLp 2 (fun r : Fin n × Fin d ↦ X₁ ω r.1 r.2)) p q =
      cov[fun ω ↦ X₁ ω p.1 p.2, fun ω ↦ X₁ ω q.1 q.2; P] := by
  have hm := aemeasurable_toLp_stacked fun i k ↦ (hX₁ i k).aestronglyMeasurable.aemeasurable
  rw [TauCeti.covMatrix_apply]
  exact covariance_map
    (by fun_prop :
      Measurable (fun z : EuclideanSpace ℝ (Fin n × Fin d) ↦ z p)).aestronglyMeasurable
    (by fun_prop :
      Measurable (fun z : EuclideanSpace ℝ (Fin n × Fin d) ↦ z q)).aestronglyMeasurable hm

/-- `rowCenteredGramMatrix` is positive semidefinite whenever every entry of `X₁` is
square-integrable. -/
theorem posSemidef_rowCenteredGramMatrix {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX₁ : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 2 P) :
    (rowCenteredGramMatrix P X₁).PosSemidef := by
  rw [rowCenteredGramMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have hm := aemeasurable_toLp_vec fun k ↦ (hX₁ i k).aestronglyMeasurable.aemeasurable
  have hmem : MemLp id 2 (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr
      (memLp_two_toLp_vec fun k ↦ hX₁ i k)
  exact TauCeti.posSemidef_covMatrix _ hmem

/-- If `n > 0` and the stacked vectorized covariance of `X₁` is positive definite, then
`rowCenteredGramMatrix P X₁` is positive definite. -/
theorem posDef_rowCenteredGramMatrix_of_stacked {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 0 < n) {X₁ : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX₁ : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 2 P)
    (hcov : (TauCeti.covMatrix
      (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).PosDef) :
    (rowCenteredGramMatrix P X₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_rowCenteredGramMatrix hX₁).isHermitian fun v hv ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let w : Fin n × Fin d → ℝ := fun p ↦ if p.1 = i₀ then v p.2 else 0
  have hw_ne : w ≠ 0 := fun hw ↦ hv (funext fun k ↦ by simpa [w] using congrFun hw (i₀, k))
  have hpos_w : 0 < w ⬝ᵥ (TauCeti.covMatrix
      (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).mulVec w := by
    simpa [star_trivial] using hcov.dotProduct_mulVec_pos hw_ne
  have heq_w :
      w ⬝ᵥ (TauCeti.covMatrix
        (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).mulVec w =
        v ⬝ᵥ (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i₀))).mulVec v := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₀]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [w, ↓reduceIte]; congr 1
      rw [Finset.sum_eq_single i₀]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [↓reduceIte]
        rw [covMatrix_map_stacked_apply hX₁, covMatrix_map_vec_apply (fun k ↦ hX₁ i₀ k)]
      · intro j _ hj; simp [hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro i _ hi; simp [w, hi]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hpsd_i : ∀ i : Fin n,
      0 ≤ v ⬝ᵥ (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i))).mulVec v := fun i ↦ by
    have hm := aemeasurable_toLp_vec fun k ↦ (hX₁ i k).aestronglyMeasurable.aemeasurable
    have hmem : MemLp id 2 (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr (memLp_two_toLp_vec fun k ↦ hX₁ i k)
    exact (TauCeti.posSemidef_covMatrix _ hmem).dotProduct_mulVec_nonneg v
  have hle :
      v ⬝ᵥ (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i₀))).mulVec v ≤
        v ⬝ᵥ (rowCenteredGramMatrix P X₁).mulVec v := by
    rw [rowCenteredGramMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.single_le_sum (fun i _ ↦ hpsd_i i) (Finset.mem_univ i₀)
  exact (heq_w ▸ hpos_w).trans_le hle

/-! ### 2. Spectral and Frobenius lower bounds -/

/-- The smallest eigenvalue of a positive definite real `d × d` matrix (`d > 0`) is positive. -/
lemma posDef_eigenvaluesInc_zero_pos (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    0 < hA.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h := hA.eigenvalues_pos (e (⟨0, by simp [hd]⟩ : Fin (Fintype.card (Fin d))).rev)
  simpa [Matrix.IsHermitian.eigenvalues, e] using h

private lemma posDef_minEig_mul_dotProduct_le (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (v : Fin d → ℝ) :
    hA.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ * (v ⬝ᵥ v) ≤ v ⬝ᵥ A.mulVec v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact (Matrix.le_rayleighQuotient_iff hv).mp
      (hA.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hv)

private lemma frobenius_norm_sq_eq_sum_rows (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖W‖ ^ 2 = ∑ i : Fin d, W i ⬝ᵥ W i := by
  have htr : ‖W‖ ^ 2 = (W * Wᵀ).trace := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖W i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]

/-- Lower bound $\lambda_{\min}(A) \lambda_{\min}(B) \|W\|_F^2 \le \mathrm{tr}(A W B W^\top)$ for
positive definite matrices `A` and `B`. -/
lemma trace_mul_mul_transpose_ge (hd : 0 < d) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (W : Matrix (Fin d) (Fin d) ℝ) :
    hA.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ *
        hB.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ * ‖W‖ ^ 2 ≤
      (A * W * B * Wᵀ).trace := by
  let lA := hA.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
  let lB := hB.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
  let Bsqrt := CFC.sqrt B
  have hBsqrt_sym : Bsqrtᵀ = Bsqrt := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hBsq : Bsqrt * Bsqrt = B := by
    nth_rewrite 2 [← hBsqrt_sym]; exact hB.posSemidef.sqrt_mul_transpose_sqrt
  let Z := W * Bsqrt
  have hZZ : Z * Zᵀ = W * B * Wᵀ := by
    simp only [Z, Matrix.transpose_mul, hBsqrt_sym]
    rw [Matrix.mul_assoc W Bsqrt (Bsqrt * Wᵀ), ← Matrix.mul_assoc Bsqrt Bsqrt Wᵀ, hBsq,
      ← Matrix.mul_assoc]
  have hZ_trace : (A * W * B * Wᵀ).trace = ∑ j : Fin d, Zᵀ j ⬝ᵥ A.mulVec (Zᵀ j) := by
    rw [show A * W * B * Wᵀ = A * Z * Zᵀ by
          rw [Matrix.mul_assoc A W B, Matrix.mul_assoc A (W * B) Wᵀ, ← hZZ,
            ← Matrix.mul_assoc],
        Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply]
  have hZ_norm : (W * B * Wᵀ).trace = ∑ j : Fin d, Zᵀ j ⬝ᵥ Zᵀ j := by
    rw [← hZZ, Matrix.trace_mul_comm Z Zᵀ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct,
      Matrix.transpose_apply]
  have hstep1 : lA * (W * B * Wᵀ).trace ≤ (A * W * B * Wᵀ).trace := by
    rw [hZ_trace, hZ_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ posDef_minEig_mul_dotProduct_le hd hA (Zᵀ j)
  have hWBW : (W * B * Wᵀ).trace = ∑ i : Fin d, W i ⬝ᵥ B.mulVec (W i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstep2 : lB * ‖W‖ ^ 2 ≤ (W * B * Wᵀ).trace := by
    rw [hWBW, frobenius_norm_sq_eq_sum_rows, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ posDef_minEig_mul_dotProduct_le hd hB (W i)
  calc lA * lB * ‖W‖ ^ 2 = lA * (lB * ‖W‖ ^ 2) := by ring
    _ ≤ lA * (W * B * Wᵀ).trace :=
        mul_le_mul_of_nonneg_left hstep2 (posDef_eigenvaluesInc_zero_pos hd hA).le
    _ ≤ (A * W * B * Wᵀ).trace := hstep1

private lemma posDef_minEig_sq_dot_le_mulVec (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : Fin d → ℝ) :
    (hS.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩) ^ 2 * (v ⬝ᵥ v) ≤
      S.mulVec v ⬝ᵥ S.mulVec v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hvv_pos : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)) fun h ↦
        hv (funext fun k ↦ mul_self_eq_zero.mp ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp
        h.symm k (Finset.mem_univ k)
    have hmin := posDef_minEig_mul_dotProduct_le hd hS v
    have hl_pos := posDef_eigenvaluesInc_zero_pos hd hS
    have hcs : (v ⬝ᵥ S.mulVec v) ^ 2 ≤ (v ⬝ᵥ v) * (S.mulVec v ⬝ᵥ S.mulVec v) := by
      let ve : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      let we : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (S.mulVec v)
      have hinner : |inner ℝ ve we| ≤ ‖ve‖ * ‖we‖ := abs_real_inner_le_norm ve we
      have hsq : (inner ℝ ve we) ^ 2 ≤ (‖ve‖ * ‖we‖) ^ 2 := by
        nlinarith [abs_nonneg (inner ℝ ve we), norm_nonneg ve, norm_nonneg we, abs_le.mp hinner]
      have hdot1 : inner ℝ ve we = v ⬝ᵥ S.mulVec v := by
        simp [ve, we, PiLp.inner_apply, dotProduct, mul_comm]
      have hdot2 : ‖ve‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]; simp [ve, dotProduct, sq]
      have hdot3 : ‖we‖ ^ 2 = S.mulVec v ⬝ᵥ S.mulVec v := by
        rw [EuclideanSpace.norm_sq_eq]; simp [we, dotProduct, sq]
      rw [hdot1, mul_pow, hdot2, hdot3] at hsq
      exact hsq
    have hsq_le : (hS.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ * (v ⬝ᵥ v)) ^ 2 ≤
        (v ⬝ᵥ S.mulVec v) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hl_pos.le hvv_pos.le) hmin 2
    have hmul : (v ⬝ᵥ v) * ((hS.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩) ^ 2 * (v ⬝ᵥ v)) ≤
        (v ⬝ᵥ v) * (S.mulVec v ⬝ᵥ S.mulVec v) := by
      calc (v ⬝ᵥ v) * ((hS.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩) ^ 2 * (v ⬝ᵥ v))
          = (hS.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ * (v ⬝ᵥ v)) ^ 2 := by ring
        _ ≤ (v ⬝ᵥ v) * (S.mulVec v ⬝ᵥ S.mulVec v) := hsq_le.trans hcs
    exact le_of_mul_le_mul_left hmul hvv_pos

/-- Lower bound $\lambda_{\min}(A_x) \lambda_{\min}(S_X)^2 \lambda_{\min}(A_\beta) \|W\|_F^2 \le
\mathrm{tr}(A_x W S_X A_\beta S_X W^\top)$ for positive definite `Ax`, `SX`, and `Ab`. -/
lemma trace_mul_mul_mul_mul_transpose_ge (hd : 0 < d)
    {Ax SX Ab : Matrix (Fin d) (Fin d) ℝ}
    (hAx : Ax.PosDef) (hSX : SX.PosDef) (hAb : Ab.PosDef)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    hAx.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ *
        (hSX.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩) ^ 2 *
        hAb.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩ * ‖W‖ ^ 2 ≤
      (Ax * W * SX * Ab * SX * Wᵀ).trace := by
  let lAx := hAx.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
  let lSX := hSX.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
  let lAb := hAb.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
  have hSX_sym : SXᵀ = SX := hSX.isHermitian.eq
  have hmain := trace_mul_mul_transpose_ge hd hAx hAb (W * SX)
  have heq_tr : (Ax * (W * SX) * Ab * (W * SX)ᵀ).trace =
      (Ax * W * SX * Ab * SX * Wᵀ).trace := by
    rw [Matrix.transpose_mul, hSX_sym]; simp only [Matrix.mul_assoc]
  rw [heq_tr] at hmain
  have hWSX : lSX ^ 2 * ‖W‖ ^ 2 ≤ ‖W * SX‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum_rows, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow_eq : (W * SX) i = SX.mulVec (W i) := by
      ext j
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : SX k j = SX j k := congrFun (congrFun hSX_sym j) k
      rw [hkj, mul_comm]
    rw [hrow_eq]
    exact posDef_minEig_sq_dot_le_mulVec hd hSX (W i)
  have hlAx_pos := posDef_eigenvaluesInc_zero_pos hd hAx
  have hlAb_pos := posDef_eigenvaluesInc_zero_pos hd hAb
  calc lAx * lSX ^ 2 * lAb * ‖W‖ ^ 2
      = (lAx * lAb) * (lSX ^ 2 * ‖W‖ ^ 2) := by ring
    _ ≤ (lAx * lAb) * ‖W * SX‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hWSX (mul_nonneg hlAx_pos.le hlAb_pos.le)
    _ ≤ (Ax * W * SX * Ab * SX * Wᵀ).trace := hmain

/-! ### 3. Independence rearrangements and L² centering lemmas -/

private lemma map_triple_of_indepFun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hmA : Measurable A) (hmB : Measurable B) (hmC : Measurable C)
    (h1 : IndepFun A (fun ω ↦ (B ω, C ω)) P) (h2 : IndepFun B C P) :
    P.map (fun ω ↦ (A ω, B ω, C ω)) = (P.map A).prod ((P.map B).prod (P.map C)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hmA.aemeasurable
      (hmB.prodMk hmC).aemeasurable).mp h1,
    (indepFun_iff_map_prod_eq_prod_map_map hmB.aemeasurable hmC.aemeasurable).mp h2]

/-- Swap the first two components of a chain-independent triple `(A, B, C)`. -/
lemma indepFun_swap_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (h1 : IndepFun A (fun ω ↦ (B ω, C ω)) P) (h2 : IndepFun B C P) :
    IndepFun B (fun ω ↦ (A ω, C ω)) P := by
  let A' := hA.mk A; let B' := hB.mk B; let C' := hC.mk C
  have h1' := h1.congr hA.ae_eq_mk (hB.ae_eq_mk.prodMk hC.ae_eq_mk)
  have h2' := h2.congr hB.ae_eq_mk hC.ae_eq_mk
  have hmap1 := map_triple_of_indepFun hA.measurable_mk hB.measurable_mk hC.measurable_mk h1' h2'
  have hmap2 :
      P.map (fun ω ↦ (B' ω, A' ω, C' ω)) =
        (P.map B').prod ((P.map A').prod (P.map C')) := by
    refine Measure.ext_prod₃ fun {s t u} hs ht hu ↦ ?_
    have hpre : (fun ω ↦ (B' ω, A' ω, C' ω)) ⁻¹' (s ×ˢ t ×ˢ u) =
        (fun ω ↦ (A' ω, B' ω, C' ω)) ⁻¹' (t ×ˢ s ×ˢ u) := by ext ω; simp [and_left_comm]
    rw [Measure.map_apply (hB.measurable_mk.prodMk (hA.measurable_mk.prodMk hC.measurable_mk))
        (hs.prod (ht.prod hu)), hpre,
      ← Measure.map_apply (hA.measurable_mk.prodMk (hB.measurable_mk.prodMk hC.measurable_mk))
        (ht.prod (hs.prod hu)), hmap1,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    ring
  have hmap_ac : P.map (fun ω ↦ (A' ω, C' ω)) = (P.map A').prod (P.map C') :=
    (indepFun_iff_map_prod_eq_prod_map_map hA.measurable_mk.aemeasurable
      hC.measurable_mk.aemeasurable).mp (h1'.comp measurable_id measurable_snd)
  have hres' : IndepFun B' (fun ω ↦ (A' ω, C' ω)) P :=
    (indepFun_iff_map_prod_eq_prod_map_map hB.measurable_mk.aemeasurable
      (hA.measurable_mk.prodMk hC.measurable_mk).aemeasurable).mpr
      (by rw [hmap_ac]; exact hmap2)
  exact hres'.congr hB.ae_eq_mk.symm (hA.ae_eq_mk.symm.prodMk hC.ae_eq_mk.symm)

/-- Combine `(A, B)` as independent from `C` for a chain-independent triple `(A, B, C)`. -/
lemma indepFun_pair_of_indepFun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (h1 : IndepFun A (fun ω ↦ (B ω, C ω)) P) (h2 : IndepFun B C P) :
    IndepFun (fun ω ↦ (A ω, B ω)) C P := by
  let A' := hA.mk A; let B' := hB.mk B; let C' := hC.mk C
  have h1' := h1.congr hA.ae_eq_mk (hB.ae_eq_mk.prodMk hC.ae_eq_mk)
  have h2' := h2.congr hB.ae_eq_mk hC.ae_eq_mk
  have hmap1 := map_triple_of_indepFun hA.measurable_mk hB.measurable_mk hC.measurable_mk h1' h2'
  have hmap2 :
      P.map (fun ω ↦ ((A' ω, B' ω), C' ω)) =
        ((P.map A').prod (P.map B')).prod (P.map C') := by
    refine Measure.ext_prod₃' fun {s t u} hs ht hu ↦ ?_
    have hpre : (fun ω ↦ ((A' ω, B' ω), C' ω)) ⁻¹' ((s ×ˢ t) ×ˢ u) =
        (fun ω ↦ (A' ω, B' ω, C' ω)) ⁻¹' (s ×ˢ t ×ˢ u) := by ext ω; simp [and_assoc]
    rw [Measure.map_apply ((hA.measurable_mk.prodMk hB.measurable_mk).prodMk hC.measurable_mk)
        ((hs.prod ht).prod hu), hpre,
      ← Measure.map_apply (hA.measurable_mk.prodMk (hB.measurable_mk.prodMk hC.measurable_mk))
        (hs.prod (ht.prod hu)), hmap1,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    ring
  have hmap_ab : P.map (fun ω ↦ (A' ω, B' ω)) = (P.map A').prod (P.map B') :=
    (indepFun_iff_map_prod_eq_prod_map_map hA.measurable_mk.aemeasurable
      hB.measurable_mk.aemeasurable).mp (h1'.comp measurable_id measurable_fst)
  have hres' : IndepFun (fun ω ↦ (A' ω, B' ω)) C' P :=
    (indepFun_iff_map_prod_eq_prod_map_map
      (hA.measurable_mk.prodMk hB.measurable_mk).aemeasurable hC.measurable_mk.aemeasurable).mpr
      (by rw [hmap_ab]; exact hmap2)
  exact hres'.congr (hA.ae_eq_mk.symm.prodMk hB.ae_eq_mk.symm) hC.ae_eq_mk.symm

/-- Product of independent `L²` real random variables is `L²`. -/
lemma memLp_two_mul_of_indepFun {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hind : IndepFun f g P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  refine (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  have heq : (fun ω ↦ (f * g) ω ^ 2) = fun ω ↦ (f ω) ^ 2 * (g ω) ^ 2 :=
    funext fun _ ↦ by dsimp; ring
  rw [heq]
  exact (hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    hf.integrable_sq hg.integrable_sq

private lemma integral_sub_integral_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Orthogonal `L²` Pythagorean lower bound `∫ f^2 ≤ ∫ (f + g)^2`. -/
lemma integral_sq_le_integral_add_sq {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hfg : ∫ ω, f ω * g ω ∂P = 0) :
    ∫ ω, (f ω) ^ 2 ∂P ≤ ∫ ω, (f ω + g ω) ^ 2 ∂P := by
  have h12 : Integrable (fun ω ↦ (f ω) ^ 2 + (g ω) ^ 2) P :=
    hf.integrable_sq.add hg.integrable_sq
  have h3 : Integrable (fun ω ↦ 2 * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul 2
  rw [show (fun ω ↦ (f ω + g ω) ^ 2) = fun ω ↦ ((f ω) ^ 2 + (g ω) ^ 2) + 2 * (f ω * g ω) from
      funext fun _ ↦ by ring,
    integral_add h12 h3, integral_add hf.integrable_sq hg.integrable_sq, integral_const_mul,
    hfg, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Orthogonality of a zero-mean sum `∑ Z_k c_k` against a factor `f` determined by an independent
reference variable `R`. -/
lemma integral_sum_mul_zero_mean_indep {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ι → ℝ} {R : Ω → α}
    (hind : IndepFun Z R P) (hZ_mem : ∀ k : ι, MemLp (fun ω ↦ Z ω k) 2 P)
    (hZ_zero : ∀ k : ι, ∫ ω, Z ω k ∂P = 0)
    {c : ι → Ω → ℝ} (hc_meas : ∀ k : ι, ∃ g : α → ℝ, Measurable g ∧ c k = g ∘ R)
    (hc_mem : ∀ k : ι, MemLp (c k) 2 P)
    {f : Ω → ℝ} (hf_meas : ∃ gf : α → ℝ, Measurable gf ∧ f = gf ∘ R)
    (hf_mem : MemLp f 2 P) :
    ∫ ω, (∑ k : ι, Z ω k * c k ω) * f ω ∂P = 0 := by
  have hcomp (k : ι) : IndepFun (fun ω ↦ Z ω k) (fun ω ↦ c k ω * f ω) P := by
    obtain ⟨gk, hgk_m, hgk⟩ := hc_meas k
    obtain ⟨gf, hgf_m, hgf⟩ := hf_meas
    rw [show (fun ω ↦ c k ω * f ω) = (fun r ↦ gk r * gf r) ∘ R from
      funext fun ω ↦ by simp [hgk, hgf]]
    exact hind.comp (measurable_pi_apply k) (hgk_m.mul hgf_m)
  have hint (k : ι) : Integrable (fun ω ↦ Z ω k * (c k ω * f ω)) P :=
    (hcomp k).integrable_mul ((hZ_mem k).integrable one_le_two) ((hc_mem k).integrable_mul hf_mem)
  have heq : (fun ω ↦ (∑ k : ι, Z ω k * c k ω) * f ω) =
      fun ω ↦ ∑ k : ι, Z ω k * (c k ω * f ω) := by
    ext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [(hcomp k).integral_fun_mul_eq_mul_integral (hZ_mem k).aestronglyMeasurable
    ((hc_mem k).integrable_mul hf_mem).aestronglyMeasurable, hZ_zero k, zero_mul]

/-- Lower bound $\mathbb{E}[(u_1^\top A v)^2] \le \mathbb{E}[(u^\top A v)^2]$ when
$u = u_1 + u_2$ and $u_1$ is zero-mean and independent of $(A, u_2, v)$. -/
lemma integral_quad_split_left {P : Measure Ω} [IsProbabilityMeasure P]
    {u u₁ u₂ v : Ω → Fin d → ℝ} {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hu : ∀ ω, u ω = u₁ ω + u₂ ω)
    (hu₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ u₁ ω k) 2 P)
    (hu₁_zero : ∀ k : Fin d, ∫ ω, u₁ ω k ∂P = 0)
    (hind : IndepFun u₁ (fun ω ↦ (A ω, u₂ ω, v ω)) P)
    (hc_mem : ∀ k : Fin d, MemLp (fun ω ↦ (A ω).mulVec (v ω) k) 2 P)
    (hf₂_mem : MemLp (fun ω ↦ u₂ ω ⬝ᵥ (A ω).mulVec (v ω)) 2 P) :
    ∫ ω, (u₁ ω ⬝ᵥ (A ω).mulVec (v ω)) ^ 2 ∂P ≤
      ∫ ω, (u ω ⬝ᵥ (A ω).mulVec (v ω)) ^ 2 ∂P := by
  let Q := Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)
  have hgm (k : Fin d) : Measurable (fun q : Q ↦ q.1.mulVec q.2.2 k) := by
    rw [show (fun q : Q ↦ q.1.mulVec q.2.2 k) = fun q : Q ↦ ∑ l : Fin d, q.1 k l * q.2.2 l from
      rfl]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    have hq1 : Measurable (fun q : Q ↦ q.1 k l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp
        (measurable_fst : Measurable fun q : Q ↦ (q.1 : Fin d → Fin d → ℝ)))
    exact hq1.mul ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))
  have hf₁_mem : MemLp (fun ω ↦ u₁ ω ⬝ᵥ (A ω).mulVec (v ω)) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦
      memLp_two_mul_of_indepFun (hu₁_mem k) (hc_mem k) (hind.comp (measurable_pi_apply k) (hgm k))
  have hcross :
      ∫ ω, (u₁ ω ⬝ᵥ (A ω).mulVec (v ω)) * (u₂ ω ⬝ᵥ (A ω).mulVec (v ω)) ∂P = 0 :=
    integral_sum_mul_zero_mean_indep hind hu₁_mem hu₁_zero
      (fun k ↦ ⟨fun q : Q ↦ q.1.mulVec q.2.2 k, hgm k, rfl⟩) hc_mem
      ⟨fun q : Q ↦ q.2.1 ⬝ᵥ q.1.mulVec q.2.2, by
        rw [show (fun q : Q ↦ q.2.1 ⬝ᵥ q.1.mulVec q.2.2) =
            fun q : Q ↦ ∑ k : Fin d, q.2.1 k * q.1.mulVec q.2.2 k from rfl]
        exact Finset.measurable_sum Finset.univ fun k _ ↦
          ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).mul (hgm k),
        rfl⟩ hf₂_mem
  rw [show (fun ω ↦ (u ω ⬝ᵥ (A ω).mulVec (v ω)) ^ 2) =
      fun ω ↦ (u₁ ω ⬝ᵥ (A ω).mulVec (v ω) + u₂ ω ⬝ᵥ (A ω).mulVec (v ω)) ^ 2 from
    funext fun ω ↦ by simp only [hu ω, add_dotProduct]]
  exact integral_sq_le_integral_add_sq hf₁_mem hf₂_mem hcross

/-- Covariance matrix entry of a centered random vector `u'`. -/
lemma integral_centered_mul_eq_covMatrix {P : Measure Ω}
    {u : Ω → Fin d → ℝ} (hu : ∀ k : Fin d, MemLp (fun ω ↦ u ω k) 2 P)
    {u' : Ω → Fin d → ℝ} (hu' : ∀ ω k, u' ω k = u ω k - ∫ ω', u ω' k ∂P)
    (a b : Fin d) :
    ∫ ω, u' ω a * u' ω b ∂P =
      TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (u ω)) a b := by
  rw [covMatrix_map_vec_apply hu a b, covariance]
  congr 1 with ω; rw [hu' ω a, hu' ω b]

/-- Square-integrability of `uᵀ W v` for independent `L²` random vectors `u, v`. -/
lemma memLp_two_dot_mulVec_of_indepFun {P : Measure Ω} {u v : Ω → Fin d → ℝ}
    (hu : ∀ k : Fin d, MemLp (fun ω ↦ u ω k) 2 P)
    (hv : ∀ k : Fin d, MemLp (fun ω ↦ v ω k) 2 P)
    (hind : IndepFun u v P) (W : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun ω ↦ u ω ⬝ᵥ W.mulVec (v ω)) 2 P := by
  rw [show (fun ω ↦ u ω ⬝ᵥ W.mulVec (v ω)) =
      fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, W a b * (u ω a * v ω b) from funext fun ω ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦
    (memLp_two_mul_of_indepFun (hu a) (hv b)
      (hind.comp (measurable_pi_apply a) (measurable_pi_apply b))).const_mul (W a b)

/-- Trace formula $\mathbb{E}[(u'^\top W v')^2] = \mathrm{tr}(\Sigma_u W \Sigma_v W^\top)$ for
independent `L²` random vectors `u, v` and their centered versions `u', v'`. -/
lemma integral_dot_mulVec_sq_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {u u' v v' : Ω → Fin d → ℝ}
    (hu_mem : ∀ k : Fin d, MemLp (fun ω ↦ u ω k) 2 P)
    (hv_mem : ∀ k : Fin d, MemLp (fun ω ↦ v ω k) 2 P)
    (hu' : ∀ ω k, u' ω k = u ω k - ∫ ω', u ω' k ∂P)
    (hv' : ∀ ω k, v' ω k = v ω k - ∫ ω', v ω' k ∂P)
    (hind : IndepFun u v P)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, (u' ω ⬝ᵥ W.mulVec (v' ω)) ^ 2 ∂P =
      (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (u ω)) * W *
        TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (v ω)) * Wᵀ).trace := by
  have hu'_mem (k : Fin d) : MemLp (fun ω ↦ u' ω k) 2 P := by
    rw [show (fun ω ↦ u' ω k) = fun ω ↦ u ω k - ∫ ω', u ω' k ∂P from funext (hu' · k)]
    exact (hu_mem k).sub (memLp_const _)
  have hv'_mem (k : Fin d) : MemLp (fun ω ↦ v' ω k) 2 P := by
    rw [show (fun ω ↦ v' ω k) = fun ω ↦ v ω k - ∫ ω', v ω' k ∂P from funext (hv' · k)]
    exact (hv_mem k).sub (memLp_const _)
  have hind' : IndepFun u' v' P := by
    let fu : (Fin d → ℝ) → (Fin d → ℝ) := fun y k ↦ y k - ∫ ω', u ω' k ∂P
    let fv : (Fin d → ℝ) → (Fin d → ℝ) := fun y k ↦ y k - ∫ ω', v ω' k ∂P
    have hfu : Measurable fu :=
      Measurable.of_eval fun k ↦ (measurable_pi_apply k).sub measurable_const
    have hfv : Measurable fv :=
      Measurable.of_eval fun k ↦ (measurable_pi_apply k).sub measurable_const
    rw [show u' = fu ∘ u from funext fun ω ↦ funext (hu' ω),
      show v' = fv ∘ v from funext fun ω ↦ funext (hv' ω)]
    exact hind.comp hfu hfv
  have hint_term (a₁ a₂ b₁ b₂ : Fin d) :
      Integrable (fun ω ↦ (W a₁ b₁ * W a₂ b₂) * ((u' ω a₁ * u' ω a₂) * (v' ω b₁ * v' ω b₂)))
        P := by
    let fu : (Fin d → ℝ) → ℝ := fun y ↦ y a₁ * y a₂
    let fv : (Fin d → ℝ) → ℝ := fun y ↦ y b₁ * y b₂
    have hind_t : IndepFun (fun ω ↦ u' ω a₁ * u' ω a₂) (fun ω ↦ v' ω b₁ * v' ω b₂) P :=
      hind'.comp ((measurable_pi_apply a₁).mul (measurable_pi_apply a₂) : Measurable fu)
        ((measurable_pi_apply b₁).mul (measurable_pi_apply b₂) : Measurable fv)
    exact (hind_t.integrable_mul ((hu'_mem a₁).integrable_mul (hu'_mem a₂))
      ((hv'_mem b₁).integrable_mul (hv'_mem b₂))).const_mul (W a₁ b₁ * W a₂ b₂)
  have hsq : (fun ω ↦ (u' ω ⬝ᵥ W.mulVec (v' ω)) ^ 2) =
      fun ω ↦ ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
        (W a₁ b₁ * W a₂ b₂) * ((u' ω a₁ * u' ω a₂) * (v' ω b₁ * v' ω b₂)) := by
    ext ω
    have h1 : u' ω ⬝ᵥ W.mulVec (v' ω) = ∑ a : Fin d, ∑ b : Fin d, W a b * (u' ω a * v' ω b) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let Su := TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (u ω))
  let Sv := TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (v ω))
  have hterm (a₁ a₂ b₁ b₂ : Fin d) :
      ∫ ω, (W a₁ b₁ * W a₂ b₂) * ((u' ω a₁ * u' ω a₂) * (v' ω b₁ * v' ω b₂)) ∂P =
        (W a₁ b₁ * W a₂ b₂) * (Su a₁ a₂ * Sv b₁ b₂) := by
    let fu : (Fin d → ℝ) → ℝ := fun y ↦ y a₁ * y a₂
    let fv : (Fin d → ℝ) → ℝ := fun y ↦ y b₁ * y b₂
    have hind_t : IndepFun (fun ω ↦ u' ω a₁ * u' ω a₂) (fun ω ↦ v' ω b₁ * v' ω b₂) P :=
      hind'.comp ((measurable_pi_apply a₁).mul (measurable_pi_apply a₂) : Measurable fu)
        ((measurable_pi_apply b₁).mul (measurable_pi_apply b₂) : Measurable fv)
    have hmul := hind_t.integral_fun_mul_eq_mul_integral
      ((hu'_mem a₁).aestronglyMeasurable.mul (hu'_mem a₂).aestronglyMeasurable)
      ((hv'_mem b₁).aestronglyMeasurable.mul (hv'_mem b₂).aestronglyMeasurable)
    rw [integral_const_mul]
    exact congrArg ((W a₁ b₁ * W a₂ b₂) * ·)
      (by rw [hmul, integral_centered_mul_eq_covMatrix hu_mem hu' a₁ a₂,
        integral_centered_mul_eq_covMatrix hv_mem hv' b₁ b₂])
  have hsum :
      ∫ ω, (∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          (W a₁ b₁ * W a₂ b₂) * ((u' ω a₁ * u' ω a₂) * (v' ω b₁ * v' ω b₂))) ∂P =
        ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          (W a₁ b₁ * W a₂ b₂) * (Su a₁ a₂ * Sv b₁ b₂) := by
    rw [integral_finsetSum _ fun a₁ _ ↦ integrable_finsetSum _ fun a₂ _ ↦
      integrable_finsetSum _ fun b₁ _ ↦ integrable_finsetSum _ fun b₂ _ ↦ hint_term a₁ a₂ b₁ b₂]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [integral_finsetSum _ fun a₂ _ ↦ integrable_finsetSum _ fun b₁ _ ↦
      integrable_finsetSum _ fun b₂ _ ↦ hint_term a₁ a₂ b₁ b₂]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [integral_finsetSum _ fun b₁ _ ↦ integrable_finsetSum _ fun b₂ _ ↦
      hint_term a₁ a₂ b₁ b₂]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [integral_finsetSum _ fun b₂ _ ↦ hint_term a₁ a₂ b₁ b₂]
    exact Finset.sum_congr rfl fun b₂ _ ↦ hterm a₁ a₂ b₁ b₂
  have hSu_symm (a₁ a₂ : Fin d) : Su a₁ a₂ = Su a₂ a₁ := by
    dsimp [Su]
    rw [← integral_centered_mul_eq_covMatrix hu_mem hu' a₁ a₂,
      ← integral_centered_mul_eq_covMatrix hu_mem hu' a₂ a₁]
    congr 1 with ω; ring
  have htrace : (Su * W * Sv * Wᵀ).trace =
      ∑ a₂ : Fin d, ∑ b₂ : Fin d, ∑ b₁ : Fin d, ∑ a₁ : Fin d,
        (W a₁ b₁ * W a₂ b₂) * (Su a₁ a₂ * Sv b₁ b₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a₁ _ ↦ by rw [hSu_symm a₁ a₂]; ring
  rw [hsq, hsum, htrace]
  have hr1 :
      (∑ a₂ : Fin d, ∑ b₂ : Fin d, ∑ b₁ : Fin d, ∑ a₁ : Fin d,
        (W a₁ b₁ * W a₂ b₂) * (Su a₁ a₂ * Sv b₁ b₂)) =
      ∑ a₂ : Fin d, ∑ b₂ : Fin d, ∑ a₁ : Fin d, ∑ b₁ : Fin d,
        (W a₁ b₁ * W a₂ b₂) * (Su a₁ a₂ * Sv b₁ b₂) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hr2 :
      (∑ a₂ : Fin d, ∑ b₂ : Fin d, ∑ a₁ : Fin d, ∑ b₁ : Fin d,
        (W a₁ b₁ * W a₂ b₂) * (Su a₁ a₂ * Sv b₁ b₂)) =
      ∑ a₂ : Fin d, ∑ a₁ : Fin d, ∑ b₂ : Fin d, ∑ b₁ : Fin d,
        (W a₁ b₁ * W a₂ b₂) * (Su a₁ a₂ * Sv b₁ b₂) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hr1, hr2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Coordinate projection measurability for matrix-valued functions. -/
lemma measurable_matrix_entry {α : Type*} [MeasurableSpace α] {m k : ℕ}
    {f : α → Matrix (Fin m) (Fin k) ℝ} (hf : Measurable f) (i : Fin m) (j : Fin k) :
    Measurable (fun a ↦ f a i j) := by
  have hf' : Measurable (fun a ↦ (f a : Fin m → Fin k → ℝ)) := hf
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf')

/-- Strong convexity of `pgdRisk` in the degenerate dimension `d = 0`. -/
lemma strongConvexOn_pgdRisk_fin_zero {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin 0) ℝ} {x β : Ω → Fin 0 → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} :
    StrongConvexOn (Set.univ : Set (Matrix (Fin 0) (Fin 0) ℝ)) 1
      (pgdRisk P X x β ξ ξ_query) := by
  refine ⟨convex_univ, fun U _ V _ a b _ _ hab ↦ ?_⟩
  have hUV : U = V := Subsingleton.elim U V; subst hUV
  dsimp only
  rw [show a • U + b • U = U from by rw [← add_smul, hab, one_smul], sub_self, norm_zero]
  simp only [smul_eq_mul]
  rw [← add_mul, hab, one_mul]
  norm_num

/-- `HolderTriple 4 4 2` in `ℝ≥0∞`. -/
lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨(ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp (by
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]
    simp; norm_num)⟩

/-- `HolderTriple 8 8 4` in `ℝ≥0∞`. -/
lemma holderTriple_eight_eight_four : ENNReal.HolderTriple 8 8 4 :=
  ⟨(ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp (by
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]
    simp; norm_num)⟩

/-- Square-integrability of `(u₁ + u₂)ᵀ W (v₁ + v₂)` when all components are in `L⁴`. -/
lemma memLp_two_dot_mulVec_add {P : Measure Ω}
    {u₁ u₂ v₁ v₂ : Ω → Fin d → ℝ}
    (hu₁ : ∀ k : Fin d, MemLp (fun ω ↦ u₁ ω k) 4 P)
    (hu₂ : ∀ k : Fin d, MemLp (fun ω ↦ u₂ ω k) 4 P)
    (hv₁ : ∀ k : Fin d, MemLp (fun ω ↦ v₁ ω k) 4 P)
    (hv₂ : ∀ k : Fin d, MemLp (fun ω ↦ v₂ ω k) 4 P)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun ω ↦ (u₁ ω + u₂ ω) ⬝ᵥ W.mulVec (v₁ ω + v₂ ω)) 2 P := by
  rw [show (fun ω ↦ (u₁ ω + u₂ ω) ⬝ᵥ W.mulVec (v₁ ω + v₂ ω)) =
      fun ω ↦ ∑ k : Fin d, ∑ l : Fin d, W k l * ((u₁ ω k + u₂ ω k) * (v₁ ω l + v₂ ω l)) from
    funext fun ω ↦ by
      simp only [Pi.add_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦
    (((hu₁ k).add (hu₂ k)).fun_mul ((hv₁ l).add (hv₂ l)) (r := 2)
      (hpqr := holderTriple_four_four_two)).const_mul _

/-- Product of three `L⁸` functions is `L²`. -/
lemma memLp_two_three_mul {P : Measure Ω} [IsFiniteMeasure P] {a b c : Ω → ℝ}
    (ha : MemLp a 8 P) (hb : MemLp b 8 P) (hc : MemLp c 8 P) :
    MemLp (fun ω ↦ a ω * b ω * c ω) 2 P := by
  have hab : MemLp (fun ω ↦ a ω * b ω) 4 P :=
    ha.fun_mul hb (r := 4) (hpqr := holderTriple_eight_eight_four)
  have hc4 : MemLp c 4 P := hc.mono_exponent (by norm_num)
  exact hab.fun_mul hc4 (r := 2) (hpqr := holderTriple_four_four_two)

private lemma memLp_two_four_mul {P : Measure Ω} {a b c e : Ω → ℝ}
    (ha : MemLp a 8 P) (hb : MemLp b 8 P) (hc : MemLp c 8 P) (he : MemLp e 8 P) :
    MemLp (fun ω ↦ a ω * b ω * c ω * e ω) 2 P := by
  have hab : MemLp (fun ω ↦ a ω * b ω) 4 P :=
    ha.fun_mul hb (r := 4) (hpqr := holderTriple_eight_eight_four)
  have hce : MemLp (fun ω ↦ c ω * e ω) 4 P :=
    hc.fun_mul he (r := 4) (hpqr := holderTriple_eight_eight_four)
  simpa only [mul_assoc] using (hab.fun_mul hce (r := 2) (hpqr := holderTriple_four_four_two))

/-- Square-integrability of `uᵀ (W Xᵀ X) v` when entries of `X, u, v` are in `L⁸`. -/
lemma memLp_two_quad_gram_mul {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {u v : Ω → Fin d → ℝ}
    (hX : ∀ i k, MemLp (fun ω ↦ X ω i k) 8 P)
    (hu : ∀ k, MemLp (fun ω ↦ u ω k) 8 P)
    (hv : ∀ k, MemLp (fun ω ↦ v ω k) 8 P) (W : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun ω ↦ u ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (v ω)) 2 P := by
  have heq : (fun ω ↦ u ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (v ω)) =
      fun ω ↦ ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin n, ∑ p : Fin d,
        W k l * (u ω k * X ω i l * X ω i p * v ω p) := by
    ext ω
    rw [dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [Finset.mul_sum]
    have h1 : (∑ p : Fin d, u ω k * ((∑ i : Fin n, (∑ l : Fin d, W k l * X ω i l) *
        X ω i p) * v ω p)) =
        ∑ p : Fin d, ∑ i : Fin n, ∑ l : Fin d,
          W k l * (u ω k * X ω i l * X ω i p * v ω p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 : (∑ p : Fin d, ∑ i : Fin n, ∑ l : Fin d,
        W k l * (u ω k * X ω i l * X ω i p * v ω p)) =
        ∑ p : Fin d, ∑ l : Fin d, ∑ i : Fin n,
          W k l * (u ω k * X ω i l * X ω i p * v ω p) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  rw [heq]
  exact memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun p _ ↦
      (memLp_two_four_mul (hu k) (hX i l) (hX i p) (hv p)).const_mul _

end GramSpectralHelpers

end Papers.arxiv_2407_10005
