module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.OSNAPSpectralCond
public import Papers.arxiv_2408_08494.DenseJLPCP
import TauCeti.Probability.Moments.HansonWright
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Block-OSNAP Projection-Cost Preservation (`arXiv:2408.08494`, Lemma 3.5(3))

Proves the repaired block-OSNAP projection-cost preservation theorem (`osnap_isColumnPCP`,
Lemma 3.5(3)): for every `1 ≤ k`, `0 < ε ≤ 1 / 2`, `0 < δ ≤ 1 / 2`, there exist oblivious
parameters `s, b ≥ 1` with total sketch dimension `m = s * b ≤ C_m * k * log(k / δ) / ε²`
(matching `main.tex:497` with zero extra `log(1/ε)` factor) and column sparsity
`s ≤ C_s * log(k / δ) * log(k / (ε * δ)) / ε` (repairing the literal `δ`-independent sparsity
claim refuted by `osnap_literal_sparsity_counterexample`) such that for every fixed
`A : Matrix (Fin n) (Fin d) ℝ`, a draw `S ~ osnapMeasure s b n` is an `(ε, 0, k)`-column PCP
of `A` with probability at least `1 - δ`.

## Main results

- `Papers.arxiv_2408_08494.osnap_tailFrob_tail`: tail Frobenius concentration `≤ δ / 2` via
  hash Chernoff + conditional Rademacher Hanson–Wright.
- `Papers.arxiv_2408_08494.osnap_isColumnPCP`: Lemma 3.5(3) (repaired OSNAP PCP).
-/

open MeasureTheory ProbabilityTheory Matrix Matrix.OrderedSVD
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2408_08494

public section

/-! ### Tail Frobenius concentration for block-OSNAP via Hash Chernoff + Hanson–Wright -/

/-- Off-diagonal within-bucket Gram matrix of `W` for a single hash block `h : Fin n → Fin b`. -/
private noncomputable def tailBlockMat {n d b : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (h : Fin n → Fin b) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ h i = h j then (W * Wᵀ) i j else 0

private lemma tailBlockMat_isHermitian {n d b : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (h : Fin n → Fin b) : (tailBlockMat W h).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, tailBlockMat, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hij : j = i
  · subst hij; simp
  · by_cases hh : h j = h i
    · have h1 : j ≠ i ∧ h j = h i := ⟨hij, hh⟩
      have h2 : i ≠ j ∧ h i = h j := ⟨Ne.symm hij, hh.symm⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    · have h1 : ¬ (j ≠ i ∧ h j = h i) := fun h' ↦ hh h'.2
      have h2 : ¬ (i ≠ j ∧ h i = h j) := fun h' ↦ hh h'.2.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]

private lemma sum_sq_mul_transpose_le_trace {n d : ℕ} {W : Matrix (Fin n) (Fin d) ℝ}
    (hW_op : spectralOpNorm W ≤ 1) :
    ∑ i : Fin n, ∑ j : Fin n, ((W * Wᵀ) i j) ^ 2 ≤ (Wᵀ * W).trace := by
  have h1W := posSemidef_one_sub_gram_of_opNorm_le_one hW_op
  have hG : (Wᵀ * W).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self W
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, ((W * Wᵀ) i j) ^ 2 = ((Wᵀ * W) * (Wᵀ * W)).trace := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, ((W * Wᵀ) i j) ^ 2 = ((W * Wᵀ) * (W * Wᵀ)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : (W * Wᵀ) j i = (W * Wᵀ) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hsym
      rw [hsym]
    rw [h1, Matrix.mul_assoc, Matrix.trace_mul_comm W, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Wᵀ * W)]
  rw [hsum_eq]
  have hH := hG.isHermitian
  have hG2_le : (Wᵀ * W - (Wᵀ * W) * (Wᵀ * W)).PosSemidef := by
    have heq : Wᵀ * W - (Wᵀ * W) * (Wᵀ * W) = cfc (fun x : ℝ ↦ x - x * x) (Wᵀ * W) := by
      rw [cfc_sub (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x * x),
        cfc_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x), cfc_id' ℝ (Wᵀ * W)]
    rw [heq]
    refine isHermitian_cfc_posSemidef_of_nonneg hH fun i ↦ ?_
    have h0 := hG.eigenvalues_nonneg i
    have h1 : hH.eigenvalues i ≤ 1 := by
      let u : Fin d → ℝ := hH.eigenvectorBasis i
      have hu_norm : u ⬝ᵥ u = 1 := by
        have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
          rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq, u] using hsq
      have hnn := h1W.dotProduct_mulVec_nonneg u
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hH.mulVec_eigenvectorBasis i,
        dotProduct_smul, smul_eq_mul, star_trivial, hu_norm, mul_one] at hnn
      linarith
    nlinarith
  have htr_nn : 0 ≤ (Wᵀ * W - (Wᵀ * W) * (Wᵀ * W)).trace := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hG2_le.dotProduct_mulVec_nonneg (Pi.single i 1)
  rw [Matrix.trace_sub] at htr_nn
  linarith

private lemma tailBlockMat_frob_sq_le {n d b : ℕ} {W : Matrix (Fin n) (Fin d) ℝ}
    (hW_op : spectralOpNorm W ≤ 1) (h : Fin n → Fin b) :
    ∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W h i j) ^ 2 ≤ (Wᵀ * W).trace := by
  calc ∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W h i j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, ((W * Wᵀ) i j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simp only [tailBlockMat, Matrix.of_apply]
        split_ifs
        · exact le_rfl
        · simp [sq_nonneg]
    _ ≤ (Wᵀ * W).trace := sum_sq_mul_transpose_le_trace hW_op

private lemma tailBlockMat_opNorm_le_one {n d b : ℕ} {W : Matrix (Fin n) (Fin d) ℝ}
    (hW_op : spectralOpNorm W ≤ 1) (h : Fin n → Fin b) :
    spectralOpNorm (tailBlockMat W h) ≤ 1 := by
  have hH := tailBlockMat_isHermitian W h
  have hquad : ∀ v : Fin n → ℝ, |v ⬝ᵥ tailBlockMat W h *ᵥ v| ≤ v ⬝ᵥ v := by
    intro v
    have hident : v ⬝ᵥ tailBlockMat W h *ᵥ v =
        (∑ r : Fin b, ∑ c : Fin d, (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2) -
        ∑ i : Fin n, rowNormSq W i * v i ^ 2 := by
      have hlhs : v ⬝ᵥ tailBlockMat W h *ᵥ v =
          (∑ i : Fin n, ∑ j : Fin n,
            if h i = h j then (W * Wᵀ) i j * v i * v j else 0) -
          ∑ i : Fin n, rowNormSq W i * v i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, tailBlockMat, Matrix.of_apply, Finset.mul_sum]
        have hdiag : ∑ i : Fin n, rowNormSq W i * v i ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, if i = j then (W * Wᵀ) i j * v i * v j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_ite_eq Finset.univ i]
          simp only [Finset.mem_univ, ↓reduceIte, rowNormSq_eq_sum, Matrix.mul_apply,
            Matrix.transpose_apply, sq]
          ring
        rw [hdiag, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hh : h i = h j <;> simp [hij, hh]; ring
      rw [hlhs]
      congr 1
      have hterm : ∀ r : Fin b,
          ∑ c : Fin d, (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            if h i = r ∧ h j = r then (W * Wᵀ) i j * v i * v j else 0 := by
        intro r
        have hsq : ∀ c : Fin d,
            (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n,
              if h i = r ∧ h j = r then W i c * W j c * v i * v j else 0 := by
          intro c
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hi : h i = r <;> by_cases hj : h j = r <;> simp [hi, hj]; ring
        simp_rw [hsq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : h i = r ∧ h j = r
        · simp only [hij, and_self, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.sum_mul]
        · simp [hij]
      simp_rw [hterm]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hh : h i = h j
      · rw [Finset.sum_eq_single (h i)]
        · simp [hh]
        · intro r _ hr; simp [Ne.symm hr]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · simp only [hh, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have : ¬ (h i = r ∧ h j = r) := fun ⟨a, b'⟩ ↦ hh (a.trans b'.symm)
        simp [this]
    rw [hident]
    have hpart1_nn : 0 ≤ ∑ r : Fin b, ∑ c : Fin d,
        (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpart1_le : ∑ r : Fin b, ∑ c : Fin d,
        (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2 ≤ v ⬝ᵥ v := by
      have hWt : spectralOpNorm Wᵀ ≤ 1 := by rw [spectralOpNorm_transpose]; exact hW_op
      have hr_le : ∀ r : Fin b, ∑ c : Fin d,
          (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2 ≤
          ∑ i : Fin n, if h i = r then v i ^ 2 else 0 := by
        intro r
        let vr : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if h i = r then v i else 0
        have h1 : ∑ c : Fin d, (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2 =
            ‖Matrix.toEuclideanLin Wᵀ vr‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          congr 1
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, vr]
          refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        have h2 : ∑ i : Fin n, (if h i = r then v i ^ 2 else 0) = ‖vr‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [vr, Real.norm_eq_abs, sq_abs]; split_ifs <;> simp
        rw [h1, h2]
        have hle : ‖Matrix.toEuclideanLin Wᵀ vr‖ ≤ ‖vr‖ :=
          (norm_toEuclideanLin_le_spectralOpNorm_mul Wᵀ vr).trans
            (by nlinarith [norm_nonneg vr])
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      calc ∑ r : Fin b, ∑ c : Fin d, (∑ i : Fin n, if h i = r then W i c * v i else 0) ^ 2
          ≤ ∑ r : Fin b, ∑ i : Fin n, if h i = r then v i ^ 2 else 0 :=
            Finset.sum_le_sum fun r _ ↦ hr_le r
        _ = ∑ i : Fin n, ∑ r : Fin b, if h i = r then v i ^ 2 else 0 := Finset.sum_comm
        _ = v ⬝ᵥ v := by
            simp only [dotProduct, sq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single (h i)]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hpart2_nn : 0 ≤ ∑ i : Fin n, rowNormSq W i * v i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    have hpart2_le : ∑ i : Fin n, rowNormSq W i * v i ^ 2 ≤ v ⬝ᵥ v := by
      simp only [dotProduct, sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := rowNormSq_le_one_of_opNorm_le_one hW_op i
      nlinarith [sq_nonneg (v i)]
    rw [abs_le]
    constructor <;> linarith
  -- Bound `spectralOpNorm` by `max_i |eigenvalues i| ≤ 1`.
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (tailBlockMat W h) x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  have heig : ∀ i : Fin n, |hH.eigenvalues i| ≤ 1 := by
    intro i
    let u : Fin n → ℝ := hH.eigenvectorBasis i
    have hu : u ⬝ᵥ u = 1 := by
      have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq, u] using hsq
    have hq := hquad u
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hu, mul_one] at hq
    exact hq
  have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
    have := hH.eigenvectorBasis.sum_sq_norm_inner_right x
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hMx_sq : ‖Matrix.toEuclideanLin (tailBlockMat W h) x‖ ^ 2 =
      ∑ i : Fin n, (hH.eigenvalues i * ⟪hH.eigenvectorBasis i, x⟫) ^ 2 := by
    have h1 := hH.eigenvectorBasis.sum_sq_norm_inner_right
      (Matrix.toEuclideanLin (tailBlockMat W h) x)
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : ⟪hH.eigenvectorBasis i, Matrix.toEuclideanLin (tailBlockMat W h) x⟫ =
        hH.eigenvalues i * ⟪hH.eigenvectorBasis i, x⟫ := by
      have hadj : ⟪hH.eigenvectorBasis i, Matrix.toEuclideanLin (tailBlockMat W h) x⟫ =
          ⟪Matrix.toEuclideanLin (tailBlockMat W h) (hH.eigenvectorBasis i), x⟫ := by
        have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (tailBlockMat W h)
        rw [hH.eq] at this
        rw [← LinearMap.adjoint_inner_left, ← this]
      rw [hadj]
      have hev : Matrix.toEuclideanLin (tailBlockMat W h) (hH.eigenvectorBasis i) =
          hH.eigenvalues i • hH.eigenvectorBasis i := by
        ext j
        have := congrFun (hH.mulVec_eigenvectorBasis i) j
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using this
      rw [hev, real_inner_smul_left]
    rw [hsym, Real.norm_eq_abs, sq_abs]
  have hsq : ‖Matrix.toEuclideanLin (tailBlockMat W h) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hx_sq, hMx_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, ← sq_abs (hH.eigenvalues i)]
    have h1 : |hH.eigenvalues i| ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
      simpa using this
    nlinarith [sq_nonneg ⟪hH.eigenvectorBasis i, x⟫]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (tailBlockMat W h) x), norm_nonneg x]

private lemma rademacher_pi_hansonWright_hyp_osnap (s n : ℕ) :
    let P := Measure.pi fun _ : Fin s × Fin n ↦ TauCeti.Probability.rademacherMeasure
    let X : Fin s × Fin n → (Fin s × Fin n → ℝ) → ℝ := fun p ω ↦ ω p
    iIndepFun X P ∧
    (∀ p, HasSubgaussianMGF (X p) 1 P) ∧
    (∀ p, ∫ ω, X p ω ^ 2 ∂P = 1) := by
  intro P X
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmp : ∀ p, MeasurePreserving (X p) P TauCeti.Probability.rademacherMeasure := fun p ↦
    measurePreserving_eval (fun _ : Fin s × Fin n ↦ TauCeti.Probability.rademacherMeasure) p
  have hsubg : ∀ p, HasSubgaussianMGF (X p) 1 P := by
    intro p
    have hmap : P.map (X p) = TauCeti.Probability.rademacherMeasure := (hmp p).map_eq
    have hae : ∀ᵐ ω ∂P, X p ω ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap]
        with ω hω
      rcases hω with h1 | hm1 <;> constructor <;> linarith
    have hmean : ∫ ω, X p ω ∂P = 0 := by
      have hmeas : AEMeasurable (X p) P := (measurable_pi_apply p).aemeasurable
      have h1 := (integral_map hmeas (aestronglyMeasurable_id (μ := P.map (X p)))).symm
      rw [hmap] at h1
      exact h1.trans TauCeti.Probability.integral_id_rademacherMeasure
    have h0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P)
      (measurable_pi_apply p).aemeasurable hae hmean
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by ext; norm_num
    rwa [hc] at h0
  have hsq : ∀ p, ∫ ω, X p ω ^ 2 ∂P = 1 := by
    intro p
    have hmeas : AEMeasurable (X p) P := (measurable_pi_apply p).aemeasurable
    have h1 := (integral_map hmeas
      ((measurable_id.pow_const 2).aestronglyMeasurable (μ := P.map (X p)))).symm
    rw [(hmp p).map_eq] at h1
    simpa using h1.trans (TauCeti.Probability.integral_pow_rademacherMeasure 2)
  exact ⟨hindep, hsubg, hsq⟩

private lemma uniformBool_map_csSign_osnap :
    (((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).map csSign) =
      TauCeti.Probability.rademacherMeasure := by
  classical
  have hcount : (Measure.count : Measure Bool) = Measure.dirac true + Measure.dirac false := by
    ext s _
    rw [Measure.count_apply MeasurableSet.of_discrete, add_apply,
      Measure.dirac_apply' true MeasurableSet.of_discrete,
      Measure.dirac_apply' false MeasurableSet.of_discrete]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
      simp; norm_num
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.encard_singleton]; simp
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.encard_singleton]; simp
    · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.encard_empty]; simp
  rw [hcount, Fintype.card_bool, Nat.cast_ofNat]
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, smul_apply, smul_eq_mul, add_apply,
    Measure.dirac_apply' true MeasurableSet.of_discrete,
    Measure.dirac_apply' false MeasurableSet.of_discrete,
    TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply]
  simp only [ENNReal.smul_def, smul_eq_mul, one_div, Measure.dirac_apply' (-1 : ℝ) hs,
    Measure.dirac_apply' (1 : ℝ) hs, Set.indicator_apply, Set.mem_preimage, csSign_true,
    csSign_false, mul_add, add_comm, Pi.one_apply, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

private lemma uniformCount_map_csSign_eq_pi {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (e : (ι → Bool) ≃ Ω) (ψ : Ω → (ι → ℝ)) (hcomp : ∀ f i, ψ (e f) i = csSign (f i)) :
    (((Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)).map ψ) =
      Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure := by
  classical
  have : IsProbabilityMeasure
      (((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool))) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.of_discrete,
      Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hpi : (Measure.pi fun _ : ι ↦
      ((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool))) =
      ((Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ι → Bool))) := by
    refine Measure.pi_eq fun s_set _ ↦ ?_
    let F : ι → Finset Bool := fun i ↦ (Set.toFinite (s_set i)).toFinset
    have hset : Set.univ.pi s_set = (Fintype.piFinset F : Set (ι → Bool)) := by
      ext f
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
        Fintype.mem_piFinset, Set.Finite.mem_toFinset, F]
    rw [hset, smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete,
      Fintype.card_piFinset, Nat.cast_prod]
    have hfin : ∀ p : ι,
        ((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) (s_set p) =
        (Fintype.card Bool : ℝ≥0∞)⁻¹ * ((F p).card : ℝ≥0∞) := fun p ↦ by
      have hp : s_set p = (F p : Set Bool) := by
        ext b; simp only [Finset.mem_coe, Set.Finite.mem_toFinset, F]
      rw [hp, smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete]
    simp_rw [hfin]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Nat.cast_pow, ENNReal.inv_pow]
  have hμ_eq : ((Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)) =
      (Measure.pi fun _ : ι ↦
        ((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool))).map e := by
    rw [hpi]
    ext A _
    rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, Measure.count_apply MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete, Fintype.card_congr e]
    congr 1
    rw [← Equiv.image_symm_eq_preimage, e.symm.injective.encard_image]
  rw [hμ_eq, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hfn : ψ ∘ e = fun f i ↦ csSign (f i) := by funext f i; exact hcomp f i
  rw [hfn]
  have : ∀ _ : ι, IsProbabilityMeasure
      (Measure.map csSign (((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)))) :=
    fun _ ↦ ⟨by
      rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  have hpi_map := Measure.pi_map_pi (μ := fun _ : ι ↦
      ((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)))
    (f := fun _ ↦ csSign) (fun _ ↦ (measurable_of_finite _).aemeasurable)
  rw [hpi_map]
  simp_rw [uniformBool_map_csSign_osnap]

/-- **Tail Frobenius concentration for block-OSNAP**: for `W : Matrix (Fin n) (Fin d) ℝ` with
`‖W‖_op ≤ 1` and `‖W‖_F² ≤ k`, the fraction of `(h, σ)` pairs with
`|‖S W‖_F² - ‖W‖_F²| > (ε / 4) * k` is at most `δ / 2`. -/
theorem osnap_tailFrob_tail {n d s b k : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hb : 1 ≤ b)
    {W : Matrix (Fin n) (Fin d) ℝ} (hW_op : spectralOpNorm W ≤ 1)
    (hW_tr : (Wᵀ * W).trace ≤ (k : ℝ))
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsb_ge : 500000 * (k : ℝ) * Real.log (12 * (k : ℝ) / δ) / ε ^ 2 ≤ ((s * b : ℕ) : ℝ))
    (hs_ge : 500000 * Real.log (12 * (k : ℝ) / δ) / ε ≤ (s : ℝ)) :
    open scoped Matrix.Norms.Frobenius in
    ((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b,
        ((2 : ℝ) ^ (s * n))⁻¹ *
          ((@Finset.filter _ (fun σ : Fin s → Fin n → Bool ↦
            let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
            (ε / 4) * (k : ℝ) < |‖S * W‖ ^ 2 - ‖W‖ ^ 2|)
            (Classical.decPred _) Finset.univ).card : ℝ) ≤
      δ / 2 := by
  classical
  open scoped Matrix.Norms.Frobenius in
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  -- Step 1: Hash Chernoff bound on `∑ t, ∑ i j, (tailBlockMat W (h t) i j)^2`.
  let Fmax : ℝ := (k : ℝ) * (2 * (s : ℝ) / (b : ℝ) + Real.log (4 / δ))
  let BadH : Finset (Fin s → Fin n → Fin b) :=
    Finset.univ.filter fun h ↦
      Fmax ≤ ∑ t : Fin s, ∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W (h t) i j) ^ 2
  have hBadH : ((b : ℝ) ^ (s * n))⁻¹ * (BadH.card : ℝ) ≤ δ / 4 := by
    let p_h : (Fin n → Fin b) → ℝ := fun _ ↦ ((b : ℝ) ^ n)⁻¹
    have hp_nn : ∀ h : Fin n → Fin b, 0 ≤ p_h h := fun _ ↦ by positivity
    have hp_sum : ∑ h : Fin n → Fin b, p_h h = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_pow]
      exact mul_inv_cancel₀ (pow_ne_zero n hb_pos.ne')
    let f : Fin s → (Fin n → Fin b) → ℝ := fun _ h ↦
      (∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W h i j) ^ 2) / (k : ℝ)
    have hf0 : ∀ t h, 0 ≤ f t h := fun _ _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk_pos.le
    have hf1 : ∀ t h, f t h ≤ 1 := fun _ h ↦ by
      rw [div_le_one hk_pos]
      exact (tailBlockMat_frob_sq_le hW_op h).trans hW_tr
    have hmean_1 : ∑ h : Fin n → Fin b, p_h h *
        (∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W h i j) ^ 2) ≤ (k : ℝ) / (b : ℝ) := by
      have hswap : ∑ h : Fin n → Fin b, p_h h *
            (∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W h i j) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n,
            if i = j then 0
            else ((b : ℝ) ^ n)⁻¹ *
              ((Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card : ℝ) *
              ((W * Wᵀ) i j) ^ 2 := by
        simp_rw [p_h, ← Finset.mul_sum]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [tailBlockMat]
        · simp only [hij, ↓reduceIte, tailBlockMat, Matrix.of_apply, ne_eq, not_false_eq_true,
            true_and]
          have hite : ∑ h : Fin n → Fin b, (if h i = h j then (W * Wᵀ) i j else 0) ^ 2 =
              ((Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card : ℝ) *
                ((W * Wᵀ) i j) ^ 2 := by
            have hpt : ∀ h : Fin n → Fin b,
                (if h i = h j then (W * Wᵀ) i j else 0) ^ 2 =
                  if h i = h j then ((W * Wᵀ) i j) ^ 2 else 0 := fun h ↦ by
              split_ifs <;> simp
            simp_rw [hpt]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hite, mul_assoc]
      rw [hswap]
      have hcnt : ∀ i j : Fin n, i ≠ j →
          ((b : ℝ) ^ n)⁻¹ *
            ((Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card : ℝ) = (b : ℝ)⁻¹ := by
        intro i j hij
        let e : { h : Fin n → Fin b // h i = h j } ≃ ({ x : Fin n // x ≠ j } → Fin b) :=
          { toFun := fun h x ↦ h.1 x.1
            invFun := fun g ↦ ⟨fun x ↦ if hx : x = j then g ⟨i, hij⟩ else g ⟨x, hx⟩, by
              simp [hij]⟩
            left_inv := fun ⟨h, hh⟩ ↦ by
              apply Subtype.ext; funext x
              by_cases hx : x = j
              · subst hx; simpa using hh
              · simp [hx]
            right_inv := fun g ↦ by funext ⟨x, hx⟩; simp [hx] }
        have hc := Fintype.card_congr e
        rw [Fintype.card_fun, Fintype.card_fin] at hc
        have hflt : (Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card =
            Fintype.card { h : Fin n → Fin b // h i = h j } := (Fintype.card_subtype _).symm
        have hsub : Fintype.card { x : Fin n // x ≠ j } + 1 = n := by
          have h1 : Fintype.card { x : Fin n // x = j } = 1 := Fintype.card_unique
          have h2 : Fintype.card { x : Fin n // x ≠ j } =
              Fintype.card (Fin n) - Fintype.card { x : Fin n // x = j } :=
            Fintype.card_subtype_compl (p := fun x : Fin n ↦ x = j)
          rw [h1, Fintype.card_fin] at h2
          have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)
          omega
        have hpow : (b : ℝ) ^ n = (b : ℝ) ^ (Fintype.card { x : Fin n // x ≠ j }) * (b : ℝ) := by
          rw [← pow_succ, hsub]
        rw [hflt, hc, Nat.cast_pow, hpow]
        field_simp [hb_pos.ne']
      calc ∑ i : Fin n, ∑ j : Fin n,
            (if i = j then (0 : ℝ)
             else ((b : ℝ) ^ n)⁻¹ *
               ((Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card : ℝ) *
               ((W * Wᵀ) i j) ^ 2)
          ≤ ∑ i : Fin n, ∑ j : Fin n, (b : ℝ)⁻¹ * ((W * Wᵀ) i j) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hij : i = j
            · simp only [hij, ↓reduceIte]; positivity
            · simp only [hij, ↓reduceIte, hcnt i j hij]; exact le_rfl
        _ = (b : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ((W * Wᵀ) i j) ^ 2 := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (b : ℝ)⁻¹ * (Wᵀ * W).trace :=
            mul_le_mul_of_nonneg_left (sum_sq_mul_transpose_le_trace hW_op) (by positivity)
        _ ≤ (k : ℝ) / (b : ℝ) := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hW_tr (by positivity)
    have hμ : ∑ t : Fin s, ∑ h : Fin n → Fin b, p_h h * f t h ≤ (s : ℝ) / (b : ℝ) := by
      have h1 : ∀ t : Fin s, ∑ h : Fin n → Fin b, p_h h * f t h ≤ (b : ℝ)⁻¹ := by
        intro t
        have hrw : ∑ h : Fin n → Fin b, p_h h * f t h =
            (∑ h : Fin n → Fin b, p_h h *
              (∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W h i j) ^ 2)) / (k : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun h _ ↦ by dsimp [f]; ring
        rw [hrw, div_le_iff₀ hk_pos]
        simpa [div_eq_inv_mul, mul_comm] using hmean_1
      calc ∑ t : Fin s, ∑ h : Fin n → Fin b, p_h h * f t h
          ≤ ∑ _t : Fin s, (b : ℝ)⁻¹ := Finset.sum_le_sum fun t _ ↦ h1 t
        _ = (s : ℝ) / (b : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv]
    let tF : ℝ := 2 * (s : ℝ) / (b : ℝ) + Real.log (4 / δ)
    have hch := fin_chernoff_bounded_sum (m := s) (Ω := fun _ ↦ Fin n → Fin b)
      (fun _ ↦ p_h) (fun _ ↦ hp_nn) (fun _ ↦ hp_sum) f hf0 hf1 hμ one_pos (t := tF)
    have hflt_eq : BadH = Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
        tF ≤ ∑ t : Fin s, f t (h t) := by
      ext h
      simp only [BadH, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum_f : ∑ t : Fin s, f t (h t) =
          (∑ t : Fin s, ∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W (h t) i j) ^ 2) / (k : ℝ) := by
        rw [Finset.sum_div]
      rw [hsum_f, le_div_iff₀ hk_pos]
      have ht_eq : tF * (k : ℝ) = Fmax := by dsimp [tF, Fmax]; ring
      rw [ht_eq]
    have hlhs : ∑ h ∈ (Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
          tF ≤ ∑ t : Fin s, f t (h t)), (∏ t : Fin s, p_h (h t)) =
        ((b : ℝ) ^ (s * n))⁻¹ * (BadH.card : ℝ) := by
      rw [← hflt_eq]
      simp only [p_h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
        mul_comm n s, Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]
    rw [hlhs] at hch
    refine hch.trans ?_
    have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hsb_nn : 0 ≤ (s : ℝ) / (b : ℝ) := by positivity
    have hexp_le : -(1 * tF) + (Real.exp 1 - 1) * ((s : ℝ) / (b : ℝ)) ≤ -Real.log (4 / δ) := by
      have hmul := mul_le_mul_of_nonneg_right he1 hsb_nn
      have h2 : 2 * (s : ℝ) / (b : ℝ) = 2 * ((s : ℝ) / (b : ℝ)) := by ring
      dsimp [tF]; linarith
    calc Real.exp (-(1 * tF) + (Real.exp 1 - 1) * ((s : ℝ) / (b : ℝ)))
        ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr hexp_le
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Step 2: Conditional Hanson–Wright on `h ∉ BadH`.
  have hcond : ∀ h : Fin s → Fin n → Fin b, h ∉ BadH →
      ((2 : ℝ) ^ (s * n))⁻¹ *
        ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
          let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
          (ε / 4) * (k : ℝ) < |‖S * W‖ ^ 2 - ‖W‖ ^ 2|).card : ℝ) ≤ δ / 4 := by
    intro h hh
    have hF_le : ∑ t : Fin s, ∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W (h t) i j) ^ 2 ≤ Fmax := by
      by_contra hgt; push Not at hgt
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    let M₀ : Matrix (Fin s × Fin n) (Fin s × Fin n) ℝ :=
      Matrix.of fun p q ↦ if p.1 = q.1 then (s : ℝ)⁻¹ * tailBlockMat W (h p.1) p.2 q.2 else 0
    let P := Measure.pi fun _ : Fin s × Fin n ↦ TauCeti.Probability.rademacherMeasure
    let X : Fin s × Fin n → (Fin s × Fin n → ℝ) → ℝ := fun p ω ↦ ω p
    obtain ⟨hindep, hsubg, _⟩ := rademacher_pi_hansonWright_hyp_osnap s n
    have hint0 : ∫ ω, (fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω) ∂P = 0 := by
      rw [(hindep.integral_dotProduct_mulVec_eq_sum_diag hsubg M₀).2]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      simp [M₀, tailBlockMat]
    have hM₀_frob : ∑ p : Fin s × Fin n, ∑ q : Fin s × Fin n, (M₀ p q) ^ 2 ≤
        Fmax / (s : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ t : Fin s, ∑ i : Fin n, ∑ q : Fin s × Fin n, (M₀ (t, i) q) ^ 2 =
          ((s : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (tailBlockMat W (h t) i j) ^ 2 := by
        intro t
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [M₀, Matrix.of_apply, ↓reduceIte, mul_pow, inv_pow]
        · intro t' _ ht'; refine Finset.sum_eq_zero fun j _ ↦ by simp [M₀, Ne.symm ht']
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp_rw [h1, ← Finset.mul_sum, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hF_le (by positivity)
    have hM₀_op : open scoped Matrix.Norms.L2Operator in ‖M₀‖ ≤ (s : ℝ)⁻¹ := by
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      change ‖Matrix.toEuclideanLin M₀ x‖ ≤ (s : ℝ)⁻¹ * ‖x‖
      have hsq : ‖Matrix.toEuclideanLin M₀ x‖ ^ 2 ≤ ((s : ℝ)⁻¹ * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        let xt : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ x (t, j)
        have hL : ∑ i : Fin n, ‖(Matrix.toEuclideanLin M₀ x) (t, i)‖ ^ 2 =
            ((s : ℝ)⁻¹) ^ 2 * ‖Matrix.toEuclideanLin (tailBlockMat W (h t)) xt‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hc : (Matrix.toEuclideanLin M₀ x) (t, i) =
              (s : ℝ)⁻¹ * (Matrix.toEuclideanLin (tailBlockMat W (h t)) xt) i := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, M₀,
              Matrix.of_apply, xt, Finset.mul_sum]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
            · simp [mul_assoc]
            · intro t' _ ht'; refine Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm ht']
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          rw [hc, norm_mul, Real.norm_of_nonneg (by positivity), mul_pow]
        have hR : ∑ j : Fin n, ‖x (t, j)‖ ^ 2 = ‖xt‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
        rw [hL, hR]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hle : ‖Matrix.toEuclideanLin (tailBlockMat W (h t)) xt‖ ≤ ‖xt‖ :=
          (norm_toEuclideanLin_le_spectralOpNorm_mul (tailBlockMat W (h t)) xt).trans
            (by nlinarith [tailBlockMat_opNorm_le_one hW_op (h t), norm_nonneg xt])
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith [norm_nonneg (Matrix.toEuclideanLin M₀ x),
        mul_nonneg (show 0 ≤ (s : ℝ)⁻¹ by positivity) (norm_nonneg x)]
    -- Apply Hanson–Wright at `t = (ε / 4) * k`.
    let t_hw : ℝ := (ε / 4) * (k : ℝ)
    have ht_nn : 0 ≤ t_hw := by positivity
    have hhw := hindep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hsubg M₀ ht_nn
    have hhw' : P.real { ω | t_hw < |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω)| } ≤
        open scoped Matrix.Norms.L2Operator in
        2 * Real.exp (-(1 / 3200 : ℝ) *
          min (t_hw ^ 2 / (((1 : ℝ≥0) : ℝ) ^ 2 * ∑ p, ∑ q, (M₀ p q) ^ 2))
              (t_hw / (((1 : ℝ≥0) : ℝ) * ‖M₀‖))) := by
      have hset_eq : { ω | t_hw < |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω)| } =
          { ω | t_hw < |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω) -
            ∫ ω', (fun p ↦ X p ω') ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω') ∂P| } := by
        ext ω; simp [hint0]
      rw [hset_eq]; exact hhw
    -- Connect finite Bool probability to `P.real` via `uniformBool_map_csSign_osnap`.
    let Ωσ := Fin s → Fin n → Bool
    let : MeasurableSpace Ωσ := ⊤
    have : DiscreteMeasurableSpace Ωσ := ⟨fun _ ↦ trivial⟩
    let μσ : Measure Ωσ := (Fintype.card Ωσ : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ωσ)
    let ψ : Ωσ → (Fin s × Fin n → ℝ) := fun σ p ↦ csSign (σ p.1 p.2)
    have hmap_ψ : μσ.map ψ = P :=
      uniformCount_map_csSign_eq_pi (Equiv.curry (Fin s) (Fin n) Bool) ψ (fun _ _ ↦ rfl)
    have hquad_ψ : ∀ σ : Ωσ,
        (ψ σ) ⬝ᵥ M₀ *ᵥ (ψ σ) =
          ‖osnapMatrix s b n (fun t i ↦ (h t i, σ t i)) * W‖ ^ 2 - ‖W‖ ^ 2 := by
      intro σ
      let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
      rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
      have h1 : ((S * W)ᵀ * (S * W)).trace - (Wᵀ * W).trace =
          ∑ i : Fin n, ∑ j : Fin n, ((Sᵀ * S) i j - (if i = j then 1 else 0)) * (W * Wᵀ) i j := by
        have hSW : ((S * W)ᵀ * (S * W)).trace =
            ∑ i : Fin n, ∑ j : Fin n, (Sᵀ * S) i j * (W * Wᵀ) i j := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc Wᵀ, Matrix.trace_mul_comm Wᵀ,
            ← Matrix.mul_assoc, Matrix.mul_assoc (Sᵀ * S)]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ by simp only [Matrix.transpose_apply]; ring
        have hWW : (Wᵀ * W).trace =
            ∑ i : Fin n, ∑ j : Fin n, (if i = j then 1 else 0) * (W * Wᵀ) i j := by
          rw [Matrix.trace_mul_comm Wᵀ W]
          simp only [Matrix.trace, Matrix.diag]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hSW, hWW, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]
      dsimp only [S]
      simp_rw [osnapMatrix_transpose_mul_self (s := s) (b := b) (n := n)
        (fun t i ↦ (h t i, σ t i))]
      simp only [dotProduct, Matrix.mulVec, M₀, Matrix.of_apply, ψ, tailBlockMat]
      rw [Fintype.sum_prod_type]
      have hL : ∑ t : Fin s, ∑ i : Fin n, csSign (σ t i) *
            ∑ q : Fin s × Fin n,
              (if t = q.1 then (s : ℝ)⁻¹ * (if i ≠ q.2 ∧ h t i = h t q.2 then (W * Wᵀ) i q.2 else 0)
               else 0) * csSign (σ q.1 q.2) =
          ∑ i : Fin n, ∑ j : Fin n,
            (if i = j then 0
             else (s : ℝ)⁻¹ *
               (∑ t : Fin s, if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) *
               (W * Wᵀ) i j) := by
        have ht_in : ∀ t : Fin s, ∑ i : Fin n, csSign (σ t i) *
            ∑ q : Fin s × Fin n,
              (if t = q.1 then (s : ℝ)⁻¹ * (if i ≠ q.2 ∧ h t i = h t q.2 then (W * Wᵀ) i q.2 else 0)
               else 0) * csSign (σ q.1 q.2) =
            ∑ i : Fin n, ∑ j : Fin n,
              if i = j then 0
              else (s : ℝ)⁻¹ * (if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) *
                (W * Wᵀ) i j := by
          intro t
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp
            · by_cases hh' : h t i = h t j <;> simp [hij, hh']; ring
          · intro t' _ ht'; refine Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm ht']
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        simp_rw [ht_in]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hL]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        have hdiag : (s : ℝ)⁻¹ * ∑ t : Fin s, csSign (σ t i) * csSign (σ t i) = 1 := by
          have hsq : ∀ t : Fin s, csSign (σ t i) * csSign (σ t i) = 1 :=
            fun t ↦ csSign_mul_self (σ t i)
          simp_rw [hsq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
          exact inv_mul_cancel₀ hs_pos.ne'
        simp [hdiag]
      · simp [hij]
    have hprob_eq : ((2 : ℝ) ^ (s * n))⁻¹ *
          ((Finset.univ.filter fun σ : Ωσ ↦
            let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
            t_hw < |‖S * W‖ ^ 2 - ‖W‖ ^ 2|).card : ℝ) =
        P.real { ω | t_hw < |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω)| } := by
      have hmeas : MeasurableSet { ω : Fin s × Fin n → ℝ |
          t_hw < |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω)| } := by
        have hm : Measurable (fun ω : Fin s × Fin n → ℝ ↦
            |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω)|) := by
          simp only [dotProduct, Matrix.mulVec, X]
          fun_prop
        exact measurableSet_lt measurable_const hm
      rw [← hmap_ψ, Measure.real, Measure.map_apply (measurable_of_finite _) hmeas]
      have hpre : ψ ⁻¹' { ω | t_hw < |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω)| } =
          ((Finset.univ.filter fun σ : Ωσ ↦
            let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
            t_hw < |‖S * W‖ ^ 2 - ‖W‖ ^ 2|) : Set Ωσ) := by
        ext σ
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, X, hquad_ψ σ]
      rw [hpre, smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      congr 1
      simp only [Ωσ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm n s,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hprob_eq]
    by_cases hM0 : M₀ = 0
    · have hemp : { ω : Fin s × Fin n → ℝ |
          t_hw < |(fun p ↦ X p ω) ⬝ᵥ M₀ *ᵥ (fun p ↦ X p ω)| } = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hM0,
          Matrix.zero_mulVec, dotProduct_zero, abs_zero]
        exact ht_nn
      rw [hemp, measureReal_empty]
      positivity
    refine hhw'.trans ?_
    open scoped Matrix.Norms.L2Operator in
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog8_nn : 0 ≤ Real.log (8 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    have hlog4_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    have hlog8_le : Real.log (8 / δ) ≤ Real.log (12 * (k : ℝ) / δ) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith only [hk1, hδ0])
    have hlog4_le : Real.log (4 / δ) ≤ Real.log (12 * (k : ℝ) / δ) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith only [hk1, hδ0])
    have hlog12_pos : 0 < Real.log (12 * (k : ℝ) / δ) :=
      Real.log_pos (by rw [one_lt_div hδ0]; linarith only [hk1, hδ1])
    have hmin_ge : 3200 * Real.log (8 / δ) ≤
        min (t_hw ^ 2 / (((1 : ℝ≥0) : ℝ) ^ 2 * ∑ p, ∑ q, (M₀ p q) ^ 2))
            (t_hw / (((1 : ℝ≥0) : ℝ) * ‖M₀‖)) := by
      refine le_min ?_ ?_
      · have hden_nn : 0 ≤ ∑ p : Fin s × Fin n, ∑ q : Fin s × Fin n, (M₀ p q) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hpos : 0 < ∑ p : Fin s × Fin n, ∑ q : Fin s × Fin n, (M₀ p q) ^ 2 := by
          refine lt_of_le_of_ne hden_nn (Ne.symm fun hzero ↦ hM0 ?_)
          ext p q
          have hp := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦
            Finset.sum_nonneg fun q' _ ↦ sq_nonneg (M₀ p' q')).mp hzero p (Finset.mem_univ p)
          have hq := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
            sq_nonneg (M₀ p q')).mp hp q (Finset.mem_univ q)
          exact sq_eq_zero_iff.mp hq
        simp only [NNReal.coe_one, one_pow, one_mul]
        have hFpos : 0 < Fmax / (s : ℝ) ^ 2 := lt_of_lt_of_le hpos hM₀_frob
        calc 3200 * Real.log (8 / δ)
            ≤ t_hw ^ 2 / (Fmax / (s : ℝ) ^ 2) := by
              rw [le_div_iff₀ hFpos]
              have h1 : 3200 * Real.log (8 / δ) * (2 * (k : ℝ) / ((s : ℝ) * (b : ℝ))) ≤
                  t_hw ^ 2 / 2 := by
                have hsb' : 500000 * (k : ℝ) * Real.log (12 * (k : ℝ) / δ) ≤
                    ((s : ℝ) * (b : ℝ)) * ε ^ 2 := by
                  have := (div_le_iff₀ (show 0 < ε ^ 2 by positivity)).mp hsb_ge
                  simpa [Nat.cast_mul] using this
                have hdiv : 2 * (k : ℝ) / ((s : ℝ) * (b : ℝ)) ≤
                    ε ^ 2 / (250000 * Real.log (12 * (k : ℝ) / δ)) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith only [hsb']
                have hmul := mul_le_mul_of_nonneg_left hdiv
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3200) hlog8_nn)
                have hr : 3200 * Real.log (8 / δ) *
                    (ε ^ 2 / (250000 * Real.log (12 * (k : ℝ) / δ))) ≤ ε ^ 2 / 32 := by
                  rw [show 3200 * Real.log (8 / δ) *
                      (ε ^ 2 / (250000 * Real.log (12 * (k : ℝ) / δ))) =
                      (3200 * Real.log (8 / δ) / (250000 * Real.log (12 * (k : ℝ) / δ))) * ε ^ 2
                      by ring]
                  have hrat : 3200 * Real.log (8 / δ) / (250000 * Real.log (12 * (k : ℝ) / δ)) ≤
                      1 / 32 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                    linarith only [hlog8_le, hlog12_pos]
                  calc _ ≤ (1 / 32) * ε ^ 2 := mul_le_mul_of_nonneg_right hrat (sq_nonneg ε)
                    _ = ε ^ 2 / 32 := by ring
                have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1]
                have ht2 : t_hw ^ 2 / 2 = (ε ^ 2 / 32) * (k : ℝ) ^ 2 := by dsimp [t_hw]; ring
                rw [ht2]
                have hεk : ε ^ 2 / 32 ≤ (ε ^ 2 / 32) * (k : ℝ) ^ 2 :=
                  le_mul_of_one_le_right (by positivity) hk2
                linarith only [hmul, hr, hεk]
              have h2 : 3200 * Real.log (8 / δ) * ((k : ℝ) * Real.log (4 / δ) / (s : ℝ) ^ 2) ≤
                  t_hw ^ 2 / 2 := by
                have hs' : 500000 * Real.log (12 * (k : ℝ) / δ) ≤ (s : ℝ) * ε :=
                  (div_le_iff₀ hε0).mp hs_ge
                have hs2 : (500000 * Real.log (12 * (k : ℝ) / δ)) ^ 2 ≤ (s : ℝ) ^ 2 * ε ^ 2 := by
                  have h := pow_le_pow_left₀ (by positivity) hs' 2
                  rw [mul_pow (s : ℝ) ε] at h
                  exact h
                have hdiv : Real.log (8 / δ) * Real.log (4 / δ) / (s : ℝ) ^ 2 ≤
                    ε ^ 2 / 250000000000 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                  have hprod : Real.log (8 / δ) * Real.log (4 / δ) ≤
                      Real.log (12 * (k : ℝ) / δ) ^ 2 := by
                    rw [sq]
                    exact mul_le_mul hlog8_le hlog4_le hlog4_nn hlog12_pos.le
                  nlinarith only [hs2, hprod]
                have hmul := mul_le_mul_of_nonneg_left hdiv
                  (show 0 ≤ 3200 * (k : ℝ) by positivity)
                have hlhs_rw : 3200 * Real.log (8 / δ) *
                    ((k : ℝ) * Real.log (4 / δ) / (s : ℝ) ^ 2) =
                    3200 * (k : ℝ) * (Real.log (8 / δ) * Real.log (4 / δ) / (s : ℝ) ^ 2) := by ring
                rw [hlhs_rw]
                have ht2 : t_hw ^ 2 / 2 = (ε ^ 2 / 32) * (k : ℝ) ^ 2 := by dsimp [t_hw]; ring
                rw [ht2]
                have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1]
                have hstep : 3200 * (k : ℝ) * (ε ^ 2 / 250000000000) ≤
                    (ε ^ 2 / 32) * (k : ℝ) ^ 2 := by
                  nlinarith only [hk2, sq_nonneg ε, hk_pos]
                linarith only [hmul, hstep]
              have hF_split : Fmax / (s : ℝ) ^ 2 =
                  2 * (k : ℝ) / ((s : ℝ) * (b : ℝ)) +
                  (k : ℝ) * Real.log (4 / δ) / (s : ℝ) ^ 2 := by
                dsimp [Fmax]; field_simp [hs_pos.ne', hb_pos.ne']
              rw [hF_split, mul_add]
              linarith only [h1, h2]
          _ ≤ t_hw ^ 2 / ∑ p, ∑ q, (M₀ p q) ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg _) hpos hM₀_frob
      · simp only [NNReal.coe_one, one_mul]
        have hpos : 0 < ‖M₀‖ := norm_pos_iff.mpr hM0
        calc 3200 * Real.log (8 / δ)
            ≤ t_hw / (s : ℝ)⁻¹ := by
              rw [div_inv_eq_mul]
              have hs' : 500000 * Real.log (12 * (k : ℝ) / δ) ≤ (s : ℝ) * ε :=
                (div_le_iff₀ hε0).mp hs_ge
              have ht_rw : t_hw * (s : ℝ) = ((s : ℝ) * ε) * (k : ℝ) / 4 := by dsimp [t_hw]; ring
              rw [ht_rw]
              nlinarith only [hs', hk1, hlog8_le, hlog12_pos]
          _ ≤ t_hw / ‖M₀‖ := div_le_div_of_nonneg_left ht_nn hpos hM₀_op
    calc 2 * Real.exp (-(1 / 3200 : ℝ) *
            min (t_hw ^ 2 / (((1 : ℝ≥0) : ℝ) ^ 2 * ∑ p, ∑ q, (M₀ p q) ^ 2))
                (t_hw / (((1 : ℝ≥0) : ℝ) * ‖M₀‖)))
        ≤ 2 * Real.exp (-(1 / 3200 : ℝ) * (3200 * Real.log (8 / δ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          linarith only [hmin_ge]
      _ = 2 * Real.exp (-Real.log (8 / δ)) := by congr 2; ring
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  -- Combine Step 1 and Step 2 over `h`.
  have hinner_le : ∀ h : Fin s → Fin n → Fin b,
      ((2 : ℝ) ^ (s * n))⁻¹ *
        ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
          let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
          (ε / 4) * (k : ℝ) < |‖S * W‖ ^ 2 - ‖W‖ ^ 2|).card : ℝ) ≤
      if h ∈ BadH then 1 else δ / 4 := by
    intro h
    by_cases hh : h ∈ BadH
    · simp only [hh, ↓reduceIte]
      let F := Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
        let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
        (ε / 4) * (k : ℝ) < |‖S * W‖ ^ 2 - ‖W‖ ^ 2|
      have hle := Finset.card_le_univ F
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool, ← pow_mul, mul_comm n s] at hle
      have hc : (F.card : ℝ) ≤ (2 : ℝ) ^ (s * n) := by exact_mod_cast hle
      calc ((2 : ℝ) ^ (s * n))⁻¹ * (F.card : ℝ)
          ≤ ((2 : ℝ) ^ (s * n))⁻¹ * (2 : ℝ) ^ (s * n) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    · simp only [hh, ↓reduceIte]; exact hcond h hh
  have hsum_ite : ∑ h : Fin s → Fin n → Fin b, (if h ∈ BadH then (1 : ℝ) else δ / 4) ≤
      (BadH.card : ℝ) + ((b : ℝ) ^ (s * n)) * (δ / 4) := by
    calc ∑ h : Fin s → Fin n → Fin b, (if h ∈ BadH then (1 : ℝ) else δ / 4)
        ≤ ∑ h : Fin s → Fin n → Fin b, ((if h ∈ BadH then (1 : ℝ) else 0) + δ / 4) :=
          Finset.sum_le_sum fun h _ ↦ by split_ifs <;> linarith
      _ = (BadH.card : ℝ) + ((b : ℝ) ^ (s * n)) * (δ / 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin, ← pow_mul, mul_comm n s, Nat.cast_pow]
  calc ((b : ℝ) ^ (s * n))⁻¹ * ∑ h, _
      ≤ ((b : ℝ) ^ (s * n))⁻¹ * ∑ h, (if h ∈ BadH then (1 : ℝ) else δ / 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hinner_le h) (by positivity)
    _ ≤ ((b : ℝ) ^ (s * n))⁻¹ * ((BadH.card : ℝ) + ((b : ℝ) ^ (s * n)) * (δ / 4)) :=
        mul_le_mul_of_nonneg_left hsum_ite (by positivity)
    _ = ((b : ℝ) ^ (s * n))⁻¹ * (BadH.card : ℝ) + δ / 4 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb_pos.ne'), one_mul]
    _ ≤ δ / 4 + δ / 4 := by linarith
    _ = δ / 2 := by ring

/-! ### Measure-to-finite-sum bridge and Branch B (`b = 1` → dense JL) -/

private lemma osnapMeasure_real_ge_of_bad_le {s b n : ℕ} (hb : 1 ≤ b)
    (Good : Matrix (Fin (s * b)) (Fin n) ℝ → Prop)
    (Bad : (Fin s → Fin n → Fin b) → (Fin s → Fin n → Bool) → Prop)
    [∀ h, DecidablePred (Bad h)]
    (himpl : ∀ h σ, ¬ Bad h σ → Good (osnapMatrix s b n (fun t i ↦ (h t i, σ t i))))
    {δ : ℝ}
    (hbad : ((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b,
        ((2 : ℝ) ^ (s * n))⁻¹ * ((Finset.univ.filter (Bad h)).card : ℝ) ≤ δ) :
    1 - δ ≤ (osnapMeasure s b n).real { S | Good S } := by
  classical
  have hb0 : 0 < b := hb
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let Ω := Fin s → Fin n → Fin b × Bool
  have : Nonempty (Fin b) := ⟨⟨0, hb0⟩⟩
  let : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let μ : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)
  have hos : osnapMeasure s b n = μ.map (osnapMatrix s b n) :=
    osnapMeasure_eq_map hb0
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [smul_apply, smul_eq_mul, ← Finset.coe_univ,
      Measure.count_apply_finset' MeasurableSet.of_discrete, Finset.card_univ]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  let GoodΩ : Finset Ω :=
    Finset.univ.filter fun ω : Ω ↦ ¬ Bad (fun t i ↦ (ω t i).1) (fun t i ↦ (ω t i).2)
  have hsub : (GoodΩ : Set Ω) ⊆ osnapMatrix s b n ⁻¹' { S | Good S } := by
    intro ω hω
    exact himpl _ _ (Finset.mem_filter.mp hω).2
  have hmeas_le : μ (GoodΩ : Set Ω) ≤ (osnapMeasure s b n) { S | Good S } := by
    rw [hos]
    exact (measure_mono hsub).trans (Measure.le_map_apply (measurable_of_finite _).aemeasurable _)
  have : IsProbabilityMeasure (osnapMeasure s b n) := isProbabilityMeasure_osnapMeasure s b n
  have hreal := ENNReal.toReal_mono (measure_ne_top (osnapMeasure s b n) _) hmeas_le
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  -- Compare `GoodΩ.card` with `Fintype.card Ω - ∑ h, (filter (Bad h)).card`.
  let e : Ω ≃ (Fin s → Fin n → Fin b) × (Fin s → Fin n → Bool) :=
    { toFun := fun ω ↦ (fun t i ↦ (ω t i).1, fun t i ↦ (ω t i).2)
      invFun := fun q t i ↦ (q.1 t i, q.2 t i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let BadΩ : Finset Ω :=
    Finset.univ.filter fun ω : Ω ↦ Bad (fun t i ↦ (ω t i).1) (fun t i ↦ (ω t i).2)
  have hdisj : GoodΩ.card + BadΩ.card = Fintype.card Ω := by
    simp only [GoodΩ, BadΩ, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ ω : Ω, (if Bad (fun t i ↦ (ω t i).1) (fun t i ↦ (ω t i).2) then 0 else 1) +
        (if Bad (fun t i ↦ (ω t i).1) (fun t i ↦ (ω t i).2) then 1 else 0) = 1 := fun ω ↦ by
      by_cases h : Bad (fun t i ↦ (ω t i).1) (fun t i ↦ (ω t i).2) <;> simp [h]
    simp [h1]
  have hBad_card : (BadΩ.card : ℝ) = ∑ h : Fin s → Fin n → Fin b,
      ((Finset.univ.filter (Bad h)).card : ℝ) := by
    have hnat : BadΩ.card = ∑ h : Fin s → Fin n → Fin b, (Finset.univ.filter (Bad h)).card := by
      have h1 : BadΩ.card =
          (Finset.univ.filter fun q : (Fin s → Fin n → Fin b) × (Fin s → Fin n → Bool) ↦
            Bad q.1 q.2).card := by
        refine Finset.card_bij (fun ω _ ↦ e ω) (fun ω hω ↦ ?_) (fun _ _ _ _ h' ↦ e.injective h')
          (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have hcard_Ω : (Fintype.card Ω : ℝ) = (b : ℝ) ^ (s * n) * (2 : ℝ) ^ (s * n) := by
    simp only [Ω, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← pow_mul, mul_comm n s]
  have hGood_prob : 1 - δ ≤ (Fintype.card Ω : ℝ)⁻¹ * (GoodΩ.card : ℝ) := by
    have hsum_r : (GoodΩ.card : ℝ) + (BadΩ.card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hdisj
    have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by rw [hcard_Ω]; positivity
    have hBad_prob : (Fintype.card Ω : ℝ)⁻¹ * (BadΩ.card : ℝ) ≤ δ := by
      rw [hBad_card, hcard_Ω, mul_inv, Finset.mul_sum]
      calc ∑ h : Fin s → Fin n → Fin b,
            (((b : ℝ) ^ (s * n))⁻¹ * ((2 : ℝ) ^ (s * n))⁻¹) *
              ((Finset.univ.filter (Bad h)).card : ℝ)
          = ((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b,
              ((2 : ℝ) ^ (s * n))⁻¹ * ((Finset.univ.filter (Bad h)).card : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ δ := hbad
    have htot : (Fintype.card Ω : ℝ)⁻¹ * (GoodΩ.card : ℝ) +
        (Fintype.card Ω : ℝ)⁻¹ * (BadΩ.card : ℝ) = 1 := by
      rw [← mul_add, hsum_r, inv_mul_cancel₀ hΩ_pos.ne']
    linarith
  exact hGood_prob.trans hreal

private lemma osnapMeasure_b1_isColumnPCP {n d k s : ℕ} (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hs : 300000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (s : ℝ))
    (A : Matrix (Fin n) (Fin d) ℝ) :
    1 - δ ≤ (osnapMeasure s 1 n).real { S | IsColumnPCP A ε 0 k S } := by
  classical
  have hdense := denseJL_isColumnPCP_explicit hk hε0 hε1 hδ0 hδ1 hs A
  -- Show `osnapMeasure s 1 n` mapped by row cast `finCongr (Nat.mul_one s)` equals
  -- `denseJLMeasure s n`.
  let rowCast : Matrix (Fin (s * 1)) (Fin n) ℝ → Matrix (Fin s) (Fin n) ℝ :=
    fun S ↦ S.submatrix (finCongr (Nat.mul_one s)).symm id
  have hrowCast_meas : Measurable rowCast :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
      (measurable_pi_apply c).comp (measurable_pi_apply _)
  have hmap_eq : (osnapMeasure s 1 n).map rowCast = denseJLMeasure s n := by
    let Ω := Fin s → Fin n → Fin 1 × Bool
    let : MeasurableSpace Ω := ⊤
    have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
    let μ : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)
    have hos : osnapMeasure s 1 n = μ.map (osnapMatrix s 1 n) :=
      osnapMeasure_eq_map Nat.zero_lt_one
    rw [hos, Measure.map_map hrowCast_meas (measurable_of_finite _)]
    let φ : Ω → (Fin s × Fin n → ℝ) := fun ω p ↦ csSign (ω p.1 p.2).2
    have hcomp : rowCast ∘ osnapMatrix s 1 n = denseJLMatrix s n ∘ φ := by
      funext ω
      ext r c
      simp only [Function.comp_apply, rowCast, Matrix.submatrix_apply, id_eq, osnapMatrix_apply,
        denseJLMatrix_apply, φ]
      have hp : finProdFinEquiv.symm ((finCongr (Nat.mul_one s)).symm r) = (r, 0) := by
        apply finProdFinEquiv.injective
        rw [finProdFinEquiv.apply_symm_apply]
        ext
        simp [finProdFinEquiv]
      rw [hp]
      simp [Fin.eq_zero (ω r c).1]
    rw [hcomp, ← Measure.map_map (measurable_denseJLMatrix s n) (measurable_of_finite _)]
    -- Prove `μ.map φ = Measure.pi (fun _ : Fin s × Fin n ↦ rademacherMeasure)`.
    have hφ_eq : μ.map φ =
        Measure.pi fun _ : Fin s × Fin n ↦ TauCeti.Probability.rademacherMeasure := by
      let e : (Fin s × Fin n → Bool) ≃ Ω :=
        { toFun := fun f t i ↦ (0, f (t, i))
          invFun := fun ω p ↦ (ω p.1 p.2).2
          left_inv := fun _ ↦ rfl
          right_inv := fun ω ↦ by funext t i; exact Prod.ext (Fin.eq_zero _).symm rfl }
      exact uniformCount_map_csSign_eq_pi e φ (fun _ _ ↦ rfl)
    rw [hφ_eq]; rfl
  -- Pull back `IsColumnPCP` along `rowCast`.
  have hpcp_iff : ∀ S : Matrix (Fin (s * 1)) (Fin n) ℝ,
      IsColumnPCP A ε 0 k (rowCast S) ↔ IsColumnPCP A ε 0 k S := by
    intro S
    have hnorm : ∀ B : Matrix (Fin n) (Fin d) ℝ,
        open scoped Matrix.Norms.Frobenius in ‖rowCast S * B‖ ^ 2 = ‖S * B‖ ^ 2 := by
      intro B
      open scoped Matrix.Norms.Frobenius in
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
      refine Fintype.sum_equiv (finCongr (Nat.mul_one s)).symm _ _ fun r ↦ ?_
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [rowCast, Matrix.mul_apply]
    constructor <;> intro hP P hPr <;> simpa only [Matrix.mul_assoc, hnorm] using hP P hPr
  let rowCastInv : Matrix (Fin s) (Fin n) ℝ → Matrix (Fin (s * 1)) (Fin n) ℝ :=
    fun T ↦ T.submatrix (finCongr (Nat.mul_one s)) id
  have hinv_meas : Measurable rowCastInv :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
      (measurable_pi_apply c).comp (measurable_pi_apply _)
  have hleft : ∀ S, rowCastInv (rowCast S) = S := fun S ↦ by ext r c; simp [rowCast, rowCastInv]
  have hright : ∀ T, rowCast (rowCastInv T) = T := fun T ↦ by ext r c; simp [rowCast, rowCastInv]
  have hmap_inv : (denseJLMeasure s n).map rowCastInv = osnapMeasure s 1 n := by
    rw [← hmap_eq, Measure.map_map hinv_meas hrowCast_meas]
    have : rowCastInv ∘ rowCast = id := funext hleft
    rw [this, Measure.map_id]
  have hpre_inv : rowCastInv ⁻¹' { S | IsColumnPCP A ε 0 k S } = { T | IsColumnPCP A ε 0 k T } := by
    ext T
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← hpcp_iff (rowCastInv T), hright T]
  have hge := Measure.le_map_apply (μ := denseJLMeasure s n) hinv_meas.aemeasurable
    { S | IsColumnPCP A ε 0 k S }
  rw [hmap_inv, hpre_inv] at hge
  have : IsProbabilityMeasure (osnapMeasure s 1 n) := isProbabilityMeasure_osnapMeasure s 1 n
  have hreal_ge := ENNReal.toReal_mono (measure_ne_top (osnapMeasure s 1 n) _) hge
  exact hdense.trans hreal_ge

/-! ### Headline Theorem: Lemma 3.5(3) (Repaired OSNAP Column PCP) -/

/-- **Lemma 3.5(3)** (`lem:pcps`, block-OSNAP PCP, repaired sparsity):
There exist universal constants `C_m, C_s > 0` such that for all `n d k : ℕ` (`1 ≤ k`),
`0 < ε ≤ 1 / 2`, and `0 < δ ≤ 1 / 2`, there exist oblivious block-OSNAP parameters `s, b ≥ 1`
with total sketch dimension `m = s * b ≤ C_m * k * log(k / δ) / ε²` (exact `O(k log(k/δ)/ε²)`)
and column sparsity `s ≤ C_s * log(k / δ) * log(k / (ε * δ)) / ε` such that for every fixed
`A : Matrix (Fin n) (Fin d) ℝ`, a draw `S ~ osnapMeasure s b n` is an `(ε, 0, k)`-column PCP of
`A` with probability at least `1 - δ`. -/
theorem osnap_isColumnPCP :
    ∃ C_m C_s : ℝ, 0 < C_m ∧ 0 < C_s ∧
      ∀ {n d k : ℕ}, 1 ≤ k → ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
        ∃ s b : ℕ, 1 ≤ s ∧ 1 ≤ b ∧
          ((s * b : ℕ) : ℝ) ≤ C_m * (k : ℝ) * Real.log ((k : ℝ) / δ) / ε ^ 2 ∧
          (s : ℝ) ≤ C_s * Real.log ((k : ℝ) / δ) * Real.log ((k : ℝ) / (ε * δ)) / ε ∧
          ∀ A : Matrix (Fin n) (Fin d) ℝ,
            1 - δ ≤ (osnapMeasure s b n).real { S | IsColumnPCP A ε 0 k S } := by
  refine ⟨2 * 10 ^ 12, 5 * 10 ^ 18, by positivity, by positivity, ?_⟩
  intro n d k hk ε δ hε0 hε1 hδ0 hδ1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp (-(1 / 2 : ℝ)) ≥ 1 / 2 := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [show (1 / 2 : ℝ) = -(-(1 / 2)) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) two_pos]
      linarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) he
  have hlogkδ_ge : (1 / 2 : ℝ) ≤ Real.log ((k : ℝ) / δ) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    exact hlog2_ge.trans (Real.log_le_log two_pos h2)
  have hlogkεδ_ge : (1 : ℝ) ≤ Real.log ((k : ℝ) / (ε * δ)) := by
    have h4 : (4 : ℝ) ≤ (k : ℝ) / (ε * δ) := by
      rw [le_div_iff₀ (mul_pos hε0 hδ0)]; nlinarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h14 : (1 : ℝ) ≤ Real.log 4 := by linarith
    exact h14.trans (Real.log_le_log (by norm_num) h4)
  have hlogkεδ_eq : Real.log ((k : ℝ) / δ) + Real.log (1 / ε) = Real.log ((k : ℝ) / (ε * δ)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [hε0.ne', hδ0.ne']
  have hlog12_le : Real.log (12 * (k : ℝ) / δ) ≤ 6 * Real.log ((k : ℝ) / δ) := by
    rw [show 12 * (k : ℝ) / δ = 12 * ((k : ℝ) / δ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    have h12 : Real.log 12 ≤ 5 / 2 := by
      have he : (12 : ℝ) ≤ Real.exp (5 / 2) := by
        have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 2 by norm_num) 7
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
        norm_num at h1; linarith
      calc Real.log 12 ≤ Real.log (Real.exp (5 / 2)) := Real.log_le_log (by norm_num) he
        _ = 5 / 2 := Real.log_exp _
    linarith
  let L : ℝ := 10 * (Real.log ((k : ℝ) / δ) + Real.log (1 / ε) + 50)
  have hL_ge : 500 ≤ L := by
    have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
    dsimp [L]; linarith
  have hL_le : L ≤ 510 * Real.log ((k : ℝ) / (ε * δ)) := by
    dsimp [L]; rw [hlogkεδ_eq]; linarith
  -- Split into Branch A (`5000 * L ≤ k / ε`) and Branch B (`k / ε < 5000 * L`).
  by_cases hbranch : 5000 * L ≤ (k : ℝ) / ε
  · -- Branch A: sparse block-OSNAP with `b = ⌈5000 k / (L ε)⌉₊`, `s = ⌈5000 L log(12 k / δ) / ε⌉₊`.
    let b : ℕ := ⌈5000 * (k : ℝ) / (L * ε)⌉₊
    let s : ℕ := ⌈5000 * L * Real.log (12 * (k : ℝ) / δ) / ε⌉₊
    have hb_ge : 5000 * (k : ℝ) / (L * ε) ≤ (b : ℝ) := Nat.le_ceil _
    have hs_ge : 5000 * L * Real.log (12 * (k : ℝ) / δ) / ε ≤ (s : ℝ) := Nat.le_ceil _
    have hb_ge1_r : (1 : ℝ) ≤ 5000 * (k : ℝ) / (L * ε) := by
      rw [one_le_div (by positivity)]
      have := (le_div_iff₀ hε0).mp hbranch
      nlinarith
    have hb_pos1 : 1 ≤ b := by
      have : (1 : ℝ) ≤ (b : ℝ) := hb_ge1_r.trans hb_ge
      exact_mod_cast this
    have hlog12_ge : (1 / 2 : ℝ) ≤ Real.log (12 * (k : ℝ) / δ) :=
      hlogkδ_ge.trans (Real.log_le_log (by positivity) (by
        rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith))
    have hs_ge1_r : (1 : ℝ) ≤ 5000 * L * Real.log (12 * (k : ℝ) / δ) / ε := by
      rw [one_le_div hε0]; nlinarith
    have hs_pos1 : 1 ≤ s := by
      have : (1 : ℝ) ≤ (s : ℝ) := hs_ge1_r.trans hs_ge
      exact_mod_cast this
    have hb_le : (b : ℝ) ≤ 10000 * (k : ℝ) / (L * ε) := by
      have hceil : (b : ℝ) < 5000 * (k : ℝ) / (L * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 10000 * (k : ℝ) / (L * ε) = 2 * (5000 * (k : ℝ) / (L * ε)) := by ring
      linarith
    have hs_le : (s : ℝ) ≤ 10000 * L * Real.log (12 * (k : ℝ) / δ) / ε := by
      have hceil : (s : ℝ) < 5000 * L * Real.log (12 * (k : ℝ) / δ) / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : 10000 * L * Real.log (12 * (k : ℝ) / δ) / ε =
          2 * (5000 * L * Real.log (12 * (k : ℝ) / δ) / ε) := by ring
      linarith
    have hsb_le : ((s * b : ℕ) : ℝ) ≤ 2 * 10 ^ 12 * (k : ℝ) * Real.log ((k : ℝ) / δ) / ε ^ 2 := by
      push_cast
      have hprod := mul_le_mul hs_le hb_le (by positivity) (by positivity)
      have hcancel : (10000 * L * Real.log (12 * (k : ℝ) / δ) / ε) *
          (10000 * (k : ℝ) / (L * ε)) =
          10 ^ 8 * (k : ℝ) * Real.log (12 * (k : ℝ) / δ) / ε ^ 2 := by
        field_simp [hε0.ne', (show 0 < L by linarith).ne']; ring
      rw [hcancel] at hprod
      refine hprod.trans ?_
      rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hs_le_final : (s : ℝ) ≤
        5 * 10 ^ 18 * Real.log ((k : ℝ) / δ) * Real.log ((k : ℝ) / (ε * δ)) / ε := by
      refine hs_le.trans ?_
      rw [div_le_div_iff_of_pos_right hε0]
      have h1 : 10000 * L * Real.log (12 * (k : ℝ) / δ) ≤
          10000 * (510 * Real.log ((k : ℝ) / (ε * δ))) * (6 * Real.log ((k : ℝ) / δ)) := by
        gcongr
      nlinarith [mul_nonneg (show 0 ≤ Real.log ((k : ℝ) / δ) by linarith)
        (show 0 ≤ Real.log ((k : ℝ) / (ε * δ)) by linarith)]
    refine ⟨s, b, hs_pos1, hb_pos1, hsb_le, hs_le_final, ?_⟩
    intro A
    obtain ⟨h_dim, U_H, A_H, A_T, Z, hh_le, hA_eq, hUH_orth, hUH_AH, _hUH_AT, hAH_AT,
      hAT_frob, hAT_op, hAT_zero, hZ_op, hZ_frob, hZ1, hZ2⟩ := exists_headTail_split hk A
    have hZ_tr : (Zᵀ * Z).trace ≤ 3 * (k : ℝ) := by
      open scoped Matrix.Norms.Frobenius in
      rwa [← frobenius_norm_sq_eq_trace_transpose_mul]
    -- Verify `hL_tail` for `osnap_spectral_tail`.
    have hL_tail : ((s * b : ℕ) : ℝ) * Real.exp (-2 * L + 8 * (3 * (k : ℝ) / (b : ℝ))) ≤ δ / 8 := by
      have hkb : 8 * (3 * (k : ℝ) / (b : ℝ)) ≤ L / 10 := by
        have h1 : (k : ℝ) / (b : ℝ) ≤ L * ε / 5000 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb_pos1) (by norm_num)]
          have := (div_le_iff₀ (show 0 < L * ε by positivity)).mp hb_ge
          linarith only [this]
        rw [show 8 * (3 * (k : ℝ) / (b : ℝ)) = 24 * ((k : ℝ) / (b : ℝ)) by ring]
        nlinarith only [h1, hε1, hL_ge]
      have hsb_exp : ((s * b : ℕ) : ℝ) ≤ Real.exp (L / 2) := by
        have h1 : ((s * b : ℕ) : ℝ) ≤ 2 * 10 ^ 12 * ((k : ℝ) / δ) ^ 2 * (1 / ε) ^ 2 := by
          refine hsb_le.trans ?_
          have hlog_le_id : Real.log ((k : ℝ) / δ) ≤ (k : ℝ) / δ := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / δ by positivity)]
          have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
          have hk_le : (k : ℝ) ≤ (k : ℝ) / δ := by
            calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
              _ ≤ (k : ℝ) * (1 / δ) := mul_le_mul_of_nonneg_left h1δ hk_pos.le
              _ = (k : ℝ) / δ := by ring
          have hprod : (k : ℝ) * Real.log ((k : ℝ) / δ) ≤ ((k : ℝ) / δ) ^ 2 := by
            rw [sq]
            exact mul_le_mul hk_le hlog_le_id (by linarith only [hlogkδ_ge]) (by positivity)
          have hlhs' : 2 * 10 ^ 12 * (k : ℝ) * Real.log ((k : ℝ) / δ) / ε ^ 2 =
              2 * 10 ^ 12 * ((k : ℝ) * Real.log ((k : ℝ) / δ)) * (1 / ε) ^ 2 := by ring
          rw [hlhs']
          gcongr
        refine h1.trans ?_
        have hpow_exp : ((k : ℝ) / δ) ^ 2 * (1 / ε) ^ 2 =
            Real.exp (2 * Real.log ((k : ℝ) / δ) + 2 * Real.log (1 / ε)) := by
          rw [Real.exp_add,
            show (2 : ℝ) * Real.log ((k : ℝ) / δ) =
              ((2 : ℕ) : ℝ) * Real.log ((k : ℝ) / δ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by positivity),
            show (2 : ℝ) * Real.log (1 / ε) = ((2 : ℕ) : ℝ) * Real.log (1 / ε) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by positivity)]
        have hc_exp : (2 * 10 ^ 12 : ℝ) ≤ Real.exp 100 := by
          have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h100 : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
            calc (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) h3 100
              _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
          norm_num at h100 ⊢; linarith
        calc 2 * 10 ^ 12 * ((k : ℝ) / δ) ^ 2 * (1 / ε) ^ 2
            = (2 * 10 ^ 12) * (((k : ℝ) / δ) ^ 2 * (1 / ε) ^ 2) := by ring
          _ ≤ Real.exp 100 * Real.exp (2 * Real.log ((k : ℝ) / δ) + 2 * Real.log (1 / ε)) := by
              rw [← hpow_exp]; gcongr
          _ = Real.exp (100 + 2 * Real.log ((k : ℝ) / δ) + 2 * Real.log (1 / ε)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (L / 2) := by
              apply Real.exp_le_exp.mpr
              have h1ε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
              dsimp [L]; linarith
      calc ((s * b : ℕ) : ℝ) * Real.exp (-2 * L + 8 * (3 * (k : ℝ) / (b : ℝ)))
          ≤ Real.exp (L / 2) * Real.exp (-2 * L + L / 10) := by gcongr
        _ = Real.exp (-(7 / 5) * L) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-Real.log (8 / δ)) := by
            apply Real.exp_le_exp.mpr
            have hlog8 : Real.log (8 / δ) ≤ Real.log ((k : ℝ) / δ) + 3 := by
              have h8k : 8 / δ ≤ 8 * ((k : ℝ) / δ) := by
                rw [show 8 * ((k : ℝ) / δ) = 8 * (k : ℝ) / δ by ring]
                exact div_le_div_of_nonneg_right (by linarith) hδ0.le
              have hlog8_le : Real.log 8 ≤ 3 := by
                have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                have h8 : (8 : ℝ) ≤ Real.exp 3 := by
                  calc (8 : ℝ) = 2 ^ 3 := by norm_num
                    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
                    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
                calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h8
                  _ = 3 := Real.log_exp 3
              calc Real.log (8 / δ) ≤ Real.log (8 * ((k : ℝ) / δ)) :=
                    Real.log_le_log (by positivity) h8k
                _ = Real.log 8 + Real.log ((k : ℝ) / δ) :=
                    Real.log_mul (by norm_num) (by positivity)
                _ ≤ Real.log ((k : ℝ) / δ) + 3 := by linarith
            have h1ε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
            dsimp [L]; linarith
        _ = δ / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hspec := osnap_spectral_tail hk hs_pos1 hb_pos1 hZ_op hZ_tr hε0 hδ0 hL_ge hL_tail hs_ge
      hb_ge
    -- Tail Frobenius bound on `W_T`.
    let R := rankKResidualSq A k
    let W_T : Matrix (Fin n) (Fin d) ℝ :=
      if R = 0 then 0 else Real.sqrt ((k : ℝ) / R) • A_T
    have hWT_op : spectralOpNorm W_T ≤ 1 := by
      dsimp [W_T]
      split_ifs with hR0
      · simp [spectralOpNorm_zero]
      · have hRpos : 0 < R := lt_of_le_of_ne (rankKResidualSq_nonneg A k) (Ne.symm hR0)
        rw [spectralOpNorm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hAT_op_sq : spectralOpNorm A_T ^ 2 ≤ R / (k : ℝ) :=
          (pow_le_pow_left₀ (spectralOpNorm_nonneg A_T) hAT_op 2).trans_eq
            (Real.sq_sqrt (div_nonneg hRpos.le hk_pos.le))
        have hsq : (Real.sqrt ((k : ℝ) / R) * spectralOpNorm A_T) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, one_pow, Real.sq_sqrt (div_nonneg hk_pos.le hRpos.le)]
          calc ((k : ℝ) / R) * spectralOpNorm A_T ^ 2
              ≤ ((k : ℝ) / R) * (R / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hAT_op_sq (div_nonneg hk_pos.le hRpos.le)
            _ = 1 := by field_simp [hk_pos.ne', hRpos.ne']
        nlinarith only [hsq,
          mul_nonneg (Real.sqrt_nonneg ((k : ℝ) / R)) (spectralOpNorm_nonneg A_T)]
    have hWT_tr : (W_Tᵀ * W_T).trace ≤ (k : ℝ) := by
      open scoped Matrix.Norms.Frobenius in
      rw [← frobenius_norm_sq_eq_trace_transpose_mul]
      dsimp [W_T]
      split_ifs with hR0
      · simp
      · have hRpos : 0 < R := lt_of_le_of_ne (rankKResidualSq_nonneg A k) (Ne.symm hR0)
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (div_nonneg hk_pos.le hRpos.le)]
        calc ((k : ℝ) / R) * ‖A_T‖ ^ 2 ≤ ((k : ℝ) / R) * R :=
              mul_le_mul_of_nonneg_left hAT_frob (div_nonneg hk_pos.le hRpos.le)
          _ = (k : ℝ) := div_mul_cancel₀ _ hRpos.ne'
    have hsb_ge_hw :
        500000 * (k : ℝ) * Real.log (12 * (k : ℝ) / δ) / ε ^ 2 ≤ ((s * b : ℕ) : ℝ) := by
      push_cast
      have hprod := mul_le_mul hs_ge hb_ge (by positivity) (by positivity)
      have hcancel : (5000 * L * Real.log (12 * (k : ℝ) / δ) / ε) * (5000 * (k : ℝ) / (L * ε)) =
          25000000 * (k : ℝ) * Real.log (12 * (k : ℝ) / δ) / ε ^ 2 := by
        field_simp [hε0.ne', (show 0 < L by linarith only [hL_ge]).ne']; ring
      rw [hcancel] at hprod
      refine le_trans ?_ hprod
      rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hε0)]
      nlinarith only [hk_pos, hlog12_ge]
    have hs_ge_hw : 500000 * Real.log (12 * (k : ℝ) / δ) / ε ≤ (s : ℝ) := by
      refine le_trans ?_ hs_ge
      rw [div_le_div_iff_of_pos_right hε0]
      nlinarith only [hL_ge, hlog12_ge]
    have htail := osnap_tailFrob_tail hk hs_pos1 hb_pos1 hWT_op hWT_tr hε0 hδ0 hδ1 hsb_ge_hw
      hs_ge_hw
    -- Combine both events via `osnapMeasure_real_ge_of_bad_le` and
    -- `isColumnPCP_of_stableRank_and_tailFrob`.
    open scoped Matrix.Norms.Frobenius in
    let BadAll : (Fin s → Fin n → Fin b) → (Fin s → Fin n → Bool) → Prop := fun h σ ↦
      let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
      ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z) ∨
      (ε / 4) * (k : ℝ) < |‖S * W_T‖ ^ 2 - ‖W_T‖ ^ 2|
    refine osnapMeasure_real_ge_of_bad_le hb_pos1 (fun S ↦ IsColumnPCP A ε 0 k S) BadAll ?_ ?_
    · intro h σ hgood
      dsimp only [BadAll] at hgood
      push Not at hgood
      obtain ⟨hZ_bd, hWT_bd⟩ := hgood
      have hTail_frob : |‖osnapMatrix s b n (fun t i ↦ (h t i, σ t i)) * A_T‖ ^ 2 - ‖A_T‖ ^ 2| ≤
          (ε / 4) * R := by
        by_cases hR0 : R = 0
        · simp [hAT_zero hR0, hR0]
        · have hRpos : 0 < R := lt_of_le_of_ne (rankKResidualSq_nonneg A k) (Ne.symm hR0)
          have hscale : |‖osnapMatrix s b n (fun t i ↦ (h t i, σ t i)) * W_T‖ ^ 2 - ‖W_T‖ ^ 2| =
              ((k : ℝ) / R) * |‖osnapMatrix s b n (fun t i ↦ (h t i, σ t i)) * A_T‖ ^ 2 -
                ‖A_T‖ ^ 2| := by
            simp only [W_T, hR0, ↓reduceIte, Matrix.mul_smul, norm_smul,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← mul_sub, abs_mul]
            rw [Real.sq_sqrt (div_nonneg hk_pos.le hRpos.le), abs_of_pos (div_pos hk_pos hRpos)]
          rw [hscale] at hWT_bd
          have hmul := mul_le_mul_of_nonneg_left hWT_bd (show 0 ≤ R / (k : ℝ) by positivity)
          have hL : (R / (k : ℝ)) * (((k : ℝ) / R) *
              |‖osnapMatrix s b n (fun t i ↦ (h t i, σ t i)) * A_T‖ ^ 2 - ‖A_T‖ ^ 2|) =
              |‖osnapMatrix s b n (fun t i ↦ (h t i, σ t i)) * A_T‖ ^ 2 - ‖A_T‖ ^ 2| := by
            field_simp [hk_pos.ne', hRpos.ne']
          have hRr : (R / (k : ℝ)) * ((ε / 4) * (k : ℝ)) = (ε / 4) * R := by
            field_simp [hk_pos.ne']
          linarith
      exact isColumnPCP_of_stableRank_and_tailFrob hk hε0.le hh_le hA_eq hUH_orth hUH_AH hAH_AT
        hAT_zero hZ1 hZ2 hZ_bd.le hTail_frob
    · have hunion_card : ∀ h : Fin s → Fin n → Fin b,
          ((Finset.univ.filter (BadAll h)).card : ℝ) ≤
            ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
              let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
              ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)).card : ℝ) +
            ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
              let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
              (ε / 4) * (k : ℝ) < |‖S * W_T‖ ^ 2 - ‖W_T‖ ^ 2|).card : ℝ) := by
        intro h
        have hsub : Finset.univ.filter (BadAll h) ⊆
            (Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
              let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
              ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)) ∪
            (Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
              let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
              (ε / 4) * (k : ℝ) < |‖S * W_T‖ ^ 2 - ‖W_T‖ ^ 2|) := by
          intro σ hσ
          rcases (Finset.mem_filter.mp hσ).2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      calc ((b : ℝ) ^ (s * n))⁻¹ *
              ∑ h : Fin s → Fin n → Fin b,
                ((2 : ℝ) ^ (s * n))⁻¹ * ((Finset.univ.filter (BadAll h)).card : ℝ)
          ≤ ((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b,
              (((2 : ℝ) ^ (s * n))⁻¹ *
                ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
                  let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
                  ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)).card : ℝ) +
               ((2 : ℝ) ^ (s * n))⁻¹ *
                ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
                  let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
                  (ε / 4) * (k : ℝ) < |‖S * W_T‖ ^ 2 - ‖W_T‖ ^ 2|).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) (by positivity)
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hunion_card h) (by positivity)
        _ = (((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b, ((2 : ℝ) ^ (s * n))⁻¹ *
              ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
                let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
                ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)).card : ℝ)) +
            (((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b, ((2 : ℝ) ^ (s * n))⁻¹ *
              ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
                let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
                (ε / 4) * (k : ℝ) < |‖S * W_T‖ ^ 2 - ‖W_T‖ ^ 2|).card : ℝ)) := by
            rw [Finset.sum_add_distrib, mul_add]
        _ ≤ δ / 2 + δ / 2 := add_le_add ((le_of_eq (by congr 1)).trans hspec)
            ((le_of_eq (by congr 1)).trans htail)
        _ = δ := by ring
  · -- Branch B: `k / ε < 5000 * L` → use dense JL (`b = 1`).
    push Not at hbranch
    let s : ℕ := ⌈300000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2⌉₊
    have hs_ge : 300000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
    have hlog1δ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; linarith only [hδ1])
    have hs_ge1_r : (1 : ℝ) ≤ 300000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith only [hk1, hlog1δ_nn, hε0, hε1]
    have hs_pos1 : 1 ≤ s := by exact_mod_cast hs_ge1_r.trans hs_ge
    have hs_le : (s : ℝ) ≤ 600000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 := by
      have hceil : (s : ℝ) < 300000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : 600000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 =
          2 * (300000000000 * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2) := by ring
      linarith only [hceil, hs_ge1_r, h2]
    have hklog : (k : ℝ) + Real.log (1 / δ) ≤ 3 * (k : ℝ) * Real.log ((k : ℝ) / δ) := by
      have h1 : Real.log (1 / δ) ≤ Real.log ((k : ℝ) / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hk1 hδ0.le)
      nlinarith only [hk1, hlogkδ_ge, h1]
    have hs_m_le : (s : ℝ) ≤ 1800000000000 * (k : ℝ) * Real.log ((k : ℝ) / δ) / ε ^ 2 :=
      hs_le.trans ((div_le_div_iff_of_pos_right (sq_pos_of_pos hε0)).mpr (by linarith only [hklog]))
    have hsb_le : ((s * 1 : ℕ) : ℝ) ≤ 2 * 10 ^ 12 * (k : ℝ) * Real.log ((k : ℝ) / δ) / ε ^ 2 := by
      rw [Nat.mul_one]
      exact hs_m_le.trans ((div_le_div_iff_of_pos_right (sq_pos_of_pos hε0)).mpr
        (by nlinarith only [hk_pos, hlogkδ_ge]))
    have hs_s_le : (s : ℝ) ≤
        5 * 10 ^ 18 * Real.log ((k : ℝ) / δ) * Real.log ((k : ℝ) / (ε * δ)) / ε := by
      refine hs_m_le.trans ?_
      rw [show 1800000000000 * (k : ℝ) * Real.log ((k : ℝ) / δ) / ε ^ 2 =
          (1800000000000 * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ)) / ε by field_simp [hε0.ne'],
        div_le_div_iff_of_pos_right hε0]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show (k : ℝ) / ε ≤ 5000 * (510 * Real.log ((k : ℝ) / (ε * δ)))
          by linarith only [hbranch, hL_le]) (by norm_num : (0 : ℝ) ≤ 1800000000000))
        (show 0 ≤ Real.log ((k : ℝ) / δ) by linarith only [hlogkδ_ge])
      have hprod_nn : 0 ≤ Real.log ((k : ℝ) / δ) * Real.log ((k : ℝ) / (ε * δ)) :=
        mul_nonneg (by linarith only [hlogkδ_ge]) (by linarith only [hlogkεδ_ge])
      linarith only [hmul, hprod_nn]
    exact ⟨s, 1, hs_pos1, le_rfl, hsb_le, hs_s_le,
      fun A ↦ osnapMeasure_b1_isColumnPCP hk hε0 hε1 hδ0 hδ1 hs_ge A⟩

end

end Papers.arxiv_2408_08494
