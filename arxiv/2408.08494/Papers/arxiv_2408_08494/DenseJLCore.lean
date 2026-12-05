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

public import Papers.arxiv_2408_08494.PCPCore
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.HansonWright

/-!
# Dense Rademacher JL Core Tools (`arXiv:2408.08494`, Lemma 3.5(1))

This module provides the dense Rademacher Johnson–Lindenstrauss matrix distribution
`denseJLMeasure`, Hanson–Wright bilinear and tail-Frobenius concentration inequalities,
`1 / 4`-net operator-norm criteria, and the deterministic fixed-cardinality dyadic-block
operator-norm bound `dyadic_block_opNorm_le` used in `DenseJLPCP` to prove Lemma 3.5(1) without
any `log d` or `log k` loss.

## Main definitions

* `Papers.arxiv_2408_08494.denseJLMatrix`: maps Rademacher entries `ω : Fin m × Fin n → ℝ` to
  the scaled JL matrix `(1 / √m) • Matrix.of (fun r i ↦ ω (r, i))`.
* `Papers.arxiv_2408_08494.denseJLMeasure`: law of the `m × n` dense Rademacher JL matrix.
* `Papers.arxiv_2408_08494.colSubmatrix`: column restriction of an orthonormal matrix to a
  dyadic block.

## Main results

* `Papers.arxiv_2408_08494.denseJL_bilinear_tail`: Hanson–Wright bilinear inner-product tail.
* `Papers.arxiv_2408_08494.denseJL_tailFrob_bound`: Hanson–Wright tail-Frobenius concentration.
* `Papers.arxiv_2408_08494.dyadic_block_opNorm_le`: deterministic dyadic-block operator-norm
  criterion.
-/

public section

namespace Papers.arxiv_2408_08494

open MeasureTheory ProbabilityTheory Real Matrix Matrix.OrderedSVD
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

/-! ### Part 1: Dense Johnson–Lindenstrauss (Rademacher) PCP (Lemma 3.5(1)) -/

/-- The `m × n` dense Rademacher JL matrix built from `±1` entries `ω : Fin m × Fin n → ℝ`. -/
@[expose] noncomputable def denseJLMatrix (m n : ℕ) (ω : Fin m × Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r i ↦ (Real.sqrt m)⁻¹ * ω (r, i)

/-- Entrywise formula for `denseJLMatrix`. -/
theorem denseJLMatrix_apply (m n : ℕ) (ω : Fin m × Fin n → ℝ) (r : Fin m) (i : Fin n) :
    denseJLMatrix m n ω r i = (Real.sqrt m)⁻¹ * ω (r, i) := rfl

/-- The `m × n` dense Johnson–Lindenstrauss measure with i.i.d. entries uniform in `± 1 / √m`. -/
@[expose] noncomputable def denseJLMeasure (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure).map (denseJLMatrix m n)

/-- Pushforward characterization of `denseJLMeasure`. -/
theorem denseJLMeasure_eq_map (m n : ℕ) :
    denseJLMeasure m n =
      (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure).map
        (denseJLMatrix m n) := rfl

theorem measurable_denseJLMatrix (m n : ℕ) : Measurable (denseJLMatrix m n) := by
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦ ?_
  simp only [denseJLMatrix, Matrix.of_apply]
  exact measurable_const.mul (measurable_pi_apply (r, i))

instance isProbabilityMeasure_denseJLMeasure (m n : ℕ) :
    IsProbabilityMeasure (denseJLMeasure m n) := by
  unfold denseJLMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_denseJLMatrix m n).aemeasurable).mpr inferInstance

/-- Coordinate projections on the product Rademacher space are i.i.d. `1`-sub-Gaussian with
unit second moment. -/
private theorem rademacher_pi_hansonWright_hyp (m n : ℕ) :
    let P := Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure
    let X : Fin m × Fin n → (Fin m × Fin n → ℝ) → ℝ := fun p ω ↦ ω p
    iIndepFun X P ∧
    (∀ p, HasSubgaussianMGF (X p) 1 P) ∧
    (∀ p, ∫ ω, X p ω ^ 2 ∂P = 1) := by
  intro P X
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmp : ∀ p, MeasurePreserving (X p) P TauCeti.Probability.rademacherMeasure := fun p ↦
    measurePreserving_eval (fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure) p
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
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; norm_num
    rwa [hc] at h0
  have hsq : ∀ p, ∫ ω, X p ω ^ 2 ∂P = 1 := by
    intro p
    have hmeas : AEMeasurable (X p) P := (measurable_pi_apply p).aemeasurable
    have h1 := (integral_map hmeas
      ((measurable_id.pow_const 2).aestronglyMeasurable (μ := P.map (X p)))).symm
    rw [(hmp p).map_eq] at h1
    simpa using h1.trans (TauCeti.Probability.integral_pow_rademacherMeasure 2)
  exact ⟨hindep, hsubg, hsq⟩

/-- Block-diagonal replication of an `n × n` matrix `B` across `m` rows of a JL sketch. -/
private def blockDiagMat {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.2 q.2 else 0

private theorem blockDiagMat_quad {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ω : Fin m × Fin n → ℝ) :
    ω ⬝ᵥ blockDiagMat (m := m) B *ᵥ ω =
      ∑ r : Fin m, (fun i : Fin n ↦ ω (r, i)) ⬝ᵥ B *ᵥ (fun i : Fin n ↦ ω (r, i)) := by
  simp only [dotProduct, Matrix.mulVec, blockDiagMat, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp
  · intro r' _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem blockDiagMat_sum_sq {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, (blockDiagMat (m := m) B p q) ^ 2 =
      (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
  simp only [blockDiagMat, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r : Fin m,
      (∑ i : Fin n, ∑ q : Fin m × Fin n, (if r = q.1 then B i q.2 else 0) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
    intro r
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp
    · intro r' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  simp

private theorem blockDiagMat_trace {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ p : Fin m × Fin n, blockDiagMat (m := m) B p p = (m : ℝ) * B.trace := by
  rw [Fintype.sum_prod_type]
  simp [blockDiagMat, Matrix.trace]

private theorem blockDiagMat_l2OpNorm_le {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖blockDiagMat (m := m) B‖ ≤ spectralOpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (spectralOpNorm_nonneg B) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin (blockDiagMat (m := m) B)) x‖ ^ 2 ≤
      (spectralOpNorm B * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    let xr : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ x (r, j)
    have hLHS : ∑ i : Fin n, ‖(Matrix.toEuclideanLin (blockDiagMat (m := m) B) x) (r, i)‖ ^ 2 =
        ‖Matrix.toEuclideanLin B xr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        blockDiagMat, Matrix.of_apply, xr]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp
      · intro r' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRHS : ∑ j : Fin n, ‖x (r, j)‖ ^ 2 = ‖xr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hLHS, hRHS]
    have hle := norm_toEuclideanLin_le_spectralOpNorm_mul B xr
    have hle2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa [mul_pow] using hle2
  have hrhs_nn : 0 ≤ spectralOpNorm B * ‖x‖ := mul_nonneg (spectralOpNorm_nonneg B) (norm_nonneg x)
  change ‖(Matrix.toEuclideanLin (blockDiagMat (m := m) B)) x‖ ≤ spectralOpNorm B * ‖x‖
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hsq

/-- Hanson–Wright concentration for a single symmetric quadratic form
`uᵀ (Sᵀ S - 1) v` under the `m × n` dense Rademacher JL matrix `S`, for unit vectors `u, v`. -/
theorem denseJL_bilinear_tail {m n : ℕ} (hm : 1 ≤ m)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure).real
      { ω | t < |⟪WithLp.toLp 2 (denseJLMatrix m n ω *ᵥ u.ofLp),
                  WithLp.toLp 2 (denseJLMatrix m n ω *ᵥ v.ofLp)⟫ - ⟪u, v⟫| } ≤
      2 * Real.exp (-(1 / 3200 : ℝ) * ((m : ℝ) * min (t ^ 2) t)) := by
  let P := Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin m × Fin n → (Fin m × Fin n → ℝ) → ℝ := fun p ω ↦ ω p
  obtain ⟨hindep, hsubg, hsq⟩ := rademacher_pi_hansonWright_hyp m n
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let B : Matrix (Fin n) (Fin n) ℝ :=
    ((2 * (m : ℝ))⁻¹) • Matrix.of fun i j ↦ u i * v j + v i * u j
  let M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := blockDiagMat (m := m) B
  have hquad_eq : ∀ ω : Fin m × Fin n → ℝ,
      ω ⬝ᵥ M *ᵥ ω = ⟪WithLp.toLp 2 (denseJLMatrix m n ω *ᵥ u.ofLp),
                      WithLp.toLp 2 (denseJLMatrix m n ω *ᵥ v.ofLp)⟫ := by
    intro ω
    rw [blockDiagMat_quad, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, denseJLMatrix, Matrix.mulVec, dotProduct,
      Matrix.of_apply, B, Matrix.smul_apply, smul_eq_mul]
    have hsq_inv : (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ = (m : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hm_pos.le]
    have hL : ∑ i : Fin n, ω (r, i) * ∑ j : Fin n, (2 * (m : ℝ))⁻¹ * (u i * v j + v i * u j) *
          ω (r, j) =
        (m : ℝ)⁻¹ * (∑ i : Fin n, ω (r, i) * u i) * (∑ j : Fin n, ω (r, j) * v j) := by
      have hlhs : (∑ i : Fin n, ω (r, i) * ∑ j : Fin n,
            (2 * (m : ℝ))⁻¹ * (u i * v j + v i * u j) * ω (r, j)) =
          ∑ i : Fin n, ∑ j : Fin n,
            ω (r, i) * ((2 * (m : ℝ))⁻¹ * (u i * v j + v i * u j) * ω (r, j)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [hlhs]
      have hsplit : (∑ i : Fin n, ∑ j : Fin n,
            ω (r, i) * ((2 * (m : ℝ))⁻¹ * (u i * v j + v i * u j) * ω (r, j))) =
          (2 * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin n, ω (r, i) * u i * (ω (r, j) * v j)) +
          (2 * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin n, ω (r, i) * v i * (ω (r, j) * u j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit]
      have hcomm : (∑ i : Fin n, ∑ j : Fin n, ω (r, i) * v i * (ω (r, j) * u j)) =
          ∑ i : Fin n, ∑ j : Fin n, ω (r, i) * u i * (ω (r, j) * v j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm]
      have hprod : (∑ i : Fin n, ∑ j : Fin n, ω (r, i) * u i * (ω (r, j) * v j)) =
          (∑ i : Fin n, ω (r, i) * u i) * (∑ j : Fin n, ω (r, j) * v j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hprod]; ring
    have hR : (∑ j : Fin n, (Real.sqrt m)⁻¹ * ω (r, j) * v j) *
          (∑ i : Fin n, (Real.sqrt m)⁻¹ * ω (r, i) * u i) =
        (m : ℝ)⁻¹ * (∑ i : Fin n, ω (r, i) * u i) * (∑ j : Fin n, ω (r, j) * v j) := by
      have h1 : ∑ j : Fin n, (Real.sqrt m)⁻¹ * ω (r, j) * v j =
          (Real.sqrt m)⁻¹ * ∑ j : Fin n, ω (r, j) * v j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ i : Fin n, (Real.sqrt m)⁻¹ * ω (r, i) * u i =
          (Real.sqrt m)⁻¹ * ∑ i : Fin n, ω (r, i) * u i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]
      calc (Real.sqrt m)⁻¹ * (∑ j, ω (r, j) * v j) * ((Real.sqrt m)⁻¹ * ∑ i, ω (r, i) * u i)
          = ((Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹) * (∑ i, ω (r, i) * u i) *
              (∑ j, ω (r, j) * v j) := by ring
        _ = _ := by rw [hsq_inv]
    rw [hL, hR]
  have hint_eq : ∫ ω, ω ⬝ᵥ M *ᵥ ω ∂P = ⟪u, v⟫ := by
    rw [(hindep.integral_dotProduct_mulVec_eq_sum_diag hsubg M).2]
    simp_rw [hsq, mul_one]
    rw [blockDiagMat_trace]
    have hB_tr : B.trace = (m : ℝ)⁻¹ * ⟪u, v⟫ := by
      rw [Matrix.trace, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, B, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [hB_tr, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  have hu_sq : ∑ i : Fin n, (u i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hv_sq : ∑ i : Fin n, (v i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [hv, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hM_frob : ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, (M p q) ^ 2 ≤ (m : ℝ)⁻¹ := by
    rw [blockDiagMat_sum_sq]
    have hB_frob : ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 ≤ (m : ℝ)⁻¹ ^ 2 := by
      have hstep : ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 ≤
          (2 * (m : ℝ))⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (2 * (u i) ^ 2 * (v j) ^ 2 +
            2 * (v i) ^ 2 * (u j) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [B, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith [sq_nonneg (u i * v j - v i * u j)]
      refine hstep.trans ?_
      have hsum : ∑ i : Fin n, ∑ j : Fin n,
          (2 * (u i) ^ 2 * (v j) ^ 2 + 2 * (v i) ^ 2 * (u j) ^ 2) = 4 := by
        simp_rw [Finset.sum_add_distrib]
        have h1 : ∑ i : Fin n, ∑ j : Fin n, 2 * (u i) ^ 2 * (v j) ^ 2 = 2 := by
          have : ∀ i : Fin n, ∑ j : Fin n, 2 * (u i) ^ 2 * (v j) ^ 2 =
              (2 * (u i) ^ 2) * ∑ j : Fin n, (v j) ^ 2 := fun i ↦ (Finset.mul_sum _ _ _).symm
          simp_rw [this, hv_sq, mul_one, ← Finset.mul_sum, hu_sq, mul_one]
        have h2 : ∑ i : Fin n, ∑ j : Fin n, 2 * (v i) ^ 2 * (u j) ^ 2 = 2 := by
          have : ∀ i : Fin n, ∑ j : Fin n, 2 * (v i) ^ 2 * (u j) ^ 2 =
              (2 * (v i) ^ 2) * ∑ j : Fin n, (u j) ^ 2 := fun i ↦ (Finset.mul_sum _ _ _).symm
          simp_rw [this, hu_sq, mul_one, ← Finset.mul_sum, hv_sq, mul_one]
        linarith
      rw [hsum]; field_simp; norm_num
    calc (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2
        ≤ (m : ℝ) * (m : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hB_frob hm_pos.le
      _ = (m : ℝ)⁻¹ := by field_simp
  have hM_op : open scoped Matrix.Norms.L2Operator in ‖M‖ ≤ (m : ℝ)⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    refine (blockDiagMat_l2OpNorm_le B).trans ?_
    rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm_pos.le) fun x ↦ ?_
    have hBx : Matrix.toEuclideanLin B x =
        ((2 * (m : ℝ))⁻¹ * ⟪v, x⟫) • u + ((2 * (m : ℝ))⁻¹ * ⟪u, x⟫) • v := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, B,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    change ‖Matrix.toEuclideanLin B x‖ ≤ (m : ℝ)⁻¹ * ‖x‖
    rw [hBx]
    calc ‖((2 * (m : ℝ))⁻¹ * ⟪v, x⟫) • u + ((2 * (m : ℝ))⁻¹ * ⟪u, x⟫) • v‖
        ≤ ‖((2 * (m : ℝ))⁻¹ * ⟪v, x⟫) • u‖ + ‖((2 * (m : ℝ))⁻¹ * ⟪u, x⟫) • v‖ := norm_add_le _ _
      _ = |(2 * (m : ℝ))⁻¹ * ⟪v, x⟫| * ‖u‖ + |(2 * (m : ℝ))⁻¹ * ⟪u, x⟫| * ‖v‖ := by
          simp [norm_smul]
      _ ≤ (2 * (m : ℝ))⁻¹ * (1 * ‖x‖) * 1 + (2 * (m : ℝ))⁻¹ * (1 * ‖x‖) * 1 := by
          rw [hu, hv, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ))⁻¹)]
          gcongr
          · simpa [hv] using abs_real_inner_le_norm v x
          · simpa [hu] using abs_real_inner_le_norm u x
      _ = (m : ℝ)⁻¹ * ‖x‖ := by ring
  have hhw := hindep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hsubg M ht
  have hset_eq : { ω | t < |⟪WithLp.toLp 2 (denseJLMatrix m n ω *ᵥ u.ofLp),
                              WithLp.toLp 2 (denseJLMatrix m n ω *ᵥ v.ofLp)⟫ - ⟪u, v⟫| } =
      { ω | t < |(fun i ↦ X i ω) ⬝ᵥ M *ᵥ (fun i ↦ X i ω) -
                ∫ ω', (fun i ↦ X i ω') ⬝ᵥ M *ᵥ (fun i ↦ X i ω') ∂P| } := by
    ext ω; simp [X, hquad_eq ω, hint_eq]
  rw [hset_eq]
  refine hhw.trans ?_
  open scoped Matrix.Norms.L2Operator in
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hleft : (m : ℝ) * t ^ 2 ≤
      t ^ 2 / (((1 : ℝ≥0) : ℝ) ^ 2 * ∑ i, ∑ j, M i j ^ 2) := by
    have hden_nn : 0 ≤ ∑ i : Fin m × Fin n, ∑ j : Fin m × Fin n, M i j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases h0 : ∑ i : Fin m × Fin n, ∑ j : Fin m × Fin n, M i j ^ 2 = 0
    · exfalso
      have hM0 : ∀ i j, M i j = 0 := fun i j ↦ by
        have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          sq_nonneg (M a b)) |>.mp h0 i (Finset.mem_univ _)
        have h2 := Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg (M i b)) |>.mp h1 j
          (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp h2
      have hB_zero : ∀ i j, u i * v j + v i * u j = 0 := fun i j ↦ by
        have h1 := hM0 (⟨0, hm⟩, i) (⟨0, hm⟩, j)
        simp only [M, blockDiagMat, B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          ↓reduceIte] at h1
        have hne : (2 * (m : ℝ))⁻¹ ≠ 0 := by positivity
        exact (mul_eq_zero.mp h1).resolve_left hne
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (u i * v j + v i * u j) ^ 2 = 0 := by
        simp [hB_zero]
      have hsum_ge :
          2 * (1 + ⟪u, v⟫ ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j + v i * u j) ^ 2 := by
        have hexp : ∑ i : Fin n, ∑ j : Fin n, (u i * v j + v i * u j) ^ 2 =
            2 * (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) +
            2 * (∑ i : Fin n, u i * v i) ^ 2 := by
          have h1 : ∀ i j : Fin n, (u i * v j + v i * u j) ^ 2 =
              (u i) ^ 2 * (v j) ^ 2 + (v i) ^ 2 * (u j) ^ 2 + 2 * (u i * v i) * (u j * v j) := by
            intro i j; ring
          simp_rw [h1, Finset.sum_add_distrib]
          have ha : ∑ i : Fin n, ∑ j : Fin n, (u i) ^ 2 * (v j) ^ 2 =
              (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          have hb : ∑ i : Fin n, ∑ j : Fin n, (v i) ^ 2 * (u j) ^ 2 =
              (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          have hc : ∑ i : Fin n, ∑ j : Fin n, 2 * (u i * v i) * (u j * v j) =
              2 * (∑ i : Fin n, u i * v i) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [ha, hb, hc]; ring
        rw [hexp, hu_sq, hv_sq]
        have hip : ∑ i : Fin n, u i * v i = ⟪u, v⟫ := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ by
            rw [RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hip]; linarith
      nlinarith [sq_nonneg ⟪u, v⟫]
    · have hpos : 0 < ∑ i : Fin m × Fin n, ∑ j : Fin m × Fin n, M i j ^ 2 :=
        lt_of_le_of_ne hden_nn (Ne.symm h0)
      simp only [NNReal.coe_one, one_pow, one_mul]
      rw [le_div_iff₀ hpos]
      calc (m : ℝ) * t ^ 2 * ∑ i, ∑ j, M i j ^ 2
          ≤ (m : ℝ) * t ^ 2 * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hM_frob (by positivity)
        _ = t ^ 2 := by field_simp
  have hright : (m : ℝ) * t ≤ t / (((1 : ℝ≥0) : ℝ) * ‖M‖) := by
    by_cases h0 : ‖M‖ = 0
    · exfalso
      have hM0 : M = 0 := norm_eq_zero.mp h0
      have hsum0 : ∑ i : Fin m × Fin n, ∑ j : Fin m × Fin n, M i j ^ 2 = 0 := by simp [hM0]
      have h1 : ∀ i j, u i * v j + v i * u j = 0 := fun i j ↦ by
        have := congrFun (congrFun hM0 (⟨0, hm⟩, i)) (⟨0, hm⟩, j)
        simp only [M, blockDiagMat, B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply, ↓reduceIte] at this
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
      have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, (u i * v j + v i * u j) ^ 2 := by
        have hexp : ∑ i : Fin n, ∑ j : Fin n, (u i * v j + v i * u j) ^ 2 =
            2 * (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) +
            2 * (∑ i : Fin n, u i * v i) ^ 2 := by
          have h2 : ∀ i j : Fin n, (u i * v j + v i * u j) ^ 2 =
              (u i) ^ 2 * (v j) ^ 2 + (v i) ^ 2 * (u j) ^ 2 + 2 * (u i * v i) * (u j * v j) := by
            intro i j; ring
          simp_rw [h2, Finset.sum_add_distrib]
          have ha : ∑ i : Fin n, ∑ j : Fin n, (u i) ^ 2 * (v j) ^ 2 =
              (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          have hb : ∑ i : Fin n, ∑ j : Fin n, (v i) ^ 2 * (u j) ^ 2 =
              (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          have hc : ∑ i : Fin n, ∑ j : Fin n, 2 * (u i * v i) * (u j * v j) =
              2 * (∑ i : Fin n, u i * v i) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [ha, hb, hc]; ring
        rw [hexp, hu_sq, hv_sq]; positivity
      simp [h1] at hsum_pos
    · have hpos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg M) (Ne.symm h0)
      simp only [NNReal.coe_one, one_mul]
      rw [le_div_iff₀ hpos]
      calc (m : ℝ) * t * ‖M‖ ≤ (m : ℝ) * t * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hM_op (by positivity)
        _ = t := by field_simp
  rw [mul_min_of_nonneg _ _ hm_pos.le]
  exact le_min (min_le_of_left_le hleft) (min_le_of_right_le hright)

/-- Hanson–Wright tail for `|‖S * A_T‖_F^2 - ‖A_T‖_F^2|` under the `m × n` dense Rademacher JL
matrix `S`, using `‖A_T‖_F^2 ≤ R` and `spectralOpNorm A_T ≤ √(R / k)`. -/
theorem denseJL_tailFrob_bound {m n d k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A_T : Matrix (Fin n) (Fin d) ℝ) {R ε : ℝ} (hR : 0 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hAT_frob : open scoped Matrix.Norms.Frobenius in ‖A_T‖ ^ 2 ≤ R)
    (hAT_op : spectralOpNorm A_T ≤ Real.sqrt (R / (k : ℝ))) :
    (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure).real
      { ω | open scoped Matrix.Norms.Frobenius in
            (ε / 4) * R < |‖denseJLMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2| } ≤
      2 * Real.exp (-((m : ℝ) * (k : ℝ) * ε ^ 2 / 51200)) := by
  let P := Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin m × Fin n → (Fin m × Fin n → ℝ) → ℝ := fun p ω ↦ ω p
  by_cases hAT0 : A_T = 0
  · have hemp : { ω : Fin m × Fin n → ℝ | open scoped Matrix.Norms.Frobenius in
        (ε / 4) * R < |‖denseJLMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2| } = ∅ := by
      ext ω
      open scoped Matrix.Norms.Frobenius in
      simp only [hAT0, Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, sub_self, abs_zero,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [hemp, measureReal_empty]; positivity
  have hAT_frob_pos : open scoped Matrix.Norms.Frobenius in 0 < ‖A_T‖ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    have hne : ‖A_T‖ ≠ 0 := norm_ne_zero_iff.mpr hAT0
    positivity
  have hR_pos : 0 < R := lt_of_lt_of_le hAT_frob_pos hAT_frob
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨hindep, hsubg, hsq⟩ := rademacher_pi_hansonWright_hyp m n
  let B : Matrix (Fin n) (Fin n) ℝ := (m : ℝ)⁻¹ • (A_T * A_Tᵀ)
  let M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := blockDiagMat (m := m) B
  have hquad_eq : ∀ ω : Fin m × Fin n → ℝ,
      open scoped Matrix.Norms.Frobenius in
      ω ⬝ᵥ M *ᵥ ω = ‖denseJLMatrix m n ω * A_T‖ ^ 2 := by
    intro ω
    open scoped Matrix.Norms.Frobenius in
    rw [blockDiagMat_quad, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsq_inv : (Real.sqrt m)⁻¹ ^ 2 = (m : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hm_pos.le]
    calc (fun i ↦ ω (r, i)) ⬝ᵥ B *ᵥ (fun i ↦ ω (r, i))
        = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin d,
            (m : ℝ)⁻¹ * (ω (r, i) * A_T i j) * (ω (r, l) * A_T l j) := by
          simp only [dotProduct, Matrix.mulVec, B, Matrix.smul_apply, Matrix.mul_apply,
            Matrix.transpose_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin n, ∑ j : Fin d, ∑ l : Fin n,
            (m : ℝ)⁻¹ * (ω (r, i) * A_T i j) * (ω (r, l) * A_T l j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin d, ∑ i : Fin n, ∑ l : Fin n,
            (m : ℝ)⁻¹ * (ω (r, i) * A_T i j) * (ω (r, l) * A_T l j) :=
          Finset.sum_comm
      _ = (m : ℝ)⁻¹ * ∑ j : Fin d, (∑ i : Fin n, ω (r, i) * A_T i j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ j : Fin d, ((denseJLMatrix m n ω * A_T) r j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [denseJLMatrix, Matrix.mul_apply, Matrix.of_apply]
          have hfac : ∑ i : Fin n, (Real.sqrt m)⁻¹ * ω (r, i) * A_T i j =
              (Real.sqrt m)⁻¹ * ∑ i : Fin n, ω (r, i) * A_T i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hfac, mul_pow, hsq_inv]
  have hint_eq : open scoped Matrix.Norms.Frobenius in ∫ ω, ω ⬝ᵥ M *ᵥ ω ∂P = ‖A_T‖ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [(hindep.integral_dotProduct_mulVec_eq_sum_diag hsubg M).2]
    simp_rw [hsq, mul_one]
    rw [blockDiagMat_trace]
    have hB_tr : B.trace = (m : ℝ)⁻¹ * ‖A_T‖ ^ 2 := by
      rw [Matrix.trace_smul, smul_eq_mul, frobenius_norm_sq_eq_sum_sq]
      congr 1
      simp [Matrix.trace, Matrix.mul_apply, sq]
    rw [hB_tr, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  have hM_frob_pos : 0 < ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, (M p q) ^ 2 := by
    rw [blockDiagMat_sum_sq]
    have hdiag : (∑ i : Fin n, (B i i) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun j _ ↦ sq_nonneg (B i j))
        (Finset.mem_univ i)
    have hpos_tr : 0 < ∑ i : Fin n, B i i := by
      open scoped Matrix.Norms.Frobenius in
      have heq : ∑ i : Fin n, B i i = (m : ℝ)⁻¹ * ‖A_T‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [B, Matrix.mul_apply, sq]
      rw [heq]; positivity
    have hpos_sq : 0 < ∑ i : Fin n, (B i i) ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : ∑ i : Fin n, (B i i) ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hBi0 : ∀ i : Fin n, B i i = 0 := fun i ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0 i
          (Finset.mem_univ _))
      simp [hBi0] at hpos_tr
    have : 0 < ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := lt_of_lt_of_le hpos_sq hdiag
    positivity
  have hM_frob_le : ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, (M p q) ^ 2 ≤
      R ^ 2 / ((m : ℝ) * (k : ℝ)) := by
    open scoped Matrix.Norms.Frobenius in
    rw [blockDiagMat_sum_sq]
    have hB_frob : ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 =
        (m : ℝ)⁻¹ ^ 2 * ‖A_T * A_Tᵀ‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [B, mul_pow]
    have hAAT : ‖A_T * A_Tᵀ‖ ^ 2 ≤ R ^ 2 / (k : ℝ) := by
      have h1 := frobenius_norm_mul_le_mul_spectralOpNorm A_T A_Tᵀ
      rw [spectralOpNorm_transpose] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      have hop2 : spectralOpNorm A_T ^ 2 ≤ R / (k : ℝ) := by
        have := pow_le_pow_left₀ (spectralOpNorm_nonneg A_T) hAT_op 2
        rwa [Real.sq_sqrt (div_nonneg hR hk_pos.le)] at this
      calc ‖A_T * A_Tᵀ‖ ^ 2
          ≤ ‖A_T‖ ^ 2 * spectralOpNorm A_T ^ 2 := h2
        _ ≤ R * (R / (k : ℝ)) := mul_le_mul hAT_frob hop2 (sq_nonneg _) hR
        _ = R ^ 2 / (k : ℝ) := by ring
    rw [hB_frob]
    calc (m : ℝ) * ((m : ℝ)⁻¹ ^ 2 * ‖A_T * A_Tᵀ‖ ^ 2)
        ≤ (m : ℝ) * ((m : ℝ)⁻¹ ^ 2 * (R ^ 2 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAAT (sq_nonneg _)) hm_pos.le
      _ = R ^ 2 / ((m : ℝ) * (k : ℝ)) := by field_simp
  have hM_op_le : open scoped Matrix.Norms.L2Operator in ‖M‖ ≤ R / ((m : ℝ) * (k : ℝ)) := by
    open scoped Matrix.Norms.L2Operator in
    refine (blockDiagMat_l2OpNorm_le B).trans ?_
    have hB_op : spectralOpNorm B ≤ (m : ℝ)⁻¹ * (R / (k : ℝ)) := by
      dsimp [B]
      rw [spectralOpNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
      have h1 : spectralOpNorm (A_T * A_Tᵀ) ≤ spectralOpNorm A_T * spectralOpNorm A_Tᵀ :=
        spectralOpNorm_mul_le A_T A_Tᵀ
      rw [spectralOpNorm_transpose, ← sq] at h1
      have h2 := pow_le_pow_left₀ (spectralOpNorm_nonneg A_T) hAT_op 2
      rw [Real.sq_sqrt (div_nonneg hR hk_pos.le)] at h2
      exact h1.trans h2
    calc spectralOpNorm B ≤ (m : ℝ)⁻¹ * (R / (k : ℝ)) := hB_op
      _ = R / ((m : ℝ) * (k : ℝ)) := by field_simp
  have hM_op_pos : open scoped Matrix.Norms.L2Operator in 0 < ‖M‖ := by
    open scoped Matrix.Norms.L2Operator in
    by_contra hle
    have h0 : ‖M‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg M)
    have hM0 : M = 0 := norm_eq_zero.mp h0
    simp [hM0] at hM_frob_pos
  have hhw := hindep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hsubg M
    (t := (ε / 4) * R) (by positivity)
  have hset_eq : { ω | open scoped Matrix.Norms.Frobenius in
        (ε / 4) * R < |‖denseJLMatrix m n ω * A_T‖ ^ 2 - ‖A_T‖ ^ 2| } =
      { ω | (ε / 4) * R < |(fun i ↦ X i ω) ⬝ᵥ M *ᵥ (fun i ↦ X i ω) -
                ∫ ω', (fun i ↦ X i ω') ⬝ᵥ M *ᵥ (fun i ↦ X i ω') ∂P| } := by
    ext ω; open scoped Matrix.Norms.Frobenius in simp [X, hquad_eq ω, hint_eq]
  rw [hset_eq]
  refine hhw.trans ?_
  open scoped Matrix.Norms.L2Operator in
  gcongr
  have hmin_ge : (m : ℝ) * (k : ℝ) * ε ^ 2 / 16 ≤
      min (((ε / 4) * R) ^ 2 / (((1 : ℝ≥0) : ℝ) ^ 2 * ∑ i, ∑ j, M i j ^ 2))
          (((ε / 4) * R) / (((1 : ℝ≥0) : ℝ) * ‖M‖)) := by
    simp only [NNReal.coe_one, one_pow, one_mul]
    refine le_min ?_ ?_
    · rw [le_div_iff₀ hM_frob_pos]
      calc (m : ℝ) * (k : ℝ) * ε ^ 2 / 16 * ∑ i, ∑ j, M i j ^ 2
          ≤ (m : ℝ) * (k : ℝ) * ε ^ 2 / 16 * (R ^ 2 / ((m : ℝ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_frob_le (by positivity)
        _ = ((ε / 4) * R) ^ 2 := by field_simp; ring
    · rw [le_div_iff₀ hM_op_pos]
      calc (m : ℝ) * (k : ℝ) * ε ^ 2 / 16 * ‖M‖
          ≤ (m : ℝ) * (k : ℝ) * ε ^ 2 / 16 * (R / ((m : ℝ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_op_le (by positivity)
        _ = (ε ^ 2 / 16) * R := by field_simp
        _ ≤ (ε / 4) * R := by
            refine mul_le_mul_of_nonneg_right ?_ hR
            nlinarith
  have hcalc : (1 / 3200 : ℝ) * ((m : ℝ) * (k : ℝ) * ε ^ 2 / 16) =
      (m : ℝ) * (k : ℝ) * ε ^ 2 / 51200 := by ring
  linarith [mul_le_mul_of_nonneg_left hmin_ge (by norm_num : (0 : ℝ) ≤ 1 / 3200)]

/-- Bilinear `1/4`-net bound: if `|⟪x, M y⟫| ≤ t / 2` on `1/4`-nets of the unit spheres of `ℝ^a`
and `ℝ^b`, then `spectralOpNorm M ≤ t`. -/
theorem spectralOpNorm_le_of_quarter_nets {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    {Na : Finset (EuclideanSpace ℝ (Fin a))} {Nb : Finset (EuclideanSpace ℝ (Fin b))}
    (hNa_sub : ∀ x ∈ Na, ‖x‖ = 1) (_hNb_sub : ∀ y ∈ Nb, ‖y‖ = 1)
    (hNa_net : ∀ x : EuclideanSpace ℝ (Fin a), ‖x‖ = 1 → ∃ x₀ ∈ Na, ‖x - x₀‖ ≤ 1 / 4)
    (hNb_net : ∀ y : EuclideanSpace ℝ (Fin b), ‖y‖ = 1 → ∃ y₀ ∈ Nb, ‖y - y₀‖ ≤ 1 / 4)
    {t : ℝ} (ht : 0 ≤ t)
    (hgrid : ∀ x ∈ Na, ∀ y ∈ Nb, |⟪x, Matrix.toEuclideanLin M y⟫| ≤ t / 2) :
    spectralOpNorm M ≤ t := by
  have hbilin : ∀ (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)),
      ‖x‖ = 1 → ‖y‖ = 1 →
        |⟪x, Matrix.toEuclideanLin M y⟫| ≤ t / 2 + (1 / 2) * spectralOpNorm M := by
    intro x y hx hy
    obtain ⟨x₀, hx₀, hdx⟩ := hNa_net x hx
    obtain ⟨y₀, hy₀, hdy⟩ := hNb_net y hy
    have hsplit : ⟪x, Matrix.toEuclideanLin M y⟫ =
        ⟪x₀, Matrix.toEuclideanLin M y₀⟫ + ⟪x - x₀, Matrix.toEuclideanLin M y⟫ +
        ⟪x₀, Matrix.toEuclideanLin M (y - y₀)⟫ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [hsplit]
    have h1 : |⟪x₀, Matrix.toEuclideanLin M y₀⟫| ≤ t / 2 := hgrid x₀ hx₀ y₀ hy₀
    have h2 : |⟪x - x₀, Matrix.toEuclideanLin M y⟫| ≤ (1 / 4) * spectralOpNorm M := by
      calc |⟪x - x₀, Matrix.toEuclideanLin M y⟫|
          ≤ ‖x - x₀‖ * ‖Matrix.toEuclideanLin M y‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 / 4) * (spectralOpNorm M * ‖y‖) :=
            mul_le_mul hdx (norm_toEuclideanLin_le_spectralOpNorm_mul M y) (norm_nonneg _)
              (by norm_num)
        _ = (1 / 4) * spectralOpNorm M := by rw [hy, mul_one]
    have h3 : |⟪x₀, Matrix.toEuclideanLin M (y - y₀)⟫| ≤ (1 / 4) * spectralOpNorm M := by
      calc |⟪x₀, Matrix.toEuclideanLin M (y - y₀)⟫|
          ≤ ‖x₀‖ * ‖Matrix.toEuclideanLin M (y - y₀)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (spectralOpNorm M * ‖y - y₀‖) := by
            rw [hNa_sub x₀ hx₀]
            exact mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralOpNorm_mul M _)
              zero_le_one
        _ ≤ 1 * (spectralOpNorm M * (1 / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdy (spectralOpNorm_nonneg M))
              zero_le_one
        _ = (1 / 4) * spectralOpNorm M := by ring
    have htri1 := abs_add_le ⟪x₀, Matrix.toEuclideanLin M y₀⟫
      ⟪x - x₀, Matrix.toEuclideanLin M y⟫
    calc |⟪x₀, Matrix.toEuclideanLin M y₀⟫ + ⟪x - x₀, Matrix.toEuclideanLin M y⟫ +
            ⟪x₀, Matrix.toEuclideanLin M (y - y₀)⟫|
        ≤ |⟪x₀, Matrix.toEuclideanLin M y₀⟫ + ⟪x - x₀, Matrix.toEuclideanLin M y⟫| +
            |⟪x₀, Matrix.toEuclideanLin M (y - y₀)⟫| := abs_add_le _ _
      _ ≤ |⟪x₀, Matrix.toEuclideanLin M y₀⟫| + |⟪x - x₀, Matrix.toEuclideanLin M y⟫| +
            |⟪x₀, Matrix.toEuclideanLin M (y - y₀)⟫| := by linarith
      _ ≤ t / 2 + (1 / 2) * spectralOpNorm M := by linarith
  have hle_half : spectralOpNorm M ≤ t / 2 + (1 / 2) * spectralOpNorm M := by
    conv_lhs => rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [spectralOpNorm_nonneg M]) fun y ↦ ?_
    change ‖Matrix.toEuclideanLin M y‖ ≤ (t / 2 + (1 / 2) * spectralOpNorm M) * ‖y‖
    by_cases hy0 : y = 0
    · simp [hy0]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    by_cases hMy0 : Matrix.toEuclideanLin M y = 0
    · rw [hMy0, norm_zero]
      exact mul_nonneg (by linarith [spectralOpNorm_nonneg M]) (norm_nonneg y)
    have hMy_pos : 0 < ‖Matrix.toEuclideanLin M y‖ := norm_pos_iff.mpr hMy0
    let y' : EuclideanSpace ℝ (Fin b) := (‖y‖⁻¹) • y
    let x' : EuclideanSpace ℝ (Fin a) := (‖Matrix.toEuclideanLin M y‖⁻¹) • Matrix.toEuclideanLin M y
    have hy'1 : ‖y'‖ = 1 := by
      simp [y', norm_smul, inv_mul_cancel₀ hy_pos.ne']
    have hx'1 : ‖x'‖ = 1 := by
      simp [x', norm_smul, inv_mul_cancel₀ hMy_pos.ne']
    have hval : ⟪x', Matrix.toEuclideanLin M y'⟫ = ‖Matrix.toEuclideanLin M y‖ / ‖y‖ := by
      dsimp [x', y']
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hMy_pos.ne', hy_pos.ne']
    have hb := hbilin x' y' hx'1 hy'1
    rw [hval, abs_of_nonneg (div_nonneg (norm_nonneg _) hy_pos.le)] at hb
    exact (div_le_iff₀ hy_pos).mp hb
  linarith

/-- One-sided `1/4`-net bound for `spectralOpNorm M`: if `‖M y‖ ≤ B` on a `1/4`-net of `S^{b-1}`,
then `spectralOpNorm M ≤ (4 / 3) * B`. -/
theorem spectralOpNorm_le_of_quarter_net_right {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    {Nb : Finset (EuclideanSpace ℝ (Fin b))}
    (hNb_net : ∀ y : EuclideanSpace ℝ (Fin b), ‖y‖ = 1 → ∃ y₀ ∈ Nb, ‖y - y₀‖ ≤ 1 / 4)
    {B : ℝ} (hB : 0 ≤ B)
    (hgrid : ∀ y ∈ Nb, ‖Matrix.toEuclideanLin M y‖ ≤ B) :
    spectralOpNorm M ≤ (4 / 3 : ℝ) * B := by
  have hle : spectralOpNorm M ≤ B + (1 / 4) * spectralOpNorm M := by
    conv_lhs => rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [spectralOpNorm_nonneg M]) fun y ↦ ?_
    change ‖Matrix.toEuclideanLin M y‖ ≤ (B + (1 / 4) * spectralOpNorm M) * ‖y‖
    by_cases hy0 : y = 0
    · simp [hy0]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let y' : EuclideanSpace ℝ (Fin b) := (‖y‖⁻¹) • y
    have hy'1 : ‖y'‖ = 1 := by
      simp [y', norm_smul, inv_mul_cancel₀ hy_pos.ne']
    obtain ⟨y₀, hy₀, hdy⟩ := hNb_net y' hy'1
    have hunit : ‖Matrix.toEuclideanLin M y'‖ ≤ B + (1 / 4) * spectralOpNorm M := by
      have htri : Matrix.toEuclideanLin M y' =
          Matrix.toEuclideanLin M y₀ + Matrix.toEuclideanLin M (y' - y₀) := by
        rw [map_sub]; abel
      rw [htri]
      calc ‖Matrix.toEuclideanLin M y₀ + Matrix.toEuclideanLin M (y' - y₀)‖
          ≤ ‖Matrix.toEuclideanLin M y₀‖ + ‖Matrix.toEuclideanLin M (y' - y₀)‖ := norm_add_le _ _
        _ ≤ B + spectralOpNorm M * ‖y' - y₀‖ :=
            add_le_add (hgrid y₀ hy₀) (norm_toEuclideanLin_le_spectralOpNorm_mul M _)
        _ ≤ B + spectralOpNorm M * (1 / 4) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hdy (spectralOpNorm_nonneg M))
        _ = B + (1 / 4) * spectralOpNorm M := by ring
    have hscale : ‖Matrix.toEuclideanLin M y'‖ = ‖Matrix.toEuclideanLin M y‖ / ‖y‖ := by
      dsimp [y']
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), div_eq_inv_mul]
    rw [hscale, div_le_iff₀ hy_pos] at hunit
    exact hunit
  linarith

/-- Submatrix `U_B` picking columns of an orthonormal matrix `U` indexed by a subset `B`, via an
equivalence `e : Fin B.card ≃ B`. -/
@[expose] def colSubmatrix {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) {B : Finset (Fin p)}
    (e : Fin B.card ≃ B) : Matrix (Fin n) (Fin B.card) ℝ :=
  Matrix.of fun i a ↦ U i (e a).1

theorem colSubmatrix_norm_eq {n p : ℕ} {U : Matrix (Fin n) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) {B : Finset (Fin p)} (e : Fin B.card ≃ B)
    (x : EuclideanSpace ℝ (Fin B.card)) :
    ‖Matrix.toEuclideanLin (colSubmatrix U e) x‖ = ‖x‖ := by
  have horth : (colSubmatrix U e)ᵀ * colSubmatrix U e = 1 := by
    ext a b
    have hab := congrFun (congrFun hU (e a).1) (e b).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, colSubmatrix,
      Matrix.of_apply] at hab ⊢
    rw [hab]
    by_cases h : a = b
    · subst h; simp
    · have hne : (e a).1 ≠ (e b).1 := fun heq ↦ h (e.injective (Subtype.ext heq))
      simp [h, hne]
  have hsq : ‖Matrix.toEuclideanLin (colSubmatrix U e) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (colSubmatrix U e)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [← LinearMap.adjoint_inner_right, ← hadj]
    have hcomp : Matrix.toEuclideanLin (colSubmatrix U e)ᵀ
        (Matrix.toEuclideanLin (colSubmatrix U e) x) = x := by
      ext i
      have h1 : Matrix.toEuclideanLin (colSubmatrix U e)ᵀ
          (Matrix.toEuclideanLin (colSubmatrix U e) x) =
          Matrix.toEuclideanLin ((colSubmatrix U e)ᵀ * colSubmatrix U e) x := by
        ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [h1, horth]
      simp [Matrix.toEuclideanLin]
    rw [hcomp]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (colSubmatrix U e) x), norm_nonneg x]

/-- Dyadic-block deterministic operator-norm criterion for `Zᵀ (Sᵀ S - 1) Z`: given fixed-size
dyadic blocks `B_j` covering `Fin p` with `∑ 2^j τ_j^2 ≤ 3`, small-block pair bounds and
large-block norm bounds imply `spectralOpNorm (D * Uᵀ * (Sᵀ * S - 1) * U * D) ≤ η`. -/
theorem dyadic_block_opNorm_le {m n p J : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin p) ℝ) (hU : Uᵀ * U = 1)
    (σ : Fin p → ℝ) (hσ_nn : ∀ a, 0 ≤ σ a) (hσ_le1 : ∀ a, σ a ≤ 1)
    (B : Fin J → Finset (Fin p))
    (hB_disj : ∀ j l : Fin J, j ≠ l → Disjoint (B j) (B l))
    (hB_cover : ∀ a : Fin p, ∃ j : Fin J, a ∈ B j)
    (eB : ∀ j : Fin J, Fin (B j).card ≃ B j)
    (τ : Fin J → ℝ) (hτ_nn : ∀ j, 0 ≤ τ j) (hτ_ge : ∀ j, ∀ a ∈ B j, σ a ≤ τ j)
    (hτ_sum : ∑ j : Fin J, (2 : ℝ) ^ (j : ℕ) * τ j ^ 2 ≤ 3)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hSmall : ∀ j l : Fin J,
      (1 / 60 : ℝ) * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) ≤ 1 →
      (1 / 60 : ℝ) * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ)) ≤ 1 →
      spectralOpNorm ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) * colSubmatrix U (eB l)) ≤
        (1 / 60 : ℝ) * η * Real.sqrt ((2 : ℝ) ^ (max (j : ℕ) (l : ℕ))))
    (hLarge : ∀ l : Fin J,
      1 < (1 / 60 : ℝ) * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ)) →
      spectralOpNorm (S * colSubmatrix U (eB l)) ≤
        2 * ((1 / 60 : ℝ) * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ)))) :
    let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal σ
    spectralOpNorm (D * Uᵀ * (Sᵀ * S - 1) * U * D) ≤ η := by
  intro D
  let c₁ : ℝ := 1 / 60
  let Small : Finset (Fin J) :=
    Finset.univ.filter fun j : Fin J ↦ c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) ≤ 1
  let Large : Finset (Fin J) :=
    Finset.univ.filter fun j : Fin J ↦ 1 < c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ))
  have hSL_disj : Disjoint Small Large := by
    rw [Finset.disjoint_left]
    intro j hjS hjL
    linarith [(Finset.mem_filter.mp hjS).2, (Finset.mem_filter.mp hjL).2]
  have hSL_union : Small ∪ Large = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Small,
      Large]
    exact le_or_gt _ _
  -- Helper: project `x : EuclideanSpace ℝ (Fin p)` onto block `B j` via `eB j`.
  let projB : ∀ j : Fin J, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (B j).card) :=
    fun j x ↦ WithLp.toLp 2 fun b ↦ x (eB j b).1
  let diagB : ∀ j : Fin J, Matrix (Fin (B j).card) (Fin (B j).card) ℝ :=
    fun j ↦ Matrix.diagonal fun b ↦ σ (eB j b).1
  have hdiagB_norm : ∀ (j : Fin J) (w : EuclideanSpace ℝ (Fin (B j).card)),
      ‖Matrix.toEuclideanLin (diagB j) w‖ ≤ τ j * ‖w‖ := by
    intro j w
    have hsq : ‖Matrix.toEuclideanLin (diagB j) w‖ ^ 2 ≤ (τ j * ‖w‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, diagB, Matrix.mulVec_diagonal,
        Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hσ_nn _) (hτ_ge j _ (eB j b).2) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (diagB j) w),
      mul_nonneg (hτ_nn j) (norm_nonneg w)]
  have hproj_sum_sq : ∀ x : EuclideanSpace ℝ (Fin p),
      ∑ j : Fin J, ‖projB j x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin p)) := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hB_cover a
    rw [EuclideanSpace.norm_sq_eq, ← hunion,
      Finset.sum_biUnion (fun j _ l _ hne ↦ hB_disj j l hne)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun b _ ↦ (eB j b).1) (fun b _ ↦ (eB j b).2)
      (fun _ _ _ _ h ↦ (eB j).injective (Subtype.ext h))
      (fun a ha ↦ ⟨(eB j).symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩)
      fun b _ ↦ rfl
  -- Split `U * D * x = zS x + zL x`.
  let zB : ∀ j : Fin J, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) :=
    fun j x ↦ Matrix.toEuclideanLin (colSubmatrix U (eB j))
      (Matrix.toEuclideanLin (diagB j) (projB j x))
  let zS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ j ∈ Small, zB j x
  let zL : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ j ∈ Large, zB j x
  have hUD_split : ∀ x : EuclideanSpace ℝ (Fin p),
      Matrix.toEuclideanLin (U * D) x = zS x + zL x := by
    intro x
    have hsum_all : Matrix.toEuclideanLin (U * D) x = ∑ j : Fin J, zB j x := by
      ext i
      rw [show (∑ j : Fin J, zB j x) i = ∑ j : Fin J, (zB j x) i by simp]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, D,
        Matrix.mul_diagonal, zB, colSubmatrix, Matrix.of_apply, diagB, projB]
      have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin p)) := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact hB_cover a
      rw [← hunion, Finset.sum_biUnion (fun j _ l _ hne ↦ hB_disj j l hne)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      symm
      refine Finset.sum_bij (fun b _ ↦ (eB j b).1) (fun b _ ↦ (eB j b).2)
        (fun _ _ _ _ h ↦ (eB j).injective (Subtype.ext h))
        (fun a ha ↦ ⟨(eB j).symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩)
        fun b _ ↦ by
          simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
          ring
    rw [hsum_all]
    dsimp [zS, zL]
    rw [← Finset.sum_union hSL_disj, hSL_union]
  -- Bound `|⟪zS x, (Sᵀ S - 1) zS y⟫| ≤ 6 c₁ η ‖x‖ ‖y‖`.
  have hSS_bound : ∀ x y : EuclideanSpace ℝ (Fin p),
      |⟪zS x, Matrix.toEuclideanLin (Sᵀ * S - 1) (zS y)⟫| ≤ 6 * c₁ * η * ‖x‖ * ‖y‖ := by
    intro x y
    have hτ_sum0 : ∑ j : Fin J, τ j ^ 2 ≤ 3 := by
      refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hτ_sum
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg (τ j)]
    have hsum_eq : ⟪zS x, Matrix.toEuclideanLin (Sᵀ * S - 1) (zS y)⟫ =
        ∑ j ∈ Small, ∑ l ∈ Small,
          ⟪Matrix.toEuclideanLin (diagB j) (projB j x),
            Matrix.toEuclideanLin ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) * colSubmatrix U (eB l))
              (Matrix.toEuclideanLin (diagB l) (projB l y))⟫ := by
      simp only [zS, sum_inner, map_sum, inner_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [zB]
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (colSubmatrix U (eB j))
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
      rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin (colSubmatrix U (eB j))), ← hadj]
      congr 1
      ext a
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    rw [hsum_eq]
    have hterm : ∀ j ∈ Small, ∀ l ∈ Small,
        |⟪Matrix.toEuclideanLin (diagB j) (projB j x),
          Matrix.toEuclideanLin ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) * colSubmatrix U (eB l))
            (Matrix.toEuclideanLin (diagB l) (projB l y))⟫| ≤
        c₁ * η * (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) + Real.sqrt ((2 : ℝ) ^ (l : ℕ))) *
          τ j * τ l * ‖projB j x‖ * ‖projB l y‖ := by
      intro j hj l hl
      have hop := hSmall j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2
      have hmax : Real.sqrt ((2 : ℝ) ^ (max (j : ℕ) (l : ℕ))) ≤
          Real.sqrt ((2 : ℝ) ^ (j : ℕ)) + Real.sqrt ((2 : ℝ) ^ (l : ℕ)) := by
        rcases le_total (j : ℕ) (l : ℕ) with hjl | hlj
        · rw [max_eq_right hjl]; linarith [Real.sqrt_nonneg ((2 : ℝ) ^ (j : ℕ))]
        · rw [max_eq_left hlj]; linarith [Real.sqrt_nonneg ((2 : ℝ) ^ (l : ℕ))]
      calc |⟪Matrix.toEuclideanLin (diagB j) (projB j x),
              Matrix.toEuclideanLin ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) *
                colSubmatrix U (eB l))
                (Matrix.toEuclideanLin (diagB l) (projB l y))⟫|
          ≤ ‖Matrix.toEuclideanLin (diagB j) (projB j x)‖ *
              ‖Matrix.toEuclideanLin ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) *
                colSubmatrix U (eB l))
                (Matrix.toEuclideanLin (diagB l) (projB l y))‖ := abs_real_inner_le_norm _ _
        _ ≤ (τ j * ‖projB j x‖) *
              (spectralOpNorm ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) * colSubmatrix U (eB l)) *
                (τ l * ‖projB l y‖)) :=
            mul_le_mul (hdiagB_norm j _)
              ((norm_toEuclideanLin_le_spectralOpNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_left (hdiagB_norm l _) (spectralOpNorm_nonneg _)))
              (norm_nonneg _) (mul_nonneg (hτ_nn j) (norm_nonneg _))
        _ ≤ (τ j * ‖projB j x‖) *
              ((c₁ * η * (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) + Real.sqrt ((2 : ℝ) ^ (l : ℕ)))) *
                (τ l * ‖projB l y‖)) := by
            have h1 : spectralOpNorm ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) *
                colSubmatrix U (eB l)) ≤
                c₁ * η * (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) + Real.sqrt ((2 : ℝ) ^ (l : ℕ))) :=
              hop.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
            have hτj := hτ_nn j
            have hτl := hτ_nn l
            gcongr
        _ = c₁ * η * (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) + Real.sqrt ((2 : ℝ) ^ (l : ℕ))) *
              τ j * τ l * ‖projB j x‖ * ‖projB l y‖ := by ring
    have hcs1 : ∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ ≤
        Real.sqrt 3 * ‖x‖ := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin J))
        (fun j ↦ Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j) (fun j ↦ ‖projB j x‖)
      have h1 : ∑ j : Fin J, (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j) ^ 2 ≤ 3 := by
        simpa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) ^ (_ : ℕ))] using hτ_sum
      calc ∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖
          ≤ Real.sqrt (∑ j : Fin J, (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j) ^ 2) *
              Real.sqrt (∑ j : Fin J, ‖projB j x‖ ^ 2) := hcs
        _ ≤ Real.sqrt 3 * Real.sqrt (‖x‖ ^ 2) := by
            rw [hproj_sum_sq x]; gcongr
        _ = Real.sqrt 3 * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
    have hcs2 : ∀ w : EuclideanSpace ℝ (Fin p),
        ∑ j : Fin J, τ j * ‖projB j w‖ ≤ Real.sqrt 3 * ‖w‖ := by
      intro w
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin J))
        (fun j ↦ τ j) (fun j ↦ ‖projB j w‖)
      calc ∑ j : Fin J, τ j * ‖projB j w‖
          ≤ Real.sqrt (∑ j : Fin J, τ j ^ 2) * Real.sqrt (∑ j : Fin J, ‖projB j w‖ ^ 2) := hcs
        _ ≤ Real.sqrt 3 * Real.sqrt (‖w‖ ^ 2) := by rw [hproj_sum_sq w]; gcongr
        _ = Real.sqrt 3 * ‖w‖ := by rw [Real.sqrt_sq (norm_nonneg w)]
    have hcs1_y : ∑ l : Fin J, Real.sqrt ((2 : ℝ) ^ (l : ℕ)) * τ l * ‖projB l y‖ ≤
        Real.sqrt 3 * ‖y‖ := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin J))
        (fun l ↦ Real.sqrt ((2 : ℝ) ^ (l : ℕ)) * τ l) (fun l ↦ ‖projB l y‖)
      have h1 : ∑ l : Fin J, (Real.sqrt ((2 : ℝ) ^ (l : ℕ)) * τ l) ^ 2 ≤ 3 := by
        simpa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) ^ (_ : ℕ))] using hτ_sum
      calc ∑ l : Fin J, Real.sqrt ((2 : ℝ) ^ (l : ℕ)) * τ l * ‖projB l y‖
          ≤ Real.sqrt (∑ l : Fin J, (Real.sqrt ((2 : ℝ) ^ (l : ℕ)) * τ l) ^ 2) *
              Real.sqrt (∑ l : Fin J, ‖projB l y‖ ^ 2) := hcs
        _ ≤ Real.sqrt 3 * Real.sqrt (‖y‖ ^ 2) := by rw [hproj_sum_sq y]; gcongr
        _ = Real.sqrt 3 * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg y)]
    calc |∑ j ∈ Small, ∑ l ∈ Small,
            ⟪Matrix.toEuclideanLin (diagB j) (projB j x),
              Matrix.toEuclideanLin ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) *
                colSubmatrix U (eB l))
                (Matrix.toEuclideanLin (diagB l) (projB l y))⟫|
        ≤ ∑ j ∈ Small, ∑ l ∈ Small,
            |⟪Matrix.toEuclideanLin (diagB j) (projB j x),
              Matrix.toEuclideanLin ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) *
                colSubmatrix U (eB l))
                (Matrix.toEuclideanLin (diagB l) (projB l y))⟫| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j ∈ Small, ∑ l ∈ Small,
            c₁ * η * (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) + Real.sqrt ((2 : ℝ) ^ (l : ℕ))) *
              τ j * τ l * ‖projB j x‖ * ‖projB l y‖ :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun l hl ↦ hterm j hj l hl
      _ ≤ ∑ j : Fin J, ∑ l : Fin J,
            c₁ * η * (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) + Real.sqrt ((2 : ℝ) ^ (l : ℕ))) *
              τ j * τ l * ‖projB j x‖ * ‖projB l y‖ := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Small) fun j _ _ ↦
            Finset.sum_nonneg fun l _ ↦ by
              have := hτ_nn j; have := hτ_nn l; positivity).trans
            (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ Small) fun l _ _ ↦ by
                have := hτ_nn j; have := hτ_nn l; positivity)
      _ = c₁ * η *
            ((∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖) *
              (∑ l : Fin J, τ l * ‖projB l y‖) +
            (∑ j : Fin J, τ j * ‖projB j x‖) *
              (∑ l : Fin J, Real.sqrt ((2 : ℝ) ^ (l : ℕ)) * τ l * ‖projB l y‖)) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ c₁ * η * ((Real.sqrt 3 * ‖x‖) * (Real.sqrt 3 * ‖y‖) +
            (Real.sqrt 3 * ‖x‖) * (Real.sqrt 3 * ‖y‖)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul hcs1 (hcs2 y)
              (Finset.sum_nonneg fun l _ ↦ by have := hτ_nn l; positivity) (by positivity)
          · exact mul_le_mul (hcs2 x) hcs1_y
              (Finset.sum_nonneg fun l _ ↦ by have := hτ_nn l; positivity) (by positivity)
      _ = 6 * c₁ * η * ‖x‖ * ‖y‖ := by
          have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          calc c₁ * η * (Real.sqrt 3 * ‖x‖ * (Real.sqrt 3 * ‖y‖) +
                Real.sqrt 3 * ‖x‖ * (Real.sqrt 3 * ‖y‖))
              = 2 * c₁ * η * (Real.sqrt 3 * Real.sqrt 3) * ‖x‖ * ‖y‖ := by ring
            _ = 6 * c₁ * η * ‖x‖ * ‖y‖ := by rw [h3]; ring
  -- Bound `‖zS x‖ ≤ ‖x‖`, `‖S zS x‖ ≤ 2 ‖x‖`, `‖zL x‖ ≤ 2 c₁ η ‖x‖`, `‖S zL x‖ ≤ 4 c₁ η ‖x‖`.
  have hz_orth : ∀ j l : Fin J, j ≠ l → ∀ x y : EuclideanSpace ℝ (Fin p),
      ⟪zB j x, zB l y⟫ = 0 := by
    intro j l hjl x y
    dsimp [zB]
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (colSubmatrix U (eB j))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [← LinearMap.adjoint_inner_right, ← hadj]
    have hprod0 : (colSubmatrix U (eB j))ᵀ * colSubmatrix U (eB l) = 0 := by
      ext a b
      have hne : (eB j a).1 ≠ (eB l b).1 := fun heq ↦
        Finset.disjoint_left.mp (hB_disj j l hjl) (eB j a).2 (heq ▸ (eB l b).2)
      have h1 := congrFun (congrFun hU (eB j a).1) (eB l b).1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, colSubmatrix, Matrix.one_apply, hne] using h1
    have hcomp : Matrix.toEuclideanLin (colSubmatrix U (eB j))ᵀ
        (Matrix.toEuclideanLin (colSubmatrix U (eB l))
          (Matrix.toEuclideanLin (diagB l) (projB l y))) = 0 := by
      have h1 : Matrix.toEuclideanLin (colSubmatrix U (eB j))ᵀ
          (Matrix.toEuclideanLin (colSubmatrix U (eB l))
            (Matrix.toEuclideanLin (diagB l) (projB l y))) =
          Matrix.toEuclideanLin ((colSubmatrix U (eB j))ᵀ * colSubmatrix U (eB l))
            (Matrix.toEuclideanLin (diagB l) (projB l y)) := by
        ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [h1, hprod0, map_zero, LinearMap.zero_apply]
    rw [hcomp, inner_zero_right]
  have hcs_sqrt2 : ∀ w : EuclideanSpace ℝ (Fin p),
      ∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j w‖ ≤ Real.sqrt 3 * ‖w‖ := by
    intro w
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin J))
      (fun j ↦ Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j) (fun j ↦ ‖projB j w‖)
    have h1 : ∑ j : Fin J, (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j) ^ 2 ≤ 3 := by
      simpa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) ^ (_ : ℕ))] using hτ_sum
    calc ∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j w‖
        ≤ Real.sqrt (∑ j : Fin J, (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j) ^ 2) *
            Real.sqrt (∑ j : Fin J, ‖projB j w‖ ^ 2) := hcs
      _ ≤ Real.sqrt 3 * Real.sqrt (‖w‖ ^ 2) := by rw [hproj_sum_sq w]; gcongr
      _ = Real.sqrt 3 * ‖w‖ := by rw [Real.sqrt_sq (norm_nonneg w)]
  have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hzS_norm : ∀ x : EuclideanSpace ℝ (Fin p), ‖zS x‖ ≤ ‖x‖ := by
    intro x
    have hsq : ‖zS x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [zS, sum_inner, inner_sum]
      have hdiag : ∑ j ∈ Small, ∑ l ∈ Small, ⟪zB j x, zB l x⟫ =
          ∑ j ∈ Small, ‖zB j x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_eq_single j]
        · exact real_inner_self_eq_norm_sq (zB j x)
        · intro l _ hne; exact hz_orth j l hne.symm x x
        · intro h; exact absurd hj h
      rw [Finset.sum_comm, hdiag]
      calc ∑ j ∈ Small, ‖zB j x‖ ^ 2
          ≤ ∑ j ∈ Small, ‖projB j x‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            dsimp [zB]
            rw [colSubmatrix_norm_eq hU, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun b _ ↦ ?_
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, diagB, Matrix.mulVec_diagonal,
              Real.norm_eq_abs, sq_abs, mul_pow]
            have hσ2 : σ (eB j b).1 ^ 2 ≤ 1 := by
              have h1 := hσ_nn (eB j b).1
              have h2 := hσ_le1 (eB j b).1
              nlinarith
            nlinarith [sq_nonneg (projB j x b)]
        _ ≤ ∑ j : Fin J, ‖projB j x‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Small) fun _ _ _ ↦ sq_nonneg _
        _ = ‖x‖ ^ 2 := hproj_sum_sq x
    nlinarith [norm_nonneg (zS x), norm_nonneg x]
  have hinner_STS : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, Matrix.toEuclideanLin (Sᵀ * S - 1) v⟫ =
        ⟪Matrix.toEuclideanLin S u, Matrix.toEuclideanLin S v⟫ - ⟪u, v⟫ := by
    intro u v
    have hsplit : Matrix.toEuclideanLin (Sᵀ * S - 1) v =
        Matrix.toEuclideanLin (Sᵀ * S) v - v := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hsplit, inner_sub_right]
    congr 1
    have hcomp : Matrix.toEuclideanLin (Sᵀ * S) v =
        Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [hcomp, hadj, LinearMap.adjoint_inner_right]
  have hSzS_norm : ∀ x : EuclideanSpace ℝ (Fin p),
      ‖Matrix.toEuclideanLin S (zS x)‖ ≤ 2 * ‖x‖ := by
    intro x
    have hsq : ‖Matrix.toEuclideanLin S (zS x)‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      have hid := hinner_STS (zS x) (zS x)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hid
      have hbd := hSS_bound x x
      have h1 : ‖Matrix.toEuclideanLin S (zS x)‖ ^ 2 ≤ ‖zS x‖ ^ 2 + 6 * c₁ * η * ‖x‖ * ‖x‖ := by
        linarith [(abs_le.mp hbd).2]
      have h2 : ‖zS x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hzS_norm x, norm_nonneg (zS x), norm_nonneg x]
      have h3 : 6 * c₁ * η ≤ 1 := by dsimp [c₁]; linarith
      nlinarith [sq_nonneg ‖x‖]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin S (zS x)), norm_nonneg x]
  have hzL_norm : ∀ x : EuclideanSpace ℝ (Fin p), ‖zL x‖ ≤ 2 * c₁ * η * ‖x‖ := by
    intro x
    calc ‖zL x‖
        ≤ ∑ j ∈ Large, ‖zB j x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Large, c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          dsimp [zB]
          rw [colSubmatrix_norm_eq hU]
          have h1 := hdiagB_norm j (projB j x)
          have hgt : 1 < c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := (Finset.mem_filter.mp hj).2
          calc ‖Matrix.toEuclideanLin (diagB j) (projB j x)‖
              ≤ τ j * ‖projB j x‖ := h1
            _ = 1 * (τ j * ‖projB j x‖) := (one_mul _).symm
            _ ≤ (c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ))) * (τ j * ‖projB j x‖) :=
                mul_le_mul_of_nonneg_right hgt.le (mul_nonneg (hτ_nn j) (norm_nonneg _))
            _ = c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ := by ring
      _ ≤ ∑ j : Fin J, c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Large)
            fun j _ _ ↦ by have := hτ_nn j; positivity
      _ = c₁ * η * ∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ c₁ * η * (Real.sqrt 3 * ‖x‖) := mul_le_mul_of_nonneg_left (hcs_sqrt2 x) (by positivity)
      _ ≤ 2 * c₁ * η * ‖x‖ := by
          have : 0 ≤ c₁ * η * ‖x‖ := by positivity
          nlinarith [hsqrt3_le2]
  have hSzL_norm : ∀ x : EuclideanSpace ℝ (Fin p),
      ‖Matrix.toEuclideanLin S (zL x)‖ ≤ 4 * c₁ * η * ‖x‖ := by
    intro x
    rw [show Matrix.toEuclideanLin S (zL x) = ∑ j ∈ Large, Matrix.toEuclideanLin S (zB j x) by
      simp only [zL, map_sum]]
    calc ‖∑ j ∈ Large, Matrix.toEuclideanLin S (zB j x)‖
        ≤ ∑ j ∈ Large, ‖Matrix.toEuclideanLin S (zB j x)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Large, 2 * c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hgt : 1 < c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := (Finset.mem_filter.mp hj).2
          have hcomp : Matrix.toEuclideanLin S (zB j x) =
              Matrix.toEuclideanLin (S * colSubmatrix U (eB j))
                (Matrix.toEuclideanLin (diagB j) (projB j x)) := by
            ext i; simp [zB, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
          rw [hcomp]
          calc ‖Matrix.toEuclideanLin (S * colSubmatrix U (eB j))
                  (Matrix.toEuclideanLin (diagB j) (projB j x))‖
              ≤ spectralOpNorm (S * colSubmatrix U (eB j)) *
                  ‖Matrix.toEuclideanLin (diagB j) (projB j x)‖ :=
                norm_toEuclideanLin_le_spectralOpNorm_mul _ _
            _ ≤ (2 * (c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)))) * (τ j * ‖projB j x‖) :=
                mul_le_mul (hLarge j hgt) (hdiagB_norm j _) (norm_nonneg _) (by positivity)
            _ = 2 * c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ := by ring
      _ ≤ ∑ j : Fin J, 2 * c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Large)
            fun j _ _ ↦ by have := hτ_nn j; positivity
      _ = 2 * c₁ * η * ∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * τ j * ‖projB j x‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 2 * c₁ * η * (Real.sqrt 3 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hcs_sqrt2 x) (by positivity)
      _ ≤ 4 * c₁ * η * ‖x‖ := by
          have : 0 ≤ c₁ * η * ‖x‖ := by positivity
          nlinarith [hsqrt3_le2]
  -- Combine all four quadrants for any `x, y : EuclideanSpace ℝ (Fin p)`.
  have hbilin : ∀ x y : EuclideanSpace ℝ (Fin p),
      |⟪x, Matrix.toEuclideanLin (D * Uᵀ * (Sᵀ * S - 1) * U * D) y⟫| ≤ η * ‖x‖ * ‖y‖ := by
    intro x y
    have hrew : ⟪x, Matrix.toEuclideanLin (D * Uᵀ * (Sᵀ * S - 1) * U * D) y⟫ =
        ⟪zS x, Matrix.toEuclideanLin (Sᵀ * S - 1) (zS y)⟫ +
        ⟪Matrix.toEuclideanLin S (zS x), Matrix.toEuclideanLin S (zL y)⟫ - ⟪zS x, zL y⟫ +
        ⟪Matrix.toEuclideanLin S (zL x), Matrix.toEuclideanLin S (zS y)⟫ - ⟪zL x, zS y⟫ +
        ⟪Matrix.toEuclideanLin S (zL x), Matrix.toEuclideanLin S (zL y)⟫ - ⟪zL x, zL y⟫ := by
      have hadj : ⟪x, Matrix.toEuclideanLin (D * Uᵀ * (Sᵀ * S - 1) * U * D) y⟫ =
          ⟪Matrix.toEuclideanLin (U * D) x,
            Matrix.toEuclideanLin (Sᵀ * S - 1) (Matrix.toEuclideanLin (U * D) y)⟫ := by
        have hmat : D * Uᵀ * (Sᵀ * S - 1) * U * D = (U * D)ᵀ * (Sᵀ * S - 1) * (U * D) := by
          dsimp only [D]
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
        rw [hmat]
        have hcomp : Matrix.toEuclideanLin ((U * D)ᵀ * (Sᵀ * S - 1) * (U * D)) y =
            Matrix.toEuclideanLin (U * D)ᵀ
              (Matrix.toEuclideanLin (Sᵀ * S - 1) (Matrix.toEuclideanLin (U * D) y)) := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
        have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (U * D)
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at ha
        rw [hcomp, ha, LinearMap.adjoint_inner_right]
      rw [hadj, hUD_split x, hUD_split y, map_add, inner_add_left, inner_add_right, inner_add_right,
        hinner_STS (zS x) (zL y), hinner_STS (zL x) (zS y), hinner_STS (zL x) (zL y)]
      ring
    rw [hrew]
    have hc1η_le1 : c₁ * η ≤ 1 := by dsimp [c₁]; linarith
    have ht1 : |⟪zS x, Matrix.toEuclideanLin (Sᵀ * S - 1) (zS y)⟫| ≤
        6 * c₁ * η * ‖x‖ * ‖y‖ := hSS_bound x y
    have ht2 : |⟪Matrix.toEuclideanLin S (zS x), Matrix.toEuclideanLin S (zL y)⟫| ≤
        8 * c₁ * η * ‖x‖ * ‖y‖ := by
      calc |⟪Matrix.toEuclideanLin S (zS x), Matrix.toEuclideanLin S (zL y)⟫|
          ≤ ‖Matrix.toEuclideanLin S (zS x)‖ * ‖Matrix.toEuclideanLin S (zL y)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (2 * ‖x‖) * (4 * c₁ * η * ‖y‖) :=
            mul_le_mul (hSzS_norm x) (hSzL_norm y) (norm_nonneg _) (by positivity)
        _ = 8 * c₁ * η * ‖x‖ * ‖y‖ := by ring
    have ht3 : |⟪zS x, zL y⟫| ≤ 2 * c₁ * η * ‖x‖ * ‖y‖ := by
      calc |⟪zS x, zL y⟫| ≤ ‖zS x‖ * ‖zL y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (2 * c₁ * η * ‖y‖) :=
            mul_le_mul (hzS_norm x) (hzL_norm y) (norm_nonneg _) (norm_nonneg x)
        _ = 2 * c₁ * η * ‖x‖ * ‖y‖ := by ring
    have ht4 : |⟪Matrix.toEuclideanLin S (zL x), Matrix.toEuclideanLin S (zS y)⟫| ≤
        8 * c₁ * η * ‖x‖ * ‖y‖ := by
      calc |⟪Matrix.toEuclideanLin S (zL x), Matrix.toEuclideanLin S (zS y)⟫|
          ≤ ‖Matrix.toEuclideanLin S (zL x)‖ * ‖Matrix.toEuclideanLin S (zS y)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (4 * c₁ * η * ‖x‖) * (2 * ‖y‖) :=
            mul_le_mul (hSzL_norm x) (hSzS_norm y) (norm_nonneg _) (by positivity)
        _ = 8 * c₁ * η * ‖x‖ * ‖y‖ := by ring
    have ht5 : |⟪zL x, zS y⟫| ≤ 2 * c₁ * η * ‖x‖ * ‖y‖ := by
      calc |⟪zL x, zS y⟫| ≤ ‖zL x‖ * ‖zS y‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * c₁ * η * ‖x‖) * ‖y‖ :=
            mul_le_mul (hzL_norm x) (hzS_norm y) (norm_nonneg _) (by positivity)
        _ = 2 * c₁ * η * ‖x‖ * ‖y‖ := by ring
    have ht6 : |⟪Matrix.toEuclideanLin S (zL x), Matrix.toEuclideanLin S (zL y)⟫| ≤
        16 * c₁ * η * ‖x‖ * ‖y‖ := by
      calc |⟪Matrix.toEuclideanLin S (zL x), Matrix.toEuclideanLin S (zL y)⟫|
          ≤ ‖Matrix.toEuclideanLin S (zL x)‖ * ‖Matrix.toEuclideanLin S (zL y)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (4 * c₁ * η * ‖x‖) * (4 * c₁ * η * ‖y‖) :=
            mul_le_mul (hSzL_norm x) (hSzL_norm y) (norm_nonneg _) (by positivity)
        _ = 16 * (c₁ * η) * (c₁ * η) * ‖x‖ * ‖y‖ := by ring
        _ ≤ 16 * (c₁ * η) * 1 * ‖x‖ * ‖y‖ := by gcongr
        _ = 16 * c₁ * η * ‖x‖ * ‖y‖ := by ring
    have ht7 : |⟪zL x, zL y⟫| ≤ 4 * c₁ * η * ‖x‖ * ‖y‖ := by
      calc |⟪zL x, zL y⟫| ≤ ‖zL x‖ * ‖zL y‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * c₁ * η * ‖x‖) * (2 * c₁ * η * ‖y‖) :=
            mul_le_mul (hzL_norm x) (hzL_norm y) (norm_nonneg _) (by positivity)
        _ = 4 * (c₁ * η) * (c₁ * η) * ‖x‖ * ‖y‖ := by ring
        _ ≤ 4 * (c₁ * η) * 1 * ‖x‖ * ‖y‖ := by gcongr
        _ = 4 * c₁ * η * ‖x‖ * ‖y‖ := by ring
    have h46 : 46 * c₁ * η ≤ η := by dsimp [c₁]; linarith
    have habs : ∀ a b c d e f g : ℝ,
        |a + b - c + d - e + f - g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g ↦
      by linarith [abs_sub (a + b - c + d - e + f) g, abs_add_le (a + b - c + d - e) f,
        abs_sub (a + b - c + d) e, abs_add_le (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
    have hxy : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    refine (habs _ _ _ _ _ _ _).trans ?_
    nlinarith
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ hη0.le fun y ↦ ?_
  change ‖Matrix.toEuclideanLin (D * Uᵀ * (Sᵀ * S - 1) * U * D) y‖ ≤ η * ‖y‖
  set w := Matrix.toEuclideanLin (D * Uᵀ * (Sᵀ * S - 1) * U * D) y
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact mul_nonneg hη0.le (norm_nonneg y)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := hbilin w y
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w‖)] at h1
  nlinarith


end Papers.arxiv_2408_08494
