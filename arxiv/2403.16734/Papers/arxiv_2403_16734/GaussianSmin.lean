module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16734.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Random Matrix Conditioning and Least Singular Value Tails (`arXiv:2403.16734v1`)

Bridges the `gaussSeqMeasure` column blocks `S_k = [s_k, ..., s_{k+n-1}]` to the canonical
`TauCeti.Probability.stdGaussianMatrix n n` law, proves the sharp `O(√n / δ)` inverse norm and
`2 √n + √(2 log(2 / δ))` spectral norm upper-tail bounds via Wishart smallest-eigenvalue tails and
Gaussian Lipschitz concentration, disproves the literal `ε √n` scaling of `Appendix Lemma A.1`
(`\label{lem:gauss_inv}`, `main.tex:1304`), and supplies the sharp `ε / √n` Gaussian repair.

## Main declarations

* `Papers.«arxiv-2403.16734».gaussBlockMatrix`: `n × n` column-block matrix
  `S_k = [s_k, ..., s_{k+n-1}]`.
* `Papers.«arxiv-2403.16734».measurePreserving_gaussBlockMatrix`: pushes `gaussSeqMeasure n` to
  `TauCeti.Probability.stdGaussianMatrix n n`.
* `Papers.«arxiv-2403.16734».stdGaussianMatrix_minSingularValue_le_tail`: sharp Gaussian repair
  `ℙ(s_n(S) ≤ ε / √n) ≤ e ε` replacing `Appendix Lemma A.1`.
* `Papers.«arxiv-2403.16734».stdGaussianMatrix_inv_opNorm_tail`:
  `ℙ(¬ IsUnit S ∨ 2 e √n / δ < ‖S⁻¹‖₂) ≤ δ / 2`.
* `Papers.«arxiv-2403.16734».stdGaussianMatrix_opNorm_high_prob_bad`:
  `ℙ(2 √n + √(2 log(2 / δ)) < ‖S‖₂) ≤ δ / 2`.
* `Papers.«arxiv-2403.16734».gaussBlockMatrix_inv_and_opNorm_high_prob`: combined high-probability
  event (`≥ 1 - δ`) for `S_k` on `gaussSeqMeasure n`.
* `Papers.«arxiv-2403.16734».gauss_inv_sqrt_n_counterexample`: refutation of the literal
  `ε √n` scaling in `Appendix Lemma A.1` (`\label{lem:gauss_inv}`, `main.tex:1304`).

## Source correspondence

* `main.tex`:
  * `main.tex:1076`, `main.tex:1098`: `gaussBlockMatrix`,
    `gaussBlockMatrix_inv_and_opNorm_high_prob`.
  * `Appendix Lemma A.1` (`\label{lem:gauss_inv}`, `main.tex:1304`):
    `gauss_inv_sqrt_n_counterexample`, `stdGaussianMatrix_minSingularValue_le_tail`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16734

section GaussianBlockLaw

variable {n : ℕ}

/-- The `n × n` matrix `S_k = [s_k, ..., s_{k+n-1}]` whose `j`-th column is `ω (k + j)`. -/
def gaussBlockMatrix (k : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (ω (k + j.1)).ofLp i

/-- Unfolding lemma for `gaussBlockMatrix`. -/
theorem gaussBlockMatrix_def (k : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) :
    gaussBlockMatrix k ω = Matrix.of fun i j ↦ (ω (k + j.1)).ofLp i := by
  unfold gaussBlockMatrix; rfl

/-- The `j`-th column of `gaussBlockMatrix k ω` equals `ω (k + j)`. -/
theorem gaussBlockMatrix_mulVec_single (k : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gaussBlockMatrix k ω *ᵥ Pi.single j 1 = (ω (k + j.1)).ofLp := by
  ext i
  rw [gaussBlockMatrix_def, Matrix.mulVec_single]
  simp

/-- `gaussBlockMatrix k` is measurable. -/
theorem measurable_gaussBlockMatrix (k : ℕ) :
    Measurable (gaussBlockMatrix (n := n) k) := by
  rw [show (gaussBlockMatrix (n := n) k) = fun ω ↦ Matrix.of fun i j ↦ (ω (k + j.1)).ofLp i from
    funext fun ω ↦ gaussBlockMatrix_def k ω]
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact (measurable_pi_apply i).comp
    ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp (measurable_pi_apply (k + j.1)))

/-- Pushing `gaussSeqMeasure n` forward under `gaussBlockMatrix k` yields
`TauCeti.Probability.stdGaussianMatrix n n`. -/
theorem measurePreserving_gaussBlockMatrix (k : ℕ) :
    MeasurePreserving (gaussBlockMatrix (n := n) k) (gaussSeqMeasure n)
      (TauCeti.Probability.stdGaussianMatrix n n) := by
  refine ⟨measurable_gaussBlockMatrix k, ?_⟩
  let φ : Fin n → ℕ := fun j ↦ k + j.1
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Fin.ext (by dsimp only [φ] at h; omega)
  have hpi : iIndepFun (fun (m : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) ↦ ω m)
      (gaussSeqMeasure n) := by
    rw [gaussSeqMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hpi_sub : iIndepFun (fun (j : Fin n) (ω : ℕ → EuclideanSpace ℝ (Fin n)) ↦ ω (φ j))
      (gaussSeqMeasure n) := hpi.precomp hφ_inj
  have hblock_map : (gaussSeqMeasure n).map (fun ω (j : Fin n) ↦ ω (φ j)) =
      Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (measurable_pi_apply (φ j)).aemeasurable)).mp
      hpi_sub]
    congr 1; funext j; rw [gaussSeqMeasure_def, Measure.infinitePi_map_eval]
  have hof_map : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 _)
      (WithLp.measurable_toLp 2 _)]
    have hid : (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) ∘ WithLp.toLp 2 = id := rfl
    rw [hid, Measure.map_id]
  have hmp1 := measurePreserving_pi
    (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))
    (fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (fun _ ↦ ⟨WithLp.measurable_ofLp 2 _, hof_map⟩)
  have hunc_meas : Measurable (fun f : Fin n → Fin n → ℝ ↦
      fun p : Fin n × Fin n ↦ f p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hpi_eq : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun f : Fin n → Fin n → ℝ ↦ fun p : Fin n × Fin n ↦ f p.1 p.2) =
      Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hunc_meas (MeasurableSet.univ_pi hs)]
    have hpre : (fun f : Fin n → Fin n → ℝ ↦ fun p : Fin n × Fin n ↦ f p.1 p.2) ⁻¹'
        Set.univ.pi s =
        Set.univ.pi fun j : Fin n ↦ Set.univ.pi fun i : Fin n ↦ s (j, i) := by
      ext f; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
  have hof_mat : (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
      (fun x : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) =
      TauCeti.Probability.stdGaussianMatrix n n :=
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n n).map_eq
  have htr_meas : Measurable (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Matrix.measurable_apply (i := j) (j := i)
  have hmat_comp : (gaussBlockMatrix (n := n) k) =
      Matrix.transpose ∘ (fun x : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) ∘
        (fun f : Fin n → Fin n → ℝ ↦ fun p : Fin n × Fin n ↦ f p.1 p.2) ∘
        (fun v (j : Fin n) ↦ (v j).ofLp) ∘
        (fun ω (j : Fin n) ↦ ω (φ j)) := by
    funext ω; ext i j; simp [gaussBlockMatrix_def, φ]
  have hmeas_v : Measurable (fun (ω : ℕ → EuclideanSpace ℝ (Fin n)) (j : Fin n) ↦ ω (φ j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (φ j)
  have hmeas_mat : Measurable (fun x : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  rw [hmat_comp, ← Measure.map_map htr_meas (hmeas_mat.comp (hunc_meas.comp
      (hmp1.measurable.comp hmeas_v))),
    ← Measure.map_map hmeas_mat (hunc_meas.comp (hmp1.measurable.comp hmeas_v)),
    ← Measure.map_map hunc_meas (hmp1.measurable.comp hmeas_v),
    ← Measure.map_map hmp1.measurable hmeas_v,
    hblock_map, hmp1.map_eq, hpi_eq, hof_mat,
    TauCeti.Probability.map_transpose_stdGaussianMatrix]

end GaussianBlockLaw

section SpectralTails

variable {n : ℕ}

/-- Whenever `S * Sᵀ` is positive definite (`n ≥ 1`), `S` is invertible and
`opNorm S⁻¹ = (S.minSingularValue)⁻¹ = (√(wishartMinEigenvalue (gramSym S)))⁻¹`. -/
theorem posDef_gramSym_of_opNorm_inv_minSingularValue [Nonempty (Fin n)]
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : (S * Sᵀ).PosDef) :
    IsUnit S ∧
      opNorm S⁻¹ = (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
        (TauCeti.Probability.gramSym S)))⁻¹ ∧
      S.minSingularValue = Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
        (TauCeti.Probability.gramSym S)) ∧
      opNorm S⁻¹ = (S.minSingularValue)⁻¹ ∧
      0 < S.minSingularValue := by
  have hn_pos : 1 ≤ n := by
    have h := Fin.pos (Classical.arbitrary (Fin n)); omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
  have hpinv := TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hS
  have hS_inv : S⁻¹ = S.pinv := Matrix.inv_eq_right_inv hpinv.2.2.1
  have hdet : S.det * S⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hS_inv, hpinv.2.2.1, Matrix.det_one]
  have hS_unit : IsUnit S := by
    refine (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
    rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  let W := TauCeti.Probability.gramSym S
  have hW : (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef := by
    rw [TauCeti.Probability.coe_gramSym]; exact hS
  have hW_pos : 0 < TauCeti.Probability.wishartMinEigenvalue W :=
    TauCeti.Probability.wishartMinEigenvalue_pos hW
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    CFC.sqrt (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)⁻¹
  have hC_herm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hCC : Cᴴ * C = (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)⁻¹ := by
    rw [hC_herm.eq]
    exact CFC.sqrt_mul_sqrt_self (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)⁻¹
      (Matrix.nonneg_iff_posSemidef.mpr hW.inv.posSemidef)
  have hSS : S⁻¹ᴴ * S⁻¹ = (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, hS_inv, hpinv.2.2.2,
      TauCeti.Probability.coe_gramSym]
  have hnorm_eq : opNorm S⁻¹ = ‖C.toEuclideanLin.toContinuousLinearMap‖ := by
    open scoped Matrix.Norms.L2Operator in
    have h1 : ‖S⁻¹ᴴ * S⁻¹‖ = ‖S⁻¹‖ * ‖S⁻¹‖ := Matrix.l2_opNorm_conjTranspose_mul_self S⁻¹
    open scoped Matrix.Norms.L2Operator in
    have h2 : ‖Cᴴ * C‖ = ‖C‖ * ‖C‖ := Matrix.l2_opNorm_conjTranspose_mul_self C
    open scoped Matrix.Norms.L2Operator in
    have h3 : ‖S⁻¹‖ = ‖C‖ := by
      have hn1 : 0 ≤ ‖S⁻¹‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖C‖ := norm_nonneg _
      have hsq : ‖S⁻¹‖ * ‖S⁻¹‖ = ‖C‖ * ‖C‖ := by rw [← h1, ← h2, hSS, hCC]
      nlinarith
    open scoped Matrix.Norms.L2Operator in
    rw [opNorm_def, Matrix.l2_opNorm_toEuclideanCLM, h3, Matrix.l2_opNorm_def]
    rfl
  have hcfc_eq : ‖C.toEuclideanLin.toContinuousLinearMap‖ =
      (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue W))⁻¹ :=
    TauCeti.Probability.l2_opNorm_cfcSqrt_inv_eq hn_pos hW
  have hop_eq : opNorm S⁻¹ = (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue W))⁻¹ :=
    hnorm_eq.trans hcfc_eq
  have hsmin_pos : 0 < S.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    exact Matrix.singularValues_pred_pos_of_isUnit hS_unit
  have hinv_smin : opNorm S⁻¹ = (S.minSingularValue)⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    rw [opNorm_def, Matrix.l2_opNorm_toEuclideanCLM,
      Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hS_unit,
      Matrix.minSingularValue_def, Fintype.card_fin]
  have hsmin_eq : S.minSingularValue =
      Real.sqrt (TauCeti.Probability.wishartMinEigenvalue W) :=
    inv_inj.mp (hinv_smin.symm.trans hop_eq)
  exact ⟨hS_unit, hop_eq, hsmin_eq, hinv_smin, hsmin_pos⟩

/-- For `n ≥ 1` and `u > 0`, `ℙ(s_n(S) < u / √n) ≤ e u` for `S ~ stdGaussianMatrix n n`. -/
theorem stdGaussianMatrix_minSingularValue_lt_tail [Nonempty (Fin n)] {u : ℝ} (hu : 0 < u) :
    (TauCeti.Probability.stdGaussianMatrix n n).real
        {S : Matrix (Fin n) (Fin n) ℝ | S.minSingularValue < u / Real.sqrt n} ≤
      Real.exp 1 * u := by
  have hn_pos : 1 ≤ n := by
    have h := Fin.pos (Classical.arbitrary (Fin n)); omega
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
  set μ := TauCeti.Probability.stdGaussianMatrix n n
  set ε : ℝ := (u / Real.sqrt n) ^ 2
  have hε : 0 < ε := sq_pos_of_pos (div_pos hu hsqrt_pos)
  let E : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {S | (S * Sᵀ).PosDef ∧ TauCeti.Probability.wishartMinEigenvalue
      (TauCeti.Probability.gramSym S) < ε}
  have hae : ({S : Matrix (Fin n) (Fin n) ℝ | S.minSingularValue < u / Real.sqrt n} : Set _) =ᵐ[μ]
      E := by
    refine (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (le_refl n)).mono ?_
    intro S hS
    simp only [Set.mem_ofPred_eq, E]
    have hspec := posDef_gramSym_of_opNorm_inv_minSingularValue hS
    refine ⟨fun hlt ↦ ⟨hS, ?_⟩, fun h ↦ ?_⟩
    · have hsq : Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
          (TauCeti.Probability.gramSym S)) < u / Real.sqrt n := by
        rwa [← hspec.2.2.1]
      exact (Real.sqrt_lt' (div_pos hu hsqrt_pos)).mp hsq
    · rw [hspec.2.2.1]
      exact (Real.sqrt_lt' (div_pos hu hsqrt_pos)).mpr h.2
  have hpre : E = TauCeti.Probability.gramSym ⁻¹'
      {W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        (W : Matrix (Fin n) (Fin n) ℝ).PosDef ∧
          TauCeti.Probability.wishartMinEigenvalue W < ε} := by
    ext S; simp [E, TauCeti.Probability.coe_gramSym]
  have hm_W : MeasurableSet
      {W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        (W : Matrix (Fin n) (Fin n) ℝ).PosDef ∧
          TauCeti.Probability.wishartMinEigenvalue W < ε} :=
    (TauCeti.isOpen_posDefMatrix n).measurableSet.inter
      ((TauCeti.Probability.measurable_wishartMinEigenvalue n) measurableSet_Iio)
  rw [measureReal_congr hae, hpre]
  have hmap_eq : μ.real (TauCeti.Probability.gramSym ⁻¹'
      {W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        (W : Matrix (Fin n) (Fin n) ℝ).PosDef ∧
          TauCeti.Probability.wishartMinEigenvalue W < ε}) =
      (TauCeti.Probability.nonsingularWishartMeasure (n : ℝ) 1).real
        {W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
          (W : Matrix (Fin n) (Fin n) ℝ).PosDef ∧
            TauCeti.Probability.wishartMinEigenvalue W < ε} := by
    rw [← TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
      (le_refl n)]
    simp only [measureReal_def]
    rw [Measure.map_apply (TauCeti.Probability.measurable_gramSym n n) hm_W]
  rw [hmap_eq]
  have htail := TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
    (p := 0) hn_pos hε
  simp only [Nat.cast_zero, add_zero, zero_add, div_one, pow_one] at htail
  refine htail.trans_eq ?_
  rw [show Real.sqrt ε = u / Real.sqrt n by
    dsimp only [ε]; exact Real.sqrt_sq (div_pos hu hsqrt_pos).le]
  have hne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
  field_simp

/-- **Sharp Gaussian repair of `Appendix Lemma A.1` (`\label{lem:gauss_inv}`)**:
For `n ≥ 1` and `ε > 0`, `ℙ(s_n(S) ≤ ε / √n) ≤ e ε` under `stdGaussianMatrix n n`. -/
theorem stdGaussianMatrix_minSingularValue_le_tail [Nonempty (Fin n)] {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.Probability.stdGaussianMatrix n n).real
        {S : Matrix (Fin n) (Fin n) ℝ | S.minSingularValue ≤ ε / Real.sqrt n} ≤
      Real.exp 1 * ε := by
  have hn_pos : 1 ≤ n := by
    have h := Fin.pos (Classical.arbitrary (Fin n)); omega
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
  refine le_of_forall_pos_le_add fun r hr ↦ ?_
  set η : ℝ := r / Real.exp 1
  have hη : 0 < η := div_pos hr (Real.exp_pos 1)
  have hsub : {S : Matrix (Fin n) (Fin n) ℝ | S.minSingularValue ≤ ε / Real.sqrt n} ⊆
      {S : Matrix (Fin n) (Fin n) ℝ | S.minSingularValue < (ε + η) / Real.sqrt n} := by
    intro S hS
    have hlt : ε / Real.sqrt n < (ε + η) / Real.sqrt n := by gcongr; linarith
    exact lt_of_le_of_lt hS hlt
  calc (TauCeti.Probability.stdGaussianMatrix n n).real
        {S | S.minSingularValue ≤ ε / Real.sqrt n}
      ≤ (TauCeti.Probability.stdGaussianMatrix n n).real
          {S | S.minSingularValue < (ε + η) / Real.sqrt n} := measureReal_mono hsub
    _ ≤ Real.exp 1 * (ε + η) :=
        stdGaussianMatrix_minSingularValue_lt_tail (by linarith)
    _ = Real.exp 1 * ε + r := by
        dsimp only [η]; have := (Real.exp_pos 1).ne'; field_simp

/-- For `n ≥ 1` and `δ > 0`, `ℙ(¬ IsUnit S ∨ 2 e √n / δ < ‖S⁻¹‖₂) ≤ δ / 2` under
`stdGaussianMatrix n n`. -/
theorem stdGaussianMatrix_inv_opNorm_tail [Nonempty (Fin n)] {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.stdGaussianMatrix n n).real
        {S : Matrix (Fin n) (Fin n) ℝ |
          ¬ IsUnit S ∨ 2 * Real.exp 1 * Real.sqrt n / δ < opNorm S⁻¹} ≤
      δ / 2 := by
  have hn_pos : 1 ≤ n := by
    have h := Fin.pos (Classical.arbitrary (Fin n)); omega
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
  set μ := TauCeti.Probability.stdGaussianMatrix n n
  set u : ℝ := δ / (2 * Real.exp 1)
  have hu : 0 < u := by positivity
  have hae : ({S : Matrix (Fin n) (Fin n) ℝ |
        ¬ IsUnit S ∨ 2 * Real.exp 1 * Real.sqrt n / δ < opNorm S⁻¹} : Set _) ≤ᵐ[μ]
      {S : Matrix (Fin n) (Fin n) ℝ | S.minSingularValue < u / Real.sqrt n} := by
    refine (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (le_refl n)).mono ?_
    intro S hS hmem
    have hspec := posDef_gramSym_of_opNorm_inv_minSingularValue hS
    rcases hmem with hnot | hgt
    · exact absurd hspec.1 hnot
    · simp only [Set.mem_ofPred_eq]
      rw [hspec.2.2.2.1] at hgt
      have hus : 0 < u / Real.sqrt n := div_pos hu hsqrt_pos
      have heq : 2 * Real.exp 1 * Real.sqrt n / δ = (u / Real.sqrt n)⁻¹ := by
        dsimp only [u]; have := (Real.exp_pos 1).ne'; field_simp
      rw [heq] at hgt
      exact (inv_lt_inv₀ hus hspec.2.2.2.2).mp hgt
  have hle : μ.real {S : Matrix (Fin n) (Fin n) ℝ |
        ¬ IsUnit S ∨ 2 * Real.exp 1 * Real.sqrt n / δ < opNorm S⁻¹} ≤
      μ.real {S : Matrix (Fin n) (Fin n) ℝ | S.minSingularValue < u / Real.sqrt n} := by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae)
  refine hle.trans ((stdGaussianMatrix_minSingularValue_lt_tail hu).trans_eq ?_)
  dsimp only [u]; have := (Real.exp_pos 1).ne'; field_simp

/-- Upper tail of the spectral norm on `stdGaussianMatrix n n`: for `u ≥ 0`,
`ℙ(2 √n + u < ‖G‖₂) ≤ exp(-u² / 2)`. -/
theorem stdGaussianMatrix_opNorm_tail {u : ℝ} (hu : 0 ≤ u) :
    (TauCeti.Probability.stdGaussianMatrix n n).real
        {G : Matrix (Fin n) (Fin n) ℝ | 2 * Real.sqrt n + u < opNorm G} ≤
      Real.exp (-u ^ 2 / 2) := by
  have htail := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
    (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) hu
  have hI_norm : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    have heq : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ =
        opNorm (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [opNorm_def, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_def]; rfl
    rw [heq]; exact opNorm_one_le
  have hI_tr : ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace = (n : ℝ) := by
    simp [Matrix.trace]
  have hsub : {G : Matrix (Fin n) (Fin n) ℝ | 2 * Real.sqrt n + u < opNorm G} ⊆
      {G | ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace +
          Real.sqrt ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace *
            ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
          u * ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
            ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ <
          ‖((1 : Matrix (Fin n) (Fin n) ℝ) * G * 1).toEuclideanLin.toContinuousLinearMap‖} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hI_tr, one_mul, mul_one]
    have hG_eq : ‖G.toEuclideanLin.toContinuousLinearMap‖ = opNorm G := by
      open scoped Matrix.Norms.L2Operator in
      rw [opNorm_def, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_def]; rfl
    rw [hG_eq]
    have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hI_nn : 0 ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ :=
      norm_nonneg _
    have hI_sq : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
        ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      simpa using mul_le_mul hI_norm hI_norm hI_nn zero_le_one
    have hthr : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt n +
        Real.sqrt n *
          ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
        u * ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
        2 * Real.sqrt n + u := by
      have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt n ≤ Real.sqrt n := by nlinarith
      have h2 : Real.sqrt n *
          ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt n := by nlinarith
      have h3 : u * ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ u := by
        rw [mul_assoc]; exact mul_le_of_le_one_right hu hI_sq
      linarith
    linarith
  exact (measureReal_mono hsub).trans htail

/-- For `n ≥ 1` and `0 < δ < 1`, `ℙ(2 √n + √(2 log(2 / δ)) < ‖G‖₂) ≤ δ / 2`. -/
theorem stdGaussianMatrix_opNorm_high_prob_bad
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (TauCeti.Probability.stdGaussianMatrix n n).real
        {G : Matrix (Fin n) (Fin n) ℝ |
          2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ)) < opNorm G} ≤
      δ / 2 := by
  have hlog : 0 ≤ 2 * Real.log (2 / δ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith))
  have hexp : Real.exp (-(Real.sqrt (2 * Real.log (2 / δ))) ^ 2 / 2) = δ / 2 := by
    rw [Real.sq_sqrt hlog, show -(2 * Real.log (2 / δ)) / 2 = -Real.log (2 / δ) by ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  exact (stdGaussianMatrix_opNorm_tail (Real.sqrt_nonneg _)).trans_eq hexp

private lemma continuous_opNorm (k : ℕ) : Continuous (opNorm (n := k)) := by
  refine continuous_iff_continuousAt.mpr fun A ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : Matrix (Fin k) (Fin k) ℝ → ℝ := fun B ↦
    Real.sqrt (∑ i : Fin k, ∑ j : Fin k, (B i j - A i j) ^ 2)
  have hg_cont : Continuous g := by
    refine Real.continuous_sqrt.comp ?_
    fun_prop
  have hg_zero : g A = 0 := by simp [g]
  have hg_tend : Tendsto g (𝓝 A) (𝓝 0) := hg_zero ▸ hg_cont.continuousAt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun B ↦ ?_) hg_tend
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have h1 : opNorm B - opNorm A ≤ opNorm (B - A) := by
    have := opNorm_add_le A (B - A); rw [add_sub_cancel] at this; linarith
  have h2 : opNorm A - opNorm B ≤ opNorm (B - A) := by
    have := opNorm_add_le B (A - B); rw [add_sub_cancel, opNorm_sub_comm] at this; linarith
  have hBA : opNorm (B - A) ≤ g B := by
    refine (opNorm_le_frobeniusNorm (B - A)).trans_eq ?_
    rw [frobeniusNorm_def]; simp [g]
  exact ⟨h1.trans hBA, h2.trans hBA⟩

private lemma measurable_matrix_inv' (k : ℕ) :
    Measurable (fun B : Matrix (Fin k) (Fin k) ℝ ↦ B⁻¹) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hdet : Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.det) :=
    (Continuous.matrix_det continuous_id).measurable
  have hadj : Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.adjugate i j) :=
    ((continuous_apply_apply i j).comp continuous_id.matrix_adjugate).measurable
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact hdet.inv.mul hadj

/-- **Combined conditioning event for `S_k = gaussBlockMatrix k ω` (`main.tex:1098`)**:
with `gaussSeqMeasure n`-probability at least `1 - δ`, `S_k` is invertible,
`‖S_k⁻¹‖₂ ≤ 2 e √n / δ`, and `‖S_k‖₂ ≤ 2 √n + √(2 log(2 / δ))`. -/
theorem gaussBlockMatrix_inv_and_opNorm_high_prob [Nonempty (Fin n)]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (k : ℕ) :
    let E : Set (ℕ → EuclideanSpace ℝ (Fin n)) :=
      {ω | IsUnit (gaussBlockMatrix k ω) ∧
        opNorm (gaussBlockMatrix k ω)⁻¹ ≤ 2 * Real.exp 1 * Real.sqrt n / δ ∧
        opNorm (gaussBlockMatrix k ω) ≤ 2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))}
    MeasurableSet E ∧ 1 - δ ≤ (gaussSeqMeasure n).real E := by
  intro E
  let G_good : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {S | IsUnit S ∧
      opNorm S⁻¹ ≤ 2 * Real.exp 1 * Real.sqrt n / δ ∧
      opNorm S ≤ 2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))}
  have hdet_meas : Measurable (fun S : Matrix (Fin n) (Fin n) ℝ ↦ S.det) :=
    (Continuous.matrix_det continuous_id).measurable
  have hunit_set : {S : Matrix (Fin n) (Fin n) ℝ | IsUnit S} = {S | S.det ≠ 0} := by
    ext S; simp [Matrix.isUnit_iff_isUnit_det]
  have hG_meas : MeasurableSet G_good := by
    have h1 : MeasurableSet {S : Matrix (Fin n) (Fin n) ℝ | IsUnit S} := by
      rw [hunit_set]; exact hdet_meas isClosed_singleton.measurableSet.compl
    have h2 : MeasurableSet
        {S : Matrix (Fin n) (Fin n) ℝ | opNorm S⁻¹ ≤ 2 * Real.exp 1 * Real.sqrt n / δ} :=
      ((continuous_opNorm n).measurable.comp (measurable_matrix_inv' n)) measurableSet_Iic
    have h3 : MeasurableSet {S : Matrix (Fin n) (Fin n) ℝ |
        opNorm S ≤ 2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))} :=
      (continuous_opNorm n).measurable measurableSet_Iic
    exact h1.inter (h2.inter h3)
  have hE_eq : E = gaussBlockMatrix k ⁻¹' G_good := rfl
  have hE_meas : MeasurableSet E := hE_eq ▸ hG_meas.preimage (measurable_gaussBlockMatrix k)
  have hmap : (gaussSeqMeasure n).real E =
      (TauCeti.Probability.stdGaussianMatrix n n).real G_good := by
    rw [hE_eq]
    simp only [measureReal_def]
    rw [← (measurePreserving_gaussBlockMatrix (n := n) k).map_eq,
      Measure.map_apply (measurable_gaussBlockMatrix k) hG_meas]
  have hcompl_sub : G_goodᶜ ⊆
      {S : Matrix (Fin n) (Fin n) ℝ |
        ¬ IsUnit S ∨ 2 * Real.exp 1 * Real.sqrt n / δ < opNorm S⁻¹} ∪
      {S : Matrix (Fin n) (Fin n) ℝ |
        2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ)) < opNorm S} := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G_good, not_and_or, not_le] at hS
    rcases hS with hnot | hinv | hop
    · exact Or.inl (Or.inl hnot)
    · exact Or.inl (Or.inr hinv)
    · exact Or.inr hop
  have hbad_le : (TauCeti.Probability.stdGaussianMatrix n n).real G_goodᶜ ≤ δ := by
    calc (TauCeti.Probability.stdGaussianMatrix n n).real G_goodᶜ
        ≤ (TauCeti.Probability.stdGaussianMatrix n n).real
            ({S | ¬ IsUnit S ∨ 2 * Real.exp 1 * Real.sqrt n / δ < opNorm S⁻¹} ∪
              {S | 2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ)) < opNorm S}) :=
            measureReal_mono hcompl_sub
      _ ≤ (TauCeti.Probability.stdGaussianMatrix n n).real
            {S | ¬ IsUnit S ∨ 2 * Real.exp 1 * Real.sqrt n / δ < opNorm S⁻¹} +
          (TauCeti.Probability.stdGaussianMatrix n n).real
            {S | 2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ)) < opNorm S} :=
            measureReal_union_le _ _
      _ ≤ δ / 2 + δ / 2 :=
            add_le_add (stdGaussianMatrix_inv_opNorm_tail hδ₀)
              (stdGaussianMatrix_opNorm_high_prob_bad hδ₀ hδ₁)
      _ = δ := by ring
  have hcompl_real : (TauCeti.Probability.stdGaussianMatrix n n).real G_good =
      1 - (TauCeti.Probability.stdGaussianMatrix n n).real G_goodᶜ := by
    have h := measureReal_compl (μ := TauCeti.Probability.stdGaussianMatrix n n) hG_meas
    rw [probReal_univ] at h
    linarith
  refine ⟨hE_meas, ?_⟩
  rw [hmap, hcompl_real]
  linarith

end SpectralTails

section Counterexample

private lemma exists_unit_ker_of_lt (m : ℕ) (A₁ : Matrix (Fin m) (Fin (m + 1)) ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin (m + 1)), ‖u‖ = 1 ∧ A₁.toEuclideanLin u = 0 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker A₁.toEuclideanLin
  rw [finrank_euclideanSpace_fin] at hsum
  have hrange : Module.finrank ℝ ↥(LinearMap.range A₁.toEuclideanLin) ≤ m := by
    calc Module.finrank ℝ ↥(LinearMap.range A₁.toEuclideanLin)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.finrank_le _
      _ = m := finrank_euclideanSpace_fin
  have hker_pos : 0 < Module.finrank ℝ ↥(LinearMap.ker A₁.toEuclideanLin) := by omega
  have : Nontrivial ↥(LinearMap.ker A₁.toEuclideanLin) :=
    Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : ↥(LinearMap.ker A₁.toEuclideanLin))
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ hv_norm]
  · rw [LinearMap.map_smul, LinearMap.mem_ker.mp hv, smul_zero]

private lemma stdGaussianMatrix_minSingularValue_gt_le (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)).real
        {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | t < A.minSingularValue} ≤
      1 / t ^ 2 := by
  set μ := TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)
  let E : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    {A | (A * Aᵀ).PosDef ∧
      t < Real.sqrt (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym A))}
  have hae : ({A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | t < A.minSingularValue} : Set _) =ᵐ[μ]
      E := by
    refine (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (le_refl (m + 1))).mono ?_
    intro A hA
    have hspec := posDef_gramSym_of_opNorm_inv_minSingularValue hA
    simp only [Set.mem_ofPred_eq, E, hspec.2.2.1]
    exact ⟨fun hlt ↦ ⟨hA, hlt⟩, fun h ↦ h.2⟩
  have hE_meas : MeasurableSet E := by
    have hpre1 : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | (A * Aᵀ).PosDef} =
        TauCeti.Probability.gramSym ⁻¹'
          {W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) |
            (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef} := by
      ext A; simp [TauCeti.Probability.coe_gramSym]
    have h1 : MeasurableSet {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | (A * Aᵀ).PosDef} := by
      rw [hpre1]
      exact ((TauCeti.isOpen_posDefMatrix (m + 1)).preimage
        (TauCeti.Probability.continuous_gramSym (m + 1) (m + 1))).measurableSet
    have h2 : MeasurableSet {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ |
        t < Real.sqrt (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym A))} :=
      (Real.continuous_sqrt.measurable.comp
        ((TauCeti.Probability.measurable_wishartMinEigenvalue (m + 1)).comp
          (TauCeti.Probability.measurable_gramSym (m + 1) (m + 1)))) measurableSet_Ioi
    exact h1.inter h2
  let splitRows : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →
      Matrix (Fin m) (Fin (m + 1)) ℝ × Matrix (Fin 1) (Fin (m + 1)) ℝ :=
    fun G ↦ (G.submatrix (Fin.castAdd 1) id, G.submatrix (Fin.natAdd m) id)
  let recombine : Matrix (Fin m) (Fin (m + 1)) ℝ × Matrix (Fin 1) (Fin (m + 1)) ℝ →
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun p ↦ Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ p.1 i₁ j) (fun i₂ ↦ p.2 i₂ j) i
  have hrecomb_meas : Measurable recombine := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    induction i using Fin.addCases with
    | left i₁ =>
      have hfun : (fun p : Matrix (Fin m) (Fin (m + 1)) ℝ × Matrix (Fin 1) (Fin (m + 1)) ℝ ↦
          recombine p (Fin.castAdd 1 i₁) j) = fun p ↦ p.1 i₁ j := by
        funext p; simp [recombine, Fin.addCases_left]
      rw [hfun]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i₁).comp measurable_fst)
    | right i₂ =>
      have hfun : (fun p : Matrix (Fin m) (Fin (m + 1)) ℝ × Matrix (Fin 1) (Fin (m + 1)) ℝ ↦
          recombine p (Fin.natAdd m i₂) j) = fun p ↦ p.2 i₂ j := by
        funext p; simp [recombine, Fin.addCases_right]
      rw [hfun]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i₂).comp measurable_snd)
  have hrec_split : ∀ G, recombine (splitRows G) = G := fun G ↦ by
    ext i j
    induction i using Fin.addCases with
    | left i₁ => simp [recombine, splitRows, Fin.addCases_left]
    | right i₂ => simp [recombine, splitRows, Fin.addCases_right]
  let E' : Set (Matrix (Fin m) (Fin (m + 1)) ℝ × Matrix (Fin 1) (Fin (m + 1)) ℝ) :=
    recombine ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage hrecomb_meas
  have hmp_split := TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix m 1 (m + 1)
  have hE_eq_pre : E = splitRows ⁻¹' E' := by
    ext G; simp [E', hrec_split]
  have hμE : μ E =
      ((TauCeti.Probability.stdGaussianMatrix m (m + 1)).prod
        (TauCeti.Probability.stdGaussianMatrix 1 (m + 1))) E' := by
    rw [hE_eq_pre, ← hmp_split.map_eq, Measure.map_apply hmp_split.measurable hE'_meas]
  have hfiber : ∀ A₁ : Matrix (Fin m) (Fin (m + 1)) ℝ,
      (TauCeti.Probability.stdGaussianMatrix 1 (m + 1)) {r | (A₁, r) ∈ E'} ≤
        ENNReal.ofReal (1 / t ^ 2) := fun A₁ ↦ by
    obtain ⟨u, hu_norm, hu_ker⟩ := exists_unit_ker_of_lt m A₁
    have hsub : {r : Matrix (Fin 1) (Fin (m + 1)) ℝ | (A₁, r) ∈ E'} ⊆
        {r : Matrix (Fin 1) (Fin (m + 1)) ℝ | t ^ 2 < ((r 0) ⬝ᵥ u.ofLp) ^ 2} := by
      intro r hr
      simp only [Set.mem_ofPred_eq, E', Set.mem_preimage, E] at hr
      have hspec := posDef_gramSym_of_opNorm_inv_minSingularValue hr.1
      have hlt_smin : t < (recombine (A₁, r)).minSingularValue := by
        rw [hspec.2.2.1]; exact hr.2
      have hlin : t < ‖(recombine (A₁, r)).toEuclideanLin u‖ := by
        have hle := Matrix.minSingularValue_mul_norm_le (recombine (A₁, r)) u
        rw [hu_norm, mul_one] at hle
        exact lt_of_lt_of_le hlt_smin hle
      have hnorm_sq : ‖(recombine (A₁, r)).toEuclideanLin u‖ ^ 2 =
          ((r 0) ⬝ᵥ u.ofLp) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
        have htop : ∑ i₁ : Fin m,
            ‖((recombine (A₁, r)).toEuclideanLin u).ofLp (Fin.castAdd 1 i₁)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
          have hcoord : ((recombine (A₁, r)).toEuclideanLin u).ofLp (Fin.castAdd 1 i₁) =
              (A₁.toEuclideanLin u).ofLp i₁ := by
            simp [Matrix.toLpLin_apply, recombine, Matrix.mulVec, dotProduct, Fin.addCases_left]
          rw [hcoord, hu_ker]; simp
        have hbot : ∑ i₂ : Fin 1,
            ‖((recombine (A₁, r)).toEuclideanLin u).ofLp (Fin.natAdd m i₂)‖ ^ 2 =
            ((r 0) ⬝ᵥ u.ofLp) ^ 2 := by
          rw [Fin.sum_univ_one]
          have hcoord : ((recombine (A₁, r)).toEuclideanLin u).ofLp (Fin.natAdd m 0) =
              (r 0) ⬝ᵥ u.ofLp := by
            simp [Matrix.toLpLin_apply, recombine, Matrix.mulVec, dotProduct, Fin.addCases_right]
          rw [hcoord, Real.norm_eq_abs, sq_abs]
        rw [htop, hbot, zero_add]
      have hsq_lt : t ^ 2 < ‖(recombine (A₁, r)).toEuclideanLin u‖ ^ 2 := by
        nlinarith [norm_nonneg ((recombine (A₁, r)).toEuclideanLin u)]
      rwa [hnorm_sq] at hsq_lt
    let R : Matrix (Fin (m + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
    have hR : Rᵀ * R = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Matrix.one_apply_eq]
      have hsq : ∑ x : Fin (m + 1), u.ofLp x * u.ofLp x = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hsq, hu_norm, one_pow]
    have hmpR := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := 1) hR
    have hmp1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 1
    have hmp2 := MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)
    have hmp_scalar : MeasurePreserving
        (fun r : Matrix (Fin 1) (Fin (m + 1)) ℝ ↦ (r 0) ⬝ᵥ u.ofLp)
        (TauCeti.Probability.stdGaussianMatrix 1 (m + 1)) (gaussianReal 0 1) := by
      have hcomp : (fun r : Matrix (Fin 1) (Fin (m + 1)) ℝ ↦ (r 0) ⬝ᵥ u.ofLp) =
          (Function.eval ((0 : Fin 1), (0 : Fin 1))) ∘
            (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ fun p : Fin 1 × Fin 1 ↦ G p.1 p.2) ∘
            (fun r : Matrix (Fin 1) (Fin (m + 1)) ℝ ↦ r * R) := by
        funext r; simp [Matrix.mul_apply, dotProduct, R]
      rw [hcomp]
      exact (hmp2.comp hmp1).comp hmpR
    have hpre_scalar : {r : Matrix (Fin 1) (Fin (m + 1)) ℝ | t ^ 2 < ((r 0) ⬝ᵥ u.ofLp) ^ 2} =
        (fun r : Matrix (Fin 1) (Fin (m + 1)) ℝ ↦ (r 0) ⬝ᵥ u.ofLp) ⁻¹'
          {x : ℝ | t ^ 2 < x ^ 2} := rfl
    have hm_x : MeasurableSet {x : ℝ | t ^ 2 < x ^ 2} :=
      (continuous_id.pow 2).measurable measurableSet_Ioi
    have hmarkov : (gaussianReal 0 1).real {x : ℝ | t ^ 2 < x ^ 2} ≤ 1 / t ^ 2 := by
      have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      have hsub_le : {x : ℝ | t ^ 2 < x ^ 2} ⊆ {x : ℝ | t ^ 2 ≤ x ^ 2} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; exact le_of_lt hx
      have hmv := (le_div_iff₀' (sq_pos_of_pos ht)).mpr
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg x) hint (t ^ 2))
      rw [TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one, zero_pow two_ne_zero,
        add_zero, one_div] at hmv
      exact (measureReal_mono hsub_le).trans (hmv.trans_eq (one_div (t ^ 2)).symm)
    calc (TauCeti.Probability.stdGaussianMatrix 1 (m + 1)) {r | (A₁, r) ∈ E'}
        ≤ (TauCeti.Probability.stdGaussianMatrix 1 (m + 1))
            {r | t ^ 2 < ((r 0) ⬝ᵥ u.ofLp) ^ 2} := measure_mono hsub
      _ = (gaussianReal 0 1) {x : ℝ | t ^ 2 < x ^ 2} := by
            rw [hpre_scalar, ← hmp_scalar.map_eq, Measure.map_apply hmp_scalar.measurable hm_x]
      _ = ENNReal.ofReal ((gaussianReal 0 1).real {x : ℝ | t ^ 2 < x ^ 2}) := by
            rw [ofReal_measureReal]
      _ ≤ ENNReal.ofReal (1 / t ^ 2) := ENNReal.ofReal_le_ofReal hmarkov
  have hprod_le : μ E ≤ ENNReal.ofReal (1 / t ^ 2) := by
    rw [hμE, Measure.prod_apply hE'_meas]
    calc ∫⁻ A₁, (TauCeti.Probability.stdGaussianMatrix 1 (m + 1)) {r | (A₁, r) ∈ E'}
            ∂(TauCeti.Probability.stdGaussianMatrix m (m + 1))
        ≤ ∫⁻ _A₁, ENNReal.ofReal (1 / t ^ 2)
            ∂(TauCeti.Probability.stdGaussianMatrix m (m + 1)) :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal (1 / t ^ 2) := by simp
  rw [measureReal_congr hae, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Erratum 3 (`Appendix Lemma A.1` `\label{lem:gauss_inv}`, `main.tex:1304`)**:
The literal inequality `ℙ(s_n(A) ≤ ε √n) ≤ c₁ ε + c₂^n` stated in `Appendix Lemma A.1`
for every `ε > 0` and every `n × n` matrix with i.i.d. centered subgaussian entries of variance
`≥ 1` is false even for `A ~ N(0, 1)^{n×n}` (`stdGaussianMatrix n n`), for every `c₁ > 1`
and `c₂ ∈ (0, 1)` (the true scaling is `ε / √n`, see
`stdGaussianMatrix_minSingularValue_le_tail`). -/
theorem gauss_inv_sqrt_n_counterexample (c₁ c₂ : ℝ) (hc₁ : 1 < c₁) (hc₂₀ : 0 < c₂) (hc₂₁ : c₂ < 1) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (ε : ℝ), 0 < ε ∧
      c₁ * ε + c₂ ^ n <
        (TauCeti.Probability.stdGaussianMatrix n n).real
          {A : Matrix (Fin n) (Fin n) ℝ | A.minSingularValue ≤ ε * Real.sqrt n} := by
  set ε : ℝ := 1 / (4 * c₁)
  have hε : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hc₂₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (4 / ε ^ 2)
  let m : ℕ := max N₁ (max N₂ 1)
  let n : ℕ := m + 1
  have hn_pos : 1 ≤ n := by dsimp only [n, m]; omega
  have hN₁_le : N₁ ≤ n := by dsimp only [n, m]; omega
  have hN₂_le : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp only [n, m]; omega : N₂ ≤ n)
  have hc₂_le : c₂ ^ n ≤ c₂ ^ N₁ := pow_le_pow_of_le_one hc₂₀.le hc₂₁.le hN₁_le
  have hpow_lt : c₂ ^ n < 1 / 4 := lt_of_le_of_lt hc₂_le hN₁
  have hmul_eq : c₁ * ε = 1 / 4 := by
    have hc₁_ne : c₁ ≠ 0 := by linarith
    dsimp only [ε]; field_simp
  have hlhs_lt : c₁ * ε + c₂ ^ n < 1 / 2 := by linarith
  set t : ℝ := ε * Real.sqrt n
  have ht_pos : 0 < t := mul_pos hε (Real.sqrt_pos.mpr (by exact_mod_cast hn_pos))
  have ht_sq_ge : 4 ≤ t ^ 2 := by
    have hn_ge : 4 / ε ^ 2 ≤ (n : ℝ) := hN₂.trans hN₂_le
    rw [show t ^ 2 = ε ^ 2 * (n : ℝ) by
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]]
    exact (div_le_iff₀' (sq_pos_of_pos hε)).mp hn_ge
  have hinv_le : 1 / t ^ 2 ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_sq_ge
  have hgt_le : (TauCeti.Probability.stdGaussianMatrix n n).real
      {A : Matrix (Fin n) (Fin n) ℝ | t < A.minSingularValue} ≤ 1 / 4 :=
    (stdGaussianMatrix_minSingularValue_gt_le m ht_pos).trans hinv_le
  set μ := TauCeti.Probability.stdGaussianMatrix n n
  let E : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | (A * Aᵀ).PosDef ∧
      t < Real.sqrt (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym A))}
  have hae_gt : ({A : Matrix (Fin n) (Fin n) ℝ | t < A.minSingularValue} : Set _) =ᵐ[μ] E := by
    refine (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (le_refl n)).mono ?_
    intro A hA
    have hspec := posDef_gramSym_of_opNorm_inv_minSingularValue hA
    simp only [Set.mem_ofPred_eq, E, hspec.2.2.1]
    exact ⟨fun hlt ↦ ⟨hA, hlt⟩, fun h ↦ h.2⟩
  have hae_le : ({A : Matrix (Fin n) (Fin n) ℝ | A.minSingularValue ≤ t} : Set _) =ᵐ[μ] Eᶜ := by
    refine hae_gt.mono fun A hA ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hA ⊢
    rw [← not_lt]
    exact not_congr hA
  have hE_meas : MeasurableSet E := by
    have hpre1 : {A : Matrix (Fin n) (Fin n) ℝ | (A * Aᵀ).PosDef} =
        TauCeti.Probability.gramSym ⁻¹'
          {W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
            (W : Matrix (Fin n) (Fin n) ℝ).PosDef} := by
      ext A; simp [TauCeti.Probability.coe_gramSym]
    have h1 : MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | (A * Aᵀ).PosDef} := by
      rw [hpre1]
      exact ((TauCeti.isOpen_posDefMatrix n).preimage
        (TauCeti.Probability.continuous_gramSym n n)).measurableSet
    have h2 : MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ |
        t < Real.sqrt (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym A))} :=
      (Real.continuous_sqrt.measurable.comp
        ((TauCeti.Probability.measurable_wishartMinEigenvalue n).comp
          (TauCeti.Probability.measurable_gramSym n n))) measurableSet_Ioi
    exact h1.inter h2
  have hcompl : μ.real Eᶜ = 1 - μ.real E := by
    have h := measureReal_compl (μ := μ) hE_meas
    rw [probReal_univ] at h
    linarith
  have hrhs_ge : 3 / 4 ≤ μ.real {A : Matrix (Fin n) (Fin n) ℝ | A.minSingularValue ≤ t} := by
    rw [measureReal_congr hae_le, hcompl, ← measureReal_congr hae_gt]
    linarith
  exact ⟨n, hn_pos, ε, hε, lt_of_lt_of_le (by linarith) hrhs_ge⟩

end Counterexample

end Papers.arxiv_2403_16734
