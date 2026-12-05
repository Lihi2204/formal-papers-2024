module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Borel-Measurable Canonical Singular Vectors

This module constructs Borel-measurable canonical right singular vectors
`measurableRightSingularVec` for `X : Matrix (Fin n) (Fin p) ℝ`, proving that they form an
orthonormal eigenbasis of `(Xᵀ * X).toEuclideanLin` with descending squared singular values
`X.singularValue k ^ 2`, stretch norms `‖X.toEuclideanLin (measurableRightSingularVec X k)‖ =
X.singularValue k`, and joint Borel measurability in the matrix entries even across
repeated-singular-value loci.
-/

public section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2402_09754

noncomputable section

private lemma sq_singularValue_eq_gram_eigenvalues₀ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (k : Fin p) :
    X.singularValue k ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀
        (Fin.cast (Fintype.card_fin p).symm k) := by
  let j : Fin (Fintype.card (Fin p)) := Fin.cast (Fintype.card_fin p).symm k
  rw [Matrix.singularValue_def, show (k : ℕ) = (j : ℕ) from rfl,
    LinearMap.sq_singularValues_fin _ finrank_euclideanSpace j]
  simp only [Matrix.IsHermitian.eigenvalues₀]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
    (by rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        exact (Matrix.toLpLin_mul_same 2 Xᴴ X).symm) _ _ _) j

private lemma continuous_sq_singularValue {n p : ℕ} (k : Fin p) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X.singularValue k ^ 2) := by
  have hEq : (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X.singularValue k ^ 2) = fun X ↦
      (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀
        (Fin.cast (Fintype.card_fin p).symm k) :=
    funext fun X ↦ sq_singularValue_eq_gram_eigenvalues₀ X k
  rw [hEq]
  have hgram : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      (⟨Xᴴ * X, Matrix.isHermitian_conjTranspose_mul_self X⟩ :
        {B : Matrix (Fin p) (Fin p) ℝ // B.IsHermitian})) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).subtype_mk _
  exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp hgram)

private lemma measurable_matrix_inv {p : ℕ} :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  rw [show (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact hdet.inv.smul hadj

private def gramResolventVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p)
    (m : ℕ) (i : Fin p) : EuclideanSpace ℝ (Fin p) :=
  let H : Matrix (Fin p) (Fin p) ℝ :=
    Xᵀ * X - (X.singularValue k ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)
  let B : Matrix (Fin p) (Fin p) ℝ := H * H
  ((1 : Matrix (Fin p) (Fin p) ℝ) + ((m : ℝ) + 1) • B)⁻¹.toEuclideanLin
    (EuclideanSpace.single i (1 : ℝ))

private lemma measurable_gramResolventVec {n p : ℕ} (k : Fin p) (m : ℕ) (i : Fin p) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ gramResolventVec X k m i) := by
  have hH_cont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      Xᵀ * X - (X.singularValue k ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).sub
      ((continuous_sq_singularValue k).smul continuous_const)
  have hB_cont := hH_cont.matrix_mul hH_cont
  have hM_cont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      (1 : Matrix (Fin p) (Fin p) ℝ) + ((m : ℝ) + 1) •
        ((Xᵀ * X - (X.singularValue k ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) *
          (Xᵀ * X - (X.singularValue k ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)))) :=
    continuous_const.add ((continuous_const (y := (m : ℝ) + 1)).smul hB_cont)
  have hinv_meas := measurable_matrix_inv.comp hM_cont.measurable
  let evalLin : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toFun := fun M ↦ M.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
      map_add' := fun A B ↦ by ext j; simp [Matrix.toEuclideanLin]
      map_smul' := fun c A ↦ by ext j; simp [Matrix.toEuclideanLin] }
  exact (LinearMap.continuous_of_finiteDimensional evalLin).measurable.comp hinv_meas

private def gramEigenspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  LinearMap.ker ((Xᵀ * X - (X.singularValue k ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin)

private lemma mem_gramEigenspace_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p)
    (v : EuclideanSpace ℝ (Fin p)) :
    v ∈ gramEigenspace X k ↔ (Xᵀ * X).toEuclideanLin v = (X.singularValue k ^ 2) • v := by
  rw [gramEigenspace, LinearMap.mem_ker]
  have hsub : (Xᵀ * X - (X.singularValue k ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin v =
      (Xᵀ * X).toEuclideanLin v - (X.singularValue k ^ 2) • v := by
    ext j; simp [Matrix.toEuclideanLin]
  rw [hsub, sub_eq_zero]

private lemma tendsto_gramResolventVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p)
    (i : Fin p) :
    Tendsto (fun m : ℕ ↦ gramResolventVec X k m i) atTop
      (𝓝 ((gramEigenspace X k).starProjection (EuclideanSpace.single i (1 : ℝ)))) := by
  let H : Matrix (Fin p) (Fin p) ℝ :=
    Xᵀ * X - (X.singularValue k ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hH_symm : H.IsSymm := by
    have hgram : (Xᵀ * X).IsSymm := by
      change (Xᵀ * X)ᵀ = Xᵀ * X
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hgram.sub (Matrix.isSymm_one.smul _)
  have hL_symm : H.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hH_symm)
  let b := hL_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let μ := hL_symm.eigenvalues finrank_euclideanSpace_fin
  let B : Matrix (Fin p) (Fin p) ℝ := H * H
  have hB_eig : ∀ r : Fin p, B.toEuclideanLin (b r) = (μ r ^ 2) • b r := fun r ↦ by
    have hmul : B.toEuclideanLin (b r) = H.toEuclideanLin (H.toEuclideanLin (b r)) := by
      ext j; simp [B, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hmul, hL_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin r,
      RCLike.ofReal_real_eq_id, id_eq, map_smul,
      hL_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin r,
      RCLike.ofReal_real_eq_id, id_eq, smul_smul, sq]
  let M : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦
    (1 : Matrix (Fin p) (Fin p) ℝ) + ((m : ℝ) + 1) • B
  have hM_eig : ∀ (m : ℕ) (r : Fin p),
      (M m).toEuclideanLin (b r) = (1 + ((m : ℝ) + 1) * μ r ^ 2) • b r := fun m r ↦ by
    have hlin : (M m).toEuclideanLin (b r) = b r + ((m : ℝ) + 1) • B.toEuclideanLin (b r) := by
      ext j; simp [M, Matrix.toEuclideanLin]
    rw [hlin, hB_eig r, smul_smul]
    module
  have hpos : ∀ (m : ℕ) (r : Fin p), 0 < 1 + ((m : ℝ) + 1) * μ r ^ 2 := fun m r ↦ by positivity
  have hM_inj : ∀ m : ℕ, Function.Injective (M m).toEuclideanLin := fun m ↦ by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [← b.sum_repr' x]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hinner : ⟪b r, (M m).toEuclideanLin x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
    have hsymm_M : (M m).IsSymm := by
      have hB_symm : B.IsSymm := by
        change (H * H)ᵀ = H * H
        rw [Matrix.transpose_mul, hH_symm]
      exact Matrix.isSymm_one.add (hB_symm.smul _)
    have hM_self : (M m).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hsymm_M)
    rw [← hM_self (b r) x, hM_eig m r, inner_smul_left, RCLike.conj_to_real] at hinner
    have hc0 : ⟪b r, x⟫_ℝ = 0 := (mul_eq_zero.1 hinner).resolve_left (hpos m r).ne'
    simp [hc0]
  have hM_unit : ∀ m : ℕ, IsUnit (M m) := fun m ↦ by
    have hmulVec_inj : Function.Injective (M m).mulVecLin := by
      intro u v huv
      have heq : (M m).toEuclideanLin (WithLp.toLp 2 u) =
          (M m).toEuclideanLin (WithLp.toLp 2 v) := by
        ext j; exact congrFun huv j
      have hlp := hM_inj m heq
      ext j; exact congrArg (fun w : EuclideanSpace ℝ (Fin p) ↦ w.ofLp j) hlp
    exact Matrix.mulVec_injective_iff_isUnit.1 hmulVec_inj
  have hMinv_eig : ∀ (m : ℕ) (r : Fin p),
      (M m)⁻¹.toEuclideanLin (b r) = (1 + ((m : ℝ) + 1) * μ r ^ 2)⁻¹ • b r := fun m r ↦ by
    have hdet : IsUnit (M m).det := (Matrix.isUnit_iff_isUnit_det (M m)).1 (hM_unit m)
    have hmul_id : (M m)⁻¹ * M m = 1 := Matrix.nonsing_inv_mul (M m) hdet
    have h1 : (M m)⁻¹.toEuclideanLin ((M m).toEuclideanLin (b r)) = b r := by
      have hcomp : (M m)⁻¹.toEuclideanLin ((M m).toEuclideanLin (b r)) =
          ((M m)⁻¹ * M m).toEuclideanLin (b r) := by
        ext j; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hcomp, hmul_id]
      ext j; simp [Matrix.toEuclideanLin]
    rw [hM_eig m r, map_smul] at h1
    have hne : (1 + ((m : ℝ) + 1) * μ r ^ 2) ≠ 0 := (hpos m r).ne'
    calc (M m)⁻¹.toEuclideanLin (b r)
        = (1 + ((m : ℝ) + 1) * μ r ^ 2)⁻¹ •
            ((1 + ((m : ℝ) + 1) * μ r ^ 2) • (M m)⁻¹.toEuclideanLin (b r)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (1 + ((m : ℝ) + 1) * μ r ^ 2)⁻¹ • b r := by rw [h1]
  have hres_eq : ∀ m : ℕ, gramResolventVec X k m i =
      ∑ r : Fin p,
        ((1 + ((m : ℝ) + 1) * μ r ^ 2)⁻¹ * ⟪b r, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) • b r :=
    fun m ↦ by
      change (M m)⁻¹.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) = _
      conv_lhs => rw [← b.sum_repr' (EuclideanSpace.single i (1 : ℝ)), map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, hMinv_eig m r, smul_smul, mul_comm]
  have hproj_eq : (gramEigenspace X k).starProjection (EuclideanSpace.single i (1 : ℝ)) =
      ∑ r : Fin p,
        ((if μ r = 0 then (1 : ℝ) else 0) * ⟪b r, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) • b r := by
    let e_i : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single i (1 : ℝ)
    have he_decomp : e_i =
        (∑ r : Fin p, ((if μ r = 0 then (1 : ℝ) else 0) * ⟪b r, e_i⟫_ℝ) • b r) +
        (∑ r : Fin p, ((if μ r = 0 then (0 : ℝ) else 1) * ⟪b r, e_i⟫_ℝ) • b r) := by
      conv_lhs => rw [← b.sum_repr' e_i]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← add_smul]
      split_ifs <;> simp
    have hmem_ker : (∑ r : Fin p, ((if μ r = 0 then (1 : ℝ) else 0) * ⟪b r, e_i⟫_ℝ) • b r) ∈
        gramEigenspace X k := by
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      split_ifs with hμ0
      · refine Submodule.smul_mem _ _ ?_
        rw [gramEigenspace, LinearMap.mem_ker]
        change H.toEuclideanLin (b r) = 0
        rw [hL_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin r,
          RCLike.ofReal_real_eq_id, id_eq]
        change μ r • b r = 0
        rw [hμ0, zero_smul]
      · simp
    have hmem_orth : (∑ r : Fin p, ((if μ r = 0 then (0 : ℝ) else 1) * ⟪b r, e_i⟫_ℝ) • b r) ∈
        (gramEigenspace X k)ᗮ := by
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      split_ifs with hμ0
      · simp
      · refine Submodule.smul_mem _ _ ?_
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [gramEigenspace, LinearMap.mem_ker] at hu
        have hu' : H.toEuclideanLin u = 0 := hu
        have hinner : ⟪u, H.toEuclideanLin (b r)⟫_ℝ = 0 := by
          rw [← hL_symm u (b r), hu', inner_zero_left]
        rw [hL_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin r,
          RCLike.ofReal_real_eq_id, id_eq, inner_smul_right] at hinner
        exact (mul_eq_zero.1 hinner).resolve_left hμ0
    change (gramEigenspace X k).starProjection e_i = _
    conv_lhs => rw [he_decomp]
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hmem_ker,
      (Submodule.starProjection_apply_eq_zero_iff (K := gramEigenspace X k)).2 hmem_orth,
      add_zero]
  rw [show (fun m : ℕ ↦ gramResolventVec X k m i) = _ from funext hres_eq, hproj_eq]
  have htend_term : ∀ r : Fin p,
      Tendsto (fun m : ℕ ↦
        ((1 + ((m : ℝ) + 1) * μ r ^ 2)⁻¹ * ⟪b r, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) • b r)
        atTop (𝓝 (((if μ r = 0 then (1 : ℝ) else 0) *
          ⟪b r, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) • b r)) := fun r ↦ by
    refine Tendsto.smul (Tendsto.mul ?_ tendsto_const_nhds) tendsto_const_nhds
    by_cases hμ0 : μ r = 0
    · rw [ite_eq_left hμ0]
      have hconst : (fun m : ℕ ↦ (1 + ((m : ℝ) + 1) * μ r ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) := by
        ext m; simp [hμ0]
      rw [hconst]
      exact tendsto_const_nhds
    · rw [ite_eq_right hμ0]
      have hpos_sq : 0 < μ r ^ 2 := sq_pos_of_ne_zero hμ0
      have htend_atTop : Tendsto (fun m : ℕ ↦ 1 + ((m : ℝ) + 1) * μ r ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _
          ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hpos_sq)
      exact tendsto_inv_atTop_zero.comp htend_atTop
  suffices ∀ s : Finset (Fin p),
      Tendsto (fun m : ℕ ↦ ∑ r ∈ s,
        ((1 + ((m : ℝ) + 1) * μ r ^ 2)⁻¹ * ⟪b r, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) • b r)
        atTop (𝓝 (∑ r ∈ s, ((if μ r = 0 then (1 : ℝ) else 0) *
          ⟪b r, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) • b r)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    simp_rw [Finset.sum_insert hrs]
    exact (htend_term r).add ih

private lemma measurable_gramEigenspace_proj {n p : ℕ} (k : Fin p) (i : Fin p) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      (gramEigenspace X k).starProjection (EuclideanSpace.single i (1 : ℝ))) :=
  measurable_of_tendsto_metrizable (fun m ↦ measurable_gramResolventVec k m i)
    (tendsto_pi_nhds.2 fun X ↦ tendsto_gramResolventVec X k i)

private def gramDeflateCandidate {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hk : k < p) (prev : Fin k → EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    EuclideanSpace ℝ (Fin p) :=
  let y := (gramEigenspace X ⟨k, hk⟩).starProjection (EuclideanSpace.single i (1 : ℝ))
  y - ∑ l : Fin k, ⟪prev l, y⟫_ℝ • prev l

private lemma measurable_gramDeflateCandidate {n p k : ℕ} (hk : k < p)
    (prev : Matrix (Fin n) (Fin p) ℝ → Fin k → EuclideanSpace ℝ (Fin p))
    (hprev : ∀ l : Fin k, Measurable (fun X ↦ prev X l)) (i : Fin p) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ gramDeflateCandidate X hk (prev X) i) := by
  have hy : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      (gramEigenspace X ⟨k, hk⟩).starProjection (EuclideanSpace.single i (1 : ℝ))) :=
    measurable_gramEigenspace_proj ⟨k, hk⟩ i
  refine hy.sub (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
  have hinner : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      ⟪prev X l, (gramEigenspace X ⟨k, hk⟩).starProjection (EuclideanSpace.single i (1 : ℝ))⟫_ℝ) :=
    continuous_inner.measurable.comp ((hprev l).prodMk hy)
  exact hinner.smul (hprev l)

private def selectFirstNonzeroAux {p : ℕ} (cand : Fin p → EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => 0
  | m + 1 =>
    let idx := p - (m + 1)
    if h : idx < p then
      let v := cand ⟨idx, h⟩
      if v ≠ 0 then (‖v‖⁻¹ : ℝ) • v else selectFirstNonzeroAux cand m
    else selectFirstNonzeroAux cand m

private def selectFirstNonzeroNorm {p : ℕ}
    (cand : Fin p → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  selectFirstNonzeroAux cand p

private lemma measurable_selectFirstNonzeroNorm {α : Type*} [MeasurableSpace α] {p : ℕ}
    (cand : α → Fin p → EuclideanSpace ℝ (Fin p))
    (hcand : ∀ i : Fin p, Measurable (fun a ↦ cand a i)) :
    Measurable (fun a ↦ selectFirstNonzeroNorm (cand a)) := by
  suffices ∀ m : ℕ, Measurable (fun a ↦ selectFirstNonzeroAux (cand a) m) from this p
  intro m
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [selectFirstNonzeroAux]
    split_ifs with h
    · have hv : Measurable (fun a ↦ cand a ⟨p - (m + 1), h⟩) := hcand ⟨p - (m + 1), h⟩
      have hnorm : Measurable (fun a ↦
          (‖cand a ⟨p - (m + 1), h⟩‖⁻¹ : ℝ) • cand a ⟨p - (m + 1), h⟩) :=
        (measurable_inv.comp (continuous_norm.measurable.comp hv)).smul hv
      have hset : MeasurableSet {a : α | cand a ⟨p - (m + 1), h⟩ ≠ 0} :=
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin p))).compl.preimage hv
      exact Measurable.ite hset hnorm ih
    · exact ih

private lemma selectFirstNonzeroNorm_spec {p : ℕ}
    {cand : Fin p → EuclideanSpace ℝ (Fin p)}
    (hex : ∃ i : Fin p, cand i ≠ 0) :
    ∃ i : Fin p, cand i ≠ 0 ∧
      selectFirstNonzeroNorm cand = (‖cand i‖⁻¹ : ℝ) • cand i := by
  have haux : ∀ m : ℕ, m ≤ p →
      (∃ i : Fin p, p - m ≤ (i : ℕ) ∧ cand i ≠ 0) →
      ∃ i : Fin p, cand i ≠ 0 ∧
        selectFirstNonzeroAux cand m = (‖cand i‖⁻¹ : ℝ) • cand i := by
    intro m
    induction m with
    | zero =>
      intro _ ⟨i, _, _⟩
      omega
    | succ m ih =>
      intro hm ⟨i, hi, hci⟩
      have hlt : p - (m + 1) < p := by omega
      simp only [selectFirstNonzeroAux, dite_eq_left hlt]
      by_cases hv : cand ⟨p - (m + 1), hlt⟩ ≠ 0
      · rw [ite_eq_left hv]
        exact ⟨⟨p - (m + 1), hlt⟩, hv, rfl⟩
      · rw [ite_eq_right hv]
        refine ih (Nat.le_of_succ_le hm) ⟨i, ?_, hci⟩
        have hne : (i : ℕ) ≠ p - (m + 1) := by
          intro heq
          apply hv
          have hi_eq : i = ⟨p - (m + 1), hlt⟩ := Fin.ext heq
          rwa [← hi_eq]
        omega
  obtain ⟨i, hci⟩ := hex
  exact haux p le_rfl ⟨i, by omega, hci⟩

private def gramEigenSeq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (k : ℕ) → Fin k → EuclideanSpace ℝ (Fin p)
  | 0 => Fin.elim0
  | k + 1 =>
    let prev := gramEigenSeq X k
    if hk : k < p then
      let v := selectFirstNonzeroNorm (gramDeflateCandidate X hk prev)
      Fin.snoc prev v
    else
      Fin.snoc prev 0

private lemma measurable_gramEigenSeq {n p : ℕ} :
    ∀ (k : ℕ) (l : Fin k), Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ gramEigenSeq X k l)
  | 0, l => l.elim0
  | k + 1, l => by
    have ih : ∀ r : Fin k, Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ gramEigenSeq X k r) :=
      fun r ↦ measurable_gramEigenSeq k r
    refine l.lastCases ?_ (fun r ↦ ?_)
    · simp only [gramEigenSeq]
      by_cases hk : k < p
      · simp only [dite_eq_left hk, Fin.snoc_last]
        exact measurable_selectFirstNonzeroNorm
          (fun X i ↦ gramDeflateCandidate X hk (gramEigenSeq X k) i)
          (fun i ↦ measurable_gramDeflateCandidate hk (fun X ↦ gramEigenSeq X k) ih i)
      · simp only [dite_eq_right hk, Fin.snoc_last]
        exact measurable_const
    · have hcast : ∀ X : Matrix (Fin n) (Fin p) ℝ,
          gramEigenSeq X (k + 1) r.castSucc = gramEigenSeq X k r := fun X ↦ by
        simp only [gramEigenSeq]
        by_cases hk : k < p
        · simp [dite_eq_left hk, Fin.snoc_castSucc]
        · simp [dite_eq_right hk, Fin.snoc_castSucc]
      simp_rw [hcast]
      exact ih r

private lemma gramEigenSeq_spec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    ∀ (k : ℕ), k ≤ p →
      Orthonormal ℝ (gramEigenSeq X k) ∧
      ∀ l : Fin k,
        (Xᵀ * X).toEuclideanLin (gramEigenSeq X k l) =
          (X.singularValue l.1 ^ 2) • gramEigenSeq X k l
  | 0, _ => ⟨orthonormal_iff_ite.2 fun i ↦ i.elim0, fun l ↦ l.elim0⟩
  | k + 1, hk => by
    have hk_lt : k < p := Nat.lt_of_succ_le hk
    obtain ⟨horth_prev, heig_prev⟩ := gramEigenSeq_spec X k (Nat.le_of_succ_le hk)
    let prev := gramEigenSeq X k
    let σk : ℝ := X.singularValue k ^ 2
    let Hgram : Matrix (Fin p) (Fin p) ℝ := Xᵀ * X
    have hHgram_symm : Hgram.IsSymm := by
      change (Xᵀ * X)ᵀ = Xᵀ * X
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hT_symm : Hgram.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hHgram_symm)
    have hadj_gram : ∀ x : EuclideanSpace ℝ (Fin p),
        (Xᵀ * X).toEuclideanLin x = (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin) x := by
      intro x
      have hconj : Xᵀ = Xᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hconj]
      ext a; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    have hex_cand : ∃ i : Fin p, gramDeflateCandidate X hk_lt prev i ≠ 0 := by
      by_contra hall_zero
      push Not at hall_zero
      let E_k := gramEigenspace X ⟨k, hk_lt⟩
      let S_prev := Submodule.span ℝ (Set.range prev)
      have hEk_sub : E_k ≤ S_prev := by
        intro y hy
        have hy_proj : y = ∑ i : Fin p, y.ofLp i •
            E_k.starProjection (EuclideanSpace.single i (1 : ℝ)) := by
          have hy_sum : y = ∑ i : Fin p, y.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          calc y = E_k.starProjection y := (Submodule.starProjection_eq_self_iff.2 hy).symm
            _ = E_k.starProjection (∑ i : Fin p, y.ofLp i • EuclideanSpace.single i (1 : ℝ)) :=
                congrArg E_k.starProjection hy_sum
            _ = ∑ i : Fin p, y.ofLp i • E_k.starProjection (EuclideanSpace.single i (1 : ℝ)) := by
                rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        rw [hy_proj]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        have hi0 := hall_zero i
        dsimp only [gramDeflateCandidate] at hi0
        have heq_proj : E_k.starProjection (EuclideanSpace.single i (1 : ℝ)) =
            ∑ l : Fin k,
              ⟪prev l, E_k.starProjection (EuclideanSpace.single i (1 : ℝ))⟫_ℝ • prev l :=
          sub_eq_zero.1 hi0
        rw [heq_proj]
        exact Submodule.sum_mem _ fun l _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      let b0 := X.toEuclideanLin.rightSingularBasis
      have hdimP : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
      have hb0_eig : ∀ r : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))),
          (Xᵀ * X).toEuclideanLin (b0 r) = (X.singularValue r.1 ^ 2) • b0 r := fun r ↦ by
        rw [hadj_gram, Matrix.singularValue_def]
        exact X.toEuclideanLin.adjoint_comp_self_rightSingularBasis r
      let I_ge : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))) :=
        Finset.univ.filter fun r ↦ σk ≤ X.singularValue r.1 ^ 2
      let W_ge : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := b0.spanIndices (I_ge : Set _)
      let I_le : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))) :=
        Finset.univ.filter fun r ↦ (r : ℕ) ≤ k
      have hIle_sub : I_le ⊆ I_ge := by
        intro r hr
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨Finset.mem_univ r,
          pow_le_pow_left₀ (Matrix.singularValue_nonneg X k)
            (Matrix.singularValue_antitone X hr.2) 2⟩
      have hcard_Ile : k + 1 ≤ I_le.card := by
        have hbij : (Finset.univ : Finset (Fin (k + 1))).card ≤ I_le.card := by
          refine Finset.card_le_card_of_injOn
            (fun j : Fin (k + 1) ↦ (⟨j.1, by rw [hdimP]; exact lt_of_lt_of_le j.2 hk⟩ :
              Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))))
            (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 j.2⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        simpa using hbij
      have hfinrank_Wge : k + 1 ≤ Module.finrank ℝ W_ge := by
        have hfin : Module.finrank ℝ W_ge = I_ge.card := b0.finrank_spanIndices I_ge
        rw [hfin]
        exact hcard_Ile.trans (Finset.card_le_card hIle_sub)
      let I_gt : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))) :=
        Finset.univ.filter fun r ↦ σk < X.singularValue r.1 ^ 2
      have hIgt_lt_k : ∀ r ∈ I_gt, (r : ℕ) < k := by
        intro r hr
        by_contra hge
        have hle := Matrix.singularValue_antitone X (Nat.not_lt.1 hge)
        have hsq := pow_le_pow_left₀ (Matrix.singularValue_nonneg X r.1) hle 2
        have hlt := (Finset.mem_filter.1 hr).2
        dsimp only [σk] at hlt
        linarith
      let L_gt : Finset (Fin k) :=
        Finset.univ.filter fun l : Fin k ↦ σk < X.singularValue l.1 ^ 2
      have hprev_mem_Igt : ∀ l ∈ L_gt, prev l ∈ b0.spanIndices (I_gt : Set _) := by
        intro l hl
        rw [b0.mem_spanIndices_iff]
        intro r hr
        have hr_le : X.singularValue r.1 ^ 2 ≤ σk := by
          by_contra hgt
          exact hr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ r, not_le.1 hgt⟩))
        have hl_gt : σk < X.singularValue l.1 ^ 2 := (Finset.mem_filter.1 hl).2
        have hinner_eq : (X.singularValue l.1 ^ 2) * ⟪b0 r, prev l⟫_ℝ =
            (X.singularValue r.1 ^ 2) * ⟪b0 r, prev l⟫_ℝ := by
          calc (X.singularValue l.1 ^ 2) * ⟪b0 r, prev l⟫_ℝ
              = ⟪b0 r, (Xᵀ * X).toEuclideanLin (prev l)⟫_ℝ := by
                rw [heig_prev l, inner_smul_right]
            _ = ⟪(Xᵀ * X).toEuclideanLin (b0 r), prev l⟫_ℝ := (hT_symm (b0 r) (prev l)).symm
            _ = (X.singularValue r.1 ^ 2) * ⟪b0 r, prev l⟫_ℝ := by
                rw [hb0_eig r, inner_smul_left, RCLike.conj_to_real]
        have hne : X.singularValue l.1 ^ 2 - X.singularValue r.1 ^ 2 ≠ 0 := by linarith
        have hprod0 :
            (X.singularValue l.1 ^ 2 - X.singularValue r.1 ^ 2) * ⟪b0 r, prev l⟫_ℝ = 0 := by
          linarith
        have h0 : ⟪b0 r, prev l⟫_ℝ = 0 := (mul_eq_zero.1 hprod0).resolve_left hne
        simpa [OrthonormalBasis.repr_apply_apply] using h0
      have hIgt_sub_Sprev : b0.spanIndices (I_gt : Set _) ≤ S_prev := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hemp : I_gt = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun r hr ↦ by
            have := hIgt_lt_k r hr; omega
          rw [hemp, Finset.coe_empty, b0.spanIndices_eq_span, Set.image_empty, Submodule.span_empty]
          exact bot_le
        · have hcard_Igt_le : I_gt.card ≤ L_gt.card := by
            refine Finset.card_le_card_of_injOn
              (fun r ↦ if h : (r : ℕ) < k then ⟨r.1, h⟩ else ⟨0, hk_pos⟩)
              (fun r hr ↦ by
                have hlt := hIgt_lt_k r hr
                dsimp only
                rw [dite_eq_left hlt, Finset.mem_coe, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩)
              (fun r₁ hr₁ r₂ hr₂ heq ↦ by
                have h1 := hIgt_lt_k r₁ hr₁
                have h2 := hIgt_lt_k r₂ hr₂
                dsimp only at heq
                rw [dite_eq_left h1, dite_eq_left h2, Fin.ext_iff] at heq
                exact Fin.ext heq)
          let S_Lgt := Submodule.span ℝ (prev '' (L_gt : Set (Fin k)))
          have hSLgt_le_Igt : S_Lgt ≤ b0.spanIndices (I_gt : Set _) :=
            Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hprev_mem_Igt l hl)
          have hlin_indep : LinearIndependent ℝ (fun l : L_gt ↦ prev l.1) :=
            (horth_prev.comp (fun l : L_gt ↦ l.1) Subtype.val_injective).linearIndependent
          have hfinrank_SLgt : Module.finrank ℝ S_Lgt = L_gt.card := by
            have hrange : Set.range (fun l : L_gt ↦ prev l.1) = prev '' (L_gt : Set (Fin k)) := by
              ext x; simp
            rw [show S_Lgt = Submodule.span ℝ (Set.range fun l : L_gt ↦ prev l.1) by rw [hrange],
              finrank_span_eq_card hlin_indep, Fintype.card_coe]
          have hfinrank_Igt : Module.finrank ℝ (b0.spanIndices (I_gt : Set _)) = I_gt.card :=
            b0.finrank_spanIndices I_gt
          have heq_sub : S_Lgt = b0.spanIndices (I_gt : Set _) :=
            Submodule.eq_of_le_of_finrank_le hSLgt_le_Igt
              (by rw [hfinrank_Igt, hfinrank_SLgt]; exact hcard_Igt_le)
          rw [← heq_sub]
          exact Submodule.span_mono (Set.image_subset_range prev _)
      have hWge_le_Sprev : W_ge ≤ S_prev := by
        rw [show W_ge = Submodule.span ℝ (b0 '' (I_ge : Set _)) from b0.spanIndices_eq_span _]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨r, hr, rfl⟩
        have hr_ge : σk ≤ X.singularValue r.1 ^ 2 := (Finset.mem_filter.1 hr).2
        rcases lt_or_eq_of_le hr_ge with hgt | heq_sq
        · exact hIgt_sub_Sprev (b0.mem_spanIndices_of_mem
            (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ r, hgt⟩)))
        · refine hEk_sub ?_
          rw [mem_gramEigenspace_iff, hb0_eig r, ← heq_sq]
      have hfinrank_Sprev : Module.finrank ℝ S_prev ≤ k := by
        have hli := horth_prev.linearIndependent
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hle_dim : Module.finrank ℝ W_ge ≤ Module.finrank ℝ S_prev :=
        Submodule.finrank_mono hWge_le_Sprev
      omega
    obtain ⟨i₀, hi₀_ne, hsel_eq⟩ := selectFirstNonzeroNorm_spec hex_cand
    let cand0 := gramDeflateCandidate X hk_lt prev i₀
    let v_new := selectFirstNonzeroNorm (gramDeflateCandidate X hk_lt prev)
    have hv_new_eq : v_new = (‖cand0‖⁻¹ : ℝ) • cand0 := hsel_eq
    have hcand0_ne : cand0 ≠ 0 := hi₀_ne
    have hcand0_norm_pos : 0 < ‖cand0‖ := norm_pos_iff.2 hcand0_ne
    have hv_new_norm : ‖v_new‖ = 1 := by
      rw [hv_new_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcand0_norm_pos),
        inv_mul_cancel₀ hcand0_norm_pos.ne']
    have hv_new_orth : ∀ l : Fin k, ⟪prev l, v_new⟫_ℝ = 0 := fun l ↦ by
      rw [hv_new_eq, inner_smul_right]
      suffices ⟪prev l, cand0⟫_ℝ = 0 by rw [this, mul_zero]
      dsimp only [cand0, gramDeflateCandidate]
      let y := (gramEigenspace X ⟨k, hk_lt⟩).starProjection (EuclideanSpace.single i₀ (1 : ℝ))
      change ⟪prev l, y - ∑ m : Fin k, ⟪prev m, y⟫_ℝ • prev m⟫_ℝ = 0
      rw [inner_sub_right, inner_sum]
      have hsum : (∑ m : Fin k, ⟪prev l, ⟪prev m, y⟫_ℝ • prev m⟫_ℝ) = ⟪prev l, y⟫_ℝ := by
        rw [Finset.sum_eq_single l]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, horth_prev.1 l, one_pow, mul_one]
        · intro m _ hml
          rw [inner_smul_right, orthonormal_iff_ite.1 horth_prev l m, ite_eq_right hml.symm,
            mul_zero]
        · intro hl_abs; exact absurd (Finset.mem_univ l) hl_abs
      rw [hsum, sub_self]
    have hv_new_eig : (Xᵀ * X).toEuclideanLin v_new = (X.singularValue k ^ 2) • v_new := by
      rw [hv_new_eq, map_smul, smul_comm]
      congr 1
      dsimp only [cand0, gramDeflateCandidate]
      let y := (gramEigenspace X ⟨k, hk_lt⟩).starProjection (EuclideanSpace.single i₀ (1 : ℝ))
      have hy_mem : y ∈ gramEigenspace X ⟨k, hk_lt⟩ :=
        Submodule.starProjection_apply_mem _ _
      have hy_eig : (Xᵀ * X).toEuclideanLin y = (X.singularValue k ^ 2) • y :=
        (mem_gramEigenspace_iff X ⟨k, hk_lt⟩ y).1 hy_mem
      have hprev_orth_Ek : ∀ l : Fin k, X.singularValue l.1 ^ 2 ≠ X.singularValue k ^ 2 →
          ⟪prev l, y⟫_ℝ = 0 := fun l hne ↦ by
        have h1 : (X.singularValue l.1 ^ 2) * ⟪prev l, y⟫_ℝ =
            (X.singularValue k ^ 2) * ⟪prev l, y⟫_ℝ := by
          calc (X.singularValue l.1 ^ 2) * ⟪prev l, y⟫_ℝ
              = ⟪(Xᵀ * X).toEuclideanLin (prev l), y⟫_ℝ := by
                rw [heig_prev l, inner_smul_left, RCLike.conj_to_real]
            _ = ⟪prev l, (Xᵀ * X).toEuclideanLin y⟫_ℝ := hT_symm (prev l) y
            _ = (X.singularValue k ^ 2) * ⟪prev l, y⟫_ℝ := by
                rw [hy_eig, inner_smul_right]
        exact (mul_eq_zero.1 (by linarith :
          (X.singularValue l.1 ^ 2 - X.singularValue k ^ 2) * ⟪prev l, y⟫_ℝ = 0)).resolve_left
          (sub_ne_zero.2 hne)
      change (Xᵀ * X).toEuclideanLin (y - ∑ l : Fin k, ⟪prev l, y⟫_ℝ • prev l) =
        (X.singularValue k ^ 2) • (y - ∑ l : Fin k, ⟪prev l, y⟫_ℝ • prev l)
      rw [map_sub, map_sum, smul_sub, Finset.smul_sum, hy_eig]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hsq_eq : X.singularValue l.1 ^ 2 = X.singularValue k ^ 2
      · rw [map_smul, heig_prev l, hsq_eq, smul_comm]
      · rw [hprev_orth_Ek l hsq_eq, zero_smul, map_zero, smul_zero]
    have hseq_succ : gramEigenSeq X (k + 1) = Fin.snoc prev v_new := by
      simp [gramEigenSeq, dite_eq_left hk_lt, prev, v_new]
    rw [hseq_succ]
    refine ⟨orthonormal_iff_ite.2 fun a b ↦ ?_, fun l ↦ ?_⟩
    · refine a.lastCases ?_ (fun r₁ ↦ ?_)
      · refine b.lastCases ?_ (fun r₂ ↦ ?_)
        · simp [Fin.snoc_last, hv_new_norm]
        · have hne : (Fin.last k : Fin (k + 1)) ≠ r₂.castSucc := (Fin.castSucc_lt_last r₂).ne'
          rw [ite_eq_right hne, Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]
          exact hv_new_orth r₂
      · refine b.lastCases ?_ (fun r₂ ↦ ?_)
        · have hne : r₁.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last r₁).ne
          rw [ite_eq_right hne, Fin.snoc_castSucc, Fin.snoc_last]
          exact hv_new_orth r₁
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact orthonormal_iff_ite.1 horth_prev r₁ r₂
    · refine l.lastCases ?_ (fun r ↦ ?_)
      · simpa [Fin.snoc_last] using hv_new_eig
      · simpa [Fin.snoc_castSucc] using heig_prev r

/-- Borel-measurable canonical `k`-th right singular vector of `X : Matrix (Fin n) (Fin p) ℝ`,
forming an orthonormal eigenbasis of `(Xᵀ * X).toEuclideanLin` with eigenvalues
`X.singularValue k ^ 2`. -/
def measurableRightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    EuclideanSpace ℝ (Fin p) :=
  gramEigenSeq X p k

/-- Borel measurability of `X ↦ measurableRightSingularVec X k`. -/
@[fun_prop]
theorem measurable_measurableRightSingularVec {n p : ℕ} (k : Fin p) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ measurableRightSingularVec X k) :=
  measurable_gramEigenSeq p k

/-- Orthonormality of `measurableRightSingularVec X`. -/
theorem orthonormal_measurableRightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Orthonormal ℝ (measurableRightSingularVec X) :=
  (gramEigenSeq_spec X p le_rfl).1

/-- Unit norm of `measurableRightSingularVec X k`. -/
@[simp] theorem norm_measurableRightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (k : Fin p) :
    ‖measurableRightSingularVec X k‖ = 1 :=
  (orthonormal_measurableRightSingularVec X).1 k

/-- Inner product of two canonical Borel-measurable right singular vectors. -/
theorem inner_measurableRightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j k : Fin p) :
    ⟪measurableRightSingularVec X j, measurableRightSingularVec X k⟫_ℝ =
      if j = k then 1 else 0 :=
  orthonormal_iff_ite.1 (orthonormal_measurableRightSingularVec X) j k

/-- `measurableRightSingularVec X k` is an eigenvector of `(Xᵀ * X).toEuclideanLin` with
eigenvalue `X.singularValue k ^ 2`. -/
theorem transpose_mul_self_toEuclideanLin_measurableRightSingularVec {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    (Xᵀ * X).toEuclideanLin (measurableRightSingularVec X k) =
      (X.singularValue k ^ 2) • measurableRightSingularVec X k :=
  (gramEigenSeq_spec X p le_rfl).2 k

/-- `X.toEuclideanLin` stretches `measurableRightSingularVec X k` by `X.singularValue k`. -/
theorem norm_toEuclideanLin_measurableRightSingularVec {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    ‖X.toEuclideanLin (measurableRightSingularVec X k)‖ = X.singularValue k := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.singularValue_nonneg X k)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
  have hadj : (LinearMap.adjoint X.toEuclideanLin)
      (X.toEuclideanLin (measurableRightSingularVec X k)) =
      (Xᵀ * X).toEuclideanLin (measurableRightSingularVec X k) := by
    have hconj : Xᵀ = Xᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hconj]
    ext a; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [hadj, transpose_mul_self_toEuclideanLin_measurableRightSingularVec, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_measurableRightSingularVec,
    one_pow, mul_one]

/-- `OrthonormalBasis` of `EuclideanSpace ℝ (Fin p)` formed by `measurableRightSingularVec X`. -/
def orthonormalBasis_measurableRightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  OrthonormalBasis.mk (orthonormal_measurableRightSingularVec X) (by
    have hli := (orthonormal_measurableRightSingularVec X).linearIndependent
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (measurableRightSingularVec X))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (Submodule.eq_top_of_finrank_eq hfin).ge)

/-- Evaluation of `orthonormalBasis_measurableRightSingularVec X`. -/
@[simp] theorem orthonormalBasis_measurableRightSingularVec_apply {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    orthonormalBasis_measurableRightSingularVec X k = measurableRightSingularVec X k := by
  simp [orthonormalBasis_measurableRightSingularVec]

/-- The `0`-th coordinate of the leading canonical right singular vector
`measurableRightSingularVec X ⟨0, hp⟩` is always nonnegative. -/
theorem measurableRightSingularVec_zero_coord_zero_nonneg {n p : ℕ} (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ (measurableRightSingularVec X ⟨0, hp⟩).ofLp ⟨0, hp⟩ := by
  have heq : measurableRightSingularVec X ⟨0, hp⟩ =
      selectFirstNonzeroNorm (gramDeflateCandidate X hp (gramEigenSeq X 0)) := by
    have hstep : ∀ (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ p),
        gramEigenSeq X m ⟨0, hm⟩ = gramEigenSeq X 1 ⟨0, Nat.zero_lt_one⟩ := by
      intro m hm hmp
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ t ht ih =>
        have ht_lt : t < p := Nat.lt_of_succ_le hmp
        have heq0 : (⟨0, Nat.lt_succ_of_lt ht⟩ : Fin (t + 1)) =
            (⟨0, ht⟩ : Fin t).castSucc := rfl
        rw [heq0]
        change gramEigenSeq X (t + 1) _ = _
        have hseq : gramEigenSeq X (t + 1) =
            Fin.snoc (gramEigenSeq X t)
              (selectFirstNonzeroNorm (gramDeflateCandidate X ht_lt (gramEigenSeq X t))) := by
          simp [gramEigenSeq, dite_eq_left ht_lt]
        rw [hseq, Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hmp)
    rw [measurableRightSingularVec, hstep p hp le_rfl]
    simp only [gramEigenSeq, dite_eq_left hp]
    exact Fin.snoc_last _ _
  rw [heq]
  let cand := gramDeflateCandidate X hp (gramEigenSeq X 0)
  have hcand_eq : ∀ i : Fin p, cand i =
      (gramEigenspace X ⟨0, hp⟩).starProjection (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    simp [cand, gramDeflateCandidate]
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  have haux_zero : selectFirstNonzeroNorm cand =
      let v := cand ⟨0, hp⟩
      if v ≠ 0 then (‖v‖⁻¹ : ℝ) • v else selectFirstNonzeroAux cand p' := by
    rw [selectFirstNonzeroNorm]
    conv_lhs => arg 2; rw [hp']
    simp only [selectFirstNonzeroAux]
    have heq_idx : p - (p' + 1) < p := by omega
    have hfin0 : (⟨p - (p' + 1), heq_idx⟩ : Fin p) = ⟨0, hp⟩ := Fin.ext (by simp [hp'])
    rw [dite_eq_left heq_idx, hfin0]
  rw [haux_zero]
  by_cases hv : cand ⟨0, hp⟩ ≠ 0
  · rw [ite_eq_left hv, PiLp.smul_apply, smul_eq_mul]
    have hnorm_pos : 0 < ‖cand ⟨0, hp⟩‖ := norm_pos_iff.2 hv
    have hcoord_eq : (cand ⟨0, hp⟩).ofLp ⟨0, hp⟩ =
        ⟪EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ), cand ⟨0, hp⟩⟫_ℝ := by
      simp [PiLp.inner_apply, PiLp.single_apply]
    have hproj_sq : ⟪EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ), cand ⟨0, hp⟩⟫_ℝ =
        ‖cand ⟨0, hp⟩‖ ^ 2 := by
      rw [hcand_eq ⟨0, hp⟩, ← real_inner_self_eq_norm_sq]
      let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)
      let K := gramEigenspace X ⟨0, hp⟩
      have horth : ⟪K.starProjection e0, e0 - K.starProjection e0⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal K (e0 - K.starProjection e0)).1
          (Submodule.sub_starProjection_mem_orthogonal e0) _
          (Submodule.starProjection_apply_mem K e0)
      rw [inner_sub_right] at horth
      change ⟪e0, K.starProjection e0⟫_ℝ = ⟪K.starProjection e0, K.starProjection e0⟫_ℝ
      rw [real_inner_comm]
      linarith
    rw [hcoord_eq, hproj_sq]
    positivity
  · rw [ite_eq_right hv]
    have h0_proj : (gramEigenspace X ⟨0, hp⟩).starProjection
        (EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ)) = 0 := by
      simpa [hcand_eq ⟨0, hp⟩] using hv
    have haux_orth : ∀ m : ℕ, selectFirstNonzeroAux cand m ∈ gramEigenspace X ⟨0, hp⟩ := by
      intro m
      induction m with
      | zero => simp [selectFirstNonzeroAux]
      | succ m ih =>
        simp only [selectFirstNonzeroAux]
        split_ifs
        · refine Submodule.smul_mem _ _ ?_
          rw [hcand_eq]
          exact Submodule.starProjection_apply_mem _ _
        · exact ih
        · exact ih
    have hmem := haux_orth p'
    have hcoord0 : (selectFirstNonzeroAux cand p').ofLp ⟨0, hp⟩ =
        ⟪EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ), selectFirstNonzeroAux cand p'⟫_ℝ := by
      simp [PiLp.inner_apply, PiLp.single_apply]
    have horth_e0 : EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ) ∈
        (gramEigenspace X ⟨0, hp⟩)ᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff (K := gramEigenspace X ⟨0, hp⟩)).1 h0_proj
    rw [hcoord0, real_inner_comm,
      (Submodule.mem_orthogonal (gramEigenspace X ⟨0, hp⟩) _).1 horth_e0 _ hmem]

/-- Deterministic finite list argmin starting from fallback `d₀ : β`: scans `l : List β` left to
right and keeps the first element attaining the minimum score. -/
def listArgmin {α β : Type*} (score : α → β → ℝ) (d₀ : β) (l : List β) (a : α) : β :=
  l.foldl (fun cur b ↦ if score a b < score a cur then b else cur) d₀

theorem listArgmin_mem {α β : Type*} (score : α → β → ℝ) (d₀ : β) (l : List β) (a : α)
    (hd : d₀ ∈ l) : listArgmin score d₀ l a ∈ l := by
  have hfold : ∀ (m : List β) (acc : β), acc ∈ l → (∀ x ∈ m, x ∈ l) →
      m.foldl (fun cur b ↦ if score a b < score a cur then b else cur) acc ∈ l := by
    intro m acc hacc hm
    induction m generalizing acc with
    | nil => exact hacc
    | cons b bs ih =>
      refine ih _ ?_ (fun x hx ↦ hm x (List.mem_cons_of_mem b hx))
      dsimp only
      split_ifs
      · exact hm b List.mem_cons_self
      · exact hacc
  exact hfold l d₀ hd fun x hx ↦ hx

theorem listArgmin_le {α β : Type*} (score : α → β → ℝ) (d₀ : β) (l : List β) (a : α) :
    score a (listArgmin score d₀ l a) ≤ score a d₀ ∧
      ∀ b ∈ l, score a (listArgmin score d₀ l a) ≤ score a b := by
  have hfold : ∀ (m : List β) (acc : β),
      let res := m.foldl (fun cur b ↦ if score a b < score a cur then b else cur) acc
      score a res ≤ score a acc ∧ ∀ b ∈ m, score a res ≤ score a b := by
    intro m acc
    induction m generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons x xs ih =>
      dsimp only
      rw [List.foldl_cons]
      let acc' := if score a x < score a acc then x else acc
      obtain ⟨hacc', hxs⟩ := ih acc'
      have hmin_acc : score a acc' ≤ score a acc ∧ score a acc' ≤ score a x := by
        dsimp only [acc']
        split_ifs with h
        · exact ⟨h.le, le_rfl⟩
        · exact ⟨le_rfl, not_lt.1 h⟩
      refine ⟨hacc'.trans hmin_acc.1, fun b hb ↦ ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hacc'.trans hmin_acc.2
      · exact hxs b hb'
  exact hfold l d₀

theorem measurable_listArgmin {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (score : α → β → ℝ) (hscore : ∀ b : β, Measurable (fun a ↦ score a b))
    (f : α → β → γ) (hf : ∀ b : β, Measurable (fun a ↦ f a b))
    (d₀ : β) (l : List β) :
    Measurable (fun a ↦ f a (listArgmin score d₀ l a)) := by
  suffices h : ∀ (m : List β) (g : α → β),
      Measurable (fun a ↦ score a (g a)) →
      Measurable (fun a ↦ f a (g a)) →
      Measurable (fun a ↦ f a (m.foldl (fun cur b ↦ if score a b < score a cur then b else cur)
        (g a))) ∧
      Measurable (fun a ↦ score a (m.foldl (fun cur b ↦ if score a b < score a cur then b else cur)
        (g a))) from
    (h l (fun _ ↦ d₀) (hscore d₀) (hf d₀)).1
  intro m
  induction m with
  | nil => intro g hg_sc hg_f; exact ⟨hg_f, hg_sc⟩
  | cons b bs ih =>
    intro g hg_sc hg_f
    let g' : α → β := fun a ↦ if score a b < score a (g a) then b else g a
    have hset : MeasurableSet {a : α | score a b < score a (g a)} :=
      measurableSet_lt (hscore b) hg_sc
    have hg'_sc : Measurable (fun a ↦ score a (g' a)) := by
      have hfun : (fun a ↦ score a (g' a)) =
          fun a ↦ if score a b < score a (g a) then score a b else score a (g a) := by
        ext a; dsimp only [g']; split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hset (hscore b) hg_sc
    have hg'_f : Measurable (fun a ↦ f a (g' a)) := by
      have hfun : (fun a ↦ f a (g' a)) =
          fun a ↦ if score a b < score a (g a) then f a b else f a (g a) := by
        ext a; dsimp only [g']; split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hset (hf b) hg_f
    simpa [List.foldl_cons, g'] using ih g' hg'_sc hg'_f

/-- Deterministic filtered finite list argmin selecting over `l : List β` restricted to elements
satisfying `pred a b`. Returns `d₀` only if no element of `l` satisfies `pred a b`. -/
def listFilteredArgmin {α β : Type*} (pred : α → β → Prop) [∀ a b, Decidable (pred a b)]
    (score : α → β → ℝ) (d₀ : β) (l : List β) (a : α) : β :=
  (l.foldl (fun acc b ↦
    if pred a b then
      match acc with
      | none => some b
      | some c => if score a b < score a c then some b else some c
    else acc) none).getD d₀

theorem listFilteredArgmin_spec {α β : Type*} (pred : α → β → Prop)
    [∀ a b, Decidable (pred a b)] (score : α → β → ℝ) (d₀ : β) (l : List β) (a : α)
    (hex : ∃ b ∈ l, pred a b) :
    let res := listFilteredArgmin pred score d₀ l a
    res ∈ l ∧ pred a res ∧ ∀ b ∈ l, pred a b → score a res ≤ score a b := by
  let step : Option β → β → Option β := fun acc b ↦
    if pred a b then
      match acc with
      | none => some b
      | some c => if score a b < score a c then some b else some c
    else acc
  have hfold : ∀ (m : List β) (acc : Option β),
      (∀ c, acc = some c → c ∈ l ∧ pred a c) →
      (∀ x ∈ m, x ∈ l) →
      (∀ c, m.foldl step acc = some c →
        c ∈ l ∧ pred a c ∧ (∀ d, acc = some d → score a c ≤ score a d) ∧
          ∀ b ∈ m, pred a b → score a c ≤ score a b) ∧
      (acc ≠ none ∨ (∃ b ∈ m, pred a b) → (m.foldl step acc).isSome) := by
    intro m acc hacc hm
    induction m generalizing acc with
    | nil =>
      refine ⟨fun c hc ↦ ⟨(hacc c hc).1, (hacc c hc).2, fun d hd ↦ ?_,
        fun _ h ↦ absurd h List.not_mem_nil⟩, ?_⟩
      · rw [List.foldl_nil] at hc
        rw [hd] at hc; cases hc; exact le_rfl
      · rintro (hne | ⟨_, h, _⟩)
        · cases acc with
          | none => exact absurd rfl hne
          | some _ => rfl
        · exact absurd h List.not_mem_nil
    | cons x xs ih =>
      rw [List.foldl_cons]
      have hx_in : x ∈ l := hm x List.mem_cons_self
      have hxs_in : ∀ y ∈ xs, y ∈ l := fun y hy ↦ hm y (List.mem_cons_of_mem x hy)
      have hstep_acc : ∀ c, step acc x = some c → c ∈ l ∧ pred a c := by
        intro c hc
        dsimp only [step] at hc
        split_ifs at hc with hpx
        · cases acc with
          | none => cases hc; exact ⟨hx_in, hpx⟩
          | some d =>
            dsimp only at hc
            split_ifs at hc <;> cases hc
            · exact ⟨hx_in, hpx⟩
            · exact hacc _ rfl
        · exact hacc c hc
      obtain ⟨ih1, ih2⟩ := ih (step acc x) hstep_acc hxs_in
      refine ⟨fun c hc ↦ ?_, fun hcond ↦ ?_⟩
      · obtain ⟨hc_in, hc_p, hc_acc', hc_xs⟩ := ih1 c hc
        refine ⟨hc_in, hc_p, fun d hd ↦ ?_, fun b hb hpb ↦ ?_⟩
        · have hstep_eq : step acc x = some d ∨
              (pred a x ∧ ∃ d', acc = some d' ∧ score a x < score a d' ∧ step acc x = some x) := by
            dsimp only [step]
            rw [hd]
            by_cases hpx : pred a x
            · rw [ite_eq_left hpx]
              dsimp only
              by_cases hlt : score a x < score a d
              · right; refine ⟨hpx, d, rfl, hlt, ?_⟩; rw [ite_eq_left hlt]
              · left; rw [ite_eq_right hlt]
            · left; rw [ite_eq_right hpx]
          rcases hstep_eq with hs | ⟨_, d', hd', hlt, hs⟩
          · exact hc_acc' d hs
          · have hd_eq : d' = d := Option.some.inj (hd'.symm.trans hd)
            exact (hc_acc' x hs).trans (hd_eq ▸ hlt.le)
        · rcases List.mem_cons.1 hb with rfl | hb'
          · have hstep_le : ∃ y, step acc b = some y ∧ score a y ≤ score a b := by
              dsimp only [step]
              rw [ite_eq_left hpb]
              cases acc with
              | none => exact ⟨b, rfl, le_rfl⟩
              | some d =>
                dsimp only
                by_cases hlt : score a b < score a d
                · exact ⟨b, ite_eq_left hlt, le_rfl⟩
                · exact ⟨d, ite_eq_right hlt, not_lt.1 hlt⟩
            obtain ⟨y, hy, hy_le⟩ := hstep_le
            exact (hc_acc' y hy).trans hy_le
          · exact hc_xs b hb' hpb
      · refine ih2 ?_
        rcases hcond with hne | ⟨b, hb, hpb⟩
        · left
          dsimp only [step]
          split_ifs
          · cases acc with
            | none => simp
            | some d => dsimp only; split_ifs <;> simp
          · exact hne
        · rcases List.mem_cons.1 hb with rfl | hb'
          · left
            dsimp only [step]
            rw [ite_eq_left hpb]
            cases acc with
            | none => simp
            | some d => dsimp only; split_ifs <;> simp
          · right; exact ⟨b, hb', hpb⟩
  obtain ⟨h1, h2⟩ := hfold l none (fun _ h ↦ by cases h) (fun x hx ↦ hx)
  have hsome : (l.foldl step none).isSome := h2 (Or.inr hex)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hc_in, hc_p, _, hc_min⟩ := h1 c hc
  have hres : listFilteredArgmin pred score d₀ l a = c := by
    simp only [listFilteredArgmin]
    change (l.foldl step none).getD d₀ = c
    rw [hc]; rfl
  rw [hres]
  exact ⟨hc_in, hc_p, hc_min⟩

theorem listFilteredArgmin_congr {α₁ α₂ β : Type*} (pred₁ : α₁ → β → Prop)
    [∀ a b, Decidable (pred₁ a b)] (pred₂ : α₂ → β → Prop) [∀ a b, Decidable (pred₂ a b)]
    (score₁ : α₁ → β → ℝ) (score₂ : α₂ → β → ℝ) (d₀ : β) (l : List β) (a₁ : α₁) (a₂ : α₂)
    (hpred : ∀ b ∈ l, pred₁ a₁ b ↔ pred₂ a₂ b) (hscore : ∀ b ∈ l, score₁ a₁ b = score₂ a₂ b) :
    listFilteredArgmin pred₁ score₁ d₀ l a₁ = listFilteredArgmin pred₂ score₂ d₀ l a₂ := by
  let step₁ := fun acc b ↦
    if pred₁ a₁ b then
      match acc with
      | none => some b
      | some c => if score₁ a₁ b < score₁ a₁ c then some b else some c
    else acc
  let step₂ := fun acc b ↦
    if pred₂ a₂ b then
      match acc with
      | none => some b
      | some c => if score₂ a₂ b < score₂ a₂ c then some b else some c
    else acc
  suffices h : ∀ (m : List β) (acc : Option β),
      (∀ c, acc = some c → c ∈ l) → (∀ b ∈ m, b ∈ l) → m.foldl step₁ acc = m.foldl step₂ acc by
    dsimp only [listFilteredArgmin]
    exact congrArg (Option.getD · d₀) (h l none (fun _ h ↦ by cases h) fun _ h ↦ h)
  intro m
  induction m with
  | nil => intro acc _ _; rfl
  | cons b bs ih =>
    intro acc hacc hm
    rw [List.foldl_cons, List.foldl_cons]
    have hb : b ∈ l := hm b List.mem_cons_self
    have hstep_eq : step₁ acc b = step₂ acc b := by
      dsimp only [step₁, step₂]
      by_cases hpb₁ : pred₁ a₁ b
      · have hpb₂ : pred₂ a₂ b := (hpred b hb).1 hpb₁
        rw [ite_eq_left hpb₁, ite_eq_left hpb₂]
        cases acc with
        | none => rfl
        | some c =>
          have hc : c ∈ l := hacc c rfl
          dsimp only; rw [hscore b hb, hscore c hc]
      · have hpb₂ : ¬ pred₂ a₂ b := fun h ↦ hpb₁ ((hpred b hb).2 h)
        rw [ite_eq_right hpb₁, ite_eq_right hpb₂]
    rw [hstep_eq]
    refine ih _ (fun c hc ↦ ?_) fun x hx ↦ hm x (List.mem_cons_of_mem b hx)
    dsimp only [step₂] at hc
    split_ifs at hc
    · cases acc with
      | none => cases hc; exact hb
      | some d =>
        dsimp only at hc
        split_ifs at hc <;> cases hc
        · exact hb
        · exact hacc _ rfl
    · exact hacc c hc

theorem measurable_listFilteredArgmin {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (pred : α → β → Prop) [∀ a b, Decidable (pred a b)]
    (hpred : ∀ b : β, MeasurableSet {a : α | pred a b})
    (score : α → β → ℝ) (hscore : ∀ b : β, Measurable (fun a ↦ score a b))
    (f : α → β → γ) (hf : ∀ b : β, Measurable (fun a ↦ f a b))
    (d₀ : β) (l : List β) :
    Measurable (fun a ↦ f a (listFilteredArgmin pred score d₀ l a)) := by
  let step : α → Option β → β → Option β := fun a acc b ↦
    if pred a b then
      match acc with
      | none => some b
      | some c => if score a b < score a c then some b else some c
    else acc
  let optVal : α → Option β → ℝ := fun a o ↦ match o with | none => 0 | some b => score a b
  let optF : α → Option β → γ := fun a o ↦ match o with | none => f a d₀ | some b => f a b
  suffices h : ∀ (m : List β) (g : α → Option β),
      MeasurableSet {a : α | g a = none} →
      Measurable (fun a ↦ optVal a (g a)) →
      Measurable (fun a ↦ optF a (g a)) →
      Measurable (fun a ↦ optF a (m.foldl (step a) (g a))) by
    have hnone_set : MeasurableSet {a : α | (none : Option β) = none} := by simp
    have hget : (fun a ↦ f a (listFilteredArgmin pred score d₀ l a)) =
        fun a ↦ optF a (l.foldl (step a) none) := by
      ext a
      dsimp only [listFilteredArgmin, step]
      cases l.foldl (step a) none <;> rfl
    rw [hget]
    exact h l (fun _ ↦ none) hnone_set measurable_const (hf d₀)
  intro m
  induction m with
  | nil => intro g _ _ hg_f; exact hg_f
  | cons b bs ih =>
    intro g hg_none hg_val hg_f
    let g' : α → Option β := fun a ↦ step a (g a) b
    have hg'_none : MeasurableSet {a : α | g' a = none} := by
      have heq : {a : α | g' a = none} = {a : α | ¬ pred a b} ∩ {a : α | g a = none} := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, g', step]
        split_ifs with hp
        · cases g a with
          | none => simp [hp]
          | some c => dsimp only; split_ifs <;> simp [hp]
        · simp [hp]
      rw [heq]
      exact (hpred b).compl.inter hg_none
    have hg'_val : Measurable (fun a ↦ optVal a (g' a)) := by
      have hset_lt : MeasurableSet {a : α | g a = none ∨ score a b < optVal a (g a)} :=
        hg_none.union (measurableSet_lt (hscore b) hg_val)
      have hfun : (fun a ↦ optVal a (g' a)) = fun a ↦
          if pred a b then
            if g a = none ∨ score a b < optVal a (g a) then score a b else optVal a (g a)
          else optVal a (g a) := by
        ext a
        dsimp only [g', step, optVal]
        by_cases hpa : pred a b
        · rw [ite_eq_left hpa, ite_eq_left hpa]
          cases hg : g a with
          | none => simp
          | some c =>
            dsimp only
            by_cases hlt : score a b < score a c
            · rw [ite_eq_left hlt, ite_eq_left (Or.inr hlt)]
            · rw [ite_eq_right hlt, ite_eq_right (by push Not; exact ⟨by simp, not_lt.1 hlt⟩)]
        · rw [ite_eq_right hpa, ite_eq_right hpa]
      rw [hfun]
      exact Measurable.ite (hpred b) (Measurable.ite hset_lt (hscore b) hg_val) hg_val
    have hg'_f : Measurable (fun a ↦ optF a (g' a)) := by
      have hset_lt : MeasurableSet {a : α | g a = none ∨ score a b < optVal a (g a)} :=
        hg_none.union (measurableSet_lt (hscore b) hg_val)
      have hfun : (fun a ↦ optF a (g' a)) = fun a ↦
          if pred a b then
            if g a = none ∨ score a b < optVal a (g a) then f a b else optF a (g a)
          else optF a (g a) := by
        ext a
        dsimp only [g', step, optF, optVal]
        by_cases hpa : pred a b
        · rw [ite_eq_left hpa, ite_eq_left hpa]
          cases hg : g a with
          | none => simp
          | some c =>
            dsimp only
            by_cases hlt : score a b < score a c
            · rw [ite_eq_left hlt, ite_eq_left (Or.inr hlt)]
            · rw [ite_eq_right hlt, ite_eq_right (by push Not; exact ⟨by simp, not_lt.1 hlt⟩)]
        · rw [ite_eq_right hpa, ite_eq_right hpa]
      rw [hfun]
      exact Measurable.ite (hpred b) (Measurable.ite hset_lt (hf b) hg_f) hg_f
    simpa [List.foldl_cons, g'] using ih g' hg'_none hg'_val hg'_f

/-- Deterministic finite list of scalar candidate breakpoints (`0` and `M i j / (uᵢ vⱼ)`) for
piecewise-linear rank-one `L₁` scalar minimization `d ↦ ∑ i j, |M i j - d * uᵢ * vⱼ|`. -/
def rankOneL1Candidates {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) : List ℝ :=
  0 :: ((List.finRange n).flatMap fun i ↦
    (List.finRange p).map fun j ↦ M i j / (u.ofLp i * v.ofLp j))

/-- Deterministic global minimizer `d₀` of `d ↦ ∑ i j, |M i j - d * uᵢ * vⱼ|`, chosen from
`rankOneL1Candidates M u v` via `listArgmin`. -/
def rankOneL1Argmin {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  listArgmin (fun _ d ↦ ∑ i : Fin n, ∑ j : Fin p, |M i j - d * (u.ofLp i * v.ofLp j)|)
    0 (rankOneL1Candidates M u v) ()

theorem measurable_rankOneL1Argmin {α : Type*} [MeasurableSpace α] {n p : ℕ}
    (M : α → Matrix (Fin n) (Fin p) ℝ) (hM : Measurable M)
    (u : α → EuclideanSpace ℝ (Fin n)) (hu : Measurable u)
    (v : α → EuclideanSpace ℝ (Fin p)) (hv : Measurable v) :
    Measurable (fun a ↦ rankOneL1Argmin (M a) (u a) (v a)) := by
  let idxList : List (Option (Fin n × Fin p)) :=
    none :: ((List.finRange n).flatMap fun i ↦
      (List.finRange p).map fun j ↦ some (i, j))
  let candVal : α → Option (Fin n × Fin p) → ℝ := fun a o ↦ match o with
    | none => 0
    | some (i, j) => M a i j / ((u a).ofLp i * (v a).ofLp j)
  let score : α → Option (Fin n × Fin p) → ℝ := fun a o ↦
    ∑ i : Fin n, ∑ j : Fin p, |M a i j - candVal a o * ((u a).ofLp i * (v a).ofLp j)|
  have hcand_meas : ∀ o, Measurable (fun a ↦ candVal a o) := fun o ↦ by
    cases o with
    | none => exact measurable_const
    | some q =>
      have hm_ij : Measurable (fun a ↦ M a q.1 q.2) :=
        (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp hM)
      have hu_i : Measurable (fun a ↦ (u a).ofLp q.1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) q.1).measurable.comp hu
      have hv_j : Measurable (fun a ↦ (v a).ofLp q.2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) q.2).measurable.comp hv
      exact hm_ij.div (hu_i.mul hv_j)
  have hscore_meas : ∀ o, Measurable (fun a ↦ score a o) := fun o ↦ by
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hm_ij : Measurable (fun a ↦ M a i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)
    have hu_i : Measurable (fun a ↦ (u a).ofLp i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hu
    have hv_j : Measurable (fun a ↦ (v a).ofLp j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp hv
    exact continuous_abs.measurable.comp (hm_ij.sub ((hcand_meas o).mul (hu_i.mul hv_j)))
  have heq : (fun a ↦ rankOneL1Argmin (M a) (u a) (v a)) =
      fun a ↦ candVal a (listArgmin score none idxList a) := by
    ext a
    dsimp only [rankOneL1Argmin, listArgmin]
    have hfold : ∀ (m : List (Fin n × Fin p)) (acc : Option (Fin n × Fin p)),
        candVal a (m.foldl (fun cur q ↦ if score a (some q) < score a cur then some q else cur)
          acc) =
        (m.map (fun q ↦ candVal a (some q))).foldl
          (fun cur d ↦ if (∑ i : Fin n, ∑ j : Fin p,
              |M a i j - d * ((u a).ofLp i * (v a).ofLp j)|) <
            (∑ i : Fin n, ∑ j : Fin p,
              |M a i j - cur * ((u a).ofLp i * (v a).ofLp j)|) then d else cur)
          (candVal a acc) := by
      intro m acc
      induction m generalizing acc with
      | nil => rfl
      | cons q qs ih =>
        rw [List.map_cons, List.foldl_cons, List.foldl_cons]
        dsimp only [score]
        split_ifs <;> exact ih _
    have hmap : rankOneL1Candidates (M a) (u a) (v a) =
        0 :: (((List.finRange n).flatMap fun i ↦
          (List.finRange p).map fun j ↦ (i, j)).map fun q ↦ candVal a (some q)) := by
      simp [rankOneL1Candidates, List.map_flatMap, List.map_map, Function.comp_def, candVal]
    rw [hmap]
    simp only [List.foldl_cons]
    have hidx : idxList = none ::
        (((List.finRange n).flatMap fun i ↦ (List.finRange p).map fun j ↦ (i, j)).map some) := by
      simp [idxList, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hidx, List.foldl_cons]
    have hstep_map : ∀ (ms : List (Fin n × Fin p)) (acc : Option (Fin n × Fin p)),
        (ms.map some).foldl (fun cur o ↦ if score a o < score a cur then o else cur) acc =
        ms.foldl (fun cur q ↦ if score a (some q) < score a cur then some q else cur) acc := by
      intro ms acc
      induction ms generalizing acc with
      | nil => rfl
      | cons q qs ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons]; exact ih _
    rw [hstep_map, hfold]
    simp [candVal]
  rw [heq]
  exact measurable_listArgmin score hscore_meas candVal hcand_meas none idxList

private lemma l1_sum_affine_on_no_breakpoint {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p))
    {l r : ℝ}
    (hno : ∀ (i : Fin n) (j : Fin p), u.ofLp i * v.ofLp j ≠ 0 →
      ¬ (l < M i j / (u.ofLp i * v.ofLp j) ∧ M i j / (u.ofLp i * v.ofLp j) < r)) :
    ∃ a b : ℝ, ∀ d ∈ Set.Icc l r,
      (∑ i : Fin n, ∑ j : Fin p, |M i j - d * (u.ofLp i * v.ofLp j)|) = a * d + b := by
  let φ_ij : Fin n → Fin p → ℝ → ℝ := fun i j d ↦ |M i j - d * (u.ofLp i * v.ofLp j)|
  have hterm : ∀ i j, ∃ a b : ℝ, ∀ d ∈ Set.Icc l r, φ_ij i j d = a * d + b := by
    intro i j
    by_cases hc : u.ofLp i * v.ofLp j = 0
    · refine ⟨0, |M i j|, fun d _ ↦ by simp [φ_ij, hc]⟩
    · let d0 : ℝ := M i j / (u.ofLp i * v.ofLp j)
      have hd0 : d0 ≤ l ∨ r ≤ d0 := by
        have h := hno i j hc
        by_contra hnot
        push Not at hnot
        exact h hnot
      have hfactor : ∀ d : ℝ, M i j - d * (u.ofLp i * v.ofLp j) =
          (u.ofLp i * v.ofLp j) * (d0 - d) := fun d ↦ by
        dsimp [d0]; rw [mul_sub, mul_div_cancel₀ _ hc, mul_comm d]
      rcases hd0 with hd_le | hd_ge
      · have hsgn : ∀ d ∈ Set.Icc l r, |d0 - d| = d - d0 := fun d hd ↦ by
          rw [abs_of_nonpos (by linarith [hd.1])]; ring
        rcases le_total 0 (u.ofLp i * v.ofLp j) with hc_nn | hc_np
        · refine ⟨u.ofLp i * v.ofLp j, -(u.ofLp i * v.ofLp j) * d0, fun d hd ↦ ?_⟩
          dsimp [φ_ij]; rw [hfactor d, abs_mul, abs_of_nonneg hc_nn, hsgn d hd]; ring
        · refine ⟨-(u.ofLp i * v.ofLp j), (u.ofLp i * v.ofLp j) * d0, fun d hd ↦ ?_⟩
          dsimp [φ_ij]; rw [hfactor d, abs_mul, abs_of_nonpos hc_np, hsgn d hd]; ring
      · have hsgn : ∀ d ∈ Set.Icc l r, |d0 - d| = d0 - d := fun d hd ↦
          abs_of_nonneg (by linarith [hd.2])
        rcases le_total 0 (u.ofLp i * v.ofLp j) with hc_nn | hc_np
        · refine ⟨-(u.ofLp i * v.ofLp j), (u.ofLp i * v.ofLp j) * d0, fun d hd ↦ ?_⟩
          dsimp [φ_ij]; rw [hfactor d, abs_mul, abs_of_nonneg hc_nn, hsgn d hd]; ring
        · refine ⟨u.ofLp i * v.ofLp j, -(u.ofLp i * v.ofLp j) * d0, fun d hd ↦ ?_⟩
          dsimp [φ_ij]; rw [hfactor d, abs_mul, abs_of_nonpos hc_np, hsgn d hd]; ring
  choose a b hab using hterm
  refine ⟨∑ i : Fin n, ∑ j : Fin p, a i j, ∑ i : Fin n, ∑ j : Fin p, b i j, fun d hd ↦ ?_⟩
  have hsum : ∀ d ∈ Set.Icc l r,
      (∑ i : Fin n, ∑ j : Fin p, φ_ij i j d) =
        ∑ i : Fin n, ∑ j : Fin p, (a i j * d + b i j) := fun d hd ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hab i j d hd
  have hcalc := hsum d hd
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hcalc
  exact hcalc

theorem rankOneL1Argmin_isMin {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p))
    (hex : ∃ d₀ : ℝ, ∀ d : ℝ,
      (∑ i : Fin n, ∑ j : Fin p, |M i j - d₀ * (u.ofLp i * v.ofLp j)|) ≤
        (∑ i : Fin n, ∑ j : Fin p, |M i j - d * (u.ofLp i * v.ofLp j)|)) :
    ∀ d : ℝ,
      (∑ i : Fin n, ∑ j : Fin p,
          |M i j - rankOneL1Argmin M u v * (u.ofLp i * v.ofLp j)|) ≤
        (∑ i : Fin n, ∑ j : Fin p, |M i j - d * (u.ofLp i * v.ofLp j)|) := by
  let φ : ℝ → ℝ := fun d ↦ ∑ i : Fin n, ∑ j : Fin p, |M i j - d * (u.ofLp i * v.ofLp j)|
  have hargmin_le : ∀ c ∈ rankOneL1Candidates M u v, φ (rankOneL1Argmin M u v) ≤ φ c :=
    (listArgmin_le (fun (_ : Unit) d ↦ φ d) 0 (rankOneL1Candidates M u v) ()).2
  obtain ⟨d₀, hd₀_min⟩ := hex
  let bps : Finset ℝ := (rankOneL1Candidates M u v).toFinset
  have h0_bps : (0 : ℝ) ∈ bps := List.mem_toFinset.2 List.mem_cons_self
  have hbp_in : ∀ (i : Fin n) (j : Fin p),
      M i j / (u.ofLp i * v.ofLp j) ∈ rankOneL1Candidates M u v := fun i j ↦ by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
      List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
  have hbps_ne : bps.Nonempty := ⟨0, h0_bps⟩
  have hcand_min : ∃ c ∈ rankOneL1Candidates M u v, φ c ≤ φ d₀ := by
    let B_le : Finset ℝ := bps.filter fun b ↦ b ≤ d₀
    let B_ge : Finset ℝ := bps.filter fun b ↦ d₀ ≤ b
    by_cases hd0_mem : d₀ ∈ bps
    · exact ⟨d₀, List.mem_toFinset.1 hd0_mem, le_rfl⟩
    · by_cases hle_ne : B_le.Nonempty <;> by_cases hge_ne : B_ge.Nonempty
      · let a := B_le.max' hle_ne
        let b := B_ge.min' hge_ne
        have ha_mem : a ∈ bps := (Finset.mem_filter.1 (Finset.max'_mem B_le hle_ne)).1
        have ha_le : a ≤ d₀ := (Finset.mem_filter.1 (Finset.max'_mem B_le hle_ne)).2
        have hb_mem : b ∈ bps := (Finset.mem_filter.1 (Finset.min'_mem B_ge hge_ne)).1
        have hb_ge : d₀ ≤ b := (Finset.mem_filter.1 (Finset.min'_mem B_ge hge_ne)).2
        have hno : ∀ (i : Fin n) (j : Fin p), u.ofLp i * v.ofLp j ≠ 0 →
            ¬ (a < M i j / (u.ofLp i * v.ofLp j) ∧ M i j / (u.ofLp i * v.ofLp j) < b) := by
          intro i j _ ⟨ha_lt, hb_lt⟩
          let bp := M i j / (u.ofLp i * v.ofLp j)
          have hbp : bp ∈ bps := List.mem_toFinset.2 (hbp_in i j)
          rcases le_total bp d₀ with h1 | h2
          · have : bp ≤ a := Finset.le_max' B_le bp (Finset.mem_filter.2 ⟨hbp, h1⟩)
            linarith
          · have : b ≤ bp := Finset.min'_le B_ge bp (Finset.mem_filter.2 ⟨hbp, h2⟩)
            linarith
        obtain ⟨sl, ic, haff⟩ := l1_sum_affine_on_no_breakpoint M u v hno
        have ha_eq : φ a = sl * a + ic := haff a ⟨le_rfl, ha_le.trans hb_ge⟩
        have hb_eq : φ b = sl * b + ic := haff b ⟨ha_le.trans hb_ge, le_rfl⟩
        have hd_eq : φ d₀ = sl * d₀ + ic := haff d₀ ⟨ha_le, hb_ge⟩
        rcases le_total sl 0 with hsl_le | hsl_ge
        · exact ⟨b, List.mem_toFinset.1 hb_mem, by rw [hb_eq, hd_eq]; nlinarith⟩
        · exact ⟨a, List.mem_toFinset.1 ha_mem, by rw [ha_eq, hd_eq]; nlinarith⟩
      · have hall_lt : ∀ bp ∈ bps, bp < d₀ := fun bp hbp ↦ by
          by_contra hge
          exact hge_ne ⟨bp, Finset.mem_filter.2 ⟨hbp, not_lt.1 hge⟩⟩
        let a := bps.max' hbps_ne
        have ha_mem : a ∈ bps := Finset.max'_mem bps hbps_ne
        have ha_lt : a < d₀ := hall_lt a ha_mem
        have hno : ∀ (i : Fin n) (j : Fin p), u.ofLp i * v.ofLp j ≠ 0 →
            ¬ (a < M i j / (u.ofLp i * v.ofLp j) ∧ M i j / (u.ofLp i * v.ofLp j) < d₀ + 1) := by
          intro i j _ ⟨hlt, _⟩
          have : M i j / (u.ofLp i * v.ofLp j) ≤ a :=
            Finset.le_max' bps _ (List.mem_toFinset.2 (hbp_in i j))
          linarith
        obtain ⟨sl, ic, haff⟩ := l1_sum_affine_on_no_breakpoint M u v hno
        have ha_eq : φ a = sl * a + ic := haff a ⟨le_rfl, by linarith⟩
        have hd_eq : φ d₀ = sl * d₀ + ic := haff d₀ ⟨ha_lt.le, by linarith⟩
        have hdr_eq : φ (d₀ + 1) = sl * (d₀ + 1) + ic := haff (d₀ + 1) ⟨by linarith, le_rfl⟩
        have hsl_nn : 0 ≤ sl := by
          have h1 : φ d₀ ≤ φ (d₀ + 1) := hd₀_min (d₀ + 1)
          change φ d₀ ≤ φ (d₀ + 1) at h1
          rw [hd_eq, hdr_eq] at h1; linarith
        exact ⟨a, List.mem_toFinset.1 ha_mem, by rw [ha_eq, hd_eq]; nlinarith⟩
      · have hall_gt : ∀ bp ∈ bps, d₀ < bp := fun bp hbp ↦ by
          by_contra hle
          exact hle_ne ⟨bp, Finset.mem_filter.2 ⟨hbp, not_lt.1 hle⟩⟩
        let b := bps.min' hbps_ne
        have hb_mem : b ∈ bps := Finset.min'_mem bps hbps_ne
        have hb_gt : d₀ < b := hall_gt b hb_mem
        have hno : ∀ (i : Fin n) (j : Fin p), u.ofLp i * v.ofLp j ≠ 0 →
            ¬ (d₀ - 1 < M i j / (u.ofLp i * v.ofLp j) ∧ M i j / (u.ofLp i * v.ofLp j) < b) := by
          intro i j _ ⟨_, hlt⟩
          have : b ≤ M i j / (u.ofLp i * v.ofLp j) :=
            Finset.min'_le bps _ (List.mem_toFinset.2 (hbp_in i j))
          linarith
        obtain ⟨sl, ic, haff⟩ := l1_sum_affine_on_no_breakpoint M u v hno
        have hb_eq : φ b = sl * b + ic := haff b ⟨by linarith, le_rfl⟩
        have hd_eq : φ d₀ = sl * d₀ + ic := haff d₀ ⟨by linarith, hb_gt.le⟩
        have hdl_eq : φ (d₀ - 1) = sl * (d₀ - 1) + ic := haff (d₀ - 1) ⟨le_rfl, by linarith⟩
        have hsl_np : sl ≤ 0 := by
          have h1 : φ d₀ ≤ φ (d₀ - 1) := hd₀_min (d₀ - 1)
          change φ d₀ ≤ φ (d₀ - 1) at h1
          rw [hd_eq, hdl_eq] at h1; linarith
        exact ⟨b, List.mem_toFinset.1 hb_mem, by rw [hb_eq, hd_eq]; nlinarith⟩
      · exact False.elim (hle_ne ⟨0, Finset.mem_filter.2 ⟨h0_bps,
          not_lt.1 fun h0 ↦ hge_ne ⟨0, Finset.mem_filter.2 ⟨h0_bps, h0.le⟩⟩⟩⟩)
  obtain ⟨c, hc_in, hc_le⟩ := hcand_min
  intro d
  exact (hargmin_le c hc_in).trans (hc_le.trans (hd₀_min d))

end

end Papers.arxiv_2402_09754
