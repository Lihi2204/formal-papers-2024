module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral-Norm Matrix Contraction and Lyapunov Similarity (Section 2.3 & Appendix A.1)

This module proves the matrix-level spectral-norm contraction criteria and Stein/Lyapunov
contractive similarity lemma used for `lemma_stability` (Section 2.3 & Appendix A.1) in Alberto
Bemporad, *"An L-BFGS-B approach for linear and nonlinear system identification under $\ell_1$ and
group-Lasso regularization"* (`arXiv:2403.03827v3`), using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- `norm_entry_le_l2_opNorm`, `isSchurStable_of_l2_opNorm_lt_one`,
  `isSchurStable_of_l2_opNorm_sq_lt_one`.
- `schur_contraction_of_posDef_stein`.
- `stabilityPenalty`, `stabilityPenalty_nonneg`, `stabilityPenalty_eq_zero_iff`,
  `l2_opNorm_lt_one_and_isSchurStable_of_stabilityPenalty_eq_zero`.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2403_03827

private lemma isSchurStable_of_entry_tendsto {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : ∀ i j, Tendsto (fun k ↦ (A ^ k) i j) atTop (𝓝 0)) :
    A.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (h i)

section SpectralNormContraction

open scoped Matrix.Norms.L2Operator

/-- Every matrix entry is bounded in absolute value by the Euclidean operator norm `‖A‖`. -/
theorem norm_entry_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ n := PiLp.single 2 j (1 : ℝ)
  have he : ‖e‖ = 1 := by simp only [e, PiLp.norm_single, norm_one]
  have hAe : ‖A i j‖ ^ 2 ≤ ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ e)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hi : ((EuclideanSpace.equiv m ℝ).symm (A *ᵥ e)) i = A i j := by
      have he_pi : e.ofLp = Pi.single j (1 : ℝ) := by
        ext k
        simp [e, PiLp.single_apply, Pi.single_apply]
      dsimp only [EuclideanSpace.equiv]
      rw [PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, he_pi, Matrix.mulVec_single]
      simp
    rw [Real.norm_eq_abs, sq_abs, ← hi]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (_ : ℝ)) (Finset.mem_univ i)
  have hle : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ e)‖ ≤ ‖A‖ := by
    simpa only [he, mul_one] using A.l2_opNorm_mulVec e
  exact le_of_sq_le_sq (hAe.trans (pow_le_pow_left₀ (norm_nonneg _) hle 2)) (norm_nonneg A)

/-- **Contraction implies Schur stability**: any square real matrix with Euclidean operator
(`ℓ²` spectral) norm strictly less than `1` is Schur stable. -/
theorem isSchurStable_of_l2_opNorm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ‖A‖ < 1) : A.IsSchurStable := by
  refine isSchurStable_of_entry_tendsto fun i j ↦ ?_
  have hpow : Tendsto (fun k : ℕ ↦ ‖A‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hpow)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have h1 : ‖(A ^ k) i j‖ ≤ ‖A ^ k‖ := norm_entry_le_l2_opNorm (A ^ k) i j
    have h2 : ‖A ^ k‖ ≤ ‖A‖ ^ k := norm_pow_le' A hk
    exact h1.trans h2

/-- Squared spectral-norm stability condition `‖A‖ ^ 2 < 1` implies `A.IsSchurStable`. -/
theorem isSchurStable_of_l2_opNorm_sq_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ‖A‖ ^ 2 < 1) : A.IsSchurStable := by
  have hlt : ‖A‖ < 1 := by nlinarith [norm_nonneg A]
  exact isSchurStable_of_l2_opNorm_lt_one hlt

private lemma posDef_conj_inv_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {T Q : Matrix n n ℝ} (hT : IsUnit T) (hQ : Q.PosDef) :
    ((T⁻¹)ᵀ * Q * T⁻¹).PosDef := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinvR : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hQs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian.eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQs, Matrix.mul_assoc]
  · have hy : T⁻¹ *ᵥ x ≠ 0 := fun hy0 ↦ hx (by
      calc x = (T * T⁻¹) *ᵥ x := by rw [hTinvR, Matrix.one_mulVec]
        _ = T *ᵥ (T⁻¹ *ᵥ x) := (Matrix.mulVec_mulVec x T T⁻¹).symm
        _ = 0 := by rw [hy0, Matrix.mulVec_zero])
    have hdot : star x ⬝ᵥ (((T⁻¹)ᵀ * Q * T⁻¹) *ᵥ x) =
        star (T⁻¹ *ᵥ x) ⬝ᵥ (Q *ᵥ (T⁻¹ *ᵥ x)) := by
      simp only [star_trivial]
      calc
        x ⬝ᵥ (((T⁻¹)ᵀ * Q * T⁻¹) *ᵥ x)
            = x ⬝ᵥ ((T⁻¹)ᵀ *ᵥ ((Q * T⁻¹) *ᵥ x)) := by
              rw [Matrix.mul_assoc (T⁻¹)ᵀ Q T⁻¹, ← Matrix.mulVec_mulVec]
        _ = ((Q * T⁻¹) *ᵥ x) ⬝ᵥ (T⁻¹ *ᵥ x) :=
              Matrix.dotProduct_transpose_mulVec T⁻¹ x ((Q * T⁻¹) *ᵥ x)
        _ = (T⁻¹ *ᵥ x) ⬝ᵥ (Q *ᵥ (T⁻¹ *ᵥ x)) := by
              rw [dotProduct_comm, ← Matrix.mulVec_mulVec]
    rw [hdot]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hy

private lemma exists_sqrt_factor_of_posDef {nx : ℕ} {P : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : P.PosDef) :
    ∃ T : Matrix (Fin nx) (Fin nx) ℝ, IsUnit T ∧ Tᵀ * T = P := by
  let U : Matrix (Fin nx) (Fin nx) ℝ :=
    (hP.isHermitian.eigenvectorUnitary : Matrix (Fin nx) (Fin nx) ℝ)
  let d : Fin nx → ℝ := fun i ↦ √(hP.isHermitian.eigenvalues i)
  let D : Matrix (Fin nx) (Fin nx) ℝ := diagonal d
  let T : Matrix (Fin nx) (Fin nx) ℝ := D * Uᵀ
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin nx) ℝ := hP.isHermitian.eigenvectorUnitary.prop
  have hU_mul : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU_mem
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUt_unit : IsUnit Uᵀ := ⟨⟨Uᵀ, U, hUt_mul, hU_mul⟩, rfl⟩
  have hd_pos : ∀ i : Fin nx, 0 < hP.isHermitian.eigenvalues i := fun i ↦ hP.eigenvalues_pos i
  have hd_ne : ∀ i : Fin nx, d i ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hD_mul_inv : D * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (hd_ne i)
    rw [hfun, Matrix.diagonal_one]
  have hD_inv_mul : diagonal (fun i ↦ (d i)⁻¹) * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (hd_ne i)
    rw [hfun, Matrix.diagonal_one]
  have hD_unit : IsUnit D := ⟨⟨D, diagonal (fun i ↦ (d i)⁻¹), hD_mul_inv, hD_inv_mul⟩, rfl⟩
  have hDD : D * D = diagonal hP.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hd_pos i).le
  have hspecP : P = U * diagonal hP.isHermitian.eigenvalues * Uᵀ := by
    have hs := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] at hs
    exact hs
  refine ⟨T, hD_unit.mul hUt_unit, ?_⟩
  calc
    Tᵀ * T = (U * Dᵀ) * (D * Uᵀ) := by
      dsimp only [T]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = U * (D * D) * Uᵀ := by
      dsimp only [D]
      rw [Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
    _ = U * diagonal hP.isHermitian.eigenvalues * Uᵀ := by rw [hDD]
    _ = P := hspecP.symm

private lemma l2_opNorm_lt_one_of_stein_id {nx : ℕ} {Abar Qbar : Matrix (Fin nx) (Fin nx) ℝ}
    (hQbar : Qbar.PosDef)
    (hstein : (1 : Matrix (Fin nx) (Fin nx) ℝ) - Abarᵀ * Abar = Qbar) : ‖Abar‖ < 1 := by
  by_cases hnx : nx = 0
  · subst hnx
    have hzero : Abar = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact zero_lt_one
  · let i₀ : Fin nx := ⟨0, Nat.pos_of_ne_zero hnx⟩
    have hne : (Finset.univ : Finset (Fin nx)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let α : ℝ := Finset.univ.inf' hne hQbar.isHermitian.eigenvalues
    have hα_pos : 0 < α :=
      (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hQbar.eigenvalues_pos i
    let V : Matrix (Fin nx) (Fin nx) ℝ :=
      (hQbar.isHermitian.eigenvectorUnitary : Matrix (Fin nx) (Fin nx) ℝ)
    have hV_mem : V ∈ Matrix.unitaryGroup (Fin nx) ℝ := hQbar.isHermitian.eigenvectorUnitary.prop
    have hV_mul : V * Vᵀ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hV_mem
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hspecQ : Qbar = V * diagonal hQbar.isHermitian.eigenvalues * Vᵀ := by
      have hs := hQbar.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.id_comp] at hs
      exact hs
    have hQ_lb : ∀ x : EuclideanSpace ℝ (Fin nx),
        α * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Qbar *ᵥ x.ofLp) := by
      intro x
      let y : Fin nx → ℝ := Vᵀ *ᵥ x.ofLp
      have hy_dot : y ⬝ᵥ y = x.ofLp ⬝ᵥ x.ofLp := by
        calc
          y ⬝ᵥ y = y ⬝ᵥ (Vᵀ *ᵥ x.ofLp) := rfl
          _ = x.ofLp ⬝ᵥ (V *ᵥ y) := Matrix.dotProduct_transpose_mulVec V y x.ofLp
          _ = x.ofLp ⬝ᵥ ((V * Vᵀ) *ᵥ x.ofLp) := by
            dsimp only [y]
            rw [Matrix.mulVec_mulVec]
          _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hV_mul, Matrix.one_mulVec]
      have hxQ : x.ofLp ⬝ᵥ (Qbar *ᵥ x.ofLp) =
          ∑ i : Fin nx, hQbar.isHermitian.eigenvalues i * (y i) ^ 2 := by
        have hQmul : x.ofLp ⬝ᵥ (Qbar *ᵥ x.ofLp) =
            y ⬝ᵥ (diagonal hQbar.isHermitian.eigenvalues *ᵥ y) := by
          calc
            x.ofLp ⬝ᵥ (Qbar *ᵥ x.ofLp)
                = x.ofLp ⬝ᵥ ((V * diagonal hQbar.isHermitian.eigenvalues * Vᵀ) *ᵥ x.ofLp) := by
                  conv_lhs => rw [hspecQ]
            _ = x.ofLp ⬝ᵥ (V *ᵥ (diagonal hQbar.isHermitian.eigenvalues *ᵥ y)) := by
                  dsimp only [y]
                  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = y ⬝ᵥ (diagonal hQbar.isHermitian.eigenvalues *ᵥ y) := by
                  exact (Matrix.dotProduct_transpose_mulVec V _ x.ofLp).symm.trans
                    (dotProduct_comm _ _)
        rw [hQmul, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_diagonal]
        ring
      have hx_norm_sq : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (sq (x i)).symm
      calc
        α * ‖x‖ ^ 2 = α * (x.ofLp ⬝ᵥ x.ofLp) := by rw [hx_norm_sq]
        _ = α * (y ⬝ᵥ y) := by rw [hy_dot]
        _ = ∑ i : Fin nx, α * (y i) ^ 2 := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq]
        _ ≤ ∑ i : Fin nx, hQbar.isHermitian.eigenvalues i * (y i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.inf'_le hQbar.isHermitian.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
        _ = x.ofLp ⬝ᵥ (Qbar *ᵥ x.ofLp) := hxQ.symm
    have hquad : ∀ x : EuclideanSpace ℝ (Fin nx),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Abar x‖ ^ 2 ≤ (1 - α) * ‖x‖ ^ 2 := by
      intro x
      have hnorm_Abar : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Abar x‖ ^ 2 =
          (Abar *ᵥ x.ofLp) ⬝ᵥ (Abar *ᵥ x.ofLp) := by
        rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) Abar x)) i) ^ 2 =
          (Abar *ᵥ x.ofLp) i * (Abar *ᵥ x.ofLp) i
        rw [Matrix.ofLp_toEuclideanCLM, sq]
      have hnorm_x : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact sq (x i)
      have hgram : x.ofLp ⬝ᵥ ((Abarᵀ * Abar) *ᵥ x.ofLp) =
          (Abar *ᵥ x.ofLp) ⬝ᵥ (Abar *ᵥ x.ofLp) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
      have hdiff : x.ofLp ⬝ᵥ (Qbar *ᵥ x.ofLp) =
          ‖x‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Abar x‖ ^ 2 := by
        rw [← hstein, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
          hgram, ← hnorm_x, ← hnorm_Abar]
      linarith [hQ_lb x]
    have h1α_nonneg : 0 ≤ 1 - α := by
      let e : EuclideanSpace ℝ (Fin nx) := PiLp.single 2 i₀ (1 : ℝ)
      have he : ‖e‖ = 1 := by simp only [e, PiLp.norm_single, norm_one]
      have hqe := hquad e
      rw [he, one_pow, mul_one] at hqe
      exact (sq_nonneg _).trans hqe
    have hop : ‖Abar‖ ≤ √(1 - α) := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Abar x‖ ^ 2 ≤ (√(1 - α) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1α_nonneg]
        exact hquad x
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hsqrt_lt : √(1 - α) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    exact hop.trans_lt hsqrt_lt

/-- Any Stein solution `P - Aᵀ * P * A = Q` with `P, Q` positive definite yields an invertible
similarity matrix `T` (spectral square-root factor `Tᵀ * T = P`) such that
`‖T * A * T⁻¹‖ < 1`. -/
theorem schur_contraction_of_posDef_stein {nx : ℕ}
    {A P Q : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hLyap : P - Aᵀ * P * A = Q) :
    ∃ T : Matrix (Fin nx) (Fin nx) ℝ, IsUnit T ∧ ‖T * A * T⁻¹‖ < 1 := by
  obtain ⟨T, hT_unit, hTtT⟩ := exists_sqrt_factor_of_posDef hP
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hTinvR : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  have hTtinvL : (T⁻¹)ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, hTinvR, Matrix.transpose_one]
  let Abar : Matrix (Fin nx) (Fin nx) ℝ := T * A * T⁻¹
  let Qbar : Matrix (Fin nx) (Fin nx) ℝ := (T⁻¹)ᵀ * Q * T⁻¹
  have hQbar : Qbar.PosDef := posDef_conj_inv_transpose hT_unit hQ
  have hstein : (1 : Matrix (Fin nx) (Fin nx) ℝ) - Abarᵀ * Abar = Qbar := by
    have hAbarT : Abarᵀ = (T⁻¹)ᵀ * Aᵀ * Tᵀ := by
      dsimp only [Abar]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    calc
      (1 : Matrix (Fin nx) (Fin nx) ℝ) - Abarᵀ * Abar
          = (T⁻¹)ᵀ * (Tᵀ * T) * T⁻¹ - ((T⁻¹)ᵀ * Aᵀ * Tᵀ) * (T * A * T⁻¹) := by
            rw [← Matrix.mul_assoc (T⁻¹)ᵀ Tᵀ T, hTtinvL, Matrix.one_mul, hTinvR, hAbarT]
      _ = (T⁻¹)ᵀ * (P - Aᵀ * P * A) * T⁻¹ := by
            rw [← hTtT]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Qbar := by rw [hLyap]
  exact ⟨T, hT_unit, l2_opNorm_lt_one_of_stein_id hQbar hstein⟩

/-- Stability-constraint penalty term
$r_A(A) = \rho_A \max\{\|A\|_2^2 - 1 + \epsilon_A, 0\}^2$. -/
noncomputable def stabilityPenalty {nx : ℕ} (ρA εA : ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) : ℝ :=
  ρA * (max (‖A‖ ^ 2 - 1 + εA) 0) ^ 2

/-- Definitional expansion of `stabilityPenalty`. -/
theorem stabilityPenalty_eq {nx : ℕ} (ρA εA : ℝ) (A : Matrix (Fin nx) (Fin nx) ℝ) :
    stabilityPenalty ρA εA A = ρA * (max (‖A‖ ^ 2 - 1 + εA) 0) ^ 2 := by rfl

/-- Zero penalty weight yields zero `stabilityPenalty`. -/
@[simp]
theorem stabilityPenalty_zero_left {nx : ℕ} (εA : ℝ) (A : Matrix (Fin nx) (Fin nx) ℝ) :
    stabilityPenalty 0 εA A = 0 := by
  simp [stabilityPenalty_eq]

/-- Nonnegativity of `stabilityPenalty` whenever `0 ≤ ρA`. -/
theorem stabilityPenalty_nonneg {nx : ℕ} {ρA : ℝ} (hρ : 0 ≤ ρA) (εA : ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) :
    0 ≤ stabilityPenalty ρA εA A :=
  mul_nonneg hρ (sq_nonneg _)

/-- When `‖A‖ ^ 2 ≤ 1 - εA`, the stability penalty `stabilityPenalty ρA εA A` vanishes. -/
theorem stabilityPenalty_of_norm_sq_le {nx : ℕ} (ρA : ℝ) {εA : ℝ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} (hA : ‖A‖ ^ 2 ≤ 1 - εA) :
    stabilityPenalty ρA εA A = 0 := by
  rw [stabilityPenalty_eq, max_eq_right (by linarith), sq, mul_zero, mul_zero]

/-- For `0 < ρA`, `stabilityPenalty ρA εA A = 0` holds if and only if `‖A‖ ^ 2 ≤ 1 - εA`. -/
theorem stabilityPenalty_eq_zero_iff {nx : ℕ} {ρA : ℝ} (hρ : 0 < ρA) (εA : ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) :
    stabilityPenalty ρA εA A = 0 ↔ ‖A‖ ^ 2 ≤ 1 - εA := by
  rw [stabilityPenalty_eq, mul_eq_zero, sq_eq_zero_iff, max_eq_right_iff]
  constructor
  · rintro (rfl | h)
    · exact absurd rfl hρ.ne'
    · linarith
  · intro h
    right
    linarith

/-- Vanishing of `stabilityPenalty ρA εA A` with `0 < ρA` and `0 < εA` enforces strict contraction
`‖A‖ < 1` and Schur stability `A.IsSchurStable`. -/
theorem l2_opNorm_lt_one_and_isSchurStable_of_stabilityPenalty_eq_zero {nx : ℕ}
    {ρA εA : ℝ} (hρ : 0 < ρA) (hε : 0 < εA) {A : Matrix (Fin nx) (Fin nx) ℝ}
    (hpen : stabilityPenalty ρA εA A = 0) :
    ‖A‖ < 1 ∧ A.IsSchurStable := by
  have hsq : ‖A‖ ^ 2 ≤ 1 - εA := (stabilityPenalty_eq_zero_iff hρ εA A).mp hpen
  have hlt_sq : ‖A‖ ^ 2 < 1 := by linarith
  have hlt : ‖A‖ < 1 := by nlinarith [norm_nonneg A]
  exact ⟨hlt, isSchurStable_of_l2_opNorm_lt_one hlt⟩

end SpectralNormContraction

end Papers.arxiv_2403_03827
