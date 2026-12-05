module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.Replicator.NoMutation
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Steady-State Covariance, Gaussian Cyclicity `ε`, and Learning Rules

This module formalizes Section 1.3 (Eqs. (11)–(13)) and Section 1.4 (Eqs. (14)–(15) and the
learning-rule steady states) of Cebra and Strang (`arXiv:2402.06005v1`, `main.tex:367-422`):

- `replicator_steadyState_exists`: existence of a `PosDef` steady-state covariance `S_star`
  solving `S_starᵀ * Hxx * S_star = -D` when `(-Hxx).PosDef` and `D.PosDef`.
- `steadyState_spectralNorm_bounds`: Eq. (12) singular-value bounds on `Matrix.spectralNorm S_star`.
- `variance_quadraticForm_multivariateGaussian`, `gaussian_epsilon_general`, and
  `gaussian_epsilon_eq_frobenius_ratio`: general and centered Gaussian `ε` formulas (Eq. (15)).
- `epsilon_no_mutation_limit`: Eq. (13) limiting cyclicity without mutation.
- `steadyState_epsilon_scale_invariant`: Eq. (14) invariance under scaling `D`.
- `logit_equilibrium_iff_gaussian` and `logit_steadyState_epsilon`: logit steady-state density and
  cyclicity `ε` equal to the mutation-free limit.
- `ou_steady_state_lyapunov_pde`, `ou_symmetric_lyapunov_no_posDef_of_skew_ne_zero`, and
  `ou_symmetric_lyapunov_counterexample`: OU Fokker–Planck steady-state Lyapunov PDE and erratum.
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix

section SteadyStatesAndEpsilon

private lemma holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

private lemma posDef_symm_conj {T : ℕ} {A S : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hS : S.PosDef) : (A * S * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hA.eq,
      isSymm_of_isHermitian hS.isHermitian, Matrix.mul_assoc])) fun v hv ↦ ?_
  have hAv : A *ᵥ v ≠ 0 := fun h0 ↦ hv
    (Matrix.mulVec_injective_of_det_ne_zero hdet (h0.trans (Matrix.mulVec_zero A).symm))
  rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
  simpa only [RCLike.re_to_real, star_trivial] using hS.re_dotProduct_pos hAv

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_smul_both {T : ℕ} (r : ℝ) (A B : Matrix (Fin T) (Fin T) ℝ) :
    ⟪r • A, r • B⟫_ℝ = r ^ 2 * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Matrix.Norms.Frobenius MatrixOrder in
/-- **Eq. (11) — Existence of steady-state covariance with mutation** (`main.tex:370`):
when `(-Hxx).PosDef` and `D.PosDef`, there exists `S_star.PosDef` solving
`S_starᵀ * Hxx * S_star = -D`, explicitly `S_star = R⁻¹ * CFC.sqrt (R * D * R) * R⁻¹` where
`R = CFC.sqrt (-Hxx)`. -/
theorem replicator_steadyState_exists {T : ℕ} {Hxx D : Matrix (Fin T) (Fin T) ℝ}
    (hneg : (-Hxx).PosDef) (hD : D.PosDef) :
    ∃ S_star : Matrix (Fin T) (Fin T) ℝ, S_star.PosDef ∧ S_starᵀ * Hxx * S_star = -D := by
  let R := CFC.sqrt (-Hxx)
  have hR : R.PosDef := hneg.posDef_cfc_sqrt
  have hRDR : (R * D * R).PosDef :=
    posDef_symm_conj (isSymm_of_isHermitian hR.isHermitian) hR.det_pos.ne' hD
  let M := CFC.sqrt (R * D * R)
  let S_star := R⁻¹ * M * R⁻¹
  have hS_pd : S_star.PosDef := posDef_symm_conj
    (isSymm_of_isHermitian hR.inv.isHermitian) hR.inv.det_pos.ne' hRDR.posDef_cfc_sqrt
  refine ⟨S_star, hS_pd, ?_⟩
  have hR_sq : R * R = -Hxx := CFC.sqrt_mul_sqrt_self (-Hxx) hneg.posSemidef.nonneg
  have hM_sq : M * M = R * D * R := CFC.sqrt_mul_sqrt_self (R * D * R) hRDR.posSemidef.nonneg
  have hinv_l : R⁻¹ * R = 1 := hneg.inv_cfc_sqrt_mul_cfc_sqrt
  have hinv_r : R * R⁻¹ = 1 := hneg.cfc_sqrt_mul_inv_cfc_sqrt
  calc S_starᵀ * Hxx * S_star
      = -(S_star * (-Hxx) * S_star) := by
        rw [isSymm_of_isHermitian hS_pd.isHermitian, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    _ = -((R⁻¹ * M * R⁻¹) * (R * R) * (R⁻¹ * M * R⁻¹)) := by rw [← hR_sq]
    _ = -(R⁻¹ * (M * (R⁻¹ * R) * (R * R⁻¹) * M) * R⁻¹) := by simp only [Matrix.mul_assoc]
    _ = -(R⁻¹ * (M * M) * R⁻¹) := by rw [hinv_l, hinv_r, Matrix.mul_one, Matrix.mul_one]
    _ = -((R⁻¹ * R) * D * (R * R⁻¹)) := by rw [hM_sq]; simp only [Matrix.mul_assoc]
    _ = -D := by rw [hinv_l, hinv_r, Matrix.one_mul, Matrix.mul_one]

private lemma posDef_singularValue_eq_eigenvalues₀ {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.PosDef) (k : Fin T) :
    A.singularValue k = hA.isHermitian.eigenvalues₀ ⟨k, by simp⟩ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let e := hT.eigenvectorBasis finrank_euclideanSpace
  have hpos : ∀ i : Fin (Fintype.card (Fin T)), 0 < hA.isHermitian.eigenvalues₀ i := fun i ↦ by
    rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA.isHermitian i]
    exact hA.eigenvalues_pos _
  let μ : Fin (Fintype.card (Fin T)) → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ i ^ 2
  have hμ_anti : Antitone μ := fun i j hij ↦
    sq_le_sq' (by linarith [hpos i, hpos j]) (hA.isHermitian.eigenvalues₀_antitone hij)
  have heig : ∀ i : Fin (Fintype.card (Fin T)),
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (e i) = μ i • e i := fun i ↦ by
    have h1 : A.toEuclideanLin (e i) = hA.isHermitian.eigenvalues₀ i • e i :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace i
    have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq]
    rw [LinearMap.comp_apply, hadj, h1, map_smul, h1, smul_smul, ← sq]
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    A.toEuclideanLin e hμ_anti heig ⟨k, by simp⟩
  rw [← Matrix.singularValue_def] at hsq
  exact (sq_eq_sq₀ (Matrix.singularValue_nonneg A k) (hpos ⟨k, by simp⟩).le).mp hsq

/-- **Eq. (12) — Steady-state spectral norm bounds** (`main.tex:376`):
if `S_starᵀ * Hxx * S_star = -D`, `(-Hxx).PosDef`, and `1 ≤ T`, then
`√(D.singularValue 0 / (-Hxx).singularValue 0) ≤ Matrix.spectralNorm S_star` and
`Matrix.spectralNorm S_star ≤ √(D.singularValue 0 / (-Hxx).singularValue (T - 1))`. -/
theorem steadyState_spectralNorm_bounds {T : ℕ} (hT : 1 ≤ T)
    {S_star Hxx D : Matrix (Fin T) (Fin T) ℝ}
    (hss : S_starᵀ * Hxx * S_star = -D) (hneg : (-Hxx).PosDef) :
    Real.sqrt (D.singularValue 0 / (-Hxx).singularValue 0) ≤ Matrix.spectralNorm S_star ∧
      Matrix.spectralNorm S_star ≤
        Real.sqrt (D.singularValue 0 / (-Hxx).singularValue (T - 1)) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hD_eq : D = S_starᵀ * (-Hxx) * S_star := by
    simpa [Matrix.mul_neg, Matrix.neg_mul] using (congrArg Neg.neg hss).symm
  have hD_spec := Matrix.singularValue_zero_eq_spectralNorm D
  have hH_spec := Matrix.singularValue_zero_eq_spectralNorm (-Hxx)
  have hH_pos0 : 0 < (-Hxx).singularValue 0 := by
    rw [hH_spec, Matrix.spectralNorm_eq_l2OpNorm, hneg.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact lt_of_lt_of_le hneg.minEigenvalue_pos hneg.isHermitian.minEigenvalue_le_maxEigenvalue
  have hH_min : (-Hxx).singularValue (T - 1) = hneg.isHermitian.minEigenvalue := by
    rw [posDef_singularValue_eq_eigenvalues₀ hneg ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩,
      hneg.isHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact congrArg hneg.isHermitian.eigenvalues₀ (Fin.ext (by simp))
  have hH_pos_min : 0 < (-Hxx).singularValue (T - 1) := by rw [hH_min]; exact hneg.minEigenvalue_pos
  refine ⟨?_, ?_⟩
  · have hS_nn := Matrix.spectralNorm_nonneg S_star
    have hmul : Matrix.spectralNorm D ≤
        Matrix.spectralNorm (-Hxx) * Matrix.spectralNorm S_star ^ 2 := by
      have h1 := (Matrix.spectralNorm_mul_le (S_starᵀ * (-Hxx)) S_star).trans
        (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le S_starᵀ (-Hxx)) hS_nn)
      rw [← hD_eq, Matrix.spectralNorm_transpose] at h1
      exact h1.trans_eq (by ring)
    rw [hD_spec, hH_spec, Real.sqrt_le_iff]
    exact ⟨hS_nn, (div_le_iff₀' (hH_spec ▸ hH_pos0)).mpr hmul⟩
  · have hquad : ∀ x : EuclideanSpace ℝ (Fin T),
        (-Hxx).singularValue (T - 1) * ‖S_star.toEuclideanLin x‖ ^ 2 ≤
          D.singularValue 0 * ‖x‖ ^ 2 := fun x ↦ by
      let y := S_star.toEuclideanLin x
      have hy_low : (-Hxx).singularValue (T - 1) * ‖y‖ ^ 2 ≤ ⟪y, (-Hxx).toEuclideanLin y⟫_ℝ := by
        rw [hH_min]
        simpa only [RCLike.re_to_real] using
          hneg.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y
      have hy_eq : ⟪y, (-Hxx).toEuclideanLin y⟫_ℝ = ⟪x, D.toEuclideanLin x⟫_ℝ := by
        simp only [y, inner_toEuclideanLin_left, ← mul_toEuclideanLin, hD_eq, Matrix.mul_assoc]
      have hy_up : ⟪x, D.toEuclideanLin x⟫_ℝ ≤ D.singularValue 0 * ‖x‖ ^ 2 := by
        rw [hD_spec]
        exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
          (Matrix.norm_toEuclideanLin_le_spectralNorm D x) (norm_nonneg _)).trans_eq (by ring))
      exact hy_low.trans (hy_eq ▸ hy_up)
    refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Matrix.singularValue_nonneg D 0) hH_pos_min.le),
      div_mul_eq_mul_div, le_div_iff₀' hH_pos_min]
    exact hquad x

open scoped Matrix.Norms.Frobenius MatrixOrder in
/-- Fourth-moment Gaussian quadratic-form variance identity:
`Var_{u ~ N(0, S)}[⟪u, Hxx u⟫] = 2 * ‖CFC.sqrt S * Hxx * CFC.sqrt S‖ ^ 2` for any
positive-semidefinite `S` and symmetric `Hxx`. -/
theorem variance_quadraticForm_multivariateGaussian {T : ℕ}
    {S Hxx : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosSemidef) (hHxx : Hxx.IsSymm) :
    Var[fun u : EuclideanSpace ℝ (Fin T) ↦ ⟪u, Hxx.toEuclideanLin u⟫_ℝ;
        multivariateGaussian 0 S] =
      2 * ‖CFC.sqrt S * Hxx * CFC.sqrt S‖ ^ 2 := by
  let π := multivariateGaussian (0 : EuclideanSpace ℝ (Fin T)) S
  let Q : EuclideanSpace ℝ (Fin T) → ℝ := fun u ↦ ⟪u, Hxx.toEuclideanLin u⟫_ℝ
  have hQ_eq : Q = fun u ↦ ∑ i : Fin T, ∑ j : Fin T, Hxx i j * (u i * u j) := funext fun u ↦ by
    simp only [Q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [variance_eq_sub (memLp_inner_self_multivariateGaussian 0 S Hxx)]
  change ∫ u, Q u ^ 2 ∂π - (∫ u, Q u ∂π) ^ 2 = _
  have hmean : ∫ u, Q u ∂π = (Hxx * S).trace := by
    simpa [Q] using integral_inner_toEuclideanLin_self_multivariateGaussian 0 hS hHxx
  have := holderTriple_4_4_2
  have hint_prod : ∀ i j k l : Fin T,
      Integrable (fun u : EuclideanSpace ℝ (Fin T) ↦ u i * u j * u k * u l) π := fun i j k l ↦ by
    have h4 := fun r ↦ memLp_coord_multivariateGaussian 0 S r 4 (by norm_num)
    have h2 : ∀ a b : Fin T, MemLp (fun u : EuclideanSpace ℝ (Fin T) ↦ u a * u b) 2 π :=
      fun a b ↦ (h4 a).fun_mul (h4 b)
    simpa [Pi.mul_def, mul_assoc] using (h2 i j).integrable_mul (h2 k l)
  have hsec : ∫ u, Q u ^ 2 ∂π = (Hxx * S).trace ^ 2 + 2 * (Hxx * S * Hxx * S).trace := by
    have hsq_eq : (fun u : EuclideanSpace ℝ (Fin T) ↦ Q u ^ 2) =
        fun u ↦ ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
          (Hxx i j * Hxx k l) * (u i * u j * u k * u l) := funext fun u ↦ by
      rw [hQ_eq, sq]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hSsym : Sᵀ = S := isSymm_of_isHermitian hS.isHermitian
    have hS_ji : ∀ i j : Fin T, S j i = S i j := fun i j ↦ congrFun (congrFun hSsym i) j
    have hHxx_lk : ∀ l k : Fin T, Hxx l k = Hxx k l := fun l k ↦ congrFun (congrFun hHxx.eq k) l
    have htr1 : (Hxx * S).trace = ∑ i : Fin T, ∑ j : Fin T, Hxx i j * S i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hS_ji i j]
    have htr2a : ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        Hxx i j * Hxx k l * (S i l * S j k) = (Hxx * S * Hxx * S).trace := by
      rw [Matrix.mul_assoc (Hxx * S) Hxx S]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_comm).trans ?_
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ by rw [hS_ji i l]; ring
    have htr2b : ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        Hxx i j * Hxx k l * (S i k * S j l) = (Hxx * S * Hxx * S).trace := by
      rw [← htr2a]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        (Finset.sum_comm).trans ?_
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hHxx_lk l k]
    have htr_sq : ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        Hxx i j * Hxx k l * (S i j * S k l) = (Hxx * S).trace ^ 2 := by
      rw [htr1, sq]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hI : ∫ u, ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        (Hxx i j * Hxx k l) * (u i * u j * u k * u l) ∂π =
        ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
          Hxx i j * Hxx k l * (S i j * S k l + S i k * S j l + S i l * S j k) := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
        (hint_prod i j k l).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ (hint_prod i j k l).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
        (hint_prod i j k l).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ (hint_prod i j k l).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [integral_const_mul, TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS]
    rw [hsq_eq, hI]; simp_rw [mul_add, Finset.sum_add_distrib]; rw [htr_sq, htr2b, htr2a]; ring
  have hfro : ‖CFC.sqrt S * Hxx * CFC.sqrt S‖ ^ 2 = (Hxx * S * Hxx * S).trace := by
    have hM := Matrix.isHermitian_sqrt_mul_mul_sqrt S (isHermitian_of_isSymm hHxx)
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_of_isHermitian hM,
      hS.trace_sqrt_mul_mul_sqrt_mul_self Hxx]
  rw [hsec, hmean, hfro]; ring

open scoped Matrix.Norms.Frobenius MatrixOrder in
/-- General Gaussian moment ratio `ε` for quadratic `f` under `N(μ, S)` (`S.PosSemidef`):
`momentRatioEpsilon (multivariateGaussian μ S) f` equals
`⟪Hxy * S, S * Hxy⟫ / (2 ⟪c, S c⟫ + ⟪Hxx * S, S * Hxx⟫)` where `c = g + (Hxx + Hxy) μ`. -/
theorem gaussian_epsilon_general {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) (μ : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosSemidef) :
    let π := multivariateGaussian μ S
    let c := g + (Hxx + Hxy).toEuclideanLin μ
    momentRatioEpsilon π (quadraticPerformance g Hxx Hxy) =
      ⟪Hxy * S, S * Hxy⟫_ℝ / (2 * ⟪c, S.toEuclideanLin c⟫_ℝ + ⟪Hxx * S, S * Hxx⟫_ℝ) := by
  intro π c
  let π₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin T)) S
  let f := quadraticPerformance g Hxx Hxy
  have hmap : π = π₀.map (fun u ↦ μ + u) := multivariateGaussian_eq_map_add μ S
  have hSsym : Sᵀ = S := isSymm_of_isHermitian hS.isHermitian
  have hres : ∀ x y : EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual π f x y = ⟪x - μ, Hxy.toEuclideanLin (y - μ)⟫_ℝ := fun x y ↦ by
    rw [hhdCyclicResidual_def]
    simp only [f, π, quadraticPerformance_apply,
      hhdMarginalRating_quadraticPerformance_multivariateGaussian g hHxx hHxy μ hS]
    have hxy : ⟪x, Hxy.toEuclideanLin y⟫_ℝ = ⟪x - μ, Hxy.toEuclideanLin (y - μ)⟫_ℝ +
        ⟪x - μ, Hxy.toEuclideanLin μ⟫_ℝ - ⟪y - μ, Hxy.toEuclideanLin μ⟫_ℝ := by
      conv_lhs => rw [show x = (x - μ) + μ by abel, show y = (y - μ) + μ by abel]
      simp only [map_add, inner_add_left, inner_add_right,
        inner_toEuclideanLin_skew_self hHxy μ, inner_toEuclideanLin_skew hHxy μ (y - μ)]; ring
    have hq : ∀ z : EuclideanSpace ℝ (Fin T),
        ⟪z, Hxx.toEuclideanLin z⟫_ℝ - ⟪μ, Hxx.toEuclideanLin μ⟫_ℝ =
          ⟪z - μ, Hxx.toEuclideanLin (z - μ)⟫_ℝ + 2 * ⟪z - μ, Hxx.toEuclideanLin μ⟫_ℝ := fun z ↦ by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      rw [real_inner_comm (Hxx.toEuclideanLin z) μ, inner_toEuclideanLin_symm hHxx z μ]; ring
    have hg_eq : ⟪g, x - y⟫_ℝ = ⟪x - μ, g⟫_ℝ - ⟪y - μ, g⟫_ℝ := by
      rw [show x - y = (x - μ) - (y - μ) by abel, inner_sub_right, real_inner_comm g,
        real_inner_comm g]
    simp only [map_add, LinearMap.add_apply, inner_add_right]; linarith [hq x, hq y]
  have hnum : ∫ z : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual π f (z 0) (z 1) ^ 2 ∂(Measure.pi fun _ ↦ π) = ⟪Hxy * S, S * Hxy⟫_ℝ := by
    simp_rw [hres]
    have hmp : ∫ z : Fin 2 → EuclideanSpace ℝ (Fin T),
        ⟪z 0 - μ, Hxy.toEuclideanLin (z 1 - μ)⟫_ℝ ^ 2 ∂(Measure.pi fun _ ↦ π) =
        ∫ p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
          ⟪p.1 - μ, Hxy.toEuclideanLin (p.2 - μ)⟫_ℝ ^ 2 ∂(π.prod π) :=
      (measurePreserving_finTwoArrow π).integral_comp'
        (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
          ⟪p.1 - μ, Hxy.toEuclideanLin (p.2 - μ)⟫_ℝ ^ 2)
    rw [hmp]
    have := holderTriple_4_4_2
    have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        ⟪p.1 - μ, Hxy.toEuclideanLin (p.2 - μ)⟫_ℝ ^ 2) (π.prod π) := by
      rw [hmap, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        integrable_map_measure (by fun_prop) (by fun_prop)]
      simp only [Function.comp_def, Prod.map, add_sub_cancel_left]
      have hpt : (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
          ⟪p.1, Hxy.toEuclideanLin p.2⟫_ℝ ^ 2) =
          fun p ↦ (∑ i : Fin T, ∑ j : Fin T, Hxy i j * (p.2 j * p.1 i)) ^ 2 := funext fun p ↦ by
        congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpt]
      have hsum_mem : MemLp (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
          ∑ i : Fin T, ∑ j : Fin T, Hxy i j * (p.2 j * p.1 i)) 2 (π₀.prod π₀) :=
        memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
          (((memLp_coord_multivariateGaussian 0 S j 4 (by norm_num)).comp_measurePreserving
            measurePreserving_snd).fun_mul
            ((memLp_coord_multivariateGaussian 0 S i 4 (by norm_num)).comp_measurePreserving
            measurePreserving_fst)).const_mul _
      exact (memLp_two_iff_integrable_sq hsum_mem.aestronglyMeasurable).mp hsum_mem
    rw [integral_prod _ hint2, hmap, integral_map (by fun_prop)
      (hmap ▸ hint2.integral_prod_left.aestronglyMeasurable)]
    simp only [add_sub_cancel_left]
    have hinner : ∀ u : EuclideanSpace ℝ (Fin T),
        ∫ y, ⟪u, Hxy.toEuclideanLin (y - μ)⟫_ℝ ^ 2 ∂π =
          ⟪u, (Hxy * S * Hxyᵀ).toEuclideanLin u⟫_ℝ := fun u ↦ by
      rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      simp only [add_sub_cancel_left]
      let w := Hxyᵀ.toEuclideanLin u
      simp_rw [show ∀ v, ⟪u, Hxy.toEuclideanLin v⟫_ℝ = ⟪w, v⟫_ℝ from fun v ↦
        (inner_toEuclideanLin_left Hxyᵀ u v).symm.trans (by simp [w])]
      have hcov_eq : covarianceBilin π₀ w w = ∫ v, ⟪w, v⟫_ℝ ^ 2 ∂π₀ := by
        rw [covarianceBilin_apply IsGaussian.memLp_two_id]
        simp only [id_eq, π₀, integral_id_multivariateGaussian, sub_zero, sq]
      rw [← hcov_eq, covarianceBilin_multivariateGaussian hS, ← Matrix.inner_toEuclideanCLM,
        Matrix.toEuclideanCLM_apply, mul_toEuclideanLin, mul_toEuclideanLin]
      dsimp only [w]
      rw [inner_toEuclideanLin_left Hxyᵀ, Matrix.transpose_transpose]
    simp_rw [← hmap, hinner]
    have hsym_M : (Hxy * S * Hxyᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hSsym, Matrix.mul_assoc]
    rw [integral_inner_toEuclideanLin_self_multivariateGaussian 0 hS hsym_M, inner_zero_left,
      add_zero, hHxy, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
      ← frobenius_inner_skew_mul hHxy hSsym]
  have hden : 2 * variance (hhdMarginalRating π f) π =
      2 * ⟪c, S.toEuclideanLin c⟫_ℝ + ⟪Hxx * S, S * Hxx⟫_ℝ := by
    let L : EuclideanSpace ℝ (Fin T) → ℝ := fun u ↦ ⟪c, u⟫_ℝ
    let Q₂ : EuclideanSpace ℝ (Fin T) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Hxx.toEuclideanLin u⟫_ℝ
    have hvar_map : variance (hhdMarginalRating π f) π =
        variance (fun u ↦ (L u + Q₂ u) + (-(1 / 2 : ℝ) * (Hxx * S).trace)) π₀ := by
      rw [funext (hhdMarginalRating_quadraticPerformance_multivariateGaussian g hHxx hHxy μ hS),
        hmap, variance_map (by fun_prop) (by fun_prop)]
      congr 1; funext u
      simp only [Function.comp_def, add_sub_cancel_left, L, Q₂, real_inner_comm u c]; ring
    rw [hvar_map, variance_add_const (by fun_prop)]
    have hL_mem : MemLp L 2 π₀ := IsGaussian.memLp_dual π₀ (innerSL ℝ c) 2 (by norm_num)
    have hQ₂_mem : MemLp Q₂ 2 π₀ := (memLp_inner_self_multivariateGaussian 0 S Hxx).const_mul _
    have hcov0 : cov[L, Q₂; π₀] = 0 := by
      have hL0 : ∫ u, L u ∂π₀ = 0 := by
        change ∫ u, innerSL ℝ c u ∂π₀ = 0
        rw [(innerSL ℝ c).integral_comp_id_comm IsGaussian.integrable_id,
          integral_id_multivariateGaussian, map_zero]
      have hLQ0 : ∫ u, L u * Q₂ u ∂π₀ = 0 := by
        simpa [π₀, integral_id_multivariateGaussian] using
          IsGaussian.integral_comp_sub_eq_zero_of_odd π₀ (f := fun u ↦ L u * Q₂ u)
            (fun u ↦ by simp [L, Q₂, inner_neg_right, map_neg])
      rw [covariance_eq_sub hL_mem hQ₂_mem]
      change ∫ u, L u * Q₂ u ∂π₀ - (∫ u, L u ∂π₀) * ∫ u, Q₂ u ∂π₀ = 0
      rw [hLQ0, hL0, zero_mul, sub_zero]
    have hvarL : Var[L; π₀] = ⟪c, S.toEuclideanLin c⟫_ℝ := by
      rw [← covariance_self (Measurable.aemeasurable (by fun_prop)),
        ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hS, ← Matrix.inner_toEuclideanCLM,
        Matrix.toEuclideanCLM_apply]
    have hvarQ₂ : Var[Q₂; π₀] = (1 / 2 : ℝ) * ⟪Hxx * S, S * Hxx⟫_ℝ := by
      have hM := Matrix.isHermitian_sqrt_mul_mul_sqrt S (isHermitian_of_isSymm hHxx)
      have hfro : ‖CFC.sqrt S * Hxx * CFC.sqrt S‖ ^ 2 = ⟪Hxx * S, S * Hxx⟫_ℝ := by
        rw [frobenius_inner_symm_mul hHxx hSsym, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_of_isHermitian hM,
          hS.trace_sqrt_mul_mul_sqrt_mul_self Hxx]
      rw [show Q₂ = fun u ↦ (1 / 2 : ℝ) * ⟪u, Hxx.toEuclideanLin u⟫_ℝ from rfl,
        variance_const_mul, variance_quadraticForm_multivariateGaussian hS hHxx, hfro]; ring
    rw [show (fun u ↦ L u + Q₂ u) = L + Q₂ from rfl, variance_add hL_mem hQ₂_mem, hcov0, hvarL,
      hvarQ₂]; ring
  rw [momentRatioEpsilon_def, hnum, hden]

open scoped Matrix.Norms.Frobenius MatrixOrder in
/-- **Eq. (15) — Gaussian `ε` equals Frobenius ratio** (`main.tex:407`):
when `f` is quadratic, `π = multivariateGaussian μ_star S`, `S.PosDef`,
`g + (Hxx + Hxy) μ_star = 0`, and `Hxx ≠ 0`, `⟪Hxx * S, S * Hxx⟫ > 0` and
`momentRatioEpsilon π f = ⟪Hxy * S, S * Hxy⟫ / ⟪Hxx * S, S * Hxx⟫` equals
`‖CFC.sqrt S * Hxy * CFC.sqrt S‖ ^ 2 / ‖CFC.sqrt S * Hxx * CFC.sqrt S‖ ^ 2`. -/
theorem gaussian_epsilon_eq_frobenius_ratio {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) (hHxx_ne : Hxx ≠ 0)
    (μ_star : EuclideanSpace ℝ (Fin T)) {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef)
    (hstat : g + (Hxx + Hxy).toEuclideanLin μ_star = 0) :
    0 < ⟪Hxx * S, S * Hxx⟫_ℝ ∧
      momentRatioEpsilon (multivariateGaussian μ_star S) (quadraticPerformance g Hxx Hxy) =
        ⟪Hxy * S, S * Hxy⟫_ℝ / ⟪Hxx * S, S * Hxx⟫_ℝ ∧
      momentRatioEpsilon (multivariateGaussian μ_star S) (quadraticPerformance g Hxx Hxy) =
        ‖CFC.sqrt S * Hxy * CFC.sqrt S‖ ^ 2 / ‖CFC.sqrt S * Hxx * CFC.sqrt S‖ ^ 2 := by
  have hgen := gaussian_epsilon_general g hHxx hHxy μ_star hS.posSemidef
  dsimp only at hgen; rw [hstat, inner_zero_left, mul_zero, zero_add] at hgen
  have hSsym : S.IsSymm := isSymm_of_isHermitian hS.isHermitian
  have hnum : ⟪Hxy * S, S * Hxy⟫_ℝ = ‖CFC.sqrt S * Hxy * CFC.sqrt S‖ ^ 2 := by
    let M := CFC.sqrt S * Hxy * CFC.sqrt S
    have hR : (CFC.sqrt S)ᵀ = CFC.sqrt S := isSymm_of_isHermitian hS.posDef_cfc_sqrt.isHermitian
    have hM : Mᵀ = -M := by simp [M, Matrix.transpose_mul, hR, hHxy, Matrix.mul_assoc]
    rw [frobenius_inner_skew_mul hHxy hSsym, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hM, Matrix.neg_mul, Matrix.trace_neg,
      hS.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self Hxy]
  have hden : ⟪Hxx * S, S * Hxx⟫_ℝ = ‖CFC.sqrt S * Hxx * CFC.sqrt S‖ ^ 2 := by
    have hM := Matrix.isHermitian_sqrt_mul_mul_sqrt S (isHermitian_of_isSymm hHxx)
    rw [frobenius_inner_symm_mul hHxx hSsym, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_of_isHermitian hM,
      hS.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self Hxx]
  have hden_pos : 0 < ⟪Hxx * S, S * Hxx⟫_ℝ := by
    rw [hden]; refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hHxx_ne ?_)
    have h1 := congrArg (fun M ↦ (CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹) h0
    rwa [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hS.cfc_sqrt_mul_inv_cfc_sqrt, Matrix.mul_one, ← Matrix.mul_assoc,
      hS.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.one_mul] at h1
  exact ⟨hden_pos, hgen, hgen.trans (by rw [hnum, hden])⟩

open scoped Matrix.Norms.Frobenius in
/-- **Eq. (13) — Limiting cyclicity `ε` without mutation** (`main.tex:386-387`):
along `S(t) = covNoMutation S₀ Hxx t` and any mean solution `μ(t)` to `μ'(t) = S(t)(g + J μ(t))`
with `(-Hxx).PosDef` and `1 ≤ T`, `ε(t) → ⟪Hxy * Hxx⁻¹, Hxx⁻¹ * Hxy⟫ / T` as `t → ∞`. -/
theorem epsilon_no_mutation_limit {T : ℕ} (hT : 1 ≤ T)
    {S₀ Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} {g x_star : EuclideanSpace ℝ (Fin T)}
    (hS₀ : S₀.PosDef) (hneg : (-Hxx).PosDef) (hHxy : Hxyᵀ = -Hxy)
    (hstar : g + (Hxx + Hxy).toEuclideanLin x_star = 0)
    {μ : ℝ → EuclideanSpace ℝ (Fin T)}
    (hμ : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt μ ((covNoMutation S₀ Hxx t).toEuclideanLin
        (g + (Hxx + Hxy).toEuclideanLin (μ t))) t) :
    Tendsto (fun t : ℝ ↦ momentRatioEpsilon
        (multivariateGaussian (μ t) (covNoMutation S₀ Hxx t))
        (quadraticPerformance g Hxx Hxy))
      atTop (𝓝 (⟪Hxy * Hxx⁻¹, Hxx⁻¹ * Hxy⟫_ℝ / T)) := by
  have hHxx : Hxx.IsSymm := Matrix.isSymm_neg_iff.mp (isSymm_of_isHermitian hneg.isHermitian)
  obtain ⟨⟨C_S, _, hS_bound⟩, hS_lim⟩ := lemma4_covNoMutation_decay_of_negDef hS₀ hneg
  obtain ⟨C_μ, hC_μ, hμ_bound⟩ := mean_convergence_sans_mutation hS₀ hneg hHxy hstar hμ
  let J := Hxx + Hxy
  let S_t : ℝ → Matrix (Fin T) (Fin T) ℝ := fun t ↦ covNoMutation S₀ Hxx t
  let c : ℝ → EuclideanSpace ℝ (Fin T) := fun t ↦ g + J.toEuclideanLin (μ t)
  have hnum_lim : Tendsto (fun t : ℝ ↦ ⟪Hxy * (t • S_t t), (t • S_t t) * Hxy⟫_ℝ) atTop
      (𝓝 ⟪Hxy * Hxx⁻¹, Hxx⁻¹ * Hxy⟫_ℝ) := by
    have hnum_eq : ⟪Hxy * (-Hxx⁻¹), (-Hxx⁻¹) * Hxy⟫_ℝ = ⟪Hxy * Hxx⁻¹, Hxx⁻¹ * Hxy⟫_ℝ := by
      rw [Matrix.mul_neg, Matrix.neg_mul, inner_neg_left, inner_neg_right, neg_neg]
    rw [← hnum_eq]
    exact (tendsto_const_nhds.mul hS_lim).inner (𝕜 := ℝ) (hS_lim.mul tendsto_const_nhds)
  have hden2_lim : Tendsto (fun t : ℝ ↦ ⟪Hxx * (t • S_t t), (t • S_t t) * Hxx⟫_ℝ) atTop
      (𝓝 (T : ℝ)) := by
    have hHxx_unit : IsUnit Hxx.det := by
      have hdet := hneg.det_pos.ne'; rw [Matrix.det_neg] at hdet
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)
    have htr : ⟪Hxx * (-Hxx⁻¹), (-Hxx⁻¹) * Hxx⟫_ℝ = (T : ℝ) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_nonsing_inv Hxx hHxx_unit,
        Matrix.nonsing_inv_mul Hxx hHxx_unit, inner_neg_left, inner_neg_right, neg_neg,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Matrix.one_apply]
    rw [← htr]
    exact (tendsto_const_nhds.mul hS_lim).inner (𝕜 := ℝ) (hS_lim.mul tendsto_const_nhds)
  have hden1_lim : Tendsto (fun t : ℝ ↦ 2 * (t ^ 2 * ⟪c t, (S_t t).toEuclideanLin (c t)⟫_ℝ))
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ ↦ 2 * (Matrix.spectralNorm J ^ 2 * C_μ ^ 2 * C_S) / t)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hpd := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef (by linarith)).2.1
      have hquad : 0 ≤ ⟪c t, (S_t t).toEuclideanLin (c t)⟫_ℝ := by
        dsimp only [S_t]; rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
        exact hpd.posSemidef.dotProduct_mulVec_nonneg (c t).ofLp
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hc_eq : c t = J.toEuclideanLin (μ t - x_star) := by
        dsimp only [c]; rw [show g = -J.toEuclideanLin x_star from eq_neg_of_add_eq_zero_left hstar]
        simp only [neg_add_eq_sub, map_sub]
      have hc_norm : ‖c t‖ ≤ Matrix.spectralNorm J * C_μ / t := by
        rw [hc_eq]; exact (Matrix.norm_toEuclideanLin_le_spectralNorm J _).trans
          ((mul_le_mul_of_nonneg_left (hμ_bound t ht)
            (Matrix.spectralNorm_nonneg J)).trans_eq (by ring))
      have hS_norm : Matrix.spectralNorm (S_t t) ≤ C_S / t :=
        (Matrix.spectralNorm_le_frobenius_norm (S_t t)).trans (hS_bound t ht)
      have hc_nn : 0 ≤ Matrix.spectralNorm J * C_μ / t :=
        div_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg J) hC_μ.le) ht_pos.le
      calc 2 * (t ^ 2 * ⟪c t, (S_t t).toEuclideanLin (c t)⟫_ℝ)
          ≤ 2 * (t ^ 2 * (‖c t‖ * ‖(S_t t).toEuclideanLin (c t)‖)) := by
            gcongr; exact real_inner_le_norm _ _
        _ ≤ 2 * (t ^ 2 * (‖c t‖ * (Matrix.spectralNorm (S_t t) * ‖c t‖))) := by
            gcongr; exact Matrix.norm_toEuclideanLin_le_spectralNorm _ _
        _ ≤ 2 * (t ^ 2 * ((Matrix.spectralNorm J * C_μ / t) *
              ((C_S / t) * (Matrix.spectralNorm J * C_μ / t)))) := by
            gcongr; exact mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)
        _ = 2 * (Matrix.spectralNorm J ^ 2 * C_μ ^ 2 * C_S) / t := by field_simp [ht_pos.ne']
  refine (hnum_lim.div (by simpa only [zero_add] using hden1_lim.add hden2_lim)
    (by exact_mod_cast (by omega : T ≠ 0))).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpd := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht_pos.le).2.1
  have hsmul : ∀ A B : Matrix (Fin T) (Fin T) ℝ,
      ⟪A * (t • S_t t), (t • S_t t) * B⟫_ℝ = t ^ 2 * ⟪A * S_t t, S_t t * B⟫_ℝ := fun A B ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, frobenius_inner_smul_both]
  dsimp only [Pi.div_apply]
  rw [gaussian_epsilon_general g hHxx hHxy (μ t) hpd.posSemidef, hsmul Hxy Hxy, hsmul Hxx Hxx,
    show 2 * (t ^ 2 * ⟪c t, (S_t t).toEuclideanLin (c t)⟫_ℝ) +
        t ^ 2 * ⟪Hxx * S_t t, S_t t * Hxx⟫_ℝ =
        t ^ 2 * (2 * ⟪c t, (S_t t).toEuclideanLin (c t)⟫_ℝ + ⟪Hxx * S_t t, S_t t * Hxx⟫_ℝ) by
      ring, mul_div_mul_left _ _ (sq_pos_of_pos ht_pos).ne']

open scoped Matrix.Norms.Frobenius in
/-- **Eq. (14) — Scale invariance of steady-state `ε`** (`main.tex:396-399`):
scaling `D` by `c > 0` scales the steady-state covariance `S_star ↦ √c • S_star` and leaves
`momentRatioEpsilon` strictly invariant. -/
theorem steadyState_epsilon_scale_invariant {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy D : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) (hHxx_ne : Hxx ≠ 0)
    (μ_star : EuclideanSpace ℝ (Fin T)) {S_star : Matrix (Fin T) (Fin T) ℝ}
    (hS : S_star.PosDef) (hstat : g + (Hxx + Hxy).toEuclideanLin μ_star = 0)
    (hss : S_starᵀ * Hxx * S_star = -D) {c : ℝ} (hc : 0 < c) :
    ((Real.sqrt c • S_star)ᵀ * Hxx * (Real.sqrt c • S_star) = -(c • D)) ∧
      momentRatioEpsilon (multivariateGaussian μ_star (Real.sqrt c • S_star))
          (quadraticPerformance g Hxx Hxy) =
        momentRatioEpsilon (multivariateGaussian μ_star S_star)
          (quadraticPerformance g Hxx Hxy) := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hc.le, hss, smul_neg]
  · have hSc : (Real.sqrt c • S_star).PosDef := hS.smul (Real.sqrt_pos.mpr hc)
    rw [(gaussian_epsilon_eq_frobenius_ratio g hHxx hHxy hHxx_ne μ_star hSc hstat).2.1,
      (gaussian_epsilon_eq_frobenius_ratio g hHxx hHxy hHxx_ne μ_star hS hstat).2.1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, frobenius_inner_smul_both]
    exact mul_div_mul_left _ _ (sq_pos_of_pos (Real.sqrt_pos.mpr hc)).ne'

/-- **§1.4 Logit Equilibrium Gaussian Density** (`main.tex:415`):
for quadratic `f` with `(-Hxx).PosDef`, `Hxyᵀ = -Hxy`, `g + (Hxx + Hxy) μ_star = 0`, and `0 < β`,
setting `S_star := β⁻¹ • (-Hxx)⁻¹` yields `S_star.PosDef` and a log-density affine in the
marginal rating `hhdMarginalRating (N(μ_star, S_star)) f` with slope `β`. -/
theorem logit_equilibrium_iff_gaussian {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hneg : (-Hxx).PosDef) (hHxy : Hxyᵀ = -Hxy) (μ_star : EuclideanSpace ℝ (Fin T))
    (hstat : g + (Hxx + Hxy).toEuclideanLin μ_star = 0) {β : ℝ} (hβ : 0 < β) :
    let S_star : Matrix (Fin T) (Fin T) ℝ := β⁻¹ • (-Hxx)⁻¹
    S_star.PosDef ∧ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin T),
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ_star S_star x) =
        β * hhdMarginalRating (multivariateGaussian μ_star S_star)
          (quadraticPerformance g Hxx Hxy) x + C := by
  intro S_star
  have hHxx : Hxx.IsSymm := Matrix.isSymm_neg_iff.mp (isSymm_of_isHermitian hneg.isHermitian)
  have hS_pd : S_star.PosDef := hneg.inv.smul (inv_pos.mpr hβ)
  have hS_inv : S_star⁻¹ = β • (-Hxx) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hneg.det_pos.ne')])
  let c0 : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin T) : ℝ) / 2) * S_star.det ^ (-(1 : ℝ) / 2)
  have hc0_pos : 0 < c0 := mul_pos (by positivity) (Real.rpow_pos_of_pos hS_pd.det_pos _)
  refine ⟨hS_pd, Real.log c0 + β * ((1 / 2 : ℝ) * (Hxx * S_star).trace), fun x ↦ ?_⟩
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    Real.log_mul hc0_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hS_inv, map_smul, map_neg,
    LinearMap.smul_apply, LinearMap.neg_apply, real_inner_smul_right, inner_neg_right,
    hhdMarginalRating_quadraticPerformance_multivariateGaussian g hHxx hHxy μ_star hS_pd.posSemidef,
    hstat, inner_zero_right, zero_add]
  change Real.log c0 + -((x - μ_star) |> fun u ↦ β * -⟪u, Hxx.toEuclideanLin u⟫_ℝ) / 2 = _
  ring

open scoped Matrix.Norms.Frobenius in
/-- **§1.4 Logit Steady-State Cyclicity `ε`** (`main.tex:415`):
under the logit steady-state Gaussian `N(μ_star, β⁻¹ • (-Hxx)⁻¹)` with `1 ≤ T`, `momentRatioEpsilon`
equals `⟪Hxy * Hxx⁻¹, Hxx⁻¹ * Hxy⟫ / T`, matching the mutation-free limit. -/
theorem logit_steadyState_epsilon {T : ℕ} (hT : 1 ≤ T)
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hneg : (-Hxx).PosDef) (hHxy : Hxyᵀ = -Hxy) (μ_star : EuclideanSpace ℝ (Fin T))
    (hstat : g + (Hxx + Hxy).toEuclideanLin μ_star = 0) {β : ℝ} (hβ : 0 < β) :
    let S_star : Matrix (Fin T) (Fin T) ℝ := β⁻¹ • (-Hxx)⁻¹
    momentRatioEpsilon (multivariateGaussian μ_star S_star) (quadraticPerformance g Hxx Hxy) =
      ⟪Hxy * Hxx⁻¹, Hxx⁻¹ * Hxy⟫_ℝ / T := by
  intro S_star
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hHxx : Hxx.IsSymm := Matrix.isSymm_neg_iff.mp (isSymm_of_isHermitian hneg.isHermitian)
  have hHxx_ne : Hxx ≠ 0 := fun h0 ↦ by
    have hdet := hneg.det_pos; rw [h0, neg_zero, Matrix.det_zero] at hdet; exact lt_irrefl 0 hdet
  have hHxx_unit : IsUnit Hxx.det := by
    have hdet := hneg.det_pos.ne'; rw [Matrix.det_neg] at hdet
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)
  have hS_eq : S_star = (-β⁻¹) • Hxx⁻¹ := by
    dsimp only [S_star]; rw [matrix_inv_neg, smul_neg, neg_smul]
  have hsmul : ∀ A B : Matrix (Fin T) (Fin T) ℝ,
      ⟪A * S_star, S_star * B⟫_ℝ = (β⁻¹) ^ 2 * ⟪A * Hxx⁻¹, Hxx⁻¹ * B⟫_ℝ := fun A B ↦ by
    rw [hS_eq, Matrix.mul_smul, Matrix.smul_mul, frobenius_inner_smul_both, neg_sq]
  have hden_eq : ⟪Hxx * Hxx⁻¹, Hxx⁻¹ * Hxx⟫_ℝ = (T : ℝ) := by
    rw [Matrix.mul_nonsing_inv Hxx hHxx_unit, Matrix.nonsing_inv_mul Hxx hHxx_unit,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Matrix.one_apply]
  rw [(gaussian_epsilon_eq_frobenius_ratio g hHxx hHxy hHxx_ne μ_star
      (hneg.inv.smul (inv_pos.mpr hβ)) hstat).2.1,
    hsmul Hxy Hxy, hsmul Hxx Hxx, hden_eq,
    mul_div_mul_left _ _ (sq_pos_of_pos (inv_pos.mpr hβ)).ne']

/-- Ornstein–Uhlenbeck Fokker–Planck operator
`-div(π (g + J x)) + c_diff * div(D ∇π)` for `dx = (g + J x) dt + √(2 c_diff) √D dW_t`
(`c_diff = 1 / 2` corresponds to `dx = (g + J x) dt + √D dW_t`). -/
noncomputable def ouFokkerPlanckRHS {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) (J D : Matrix (Fin T) (Fin T) ℝ) (c_diff : ℝ)
    (π : EuclideanSpace ℝ (Fin T) → ℝ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  -divergenceEuclid (fun y ↦ π y • (g + J.toEuclideanLin y)) x +
    c_diff * divergenceEuclid (fun y ↦ D.toEuclideanLin (gradient π y)) x

lemma ouFokkerPlanckRHS_def {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) (J D : Matrix (Fin T) (Fin T) ℝ) (c_diff : ℝ)
    (π : EuclideanSpace ℝ (Fin T) → ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    ouFokkerPlanckRHS g J D c_diff π x =
      -divergenceEuclid (fun y ↦ π y • (g + J.toEuclideanLin y)) x +
        c_diff * divergenceEuclid (fun y ↦ D.toEuclideanLin (gradient π y)) x := by
  unfold ouFokkerPlanckRHS; rfl

/-- **§1.4 Ornstein–Uhlenbeck Steady-State Lyapunov PDE** (`main.tex:419` corrected):
for `S_star.PosDef`, `D.IsSymm`, and `g + J μ_star = 0`, `N(μ_star, S_star)` is stationary for the
OU Fokker–Planck operator iff `J * S_star + S_star * Jᵀ = -((2 * c_diff) • D)`. -/
theorem ou_steady_state_lyapunov_pde {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {J D : Matrix (Fin T) (Fin T) ℝ}
    (hD : D.IsSymm) (μ_star : EuclideanSpace ℝ (Fin T))
    {S_star : Matrix (Fin T) (Fin T) ℝ} (hS : S_star.PosDef) (c_diff : ℝ)
    (hstat : g + J.toEuclideanLin μ_star = 0) :
    (∀ x : EuclideanSpace ℝ (Fin T),
      ouFokkerPlanckRHS g J D c_diff
        (TauCeti.Probability.multivariateGaussianPDFReal μ_star S_star) x = 0) ↔
      J * S_star + S_star * Jᵀ = -((2 * c_diff) • D) := by
  let π := TauCeti.Probability.multivariateGaussianPDFReal μ_star S_star
  let M : Matrix (Fin T) (Fin T) ℝ := J * S_star + S_star * Jᵀ + (2 * c_diff) • D
  have hSsym : S_starᵀ = S_star := isSymm_of_isHermitian hS.isHermitian
  have hSinv_sym : S_star⁻¹ᵀ = S_star⁻¹ := isSymm_of_isHermitian hS.inv.isHermitian
  have hM_sym : M.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [M]
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSsym, Matrix.transpose_smul, hD.eq]; abel
  have hinv_r := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hinv_l := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hrhs : ∀ x : EuclideanSpace ℝ (Fin T), ouFokkerPlanckRHS g J D c_diff π x =
      π x * ((1 / 2 : ℝ) * ⟪x - μ_star,
          (S_star⁻¹ * M * S_star⁻¹).toEuclideanLin (x - μ_star)⟫_ℝ -
        (J.trace + c_diff * (D * S_star⁻¹).trace)) := fun x ↦ by
    have hdrift_eq : (fun y : EuclideanSpace ℝ (Fin T) ↦ π y • (g + J.toEuclideanLin y)) =
        fun y ↦ π y • J.toEuclideanLin (y - μ_star) := funext fun y ↦ by
      rw [eq_neg_of_add_eq_zero_left hstat, neg_add_eq_sub, ← map_sub]
    have hquad_M : (1 / 2 : ℝ) * ⟪x - μ_star, (S_star⁻¹ * M * S_star⁻¹).toEuclideanLin
        (x - μ_star)⟫_ℝ = ⟪x - μ_star, (S_star⁻¹ * J).toEuclideanLin (x - μ_star)⟫_ℝ +
          c_diff * ⟪x - μ_star, (S_star⁻¹ * D * S_star⁻¹).toEuclideanLin (x - μ_star)⟫_ℝ := by
      have hMsplit : S_star⁻¹ * M * S_star⁻¹ =
          S_star⁻¹ * J + Jᵀ * S_star⁻¹ + (2 * c_diff) • (S_star⁻¹ * D * S_star⁻¹) := by
        simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [Matrix.mul_assoc S_star⁻¹ (J * S_star) S_star⁻¹, Matrix.mul_assoc J S_star S_star⁻¹,
          hinv_r, Matrix.mul_one, ← Matrix.mul_assoc S_star⁻¹ S_star Jᵀ, hinv_l, Matrix.one_mul]
      have htr : ⟪x - μ_star, (Jᵀ * S_star⁻¹).toEuclideanLin (x - μ_star)⟫_ℝ =
          ⟪x - μ_star, (S_star⁻¹ * J).toEuclideanLin (x - μ_star)⟫_ℝ := by
        rw [show Jᵀ * S_star⁻¹ = (S_star⁻¹ * J)ᵀ by rw [Matrix.transpose_mul, hSinv_sym],
          ← inner_toEuclideanLin_left, real_inner_comm]
      rw [hMsplit, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, inner_add_right, inner_add_right, real_inner_smul_right, htr]; ring
    have hlin_eq : ⟪S_star⁻¹.toEuclideanLin (x - μ_star), J.toEuclideanLin (x - μ_star)⟫_ℝ =
        ⟪x - μ_star, (S_star⁻¹ * J).toEuclideanLin (x - μ_star)⟫_ℝ := by
      rw [inner_toEuclideanLin_left, hSinv_sym, mul_toEuclideanLin]
    rw [ouFokkerPlanckRHS_def, hdrift_eq,
      divergenceEuclid_smul_affine (hasGradientAt_gaussianPDFReal μ_star hS x).hasFDerivAt J μ_star,
      divergenceEuclid_mul_gradient_multivariateGaussianPDFReal μ_star hS D x,
      inner_neg_left, real_inner_smul_left, hlin_eq, hquad_M]; ring
  have hπ_pos := TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ_star
  refine ⟨fun hzero ↦ ?_, fun hlyap x ↦ ?_⟩
  · have hμ0 := hzero μ_star
    rw [hrhs, sub_self, map_zero, inner_zero_right, mul_zero, zero_sub, mul_neg, neg_eq_zero,
      mul_eq_zero] at hμ0
    have htr0 := hμ0.resolve_left (hπ_pos μ_star).ne'
    have hquad0 : ∀ v : EuclideanSpace ℝ (Fin T), ⟪v, M.toEuclideanLin v⟫_ℝ = 0 := fun v ↦ by
      let x := μ_star + S_star.toEuclideanLin v
      have hx := hzero x; rw [hrhs, htr0, sub_zero, mul_eq_zero] at hx
      have hx3 := (mul_eq_zero.mp (hx.resolve_left (hπ_pos x).ne')).resolve_left (by norm_num)
      have hxv : S_star⁻¹.toEuclideanLin (x - μ_star) = v := by
        simp only [x, add_sub_cancel_left]; exact inv_toEuclideanLin_cancel hS v
      rwa [mul_toEuclideanLin, mul_toEuclideanLin,
        ← inner_toEuclideanLin_symm (isSymm_of_isHermitian hS.inv.isHermitian), hxv] at hx3
    have hM0 : M = 0 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦
      ext_inner_left ℝ fun u ↦ by
        have huv := hquad0 (u + v)
        simp only [map_add, inner_add_left, inner_add_right, hquad0 u, hquad0 v] at huv
        rw [real_inner_comm (M.toEuclideanLin u) v, inner_toEuclideanLin_symm hM_sym u v] at huv
        rw [map_zero, LinearMap.zero_apply, inner_zero_right]; linarith
    exact eq_neg_of_add_eq_zero_left hM0
  · have hM0 : M = 0 := by simp [M, hlyap]
    have htr0 : J.trace + c_diff * (D * S_star⁻¹).trace = 0 := by
      have h := congrArg (fun A : Matrix (Fin T) (Fin T) ℝ ↦ (A * S_star⁻¹).trace) hM0
      simp only [M, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Matrix.zero_mul, Matrix.trace_zero] at h
      rw [Matrix.mul_assoc J, hinv_r, Matrix.mul_one,
        Matrix.trace_mul_comm (S_star * Jᵀ) S_star⁻¹, ← Matrix.mul_assoc, hinv_l,
        Matrix.one_mul, Matrix.trace_transpose] at h; linarith
    rw [hrhs, hM0, Matrix.mul_zero, Matrix.zero_mul, map_zero, LinearMap.zero_apply,
      inner_zero_right, mul_zero, htr0, sub_zero, mul_zero]

/-- **General impossibility of the symmetric Lyapunov equation (`main.tex:419`) when `Hxy ≠ 0`**:
if `Hxx.IsSymm`, `Hxyᵀ = -Hxy`, `D.IsSymm`, and `S_star.PosDef`, then
`S_star * (Hxx + Hxy) + (Hxx + Hxy) * S_star = -D` implies `Hxy = 0`. -/
theorem ou_symmetric_lyapunov_no_posDef_of_skew_ne_zero {T : ℕ}
    {Hxx Hxy D S_star : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) (hD : D.IsSymm) (hS : S_star.PosDef)
    (hlyap : S_star * (Hxx + Hxy) + (Hxx + Hxy) * S_star = -D) :
    Hxy = 0 := by
  have hSsym : S_starᵀ = S_star := isSymm_of_isHermitian hS.isHermitian
  have htr := congrArg Matrix.transpose hlyap
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hSsym,
    Matrix.transpose_neg, hD.eq, Matrix.transpose_add, hHxx.eq, hHxy] at htr
  have hskew_lyap : S_star * Hxy + Hxy * S_star = 0 := by
    have h2 : (2 : ℝ) • (S_star * Hxy + Hxy * S_star) = 0 := by
      calc (2 : ℝ) • (S_star * Hxy + Hxy * S_star)
          = (S_star * (Hxx + Hxy) + (Hxx + Hxy) * S_star) -
              ((Hxx + -Hxy) * S_star + S_star * (Hxx + -Hxy)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, two_smul]
            abel
        _ = 0 := by rw [hlyap, htr, sub_self]
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2
  let b := hS.isHermitian.eigenvectorBasis
  have hzero_mat : ∀ i j : Fin T, ⟪b i, Hxy.toEuclideanLin (b j)⟫_ℝ = 0 := fun i j ↦ by
    have hbv : ∀ k : Fin T, S_star.toEuclideanLin (b k) = hS.isHermitian.eigenvalues k • b k :=
      fun k ↦ by ext m; exact congrFun (hS.isHermitian.mulVec_eigenvectorBasis k) m
    have heig : ⟪b i, (S_star * Hxy + Hxy * S_star).toEuclideanLin (b j)⟫_ℝ =
        (hS.isHermitian.eigenvalues i + hS.isHermitian.eigenvalues j) *
          ⟪b i, Hxy.toEuclideanLin (b j)⟫_ℝ := by
      rw [map_add, LinearMap.add_apply, mul_toEuclideanLin, mul_toEuclideanLin, inner_add_right,
        ← inner_toEuclideanLin_symm hSsym, hbv i, hbv j, real_inner_smul_left, map_smul,
        real_inner_smul_right]; ring
    rw [hskew_lyap, map_zero, LinearMap.zero_apply, inner_zero_right] at heig
    exact (mul_eq_zero.mp heig.symm).resolve_left
      (add_pos (hS.eigenvalues_pos i) (hS.eigenvalues_pos j)).ne'
  refine Matrix.toEuclideanLin.injective (b.toBasis.ext fun j ↦ ?_)
  rw [map_zero, LinearMap.zero_apply]; refine ext_inner_left ℝ fun v ↦ ?_
  change ⟪v, Hxy.toEuclideanLin (b j)⟫_ℝ = ⟪v, 0⟫_ℝ
  rw [← b.sum_repr' v, sum_inner, inner_zero_right]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, hzero_mat i j, mul_zero]

/-- **§1.4 OU Lyapunov Erratum Witness** (`main.tex:419`): for non-commuting `Hxx`, `Hxy ≠ 0`,
and `D = 1` on `Fin 2`, there exists a `PosDef` steady-state covariance `S_star` solving the true
asymmetric Lyapunov equation `J * S_star + S_star * Jᵀ = -1`, whereas `main.tex:419`'s literal
symmetric equation `S_star * J + J * S_star = -1` has NO positive-definite solution. -/
theorem ou_symmetric_lyapunov_counterexample :
    let Hxx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let Hxy : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let J := Hxx + Hxy
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S_star : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 9, -1 / 18; -1 / 18, 5 / 18]
    Hxx.IsSymm ∧ Hxyᵀ = -Hxy ∧ Hxy ≠ 0 ∧ Hxx * Hxy ≠ Hxy * Hxx ∧
      S_star.PosDef ∧ J * S_star + S_star * Jᵀ = -D ∧
      ¬ ∃ S_bad : Matrix (Fin 2) (Fin 2) ℝ, S_bad.PosDef ∧ S_bad * J + J * S_bad = -D := by
  intro Hxx Hxy J D S_star
  have hHxx : Hxx.IsSymm := Matrix.isSymm_diagonal _
  have hHxy : Hxyᵀ = -Hxy := by ext i j; fin_cases i <;> fin_cases j <;> simp [Hxy]
  have hHxy_ne : Hxy ≠ 0 := fun h0 ↦ by simpa [Hxy] using congrFun (congrFun h0 0) 1
  have hnoncomm : Hxx * Hxy ≠ Hxy * Hxx := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1; norm_num [Hxx, Hxy] at h01
  have hS_pd : S_star.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [S_star]) fun x hx ↦ by
    have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hquad : star x ⬝ᵥ S_star *ᵥ x =
        (4 / 9 : ℝ) * (x 0 - (1 / 8 : ℝ) * x 1) ^ 2 + (39 / 144 : ℝ) * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, S_star, Fin.sum_univ_two]; ring
    rw [hquad]
    rcases h01 with h0 | h1
    · by_cases hx1 : x 1 = 0 <;> [simp [hx1, sq_pos_iff.mpr h0]; positivity]
    · positivity
  have hlyap : J * S_star + S_star * Jᵀ = -D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [J, Hxx, Hxy, S_star, D, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hHxx, hHxy, hHxy_ne, hnoncomm, hS_pd, hlyap, fun ⟨S_bad, hbad_pd, hbad⟩ ↦
    hHxy_ne (ou_symmetric_lyapunov_no_posDef_of_skew_ne_zero hHxx hHxy Matrix.isSymm_one
      hbad_pd hbad)⟩

end SteadyStatesAndEpsilon

end Papers.arxiv_2402_06005
