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

public import Papers.arxiv_2402_06005.Replicator.GaussianPDE

import PaperLib.Analysis.Matrix.CurveDeriv
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Lemma 4: Covariance and Mean Dynamics Sans Mutation

This module formalizes the mutation-free (`D = 0`) Gaussian replicator dynamics from Section 1.3
of Cebra and Strang (`arXiv:2402.06005v1`, `main.tex:345-363`):

- `covNoMutation`: explicit trajectory `S(t) = (S₀⁻¹ - t • Hxx)⁻¹`.
- `lemma4_covNoMutation_posDef_of_negSemidef`: global positive definiteness and Riccati ODE when
  `(-Hxx).PosSemidef`.
- `lemma4_covNoMutation_decay_of_negDef`: `O(t⁻¹)` Frobenius decay and `t • S(t) → -Hxx⁻¹` when
  `(-Hxx).PosDef`.
- `lemma4_negSemidef_zero_counterexample`: erratum witness at `Hxx = 0` where `S(t) = S₀` does
  not vanish as `t → ∞`.
- `lemma4_covNoMutation_blowup_of_not_negSemidef`: finite-time blow-up when `¬ (-Hxx).PosSemidef`.
- `mean_convergence_sans_mutation`: `O(t⁻¹)` convergence of the mean trajectory `μ(t) → x_star`.
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

section NoMutationDynamics

/-- Covariance trajectory without mutation: `S(t) = (S₀⁻¹ - t • Hxx)⁻¹` (`main.tex:345`). -/
noncomputable def covNoMutation {T : ℕ} (S₀ Hxx : Matrix (Fin T) (Fin T) ℝ) (t : ℝ) :
    Matrix (Fin T) (Fin T) ℝ :=
  (S₀⁻¹ - t • Hxx)⁻¹

lemma covNoMutation_def {T : ℕ} (S₀ Hxx : Matrix (Fin T) (Fin T) ℝ) :
    covNoMutation S₀ Hxx = fun t ↦ (S₀⁻¹ - t • Hxx)⁻¹ := by
  unfold covNoMutation; rfl

@[simp]
theorem covNoMutation_apply {T : ℕ} (S₀ Hxx : Matrix (Fin T) (Fin T) ℝ) (t : ℝ) :
    covNoMutation S₀ Hxx t = (S₀⁻¹ - t • Hxx)⁻¹ := by
  rw [covNoMutation_def]

/-- **Lemma 4 (Part 1 — Global existence and ODE for negative semidefinite `Hxx`)**
(`main.tex:345-350`): if `S₀.PosDef` and `(-Hxx).PosSemidef`, then for all `t ≥ 0`,
`S₀⁻¹ - t • Hxx` and `covNoMutation S₀ Hxx t` are positive definite, and `covNoMutation S₀ Hxx`
satisfies the Riccati ODE `S'(t) = S(t)ᵀ * Hxx * S(t)`. -/
theorem lemma4_covNoMutation_posDef_of_negSemidef {T : ℕ}
    {S₀ Hxx : Matrix (Fin T) (Fin T) ℝ} (hS₀ : S₀.PosDef) (hneg : (-Hxx).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    (S₀⁻¹ - t • Hxx).PosDef ∧ (covNoMutation S₀ Hxx t).PosDef ∧
      HasDerivAt (covNoMutation S₀ Hxx)
        ((covNoMutation S₀ Hxx t)ᵀ * Hxx * covNoMutation S₀ Hxx t) t := by
  have hprec : (S₀⁻¹ - t • Hxx).PosDef := by
    rw [sub_eq_add_neg, ← smul_neg]
    exact hS₀.inv.add_posSemidef (hneg.smul ht)
  have hcov : (covNoMutation S₀ Hxx t).PosDef := by rw [covNoMutation_apply]; exact hprec.inv
  have hP : HasDerivAt (fun s : ℝ ↦ S₀⁻¹ - s • Hxx) (-Hxx) t :=
    Matrix.hasDerivAt_iff_forall_entry.mpr fun i j ↦ by
      simpa using ((hasDerivAt_id t).mul_const (Hxx i j)).const_sub (S₀⁻¹ i j)
  have hinv := Matrix.hasDerivAt_inv_of_posDef hP hprec
  have hfun : (fun s : ℝ ↦ (S₀⁻¹ - s • Hxx)⁻¹) = covNoMutation S₀ Hxx :=
    funext fun s ↦ (covNoMutation_apply S₀ Hxx s).symm
  rw [hfun] at hinv
  have hsym : (covNoMutation S₀ Hxx t)ᵀ = covNoMutation S₀ Hxx t :=
    isSymm_of_isHermitian hcov.isHermitian
  have hderiv_eq : -((S₀⁻¹ - t • Hxx)⁻¹ * (-Hxx) * (S₀⁻¹ - t • Hxx)⁻¹) =
      (covNoMutation S₀ Hxx t)ᵀ * Hxx * covNoMutation S₀ Hxx t := by
    rw [hsym, covNoMutation_apply]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [hderiv_eq] at hinv
  exact ⟨hprec, hcov, hinv⟩

private lemma minEigenvalue_neg_posDef_mul_le_inv_sub {T : ℕ} [Nonempty (Fin T)]
    {S₀ Hxx : Matrix (Fin T) (Fin T) ℝ} (hS₀ : S₀.PosDef) (hneg : (-Hxx).PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    t * hneg.isHermitian.minEigenvalue ≤
      (lemma4_covNoMutation_posDef_of_negSemidef
        hS₀ hneg.posSemidef ht).1.isHermitian.minEigenvalue := by
  have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht).1
  obtain ⟨i, hi⟩ := hprec.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  let v := hprec.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hprec.isHermitian.eigenvectorBasis.orthonormal.1 i
  have h1 : 0 ≤ ⟪v, S₀⁻¹.toEuclideanLin v⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    exact hS₀.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have h2 : hneg.isHermitian.minEigenvalue ≤ ⟪v, (-Hxx).toEuclideanLin v⟫_ℝ := by
    have hle := hneg.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
    simpa only [RCLike.re_to_real, hv_norm, one_pow, mul_one] using hle
  have hv_eig : (S₀⁻¹ - t • Hxx).toEuclideanLin v = hprec.isHermitian.eigenvalues i • v := by
    ext j; exact congrFun (hprec.isHermitian.mulVec_eigenvectorBasis i) j
  have hquad : ⟪v, (S₀⁻¹ - t • Hxx).toEuclideanLin v⟫_ℝ =
      ⟪v, S₀⁻¹.toEuclideanLin v⟫_ℝ + t * ⟪v, (-Hxx).toEuclideanLin v⟫_ℝ := by
    rw [show S₀⁻¹ - t • Hxx = S₀⁻¹ + t • (-Hxx) by rw [smul_neg, sub_eq_add_neg],
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      real_inner_smul_right]
  have hquad_v : ⟪v, (S₀⁻¹ - t • Hxx).toEuclideanLin v⟫_ℝ = hprec.isHermitian.eigenvalues i := by
    rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; simp
  rw [← hi, ← hquad_v, hquad]
  nlinarith [ht, h1, h2]

open scoped Matrix.Norms.Frobenius in
/-- **Lemma 4 (Part 2 — `O(t⁻¹)` decay and asymptotic limit for negative definite `Hxx`)**
(`main.tex:350-355`): if `S₀.PosDef` and `(-Hxx).PosDef`, then `‖covNoMutation S₀ Hxx t‖ = O(t⁻¹)`
and `t • covNoMutation S₀ Hxx t → -Hxx⁻¹` as `t → ∞`. -/
theorem lemma4_covNoMutation_decay_of_negDef {T : ℕ}
    {S₀ Hxx : Matrix (Fin T) (Fin T) ℝ} (hS₀ : S₀.PosDef) (hneg : (-Hxx).PosDef) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ‖covNoMutation S₀ Hxx t‖ ≤ C / t) ∧
      Tendsto (fun t : ℝ ↦ t • covNoMutation S₀ Hxx t) atTop (𝓝 (-Hxx⁻¹)) := by
  refine ⟨?_, ?_⟩
  · by_cases hT : T = 0
    · subst hT
      exact ⟨1, one_pos, fun t _ ↦ by
        rw [Subsingleton.elim (covNoMutation S₀ Hxx t) 0, norm_zero]; positivity⟩
    · have : Nonempty (Fin T) := ⟨⟨0, Nat.pos_of_ne_zero hT⟩⟩
      let lamMin := hneg.isHermitian.minEigenvalue
      refine ⟨(T : ℝ) / lamMin, div_pos (by exact_mod_cast Nat.pos_of_ne_zero hT)
        hneg.minEigenvalue_pos, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht_pos.le).1
      have hspec : Matrix.spectralNorm (covNoMutation S₀ Hxx t) ≤ (t * lamMin)⁻¹ := by
        rw [covNoMutation_apply, Matrix.spectralNorm_eq_l2OpNorm,
          hprec.l2_opNorm_inv_eq_inv_minEigenvalue]
        exact inv_anti₀ (mul_pos ht_pos hneg.minEigenvalue_pos)
          (minEigenvalue_neg_posDef_mul_le_inv_sub hS₀ hneg ht_pos.le)
      calc ‖covNoMutation S₀ Hxx t‖
          ≤ (T : ℝ) * Matrix.spectralNorm (covNoMutation S₀ Hxx t) :=
            frobenius_norm_le_card_mul_spectralNorm _
        _ ≤ (T : ℝ) * (t * lamMin)⁻¹ := mul_le_mul_of_nonneg_left hspec (Nat.cast_nonneg T)
        _ = ((T : ℝ) / lamMin) / t := by ring
  · have hev : (fun t : ℝ ↦ t • covNoMutation S₀ Hxx t) =ᶠ[atTop]
        fun t : ℝ ↦ (t⁻¹ • S₀⁻¹ - Hxx)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht.le).1
      have hmul : (t⁻¹ • S₀⁻¹ - Hxx) * (t • covNoMutation S₀ Hxx t) = 1 := by
        rw [show t⁻¹ • S₀⁻¹ - Hxx = t⁻¹ • (S₀⁻¹ - t • Hxx) by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul],
          covNoMutation_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ ht.ne', one_smul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hprec.det_pos.ne')]
      exact (Matrix.inv_eq_right_inv hmul).symm
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • S₀⁻¹ - Hxx) atTop (𝓝 (-Hxx)) := by
      have h0 : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
      simpa using (h0.smul_const S₀⁻¹).sub_const Hxx
    have hinv_lim := hneg.tendsto_inv hlim
    rw [matrix_inv_neg] at hinv_lim
    exact hinv_lim.congr' hev.symm

/-- **Lemma 4 Erratum Counterexample** (`main.tex:348, 350`): when `Hxx = 0` (which is negative
semidefinite!), `covNoMutation S₀ 0 t = S₀` is constant for all `t`, so `S(t)` does NOT converge
to `0` as `t → ∞` whenever `1 ≤ T` and `S₀.PosDef`. -/
theorem lemma4_negSemidef_zero_counterexample {T : ℕ} (hT : 1 ≤ T)
    {S₀ : Matrix (Fin T) (Fin T) ℝ} (hS₀ : S₀.PosDef) :
    (-(0 : Matrix (Fin T) (Fin T) ℝ)).PosSemidef ∧
      (∀ t : ℝ, covNoMutation S₀ 0 t = S₀) ∧
      ¬ Tendsto (covNoMutation S₀ 0) atTop (𝓝 0) := by
  have hconst : ∀ t : ℝ, covNoMutation S₀ 0 t = S₀ := fun t ↦ by
    let _ := hS₀.isUnit.invertible
    simp [covNoMutation_apply, Matrix.inv_inv_of_invertible]
  refine ⟨by simpa using Matrix.PosSemidef.zero, hconst, fun hlim ↦ ?_⟩
  have hEq : S₀ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ (hconst t).symm)) hlim
  have hdet := hS₀.det_pos
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [hEq, Matrix.det_zero] at hdet
  exact lt_irrefl 0 hdet

open scoped Matrix.Norms.Frobenius MatrixOrder in
/-- **Lemma 4 (Part 3 — Finite-time divergence when `Hxx` is not negative semidefinite)**
(`main.tex:350`): if `S₀.PosDef`, `Hxx.IsSymm`, and `¬ (-Hxx).PosSemidef`, then there exists
`t_star > 0` (`t_star = 1 / λ_max(S₀^{1/2} Hxx S₀^{1/2})`) such that
`(1 - t_star • (S₀ * Hxx)).det = 0`, `S₀⁻¹ - t • Hxx` is `PosDef` for all `t ∈ [0, t_star)`, and
`‖covNoMutation S₀ Hxx t‖ → ∞` as `t → t_star⁻`. -/
theorem lemma4_covNoMutation_blowup_of_not_negSemidef {T : ℕ}
    {S₀ Hxx : Matrix (Fin T) (Fin T) ℝ} (hS₀ : S₀.PosDef) (hHxx : Hxx.IsSymm)
    (hnot : ¬ (-Hxx).PosSemidef) :
    ∃ t_star : ℝ, 0 < t_star ∧ (1 - t_star • (S₀ * Hxx)).det = 0 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) t_star, (S₀⁻¹ - t • Hxx).PosDef) ∧
      Tendsto (fun t ↦ ‖covNoMutation S₀ Hxx t‖) (𝓝[<] t_star) atTop := by
  have hT : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    subst hT0
    exact hnot ⟨by ext i; exact Fin.elim0 i, fun x ↦ by
      rw [Subsingleton.elim x 0]; simp⟩
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let R := CFC.sqrt S₀
  have hR_pd : R.PosDef := hS₀.posDef_cfc_sqrt
  have hR_sym : Rᵀ = R := isSymm_of_isHermitian hR_pd.isHermitian
  let S := R * Hxx * R
  have hS_herm : S.IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ (isHermitian_of_isSymm hHxx)
  have hS_not : ¬ (-S).PosSemidef := fun hpsd ↦ hnot <| by
    have hconj : star R * (-Hxx) * R = -S := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hR_sym]
      simp [S]
    rwa [← hconj, Matrix.IsUnit.posSemidef_star_left_conjugate_iff hR_pd.isUnit] at hpsd
  have hmax_pos : 0 < hS_herm.maxEigenvalue := by
    by_contra hle; push Not at hle
    exact hS_not (hS_herm.neg.posSemidef_iff_minEigenvalue_nonneg.mpr
      (by rw [hS_herm.minEigenvalue_neg]; linarith))
  let t_star := hS_herm.maxEigenvalue⁻¹
  have ht_pos : 0 < t_star := inv_pos.mpr hmax_pos
  have hico : ∀ t ∈ Set.Ico (0 : ℝ) t_star, (S₀⁻¹ - t • Hxx).PosDef := fun t ht ↦ by
    rw [hS₀.posDef_inv_sub_smul_iff]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_one.sub (hS_herm.smul (star_trivial t))) fun v hv ↦ ?_
    let x := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun h0 ↦ hv (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
    have hquad_S : ⟪x, S.toEuclideanLin x⟫_ℝ ≤ hS_herm.maxEigenvalue * ‖x‖ ^ 2 := by
      have hle := hS_herm.neg.minEigenvalue_mul_norm_sq_le_re_inner x
      rw [RCLike.re_to_real, hS_herm.minEigenvalue_neg, map_neg, LinearMap.neg_apply,
        inner_neg_right] at hle
      linarith
    have hquad_eq : star v ⬝ᵥ (1 - t • S) *ᵥ v = ‖x‖ ^ 2 - t * ⟪x, S.toEuclideanLin x⟫_ℝ := by
      have hxS : ⟪x, S.toEuclideanLin x⟫_ℝ = v ⬝ᵥ S *ᵥ v := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      rw [hxS, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, star_trivial, EuclideanSpace.norm_sq_eq]
      simp [x, dotProduct, Real.norm_eq_abs, sq]
    have htm : t * hS_herm.maxEigenvalue < 1 := by
      have hlt := mul_lt_mul_of_pos_right ht.2 hmax_pos
      rwa [inv_mul_cancel₀ hmax_pos.ne'] at hlt
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    rw [hquad_eq]; nlinarith [mul_le_mul_of_nonneg_left hquad_S ht.1]
  refine ⟨t_star, ht_pos, ?_, hico, ?_⟩
  · have hdet1 :=
      hS₀.posSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul Hxx t_star
    have hdet2 : (1 - t_star • (S₀ * Hxx)).det = (1 - t_star • (Hxx * S₀)).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_smul, Matrix.transpose_mul, hHxx.eq,
        isSymm_of_isHermitian hS₀.isHermitian]
    rw [hdet2, ← hdet1]
    obtain ⟨i₀, hi₀⟩ := hS_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v₀ := hS_herm.eigenvectorBasis i₀
    have hv₀_eig : S *ᵥ v₀.ofLp = hS_herm.maxEigenvalue • v₀.ofLp := by
      rw [← hi₀]; exact hS_herm.mulVec_eigenvectorBasis i₀
    have hker : (1 - t_star • S) *ᵥ v₀.ofLp = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv₀_eig, smul_smul,
        inv_mul_cancel₀ hmax_pos.ne', one_smul, sub_self]
    by_contra hne0
    exact hS_herm.eigenvectorBasis.orthonormal.ne_zero i₀
      (WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_det_ne_zero hne0
        (hker.trans (Matrix.mulVec_zero _).symm)))
  · obtain ⟨i₀, hi₀⟩ := hS_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v₀ : EuclideanSpace ℝ (Fin T) := hS_herm.eigenvectorBasis i₀
    let u₀ : EuclideanSpace ℝ (Fin T) := R⁻¹.toEuclideanLin v₀
    have hv₀_norm : ‖v₀‖ = 1 := hS_herm.eigenvectorBasis.orthonormal.1 i₀
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hS_herm.eigenvectorBasis.orthonormal.ne_zero i₀ (by
      simpa [u₀, toEuclideanLin_inv_cancel hR_pd] using congrArg R.toEuclideanLin h0)
    have hu₀_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
    have hbound : ∀ᶠ t in 𝓝[<] t_star,
        (1 - t * hS_herm.maxEigenvalue)⁻¹ / ‖u₀‖ ^ 2 ≤ ‖covNoMutation S₀ Hxx t‖ := by
      filter_upwards [Ioo_mem_nhdsLT ht_pos] with t ht
      have h1tS : (1 - t • S).PosDef :=
        (hS₀.posDef_inv_sub_smul_iff Hxx t).mp (hico t ⟨ht.1.le, ht.2⟩)
      have hcov_fac : covNoMutation S₀ Hxx t = R * (1 - t • S)⁻¹ * R := by
        rw [covNoMutation_apply]
        refine Matrix.inv_eq_right_inv ?_
        rw [hS₀.inv_sub_smul_eq_conjugate Hxx t]
        have hRR := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit)
        have h11 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h1tS.det_pos.ne')
        calc (R⁻¹ * (1 - t • S) * R⁻¹) * (R * (1 - t • S)⁻¹ * R)
            = R⁻¹ * ((1 - t • S) * (R⁻¹ * R) * (1 - t • S)⁻¹) * R := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hRR, Matrix.mul_one, h11, Matrix.mul_one, hRR]
      have hv₀_eig : (1 - t • S).toEuclideanLin v₀ = (1 - t * hS_herm.maxEigenvalue) • v₀ := by
        ext j
        have heig : (S *ᵥ v₀.ofLp) j = hS_herm.maxEigenvalue * v₀.ofLp j := by
          simpa [hi₀] using congrFun (hS_herm.mulVec_eigenvectorBasis i₀) j
        simp [Matrix.toLpLin_apply, heig, sub_smul]; ring
      have hpos_eig : 0 < 1 - t * hS_herm.maxEigenvalue := by
        have hlt := mul_lt_mul_of_pos_right ht.2 hmax_pos
        rw [inv_mul_cancel₀ hmax_pos.ne'] at hlt; linarith
      have hv₀_inv : (1 - t • S)⁻¹.toEuclideanLin v₀ =
          (1 - t * hS_herm.maxEigenvalue)⁻¹ • v₀ := by
        have hid := inv_toEuclideanLin_cancel h1tS v₀
        rw [hv₀_eig, map_smul] at hid
        simpa [smul_smul, hpos_eig.ne'] using
          congrArg (fun z ↦ (1 - t * hS_herm.maxEigenvalue)⁻¹ • z) hid
      have hRu₀ : R.toEuclideanLin u₀ = v₀ := toEuclideanLin_inv_cancel hR_pd v₀
      have hquad : ⟪u₀, (covNoMutation S₀ Hxx t).toEuclideanLin u₀⟫_ℝ =
          (1 - t * hS_herm.maxEigenvalue)⁻¹ := by
        rw [hcov_fac, mul_toEuclideanLin, mul_toEuclideanLin, real_inner_comm,
          inner_toEuclideanLin_left R, hR_sym, hRu₀, hv₀_inv, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one]
      have hle : ⟪u₀, (covNoMutation S₀ Hxx t).toEuclideanLin u₀⟫_ℝ ≤
          ‖u₀‖ ^ 2 * ‖covNoMutation S₀ Hxx t‖ := by
        calc ⟪u₀, (covNoMutation S₀ Hxx t).toEuclideanLin u₀⟫_ℝ
            ≤ ‖u₀‖ * ‖(covNoMutation S₀ Hxx t).toEuclideanLin u₀‖ := real_inner_le_norm _ _
          _ ≤ ‖u₀‖ * (Matrix.spectralNorm (covNoMutation S₀ Hxx t) * ‖u₀‖) := by
              gcongr; exact Matrix.norm_toEuclideanLin_le_spectralNorm _ u₀
          _ = ‖u₀‖ ^ 2 * Matrix.spectralNorm (covNoMutation S₀ Hxx t) := by ring
          _ ≤ ‖u₀‖ ^ 2 * ‖covNoMutation S₀ Hxx t‖ := by
              gcongr; exact Matrix.spectralNorm_le_frobenius_norm _
      exact (div_le_iff₀' hu₀_pos).mpr (hquad ▸ hle)
    have hgt : Tendsto (fun t : ℝ ↦ 1 - t * hS_herm.maxEigenvalue) (𝓝[<] t_star) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [t_star, inv_mul_cancel₀ hmax_pos.ne'] using
          (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - t * hS_herm.maxEigenvalue) t_star)
            |>.continuousWithinAt.tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < t_star)
      have hlt := mul_lt_mul_of_pos_right ht hmax_pos
      rw [inv_mul_cancel₀ hmax_pos.ne'] at hlt
      change 0 < 1 - t * hS_herm.maxEigenvalue; linarith
    exact tendsto_atTop_mono' _ hbound <| by
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hgt).atTop_mul_const
        (inv_pos.mpr hu₀_pos)

/-- **Mean convergence without mutation** (`main.tex:360-363`): when `(-Hxx).PosDef`, `S₀.PosDef`,
`Hxyᵀ = -Hxy`, and `g + (Hxx + Hxy) x_star = 0`, any trajectory `μ(t)` solving the mean ODE
`μ'(t) = S(t) (g + (Hxx + Hxy) μ(t))` converges to `x_star` at rate `O(t⁻¹)`. -/
theorem mean_convergence_sans_mutation {T : ℕ}
    {S₀ Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} {g x_star : EuclideanSpace ℝ (Fin T)}
    (hS₀ : S₀.PosDef) (hneg : (-Hxx).PosDef) (hHxy : Hxyᵀ = -Hxy)
    (hstar : g + (Hxx + Hxy).toEuclideanLin x_star = 0)
    {μ : ℝ → EuclideanSpace ℝ (Fin T)}
    (hμ : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt μ ((covNoMutation S₀ Hxx t).toEuclideanLin
        (g + (Hxx + Hxy).toEuclideanLin (μ t))) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ‖μ t - x_star‖ ≤ C / t := by
  by_cases hT : T = 0
  · subst hT
    exact ⟨1, one_pos, fun t _ ↦ by rw [Subsingleton.elim (μ t - x_star) 0, norm_zero]; positivity⟩
  · have : Nonempty (Fin T) := ⟨⟨0, Nat.pos_of_ne_zero hT⟩⟩
    let A := -Hxx
    let J := Hxx + Hxy
    let Δ : ℝ → EuclideanSpace ℝ (Fin T) := fun t ↦ μ t - x_star
    let P : ℝ → Matrix (Fin T) (Fin T) ℝ := fun t ↦ S₀⁻¹ + t • A
    let W : ℝ → EuclideanSpace ℝ (Fin T) := fun t ↦ (P t).toEuclideanLin (Δ t)
    let E : ℝ → ℝ := fun t ↦ ⟪W t, A⁻¹.toEuclideanLin (W t)⟫_ℝ
    have hAinv_sym : A⁻¹.IsSymm := isSymm_of_isHermitian hneg.inv.isHermitian
    let minEig : ℝ := hneg.isHermitian.minEigenvalue
    let maxEig : ℝ := hneg.isHermitian.maxEigenvalue
    have hMinPos : 0 < minEig := hneg.minEigenvalue_pos
    have hMaxPos : 0 < maxEig :=
      lt_of_lt_of_le hMinPos hneg.isHermitian.minEigenvalue_le_maxEigenvalue
    have hP_eq : ∀ t : ℝ, P t = S₀⁻¹ - t • Hxx := fun t ↦ by simp [P, A, sub_eq_add_neg, smul_neg]
    have hSig_norm : ∀ t : ℝ, 0 < t →
        Matrix.spectralNorm (covNoMutation S₀ Hxx t) ≤ (t * minEig)⁻¹ :=
      fun t ht_pos ↦ by
        have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht_pos.le).1
        rw [covNoMutation_apply, Matrix.spectralNorm_eq_l2OpNorm,
          hprec.l2_opNorm_inv_eq_inv_minEigenvalue]
        exact inv_anti₀ (mul_pos ht_pos hMinPos)
          (minEigenvalue_neg_posDef_mul_le_inv_sub hS₀ hneg ht_pos.le)
    have hW_coord : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin T,
        HasDerivAt (fun s ↦ W s i) ((Hxy.toEuclideanLin (Δ t)) i) t := fun t ht i ↦ by
      have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht).1
      have hΔ : HasDerivAt Δ ((covNoMutation S₀ Hxx t).toEuclideanLin (J.toEuclideanLin (Δ t)))
          t := ((hμ t ht).sub_const x_star).congr_deriv (by
        rw [eq_neg_of_add_eq_zero_left hstar, neg_add_eq_sub, ← map_sub])
      have hΔj : ∀ j : Fin T, HasDerivAt (fun s ↦ Δ s j)
          (((covNoMutation S₀ Hxx t).toEuclideanLin (J.toEuclideanLin (Δ t))) j) t := fun j ↦ by
        simpa [Function.comp_def] using
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
            t hΔ)
      have hPij : ∀ j : Fin T, HasDerivAt (fun s ↦ P s i j) (A i j) t := fun j ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ S₀⁻¹ i j + s * A i j) (A i j) t := by
          simpa using ((hasDerivAt_id t).mul_const (A i j)).const_add (S₀⁻¹ i j)
        simpa [P] using h1
      have hsum : HasDerivAt (fun s ↦ ∑ j : Fin T, P s i j * Δ s j)
          (∑ j : Fin T, (A i j * Δ t j +
            P t i j * ((covNoMutation S₀ Hxx t).toEuclideanLin (J.toEuclideanLin (Δ t))) j))
          t :=
        HasDerivAt.fun_sum fun j _ ↦ (hPij j).mul (hΔj j)
      have hfun : (fun s ↦ ∑ j : Fin T, P s i j * Δ s j) = fun s ↦ W s i :=
        funext fun s ↦ by simp [W, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hfun] at hsum
      refine hsum.congr_deriv ?_
      have hinv_cancel : (P t).toEuclideanLin ((covNoMutation S₀ Hxx t).toEuclideanLin
          (J.toEuclideanLin (Δ t))) = J.toEuclideanLin (Δ t) := by
        rw [hP_eq, covNoMutation_apply]; exact toEuclideanLin_inv_cancel hprec _
      calc ∑ j : Fin T, (A i j * Δ t j +
            P t i j * ((covNoMutation S₀ Hxx t).toEuclideanLin (J.toEuclideanLin (Δ t))) j)
          = (A.toEuclideanLin (Δ t)) i +
              ((P t).toEuclideanLin ((covNoMutation S₀ Hxx t).toEuclideanLin
                (J.toEuclideanLin (Δ t)))) i := by rw [Finset.sum_add_distrib]; rfl
        _ = (Hxy.toEuclideanLin (Δ t)) i := by
            rw [hinv_cancel, ← PiLp.add_apply]; simp [A, J, map_add, map_neg]
    have hE_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt E (2 * ⟪A⁻¹.toEuclideanLin (W t),
          (Hxy * covNoMutation S₀ Hxx t).toEuclideanLin (W t)⟫_ℝ) t := fun t ht ↦ by
      have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht).1
      have hΔW : (covNoMutation S₀ Hxx t).toEuclideanLin (W t) = Δ t := by
        rw [covNoMutation_apply, ← hP_eq]; exact inv_toEuclideanLin_cancel (hP_eq t ▸ hprec) (Δ t)
      have hsum : HasDerivAt (fun s ↦ ∑ i : Fin T, ∑ j : Fin T, W s i * (A⁻¹ i j * W s j))
          (∑ i : Fin T, ∑ j : Fin T, ((Hxy.toEuclideanLin (Δ t)) i * (A⁻¹ i j * W t j) +
            W t i * (A⁻¹ i j * (Hxy.toEuclideanLin (Δ t)) j))) t :=
        HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
          (hW_coord t ht i).mul ((hW_coord t ht j).const_mul (A⁻¹ i j))
      have hfun : (fun s ↦ ∑ i : Fin T, ∑ j : Fin T, W s i * (A⁻¹ i j * W s j)) = E :=
        funext fun s ↦ by
          simp only [E, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfun] at hsum
      refine hsum.congr_deriv ?_
      have hsym : ⟪Hxy.toEuclideanLin (Δ t), A⁻¹.toEuclideanLin (W t)⟫_ℝ =
          ⟪W t, A⁻¹.toEuclideanLin (Hxy.toEuclideanLin (Δ t))⟫_ℝ := by
        rw [real_inner_comm, inner_toEuclideanLin_symm hAinv_sym]
      have hsum_eq : ∑ i : Fin T, ∑ j : Fin T, ((Hxy.toEuclideanLin (Δ t)) i * (A⁻¹ i j * W t j) +
          W t i * (A⁻¹ i j * (Hxy.toEuclideanLin (Δ t)) j)) =
          ⟪Hxy.toEuclideanLin (Δ t), A⁻¹.toEuclideanLin (W t)⟫_ℝ +
            ⟪W t, A⁻¹.toEuclideanLin (Hxy.toEuclideanLin (Δ t))⟫_ℝ := by
        simp only [Finset.sum_add_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq, ← hsym, real_inner_comm (A⁻¹.toEuclideanLin (W t)), mul_toEuclideanLin, hΔW]
      ring
    let M : ℝ := 2 * (minEig⁻¹ * Matrix.spectralNorm Hxy *
      (Matrix.spectralNorm S₀⁻¹ / minEig ^ 2) * maxEig)
    have hM_nonneg : 0 ≤ M := by
      have := Matrix.spectralNorm_nonneg Hxy
      have := Matrix.spectralNorm_nonneg S₀⁻¹
      positivity
    have hE_bound : ∀ t : ℝ, 1 ≤ t →
        2 * ⟪A⁻¹.toEuclideanLin (W t),
          (Hxy * covNoMutation S₀ Hxx t).toEuclideanLin (W t)⟫_ℝ ≤ (M / t ^ 2) * E t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht_pos.le).1
      have htA_inv : (t • A)⁻¹ = t⁻¹ • A⁻¹ := Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hneg.det_pos.ne')])
      have hres : covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹ =
          -(covNoMutation S₀ Hxx t * S₀⁻¹ * (t⁻¹ • A⁻¹)) := by
        rw [← htA_inv, covNoMutation_apply,
          Matrix.inv_sub_inv_eq (hneg.smul ht_pos).isUnit hprec.isUnit,
          show t • A - (S₀⁻¹ - t • Hxx) = -S₀⁻¹ by simp [A, smul_neg, sub_eq_add_neg],
          Matrix.mul_neg, Matrix.neg_mul]
      have hskew_zero : ⟪A⁻¹.toEuclideanLin (W t),
          (Hxy * (t⁻¹ • A⁻¹)).toEuclideanLin (W t)⟫_ℝ = 0 := by
        rw [Matrix.mul_smul, map_smul, LinearMap.smul_apply, real_inner_smul_right,
          inner_toEuclideanLin_left, hAinv_sym, ← mul_toEuclideanLin, ← Matrix.mul_assoc]
        have hK : (A⁻¹ * Hxy * A⁻¹)ᵀ = -(A⁻¹ * Hxy * A⁻¹) := by
          simp only [Matrix.transpose_mul, hAinv_sym.eq, hHxy, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
        rw [inner_toEuclideanLin_skew_self hK (W t), mul_zero]
      have hsplit : ⟪A⁻¹.toEuclideanLin (W t),
          (Hxy * covNoMutation S₀ Hxx t).toEuclideanLin (W t)⟫_ℝ =
          ⟪A⁻¹.toEuclideanLin (W t),
            (Hxy * (covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹)).toEuclideanLin (W t)⟫_ℝ := by
        have h1 : Hxy * covNoMutation S₀ Hxx t =
            Hxy * (t⁻¹ • A⁻¹) + Hxy * (covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹) := by
          rw [← Matrix.mul_add, add_sub_cancel]
        rw [h1, map_add, LinearMap.add_apply, inner_add_right, hskew_zero, zero_add]
      have hres_norm : Matrix.spectralNorm (covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹) ≤
          (Matrix.spectralNorm S₀⁻¹ / minEig ^ 2) / t ^ 2 := by
        rw [hres, Matrix.spectralNorm_neg, ← htA_inv]
        have htA_norm : Matrix.spectralNorm (t • A)⁻¹ = (t * minEig)⁻¹ := by
          rw [htA_inv, Matrix.spectralNorm_smul, abs_of_pos (inv_pos.mpr ht_pos),
            Matrix.spectralNorm_eq_l2OpNorm, hneg.l2_opNorm_inv_eq_inv_minEigenvalue]; ring
        have hsn_nonneg : 0 ≤ Matrix.spectralNorm (t • A)⁻¹ := Matrix.spectralNorm_nonneg _
        have hS0_nonneg : 0 ≤ Matrix.spectralNorm S₀⁻¹ := Matrix.spectralNorm_nonneg _
        calc Matrix.spectralNorm (covNoMutation S₀ Hxx t * S₀⁻¹ * (t • A)⁻¹)
            ≤ Matrix.spectralNorm (covNoMutation S₀ Hxx t * S₀⁻¹) *
                Matrix.spectralNorm (t • A)⁻¹ := Matrix.spectralNorm_mul_le _ _
          _ ≤ (Matrix.spectralNorm (covNoMutation S₀ Hxx t) * Matrix.spectralNorm S₀⁻¹) *
                Matrix.spectralNorm (t • A)⁻¹ :=
              mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) hsn_nonneg
          _ = (Matrix.spectralNorm (covNoMutation S₀ Hxx t) * Matrix.spectralNorm S₀⁻¹) *
                (t * minEig)⁻¹ := by rw [htA_norm]
          _ ≤ ((t * minEig)⁻¹ * Matrix.spectralNorm S₀⁻¹) * (t * minEig)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hSig_norm t ht_pos) hS0_nonneg) (by positivity)
          _ = (Matrix.spectralNorm S₀⁻¹ / minEig ^ 2) / t ^ 2 := by ring
      have hW_E : ‖W t‖ ^ 2 ≤ maxEig * E t := by
        have hlow := (hneg.inv_quadratic_bounds (W t)).1
        rw [RCLike.re_to_real, hneg.posSemidef.l2_opNorm_eq_maxEigenvalue] at hlow
        have h1 := (inv_mul_le_iff₀' hMaxPos).mp hlow
        rw [mul_comm] at h1
        exact h1
      have hA_norm : Matrix.spectralNorm A⁻¹ = minEig⁻¹ := by
        rw [Matrix.spectralNorm_eq_l2OpNorm, hneg.l2_opNorm_inv_eq_inv_minEigenvalue]
      have hHxy_norm : Matrix.spectralNorm (Hxy * (covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹)) ≤
          Matrix.spectralNorm Hxy * ((Matrix.spectralNorm S₀⁻¹ / minEig ^ 2) / t ^ 2) :=
        (Matrix.spectralNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hres_norm (Matrix.spectralNorm_nonneg Hxy))
      have hW_mul1 : ‖A⁻¹.toEuclideanLin (W t)‖ ≤ minEig⁻¹ * ‖W t‖ := by
        rw [← hA_norm]; exact Matrix.norm_toEuclideanLin_le_spectralNorm _ _
      have hW_mul2 : ‖(Hxy * (covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹)).toEuclideanLin (W t)‖ ≤
          (Matrix.spectralNorm Hxy *
            ((Matrix.spectralNorm S₀⁻¹ / minEig ^ 2) / t ^ 2)) * ‖W t‖ :=
        (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          (mul_le_mul_of_nonneg_right hHxy_norm (norm_nonneg _))
      have hHxy_nn : 0 ≤ Matrix.spectralNorm Hxy := Matrix.spectralNorm_nonneg _
      have hS0_nn : 0 ≤ Matrix.spectralNorm S₀⁻¹ := Matrix.spectralNorm_nonneg _
      rw [hsplit]
      calc 2 * ⟪A⁻¹.toEuclideanLin (W t),
            (Hxy * (covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹)).toEuclideanLin (W t)⟫_ℝ
          ≤ 2 * (‖A⁻¹.toEuclideanLin (W t)‖ *
              ‖(Hxy * (covNoMutation S₀ Hxx t - t⁻¹ • A⁻¹)).toEuclideanLin (W t)‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
        _ ≤ 2 * ((minEig⁻¹ * ‖W t‖) * ((Matrix.spectralNorm Hxy *
              ((Matrix.spectralNorm S₀⁻¹ / minEig ^ 2) / t ^ 2)) * ‖W t‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hW_mul1 hW_mul2 (norm_nonneg _) (by positivity)) (by norm_num)
        _ = (2 * (minEig⁻¹ * Matrix.spectralNorm Hxy *
              (Matrix.spectralNorm S₀⁻¹ / minEig ^ 2)) / t ^ 2) * ‖W t‖ ^ 2 := by ring
        _ ≤ (2 * (minEig⁻¹ * Matrix.spectralNorm Hxy *
              (Matrix.spectralNorm S₀⁻¹ / minEig ^ 2)) / t ^ 2) * (maxEig * E t) :=
            mul_le_mul_of_nonneg_left hW_E (by positivity)
        _ = (M / t ^ 2) * E t := by simp only [M]; ring
    let G : ℝ → ℝ := fun t ↦ Real.exp (M / t) * E t
    have hG_d : ∀ t : ℝ, 1 ≤ t → HasDerivAt G (Real.exp (M / t) *
        ((2 * ⟪A⁻¹.toEuclideanLin (W t),
          (Hxy * covNoMutation S₀ Hxx t).toEuclideanLin (W t)⟫_ℝ) -
          (M / t ^ 2) * E t)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hdiv_d : HasDerivAt (fun s : ℝ ↦ M / s) (-M / t ^ 2) t := by
        simpa [neg_div] using (hasDerivAt_const t M).fun_div (hasDerivAt_id t) ht_pos.ne'
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (M / s))
          (Real.exp (M / t) * (-M / t ^ 2)) t := (Real.hasDerivAt_exp (M / t)).comp t hdiv_d
      exact (hexp_d.mul (hE_deriv t ht_pos.le)).congr_deriv (by ring)
    have hG_anti : AntitoneOn G (Set.Ici 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (fun t ht ↦ (hG_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hG_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hG_d t (interior_subset ht)).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (hE_bound t (interior_subset ht))))
    let C_W := Real.sqrt (maxEig * (Real.exp M * E 1))
    let C := minEig⁻¹ * C_W + 1
    refine ⟨C, by positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hE_nonneg : 0 ≤ E t := by
      change 0 ≤ ⟪W t, A⁻¹.toEuclideanLin (W t)⟫_ℝ
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      exact hneg.inv.posSemidef.dotProduct_mulVec_nonneg (W t).ofLp
    have hEt_le : E t ≤ Real.exp M * E 1 := by
      have hGt := hG_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      calc E t = 1 * E t := (one_mul _).symm
        _ ≤ Real.exp (M / t) * E t :=
            mul_le_mul_of_nonneg_right (Real.one_le_exp (div_nonneg hM_nonneg ht_pos.le)) hE_nonneg
        _ ≤ Real.exp M * E 1 := by simpa [G] using hGt
    have hWt : ‖W t‖ ≤ C_W := by
      have hlow := (hneg.inv_quadratic_bounds (W t)).1
      rw [RCLike.re_to_real, hneg.posSemidef.l2_opNorm_eq_maxEigenvalue] at hlow
      have h1 := (inv_mul_le_iff₀' hMaxPos).mp hlow
      rw [mul_comm] at h1
      exact Real.le_sqrt_of_sq_le (h1.trans (mul_le_mul_of_nonneg_left hEt_le hMaxPos.le))
    have hprec := (lemma4_covNoMutation_posDef_of_negSemidef hS₀ hneg.posSemidef ht_pos.le).1
    have hΔW : Δ t = (covNoMutation S₀ Hxx t).toEuclideanLin (W t) := by
      rw [covNoMutation_apply, ← hP_eq]
      exact (inv_toEuclideanLin_cancel (hP_eq t ▸ hprec) (Δ t)).symm
    calc ‖Δ t‖ = ‖(covNoMutation S₀ Hxx t).toEuclideanLin (W t)‖ := by rw [hΔW]
      _ ≤ Matrix.spectralNorm (covNoMutation S₀ Hxx t) * ‖W t‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ _
      _ ≤ (t * minEig)⁻¹ * C_W :=
          mul_le_mul (hSig_norm t ht_pos) hWt (norm_nonneg _) (by positivity)
      _ = (minEig⁻¹ * C_W) / t := by ring
      _ ≤ C / t := div_le_div_of_nonneg_right (by linarith) ht_pos.le

end NoMutationDynamics

end Papers.arxiv_2402_06005
