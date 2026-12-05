module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roxane Atchekzai, Xavier Claeys,
   "Accelerating non-local exchange in generalized optimized Schwarz methods", arXiv:2401.03073v1,
   https://arxiv.org/abs/2401.03073v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03073.ConvergenceAnalysis

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-Subdomain Discrete Helmholtz Instantiation and Discrepancy Counterexamples

Concrete two-subdomain discrete Helmholtz domain decomposition systems instantiating all
hypotheses of the skeleton formulation, coercivity, and coupled approximate Richardson theorems
simultaneously, together with non-vacuous kernel witnesses for Lemmas 7.1 and 7.2 on a
two-skeleton-DOF system and compiling Lean counterexamples for the three source discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2401_03073.twoSubdomainHelmholtz_nonvacuity`: joint intended-domain
  non-vacuity verification on a two-subdomain discrete Helmholtz system with non-trivial
  exchange operator $\Pi = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$.
- `Papers.arxiv_2401_03073.lemma7_1_twoDof_witness`: direct non-vacuous instantiation of
  `approxRichardson_converges_of_opNorm_lt_one` (Lemma 7.1) on a two-skeleton-DOF system with
  $k \ge 1$ and strictly positive PCG contraction factor.
- `Papers.arxiv_2401_03073.lemma7_2_twoDof_witness`: direct non-vacuous instantiation of
  `approxRichardson_geometric_rate_of_pcg_threshold` (Lemma 7.2) on a two-skeleton-DOF system
  with $k \ge 1$ and strictly positive PCG contraction factor.
- `Papers.arxiv_2401_03073.erratum_prop4_skeleton_rhs_counterexample`: counterexample to
  $(I + \Pi S)\mathbf{q} = \mathbf{g}$ (Proposition 4.1, Eq. (15)), verifying
  $(I + \Pi S)\mathbf{q} = -\Pi\mathbf{g} \neq \mathbf{g}$ for asymmetric subdomain forcing.
- `Papers.arxiv_2401_03073.erratum_lemma7_initial_guess_zero_counterexample`,
  `Papers.arxiv_2401_03073.erratum_lemma7_initial_guess_zero_counterexample_forall_k`:
  counterexamples to the initial-step prefactor $\|\tilde{\mathbf{q}}^{(0)}\|_{T^{-1}}$ in
  Lemmas 7.1 and 7.2 when $\tilde{\mathbf{q}}^{(0)} = 0$ (for $k = 0$ and for all $k \ge 0$).
- `Papers.arxiv_2401_03073.erratum_section7_contraction_rate_counterexample`: counterexample to
  $\rho \le 1 - \alpha(1 - \alpha)\gamma_h^2$ and the unsharpened PCG threshold
  $\epsilon < (\alpha(1 - \alpha)\gamma_h^2 / 4)^2$ (Section 7, Eq. (29)).

## Source correspondence

- `draft.tex` (`arXiv:2401.03073v1`):
  - Proposition 4.1 (Eq. (15)), Proposition 4.2, Section 7 (Eq. (29), Lemmas 7.1–7.2).
-/

@[expose] public section

namespace Papers.arxiv_2401_03073

open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

section MatrixHelpers

private lemma toEuclideanLin_ofLp_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (v : EuclideanSpace ℂ n) (i : m) :
    (M.toEuclideanLin v).ofLp i = ∑ j : n, M i j * v.ofLp j := rfl

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (X : Matrix m n ℂ) (Y : Matrix n p ℂ) (v : EuclideanSpace ℂ p) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec])

private lemma toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (v : EuclideanSpace ℂ m) :
    (1 : Matrix m m ℂ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (by change (1 : Matrix m m ℂ) *ᵥ v.ofLp = v.ofLp; rw [Matrix.one_mulVec])

private lemma toEuclideanLin_mul_inv_cancel {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (v : EuclideanSpace ℂ m) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), toEuclideanLin_one_apply]

end MatrixHelpers

section TwoSubdomainSystem

/-- Two-subdomain Helmholtz volume operator $A = (1 - i) I_2$ with Robin boundary damping. -/
noncomputable def twoSubA : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 : ℂ) - Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Subdomain interface trace operator $B = I_2$. -/
def twoSubB : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Impedance operator $T = I_2$. -/
def twoSubT : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Subdomain-to-skeleton restriction operator $R = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$. -/
def twoSubR : Matrix (Fin 2) (Fin 1) ℂ := !![1; 1]

/-- Skeleton preconditioner $P = I_1$. -/
def twoSubP : Matrix (Fin 1) (Fin 1) ℂ := 1

private lemma twoSubT_posDef : twoSubT.PosDef := Matrix.PosDef.one

private lemma twoSubP_posDef : twoSubP.PosDef := Matrix.PosDef.one

private lemma twoSubB_conjTranspose_injective : Function.Injective twoSubBᴴ.mulVec := by
  intro x y h
  simpa [twoSubB] using h

private lemma twoSubR_injective : Function.Injective twoSubR.mulVec := by
  intro x y h
  ext i
  fin_cases i
  have h0 : twoSubR.mulVec x 0 = twoSubR.mulVec y 0 := congr_fun h 0
  simpa [twoSubR, Matrix.mulVec, dotProduct] using h0

private lemma twoSub_augmentedVolumeOp_eq :
    augmentedVolumeOp twoSubA twoSubB twoSubT =
      ((1 : ℂ) - 2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [augmentedVolumeOp_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoSubA, twoSubB, twoSubT] <;> ring

private lemma twoSub_augmentedVolumeOp_isUnit :
    IsUnit (augmentedVolumeOp twoSubA twoSubB twoSubT) := by
  have hne : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  rw [isUnit_iff_exists_inv]
  refine ⟨(((1 : ℂ) - 2 * Complex.I)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_⟩
  rw [twoSub_augmentedVolumeOp_eq, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul,
    Matrix.mul_one]

private lemma twoSub_augmentedVolumeOp_inv :
    (augmentedVolumeOp twoSubA twoSubB twoSubT)⁻¹ =
      (((1 : ℂ) - 2 * Complex.I)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hne : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  apply Matrix.inv_eq_right_inv
  rw [twoSub_augmentedVolumeOp_eq, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul,
    Matrix.mul_one]

private lemma twoSub_dissipative (u : EuclideanSpace ℂ (Fin 2)) :
    RCLike.im ⟪u, twoSubA.toEuclideanLin u⟫_ℂ ≤ 0 := by
  have hlin : twoSubA.toEuclideanLin u = ((1 : ℂ) - Complex.I) • u := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [twoSubA]
  rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.im_to_complex,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith [sq_nonneg ‖u‖]

private lemma twoSub_uniqueness (u : EuclideanSpace ℂ (Fin 2))
    (_hu : twoSubB.toEuclideanLin u ∈ LinearMap.range twoSubR.toEuclideanLin)
    (horth : ∀ v : EuclideanSpace ℂ (Fin 2),
      twoSubB.toEuclideanLin v ∈ LinearMap.range twoSubR.toEuclideanLin →
      ⟪v, twoSubA.toEuclideanLin u⟫_ℂ = 0) : u = 0 := by
  have h0 := horth u _hu
  have hlin : twoSubA.toEuclideanLin u = ((1 : ℂ) - Complex.I) • u := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [twoSubA]
  rw [hlin, inner_smul_right] at h0
  have hne : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h1
    have hre := congr_arg Complex.re h1
    simp at hre
  have hinner0 : ⟪u, u⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hne
  exact inner_self_eq_zero.mp hinner0

private lemma twoSub_galerkinImpedance :
    galerkinImpedance twoSubT twoSubR = !![(2 : ℂ)] := by
  rw [galerkinImpedance_def]
  ext i j
  fin_cases i; fin_cases j
  simp [twoSubT, twoSubR, Matrix.mul_apply]
  norm_num

private lemma twoSub_galerkinImpedance_inv :
    (galerkinImpedance twoSubT twoSubR)⁻¹ = !![(2 : ℂ)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [twoSub_galerkinImpedance]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

private lemma twoSub_exchangeOp :
    exchangeOp twoSubT twoSubR = !![(0 : ℂ), 1; 1, 0] := by
  rw [exchangeOp_def, impedanceProjector_def, twoSub_galerkinImpedance_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoSubT, twoSubR, Matrix.vecMul, dotProduct]

private noncomputable def twoSubScatteringFactor : ℂ :=
  ((1 : ℂ) + 2 * Complex.I) / 5

private lemma twoSub_scatteringOp :
    scatteringOp twoSubA twoSubB twoSubT =
      twoSubScatteringFactor • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [scatteringOp_def, twoSub_augmentedVolumeOp_inv]
  have hne : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoSubB, twoSubT, twoSubScatteringFactor]
  · field_simp [hne]; ring_nf; norm_num
  · field_simp [hne]; ring_nf; norm_num

private lemma twoSub_skeletonOp :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT =
      !![(1 : ℂ), twoSubScatteringFactor; twoSubScatteringFactor, 1] := by
  rw [twoSub_exchangeOp, twoSub_scatteringOp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma twoSub_dualImpedanceNorm_eq_norm (q : EuclideanSpace ℂ (Fin 2)) :
    dualImpedanceNorm twoSubT q = ‖q‖ := by
  rw [dualImpedanceNorm_def, Matrix.energyNorm_def]
  have hinv1 : twoSubT⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [twoSubT]
  have hlin1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin q = q :=
    WithLp.ofLp_injective 2 (by change (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q.ofLp = q.ofLp; simp)
  rw [hinv1, hlin1, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
  norm_cast
  exact Real.sqrt_sq (norm_nonneg q)

private lemma twoSub_skeletonInfSup_pos :
    0 < skeletonInfSup twoSubA twoSubB twoSubR twoSubT := by
  have hlower : ∀ q : EuclideanSpace ℂ (Fin 2), q ≠ 0 →
      1 / Real.sqrt 2 ≤
        dualImpedanceNorm twoSubT
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) +
            exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT).toEuclideanLin q) /
        dualImpedanceNorm twoSubT q := by
    intro q hq
    rw [twoSub_dualImpedanceNorm_eq_norm, twoSub_dualImpedanceNorm_eq_norm,
      le_div_iff₀ (norm_pos_iff.mpr hq)]
    have hsq : (1 / Real.sqrt 2 * ‖q‖) ^ 2 ≤
        ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          exchangeOp twoSubT twoSubR *
            scatteringOp twoSubA twoSubB twoSubT).toEuclideanLin q‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      set q0 : ℂ := q.ofLp 0
      set q1 : ℂ := q.ofLp 1
      have hrow0 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          exchangeOp twoSubT twoSubR *
            scatteringOp twoSubA twoSubB twoSubT).toEuclideanLin q).ofLp 0 =
          q0 + twoSubScatteringFactor * q1 := by
        rw [twoSub_skeletonOp, toEuclideanLin_ofLp_apply, Fin.sum_univ_two]
        simp [q0, q1]
      have hrow1 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          exchangeOp twoSubT twoSubR *
            scatteringOp twoSubA twoSubB twoSubT).toEuclideanLin q).ofLp 1 =
          twoSubScatteringFactor * q0 + q1 := by
        rw [twoSub_skeletonOp, toEuclideanLin_ofLp_apply, Fin.sum_univ_two]
        simp [q0, q1]
      rw [hrow0, hrow1]
      have h0 : ‖q0 + twoSubScatteringFactor * q1‖ ^ 2 =
          (q0.re + (twoSubScatteringFactor * q1).re) ^ 2 +
          (q0.im + (twoSubScatteringFactor * q1).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
      have h1 : ‖twoSubScatteringFactor * q0 + q1‖ ^ 2 =
          ((twoSubScatteringFactor * q0).re + q1.re) ^ 2 +
          ((twoSubScatteringFactor * q0).im + q1.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
      have hq0 : ‖q0‖ ^ 2 = q0.re ^ 2 + q0.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hq1 : ‖q1‖ ^ 2 = q1.re ^ 2 + q1.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hsf_re : twoSubScatteringFactor.re = 1 / 5 := by
        norm_num [twoSubScatteringFactor, Complex.div_re, Complex.div_im, Complex.normSq_apply]
      have hsf_im : twoSubScatteringFactor.im = 2 / 5 := by
        norm_num [twoSubScatteringFactor, Complex.div_re, Complex.div_im, Complex.normSq_apply]
      rw [h0, h1, hq0, hq1]
      simp only [Complex.mul_re, Complex.mul_im, hsf_re, hsf_im]
      have hid :
          (q0.re + (1 / 5 * q1.re - 2 / 5 * q1.im)) ^ 2 +
            (q0.im + (1 / 5 * q1.im + 2 / 5 * q1.re)) ^ 2 +
            ((1 / 5 * q0.re - 2 / 5 * q0.im) + q1.re) ^ 2 +
            ((1 / 5 * q0.im + 2 / 5 * q0.re) + q1.im) ^ 2 -
            1 ^ 2 / 2 * (q0.re ^ 2 + q0.im ^ 2 + (q1.re ^ 2 + q1.im ^ 2)) =
          (2 / 5) * ((q0.re + q1.re) ^ 2 + (q0.im + q1.im) ^ 2) +
            (3 / 10) * (q0.re ^ 2 + q0.im ^ 2 + q1.re ^ 2 + q1.im ^ 2) := by ring
      have hsos : 0 ≤ (2 / 5 : ℝ) * ((q0.re + q1.re) ^ 2 + (q0.im + q1.im) ^ 2) +
            (3 / 10 : ℝ) * (q0.re ^ 2 + q0.im ^ 2 + q1.re ^ 2 + q1.im ^ 2) := by
        positivity
      linarith
    nlinarith [norm_nonneg
        ((1 + exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT).toEuclideanLin q),
      mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)) (norm_nonneg q)]
  have hle : 1 / Real.sqrt 2 ≤ skeletonInfSup twoSubA twoSubB twoSubR twoSubT := by
    refine le_csInf ⟨_, ⟨WithLp.toLp 2 ![1, 0], fun h ↦ by
      have := congr_fun (congr_arg WithLp.ofLp h) 0; simp at this, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hlower q hq
  exact lt_of_lt_of_le (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))) hle

/-- **Joint intended-domain non-vacuity check**: the two-subdomain discrete Helmholtz system
`(twoSubA, twoSubB, twoSubR, twoSubT, twoSubP)` satisfies all hypotheses of the skeleton
formulation (`skeleton_formulation_iff`), skeleton coercivity (`coercivity_skeleton_operator`),
contraction modulus bound (`richardsonContractionModulus_le_sqrt`), and coupled convergence
theorems (`approxRichardson_converges_of_opNorm_lt_one`,
`approxRichardson_geometric_rate_of_pcg_threshold`) simultaneously, with non-trivial exchange
operator $\Pi = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and positive inf-sup constant
$\gamma_h > 0$. -/
theorem twoSubdomainHelmholtz_nonvacuity :
    twoSubT.PosDef ∧
    Function.Injective twoSubBᴴ.mulVec ∧
    Function.Injective twoSubR.mulVec ∧
    twoSubP.PosDef ∧
    IsUnit (augmentedVolumeOp twoSubA twoSubB twoSubT) ∧
    (∀ u : EuclideanSpace ℂ (Fin 2), RCLike.im ⟪u, twoSubA.toEuclideanLin u⟫_ℂ ≤ 0) ∧
    (∀ u : EuclideanSpace ℂ (Fin 2),
      twoSubB.toEuclideanLin u ∈ LinearMap.range twoSubR.toEuclideanLin →
      (∀ v : EuclideanSpace ℂ (Fin 2),
        twoSubB.toEuclideanLin v ∈ LinearMap.range twoSubR.toEuclideanLin →
        ⟪v, twoSubA.toEuclideanLin u⟫_ℂ = 0) → u = 0) ∧
    0 < skeletonInfSup twoSubA twoSubB twoSubR twoSubT ∧
    0 < pcgContractionFactor (galerkinImpedance twoSubT twoSubR) twoSubP 0 := by
  refine ⟨twoSubT_posDef, twoSubB_conjTranspose_injective, twoSubR_injective,
    twoSubP_posDef, twoSub_augmentedVolumeOp_isUnit, twoSub_dissipative,
    twoSub_uniqueness, twoSub_skeletonInfSup_pos, ?_⟩
  rw [pcgContractionFactor_def]
  norm_num

end TwoSubdomainSystem

section ErrataCounterexamples

/-- **Counterexample to Erratum 1 (`draft.tex:408,423`, Proposition 4.1)**: on the two-subdomain
discrete Helmholtz system with asymmetric subdomain forcing $\mathbf{l} = (1, 0)^\top$, the
unique substructured solution $\mathbf{u} = \frac{1 + i}{4}(1, 1)^\top$ yields a skeleton
unknown $\mathbf{q}$ satisfying $(I + \Pi S)\mathbf{q} = -\Pi\mathbf{g}$ (by
`skeleton_formulation_iff`), whereas $(I + \Pi S)\mathbf{q} \neq \mathbf{g}$. -/
theorem erratum_prop4_skeleton_rhs_counterexample :
    ∃ (l u : EuclideanSpace ℂ (Fin 2)) (q : EuclideanSpace ℂ (Fin 2)),
      twoSubB.toEuclideanLin u ∈ LinearMap.range twoSubR.toEuclideanLin ∧
      (∀ v : EuclideanSpace ℂ (Fin 2),
        twoSubB.toEuclideanLin v ∈ LinearMap.range twoSubR.toEuclideanLin →
        ⟪v, twoSubA.toEuclideanLin u - l⟫_ℂ = 0) ∧
      (1 + exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT).toEuclideanLin q =
        -((exchangeOp twoSubT twoSubR).toEuclideanLin
          (skeletonRhs twoSubA twoSubB twoSubT l)) ∧
      (1 + exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT).toEuclideanLin q ≠
        skeletonRhs twoSubA twoSubB twoSubT l := by
  let l : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c : ℂ := ((1 : ℂ) + Complex.I) / 4
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![c, c]
  have hu_range : twoSubB.toEuclideanLin u ∈ LinearMap.range twoSubR.toEuclideanLin := by
    refine ⟨WithLp.toLp 2 ![c], WithLp.ofLp_injective 2 ?_⟩
    ext i
    fin_cases i <;> simp [twoSubB, twoSubR, u]
  have hu_var : ∀ v : EuclideanSpace ℂ (Fin 2),
      twoSubB.toEuclideanLin v ∈ LinearMap.range twoSubR.toEuclideanLin →
      ⟪v, twoSubA.toEuclideanLin u - l⟫_ℂ = 0 := by
    rintro v ⟨w, hw⟩
    have hv_eq : v = twoSubR.toEuclideanLin w := by
      simpa [twoSubB] using hw.symm
    rw [hv_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Pi.star_apply, RCLike.star_def, twoSubR, twoSubA, l, u, c, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  obtain ⟨q, _, hq_eq⟩ := (skeleton_formulation_iff twoSubT_posDef twoSubR_injective
    twoSub_augmentedVolumeOp_isUnit l u).mp ⟨hu_range, hu_var⟩
  refine ⟨l, u, q, hu_range, hu_var, hq_eq, ?_⟩
  rw [hq_eq]
  intro hcontra
  have h0 := congr_fun (congr_arg WithLp.ofLp hcontra) 0
  have hg_val : skeletonRhs twoSubA twoSubB twoSubT l =
      WithLp.toLp 2 ![((2 : ℂ) * Complex.I) * ((1 : ℂ) - 2 * Complex.I)⁻¹, 0] := by
    rw [skeletonRhs_def, twoSub_augmentedVolumeOp_inv]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [twoSubB, twoSubT, l]
  rw [hg_val, twoSub_exchangeOp] at h0
  simp only [Fin.isValue, PiLp.neg_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add, neg_zero] at h0
  have hne : ((2 : ℂ) * Complex.I) * ((1 : ℂ) - 2 * Complex.I)⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (inv_ne_zero ?_)
    intro h1
    have hre := congr_arg Complex.re h1
    simp at hre
  exact hne h0.symm

/-- **Counterexample to Erratum 2 (`draft.tex:846,859,980`, Lemmas 7.1 and 7.2)**: starting from
$\tilde{\mathbf{q}}^{(0)} = 0$ (`draft.tex:489`) with nonzero forcing $\mathbf{l} = (1, 1)^\top$,
$\|\tilde{\mathbf{q}}^{(0)}\|_{T^{-1}} = 0$ vanishes identically while
$\|\tilde{\mathbf{q}}^{(1)} - \mathbf{q}^{(\infty)}\|_{T^{-1}} > 0$. -/
theorem erratum_lemma7_initial_guess_zero_counterexample :
    ∃ (l : EuclideanSpace ℂ (Fin 2)),
      let seq := approxRichardsonSeq twoSubA twoSubB twoSubR twoSubT twoSubP l (1 / 2) 0
      let q_inf :=
        (1 + exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT)⁻¹.toEuclideanLin
          (skeletonRhs twoSubA twoSubB twoSubT l)
      dualImpedanceNorm twoSubT (seq 0).2 = 0 ∧
      0 < dualImpedanceNorm twoSubT ((seq 1).2 - q_inf) := by
  let l : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  refine ⟨l, ?_, ?_⟩
  · simp [dualImpedanceNorm_def]
  · rw [twoSub_dualImpedanceNorm_eq_norm, norm_pos_iff, sub_ne_zero]
    intro heq
    let M := (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT
    have hM_unit : IsUnit M := (coercivity_skeleton_operator twoSubT_posDef
      twoSubB_conjTranspose_injective twoSubR_injective twoSub_augmentedVolumeOp_isUnit
      twoSub_dissipative twoSub_uniqueness).1
    have happly := congr_arg M.toEuclideanLin heq
    rw [toEuclideanLin_mul_inv_cancel hM_unit] at happly
    have hseq1 : (approxRichardsonSeq twoSubA twoSubB twoSubR twoSubT twoSubP l (1 / 2) 0 1).2 =
        (((1 / 2 : ℝ) : ℂ)) • skeletonRhs twoSubA twoSubB twoSubT l := by
      rw [approxRichardsonSeq_succ, approxRichardsonSeq_zero]
      dsimp only
      rw [pcgIterate_def]
      simp [Matrix.cgIterate_zero]
    rw [hseq1] at happly
    have hg_val : skeletonRhs twoSubA twoSubB twoSubT l =
        WithLp.toLp 2 ![((2 : ℂ) * Complex.I) * ((1 : ℂ) - 2 * Complex.I)⁻¹,
          ((2 : ℂ) * Complex.I) * ((1 : ℂ) - 2 * Complex.I)⁻¹] := by
      rw [skeletonRhs_def, twoSub_augmentedVolumeOp_inv]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [twoSubB, twoSubT, l]
    have h0 := congr_fun (congr_arg WithLp.ofLp happly) 0
    rw [hg_val] at h0
    simp only [M, twoSub_skeletonOp, twoSubScatteringFactor, toEuclideanLin_ofLp_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Fin.isValue] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hre
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre

/-- **Counterexample to Erratum 3 (`draft.tex:955,961`, Section 7)**: for $\alpha = 1/2$ and
$\gamma_h = 1$, the bound $\rho \le 1 - \alpha(1 - \alpha)\gamma_h^2$ omits the square root
($3/4 < \sqrt{3/4}$), and $\epsilon < (\alpha(1 - \alpha)\gamma_h^2 / 4)^2$ allows
$\sqrt{1 - \alpha(1 - \alpha)\gamma_h^2} + 4\sqrt{\epsilon} > 1$. -/
theorem erratum_section7_contraction_rate_counterexample :
    ∃ (α γ ε : ℝ),
      0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧
      1 - α * (1 - α) * γ ^ 2 < Real.sqrt (1 - α * (1 - α) * γ ^ 2) ∧
      ε < (α * (1 - α) * γ ^ 2 / 4) ^ 2 ∧
      1 < Real.sqrt (1 - α * (1 - α) * γ ^ 2) + 4 * Real.sqrt ε := by
  refine ⟨1 / 2, 1, (1 / 20 : ℝ) ^ 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num, ?_⟩
  · have hlt : ((3 / 4 : ℝ)) ^ 2 < 3 / 4 := by norm_num
    have hsqrt : 3 / 4 < Real.sqrt (3 / 4) := by
      calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (3 / 4) := Real.sqrt_lt_sqrt (by norm_num) hlt
    linarith [show 1 - (1 / 2 : ℝ) * (1 - 1 / 2) * 1 ^ 2 = 3 / 4 by norm_num]
  · have h45 : (4 / 5 : ℝ) < Real.sqrt (3 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_eps : Real.sqrt ((1 / 20 : ℝ) ^ 2) = 1 / 20 :=
      Real.sqrt_sq (by norm_num)
    rw [show 1 - (1 / 2 : ℝ) * (1 - 1 / 2) * 1 ^ 2 = 3 / 4 by norm_num, hsqrt_eps]
    linarith

private lemma pcgIterate_zero_zero {I_skel : Type*} [Fintype I_skel] [DecidableEq I_skel]
    {L₀ P : Matrix I_skel I_skel ℂ} (hL₀ : L₀.PosDef) (hP : P.PosDef) (k : ℕ) :
    pcgIterate L₀ P 0 0 k = 0 := by
  have hle := isLeast_energyNorm_pcgIterate_sub hL₀ hP 0 0 k 0
    (by rw [sub_self]; exact Submodule.zero_mem _)
  rw [map_zero, sub_zero, sub_zero, Matrix.energyNorm_zero_right] at hle
  exact (Matrix.energyNorm_eq_zero_iff hL₀).mp (le_antisymm hle (L₀.energyNorm_nonneg _))

/-- **Generalized counterexample to Erratum 2 (Section 7, Lemmas 7.1 and 7.2)**: starting from
$\tilde{\mathbf{q}}^{(0)} = 0$ with nonzero forcing $\mathbf{l} = (1, 1)^\top$, for every
PCG iteration count $k \ge 0$ we have $\|\tilde{\mathbf{q}}^{(0)}\|_{T^{-1}} = 0$ whereas
$\|\tilde{\mathbf{q}}^{(1)} - \mathbf{q}^{(\infty)}\|_{T^{-1}} > 0$. -/
theorem erratum_lemma7_initial_guess_zero_counterexample_forall_k :
    ∃ (l : EuclideanSpace ℂ (Fin 2)), ∀ k : ℕ,
      let seq := approxRichardsonSeq twoSubA twoSubB twoSubR twoSubT twoSubP l (1 / 2) k
      let q_inf :=
        (1 + exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT)⁻¹.toEuclideanLin
          (skeletonRhs twoSubA twoSubB twoSubT l)
      dualImpedanceNorm twoSubT (seq 0).2 = 0 ∧
      0 < dualImpedanceNorm twoSubT ((seq 1).2 - q_inf) := by
  let l : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  refine ⟨l, fun k ↦ ⟨?_, ?_⟩⟩
  · simp [dualImpedanceNorm_def]
  · rw [twoSub_dualImpedanceNorm_eq_norm, norm_pos_iff, sub_ne_zero]
    intro heq
    let M := (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      exchangeOp twoSubT twoSubR * scatteringOp twoSubA twoSubB twoSubT
    have hM_unit : IsUnit M := (coercivity_skeleton_operator twoSubT_posDef
      twoSubB_conjTranspose_injective twoSubR_injective twoSub_augmentedVolumeOp_isUnit
      twoSub_dissipative twoSub_uniqueness).1
    have happly := congr_arg M.toEuclideanLin heq
    rw [toEuclideanLin_mul_inv_cancel hM_unit] at happly
    have hseq1 : (approxRichardsonSeq twoSubA twoSubB twoSubR twoSubT twoSubP l (1 / 2) k 1).2 =
        (((1 / 2 : ℝ) : ℂ)) • skeletonRhs twoSubA twoSubB twoSubT l := by
      rw [approxRichardsonSeq_succ, approxRichardsonSeq_zero]
      dsimp only
      simp only [map_zero,
        pcgIterate_zero_zero (posDef_galerkinImpedance twoSubT_posDef twoSubR_injective)
          twoSubP_posDef k,
        smul_zero, sub_zero, zero_add]
    rw [hseq1] at happly
    have hg_val : skeletonRhs twoSubA twoSubB twoSubT l =
        WithLp.toLp 2 ![((2 : ℂ) * Complex.I) * ((1 : ℂ) - 2 * Complex.I)⁻¹,
          ((2 : ℂ) * Complex.I) * ((1 : ℂ) - 2 * Complex.I)⁻¹] := by
      rw [skeletonRhs_def, twoSub_augmentedVolumeOp_inv]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [twoSubB, twoSubT, l]
    have h0 := congr_fun (congr_arg WithLp.ofLp happly) 0
    rw [hg_val] at h0
    simp only [M, twoSub_skeletonOp, twoSubScatteringFactor, toEuclideanLin_ofLp_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Fin.isValue] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hre
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre

end ErrataCounterexamples

section TwoDofWitnesses

/-- Two-subdomain, two-skeleton-DOF Helmholtz volume operator $A = (1 - i) I_4$. -/
noncomputable def twoDofA : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 : ℂ) - Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- Subdomain interface trace operator $B = I_4$. -/
def twoDofB : Matrix (Fin 4) (Fin 4) ℂ := 1

/-- Impedance operator $T = I_4$. -/
def twoDofT : Matrix (Fin 4) (Fin 4) ℂ := 1

/-- Subdomain-to-skeleton restriction operator $R = \begin{pmatrix} I_2 \\ I_2 \end{pmatrix}$
embedding 2 shared interface DOFs into the 4-dimensional multi-trace space. -/
def twoDofR : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i.val % 2 = j.val then 1 else 0

/-- Anisotropic Hermitian positive definite preconditioner $P = \mathrm{diag}(1, 4)$ on the
2-DOF skeleton, ensuring $\mathrm{cond}_2(P^{1/2}(R^* T R)P^{1/2}) > 1$ and hence
$\epsilon_k > 0$ for all $k \ge 1$. -/
def twoDofP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 4]

private lemma twoDofT_posDef : twoDofT.PosDef := Matrix.PosDef.one

private lemma twoDofB_conjTranspose_injective : Function.Injective twoDofBᴴ.mulVec := by
  intro x y h
  simpa [twoDofB] using h

private lemma twoDofR_injective : Function.Injective twoDofR.mulVec := by
  intro x y h
  ext i
  fin_cases i
  · have h0 : twoDofR.mulVec x 0 = twoDofR.mulVec y 0 := congr_fun h 0
    simpa [twoDofR, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · have h1 : twoDofR.mulVec x 1 = twoDofR.mulVec y 1 := congr_fun h 1
    simpa [twoDofR, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

private lemma twoDofP_posDef : twoDofP.PosDef := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
  have hQ_inj : Function.Injective Q.mulVec := by
    intro x y h
    ext i
    fin_cases i
    · have h0 : Q.mulVec x 0 = Q.mulVec y 0 := congr_fun h 0
      simpa [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 : Q.mulVec x 1 = Q.mulVec y 1 := congr_fun h 1
      have h1' : (2 : ℂ) * x 1 = (2 : ℂ) * y 1 := by
        simpa [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
      exact mul_left_cancel₀ two_ne_zero h1'
  have hQ_eq : Qᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Q = twoDofP := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, twoDofP, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  rw [← hQ_eq]
  exact (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef).conjTranspose_mul_mul_same
    hQ_inj

private lemma twoDof_augmentedVolumeOp_eq :
    augmentedVolumeOp twoDofA twoDofB twoDofT =
      ((1 : ℂ) - 2 * Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [augmentedVolumeOp_def, twoDofA, twoDofB, twoDofT]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  rw [← sub_smul]
  congr 1
  ring

private lemma twoDof_augmentedVolumeOp_isUnit :
    IsUnit (augmentedVolumeOp twoDofA twoDofB twoDofT) := by
  have hne : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  rw [isUnit_iff_exists_inv]
  refine ⟨(((1 : ℂ) - 2 * Complex.I)⁻¹) • (1 : Matrix (Fin 4) (Fin 4) ℂ), ?_⟩
  rw [twoDof_augmentedVolumeOp_eq, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul,
    Matrix.mul_one]

private lemma twoDof_augmentedVolumeOp_inv :
    (augmentedVolumeOp twoDofA twoDofB twoDofT)⁻¹ =
      (((1 : ℂ) - 2 * Complex.I)⁻¹) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hne : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  apply Matrix.inv_eq_right_inv
  rw [twoDof_augmentedVolumeOp_eq, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul,
    Matrix.mul_one]

private lemma twoDof_dissipative (u : EuclideanSpace ℂ (Fin 4)) :
    RCLike.im ⟪u, twoDofA.toEuclideanLin u⟫_ℂ ≤ 0 := by
  have hlin : twoDofA.toEuclideanLin u = ((1 : ℂ) - Complex.I) • u := by
    apply WithLp.ofLp_injective 2
    change (((1 : ℂ) - Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ u.ofLp =
      ((1 : ℂ) - Complex.I) • u.ofLp
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.im_to_complex,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith [sq_nonneg ‖u‖]

private lemma twoDof_uniqueness (u : EuclideanSpace ℂ (Fin 4))
    (_hu : twoDofB.toEuclideanLin u ∈ LinearMap.range twoDofR.toEuclideanLin)
    (horth : ∀ v : EuclideanSpace ℂ (Fin 4),
      twoDofB.toEuclideanLin v ∈ LinearMap.range twoDofR.toEuclideanLin →
      ⟪v, twoDofA.toEuclideanLin u⟫_ℂ = 0) : u = 0 := by
  have h0 := horth u _hu
  have hlin : twoDofA.toEuclideanLin u = ((1 : ℂ) - Complex.I) • u := by
    apply WithLp.ofLp_injective 2
    change (((1 : ℂ) - Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ u.ofLp =
      ((1 : ℂ) - Complex.I) • u.ofLp
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hlin, inner_smul_right] at h0
  have hne : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h1
    have hre := congr_arg Complex.re h1
    simp at hre
  have hinner0 : ⟪u, u⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hne
  exact inner_self_eq_zero.mp hinner0

private lemma twoDof_galerkinImpedance :
    galerkinImpedance twoDofT twoDofR = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [galerkinImpedance_def, twoDofT, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoDofR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma twoDof_galerkinImpedance_inv :
    (galerkinImpedance twoDofT twoDofR)⁻¹ =
      ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [twoDof_galerkinImpedance, smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, one_smul,
    Matrix.mul_one]

private lemma twoDof_exchangeOp :
    exchangeOp twoDofT twoDofR =
      Matrix.of fun i j ↦ if (i.val + 2) % 4 = j.val then (1 : ℂ) else 0 := by
  rw [exchangeOp_def, impedanceProjector_def, twoDof_galerkinImpedance_inv, twoDofT]
  simp only [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
  rw [mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoDofR, Matrix.mul_apply, Fin.sum_univ_two]

private lemma twoDof_scatteringOp :
    scatteringOp twoDofA twoDofB twoDofT =
      twoSubScatteringFactor • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [scatteringOp_def, twoDof_augmentedVolumeOp_inv, twoDofB, twoDofT]
  have hne : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, smul_smul]
  calc (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((2 : ℂ) * Complex.I * ((1 : ℂ) - 2 * Complex.I)⁻¹) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      = (1 + (2 : ℂ) * Complex.I * ((1 : ℂ) - 2 * Complex.I)⁻¹) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [add_smul, one_smul]
    _ = twoSubScatteringFactor • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          congr 1; rw [twoSubScatteringFactor]; field_simp [hne]; ring_nf; norm_num

private lemma twoDof_dualImpedanceNorm_eq_norm (q : EuclideanSpace ℂ (Fin 4)) :
    dualImpedanceNorm twoDofT q = ‖q‖ := by
  rw [dualImpedanceNorm_def, Matrix.energyNorm_def]
  have hinv1 : twoDofT⁻¹ = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by simp [twoDofT]
  rw [hinv1, toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
  norm_cast
  exact Real.sqrt_sq (norm_nonneg q)

private lemma twoDof_skeletonOp_apply (q : EuclideanSpace ℂ (Fin 4)) :
    let Mq := (((1 : Matrix (Fin 4) (Fin 4) ℂ) +
      exchangeOp twoDofT twoDofR * scatteringOp twoDofA twoDofB twoDofT).toEuclideanLin q).ofLp
    Mq 0 = q.ofLp 0 + twoSubScatteringFactor * q.ofLp 2 ∧
    Mq 1 = q.ofLp 1 + twoSubScatteringFactor * q.ofLp 3 ∧
    Mq 2 = twoSubScatteringFactor * q.ofLp 0 + q.ofLp 2 ∧
    Mq 3 = twoSubScatteringFactor * q.ofLp 1 + q.ofLp 3 := by
  intro Mq
  dsimp only [Mq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [twoDof_exchangeOp, twoDof_scatteringOp, Matrix.mul_smul, Matrix.mul_one,
      toEuclideanLin_ofLp_apply, Fin.sum_univ_four]
    simp

private lemma pair_skeleton_sq_ge (a b : ℂ) :
    1 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
      ‖a + twoSubScatteringFactor * b‖ ^ 2 + ‖twoSubScatteringFactor * a + b‖ ^ 2 := by
  have h0 : ‖a + twoSubScatteringFactor * b‖ ^ 2 =
      (a.re + (twoSubScatteringFactor * b).re) ^ 2 +
      (a.im + (twoSubScatteringFactor * b).im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
  have h1 : ‖twoSubScatteringFactor * a + b‖ ^ 2 =
      ((twoSubScatteringFactor * a).re + b.re) ^ 2 +
      ((twoSubScatteringFactor * a).im + b.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsf_re : twoSubScatteringFactor.re = 1 / 5 := by
    norm_num [twoSubScatteringFactor, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hsf_im : twoSubScatteringFactor.im = 2 / 5 := by
    norm_num [twoSubScatteringFactor, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [h0, h1, ha, hb]
  simp only [Complex.mul_re, Complex.mul_im, hsf_re, hsf_im]
  have hid :
      (a.re + (1 / 5 * b.re - 2 / 5 * b.im)) ^ 2 +
        (a.im + (1 / 5 * b.im + 2 / 5 * b.re)) ^ 2 +
        ((1 / 5 * a.re - 2 / 5 * a.im) + b.re) ^ 2 +
        ((1 / 5 * a.im + 2 / 5 * a.re) + b.im) ^ 2 -
        1 / 2 * (a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2)) =
      (2 / 5) * ((a.re + b.re) ^ 2 + (a.im + b.im) ^ 2) +
        (3 / 10) * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) := by ring
  have hsos : 0 ≤ (2 / 5 : ℝ) * ((a.re + b.re) ^ 2 + (a.im + b.im) ^ 2) +
        (3 / 10 : ℝ) * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) := by
    positivity
  linarith

private lemma twoDof_skeletonInfSup_pos :
    0 < skeletonInfSup twoDofA twoDofB twoDofR twoDofT := by
  have hlower : ∀ q : EuclideanSpace ℂ (Fin 4), q ≠ 0 →
      1 / Real.sqrt 2 ≤
        dualImpedanceNorm twoDofT
          (((1 : Matrix (Fin 4) (Fin 4) ℂ) +
            exchangeOp twoDofT twoDofR * scatteringOp twoDofA twoDofB twoDofT).toEuclideanLin q) /
        dualImpedanceNorm twoDofT q := by
    intro q hq
    rw [twoDof_dualImpedanceNorm_eq_norm, twoDof_dualImpedanceNorm_eq_norm,
      le_div_iff₀ (norm_pos_iff.mpr hq)]
    have hsq : (1 / Real.sqrt 2 * ‖q‖) ^ 2 ≤
        ‖((1 : Matrix (Fin 4) (Fin 4) ℂ) +
          exchangeOp twoDofT twoDofR *
            scatteringOp twoDofA twoDofB twoDofT).toEuclideanLin q‖ ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      obtain ⟨hr0, hr1, hr2, hr3⟩ := twoDof_skeletonOp_apply q
      dsimp only at hr0 hr1 hr2 hr3
      rw [hr0, hr1, hr2, hr3]
      have hp02 := pair_skeleton_sq_ge (q.ofLp 0) (q.ofLp 2)
      have hp13 := pair_skeleton_sq_ge (q.ofLp 1) (q.ofLp 3)
      linarith
    nlinarith [norm_nonneg
        ((1 + exchangeOp twoDofT twoDofR * scatteringOp twoDofA twoDofB twoDofT).toEuclideanLin q),
      mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)) (norm_nonneg q)]
  have hle : 1 / Real.sqrt 2 ≤ skeletonInfSup twoDofA twoDofB twoDofR twoDofT := by
    refine le_csInf ⟨_, ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℂ), fun h ↦ by
      have := congr_fun (congr_arg WithLp.ofLp h) 0; simp at this, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hlower q hq
  exact lt_of_lt_of_le (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))) hle

private lemma twoDof_condNumber_gt_one :
    1 < (splitPrecondGalerkinOp (galerkinImpedance twoDofT twoDofR) twoDofP).l2CondNumber := by
  let L₀ := galerkinImpedance twoDofT twoDofR
  have hL₀ : L₀.PosDef := posDef_galerkinImpedance twoDofT_posDef twoDofR_injective
  have hκ_ge : 1 ≤ (splitPrecondGalerkinOp L₀ twoDofP).l2CondNumber :=
    Matrix.one_le_l2CondNumber (posDef_splitPrecondGalerkinOp hL₀ twoDofP_posDef).isUnit
  by_contra hnot
  have hκ_eq : (splitPrecondGalerkinOp L₀ twoDofP).l2CondNumber = 1 :=
    le_antisymm (not_lt.mp hnot) hκ_ge
  have hε1_zero : pcgContractionFactor L₀ twoDofP 1 = 0 := by
    rw [pcgContractionFactor_def, hκ_eq]
    norm_num
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hcheb := energyNorm_pcgIterate_sub_le_chebyshev hL₀ twoDofP_posDef b 0 1
  rw [hε1_zero, zero_mul] at hcheb
  have heq_zero : L₀⁻¹.toEuclideanLin b - pcgIterate L₀ twoDofP b 0 1 = 0 :=
    (Matrix.energyNorm_eq_zero_iff hL₀).mp (le_antisymm hcheb (L₀.energyNorm_nonneg _))
  have hpcg_eq : pcgIterate L₀ twoDofP b 0 1 = L₀⁻¹.toEuclideanLin b :=
    (sub_eq_zero.mp heq_zero).symm
  have hmem := pcgIterate_sub_mem_krylovSubspace hL₀ twoDofP_posDef b 0 1
  rw [hpcg_eq, sub_zero, map_zero, sub_zero, Module.End.krylovSubspace_def] at hmem
  have hset : ((fun j : ℕ ↦
      ((twoDofP * L₀).toEuclideanLin ^ j) (twoDofP.toEuclideanLin b)) '' Set.Iio 1) =
      {twoDofP.toEuclideanLin b} := by
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      simp [hj0]
    · rintro rfl
      exact ⟨0, Nat.zero_lt_one, by simp⟩
  rw [hset, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
  have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
  have hL₀_inv : L₀⁻¹ = ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    twoDof_galerkinImpedance_inv
  rw [hL₀_inv] at h0 h1
  have h0' : c = (2 : ℂ)⁻¹ := by simpa [twoDofP, b] using h0
  have h1' : c * 4 = (2 : ℂ)⁻¹ := by simpa [twoDofP, b] using h1
  rw [h0'] at h1'
  have hre := congr_arg Complex.re h1'
  norm_num at hre

private lemma twoDof_exists_k_pcg_threshold :
    ∃ k : ℕ, 1 ≤ k ∧
      0 < pcgContractionFactor (galerkinImpedance twoDofT twoDofR) twoDofP k ∧
      pcgContractionFactor (galerkinImpedance twoDofT twoDofR) twoDofP k <
        ((1 / 2 : ℝ) * (1 - 1 / 2) *
          (skeletonInfSup twoDofA twoDofB twoDofR twoDofT) ^ 2 / 8) ^ 2 := by
  let L₀ := galerkinImpedance twoDofT twoDofR
  set κ := (splitPrecondGalerkinOp L₀ twoDofP).l2CondNumber
  have hκ_gt : 1 < κ := twoDof_condNumber_gt_one
  have hsqrt_gt : 1 < Real.sqrt κ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt κ := Real.sqrt_lt_sqrt zero_le_one hκ_gt
  set q : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htendsto : Filter.Tendsto (fun k : ℕ ↦ 2 * q ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul 2
  set δ : ℝ := ((1 / 2 : ℝ) * (1 - 1 / 2) *
    (skeletonInfSup twoDofA twoDofB twoDofR twoDofT) ^ 2 / 8) ^ 2
  have hγ_pos : 0 < skeletonInfSup twoDofA twoDofB twoDofR twoDofT := twoDof_skeletonInfSup_pos
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendsto δ hδ_pos
  refine ⟨max N 1, le_max_right N 1, ?_, ?_⟩
  · rw [pcgContractionFactor_def]
    exact mul_pos two_pos (pow_pos hq_pos _)
  · rw [pcgContractionFactor_def]
    have hdist := hN (max N 1) (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos two_pos (pow_pos hq_pos _))] at hdist
    exact hdist

/-- **Non-vacuous kernel witness for Lemma 7.1 (`approxRichardson_converges_of_opNorm_lt_one`)**:
on the two-subdomain, two-skeleton-DOF discrete Helmholtz system
`(twoDofA, twoDofB, twoDofR, twoDofT, twoDofP)` with relaxation $\alpha = 1/2$ and nonzero
forcing $\mathbf{l} = \mathbf{e}_0$, there exists $k \ge 1$ such that the PCG contraction factor
is strictly positive ($0 < \epsilon$), $\|\mathfrak{R}\| < 1$, and
`approxRichardson_converges_of_opNorm_lt_one` yields zero-consistency-error convergence and the
explicit geometric error bound for all $n \ge 1$. -/
theorem lemma7_1_twoDof_witness :
    ∃ (k : ℕ), 1 ≤ k ∧
      0 < pcgContractionFactor (galerkinImpedance twoDofT twoDofR) twoDofP k ∧
      ‖coupledErrorMatrix (richardsonContractionModulus twoDofA twoDofB twoDofR twoDofT (1 / 2))
        (pcgContractionFactor (galerkinImpedance twoDofT twoDofR) twoDofP k)‖ < 1 ∧
      let L₀ := galerkinImpedance twoDofT twoDofR
      let ε := pcgContractionFactor L₀ twoDofP k
      let ρ := richardsonContractionModulus twoDofA twoDofB twoDofR twoDofT (1 / 2)
      let Rmat := coupledErrorMatrix ρ ε
      let l : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (1 : ℂ)
      let seq := approxRichardsonSeq twoDofA twoDofB twoDofR twoDofT twoDofP l (1 / 2) k
      let pinf := exactPcgTarget twoDofA twoDofB twoDofR twoDofT twoDofP l (1 / 2) k
      let e1 := coupledErrorVec twoDofA twoDofB twoDofR twoDofT twoDofP l (1 / 2) k 1
      let q_inf := (1 + exchangeOp twoDofT twoDofR *
        scatteringOp twoDofA twoDofB twoDofT)⁻¹.toEuclideanLin
          (skeletonRhs twoDofA twoDofB twoDofT l)
      (∀ {n : ℕ}, 1 ≤ n →
        dualImpedanceNorm twoDofT ((seq n).2 - q_inf) ≤
          ‖e1‖ * ‖Rmat‖ ^ (n - 1) / (1 - ‖Rmat‖)) ∧
      Filter.Tendsto (fun n ↦ dualImpedanceNorm twoDofT ((seq n).2 - q_inf))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ L₀.energyNorm (pinf n - (seq n).1)) Filter.atTop (nhds 0) := by
  obtain ⟨k, hk1, hε0, hε_lt⟩ := twoDof_exists_k_pcg_threshold
  have hthresh := pcg_threshold_implies_rate_lt_one twoDofT_posDef twoDofR_injective
    twoDof_augmentedVolumeOp_isUnit twoDof_dissipative
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hε0.le hε_lt
  dsimp only at hthresh
  have hR_lt :
      ‖coupledErrorMatrix (richardsonContractionModulus twoDofA twoDofB twoDofR twoDofT (1 / 2))
        (pcgContractionFactor (galerkinImpedance twoDofT twoDofR) twoDofP k)‖ < 1 :=
    lt_of_le_of_lt (hthresh.2.1.trans hthresh.2.2) hthresh.1
  exact ⟨k, hk1, hε0, hR_lt, approxRichardson_converges_of_opNorm_lt_one twoDofT_posDef
    twoDofB_conjTranspose_injective twoDofR_injective twoDofP_posDef
    twoDof_augmentedVolumeOp_isUnit twoDof_dissipative twoDof_uniqueness
    (EuclideanSpace.single (0 : Fin 4) (1 : ℂ)) (by norm_num) (by norm_num) k hε0 hR_lt⟩

/-- **Non-vacuous kernel witness for Lemma 7.2
(`approxRichardson_geometric_rate_of_pcg_threshold`)**:
on the two-subdomain, two-skeleton-DOF discrete Helmholtz system
`(twoDofA, twoDofB, twoDofR, twoDofT, twoDofP)` with $\alpha = 1/2$ and nonzero forcing
$\mathbf{l} = \mathbf{e}_0$, there exists $k \ge 1$ satisfying the sharpened PCG accuracy
threshold $0 < \epsilon < (\alpha(1 - \alpha)\gamma_h^2 / 8)^2$ such that
`approxRichardson_geometric_rate_of_pcg_threshold` yields $\rho + 4\sqrt{\epsilon} < 1$,
zero-consistency-error convergence, and the explicit geometric rate bound for all $n \ge 1$. -/
theorem lemma7_2_twoDof_witness :
    ∃ (k : ℕ), 1 ≤ k ∧
      0 < pcgContractionFactor (galerkinImpedance twoDofT twoDofR) twoDofP k ∧
      pcgContractionFactor (galerkinImpedance twoDofT twoDofR) twoDofP k <
        ((1 / 2 : ℝ) * (1 - 1 / 2) *
          (skeletonInfSup twoDofA twoDofB twoDofR twoDofT) ^ 2 / 8) ^ 2 ∧
      let L₀ := galerkinImpedance twoDofT twoDofR
      let ε := pcgContractionFactor L₀ twoDofP k
      let ρ := richardsonContractionModulus twoDofA twoDofB twoDofR twoDofT (1 / 2)
      let r := ρ + 4 * Real.sqrt ε
      let l : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (1 : ℂ)
      let seq := approxRichardsonSeq twoDofA twoDofB twoDofR twoDofT twoDofP l (1 / 2) k
      let e1 := coupledErrorVec twoDofA twoDofB twoDofR twoDofT twoDofP l (1 / 2) k 1
      let q_inf := (1 + exchangeOp twoDofT twoDofR *
        scatteringOp twoDofA twoDofB twoDofT)⁻¹.toEuclideanLin
          (skeletonRhs twoDofA twoDofB twoDofT l)
      r < 1 ∧
      (∀ {n : ℕ}, 1 ≤ n →
        dualImpedanceNorm twoDofT ((seq n).2 - q_inf) ≤ ‖e1‖ * r ^ (n - 1) / (1 - r)) ∧
      Filter.Tendsto (fun n ↦ dualImpedanceNorm twoDofT ((seq n).2 - q_inf))
        Filter.atTop (nhds 0) := by
  obtain ⟨k, hk1, hε0, hε_lt⟩ := twoDof_exists_k_pcg_threshold
  exact ⟨k, hk1, hε0, hε_lt, approxRichardson_geometric_rate_of_pcg_threshold twoDofT_posDef
    twoDofB_conjTranspose_injective twoDofR_injective twoDofP_posDef
    twoDof_augmentedVolumeOp_isUnit twoDof_dissipative twoDof_uniqueness
    (EuclideanSpace.single (0 : Fin 4) (1 : ℂ)) (by norm_num) (by norm_num) k hε0 hε_lt⟩

end TwoDofWitnesses

end Papers.arxiv_2401_03073
