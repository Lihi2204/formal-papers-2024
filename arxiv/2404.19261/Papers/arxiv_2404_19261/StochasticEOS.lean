module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v1), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.MinibatchMoments
public import Papers.arxiv_2404_19261.KernelNormSpectral
public import Papers.arxiv_2404_19261.SecondMomentDynamics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stochastic Edge of Stability, Theorem 2.1, and Exact-Decoupling Witnesses

Formalizes Sections 2.2–2.4 and Appendices A.3–A.4 of Atish Agarwala and Jeffrey Pennington,
*High dimensional analysis reveals conservative sharpening and a stochastic edge of stability*
(`arXiv:2404.19261v1`), proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2404_19261.covDynamicsLinearMap`,
  `Papers.arxiv_2404_19261.residualSecondMoment_eq_iterate_covDynamicsLinearMap`,
  `Papers.arxiv_2404_19261.expected_mseLoss_tendsto_zero_iff_residualSecondMoment`,
  `Papers.arxiv_2404_19261.fullBatch_covDynamicsOp_eigenvalue_lt_one`,
  `Papers.arxiv_2404_19261.residualSecondMoment_tendsto_zero_iff_rotated_diag`: linear
  second-moment operator characterization, loss convergence equivalence, and impossibility of
  full-batch S-EOS.
- `Papers.arxiv_2404_19261.detDiagMatrixWR_posSemidef`,
  `Papers.arxiv_2404_19261.stochDiagMatrixWR_posSemidef`,
  `Papers.arxiv_2404_19261.stochDiagMatrix_posSemidef`,
  `Papers.arxiv_2404_19261.detDiagMatrix_diagonal`,
  `Papers.arxiv_2404_19261.detDiagMatrix_posSemidef_iff`: positive semidefiniteness criteria
  for the deterministic and stochastic diagonal covariance evolution matrices.
- `Papers.arxiv_2404_19261.theorem_s_eos_of_psd`,
  `Papers.arxiv_2404_19261.theorem_s_eos_WR`,
  `Papers.arxiv_2404_19261.theorem_s_eos_withoutReplacement`,
  `Papers.arxiv_2404_19261.theorem_s_eos_of_decoupled_eigenbasis`,
  `Papers.arxiv_2404_19261.detDiagMatrix_fullBatch_min_eig`: Theorem 2.1
  and full-batch minimum-eigenvalue formula.
- `Papers.arxiv_2404_19261.trace_covDynamicsOp_smul_one`,
  `Papers.arxiv_2404_19261.trace_residualSecondMoment_smul_one`,
  `Papers.arxiv_2404_19261.exists_stochasticEOS_divergent_witness`,
  `Papers.arxiv_2404_19261.exists_stochasticEOS_critical_witness`,
  `Papers.arxiv_2404_19261.stochasticEOS_nonvacuous_WR`,
  `Papers.arxiv_2404_19261.hadamard2_exact_decoupling_counterexample`: isotropic scalar-NTK
  trace evolution, genuine S-EOS non-vacuity witnesses, and the $2 \times 2$ Hadamard
  exact-decoupling counterexample.

## Source correspondence

- Section 2.2 (`sgd_eos.tex:478-489`): `covDynamicsLinearMap`,
  `expected_mseLoss_tendsto_zero_iff_residualSecondMoment`,
  `fullBatch_covDynamicsOp_eigenvalue_lt_one`, and
  `residualSecondMoment_tendsto_zero_iff_rotated_diag`.
- Section 2.3 & Appendix A.3 (`sgd_eos.tex:517-553`, `sgd_eos.tex:1486-1548`): PSD criteria,
  Theorem 2.1, and `detDiagMatrix_fullBatch_min_eig`.
- Section 2.4 & Appendix A.4 (`sgd_eos.tex:573-575`): `stochasticEOS_nonvacuous_WR` and
  concrete S-EOS / Hadamard witnesses.

## Formalization notes

See `Papers/arxiv_2404_19261/README.md` (`## Formalization Notes`, item 1) for the $2 \times 2$
Hadamard exact-decoupling counterexample (`hadamard2_exact_decoupling_counterexample`) showing that
under without-replacement sampling, Eq. (8) can hold exactly with $\mathbb{E}[\mathbf{z}_t
\mathbf{z}_t^\top] \to 0$ even when $\mathbf{A} \not\succeq 0$ and $\|\mathbf{A}\|_{\mathrm{op}}
> 1$.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator MatrixOrder InnerProductSpace

/-! ### Section 2.2: Linear second-moment operator, expected loss, and full-batch S-EOS -/

private lemma diagPart_add {n : Type*} [DecidableEq n] (M N : Matrix n n ℝ) :
    diagPart (M + N) = diagPart M + diagPart N := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma diagPart_smul {n : Type*} [DecidableEq n] (c : ℝ) (M : Matrix n n ℝ) :
    diagPart (c • M) = c • diagPart M := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The linear second-moment evolution operator $\mathbf{T}$ of Eq. (7) as an $\mathbb{R}$-linear
endomorphism on $D \times D$ matrices (`sgd_eos.tex:477`). -/
noncomputable def covDynamicsLinearMap {D : ℕ} (η : ℝ) (B : ℕ)
    (Θ : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] Matrix (Fin D) (Fin D) ℝ where
  toFun := covDynamicsOp η B Θ
  map_add' M N := by
    simp only [covDynamicsOp_def, diagPart_add, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c M := by
    simp only [covDynamicsOp_def, diagPart_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub, RingHom.id_apply]
    simp only [smul_comm c]

@[simp]
theorem covDynamicsLinearMap_apply {D : ℕ} (η : ℝ) (B : ℕ)
    (Θ covMat : Matrix (Fin D) (Fin D) ℝ) :
    covDynamicsLinearMap η B Θ covMat = covDynamicsOp η B Θ covMat := by rfl

/-- Iterated linear-operator representation $\boldsymbol{\Sigma}_t = \mathbf{T}^t(\mathbf{z}_0
\mathbf{z}_0^\top)$ for $1 \le B$ and $2 \le D$. -/
theorem residualSecondMoment_eq_iterate_covDynamicsLinearMap {D P B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (hD : 2 ≤ D) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) :
    residualSecondMoment η B J Pseq z₀ t μ =
      ((covDynamicsLinearMap η B (empiricalNTK J)) ^ t) (Matrix.vecMulVec z₀ z₀) := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  induction t with
  | zero =>
    rw [residualSecondMoment_zero, pow_zero, one_apply_eq_self]
  | succ t ih =>
    rw [residualSecondMoment_succ hP hB hD η J z₀ t, pow_succ', mul_apply_eq_comp, ← ih,
      covDynamicsLinearMap_apply]

/-- Iterated linear-operator representation in dimension $D = 1$ for $1 \le B$. -/
theorem residualSecondMoment_eq_iterate_covDynamicsLinearMap_dim_one {P B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ)
    (J : Matrix (Fin 1) (Fin P) ℝ) (z₀ : Fin 1 → ℝ) (t : ℕ) :
    residualSecondMoment η B J Pseq z₀ t μ =
      ((covDynamicsLinearMap η B (empiricalNTK J)) ^ t) (Matrix.vecMulVec z₀ z₀) := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  induction t with
  | zero =>
    rw [residualSecondMoment_zero, pow_zero, one_apply_eq_self]
  | succ t ih =>
    rw [residualSecondMoment_succ_dim_one hP hB η J z₀ t, pow_succ', mul_apply_eq_comp,
      ← ih, covDynamicsLinearMap_apply]

/-- Expected full-dataset MSE loss converges to $0$ if and only if the residual second-moment
matrix converges to $\mathbf{0}$ (`sgd_eos.tex:480-482`). -/
theorem expected_mseLoss_tendsto_zero_iff_residualSecondMoment {D P B : ℕ} (hD : 1 ≤ D)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (f₀ yTr : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ θInit : Fin P → ℝ) :
    Tendsto (fun t ↦ ∫ ω, mseLoss (linearizedModel f₀ J θ₀) yTr
        (linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω) ∂μ) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ residualSecondMoment η B J Pseq
        (linearizedModel f₀ J θ₀ θInit - yTr) t μ) atTop (𝓝 0) := by
  let z₀ : Fin D → ℝ := linearizedModel f₀ J θ₀ θInit - yTr
  have hEq : ∀ t, ∫ ω, mseLoss (linearizedModel f₀ J θ₀) yTr
      (linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω) ∂μ =
        (1 / (2 * (D : ℝ))) * (residualSecondMoment η B J Pseq z₀ t μ).trace :=
    fun t ↦ expected_mseLoss_eq_trace_residualSecondMoment hP η f₀ yTr J θ₀ θInit t
  simp_rw [hEq]
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  constructor
  · intro h_loss
    have h_tr : Tendsto (fun t ↦ (residualSecondMoment η B J Pseq z₀ t μ).trace) atTop (𝓝 0) := by
      have h := h_loss.const_mul (2 * (D : ℝ))
      simpa [mul_assoc, hD_pos.ne'] using h
    have hdiag_nn : ∀ t (i : Fin D), 0 ≤ residualSecondMoment η B J Pseq z₀ t μ i i := by
      intro t i
      have hpsd := residualSecondMoment_posSemidef η J hP z₀ t
      simpa using hpsd.diag_nonneg
    have hdiag_tend : ∀ i : Fin D,
        Tendsto (fun t ↦ residualSecondMoment η B J Pseq z₀ t μ i i) atTop (𝓝 0) := by
      intro i
      refine squeeze_zero (fun t ↦ hdiag_nn t i) (fun t ↦ ?_) h_tr
      change residualSecondMoment η B J Pseq z₀ t μ i i ≤
        ∑ j : Fin D, residualSecondMoment η B J Pseq z₀ t μ j j
      exact Finset.single_le_sum (f := fun j ↦ residualSecondMoment η B J Pseq z₀ t μ j j)
        (fun j _ ↦ hdiag_nn t j) (Finset.mem_univ i)
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    change Tendsto (fun t ↦ residualSecondMoment η B J Pseq z₀ t μ i j) atTop (𝓝 0)
    simp_rw [residualSecondMoment_apply]
    have ha : Tendsto (fun t ↦ ∫ ω, (linearSgdResidualSeq η B J Pseq z₀ t ω i) ^ 2 ∂μ)
        atTop (𝓝 0) := by
      simpa [residualSecondMoment_apply, sq] using hdiag_tend i
    have hb : Tendsto (fun t ↦ ∫ ω, (linearSgdResidualSeq η B J Pseq z₀ t ω j) ^ 2 ∂μ)
        atTop (𝓝 0) := by
      simpa [residualSecondMoment_apply, sq] using hdiag_tend j
    exact tendsto_integral_mul_zero_of_sq
      (fun t ↦ linearSgdResidualSeq_memLp hP η J z₀ t i)
      (fun t ↦ linearSgdResidualSeq_memLp hP η J z₀ t j) ha hb
  · intro h_mat
    have h_tr : Tendsto (fun t ↦ (residualSecondMoment η B J Pseq z₀ t μ).trace) atTop (𝓝 0) := by
      have hsum : Tendsto (fun t ↦ ∑ i : Fin D, residualSecondMoment η B J Pseq z₀ t μ i i)
          atTop (𝓝 (∑ _i : Fin D, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun i _ ↦ ?_
        exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h_mat) i)) i
      have htr_eq : (fun t ↦ (residualSecondMoment η B J Pseq z₀ t μ).trace) =
          fun t ↦ ∑ i : Fin D, residualSecondMoment η B J Pseq z₀ t μ i i := rfl
      simpa [htr_eq] using hsum
    simpa using h_tr.const_mul (1 / (2 * (D : ℝ)))

/-- Impossibility of full-batch S-EOS (`sgd_eos.tex:485-486`): when $B = D \ge 2$,
$\boldsymbol{\Theta} = \mathbf{V}\mathrm{diag}(\lambda)\mathbf{V}^\top \succ 0$ with
$\mathbf{V}^\top\mathbf{V} = \mathbf{I}$, and $\eta\max\lambda[\boldsymbol{\Theta}] < 2$, every
real eigenvalue $\mu_0$ of $\mathbf{T}$ satisfies $|\mu_0| < 1$ (so $\mu_0 \ne 1$). -/
theorem fullBatch_covDynamicsOp_eigenvalue_lt_one {D : ℕ} (hD : 2 ≤ D) {η : ℝ} (hη : 0 < η)
    {Θ V : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hΘ_eq : Θ = V * Matrix.diagonal lam * Vᵀ) (hV : Vᵀ * V = 1) (hΘ : Θ.PosDef)
    (hEOS : η * maxEigenvalue Θ < 2) {μ₀ : ℝ}
    (hμ₀ : ∃ M : Matrix (Fin D) (Fin D) ℝ, M ≠ 0 ∧ covDynamicsOp η D Θ M = μ₀ • M) :
    |μ₀| < 1 := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin D))).mp hV
  have hlam_bound : ∀ α : Fin D, |1 - η * lam α| < 1 := by
    intro α
    let e : Fin D → ℝ := V *ᵥ Pi.single α (1 : ℝ)
    have hee : e ⬝ᵥ e = 1 := by
      calc
        e ⬝ᵥ e = Pi.single α (1 : ℝ) ⬝ᵥ (Vᵀ *ᵥ (V *ᵥ Pi.single α (1 : ℝ))) := by
          simp only [e, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = Pi.single α (1 : ℝ) ⬝ᵥ ((Vᵀ * V) *ᵥ Pi.single α (1 : ℝ)) := by
          rw [Matrix.mulVec_mulVec]
        _ = Pi.single α (1 : ℝ) ⬝ᵥ Pi.single α (1 : ℝ) := by
          rw [hV, Matrix.one_mulVec]
        _ = 1 := by simp
    have he0 : e ≠ 0 := by
      intro h0
      simp [h0] at hee
    have hdiag_single : Matrix.diagonal lam *ᵥ Pi.single α (1 : ℝ) =
        lam α • Pi.single α (1 : ℝ) := by
      ext i
      by_cases hi : i = α <;> simp [hi]
    have hΘe : Θ *ᵥ e = lam α • e := by
      calc
        Θ *ᵥ e = (V * Matrix.diagonal lam * Vᵀ) *ᵥ (V *ᵥ Pi.single α (1 : ℝ)) := by
          rw [hΘ_eq]
        _ = (V * Matrix.diagonal lam) *ᵥ ((Vᵀ * V) *ᵥ Pi.single α (1 : ℝ)) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = V *ᵥ (Matrix.diagonal lam *ᵥ Pi.single α (1 : ℝ)) := by
          rw [hV, Matrix.one_mulVec, Matrix.mulVec_mulVec]
        _ = V *ᵥ (lam α • Pi.single α (1 : ℝ)) := by rw [hdiag_single]
        _ = lam α • e := by rw [Matrix.mulVec_smul]
    have hlam_pos : 0 < lam α := by
      have hpd := hΘ.dotProduct_mulVec_pos he0
      rw [star_trivial, hΘe, dotProduct_smul, smul_eq_mul, hee, mul_one] at hpd
      exact hpd
    have hlam_le : lam α ≤ maxEigenvalue Θ := by
      have hray := dotProduct_mulVec_le_maxEigenvalue hΘ.isHermitian e
      rwa [hΘe, dotProduct_smul, smul_eq_mul, hee, mul_one, mul_one] at hray
    have hηlam_lt : η * lam α < 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlam_le hη.le) hEOS
    have hηlam_pos : 0 < η * lam α := mul_pos hη hlam_pos
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rcases hμ₀ with ⟨M, hM0, hM⟩
  rw [covDynamicsOp_fullBatch hD] at hM
  let S : Matrix (Fin D) (Fin D) ℝ := rotatedSecondMoment V M
  have hS0 : S ≠ 0 := by
    intro h0
    apply hM0
    calc
      M = (V * Vᵀ) * M * (V * Vᵀ) := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = V * S * Vᵀ := by simp only [S, rotatedSecondMoment_def, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hex : ∃ α β : Fin D, S α β ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS0 (Matrix.ext fun α β ↦ hall α β)
  obtain ⟨α, β, hαβ⟩ := hex
  let Dmat : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal fun γ ↦ 1 - η * lam γ
  have hconj_step : Vᵀ * (1 - η • Θ) * V = Dmat := by
    calc
      Vᵀ * (1 - η • Θ) * V = Vᵀ * V - η • (Vᵀ * Θ * V) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul]
      _ = 1 - η • Matrix.diagonal lam := by
        rw [hV, hΘ_eq]
        simp only [← Matrix.mul_assoc]
        rw [hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
      _ = Dmat := by
        ext i j
        by_cases hij : i = j <;> simp [Dmat, hij]
  have hrot_lhs : Vᵀ * ((1 - η • Θ) * M * (1 - η • Θ)) * V = Dmat * S * Dmat := by
    calc
      Vᵀ * ((1 - η • Θ) * M * (1 - η • Θ)) * V
          = Vᵀ * ((1 - η • Θ) * (V * Vᵀ) * M * (V * Vᵀ) * (1 - η • Θ)) * V := by
        rw [hVVt, Matrix.mul_one, Matrix.mul_one]
      _ = (Vᵀ * (1 - η • Θ) * V) * (Vᵀ * M * V) * (Vᵀ * (1 - η • Θ) * V) := by
        simp only [Matrix.mul_assoc]
      _ = Dmat * S * Dmat := by rw [hconj_step, ← rotatedSecondMoment_def]
  have hrot_rhs : Vᵀ * (μ₀ • M) * V = μ₀ • S := by
    simp only [S, rotatedSecondMoment_def, Matrix.mul_smul, Matrix.smul_mul]
  have hrot_eq := congrArg (fun X ↦ (Vᵀ * X * V) α β) hM
  rw [hrot_lhs, hrot_rhs] at hrot_eq
  have hentry : (1 - η * lam α) * (1 - η * lam β) * S α β = μ₀ * S α β := by
    simpa [Dmat, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc, mul_left_comm,
      mul_comm] using hrot_eq
  have hμ₀_eq : μ₀ = (1 - η * lam α) * (1 - η * lam β) :=
    (mul_right_cancel₀ hαβ hentry).symm
  rw [hμ₀_eq, abs_mul]
  nlinarith [hlam_bound α, hlam_bound β, abs_nonneg (1 - η * lam α), abs_nonneg (1 - η * lam β)]

/-- Convergence of the full residual second-moment matrix $\boldsymbol{\Sigma}_t \to \mathbf{0}$
is equivalent to convergence of the diagonal entries of the rotated covariance $\mathbf{S}_t =
\mathbf{V}^\top \boldsymbol{\Sigma}_t \mathbf{V}$ (Lemma A.2). -/
theorem residualSecondMoment_tendsto_zero_iff_rotated_diag {D P B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : Vᵀ * V = 1) (z₀ : Fin D → ℝ) :
    Tendsto (fun t ↦ residualSecondMoment η B J Pseq z₀ t μ) atTop (𝓝 0) ↔
      ∀ α : Fin D,
        Tendsto (fun t ↦ rotatedSecondMoment V
          (residualSecondMoment η B J Pseq z₀ t μ) α α) atTop (𝓝 0) := by
  let Smat : ℕ → Matrix (Fin D) (Fin D) ℝ := fun t ↦ residualSecondMoment η B J Pseq z₀ t μ
  let y : ℕ → Ω → Fin D → ℝ := fun t ω α ↦
    ∑ i : Fin D, V i α * linearSgdResidualSeq η B J Pseq z₀ t ω i
  have hy_mem : ∀ t α, MemLp (fun ω ↦ y t ω α) 2 μ := fun t α ↦ by
    refine memLp_finsetSum _ fun i _ ↦ ?_
    exact (linearSgdResidualSeq_memLp hP η J z₀ t i).const_mul (V i α)
  have hrot_eq : ∀ t α β,
      rotatedSecondMoment V (Smat t) α β = ∫ ω, y t ω α * y t ω β ∂μ := by
    intro t α β
    have hint : ∀ i j : Fin D, Integrable (fun ω ↦
        (V i α * V j β) * (linearSgdResidualSeq η B J Pseq z₀ t ω i *
          linearSgdResidualSeq η B J Pseq z₀ t ω j)) μ := fun i j ↦
      (linearSgdResidualSeq_outer_integrable hP η J z₀ t i j).const_mul _
    have hsum1 : ∀ i : Fin D,
        ∑ j : Fin D, (V i α * V j β) * Smat t i j =
          ∫ ω, ∑ j : Fin D, (V i α * V j β) *
            (linearSgdResidualSeq η B J Pseq z₀ t ω i *
              linearSgdResidualSeq η B J Pseq z₀ t ω j) ∂μ := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, ← residualSecondMoment_apply]
    have hS : rotatedSecondMoment V (Smat t) α β =
        ∑ i : Fin D, ∑ j : Fin D, (V i α * V j β) * Smat t i j := by
      simp only [rotatedSecondMoment_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hS]
    simp_rw [hsum1]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [y]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · intro hSmat α
    have hS : (fun t ↦ rotatedSecondMoment V (Smat t) α α) =
        fun t ↦ ∑ i : Fin D, ∑ j : Fin D, (V i α * V j α) * Smat t i j := funext fun t ↦ by
      simp only [rotatedSecondMoment_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change Tendsto (fun t ↦ rotatedSecondMoment V (Smat t) α α) atTop (𝓝 0)
    rw [hS]
    have h0 : (0 : ℝ) = ∑ _i : Fin D, ∑ _j : Fin D, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    have hij := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hSmat) i)) j
    simpa only [Matrix.zero_apply, mul_zero] using hij.const_mul (V i α * V j α)
  · intro hdiag
    have hS_entry : ∀ α β, Tendsto (fun t ↦ rotatedSecondMoment V (Smat t) α β) atTop (𝓝 0) := by
      intro α β
      simp_rw [hrot_eq _ α β]
      have ha : Tendsto (fun t ↦ ∫ ω, (y t ω α) ^ 2 ∂μ) atTop (𝓝 0) := by
        have h : Tendsto (fun t ↦ rotatedSecondMoment V (Smat t) α α) atTop (𝓝 0) := hdiag α
        simp_rw [hrot_eq _ α α, ← sq] at h
        exact h
      have hb : Tendsto (fun t ↦ ∫ ω, (y t ω β) ^ 2 ∂μ) atTop (𝓝 0) := by
        have h : Tendsto (fun t ↦ rotatedSecondMoment V (Smat t) β β) atTop (𝓝 0) := hdiag β
        simp_rw [hrot_eq _ β β, ← sq] at h
        exact h
      exact tendsto_integral_mul_zero_of_sq (fun t ↦ hy_mem t α) (fun t ↦ hy_mem t β) ha hb
    have hVVt : V * Vᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin D))).mp hV
    have hrecon : ∀ t i j, Smat t i j =
        ∑ α : Fin D, ∑ β : Fin D, (V i α * V j β) * rotatedSecondMoment V (Smat t) α β := by
      intro t i j
      have hmat : Smat t = V * rotatedSecondMoment V (Smat t) * Vᵀ := by
        calc
          Smat t = (V * Vᵀ) * Smat t * (V * Vᵀ) := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
          _ = V * rotatedSecondMoment V (Smat t) * Vᵀ := by
            simp only [rotatedSecondMoment_def, Matrix.mul_assoc]
      conv_lhs => rw [hmat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    change Tendsto (fun t ↦ Smat t i j) atTop (𝓝 0)
    simp_rw [hrecon _ i j]
    have h0 : (0 : ℝ) = ∑ _α : Fin D, ∑ _β : Fin D, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun α _ ↦ tendsto_finsetSum _ fun β _ ↦ ?_
    simpa using (hS_entry α β).const_mul (V i α * V j β)

/-! ### Positive semidefiniteness criteria for `detDiagMatrix` and `stochDiagMatrix` -/

/-- The with-replacement deterministic diagonal matrix $\mathbf{A}_{\mathrm{wr}} =
(\mathbf{I} - \eta\boldsymbol{\Lambda})^2$ is positive semidefinite for symmetric
$\boldsymbol{\Lambda}$. -/
theorem detDiagMatrixWR_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (η : ℝ)
    {Λ : Matrix n n ℝ} (hΛ : Λ.IsSymm) :
    (detDiagMatrixWR η Λ).PosSemidef := by
  rw [detDiagMatrixWR_def, sq]
  have hsymm : (1 - η • Λ)ᴴ = 1 - η • Λ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul, hΛ.eq]
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (1 - η • Λ)
  rwa [hsymm] at hpos

/-- The with-replacement stochastic diagonal coupling matrix $\mathbf{B}_{\mathrm{wr}}$ is
positive semidefinite whenever $1 \le B \le D$. -/
theorem stochDiagMatrixWR_posSemidef {D B : ℕ} (hB : 1 ≤ B) (hBD : B ≤ D) (η : ℝ)
    (lam : Fin D → ℝ) (V : Matrix (Fin D) (Fin D) ℝ) :
    (stochDiagMatrixWR η B (Matrix.diagonal lam) (modeCouplingMatrix V)).PosSemidef := by
  let Λ : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal lam
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (le_trans hB hBD)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hc : 0 ≤ ((batchFraction B D)⁻¹ - 1) * η ^ 2 := by
    have h1 : 1 ≤ (batchFraction B D)⁻¹ := by
      rw [batchFraction_def, one_le_inv₀ (div_pos hB_pos hD_pos), div_le_one hD_pos]
      exact_mod_cast hBD
    exact mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg η)
  have hΛCΛ : (Λ * modeCouplingMatrix V * Λ).PosSemidef := by
    have h1 := (modeCouplingMatrix_posSemidef V).conjTranspose_mul_mul_same Λ
    have hΛ_herm : Λᴴ = Λ := (Matrix.isHermitian_diagonal lam).eq
    rwa [hΛ_herm] at h1
  rw [stochDiagMatrixWR_def]
  exact hΛCΛ.smul hc

private lemma inv_batchFraction_sub_pair_eq {B D : ℕ} (hB : 1 ≤ B) (hD : 2 ≤ D) :
    (batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹ =
      (D : ℝ) * ((D : ℝ) - (B : ℝ)) / ((B : ℝ) * ((D : ℝ) - 1)) := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDm1_ne : (D : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    linarith
  rw [batchFraction_def, pairBatchFraction_def]
  field_simp [hB_ne, hD_ne, hDm1_ne]
  ring

/-- The without-replacement stochastic diagonal coupling matrix $\mathbf{B}$ is positive
semidefinite whenever $1 \le B \le D$ and $2 \le D$. -/
theorem stochDiagMatrix_posSemidef {D B : ℕ} (hB : 1 ≤ B) (hBD : B ≤ D) (hD : 2 ≤ D)
    (η : ℝ) (lam : Fin D → ℝ) (V : Matrix (Fin D) (Fin D) ℝ) :
    (stochDiagMatrix η B (Matrix.diagonal lam) (modeCouplingMatrix V)).PosSemidef := by
  let Λ : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal lam
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    linarith
  have hDB_nn : (0 : ℝ) ≤ (D : ℝ) - (B : ℝ) := by
    have : (B : ℝ) ≤ (D : ℝ) := by exact_mod_cast hBD
    linarith
  have hc : 0 ≤ ((batchFraction B D)⁻¹ -
      pairBatchFraction B D * (batchFraction B D)⁻¹) * η ^ 2 := by
    rw [inv_batchFraction_sub_pair_eq hB hD]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg D) hDB_nn) (mul_pos hB_pos hDm1_pos).le)
      (sq_nonneg η)
  have hΛCΛ : (Λ * modeCouplingMatrix V * Λ).PosSemidef := by
    have h1 := (modeCouplingMatrix_posSemidef V).conjTranspose_mul_mul_same Λ
    have hΛ_herm : Λᴴ = Λ := (Matrix.isHermitian_diagonal lam).eq
    rwa [hΛ_herm] at h1
  rw [stochDiagMatrix_def]
  exact hΛCΛ.smul hc

/-- Explicit diagonal form of `detDiagMatrix` on a diagonal eigenvalue matrix
$\boldsymbol{\Lambda} = \mathrm{diag}(\lambda)$. -/
theorem detDiagMatrix_diagonal {D : ℕ} (η : ℝ) (B : ℕ) (lam : Fin D → ℝ) :
    detDiagMatrix η B (Matrix.diagonal lam) =
      Matrix.diagonal fun α ↦
        1 - 2 * η * lam α +
          pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * (lam α) ^ 2 := by
  rw [detDiagMatrix_def]
  have h1 : 1 - η • Matrix.diagonal lam = Matrix.diagonal fun α ↦ 1 - η * lam α := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have h2 : (Matrix.diagonal lam) ^ 2 = Matrix.diagonal fun α ↦ (lam α) ^ 2 := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    simp_rw [← sq]
  rw [h1, sq, Matrix.diagonal_mul_diagonal, h2]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    ring
  · simp [hij]

/-- Exact positive semidefiniteness characterization for `detDiagMatrix`:
$\mathbf{A} \succeq 0$ if and only if every diagonal entry is nonnegative. -/
theorem detDiagMatrix_posSemidef_iff {D : ℕ} (η : ℝ) (B : ℕ) (lam : Fin D → ℝ) :
    (detDiagMatrix η B (Matrix.diagonal lam)).PosSemidef ↔
      ∀ α : Fin D, 0 ≤ 1 - 2 * η * lam α +
        pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * (lam α) ^ 2 := by
  rw [detDiagMatrix_diagonal]
  constructor
  · intro h α
    have hq := h.dotProduct_mulVec_nonneg (Pi.single α (1 : ℝ))
    simpa using hq
  · intro h
    exact Matrix.PosSemidef.diagonal h

/-! ### Theorem 2.1 and full-batch minimum-eigenvalue formula -/

/-- Basis initialization identity at $t = 0$: taking $\mathbf{z}_0 = \mathbf{V}\mathbf{e}_\beta$
yields $\mathrm{diag}(\mathbf{S}_0) = \mathbf{e}_\beta$. -/
theorem rotatedSecondMoment_zero_diag_basis {D P B : ℕ} (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : Vᵀ * V = 1) (β : Fin D) :
    Matrix.diag (rotatedSecondMoment V
        (residualSecondMoment η B J Pseq (V *ᵥ Pi.single β (1 : ℝ)) 0 μ)) =
      Pi.single β (1 : ℝ) := by
  rw [residualSecondMoment_zero, rotatedSecondMoment_def]
  have hvecMul : (V *ᵥ Pi.single β (1 : ℝ)) ᵥ* V = Vᵀ *ᵥ (V *ᵥ Pi.single β (1 : ℝ)) := by
    simpa using Matrix.vecMul_transpose Vᵀ (V *ᵥ Pi.single β (1 : ℝ))
  have hS : Vᵀ * Matrix.vecMulVec (V *ᵥ Pi.single β (1 : ℝ))
      (V *ᵥ Pi.single β (1 : ℝ)) * V =
        Matrix.vecMulVec (Pi.single β (1 : ℝ)) (Pi.single β (1 : ℝ)) := by
    calc
      Vᵀ * Matrix.vecMulVec (V *ᵥ Pi.single β (1 : ℝ)) (V *ᵥ Pi.single β (1 : ℝ)) * V
          = Matrix.vecMulVec (Vᵀ *ᵥ (V *ᵥ Pi.single β (1 : ℝ)))
              (V *ᵥ Pi.single β (1 : ℝ)) * V := by
        rw [Matrix.mul_vecMulVec]
      _ = Matrix.vecMulVec (Pi.single β (1 : ℝ)) (V *ᵥ Pi.single β (1 : ℝ)) * V := by
        rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      _ = Matrix.vecMulVec (Pi.single β (1 : ℝ)) ((V *ᵥ Pi.single β (1 : ℝ)) ᵥ* V) := by
        rw [Matrix.vecMulVec_mul]
      _ = Matrix.vecMulVec (Pi.single β (1 : ℝ)) (Pi.single β (1 : ℝ)) := by
        rw [hvecMul, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  rw [hS]
  ext α
  by_cases hα : α = β
  · subst hα; simp [Matrix.vecMulVec_apply]
  · simp [Matrix.vecMulVec_apply, hα]

/-- Normalized diagonal basis vector at $t = 0$: for $\mathbf{z}_0 = \mathbf{V}\mathbf{e}_\beta$
and invertible $\boldsymbol{\Lambda} = \mathrm{diag}(\lambda)$,
$\tilde{\mathbf{p}}_0 = \lambda_\beta^{-1}\mathbf{e}_\beta$. -/
theorem normalizedDiagVec_rotatedSecondMoment_zero_basis {D P B : ℕ} (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : Vᵀ * V = 1) {lam : Fin D → ℝ}
    (hlam : ∀ α, lam α ≠ 0) (β : Fin D) :
    normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment V
        (residualSecondMoment η B J Pseq (V *ᵥ Pi.single β (1 : ℝ)) 0 μ))) =
      (lam β)⁻¹ • Pi.single β (1 : ℝ) := by
  rw [rotatedSecondMoment_zero_diag_basis η J Pseq μ hV β, normalizedDiagVec_apply,
    normalizedDiagVec_diagonal_nonzero lam hlam]
  ext α
  by_cases hα : α = β
  · subst hα; simp
  · simp [hα]

/-- Theorem 2.1 (`\label{thm:s_eos}`, `sgd_eos.tex:533-542, 1493-1548`, general PSD form):
when $\tilde{\mathbf{p}}_t$ satisfies Eq. (8) with PSD matrices $\mathbf{A}, \mathbf{B}$,
$\lim_{t\to\infty}\mathbb{E}[\mathbf{z}_t\mathbf{z}_t^\top] = \mathbf{0}$ for all $\mathbf{z}_0$
if and only if $\|\mathbf{A}\|_{\mathrm{op}} < 1$ and $\mathcal{K}(\mathbf{A}, \mathbf{B}) < 1$;
moreover $\mathcal{K}(\mathbf{A}, \mathbf{B}) \ge 0$ whenever
$\|\mathbf{A}\|_{\mathrm{op}} < 1$. -/
theorem theorem_s_eos_of_psd {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq)
    (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ) {V : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hV : Vᵀ * V = 1) (hlam : ∀ α, lam α ≠ 0) {A Bmat : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.PosSemidef) (hBmat : Bmat.PosSemidef)
    (hEq8 : ∀ z₀ : Fin D → ℝ, ∀ t : ℕ,
      normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment V
        (residualSecondMoment η B J Pseq z₀ t μ))) =
      (A + Bmat) ^ t *ᵥ normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag
        (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ 0 μ)))) :
    ((∀ z₀ : Fin D → ℝ,
        Tendsto (fun t ↦ residualSecondMoment η B J Pseq z₀ t μ) atTop (𝓝 0)) ↔
      ‖A‖ < 1 ∧ noiseKernelNorm A Bmat < 1) ∧
    (‖A‖ < 1 → 0 ≤ noiseKernelNorm A Bmat) := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hpinv : (Matrix.diagonal lam).pinv = Matrix.diagonal fun α ↦ (lam α)⁻¹ :=
    normalizedDiagVec_diagonal_nonzero lam hlam
  refine ⟨?_, fun hA1 ↦ noiseKernelNorm_nonneg hA hBmat hA1⟩
  rw [← psd_linear_system_tendsto_zero_iff hA hBmat]
  constructor
  · intro h_cov v
    have hbasis : ∀ β : Fin D,
        Tendsto (fun t ↦ (A + Bmat) ^ t *ᵥ ((lam β)⁻¹ • Pi.single β (1 : ℝ)))
          atTop (𝓝 0) := by
      intro β
      have hz := h_cov (V *ᵥ Pi.single β (1 : ℝ))
      have hdiag := (residualSecondMoment_tendsto_zero_iff_rotated_diag hP η J hV
        (V *ᵥ Pi.single β (1 : ℝ))).mp hz
      have hvec : Tendsto (fun t ↦ Matrix.diag (rotatedSecondMoment V
          (residualSecondMoment η B J Pseq (V *ᵥ Pi.single β (1 : ℝ)) t μ)))
          atTop (𝓝 0) := by
        rw [tendsto_pi_nhds]
        intro α
        simpa [Matrix.diag_apply] using hdiag α
      have hnorm : Tendsto (fun t ↦ normalizedDiagVec (Matrix.diagonal lam)
          (Matrix.diag (rotatedSecondMoment V
            (residualSecondMoment η B J Pseq (V *ᵥ Pi.single β (1 : ℝ)) t μ))))
          atTop (𝓝 0) := by
        rw [tendsto_pi_nhds]
        intro α
        have hα := (tendsto_pi_nhds.mp hvec) α
        have hmul : Tendsto (fun t ↦ (lam α)⁻¹ * (Matrix.diag (rotatedSecondMoment V
            (residualSecondMoment η B J Pseq (V *ᵥ Pi.single β (1 : ℝ)) t μ))) α)
            atTop (𝓝 0) := by
          simpa using hα.const_mul (lam α)⁻¹
        refine hmul.congr fun t ↦ ?_
        rw [normalizedDiagVec_apply, hpinv, Matrix.mulVec_diagonal]
      have hnorm_rw :
          (fun t ↦ normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment V
            (residualSecondMoment η B J Pseq (V *ᵥ Pi.single β (1 : ℝ)) t μ)))) =
          fun t ↦ (A + Bmat) ^ t *ᵥ ((lam β)⁻¹ • Pi.single β (1 : ℝ)) := by
        funext t
        rw [hEq8 (V *ᵥ Pi.single β (1 : ℝ)) t,
          normalizedDiagVec_rotatedSecondMoment_zero_basis η J Pseq μ hV hlam β]
      rwa [hnorm_rw] at hnorm
    have hv_decomp : v = ∑ β : Fin D, (v β * lam β) • ((lam β)⁻¹ • Pi.single β (1 : ℝ)) := by
      ext α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single α]
      · simp [mul_assoc, mul_inv_cancel₀ (hlam α)]
      · intro β _ hβα; simp [hβα.symm]
      · intro hα; exact absurd (Finset.mem_univ α) hα
    have hlin : ∀ t : ℕ, (A + Bmat) ^ t *ᵥ v =
        ∑ β : Fin D, (v β * lam β) •
          ((A + Bmat) ^ t *ᵥ ((lam β)⁻¹ • Pi.single β (1 : ℝ))) := fun t ↦ by
      conv_lhs => rw [hv_decomp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Matrix.mulVec_smul]
    simp_rw [hlin]
    rw [show (0 : Fin D → ℝ) = ∑ _β : Fin D, (0 : Fin D → ℝ) by simp]
    refine tendsto_finsetSum _ fun β _ ↦ ?_
    simpa using (hbasis β).const_smul (v β * lam β)
  · intro hsys z₀
    rw [residualSecondMoment_tendsto_zero_iff_rotated_diag hP η J hV z₀]
    intro α
    have hnorm : Tendsto (fun t ↦ normalizedDiagVec (Matrix.diagonal lam)
        (Matrix.diag (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ t μ))))
        atTop (𝓝 0) := by
      have hEq_fun :
          (fun t ↦ normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment V
            (residualSecondMoment η B J Pseq z₀ t μ)))) =
          fun t ↦ (A + Bmat) ^ t *ᵥ normalizedDiagVec (Matrix.diagonal lam)
            (Matrix.diag (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ 0 μ))) :=
        funext (hEq8 z₀)
      rw [hEq_fun]
      exact hsys _
    have hα : Tendsto (fun t ↦ lam α * normalizedDiagVec (Matrix.diagonal lam)
        (Matrix.diag (rotatedSecondMoment V
          (residualSecondMoment η B J Pseq z₀ t μ))) α) atTop (𝓝 0) := by
      simpa using ((tendsto_pi_nhds.mp hnorm) α).const_mul (lam α)
    refine hα.congr fun t ↦ ?_
    rw [normalizedDiagVec_apply, hpinv, Matrix.mulVec_diagonal, ← mul_assoc,
      mul_inv_cancel₀ (hlam α), one_mul, Matrix.diag_apply]

/-- Theorem 2.1 specialized unconditionally to the with-replacement
decomposition `(detDiagMatrixWR, stochDiagMatrixWR)` whenever $1 \le B$ and $\boldsymbol{\Lambda}$
is nonsingular. -/
theorem theorem_s_eos_WR {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq)
    (hB : 1 ≤ B) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {V : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ} (hV : Vᵀ * V = 1)
    (hlam : ∀ α, lam α ≠ 0)
    (hEq8 : ∀ z₀ : Fin D → ℝ, ∀ t : ℕ,
      normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment V
        (residualSecondMoment η B J Pseq z₀ t μ))) =
      (detDiagMatrixWR η (Matrix.diagonal lam) +
        stochDiagMatrixWR η B (Matrix.diagonal lam) (modeCouplingMatrix V)) ^ t *ᵥ
        normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag
          (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ 0 μ)))) :
    ((∀ z₀ : Fin D → ℝ,
        Tendsto (fun t ↦ residualSecondMoment η B J Pseq z₀ t μ) atTop (𝓝 0)) ↔
      ‖detDiagMatrixWR η (Matrix.diagonal lam)‖ < 1 ∧
        noiseKernelNorm (detDiagMatrixWR η (Matrix.diagonal lam))
          (stochDiagMatrixWR η B (Matrix.diagonal lam) (modeCouplingMatrix V)) < 1) ∧
    (‖detDiagMatrixWR η (Matrix.diagonal lam)‖ < 1 →
      0 ≤ noiseKernelNorm (detDiagMatrixWR η (Matrix.diagonal lam))
        (stochDiagMatrixWR η B (Matrix.diagonal lam) (modeCouplingMatrix V))) :=
  theorem_s_eos_of_psd hP η J hV hlam
    (detDiagMatrixWR_posSemidef η (Matrix.diagonal_transpose lam))
    (stochDiagMatrixWR_posSemidef hB (isUniformMinibatchSeq_le_dim hP) η lam V) hEq8

/-- Theorem 2.1 specialized to the without-replacement decomposition
`(detDiagMatrix, stochDiagMatrix)` when $1 \le B$, $2 \le D$, $\boldsymbol{\Lambda}$ is
nonsingular, and the diagonal entries of $\mathbf{A}$ are nonnegative. -/
theorem theorem_s_eos_withoutReplacement {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (hD : 2 ≤ D) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {V : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hV : Vᵀ * V = 1) (hlam : ∀ α, lam α ≠ 0)
    (hA_nn : ∀ α : Fin D, 0 ≤ 1 - 2 * η * lam α +
      pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * (lam α) ^ 2)
    (hEq8 : ∀ z₀ : Fin D → ℝ, ∀ t : ℕ,
      normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment V
        (residualSecondMoment η B J Pseq z₀ t μ))) =
      (detDiagMatrix η B (Matrix.diagonal lam) +
        stochDiagMatrix η B (Matrix.diagonal lam) (modeCouplingMatrix V)) ^ t *ᵥ
        normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag
          (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ 0 μ)))) :
    ((∀ z₀ : Fin D → ℝ,
        Tendsto (fun t ↦ residualSecondMoment η B J Pseq z₀ t μ) atTop (𝓝 0)) ↔
      ‖detDiagMatrix η B (Matrix.diagonal lam)‖ < 1 ∧
        noiseKernelNorm (detDiagMatrix η B (Matrix.diagonal lam))
          (stochDiagMatrix η B (Matrix.diagonal lam) (modeCouplingMatrix V)) < 1) ∧
    (‖detDiagMatrix η B (Matrix.diagonal lam)‖ < 1 →
      0 ≤ noiseKernelNorm (detDiagMatrix η B (Matrix.diagonal lam))
        (stochDiagMatrix η B (Matrix.diagonal lam) (modeCouplingMatrix V))) :=
  theorem_s_eos_of_psd hP η J hV hlam
    ((detDiagMatrix_posSemidef_iff η B lam).mpr hA_nn)
    (stochDiagMatrix_posSemidef hB (isUniformMinibatchSeq_le_dim hP) hD η lam V) hEq8

/-- Theorem 2.1 derived directly from an eigen-decomposition
$\hat{\boldsymbol{\Theta}} = \mathbf{V}\mathrm{diag}(\lambda)\mathbf{V}^\top$ when off-diagonal
modes decouple along the diagonal of `eigenCovTensor` (`hOff`), proving Eq. (8) inductively via
`rotated_covDynamicsOp_eq_eigenCovTensor`. -/
theorem theorem_s_eos_of_decoupled_eigenbasis {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (hD : 2 ≤ D) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {V : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hΘ : empiricalNTK J = V * Matrix.diagonal lam * Vᵀ) (hV : Vᵀ * V = 1)
    (hlam : ∀ α, lam α ≠ 0)
    (hA_nn : ∀ α : Fin D, 0 ≤ 1 - 2 * η * lam α +
      pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * (lam α) ^ 2)
    (hOff : ∀ μIdx β γ : Fin D, β ≠ γ → eigenCovTensor η B V lam μIdx μIdx β γ = 0) :
    ((∀ z₀ : Fin D → ℝ,
        Tendsto (fun t ↦ residualSecondMoment η B J Pseq z₀ t μ) atTop (𝓝 0)) ↔
      ‖detDiagMatrix η B (Matrix.diagonal lam)‖ < 1 ∧
        noiseKernelNorm (detDiagMatrix η B (Matrix.diagonal lam))
          (stochDiagMatrix η B (Matrix.diagonal lam) (modeCouplingMatrix V)) < 1) ∧
    (‖detDiagMatrix η B (Matrix.diagonal lam)‖ < 1 →
      0 ≤ noiseKernelNorm (detDiagMatrix η B (Matrix.diagonal lam))
        (stochDiagMatrix η B (Matrix.diagonal lam) (modeCouplingMatrix V))) := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hdiag_step : ∀ z₀ : Fin D → ℝ, ∀ t : ℕ,
      Matrix.diag (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ t μ)) =
        (diagCovOperator η B V (Matrix.diagonal lam)) ^ t *ᵥ
          Matrix.diag (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ 0 μ)) := by
    intro z₀ t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      ext μIdx
      rw [Matrix.diag_apply, residualSecondMoment_succ hP hB hD η J z₀ t,
        rotated_covDynamicsOp_eq_eigenCovTensor η B hΘ hV μIdx μIdx,
        diagCovOperator_diagonal_mulVec]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_eq_single β]
      · simp [Matrix.diag_apply]
      · intro γ _ hγβ
        rw [hOff μIdx β γ hγβ.symm, zero_mul]
      · intro hβ; exact absurd (Finset.mem_univ β) hβ
  have hEq8 : ∀ z₀ : Fin D → ℝ, ∀ t : ℕ,
      normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment V
        (residualSecondMoment η B J Pseq z₀ t μ))) =
      (detDiagMatrix η B (Matrix.diagonal lam) +
        stochDiagMatrix η B (Matrix.diagonal lam) (modeCouplingMatrix V)) ^ t *ᵥ
        normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag
          (rotatedSecondMoment V (residualSecondMoment η B J Pseq z₀ 0 μ))) := fun z₀ t ↦ by
    rw [hdiag_step z₀ t]
    exact normalizedDiagVec_diagCovOperator_iterate η B V rfl hlam _ t
  exact theorem_s_eos_withoutReplacement hP hB hD η J hV hlam hA_nn hEq8

/-- At full batch ($B = D \ge 2$), `detDiagMatrix` is diagonal with entries
$(1 - \eta\lambda_\alpha)^2$. -/
theorem detDiagMatrix_fullBatch_diagonal {D : ℕ} (hD : 2 ≤ D) (η : ℝ) (lam : Fin D → ℝ) :
    detDiagMatrix η D (Matrix.diagonal lam) =
      Matrix.diagonal fun α ↦ (1 - η * lam α) ^ 2 := by
  rw [detDiagMatrix_diagonal, pairBatchFraction_self hD, batchFraction_self (by omega)]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; ring
  · simp [hij]

/-- Full-batch spectral formula (`sgd_eos.tex:546-548`): at $B = D \ge 2$,
$\max\lambda[\mathbf{A} + \mathbf{B}] = \max_\alpha (1 - \eta\lambda_\alpha)^2$, which equals
$(1 - \eta\lambda_{\min})^2$ whenever $0 < \lambda_\alpha$ and
$0 \le \eta\lambda_\alpha \le 1$. -/
theorem detDiagMatrix_fullBatch_min_eig {D : ℕ} (hD : 2 ≤ D) {η : ℝ} (hη : 0 ≤ η)
    {lam : Fin D → ℝ} (hlam : ∀ α : Fin D, 0 < lam α ∧ η * lam α ≤ 1)
    (C : Matrix (Fin D) (Fin D) ℝ) :
    have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
    detDiagMatrix η D (Matrix.diagonal lam) = Matrix.diagonal (fun α ↦ (1 - η * lam α) ^ 2) ∧
      maxEigenvalue (detDiagMatrix η D (Matrix.diagonal lam)) =
        Finset.univ.sup' Finset.univ_nonempty (fun α ↦ (1 - η * lam α) ^ 2) ∧
      maxEigenvalue (detDiagMatrix η D (Matrix.diagonal lam) +
        stochDiagMatrix η D (Matrix.diagonal lam) C) =
        (1 - η * Finset.univ.inf' Finset.univ_nonempty lam) ^ 2 := by
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hdiag := detDiagMatrix_fullBatch_diagonal hD η lam
  have hmax : maxEigenvalue (detDiagMatrix η D (Matrix.diagonal lam)) =
      Finset.univ.sup' Finset.univ_nonempty (fun α ↦ (1 - η * lam α) ^ 2) := by
    rw [hdiag, maxEigenvalue_diagonal]
  refine ⟨hdiag, hmax, ?_⟩
  rw [stochDiagMatrix_fullBatch hD, add_zero, hmax]
  obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
  rw [hα₀]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun α _ ↦ ?_
    have hle : lam α₀ ≤ lam α := by
      rw [← hα₀]
      exact Finset.inf'_le lam (Finset.mem_univ α)
    have h1 : 0 ≤ 1 - η * lam α := sub_nonneg.mpr (hlam α).2
    have h2 : 1 - η * lam α ≤ 1 - η * lam α₀ := by nlinarith
    exact sq_le_sq' (by linarith) h2
  · exact Finset.le_sup' (fun α ↦ (1 - η * lam α) ^ 2) (Finset.mem_univ α₀)

/-! ### Section 2.4 & Appendix A.4: Isotropic NTK trace, S-EOS witnesses, and $2 \times 2$
Hadamard counterexample -/

/-- Exact trace evolution under `covDynamicsOp` for an isotropic scalar NTK
$\boldsymbol{\Theta} = c\mathbf{I}$. -/
theorem trace_covDynamicsOp_smul_one {D : ℕ} (η : ℝ) (B : ℕ) (c : ℝ)
    (covMat : Matrix (Fin D) (Fin D) ℝ) :
    (covDynamicsOp η B (c • (1 : Matrix (Fin D) (Fin D) ℝ)) covMat).trace =
      (1 - 2 * η * c + (batchFraction B D)⁻¹ * η ^ 2 * c ^ 2) * covMat.trace := by
  have hdiag_tr : (diagPart covMat).trace = covMat.trace := by
    change ∑ i : Fin D, diagPart covMat i i = ∑ i : Fin D, covMat i i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diagPart_apply_same]
  have hsmul1 : (c • (1 : Matrix (Fin D) (Fin D) ℝ)) * covMat = c • covMat := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hsmul2 : covMat * (c • (1 : Matrix (Fin D) (Fin D) ℝ)) = c • covMat := by
    rw [Matrix.mul_smul, Matrix.mul_one]
  have hsmul3 : (c • (1 : Matrix (Fin D) (Fin D) ℝ)) * covMat *
      (c • (1 : Matrix (Fin D) (Fin D) ℝ)) = (c ^ 2) • covMat := by
    rw [hsmul1, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  have hsmul4 : (c • (1 : Matrix (Fin D) (Fin D) ℝ)) * diagPart covMat *
      (c • (1 : Matrix (Fin D) (Fin D) ℝ)) = (c ^ 2) • diagPart covMat := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  rw [covDynamicsOp_def, hsmul3, hsmul4, hsmul1, hsmul2]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hdiag_tr]
  ring

/-- Exact trace evolution of `residualSecondMoment` for an isotropic Jacobian
$\mathbf{J} = \sqrt{Dc}\,\mathbf{I}$ ($c \ge 0$, $1 \le B$, $2 \le D$). -/
theorem trace_residualSecondMoment_smul_one {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (hD : 2 ≤ D) (η : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (z₀ : Fin D → ℝ) (t : ℕ) :
    let J : Matrix (Fin D) (Fin D) ℝ := Real.sqrt ((D : ℝ) * c) • 1
    empiricalNTK J = c • (1 : Matrix (Fin D) (Fin D) ℝ) ∧
      (residualSecondMoment η B J Pseq z₀ t μ).trace =
        (1 - 2 * η * c + (batchFraction B D)⁻¹ * η ^ 2 * c ^ 2) ^ t * (z₀ ⬝ᵥ z₀) := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  intro J
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hΘ : empiricalNTK J = c • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    rw [empiricalNTK_def]
    have hJJt : J * Jᵀ = ((D : ℝ) * c) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
      dsimp only [J]
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Real.mul_self_sqrt (mul_nonneg hD_pos.le hc)]
    rw [hJJt, smul_smul, one_div, inv_mul_cancel_left₀ hD_pos.ne']
  refine ⟨hΘ, ?_⟩
  induction t with
  | zero =>
    rw [residualSecondMoment_zero, pow_zero, one_mul, Matrix.trace_vecMulVec]
  | succ t ih =>
    rw [residualSecondMoment_succ hP hB hD η J z₀ t, hΘ, trace_covDynamicsOp_smul_one, ih,
      pow_succ']
    ring

/-- Concrete divergent S-EOS witness ($D = P = 2, B = 1, \eta = 1$,
$\mathbf{J} = \sqrt{3}\mathbf{I}$):
deterministic EOS holds ($\eta\max\lambda[\hat{\boldsymbol{\Theta}}] = 3/2 < 2$, so
$\mathbb{E}[\mathbf{z}_t] \to \mathbf{0}$), yet the second-moment trace diverges exponentially as
$(5/2)^t \|\mathbf{z}_0\|_2^2 \to \infty$ for every $\mathbf{z}_0 \ne \mathbf{0}$. -/
theorem exists_stochasticEOS_divergent_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 3 • 1
    let μ := uniformMinibatchMeasure 2 1
    let Pseq := uniformMinibatchPseq 2 1
    IsUniformMinibatchSeq 1 μ Pseq ∧
      (empiricalNTK J).PosDef ∧
      1 * maxEigenvalue (empiricalNTK J) < 2 ∧
      (∀ z₀ : Fin 2 → ℝ,
        Tendsto (fun t i ↦ ∫ ω, linearSgdResidualSeq 1 1 J Pseq z₀ t ω i ∂μ)
          atTop (𝓝 0)) ∧
      (∀ z₀ : Fin 2 → ℝ, ∀ t : ℕ,
        (residualSecondMoment 1 1 J Pseq z₀ t μ).trace = (5 / 2 : ℝ) ^ t * (z₀ ⬝ᵥ z₀)) ∧
      (∀ z₀ : Fin 2 → ℝ, z₀ ≠ 0 →
        ¬ Tendsto (fun t ↦ residualSecondMoment 1 1 J Pseq z₀ t μ) atTop (𝓝 0)) := by
  intro J μ Pseq
  have hP : IsUniformMinibatchSeq 1 μ Pseq :=
    uniformMinibatchPseq_isUniformMinibatchSeq (by omega)
  have hiso := fun z₀ t ↦ trace_residualSecondMoment_smul_one hP (by omega) (by omega) 1
    (c := 3 / 2) (by norm_num) z₀ t
  have hJ_eq : Real.sqrt ((2 : ℕ) * (3 / 2 : ℝ)) = Real.sqrt 3 := by norm_num
  have hΘ : empiricalNTK J = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := (hiso 0 0).1
    rwa [hJ_eq] at h
  have hΘ_diag : empiricalNTK J = Matrix.diagonal fun _ : Fin 2 ↦ (3 / 2 : ℝ) := by
    rw [hΘ]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hΘ_pd : (empiricalNTK J).PosDef := by
    rw [hΘ_diag]
    exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hmax : 1 * maxEigenvalue (empiricalNTK J) < 2 := by
    rw [hΘ_diag, maxEigenvalue_diagonal]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (3 / 2 : ℝ)) = 3 / 2 := by
      simp
    rw [hsup]
    norm_num
  have hmean : ∀ z₀ : Fin 2 → ℝ,
      Tendsto (fun t i ↦ ∫ ω, linearSgdResidualSeq 1 1 J Pseq z₀ t ω i ∂μ)
        atTop (𝓝 0) :=
    (linearSgdResidualSeq_expectation_tendsto_zero_iff hP (by omega) one_pos hΘ_pd).mpr hmax
  have htr : ∀ z₀ : Fin 2 → ℝ, ∀ t : ℕ,
      (residualSecondMoment 1 1 J Pseq z₀ t μ).trace = (5 / 2 : ℝ) ^ t * (z₀ ⬝ᵥ z₀) := by
    intro z₀ t
    have h := (hiso z₀ t).2
    rw [hJ_eq] at h
    have hcoef : 1 - 2 * 1 * (3 / 2 : ℝ) + (batchFraction 1 2)⁻¹ * 1 ^ 2 * (3 / 2) ^ 2 =
        5 / 2 := by
      rw [batchFraction_def]; norm_num
    rwa [hcoef] at h
  refine ⟨hP, hΘ_pd, hmax, hmean, htr, ?_⟩
  intro z₀ hz₀ htend
  have hdot_pos : 0 < z₀ ⬝ᵥ z₀ := by
    have hpd := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).dotProduct_mulVec_pos hz₀
    simpa using hpd
  have htr_tend : Tendsto (fun t ↦ (residualSecondMoment 1 1 J Pseq z₀ t μ).trace)
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun t ↦ ∑ i : Fin 2, residualSecondMoment 1 1 J Pseq z₀ t μ i i)
        atTop (𝓝 (∑ _i : Fin 2, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htend) i)) i
    have htr_eq : (fun t ↦ (residualSecondMoment 1 1 J Pseq z₀ t μ).trace) =
        fun t ↦ ∑ i : Fin 2, residualSecondMoment 1 1 J Pseq z₀ t μ i i := rfl
    simpa [htr_eq] using hsum
  have hge : ∀ t : ℕ, z₀ ⬝ᵥ z₀ ≤ (residualSecondMoment 1 1 J Pseq z₀ t μ).trace := by
    intro t
    rw [htr z₀ t]
    have hpow : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    nlinarith
  have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds htr_tend (Eventually.of_forall hge)
  linarith

/-- Normalized $2 \times 2$ Hadamard orthogonal matrix
$\mathbf{H}_2 = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 2; 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

theorem hadamard2_def :
    hadamard2 = !![1 / Real.sqrt 2, 1 / Real.sqrt 2; 1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by
  rfl

private lemma hadamard2_sq_entry (i j : Fin 2) : (hadamard2 i j) ^ 2 = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [hadamard2_def]

private lemma hadamard2_transpose : hadamard2ᵀ = hadamard2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard2_def]

private lemma hadamard2_orthogonal : hadamard2ᵀ * hadamard2 = 1 := by
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hadamard2_def, Fin.sum_univ_two, hinv] <;> norm_num

private lemma modeCouplingMatrix_hadamard2 :
    modeCouplingMatrix hadamard2 = (1 / 2 : ℝ) • Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  ext i j
  simp only [modeCouplingMatrix_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    Fin.sum_univ_two, hadamard2_sq_entry]
  norm_num

/-- Critical S-EOS witness ($D = P = 2, B = 1, \eta = 1, \mathbf{J} = \sqrt{2}\mathbf{I}$):
$\eta\max\lambda[\hat{\boldsymbol{\Theta}}] = 1 < 2$, $\mathcal{K}_{\mathrm{wr}} = 1$, and
$\mathrm{tr}(\boldsymbol{\Sigma}_t) = \|\mathbf{z}_0\|_2^2$ stays constant for all $t$. -/
theorem exists_stochasticEOS_critical_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • 1
    let μ := uniformMinibatchMeasure 2 1
    let Pseq := uniformMinibatchPseq 2 1
    1 * maxEigenvalue (empiricalNTK J) = 1 ∧
      1 * maxEigenvalue (empiricalNTK J) < 2 ∧
      noiseKernelNorm (detDiagMatrixWR 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (stochDiagMatrixWR 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (modeCouplingMatrix hadamard2)) = 1 ∧
      (∀ z₀ : Fin 2 → ℝ, ∀ t : ℕ,
        (residualSecondMoment 1 1 J Pseq z₀ t μ).trace = z₀ ⬝ᵥ z₀) := by
  intro J μ Pseq
  have hP : IsUniformMinibatchSeq 1 μ Pseq :=
    uniformMinibatchPseq_isUniformMinibatchSeq (by omega)
  have hiso := fun z₀ t ↦ trace_residualSecondMoment_smul_one hP (by omega) (by omega) 1
    (c := 1) zero_le_one z₀ t
  have hJ_eq : Real.sqrt ((2 : ℕ) * (1 : ℝ)) = Real.sqrt 2 := by norm_num
  have hΘ : empiricalNTK J = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := (hiso 0 0).1
    rwa [hJ_eq, one_smul] at h
  have hmax : 1 * maxEigenvalue (empiricalNTK J) = 1 := by
    rw [hΘ, show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij], maxEigenvalue_diagonal]
    simp
  have hK : noiseKernelNorm (detDiagMatrixWR 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (stochDiagMatrixWR 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (modeCouplingMatrix hadamard2)) = 1 := by
    have h1_diag :
        (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h1_diag, modeCouplingMatrix_hadamard2,
      show (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) by norm_num]
    rw [noiseKernelNorm_isotropic_WR (B := 1) (D := 2) (by omega) (by omega) one_pos
      (fun _ ↦ ⟨one_pos, by norm_num⟩)]
    rw [batchFraction_def, noiseKernelNormHD_apply]
    norm_num [Fin.sum_univ_two]
  refine ⟨hmax, by linarith, hK, fun z₀ t ↦ ?_⟩
  have h := (hiso z₀ t).2
  rw [hJ_eq] at h
  have hcoef : 1 - 2 * 1 * (1 : ℝ) + (batchFraction 1 2)⁻¹ * 1 ^ 2 * 1 ^ 2 = 1 := by
    rw [batchFraction_def]; norm_num
  rwa [hcoef, one_pow, one_mul] at h

private lemma exists_unit_weights_maxEigenvalue_orthogonal_diag {D : ℕ} (hD : 1 ≤ D)
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : Vᵀ * V = 1) (lam : Fin D → ℝ) :
    ∃ w : Fin D → ℝ, (∑ α : Fin D, (w α) ^ 2 = 1) ∧
      maxEigenvalue (V * Matrix.diagonal lam * Vᵀ) = ∑ α : Fin D, lam α * (w α) ^ 2 := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hVVt : V * Vᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin D))).mp hV
  let Θ : Matrix (Fin D) (Fin D) ℝ := V * Matrix.diagonal lam * Vᵀ
  have hΘ_herm : Θ.IsHermitian := by
    have hT : Θᵀ = Θ := by
      simp only [Θ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    exact hT
  obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_maxEigenvalue hΘ_herm
  let w : Fin D → ℝ := Vᵀ *ᵥ v
  have hw_vecMul : w = v ᵥ* V := by
    dsimp only [w]
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have hww : w ⬝ᵥ w = 1 := by
    calc
      w ⬝ᵥ w = (v ᵥ* V) ⬝ᵥ w := by conv_lhs => arg 1; rw [hw_vecMul]
      _ = v ⬝ᵥ (V *ᵥ w) := (Matrix.dotProduct_mulVec v V w).symm
      _ = v ⬝ᵥ ((V * Vᵀ) *ᵥ v) := by simp only [w, Matrix.mulVec_mulVec]
      _ = 1 := by rw [hVVt, Matrix.one_mulVec, hv1]
  refine ⟨w, by simpa [dotProduct, sq] using hww, ?_⟩
  calc
    maxEigenvalue Θ = v ⬝ᵥ (Θ *ᵥ v) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    _ = v ⬝ᵥ (V *ᵥ (Matrix.diagonal lam *ᵥ w)) := by
      simp only [Θ, w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (v ᵥ* V) ⬝ᵥ (Matrix.diagonal lam *ᵥ w) :=
      Matrix.dotProduct_mulVec v V (Matrix.diagonal lam *ᵥ w)
    _ = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by rw [← hw_vecMul]
    _ = ∑ α : Fin D, lam α * (w α) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- S-EOS non-vacuity corollary (`sgd_eos.tex:573-575`, with finite-batch factor $1 - \beta$
restored): if a subset $S$ of positive eigenvalues below $2/\eta$ satisfies
$(1 - \beta)\frac{\eta}{B}\sum_{\alpha\in S}\frac{\lambda_\alpha}{2 - \eta\lambda_\alpha} \ge 1$,
then deterministic EOS holds while $\mathcal{K}(\mathbf{A}_{\mathrm{wr}},
\mathbf{B}_{\mathrm{wr}}) \ge 1$. -/
theorem stochasticEOS_nonvacuous_WR {D B : ℕ} (hB : 1 ≤ B) (hBD : B ≤ D) {η : ℝ} (hη : 0 < η)
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : Vᵀ * V = 1) {lam : Fin D → ℝ}
    (hlam : ∀ α : Fin D, 0 < lam α ∧ η * lam α < 2)
    (hS : ∃ S : Finset (Fin D), 1 ≤ (1 - batchFraction B D) * (η / (B : ℝ)) *
      ∑ α ∈ S, lam α / (2 - η * lam α)) :
    η * maxEigenvalue (V * Matrix.diagonal lam * Vᵀ) < 2 ∧
      1 ≤ noiseKernelNorm (detDiagMatrixWR η (Matrix.diagonal lam))
        (stochDiagMatrixWR η B (Matrix.diagonal lam) (modeCouplingMatrix V)) := by
  obtain ⟨w, hsum_w, hray⟩ :=
    exists_unit_weights_maxEigenvalue_orthogonal_diag (le_trans hB hBD) hV lam
  have hEOS : η * maxEigenvalue (V * Matrix.diagonal lam * Vᵀ) < 2 := by
    have hlt_sum : ∑ α : Fin D, (η * lam α) * (w α) ^ 2 < ∑ α : Fin D, (2 : ℝ) * (w α) ^ 2 := by
      refine Finset.sum_lt_sum
        (fun α _ ↦ mul_le_mul_of_nonneg_right (hlam α).2.le (sq_nonneg _)) ?_
      have hw_ne : w ≠ 0 := by
        intro h0
        simp [h0] at hsum_w
      obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hw_ne
      exact ⟨α₀, Finset.mem_univ α₀, mul_lt_mul_of_pos_right (hlam α₀).2 (sq_pos_of_ne_zero hα₀)⟩
    calc
      η * maxEigenvalue (V * Matrix.diagonal lam * Vᵀ)
          = ∑ α : Fin D, (η * lam α) * (w α) ^ 2 := by
        rw [hray, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      _ < ∑ α : Fin D, (2 : ℝ) * (w α) ^ 2 := hlt_sum
      _ = 2 := by rw [← Finset.mul_sum, hsum_w, mul_one]
  refine ⟨hEOS, ?_⟩
  obtain ⟨S, hS_ge⟩ := hS
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (le_trans hB hBD)
  have hβ_nn : 0 ≤ 1 - batchFraction B D := by
    rw [sub_nonneg, batchFraction_def, div_le_one hD_pos]
    exact_mod_cast hBD
  have hηB_nn : 0 ≤ η / (B : ℝ) := div_nonneg hη.le (Nat.cast_nonneg B)
  have hS_le : ∑ α ∈ S, lam α / (2 - η * lam α) ≤
      ∑ α : Fin D, lam α / (2 - η * lam α) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun α _ _ ↦
      div_nonneg (hlam α).1.le (sub_pos.mpr (hlam α).2).le
  have hHD_ge : 1 ≤ (1 - batchFraction B D) * noiseKernelNormHD η B lam := by
    rw [noiseKernelNormHD_apply]
    calc
      1 ≤ (1 - batchFraction B D) * (η / (B : ℝ)) * ∑ α ∈ S, lam α / (2 - η * lam α) := hS_ge
      _ ≤ (1 - batchFraction B D) * (η / (B : ℝ)) *
            ∑ α : Fin D, lam α / (2 - η * lam α) :=
        mul_le_mul_of_nonneg_left hS_le (mul_nonneg hβ_nn hηB_nn)
      _ = (1 - batchFraction B D) * ((η / (B : ℝ)) * ∑ α : Fin D, lam α / (2 - η * lam α)) := by
        ring
  exact hHD_ge.trans (one_sub_beta_mul_noiseKernelNormHD_le_noiseKernelNorm_WR hB hBD hη hV hlam)

/-- Exact-decoupling $2 \times 2$ Hadamard counterexample (`README.md`, `## Formalization Notes`
item 1): with $D = P = 2$, $B = 1$, $\eta = 1$, $\boldsymbol{\Lambda} = \mathrm{diag}(11/10, 1/2)$,
and $\mathbf{J} = \mathbf{H}_2 \mathrm{diag}(\sqrt{11/5}, 1)$, Eq. (8) holds **exactly** for all
$\mathbf{z}_0, t$, and $\mathbb{E}[\mathbf{z}_t\mathbf{z}_t^\top] \to \mathbf{0}$ for all
$\mathbf{z}_0$, yet $\mathbf{A} = \mathrm{detDiagMatrix}$ is not PSD and
$\|\mathbf{A}\|_{\mathrm{op}} \ge 6/5 > 1$. -/
theorem hadamard2_exact_decoupling_counterexample :
    let lam : Fin 2 → ℝ := ![11 / 10, 1 / 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := hadamard2 * Matrix.diagonal ![Real.sqrt (11 / 5), 1]
    let μ := uniformMinibatchMeasure 2 1
    let Pseq := uniformMinibatchPseq 2 1
    let A := detDiagMatrix 1 1 (Matrix.diagonal lam)
    let Bmat := stochDiagMatrix 1 1 (Matrix.diagonal lam) (modeCouplingMatrix hadamard2)
    IsUniformMinibatchSeq 1 μ Pseq ∧
      hadamard2ᵀ * hadamard2 = 1 ∧
      empiricalNTK J = hadamard2 * Matrix.diagonal lam * hadamard2ᵀ ∧
      (empiricalNTK J).PosDef ∧
      1 * maxEigenvalue (empiricalNTK J) < 2 ∧
      (∀ z₀ : Fin 2 → ℝ, ∀ t : ℕ,
        normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment hadamard2
          (residualSecondMoment 1 1 J Pseq z₀ t μ))) =
        (A + Bmat) ^ t *ᵥ normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag
          (rotatedSecondMoment hadamard2 (residualSecondMoment 1 1 J Pseq z₀ 0 μ)))) ∧
      (∀ z₀ : Fin 2 → ℝ,
        Tendsto (fun t ↦ residualSecondMoment 1 1 J Pseq z₀ t μ) atTop (𝓝 0)) ∧
      ¬ A.PosSemidef ∧
      (6 : ℝ) / 5 ≤ ‖A‖ ∧
      ¬ (‖A‖ < 1) := by
  intro lam J μ Pseq A Bmat
  have hP : IsUniformMinibatchSeq 1 μ Pseq :=
    uniformMinibatchPseq_isUniformMinibatchSeq (by omega)
  have hV : hadamard2ᵀ * hadamard2 = 1 := hadamard2_orthogonal
  have hVVt : hadamard2 * hadamard2ᵀ = 1 := by
    calc
      hadamard2 * hadamard2ᵀ = hadamard2ᵀ * hadamard2 := by rw [hadamard2_transpose]
      _ = 1 := hV
  have hD_diag : Matrix.diagonal ![Real.sqrt (11 / 5), 1] *
      (Matrix.diagonal ![Real.sqrt (11 / 5), 1])ᵀ = Matrix.diagonal ![11 / 5, 1] := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp only [Matrix.diagonal_apply_eq]
        exact Real.mul_self_sqrt (by norm_num)
      · simp
    · simp [hij]
  have hΘ_eq : empiricalNTK J = hadamard2 * Matrix.diagonal lam * hadamard2ᵀ := by
    rw [empiricalNTK_def]
    have hJJt : J * Jᵀ = hadamard2 * Matrix.diagonal ![11 / 5, 1] * hadamard2ᵀ := by
      dsimp only [J]
      calc
        hadamard2 * Matrix.diagonal ![Real.sqrt (11 / 5), 1] *
            (hadamard2 * Matrix.diagonal ![Real.sqrt (11 / 5), 1])ᵀ
            = hadamard2 * (Matrix.diagonal ![Real.sqrt (11 / 5), 1] *
                (Matrix.diagonal ![Real.sqrt (11 / 5), 1])ᵀ) * hadamard2ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = hadamard2 * Matrix.diagonal ![11 / 5, 1] * hadamard2ᵀ := by rw [hD_diag]
    rw [hJJt, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [lam]
      norm_num
    · simp [hij]
  have hlam_pos : ∀ α : Fin 2, 0 < lam α := fun α ↦ by
    fin_cases α <;> norm_num [lam]
  have hlam_ne : ∀ α : Fin 2, lam α ≠ 0 := fun α ↦ (hlam_pos α).ne'
  have hΛ_pd : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam_pos
  have hΘ_pd : (empiricalNTK J).PosDef := by
    have hΘ_symm : (empiricalNTK J).IsHermitian := by
      have hT : (empiricalNTK J)ᵀ = empiricalNTK J := by
        rw [hΘ_eq]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      exact hT
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hΘ_symm fun v hv ↦ ?_
    let w : Fin 2 → ℝ := hadamard2ᵀ *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv
      calc
        v = (hadamard2 * hadamard2ᵀ) *ᵥ v := by rw [hVVt, Matrix.one_mulVec]
        _ = hadamard2 *ᵥ w := (Matrix.mulVec_mulVec v hadamard2 hadamard2ᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hw_vecMul : w = v ᵥ* hadamard2 := by
      dsimp only [w]
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    have hquad : v ⬝ᵥ (empiricalNTK J *ᵥ v) = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by
      calc
        v ⬝ᵥ (empiricalNTK J *ᵥ v)
            = v ⬝ᵥ (hadamard2 *ᵥ (Matrix.diagonal lam *ᵥ w)) := by
          simp only [hΘ_eq, w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (v ᵥ* hadamard2) ⬝ᵥ (Matrix.diagonal lam *ᵥ w) :=
          Matrix.dotProduct_mulVec v hadamard2 (Matrix.diagonal lam *ᵥ w)
        _ = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by rw [← hw_vecMul]
    rw [star_trivial, hquad]
    simpa using hΛ_pd.dotProduct_mulVec_pos hw_ne
  have hmax_lt : 1 * maxEigenvalue (empiricalNTK J) < 2 := by
    obtain ⟨w, hsum_w, hray⟩ :=
      exists_unit_weights_maxEigenvalue_orthogonal_diag (by omega) hV lam
    have hlam_le : ∀ α : Fin 2, lam α ≤ 11 / 10 := fun α ↦ by
      fin_cases α <;> norm_num [lam]
    have hle : maxEigenvalue (empiricalNTK J) ≤ 11 / 10 := by
      rw [hΘ_eq, hray]
      calc
        ∑ α : Fin 2, lam α * (w α) ^ 2 ≤ ∑ α : Fin 2, (11 / 10 : ℝ) * (w α) ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right (hlam_le α) (sq_nonneg _)
        _ = 11 / 10 := by rw [← Finset.mul_sum, hsum_w, mul_one]
    linarith
  have htensor_off : ∀ (μIdx β γ : Fin 2), β ≠ γ →
      eigenCovTensor 1 1 hadamard2 lam μIdx μIdx β γ = 0 := by
    intro μIdx β γ hβγ
    rw [eigenCovTensor_apply]
    have hite : ¬ (μIdx = β ∧ μIdx = γ) := fun h ↦ hβγ (h.1.symm.trans h.2)
    simp only [hite, ↓reduceIte, zero_add]
    have hsum0 : ∑ α : Fin 2,
        hadamard2 α β * hadamard2 α γ * hadamard2 α μIdx * hadamard2 α μIdx = 0 := by
      have hsq : ∀ α : Fin 2,
          hadamard2 α β * hadamard2 α γ * hadamard2 α μIdx * hadamard2 α μIdx =
            (1 / 2 : ℝ) * (hadamard2 α β * hadamard2 α γ) := fun α ↦ by
        have h := hadamard2_sq_entry α μIdx
        calc
          hadamard2 α β * hadamard2 α γ * hadamard2 α μIdx * hadamard2 α μIdx
              = (hadamard2 α μIdx) ^ 2 * (hadamard2 α β * hadamard2 α γ) := by ring
          _ = (1 / 2 : ℝ) * (hadamard2 α β * hadamard2 α γ) := by rw [h]
      simp_rw [hsq, ← Finset.mul_sum]
      have hV_off : ∑ α : Fin 2, hadamard2 α β * hadamard2 α γ = 0 := by
        have h := congrFun (congrFun hV β) γ
        simpa [Matrix.mul_apply, hβγ] using h
      rw [hV_off, mul_zero]
    rw [hsum0, mul_zero]
  have hdiag_step : ∀ z₀ : Fin 2 → ℝ, ∀ t : ℕ,
      Matrix.diag (rotatedSecondMoment hadamard2 (residualSecondMoment 1 1 J Pseq z₀ t μ)) =
        (diagCovOperator 1 1 hadamard2 (Matrix.diagonal lam)) ^ t *ᵥ
          Matrix.diag
            (rotatedSecondMoment hadamard2 (residualSecondMoment 1 1 J Pseq z₀ 0 μ)) := by
    intro z₀ t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      ext μIdx
      rw [Matrix.diag_apply, residualSecondMoment_succ hP (by omega) (by omega) 1 J z₀ t,
        rotated_covDynamicsOp_eq_eigenCovTensor 1 1 hΘ_eq hV μIdx μIdx,
        diagCovOperator_diagonal_mulVec]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_eq_single β]
      · simp [Matrix.diag_apply]
      · intro γ _ hγβ
        rw [htensor_off μIdx β γ hγβ.symm, zero_mul]
      · intro hβ; exact absurd (Finset.mem_univ β) hβ
  have hEq8 : ∀ z₀ : Fin 2 → ℝ, ∀ t : ℕ,
      normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag (rotatedSecondMoment hadamard2
        (residualSecondMoment 1 1 J Pseq z₀ t μ))) =
      (A + Bmat) ^ t *ᵥ normalizedDiagVec (Matrix.diagonal lam) (Matrix.diag
        (rotatedSecondMoment hadamard2 (residualSecondMoment 1 1 J Pseq z₀ 0 μ))) := by
    intro z₀ t
    rw [hdiag_step z₀ t]
    exact normalizedDiagVec_diagCovOperator_iterate 1 1 hadamard2 rfl hlam_ne _ t
  have hA_val : A = !![-(6 / 5 : ℝ), 0; 0, 0] := by
    dsimp only [A]
    rw [detDiagMatrix_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lam]
    norm_num
  have hB_val : Bmat = !![121 / 100, 11 / 20; 11 / 20, 1 / 4] := by
    dsimp only [Bmat]
    rw [stochDiagMatrix_def, modeCouplingMatrix_hadamard2, batchFraction_def,
      pairBatchFraction_one_left]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, lam] <;> norm_num
  have hAB_val : A + Bmat = !![1 / 100, 11 / 20; 11 / 20, 1 / 4] := by
    rw [hA_val, hB_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hAB_bound : ∀ v : Fin 2 → ℝ, ∀ t : ℕ, ∀ i : Fin 2,
      |((A + Bmat) ^ t *ᵥ v) i| ≤ (4 / 5 : ℝ) ^ t * max |v 0| |v 1| := by
    intro v t
    have hstep : ∀ w : Fin 2 → ℝ, ∀ i : Fin 2,
        |((A + Bmat) *ᵥ w) i| ≤ (4 / 5 : ℝ) * max |w 0| |w 1| := by
      intro w i
      have hw0 : |w 0| ≤ max |w 0| |w 1| := le_max_left _ _
      have hw1 : |w 1| ≤ max |w 0| |w 1| := le_max_right _ _
      rw [hAB_val]
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
        calc
          |(1 / 100 : ℝ) * w 0 + (11 / 20 : ℝ) * w 1|
              ≤ |(1 / 100 : ℝ) * w 0| + |(11 / 20 : ℝ) * w 1| := abs_add_le _ _
          _ = (1 / 100 : ℝ) * |w 0| + (11 / 20 : ℝ) * |w 1| := by
            simp only [abs_mul]
            rw [show |(1 / 100 : ℝ)| = 1 / 100 by norm_num,
              show |(11 / 20 : ℝ)| = 11 / 20 by norm_num]
          _ ≤ (1 / 100 : ℝ) * max |w 0| |w 1| + (11 / 20 : ℝ) * max |w 0| |w 1| := by gcongr
          _ ≤ (4 / 5 : ℝ) * max |w 0| |w 1| := by
            have hm : 0 ≤ max |w 0| |w 1| := le_trans (abs_nonneg _) hw0
            linarith
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
        calc
          |(11 / 20 : ℝ) * w 0 + (1 / 4 : ℝ) * w 1|
              ≤ |(11 / 20 : ℝ) * w 0| + |(1 / 4 : ℝ) * w 1| := abs_add_le _ _
          _ = (11 / 20 : ℝ) * |w 0| + (1 / 4 : ℝ) * |w 1| := by
            simp only [abs_mul]
            rw [show |(11 / 20 : ℝ)| = 11 / 20 by norm_num,
              show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
          _ ≤ (11 / 20 : ℝ) * max |w 0| |w 1| + (1 / 4 : ℝ) * max |w 0| |w 1| := by gcongr
          _ = (4 / 5 : ℝ) * max |w 0| |w 1| := by ring
    induction t with
    | zero =>
      intro i
      fin_cases i <;> simp
    | succ t ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine (hstep ((A + Bmat) ^ t *ᵥ v) i).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (max_le (ih 0) (ih 1)) (by norm_num)
  have htend : ∀ z₀ : Fin 2 → ℝ,
      Tendsto (fun t ↦ residualSecondMoment 1 1 J Pseq z₀ t μ) atTop (𝓝 0) := by
    intro z₀
    rw [residualSecondMoment_tendsto_zero_iff_rotated_diag hP 1 J hV z₀]
    intro α
    let p₀ : Fin 2 → ℝ := normalizedDiagVec (Matrix.diagonal lam)
      (Matrix.diag (rotatedSecondMoment hadamard2 (residualSecondMoment 1 1 J Pseq z₀ 0 μ)))
    have hp_tend : ∀ i : Fin 2, Tendsto (fun t ↦ ((A + Bmat) ^ t *ᵥ p₀) i) atTop (𝓝 0) := by
      intro i
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hpow : Tendsto (fun t : ℕ ↦ (4 / 5 : ℝ) ^ t * max |p₀ 0| |p₀ 1|) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 5 : ℝ))
          (by norm_num) (by norm_num)
        simpa using h.mul_const (max |p₀ 0| |p₀ 1|)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hpow
      rw [Real.norm_eq_abs]
      exact hAB_bound p₀ t i
    have hdiag_tend : Tendsto (fun t ↦ lam α * ((A + Bmat) ^ t *ᵥ p₀) α) atTop (𝓝 0) := by
      simpa using (hp_tend α).const_mul (lam α)
    refine hdiag_tend.congr fun t ↦ ?_
    have hEq := congrFun (hEq8 z₀ t) α
    have hpinv := normalizedDiagVec_diagonal_nonzero lam hlam_ne
    change lam α * ((A + Bmat) ^ t *ᵥ p₀) α =
      rotatedSecondMoment hadamard2 (residualSecondMoment 1 1 J Pseq z₀ t μ) α α
    rw [← hEq, normalizedDiagVec_apply, hpinv, Matrix.mulVec_diagonal, ← mul_assoc,
      mul_inv_cancel₀ (hlam_ne α), one_mul, Matrix.diag_apply]
  have hnot_psd : ¬ A.PosSemidef := by
    rw [detDiagMatrix_posSemidef_iff]
    push Not
    refine ⟨0, ?_⟩
    norm_num [lam, batchFraction_def]
  have hnorm_ge : (6 : ℝ) / 5 ≤ ‖A‖ := by
    have hle := Matrix.norm_apply_le_l2_opNorm A 0 0
    have hA00 : A 0 0 = -(6 / 5 : ℝ) := by rw [hA_val]; simp
    rw [hA00, Real.norm_eq_abs] at hle
    norm_num at hle
    exact hle
  exact ⟨hP, hV, hΘ_eq, hΘ_pd, hmax_lt, hEq8, htend, hnot_psd, hnorm_ge, by linarith⟩

end Papers.arxiv_2404_19261
