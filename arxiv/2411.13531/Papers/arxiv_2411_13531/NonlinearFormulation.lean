module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Papers.arxiv_2411_13531.LinearSSOP

import PaperLib.Analysis.Matrix.SchurTriangular
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Nonlinear SSOP Formulation, Spectral Shift Stabilization, and Frequency-Domain Duhamel Identity

Formalization of the missing Rayleigh-quotient and relative-error foundations from Section 2
($\S 2.2$–$\S 2.3$), together with the full nonlinear spectral solution operator projection (SSOP)
formulation from Section 3.1 ($\S 3.1$) and Appendix A of Frame and Towne (arXiv:2411.13531,
2025-10-30):

1. **Sequential SPOD Rayleigh optimality & relative trajectory error (§2.2–§2.3)**:
   `Papers.arxiv_2411_13531.spodRayleigh_le_of_wOrthogonal`,
   `Papers.arxiv_2411_13531.spodRayleigh_mode_eq`, and
   `Papers.arxiv_2411_13531.relTrajectoryError` with Parseval frequency-domain decomposition.
2. **Nonlinear dynamical system, spectral shift, & Hurwitz stabilization (§3.1)**:
   `Papers.arxiv_2411_13531.IsNonlinearODESol`,
   `Papers.arxiv_2411_13531.isNonlinearODESol_spectralShift_iff`,
   `Papers.arxiv_2411_13531.duhamelSol_nonlinear_spectralShift`, and unconditional Schur-based
   spectral stability
   (`Papers.arxiv_2411_13531.re_lt_zero_of_mem_spectrum_sub_of_lt`,
   `Papers.arxiv_2411_13531.isUnit_resolvent_of_spectral_shift`,
   `Papers.arxiv_2411_13531.isUnit_one_sub_exp_of_spectral_shift`) whenever $\alpha > \max
   \mathrm{Re}(\lambda(A))$.
3. **Frequency-domain nonlinear Duhamel equation & spatial reduction (§3.1 & Appendix A)**:
   `Papers.arxiv_2411_13531.nlFreqFromGrid`, `Papers.arxiv_2411_13531.nlFreqFromSpod`,
   `Papers.arxiv_2411_13531.dft_nonlinear_duhamel_of_harmonic`,
   `Papers.arxiv_2411_13531.spodEncoder_nonlinear_duhamel`,
   `Papers.arxiv_2411_13531.nonlinearSpatialSSOP`, and exact full-subspace
   recovery (`Papers.arxiv_2411_13531.nonlinearSpatialSSOP_eq_exact_of_subspace_trunc`,
   `Papers.arxiv_2411_13531.nonlinearSpatialSSOP_eq_exact_of_full_subspace`).
4. **Nontrivial `Fin 2` witnesses & source discrepancy verifications**:
   `Papers.arxiv_2411_13531.nonlinearFormulation_joint_witness_fin_two`,
   `Papers.arxiv_2411_13531.nonlinearSpatialSSOP_line464_discrepancy`, and
   `Papers.arxiv_2411_13531.nonlinear_unscaled_idft_discrepancy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Section 2.2 (lines 247–256): `\eqref{eq:SPOD:opimization}`
  (`Papers.arxiv_2411_13531.spodRayleigh_le_of_wOrthogonal`,
  `Papers.arxiv_2411_13531.spodRayleigh_mode_eq`).
- Section 2.3 (lines 313–317): relative trajectory error
  (`Papers.arxiv_2411_13531.relTrajectoryError`,
  `Papers.arxiv_2411_13531.relTrajectoryError_spodDecoder_eq`).
- Section `\label{sec:method}` & `\label{sec:nonlinear:implicit}` (lines 407–465):
  - `\eqref{eq:NL_method:dy_sys}` & spectral shift (lines 410–412):
    `Papers.arxiv_2411_13531.IsNonlinearODESol`,
    `Papers.arxiv_2411_13531.isNonlinearODESol_spectralShift_iff`,
    `Papers.arxiv_2411_13531.duhamelSol_nonlinear_spectralShift`,
    `Papers.arxiv_2411_13531.re_lt_zero_of_mem_spectrum_sub_of_lt`,
    `Papers.arxiv_2411_13531.isUnit_resolvent_of_spectral_shift`,
    `Papers.arxiv_2411_13531.isUnit_one_sub_exp_of_spectral_shift`.
  - `\eqref{eq:nonlinear:SSOP}`–`\eqref{eq:NL_method:qhat(f,q0)}` & Appendix
    `\label{app:full_order_fd}` (lines 429–450, 922–952):
    `Papers.arxiv_2411_13531.nlFreqFromGrid`,
    `Papers.arxiv_2411_13531.dft_nonlinear_duhamel_of_harmonic`.
  - `\eqref{eq:nonlinear:first_spatial_red}`–`\eqref{eq:nonlinear:spatial_red_lin_apprxs}`
    (lines 456–465): `Papers.arxiv_2411_13531.spodEncoder_nonlinear_duhamel`,
    `Papers.arxiv_2411_13531.nonlinearSpatialSSOP`,
    `Papers.arxiv_2411_13531.nonlinearSpatialSSOP_eq_exact_of_subspace_trunc`,
    `Papers.arxiv_2411_13531.nonlinearSpatialSSOP_eq_exact_of_full_subspace`.
- Section `\label{sec:nonlinear:construct}` (line 471): `\eqref{eq:nonlinear:n_k}`
  (`Papers.arxiv_2411_13531.nlFreqFromSpod`).

## Formalization Notes

- **Inverse DFT scaling of forcing and nonlinearity (Section 3.1, line 445; Section 3.2, line 471;
  Appendix A, line 927)**: under `\eqref{eq:SPOD:DFT}`, the harmonic expansion of $n(q(t))$ and
  the decoding in `\eqref{eq:nonlinear:n_k}` omit $N_\omega^{-1}$ (line 927 also writes upper sum
  limit $N_\omega$ instead of $N_\omega - 1$);
  `Papers.arxiv_2411_13531.nonlinear_unscaled_idft_discrepancy` exhibits
  the strict inequality on `Fin 2`.
- **Linear-operator-approximated nonlinear SSOP equation (Section 3.1, line 464)**:
  `\eqref{eq:nonlinear:spatial_red_lin_apprxs}` omits $W$ in $\Phi^* q_0$, omits $N_\omega^{-1}$ on
  both sums inside $H_k(\cdots)$, uses $+$ instead of $-$ on the nonlinear transient term, and
  evaluates $\Phi^* W R_k \hat{n}_k(\tilde{a}_{\mathcal{K}})$ at frequency $k$ only rather than
  summing $-N_\omega^{-1} \sum_l \Phi^* W R_l \hat{n}_l(\tilde{a}_{\mathcal{K}})$;
  `Papers.arxiv_2411_13531.nonlinearSpatialSSOP` implements the exact form matching
  `\eqref{eq:nonlinear:first_spatial_red}`, and
  `Papers.arxiv_2411_13531.nonlinearSpatialSSOP_line464_discrepancy`
  provides a compiling `Fin 2` counterexample.
-/

@[expose] public section

open NormedSpace PaperLib
open scoped BigOperators ComplexOrder Matrix MatrixOrder ZMod

namespace Papers.arxiv_2411_13531

/-! ### 1. Sequential SPOD Rayleigh Optimality and Relative Trajectory Error (§2.2–§2.3) -/

section SpodRayleighAndRelativeError

private lemma conjTranspose_spod_mul_weight {Nx : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) (U : Matrix (Fin Nx) (Fin Nx) ℂ) :
    ((CFC.sqrt W)⁻¹ * U)ᴴ * W = Uᴴ * CFC.sqrt W := by
  have hS : (CFC.sqrt W).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.PosSemidef.nonneg hW.posSemidef)
  have hinv : (CFC.sqrt W)⁻¹ * CFC.sqrt W = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (hW.isStrictlyPositive.isUnit_cfcSqrt W))
  calc ((CFC.sqrt W)⁻¹ * U)ᴴ * W
      = Uᴴ * (((CFC.sqrt W)⁻¹)ᴴ * (CFC.sqrt W * CFC.sqrt W)) := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          conv_lhs => rhs; rhs; rw [← hsq]
    _ = Uᴴ * (((CFC.sqrt W)⁻¹ * CFC.sqrt W) * CFC.sqrt W) := by
          rw [Matrix.conjTranspose_nonsing_inv, hS.eq, Matrix.mul_assoc]
    _ = Uᴴ * CFC.sqrt W := by rw [hinv, Matrix.one_mul]

private lemma wInner_col_eq_mulVec {p q : ℕ} (W : Matrix (Fin p) (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin q) ℂ) (x : Fin p → ℂ) (m : Fin q) :
    Matrix.wInner W x (M.col m) = ((Mᴴ * W) *ᵥ x) m := by
  simp only [Matrix.wInner_def, dotProduct, Matrix.mulVec, Matrix.col_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Function.comp_apply, RCLike.star_def, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private lemma empEnergy_diag_cov {Nx Nd : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ)
    (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hdiag : SpectralPod.weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun j ↦ (lam j : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ) (ψ : Fin Nx → ℂ) :
    let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    SpectralPod.empEnergy W Qhat ψ =
      ∑ j : Fin Nx, lam j * ‖Matrix.wInner W ψ (Ψ.col j)‖ ^ 2 := by
  intro Ψ
  let Umat : Matrix (Fin Nx) (Fin Nx) ℂ := U
  let u : Fin Nx → ℂ := CFC.sqrt W *ᵥ ψ
  have hcoeff (j : Fin Nx) : (Umatᴴ *ᵥ u) j = Matrix.wInner W ψ (Ψ.col j) := by
    rw [show (Umatᴴ *ᵥ u) j = ((Ψᴴ * W) *ᵥ ψ) j by
        dsimp only [u, Ψ]; rw [conjTranspose_spod_mul_weight hW Umat, Matrix.mulVec_mulVec],
      ← wInner_col_eq_mulVec]
  rw [SpectralPod.empEnergy_eq_dotProduct_weightedCovOp hW.posSemidef Qhat ψ, hdiag]
  have hquad : Matrix.wInner (1 : Matrix (Fin Nx) (Fin Nx) ℂ)
      ((Umat * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Umatᴴ) *ᵥ u) u =
      ∑ j : Fin Nx, (lam j : ℂ) * ((‖(Umatᴴ *ᵥ u) j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.wInner_one]
    calc star u ⬝ᵥ ((Umat * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Umatᴴ) *ᵥ u)
        = star u ⬝ᵥ (Umat *ᵥ (Matrix.diagonal (fun j ↦ (lam j : ℂ)) *ᵥ (Umatᴴ *ᵥ u))) := by
            simp only [← Matrix.mulVec_mulVec]
      _ = (star u ᵥ* Umat) ⬝ᵥ (Matrix.diagonal (fun j ↦ (lam j : ℂ)) *ᵥ (Umatᴴ *ᵥ u)) :=
            Matrix.dotProduct_mulVec (star u) Umat _
      _ = star (Umatᴴ *ᵥ u) ⬝ᵥ (Matrix.diagonal (fun j ↦ (lam j : ℂ)) *ᵥ (Umatᴴ *ᵥ u)) := by
            conv_rhs => rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = ∑ j : Fin Nx, (lam j : ℂ) * ((‖(Umatᴴ *ᵥ u) j‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_left_comm, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
              ← RCLike.ofReal_pow]; rfl
  rw [hquad, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, hcoeff j]

/-- **Sequential variational SPOD energy bound**: for positive-definite `W` and an ensemble
`Qhat` whose weighted covariance matrix is unitarily diagonalized with antitone nonnegative
eigenvalues `lam`, every vector `ψ` that is $W$-orthogonal to the preceding modes
`Ψ.col j` (`j < m`) has empirical energy bounded above by `lam m * ‖ψ‖_W^2` and Rayleigh
quotient `empRayleigh W Qhat ψ ≤ lam m` whenever `ψ ≠ 0`. -/
theorem spodRayleigh_le_of_wOrthogonal {Nx Nd : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ)
    (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ) (hanti : Antitone lam)
    (hdiag : SpectralPod.weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun j ↦ (lam j : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    (m : Fin Nx) {ψ : Fin Nx → ℂ} (hψ : ψ ≠ 0)
    (horth : ∀ j : Fin Nx, j < m →
      Matrix.wInner W ψ (((CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)).col j) = 0) :
    SpectralPod.empRayleigh W Qhat ψ ≤ lam m := by
  let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
  have hΨ : Matrix.IsWOrthonormal W Ψ := SpectralPod.isWOrthonormal_inv_cfcSqrt_mul_unitary hW U
  have hnorm : Matrix.wNormSq W ψ = ∑ j : Fin Nx, ‖Matrix.wInner W ψ (Ψ.col j)‖ ^ 2 := by
    have hproj := hΨ.wNormSq_wOrthProj ψ
    rwa [hΨ.wOrthProj_eq_one_of_card_eq rfl, Matrix.one_mulVec] at hproj
  have henergy : SpectralPod.empEnergy W Qhat ψ ≤ lam m * Matrix.wNormSq W ψ := by
    rw [empEnergy_diag_cov hW Qhat U lam hdiag ψ, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_or_ge j m with hjm | hmj
    · have h0 := horth j hjm
      dsimp only [Ψ] at *; simp [h0]
    · exact mul_le_mul_of_nonneg_right (hanti hmj) (sq_nonneg _)
  rw [SpectralPod.empRayleigh_def]
  exact (div_le_iff₀ (Matrix.wNormSq_pos hW hψ)).mpr henergy

/-- The `m`-th SPOD mode `Ψ.col m` is $W$-orthogonal to all preceding modes `Ψ.col j` (`j < m`)
and attains the variational Rayleigh value `SpectralPod.empRayleigh W Qhat (Ψ.col m) = lam m`. -/
theorem spodRayleigh_mode_eq {Nx Nd : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hdiag : SpectralPod.weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun j ↦ (lam j : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    (m : Fin Nx) :
    let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    Ψ.col m ≠ 0 ∧
      (∀ j : Fin Nx, j < m → Matrix.wInner W (Ψ.col m) (Ψ.col j) = 0) ∧
      SpectralPod.empRayleigh W Qhat (Ψ.col m) = lam m := by
  intro Ψ
  have hΨ : Matrix.IsWOrthonormal W Ψ := SpectralPod.isWOrthonormal_inv_cfcSqrt_mul_unitary hW U
  have hcol_norm : Matrix.wNormSq W (Ψ.col m) = 1 := by
    rw [show Ψ.col m = Ψ *ᵥ Pi.single m 1 from (Matrix.mulVec_single_one Ψ m).symm,
      hΨ.wNormSq_mulVec, Finset.sum_eq_single m (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  have hne : Ψ.col m ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.wNormSq_zero] at hcol_norm; norm_num at hcol_norm
  have horth : ∀ j : Fin Nx, j < m → Matrix.wInner W (Ψ.col m) (Ψ.col j) = 0 := fun j hjm ↦ by
    rw [show Ψ.col m = Ψ *ᵥ Pi.single m 1 from (Matrix.mulVec_single_one Ψ m).symm,
      show Ψ.col j = Ψ *ᵥ Pi.single j 1 from (Matrix.mulVec_single_one Ψ j).symm,
      hΨ.wInner_mulVec, dotProduct]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hx : x = j
      · simp [hx, hjm.ne]
      · simp [hx]
  have hray : SpectralPod.empRayleigh W Qhat (Ψ.col m) = lam m := by
    rw [SpectralPod.empRayleigh_def, hcol_norm, div_one]
    exact SpectralPod.empEnergy_spodMode_eq hW Qhat U lam hdiag m
  exact ⟨hne, horth, hray⟩

/-- Single-trajectory squared relative space-time error
`‖qApprox - qExact‖_{x,t}^2 / ‖qExact‖_{x,t}^2`. -/
noncomputable def relTrajectoryError {Nω Nx : ℕ} [NeZero Nω] (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (qApprox qExact : ZMod Nω → (Fin Nx → ℂ)) : ℝ :=
  SpectralPod.stNormSq W (qApprox - qExact) / SpectralPod.stNormSq W qExact

/-- Definitional formula for `Papers.arxiv_2411_13531.relTrajectoryError`. -/
theorem relTrajectoryError_def {Nω Nx : ℕ} [NeZero Nω] (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (qApprox qExact : ZMod Nω → (Fin Nx → ℂ)) :
    relTrajectoryError W qApprox qExact =
      SpectralPod.stNormSq W (qApprox - qExact) / SpectralPod.stNormSq W qExact := rfl

/-- Nonnegativity of `Papers.arxiv_2411_13531.relTrajectoryError` for every positive-semidefinite
weight matrix. -/
theorem relTrajectoryError_nonneg {Nω Nx : ℕ} [NeZero Nω] {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosSemidef) (qApprox qExact : ZMod Nω → (Fin Nx → ℂ)) :
    0 ≤ relTrajectoryError W qApprox qExact :=
  div_nonneg (SpectralPod.stNormSq_nonneg hW _) (SpectralPod.stNormSq_nonneg hW _)

/-- Parseval expression for `Papers.arxiv_2411_13531.relTrajectoryError` of an SPOD-decoded
trajectory. -/
theorem relTrajectoryError_spodDecoder_eq {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (qExact : ZMod Nω → (Fin Nx → ℂ)) :
    relTrajectoryError W (spodDecoder r Ψ Δt T a) qExact =
      ((Nω : ℝ)⁻¹ * ∑ k : ZMod Nω, Matrix.wNormSq W (Ψ k *ᵥ a k - 𝓕 qExact k)) /
        ((Nω : ℝ)⁻¹ * ∑ k : ZMod Nω, Matrix.wNormSq W (𝓕 qExact k)) := by
  rw [relTrajectoryError_def, spod_spaceTime_error_parseval r W Ψ hΔt hT a qExact,
    SpectralPod.stNormSq_eq_inv_mul_sum_wNormSq_dft]

end SpodRayleighAndRelativeError

/-! ### 2. Nonlinear ODE, Spectral Shift, and Hurwitz Stabilization (§3.1) -/

section NonlinearODEAndSpectralShift

/-- Solution predicate for the forced nonlinear ODE $\dot{q} = A q + B f + n(q)$ with initial
condition $q(0) = q_0$. -/
def IsNonlinearODESol {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (q₀ : Fin Nx → ℂ)
    (f : ℝ → Fin Nf → ℂ) (q : ℝ → Fin Nx → ℂ) : Prop :=
  q 0 = q₀ ∧ ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + B *ᵥ f t + n (q t)) t

/-- Definitional characterization of `Papers.arxiv_2411_13531.IsNonlinearODESol`. -/
theorem isNonlinearODESol_def {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (q₀ : Fin Nx → ℂ)
    (f : ℝ → Fin Nf → ℂ) (q : ℝ → Fin Nx → ℂ) :
    IsNonlinearODESol A B n q₀ f q ↔
      q 0 = q₀ ∧ ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + B *ᵥ f t + n (q t)) t := Iff.rfl

@[simp, grind =]
theorem isNonlinearODESol_iff {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (q₀ : Fin Nx → ℂ)
    (f : ℝ → Fin Nf → ℂ) (q : ℝ → Fin Nx → ℂ) :
    IsNonlinearODESol A B n q₀ f q ↔
      q 0 = q₀ ∧ ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + B *ᵥ f t + n (q t)) t := Iff.rfl

/-- **Spectral-shift equivalence**: shifting $A \mapsto A - \alpha I$ and
$n(q) \mapsto n(q) + \alpha q$ preserves the solution set of $\dot{q} = A q + B f + n(q)$
identically for every $\alpha \in \mathbb{C}$. -/
theorem isNonlinearODESol_spectralShift_iff {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (α : ℂ)
    (q₀ : Fin Nx → ℂ) (f : ℝ → Fin Nf → ℂ) (q : ℝ → Fin Nx → ℂ) :
    IsNonlinearODESol A B n q₀ f q ↔
      IsNonlinearODESol (A - α • 1) B (fun v ↦ n v + α • v) q₀ f q := by
  constructor <;> rintro ⟨hq0, hderiv⟩ <;> refine ⟨hq0, fun t ↦ ?_⟩
  · have h := SpectralPod.hasDerivAt_spectralShift A α
      (fun s ↦ (hderiv s).congr_deriv (add_assoc _ _ _)) t
    exact h.congr_deriv (by dsimp only; module)
  · refine (hderiv t).congr_deriv ?_
    calc (A - α • 1) *ᵥ q t + B *ᵥ f t + (n (q t) + α • q t)
        = (A *ᵥ q t - α • q t) + B *ᵥ f t + (n (q t) + α • q t) := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = A *ᵥ q t + B *ᵥ f t + n (q t) := by module

/-- **Variation-of-constants representation under spectral shift**: any global solution of
$\dot{q} = A q + B f + n(q)$ with continuous $f$ and continuous $n$ satisfies the shifted
Duhamel identity for every $\alpha \in \mathbb{C}$. -/
theorem duhamelSol_nonlinear_spectralShift {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (α : ℂ)
    (q₀ : Fin Nx → ℂ) {f : ℝ → Fin Nf → ℂ} (hf : Continuous f) (hn : Continuous n)
    {q : ℝ → Fin Nx → ℂ} (hq : IsNonlinearODESol A B n q₀ f q) (t : ℝ) :
    q t = SpectralPod.duhamelSol (A - α • 1) q₀
      (fun s ↦ B *ᵥ f s + (n (q s) + α • q s)) t := by
  obtain ⟨hq0, hderiv⟩ := hq
  have hcont_q : Continuous q := continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
  have hcont_fB : Continuous (fun s ↦ B *ᵥ f s) :=
    (B.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.comp hf
  have hcont_n : Continuous (fun s ↦ B *ᵥ f s + n (q s)) := hcont_fB.add (hn.comp hcont_q)
  have hshift := SpectralPod.eq_duhamelSol_spectralShift_of_hasDerivAt A α q₀ hcont_n hq0
    (fun s ↦ (hderiv s).congr_deriv (add_assoc _ _ _))
  simpa only [add_assoc] using hshift.2 t

private lemma mem_spectrum_of_det_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ}
    (hdet : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  exact not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp hunit)

private lemma conj_smul_one_sub {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (c : ℂ) :
    star U * (c • (1 : Matrix (Fin n) (Fin n) ℂ) - M) * U = c • 1 - star U * M * U := by
  calc star U * (c • (1 : Matrix (Fin n) (Fin n) ℂ) - M) * U
      = (c • (star U * 1) - star U * M) * U := by rw [Matrix.mul_sub, Matrix.mul_smul]
    _ = c • (star U * U) - star U * M * U := by
          rw [Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul]
    _ = c • 1 - star U * M * U := by rw [Unitary.star_mul_self_of_mem hU]

private lemma isUpperTriangular_smul_one_sub {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (c : ℂ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ) - T).IsUpperTriangular := by
  intro i j hij
  have hzero : T i j = 0 := hT hij
  have hne : i ≠ j := ne_of_gt hij
  simp [hne, hzero]

private lemma diag_mem_spectrum_of_unitary_upperTriangular {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A * U).IsUpperTriangular) (i : Fin n) :
    (star U * A * U) i i ∈ spectrum ℂ A := by
  let T := star U * A * U
  refine mem_spectrum_of_det_eq_zero A ?_
  have hconj := conj_smul_one_sub hU (M := A) (T i i)
  have htri : (star U * (T i i • 1 - A) * U).IsUpperTriangular := by
    rw [hconj]; exact isUpperTriangular_smul_one_sub hT (T i i)
  have hdet := Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU htri
  rw [hconj] at hdet
  rw [hdet]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [T])

private lemma exists_diag_eq_of_mem_spectrum_sub {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A * U).IsUpperTriangular) {α ν : ℂ} (hν : ν ∈ spectrum ℂ (A - α • 1)) :
    ∃ i : Fin n, ν = (star U * A * U) i i - α := by
  let T := star U * A * U
  have hnot : ¬ IsUnit (ν • (1 : Matrix (Fin n) (Fin n) ℂ) - (A - α • 1)) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hν
  have hrew : ν • (1 : Matrix (Fin n) (Fin n) ℂ) - (A - α • 1) = (ν + α) • 1 - A := by
    rw [add_smul]; abel
  have hconj := conj_smul_one_sub hU (M := A) (ν + α)
  have htri : (star U * ((ν + α) • 1 - A) * U).IsUpperTriangular := by
    rw [hconj]; exact isUpperTriangular_smul_one_sub hT (ν + α)
  have hdet0 : ((ν + α) • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 := by
    rw [← hrew]
    exact by_contra fun hne ↦
      hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hprod : ∏ i : Fin n, (ν + α - T i i) = 0 := by
    have hd := Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU htri
    rw [hdet0, hconj] at hd
    simpa using hd.symm
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hi' : ν + α = (star U * A * U) i i := sub_eq_zero.mp hi
  exact ⟨i, by rw [← hi']; ring⟩

/-- **Hurwitz stabilization under spectral shift**: if $\alpha$ lies strictly to the right of
the spectrum of $A$ ($\mathrm{Re}(\mu) < \mathrm{Re}(\alpha)$ for all $\mu \in \sigma(A)$), then
every spectral value of $A - \alpha I$ lies strictly in the open left half-plane. -/
theorem re_lt_zero_of_mem_spectrum_sub_of_lt {Nx : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) {α : ℂ}
    (hα : ∀ μ ∈ spectrum ℂ A, μ.re < α.re) {ν : ℂ} (hν : ν ∈ spectrum ℂ (A - α • 1)) :
    ν.re < 0 := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  obtain ⟨i, rfl⟩ := exists_diag_eq_of_mem_spectrum_sub hU hT hν
  have hdiag := hα _ (diag_mem_spectrum_of_unitary_upperTriangular hU hT i)
  simp only [Complex.sub_re]
  linarith

/-- **Resolvent invertibility under spectral shift**: whenever
$\forall \mu \in \sigma(A),\; \mathrm{Re}(\mu) < \mathrm{Re}(\alpha)$, the shifted resolvent
$(i \omega I - (A - \alpha I))$ is invertible for every frequency $\omega \in \mathbb{R}$. -/
theorem isUnit_resolvent_of_spectral_shift {Nx : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) {α : ℂ}
    (hα : ∀ μ ∈ spectrum ℂ A, μ.re < α.re) (ω : ℝ) :
    IsUnit ((Complex.I * ω) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - (A - α • 1)) := by
  by_contra hnot
  have hmem : Complex.I * (ω : ℂ) ∈ spectrum ℂ (A - α • 1) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
  have hlt := re_lt_zero_of_mem_spectrum_sub_of_lt A hα hmem
  simp at hlt

/-- **Geometric step invertibility under spectral shift**: whenever `0 < Δt` and
$\forall \mu \in \sigma(A),\; \mathrm{Re}(\mu) < \mathrm{Re}(\alpha)$, the matrix
$I - \exp(\Delta t (A - \alpha I - i\omega I))$ is invertible for every $\omega \in \mathbb{R}$. -/
theorem isUnit_one_sub_exp_of_spectral_shift {Nx : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) {α : ℂ}
    (hα : ∀ μ ∈ spectrum ℂ A, μ.re < α.re) {Δt : ℝ} (hΔt : 0 < Δt) (ω : ℝ) :
    IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • ((A - α • 1) - (Complex.I * ω) • 1))) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T : Matrix (Fin Nx) (Fin Nx) ℂ := star U * A * U
  let B : Matrix (Fin Nx) (Fin Nx) ℂ := (Δt : ℂ) • ((A - α • 1) - (Complex.I * ω) • 1)
  let TB : Matrix (Fin Nx) (Fin Nx) ℂ := (Δt : ℂ) • ((T - α • 1) - (Complex.I * ω) • 1)
  let hU_unit : (Matrix (Fin Nx) (Fin Nx) ℂ)ˣ :=
    ⟨U, star U, Matrix.mem_unitaryGroup_iff.mp hU, Unitary.star_mul_self_of_mem hU⟩
  have hconjB : star U * B * U = TB := by
    simp only [B, TB, T, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Unitary.star_mul_self_of_mem hU]
  have hTB_tri : TB.IsUpperTriangular := by
    have hsub : ((T - α • (1 : Matrix (Fin Nx) (Fin Nx) ℂ)) -
        (Complex.I * ω) • 1).IsUpperTriangular := by
      intro i j hij
      have hTij : T i j = 0 := hT hij
      have hne : i ≠ j := ne_of_gt hij
      simp [hne, hTij]
    intro i j hij
    simp only [TB, Matrix.smul_apply, smul_eq_mul, hsub hij, mul_zero]
  have hexp_conj : star U * (1 - NormedSpace.exp B) * U = 1 - NormedSpace.exp TB := by
    have hstar : star U * NormedSpace.exp B * U = NormedSpace.exp TB := by
      have hexp := (Matrix.exp_units_conj' hU_unit B).symm
      change star U * NormedSpace.exp B * U = NormedSpace.exp (star U * B * U) at hexp
      rwa [hconjB] at hexp
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Unitary.star_mul_self_of_mem hU, hstar]
  have htri_M : (star U * (1 - NormedSpace.exp B) * U).IsUpperTriangular := by
    rw [hexp_conj]
    exact (Matrix.blockTriangular_diagonal (fun _ : Fin Nx ↦ (1 : ℂ))).sub
      (Matrix.BlockTriangular.exp hTB_tri)
  have hdet := Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU htri_M
  rw [hexp_conj] at hdet
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet, Finset.prod_ne_zero_iff]
  intro i _
  simp only [Matrix.sub_apply, Matrix.one_apply_eq]
  rw [Matrix.IsUpperTriangular.exp_apply_diag hTB_tri i, ← Complex.exp_eq_exp_ℂ, sub_ne_zero]
  intro heq
  have hnorm := congrArg norm heq.symm
  rw [Complex.norm_exp, norm_one] at hnorm
  have hlt : (TB i i).re < 0 := by
    have hdiag := hα _ (diag_mem_spectrum_of_unitary_upperTriangular hU hT i)
    dsimp only [TB, T]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, mul_zero, zero_mul, sub_zero]
    nlinarith
  linarith [Real.exp_lt_one_iff.mpr hlt]

end NonlinearODEAndSpectralShift

/-! ### 3. Frequency-Domain Nonlinear Duhamel Formula and Spatial Reduction (§3.1 & Appendix A) -/

section FrequencyDomainNonlinear

/-- Grid-level frequency-domain nonlinearity
$\hat{n}_k^q(\hat{q}) = \mathrm{DFT}_k[j \mapsto n((\mathcal{F}^{-1} \hat{q})_j)]$. -/
noncomputable def nlFreqFromGrid {Nω Nx : ℕ} [NeZero Nω] (n : (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (qhat : ZMod Nω → Fin Nx → ℂ) (k : ZMod Nω) : Fin Nx → ℂ :=
  𝓕 (fun j : ZMod Nω ↦ n (𝓕⁻ qhat j)) k

/-- Definitional formula for `Papers.arxiv_2411_13531.nlFreqFromGrid`. -/
theorem nlFreqFromGrid_def {Nω Nx : ℕ} [NeZero Nω] (n : (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (qhat : ZMod Nω → Fin Nx → ℂ) (k : ZMod Nω) :
    nlFreqFromGrid n qhat k = 𝓕 (fun j : ZMod Nω ↦ n (𝓕⁻ qhat j)) k := rfl

/-- SPOD-coefficient frequency-domain nonlinearity
$\hat{n}_k(a) = \mathrm{DFT}_k[j \mapsto n(d_j^{x,t}(a))]$ using
`Papers.arxiv_2411_13531.spodDecoder`. -/
noncomputable def nlFreqFromSpod {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Δt T : ℝ)
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (k : ZMod Nω) : Fin Nx → ℂ :=
  𝓕 (fun j : ZMod Nω ↦ n (spodDecoder r Ψ Δt T a j)) k

/-- Definitional formula for `Papers.arxiv_2411_13531.nlFreqFromSpod`. -/
theorem nlFreqFromSpod_def {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Δt T : ℝ)
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (k : ZMod Nω) :
    nlFreqFromSpod r Ψ Δt T n a k =
      𝓕 (fun j : ZMod Nω ↦ n (spodDecoder r Ψ Δt T a j)) k := rfl

/-- Exact identification of `Papers.arxiv_2411_13531.nlFreqFromSpod` with
`Papers.arxiv_2411_13531.nlFreqFromGrid` applied to
`k ↦ Ψ k *ᵥ a k`. -/
theorem nlFreqFromSpod_eq_nlFreqFromGrid {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (n : (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    nlFreqFromSpod r Ψ Δt T n a k = nlFreqFromGrid n (fun l ↦ Ψ l *ᵥ a l) k := by
  rw [nlFreqFromSpod_def, nlFreqFromGrid_def]
  rw [show (fun j : ZMod Nω ↦ n (spodDecoder r Ψ Δt T a j)) =
      fun j : ZMod Nω ↦ n (𝓕⁻ (fun l ↦ Ψ l *ᵥ a l) j) from
    funext fun j ↦ congrArg n (spodDecoder_eq_invDFT r Ψ hΔt hT a j)]

/-- **Exact nonlinear frequency-domain Duhamel formula**: when `q` solves
$\dot{q} = A q + B f + n(q)$ with $q(0) = q_0$, $f$ has exact inverse-DFT expansion `fhat`, and
$t \mapsto n(q(t))$ has exact inverse-DFT expansion `nhat`, then for `qGrid j = q (timeGrid Δt j)`
and `qhat = 𝓕 qGrid`, we have `nhat = nlFreqFromGrid n qhat` and
$\hat{q}_k = R_k (B \hat{f}_k + \hat{n}_k^q(\hat{q})) +
(I - e^{(A - i\omega_k I)\Delta t})^{-1} (I - e^{A T})
(q_0 - N_\omega^{-1} \sum_l R_l (B \hat{f}_l + \hat{n}_l^q(\hat{q})))$. -/
theorem dft_nonlinear_duhamel_of_harmonic {Nω Nx Nf : ℕ} [NeZero Nω]
    (A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt)
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (q : ℝ → Fin Nx → ℂ) (hq : IsNonlinearODESol A B n q₀ f q)
    (nhat : ZMod Nω → Fin Nx → ℂ)
    (hn : ∀ t : ℝ, n (q t) =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • nhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1)))) :
    let qGrid : ZMod Nω → Fin Nx → ℂ := fun j ↦ q (timeGrid Δt j)
    let qhat : ZMod Nω → Fin Nx → ℂ := 𝓕 qGrid
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    nhat = nlFreqFromGrid n qhat ∧
      ∀ k : ZMod Nω,
        qhat k = R k *ᵥ (B *ᵥ fhat k + nlFreqFromGrid n qhat k) +
          ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
            (1 - NormedSpace.exp ((T : ℂ) • A))) *ᵥ
              (q₀ - (Nω : ℂ)⁻¹ •
                ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l + nlFreqFromGrid n qhat l)) := by
  intro qGrid qhat R
  have hg : ∀ t : ℝ, B *ᵥ f t + n (q t) = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω,
      Complex.exp (Complex.I * spodFreq Nω T l * t) • (B *ᵥ fhat l + nhat l) := fun t ↦ by
    rw [hf t, hn t, Matrix.mulVec_smul, Matrix.mulVec_sum, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, smul_add]
  have hcont_g : Continuous (fun t : ℝ ↦ B *ᵥ f t + n (q t)) := by
    have hce : (fun t : ℝ ↦ (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω,
        Complex.exp (Complex.I * spodFreq Nω T l * t) • (B *ᵥ fhat l + nhat l)) =
        fun t ↦ B *ᵥ f t + n (q t) := (funext hg).symm
    rw [← hce]
    fun_prop
  obtain ⟨hq0, hderiv⟩ := hq
  have hq_duhamel : q = SpectralPod.duhamelSol A q₀ (fun s ↦ B *ᵥ f s + n (q s)) :=
    SpectralPod.eq_duhamelSol_of_hasDerivAt A q₀ hcont_g hq0
      fun t ↦ (hderiv t).congr_deriv (by abel)
  have hn_eq_grid : ∀ j : ZMod Nω, n (q (timeGrid Δt j)) = 𝓕⁻ nhat j := fun j ↦ by
    rw [hn (timeGrid Δt j), invDFT_eq_sum_exp_I_spodFreq hΔt hT]
  have hnhat_eq : nhat = nlFreqFromGrid n qhat := by
    ext k idx
    rw [nlFreqFromGrid_def]
    have hfun : (fun j : ZMod Nω ↦ n (𝓕⁻ qhat j)) = 𝓕⁻ nhat := by
      funext j; rw [show 𝓕⁻ qhat j = qGrid j from congrFun (ZMod.dft.symm_apply_apply qGrid) j]
      exact hn_eq_grid j
    rw [hfun, ZMod.dft.apply_symm_apply]
  refine ⟨hnhat_eq, fun k ↦ ?_⟩
  have hchar (l j : ZMod Nω) :
      Complex.exp (Complex.I * (spodFreq Nω T l : ℂ) * (((j.val : ℝ) : ℂ) * (Δt : ℂ))) =
        ZMod.stdAddChar (j * l) := by
    rw [← Complex.ofReal_mul]; exact exp_I_spodFreq_mul_timeGrid hΔt hT l j
  have hper (l : ZMod Nω) :
      Complex.exp (Complex.I * (spodFreq Nω T l : ℂ) * (((Nω : ℝ) : ℂ) * (Δt : ℂ))) = 1 := by
    rw [← Complex.ofReal_mul, ← hT]
    exact exp_I_spodFreq_mul_period Nω
      (hT ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne Nω)) hΔt.ne') l
  have hduhamel := SpectralPod.dft_duhamelSol A Δt (spodFreq Nω T) hchar hper q₀
    (fun l ↦ B *ᵥ fhat l + nhat l) (fun s ↦ B *ᵥ f s + n (q s)) hg hRes hGeom k
  have hT_coe : (((Nω : ℝ) : ℂ) * (Δt : ℂ)) = (T : ℂ) := by rw [← Complex.ofReal_mul, ← hT]
  have hqgrid_eq : (fun j : ZMod Nω ↦
      SpectralPod.duhamelSol A q₀ (fun s ↦ B *ᵥ f s + n (q s)) ((j.val : ℝ) * Δt)) = qGrid := by
    funext j; rw [← timeGrid_def, ← hq_duhamel]
  rw [hqgrid_eq, hT_coe] at hduhamel
  simpa only [qhat, R, resolventOp_def, ← hnhat_eq] using hduhamel

/-- **Exact spatial projection of the nonlinear frequency-domain Duhamel formula**: encoding
`qGrid` into SPOD coefficients yields the exact projected nonlinear system. -/
theorem spodEncoder_nonlinear_duhamel {Nω Nx Nf : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) {Δt T : ℝ}
    (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (q : ℝ → Fin Nx → ℂ) (hq : IsNonlinearODESol A B n q₀ f q)
    (nhat : ZMod Nω → Fin Nx → ℂ)
    (hn : ∀ t : ℝ, n (q t) =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • nhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1))))
    (k : ZMod Nω) :
    let qGrid : ZMod Nω → Fin Nx → ℂ := fun j ↦ q (timeGrid Δt j)
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    let nq : ZMod Nω → Fin Nx → ℂ := nlFreqFromGrid n (𝓕 qGrid)
    spodEncoder r W Ψ qGrid k =
      ((Ψ k)ᴴ * W * R k) *ᵥ (B *ᵥ fhat k + nq k) +
        ((Ψ k)ᴴ * W *
          ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
            (1 - NormedSpace.exp ((T : ℂ) • A)))) *ᵥ
            (q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l + nq l)) := by
  intro qGrid R nq
  obtain ⟨_, hqhat⟩ :=
    dft_nonlinear_duhamel_of_harmonic A B n hΔt hT q₀ fhat f hf q hq nhat hn hRes hGeom
  rw [spodEncoder_apply, hqhat k, Matrix.mulVec_add, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, qGrid, R, nq]

/-- Repaired spatially reduced nonlinear SSOP right-hand side (with $W$-weighted initial condition
$\Phi^* W q_0$, $N_\omega^{-1}$ scaling, and minus sign on the summed nonlinear transient term):
$$E_k \hat{f}_k + \Psi_k^* W R_k \hat{n}_k + H_k \Bigl(\Phi^* W q_0 -
\frac{1}{N_\omega} \sum_l J_l \hat{f}_l -
\frac{1}{N_\omega} \sum_l \Phi^* W R_l \hat{n}_l\Bigr).$$ -/
noncomputable def nonlinearSpatialSSOP {Nω Nx Nf p1 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (nhat : ZMod Nω → Fin Nx → ℂ) (k : ZMod Nω) : Fin rk → ℂ :=
  Ek *ᵥ fhat k + (Ψkᴴ * W * R k) *ᵥ nhat k +
    Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, (Φᴴ * W * R l) *ᵥ nhat l)

/-- Definitional formula for `Papers.arxiv_2411_13531.nonlinearSpatialSSOP`. -/
theorem nonlinearSpatialSSOP_def {Nω Nx Nf p1 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (nhat : ZMod Nω → Fin Nx → ℂ) (k : ZMod Nω) :
    nonlinearSpatialSSOP W Φ Ψk R Ek Hk J q₀ fhat nhat k =
      Ek *ᵥ fhat k + (Ψkᴴ * W * R k) *ᵥ nhat k +
        Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
          (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, (Φᴴ * W * R l) *ᵥ nhat l) := rfl

@[simp, grind =]
theorem nonlinearSpatialSSOP_apply {Nω Nx Nf p1 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (nhat : ZMod Nω → Fin Nx → ℂ) (k : ZMod Nω) :
    nonlinearSpatialSSOP W Φ Ψk R Ek Hk J q₀ fhat nhat k =
      Ek *ᵥ fhat k + (Ψkᴴ * W * R k) *ᵥ nhat k +
        Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
          (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, (Φᴴ * W * R l) *ᵥ nhat l) := rfl

/-- When the nonlinear forcing vanishes (`nhat = 0`),
`Papers.arxiv_2411_13531.nonlinearSpatialSSOP` reduces
identically to `Papers.arxiv_2411_13531.linearSSOP`. -/
theorem nonlinearSpatialSSOP_zero_nonlinearity {Nω Nx Nf p1 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (k : ZMod Nω) :
    nonlinearSpatialSSOP W Φ Ψk R Ek Hk J q₀ fhat 0 k = linearSSOP W Φ Ek Hk J q₀ fhat k := by
  simp [nonlinearSpatialSSOP_apply, linearSSOP_apply]

/-- **Exact consistency of `Papers.arxiv_2411_13531.nonlinearSpatialSSOP` (truncated SPOD rank
`r k ≤ Nx`)**:
when `Φ` and `Ψfull` are $W$-orthonormal of rank `Nx`, `Ψ k` consists of the first `r k` columns
of `Ψfull`, every Gram matrix $G_l^* W G_l$ is invertible, and $\mathrm{col}(B) \subseteq
\mathrm{col}(G_l)$ at every frequency `l`, `Papers.arxiv_2411_13531.nonlinearSpatialSSOP` agrees
identically with the exact spatial projection (and recovers `spodEncoder` of any nonlinear ODE
trajectory whose harmonic nonlinearity is `nhat`). -/
theorem nonlinearSpatialSSOP_eq_exact_of_subspace_trunc {Nω Nx Nf : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (Φ : Matrix (Fin Nx) (Fin Nx) ℂ)
    (hΦ : Matrix.IsWOrthonormal W Φ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nx) ℂ) (hΨfull : Matrix.IsWOrthonormal W Ψfull)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ) (Δt T : ℝ) (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (q : ℝ → Fin Nx → ℂ) (hq : IsNonlinearODESol A B n q₀ f q)
    (nhat : ZMod Nω → Fin Nx → ℂ)
    (hn : ∀ t : ℝ, n (q t) =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • nhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1))))
    (hG : ∀ l : ZMod Nω,
      IsUnit ((resolventResidualData A (spodFreq Nω T) Qhat l)ᴴ * W *
        resolventResidualData A (spodFreq Nω T) Qhat l))
    (hcolB : ∀ l : ZMod Nω, ∀ j : Fin Nf,
      B.col j ∈ LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat l).mulVecLin)
    (k : ZMod Nω) (hr : r k ≤ Nx)
    (hΨk : ∀ i (m : Fin (r k)), Ψ k i m = Ψfull i (Fin.castLE hr m)) :
    let G : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventResidualData A (spodFreq Nω T) Qhat
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    let qGrid : ZMod Nω → Fin Nx → ℂ := fun j ↦ q (timeGrid Δt j)
    let Ek := ssopE W (Ψ k) (Qhat k) (G k) B
    let Hk := ssopH W A Ψfull Φ (r k) Δt T (spodFreq Nω T k)
    let J := fun l : ZMod Nω ↦ ssopJ W Φ (Qhat l) (G l) B
    nonlinearSpatialSSOP W Φ (Ψ k) R Ek Hk J q₀ fhat (nlFreqFromGrid n (𝓕 qGrid)) k =
      spodEncoder r W Ψ qGrid k := by
  intro G R qGrid Ek Hk J
  have hE : Ek = (Ψ k)ᴴ * W * R k * B :=
    ssopE_eq_exact_of_mem_col W A (Ψ k) (spodFreq Nω T) Qhat B k (hRes k) (hG k) (hcolB k)
  have hJl (l : ZMod Nω) : J l = Φᴴ * W * R l * B :=
    ssopJ_eq_exact_of_mem_col W A Φ (spodFreq Nω T) Qhat B l (hRes l) (hG l) (hcolB l)
  have hH : Hk = (Ψ k)ᴴ * W *
      ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
        (1 - NormedSpace.exp ((T : ℂ) • A))) * Φ :=
    ssopH_eq_exact_of_full_orthonormal hr W A Ψfull hΨfull (Ψ k) hΨk Φ Δt T (spodFreq Nω T k)
      (hGeom k)
  have hΦproj : Φ * (Φᴴ * W) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.wOrthProj_def]; exact hΦ.wOrthProj_eq_one_of_card_eq rfl
  let nq := nlFreqFromGrid n (𝓕 qGrid)
  have hvec : Φ *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
        (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, (Φᴴ * W * R l) *ᵥ nq l) =
      q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l + nq l) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hq0 : Φ *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀)) = q₀ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hΦproj, Matrix.one_mulVec]
    have hsumB (l : ZMod Nω) : Φ *ᵥ (J l *ᵥ fhat l) = R l *ᵥ (B *ᵥ fhat l) := by
      rw [hJl l, Matrix.mulVec_mulVec]
      calc (Φ * (Φᴴ * W * R l * B)) *ᵥ fhat l
          = ((Φ * (Φᴴ * W)) * R l * B) *ᵥ fhat l := by simp only [Matrix.mul_assoc]
        _ = R l *ᵥ (B *ᵥ fhat l) := by rw [hΦproj, Matrix.one_mul, Matrix.mulVec_mulVec]
    have hsumN (l : ZMod Nω) : Φ *ᵥ ((Φᴴ * W * R l) *ᵥ nq l) = R l *ᵥ nq l := by
      rw [Matrix.mulVec_mulVec]
      calc (Φ * (Φᴴ * W * R l)) *ᵥ nq l
          = ((Φ * (Φᴴ * W)) * R l) *ᵥ nq l := by simp only [Matrix.mul_assoc]
        _ = R l *ᵥ nq l := by rw [hΦproj, Matrix.one_mul]
    rw [hq0, Finset.sum_congr rfl fun l _ ↦ hsumB l, Finset.sum_congr rfl fun l _ ↦ hsumN l]
    have hcomb : (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l + nq l) =
        (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l) +
          (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ nq l := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      exact congrArg ((Nω : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun l _ ↦ Matrix.mulVec_add _ _ _)
    rw [hcomb]; abel
  have hH_app : Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
        (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, (Φᴴ * W * R l) *ᵥ nq l) =
      ((Ψ k)ᴴ * W *
        ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
          (1 - NormedSpace.exp ((T : ℂ) • A)))) *ᵥ
          (q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l + nq l)) := by
    rw [hH, ← Matrix.mulVec_mulVec, hvec]
  rw [nonlinearSpatialSSOP_apply, hE, hH_app,
    spodEncoder_nonlinear_duhamel r W A Ψ B n hΔt hT q₀ fhat f hf q hq nhat hn hRes hGeom k]
  have hsplit_first :
      ((Ψ k)ᴴ * W * R k * B) *ᵥ fhat k + ((Ψ k)ᴴ * W * R k) *ᵥ nq k =
        ((Ψ k)ᴴ * W * R k) *ᵥ (B *ᵥ fhat k + nq k) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [hsplit_first]

/-- **Exact consistency of `Papers.arxiv_2411_13531.nonlinearSpatialSSOP` (`rk = p1 = Nd = Nx`)**:
full-rank
specialization recovering `Papers.arxiv_2411_13531.spodEncoder` of the nonlinear ODE trajectory
identically. -/
theorem nonlinearSpatialSSOP_eq_exact_of_full_subspace {Nω Nx Nf : ℕ} [NeZero Nω]
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (Φ : Matrix (Fin Nx) (Fin Nx) ℂ)
    (hΦ : Matrix.IsWOrthonormal W Φ) (Ψ : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nx) ℂ) (hΨfull : Matrix.IsWOrthonormal W Ψfull)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ) (Δt T : ℝ) (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (q : ℝ → Fin Nx → ℂ) (hq : IsNonlinearODESol A B n q₀ f q)
    (nhat : ZMod Nω → Fin Nx → ℂ)
    (hn : ∀ t : ℝ, n (q t) =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • nhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1))))
    (hG : ∀ l : ZMod Nω,
      IsUnit ((resolventResidualData A (spodFreq Nω T) Qhat l)ᴴ * W *
        resolventResidualData A (spodFreq Nω T) Qhat l))
    (hcolB : ∀ l : ZMod Nω, ∀ j : Fin Nf,
      B.col j ∈ LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat l).mulVecLin)
    (k : ZMod Nω) (hΨk : Ψ k = Ψfull) :
    let G : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventResidualData A (spodFreq Nω T) Qhat
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    let qGrid : ZMod Nω → Fin Nx → ℂ := fun j ↦ q (timeGrid Δt j)
    let Ek := ssopE W (Ψ k) (Qhat k) (G k) B
    let Hk := ssopH W A Ψfull Φ Nx Δt T (spodFreq Nω T k)
    let J := fun l : ZMod Nω ↦ ssopJ W Φ (Qhat l) (G l) B
    nonlinearSpatialSSOP W Φ (Ψ k) R Ek Hk J q₀ fhat (nlFreqFromGrid n (𝓕 qGrid)) k =
      spodEncoder (fun _ ↦ Nx) W Ψ qGrid k :=
  nonlinearSpatialSSOP_eq_exact_of_subspace_trunc (fun _ ↦ Nx) W A B n Φ hΦ Ψ Ψfull hΨfull Qhat
    Δt T hΔt hT q₀ fhat f hf q hq nhat hn hRes hGeom hG hcolB k le_rfl
    fun i m ↦ by simp [hΨk]

end FrequencyDomainNonlinear

/-! ### 4. Nontrivial `Fin 2` Witnesses and Source Discrepancy Verifications -/

section Witnesses

private lemma complex_diag_one_four_posDef : (Matrix.diagonal ![(1 : ℂ), 4]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

private lemma isWOrthonormal_diag_one_half :
    Matrix.IsWOrthonormal (Matrix.diagonal ![(1 : ℂ), 4]) (Matrix.diagonal ![(1 : ℂ), 1 / 2]) := by
  rw [Matrix.isWOrthonormal_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num

private lemma neg_one_transient_fin_two :
    (1 - NormedSpace.exp (((1 : ℝ) : ℂ) • ((-1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * spodFreq 2 2 0) • 1)))⁻¹ *
      (1 - NormedSpace.exp (((2 : ℝ) : ℂ) • (-1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      (1 + Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA1 : ((1 : ℝ) : ℂ) • ((-1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * spodFreq 2 2 0) • 1) = Matrix.diagonal (fun _ ↦ (-1 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA2 : ((2 : ℝ) : ℂ) • (-1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun _ ↦ (-2 : ℂ)) := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hne : 1 - Complex.exp (-1) ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    rw [Complex.norm_exp, show (-1 : ℂ).re = -1 from rfl, norm_one] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hexp_fn (c : ℂ) : NormedSpace.exp (fun _ : Fin 2 ↦ c) = fun _ ↦ Complex.exp c := by
    ext _; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have halg : (1 - Complex.exp (-1))⁻¹ * (1 - Complex.exp (-2)) = 1 + Complex.exp (-1) := by
    have hexp2 : Complex.exp (-2) = Complex.exp (-1) * Complex.exp (-1) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hexp2]; field_simp [hne]; ring
  rw [hA1, hA2, Matrix.exp_diagonal, Matrix.exp_diagonal, hexp_fn (-1), hexp_fn (-2)]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal (fun _ ↦ Complex.exp (-1)))⁻¹ =
      ((1 - Complex.exp (-1))⁻¹) • 1 := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hne])
  rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, halg]

/-- **Nontrivial `Fin 2` joint witness**: on `W = diag(1, 4)` with unstable upper-triangular
matrix `A_unst = [[1, 1], [0, 2]]` and spectral shift `α = 3` (strictly right of `spectrum ℂ A`),
all eigenvalues of `A_unst - 3 • 1` have negative real part, every shifted resolvent and geometric
step operator is a unit, the shifted nonlinear ODE holds on an explicit trajectory, and the exact
nonlinear Duhamel equation and spatial reduction
`Papers.arxiv_2411_13531.nonlinearSpatialSSOP` hold simultaneously on the damped system. -/
theorem nonlinearFormulation_joint_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A_unst : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then 0 else 2)
    let A_stab : Matrix (Fin 2) (Fin 2) ℂ := A_unst - (3 : ℂ) • 1
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let n : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v ↦ ![-(v 0) * Complex.normSq (v 0), 0]
    (∀ μ ∈ spectrum ℂ A_unst, μ.re < (3 : ℂ).re) ∧
      (∀ ν ∈ spectrum ℂ A_stab, ν.re < 0) ∧
      (∀ ω : ℝ, IsUnit ((Complex.I * ω) • 1 - A_stab)) ∧
      (∀ ω : ℝ, IsUnit (1 - NormedSpace.exp ((1 : ℂ) • (A_stab - (Complex.I * ω) • 1)))) ∧
      (IsNonlinearODESol (-1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
        n ![1, 0] 0 (fun _ ↦ ![0, 0]) → False) ∧
      (let q₀ : Fin 2 → ℂ := ![1, 0]
       let fhat : ZMod 2 → Fin 2 → ℂ := fun _ ↦ 0
       let q : ℝ → Fin 2 → ℂ := fun _ ↦ ![1, 0]
       let nhat : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![2, 0] else 0
       let A : Matrix (Fin 2) (Fin 2) ℂ := -1
       let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
       let G : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventResidualData A (spodFreq 2 2) Qhat
       let R : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventOp A (spodFreq 2 2)
       IsNonlinearODESol A (1 : Matrix (Fin 2) (Fin 2) ℂ)
         (fun v ↦ ![Complex.normSq (v 0), 0]) q₀ 0 q ∧
         nonlinearSpatialSSOP W Φ Φ R (ssopE W Φ (Qhat 0) (G 0) 1)
           (ssopH W A Φ Φ 2 1 2 (spodFreq 2 2 0))
           (fun l ↦ ssopJ W Φ (Qhat l) (G l) 1) q₀ fhat
           (nlFreqFromGrid (fun v ↦ ![Complex.normSq (v 0), 0]) (𝓕 fun j ↦ q (timeGrid 1 j))) 0 =
           spodEncoder (fun _ : ZMod 2 ↦ 2) W (fun _ ↦ Φ) (fun j ↦ q (timeGrid 1 j)) 0 ∧
         nhat 0 = ![2, 0]) := by
  extract_lets W A_unst A_stab Φ n q₀ fhat q nhat A Qhat G R
  have hspec : ∀ μ ∈ spectrum ℂ A_unst, μ.re < (3 : ℂ).re := by
    intro μ hμ
    have hdet0 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A_unst).det = 0 := by
      by_contra hne
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      exact hμ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    rw [Matrix.det_fin_two] at hdet0
    have h01 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A_unst) 1 0 = 0 := by simp [A_unst]
    have h00 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A_unst) 0 0 = μ - 1 := by simp [A_unst]
    have h11 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A_unst) 1 1 = μ - 2 := by simp [A_unst]
    rw [h01, h00, h11, mul_zero, sub_zero, mul_eq_zero] at hdet0
    rcases hdet0 with h1 | h2
    · rw [sub_eq_zero.mp h1]; norm_num
    · rw [sub_eq_zero.mp h2]; norm_num
  have hfalse : IsNonlinearODESol (-1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      n ![1, 0] 0 (fun _ ↦ ![0, 0]) → False := fun ⟨hq0, _⟩ ↦ by
    have h0 := congr_fun hq0 0; simp at h0
  refine ⟨hspec,
    fun ν hν ↦ re_lt_zero_of_mem_spectrum_sub_of_lt A_unst hspec hν,
    fun ω ↦ isUnit_resolvent_of_spectral_shift A_unst hspec ω,
    fun ω ↦ isUnit_one_sub_exp_of_spectral_shift A_unst hspec one_pos ω,
    hfalse, ?_⟩
  have hq : IsNonlinearODESol A (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (fun v ↦ ![Complex.normSq (v 0), 0]) q₀ 0 q := by
    refine ⟨rfl, fun t ↦ ?_⟩
    have hzero : A *ᵥ q t + (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (0 : ℝ → Fin 2 → ℂ) t +
        (fun v : Fin 2 → ℂ ↦ ![(Complex.normSq (v 0) : ℂ), 0]) (q t) = 0 := by
      ext i; fin_cases i <;> simp [A, q, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hzero]; exact hasDerivAt_const t _
  have hRes : ∀ l : ZMod 2, IsUnit ((Complex.I * spodFreq 2 2 l) • 1 - A) := fun l ↦ by
    have heq : (Complex.I * spodFreq 2 2 l) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A =
        (Complex.I * spodFreq 2 2 l + 1) • 1 := by simp [A, add_smul]
    rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      isUnit_iff_ne_zero]
    exact pow_ne_zero 2 fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre
  have hGeom : ∀ k' : ZMod 2,
      IsUnit (1 - NormedSpace.exp ((1 : ℂ) • (A - (Complex.I * spodFreq 2 2 k') • 1))) := by
    have hspecA : ∀ μ ∈ spectrum ℂ A, μ.re < (0 : ℂ).re := fun μ hμ ↦ by
      have h0 : ∀ ν ∈ spectrum ℂ (0 : Matrix (Fin 2) (Fin 2) ℂ), ν.re < (1 : ℂ).re := by
        intro ν hν
        have hzero := spectrum.scalar_eq (𝕜 := ℂ) (0 : ℂ) (A := Matrix (Fin 2) (Fin 2) ℂ)
        simp only [map_zero] at hzero
        have heq : ν = 0 := by simpa [hzero] using hν
        rw [heq]; norm_num
      have hlt := re_lt_zero_of_mem_spectrum_sub_of_lt (0 : Matrix (Fin 2) (Fin 2) ℂ) h0
        (by simpa [A] using hμ)
      simpa using hlt
    intro k'
    simpa [A] using isUnit_one_sub_exp_of_spectral_shift A hspecA one_pos (spodFreq 2 2 k')
  have hG : ∀ l : ZMod 2, IsUnit ((G l)ᴴ * W * G l) := fun l ↦ by
    have hunit : IsUnit (G l) := by
      rw [show G l = ((Complex.I * spodFreq 2 2 l) • 1 - A) * Qhat l from
        resolventResidualData_def A (spodFreq 2 2) Qhat l, show Qhat l = 1 from rfl, Matrix.mul_one]
      exact hRes l
    refine Matrix.isUnit_conjTranspose_mul_mul_of_injective complex_diag_one_four_posDef ?_
    obtain ⟨u, hu⟩ := hunit
    intro x y hxy
    have hinv : (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * G l = 1 := by
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using
      congrArg ((↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ·) hxy
  have hcolB : ∀ l : ZMod 2, ∀ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ).col j ∈
      LinearMap.range (G l).mulVecLin := fun l j ↦ by
    have hunit : IsUnit (G l) := by
      rw [show G l = ((Complex.I * spodFreq 2 2 l) • 1 - A) * Qhat l from
        resolventResidualData_def A (spodFreq 2 2) Qhat l, show Qhat l = 1 from rfl, Matrix.mul_one]
      exact hRes l
    obtain ⟨u, hu⟩ := hunit
    refine ⟨(↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).col j, ?_⟩
    change G l *ᵥ (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).col j =
      (1 : Matrix (Fin 2) (Fin 2) ℂ).col j
    have hinv : G l * (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext i
    have hcol_eq : (G l *ᵥ (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).col j) i =
        (G l * (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply]
    rw [hcol_eq, hinv]; rfl
  have hn : ∀ t : ℝ, (fun v : Fin 2 → ℂ ↦ ![(Complex.normSq (v 0) : ℂ), 0]) (q t) =
      (2 : ℂ)⁻¹ • ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * t) • nhat l := by
    intro t
    have hsum : ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * t) • nhat l = ![2, 0] := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [nhat, show (1 : ZMod 2) ≠ 0 by decide]
    rw [hsum]
    ext i; fin_cases i <;> simp [q]
  refine ⟨hq, ?_, rfl⟩
  exact nonlinearSpatialSSOP_eq_exact_of_full_subspace W A 1 (fun v ↦ ![Complex.normSq (v 0), 0])
    Φ isWOrthonormal_diag_one_half (fun _ ↦ Φ) Φ isWOrthonormal_diag_one_half Qhat 1 2 one_pos
    (by norm_num) q₀ fhat 0 (fun _ ↦ by simp [fhat]) q hq nhat hn hRes hGeom hG hcolB 0 rfl

/-- **Discrepancy witness for spatially reduced nonlinear SSOP**:
on $W = \mathrm{diag}(1, 4)$, $A = -I_2$, $N_\omega = 2, \Delta t = 1, T = 2$, $q_0 = 0$,
$\hat{f} = 0$, full $W$-orthonormal $\Phi = \Psi_k = \mathrm{diag}(1, 1/2)$, and
$\hat{n}_0 = [1, 0], \hat{n}_1 = 0$, evaluating the unsummed transient expression
$+\Phi^* W R_1 \hat{n}_1 = 0$ at $k = 1$ gives $0$, whereas the exact formula
`Papers.arxiv_2411_13531.nonlinearSpatialSSOP` equals $H_1 (-\frac{1}{2} \Phi^* W R_0 \hat{n}_0)
\neq 0$. -/
theorem nonlinearSpatialSSOP_line464_discrepancy :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let R : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventOp A (spodFreq 2 2)
    let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let G : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventResidualData A (spodFreq 2 2) Qhat
    let Ek : Matrix (Fin 2) (Fin 2) ℂ := ssopE W Φ (Qhat 1) (G 1) 1
    let Hk : Matrix (Fin 2) (Fin 2) ℂ := ssopH W A Φ Φ 2 1 2 (spodFreq 2 2 1)
    let J : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦ ssopJ W Φ (Qhat l) (G l) 1
    let q₀ : Fin 2 → ℂ := 0
    let fhat : ZMod 2 → Fin 2 → ℂ := 0
    let nhat : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 0] else 0
    let rhs_line464 : Fin 2 → ℂ :=
      Ek *ᵥ fhat 1 + (Φᴴ * W * R 1) *ᵥ nhat 1 +
        Hk *ᵥ (Φᴴ *ᵥ q₀ - ∑ l : ZMod 2, J l *ᵥ fhat l + (Φᴴ * W * R 1) *ᵥ nhat 1)
    rhs_line464 ≠ nonlinearSpatialSSOP W Φ Φ R Ek Hk J q₀ fhat nhat 1 := by
  extract_lets W A Φ R Qhat G Ek Hk J q₀ fhat nhat rhs_line464
  have hrhs : rhs_line464 = 0 := by
    simp [rhs_line464, fhat, q₀, nhat, show (1 : ZMod 2) ≠ 0 by decide]
  have hsp1 : spodFreq 2 2 (1 : ZMod 2) = -Real.pi := by
    rw [spodFreq_def, show (1 : ZMod 2).val = 1 by decide]
    norm_num; ring
  have hgal : ssopGalerkinA W A Φ = -1 := by
    rw [ssopGalerkinA_def, show A = -1 from rfl]
    calc Φᴴ * W * (-1) * Φ = -(Φᴴ * W * Φ) := by simp
      _ = -1 := by
          dsimp only [Φ, W]
          rw [Matrix.isWOrthonormal_iff.mp isWOrthonormal_diag_one_half]
  have hA1 : ((1 : ℝ) : ℂ) • (ssopGalerkinA W A Φ -
      (Complex.I * spodFreq 2 2 (1 : ZMod 2)) • 1) =
      Matrix.diagonal (fun _ ↦ (-1 + Complex.I * Real.pi : ℂ)) := by
    rw [hgal, hsp1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, mul_neg]
  have hA2 : ((2 : ℝ) : ℂ) • ssopGalerkinA W A Φ = Matrix.diagonal (fun _ ↦ (-2 : ℂ)) := by
    rw [hgal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexp_fn (c : ℂ) : NormedSpace.exp (fun _ : Fin 2 ↦ c) = fun _ ↦ Complex.exp c := by
    ext _; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have hexp_pi : Complex.exp (-1 + Complex.I * Real.pi) = -Complex.exp (-1) := by
    rw [Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hH1 : Hk = (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hne : 1 + Complex.exp (-1) ≠ 0 := by
      have hpos : 0 < 1 + Real.exp (-1) := by positivity
      intro h0
      have hre := congrArg Complex.re h0
      rw [Complex.add_re, Complex.one_re, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
        Complex.exp_ofReal_re, Complex.zero_re] at hre
      linarith
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.diagonal (fun _ ↦ -Complex.exp (-1)))⁻¹ = ((1 + Complex.exp (-1))⁻¹) • 1 :=
      Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, sub_neg_eq_add, mul_inv_cancel₀ hne])
    have halg : (1 + Complex.exp (-1))⁻¹ * (1 - Complex.exp (-2)) = 1 - Complex.exp (-1) := by
      have hexp2 : Complex.exp (-2) = Complex.exp (-1) * Complex.exp (-1) := by
        rw [← Complex.exp_add]; ring_nf
      rw [hexp2]; field_simp [hne]; ring
    have hΦ : Φᴴ * W * Φ = 1 := by
      dsimp only [Φ, W]; exact Matrix.isWOrthonormal_iff.mp isWOrthonormal_diag_one_half
    rw [show Hk = ssopH W A Φ Φ 2 1 2 (spodFreq 2 2 1) from rfl, ssopH_def, hA1, hA2,
      Matrix.exp_diagonal, Matrix.exp_diagonal, hexp_fn (-1 + Complex.I * Real.pi),
      hexp_fn (-2), ssopTruncP_self, Matrix.one_mul]
    simp_rw [hexp_pi]
    rw [h1]
    calc ((1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) * Φᴴ * W * Φ)
        = (1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
            (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) * (Φᴴ * W * Φ) := by
          simp only [Matrix.mul_assoc]
      _ = (1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
            (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) := by rw [hΦ, Matrix.mul_one]
      _ = (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, halg]
  have hR0 : R 0 = 1 := Matrix.inv_eq_right_inv (by simp [A])
  have hnl : nonlinearSpatialSSOP W Φ Φ R Ek Hk J q₀ fhat nhat 1 =
      -(2 : ℂ)⁻¹ • (Hk *ᵥ ![1, 0]) := by
    have hsum : ∑ l : ZMod 2, (Φᴴ * W * R l) *ᵥ nhat l = ![1, 0] := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [nhat, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, Matrix.mulVec_zero, add_zero,
        hR0, Matrix.mul_one]
      ext i; fin_cases i <;>
        simp [Φ, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hneg_vec : -(((2 : ℕ) : ℂ)⁻¹ • (![1, 0] : Fin 2 → ℂ)) = (-(2 : ℂ)⁻¹) • ![1, 0] := by
      ext i; fin_cases i <;> simp
    rw [nonlinearSpatialSSOP_apply, hsum]
    simp only [fhat, q₀, nhat, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply,
      Matrix.mulVec_zero, Finset.sum_const_zero, smul_zero, sub_zero, zero_sub, zero_add]
    rw [hneg_vec, Matrix.mulVec_smul, neg_smul]
  intro heq
  rw [hrhs, hnl, hH1] at heq
  have h0 := congr_fun heq 0
  simp only [Pi.zero_apply, Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
  rw [show -(2 : ℂ)⁻¹ = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by norm_num] at h0
  have hre := congrArg Complex.re h0
  have hexp_re : (Complex.exp (-1)).re = Real.exp (-1) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re]
  rw [Complex.zero_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, hexp_re] at hre
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- **Unscaled inverse-DFT nonlinearity witness**: for `Nω = 2, Δt = 1, T = 2` and constant mode
`a 0 = [1, 0], a 1 = 0`, omitting `Nω⁻¹` inside the nonlinearity decoding
`∑ l, Ψ_l a_l e^{iω_l t_j}` scales a cubic nonlinearity $n(q) = -q |q|^2$ by $2^3 = 8 \neq 1$, and
omitting `Nω⁻¹` in $n_{\mathrm{bad}}(t) = \sum_l \hat{n}_l e^{i\omega_l t}$ scales the Duhamel
frequency response by $2 \neq 1$. -/
theorem nonlinear_unscaled_idft_discrepancy :
    let Ψ : ∀ _ : ZMod 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let a : ∀ _ : ZMod 2, Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 0] else 0
    let n : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v ↦ ![-v 0 * Complex.normSq (v 0), 0]
    let nhat_line471 : Fin 2 → ℂ := 𝓕 (fun j : ZMod 2 ↦
      n (∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * timeGrid 1 j) • (Ψ l *ᵥ a l)))
      0
    nlFreqFromSpod (fun _ ↦ 2) Ψ 1 2 n a 0 ≠ nhat_line471 := by
  extract_lets Ψ a n nhat_line471
  have hdec (j : ZMod 2) : spodDecoder (fun _ ↦ 2) Ψ 1 2 a j = ![(1 / 2 : ℂ), 0] := by
    rw [spodDecoder_apply]
    have hsum : ∑ k : ZMod 2,
        Complex.exp (Complex.I * spodFreq 2 2 k * timeGrid 1 j) • (Ψ k *ᵥ a k) = ![1, 0] := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Ψ, a, show (1 : ZMod 2) ≠ 0 by decide]
    rw [hsum]; ext i; fin_cases i <;> simp
  have hbad_in (j : ZMod 2) :
      ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * timeGrid 1 j) • (Ψ l *ᵥ a l) =
        ![1, 0] := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [Ψ, a, show (1 : ZMod 2) ≠ 0 by decide]
  have hlhs : nlFreqFromSpod (fun _ ↦ 2) Ψ 1 2 n a 0 = ![(-1 / 4 : ℂ), 0] := by
    rw [nlFreqFromSpod_def]
    simp_rw [hdec]
    rw [ZMod.dft_apply, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ext i; fin_cases i <;> simp [n]; norm_num
  have hrhs : nhat_line471 = ![(-2 : ℂ), 0] := by
    dsimp only [nhat_line471]; simp_rw [hbad_in]
    rw [ZMod.dft_apply, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ext i; fin_cases i <;> simp [n]; norm_num
  intro heq
  rw [hlhs, hrhs] at heq
  have h0 := congr_fun heq 0; simp at h0; norm_num at h0

end Witnesses

end Papers.arxiv_2411_13531
