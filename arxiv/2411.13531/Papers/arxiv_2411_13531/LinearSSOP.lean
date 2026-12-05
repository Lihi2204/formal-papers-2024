module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.ModelReduction.SpectralPod.FrequencyDuhamel
public import Papers.arxiv_2411_13531.TrajectoryEncoding

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Linear Spectral Solution Operator Projection and Simulation Transient Evaluation

Formalization of Section 2 (§2.4), Appendix A, and Appendix C of Frame and Towne
(`arXiv:2411.13531`, 2025-10-30): exact frequency-domain Duhamel solution operators for linear
time-invariant (LTI) systems, resolvent subspace approximation, reduced linear SSOP operators with
exact full-subspace recovery, simulation-based transient operator evaluation, and concrete `Fin 2`
witnesses.

## Main declarations

- **Linear SSOP & exact-recovery consistency (§2.4 & Appendix A)**:
  `Papers.arxiv_2411_13531.ltiSolOp`, `Papers.arxiv_2411_13531.resolventOp`,
  `Papers.arxiv_2411_13531.dft_ltiSolOp`, `Papers.arxiv_2411_13531.spodEncoder_ltiSolOp`,
  `Papers.arxiv_2411_13531.spodEncoder_ltiSolOp_eq_stInner`,
  `Papers.arxiv_2411_13531.resolventResidualData`,
  `Papers.arxiv_2411_13531.qhat_eq_resolvent_mul_G`,
  `Papers.arxiv_2411_13531.resolvent_subspace_approx_eq_proj`,
  `Papers.arxiv_2411_13531.ssopE`, `Papers.arxiv_2411_13531.ssopJ`,
  `Papers.arxiv_2411_13531.ssopGalerkinA`, `Papers.arxiv_2411_13531.ssopTruncP`,
  `Papers.arxiv_2411_13531.ssopH`, `Papers.arxiv_2411_13531.linearSSOP`,
  `Papers.arxiv_2411_13531.linearSSOP_eq_exact_of_subspace_trunc`,
  `Papers.arxiv_2411_13531.linearSSOP_eq_exact_of_full_subspace`.
- **Simulation-based transient operator (Appendix C)**:
  `Papers.arxiv_2411_13531.simTransientMatrix`,
  `Papers.arxiv_2411_13531.simTransientMatrix_col_eq`,
  `Papers.arxiv_2411_13531.dft_unforced_transient_eq`,
  `Papers.arxiv_2411_13531.conjTranspose_mul_simTransientMatrix_eq`.
- **Witnesses & source discrepancy verifications**:
  `Papers.arxiv_2411_13531.linearSSOP_joint_witness_fin_two`,
  `Papers.arxiv_2411_13531.dft_ltiSolOp_unscaled_forcing_discrepancy`,
  `Papers.arxiv_2411_13531.linearSSOP_unweighted_q0_discrepancy`,
  `Papers.arxiv_2411_13531.appendix_a_integral_sign_discrepancy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- §2.4 & Appendix `\label{app:full_order_fd}` (lines 319–405, 922–952): `\eqref{eq:Lin:ipSSOP}`
  (`Papers.arxiv_2411_13531.spodEncoder_ltiSolOp_eq_stInner`), `\eqref{eq:Lin:solop}`
  (`Papers.arxiv_2411_13531.ltiSolOp`), `\eqref{eq:Lin:qhat(f,q0)}`
  (`Papers.arxiv_2411_13531.dft_ltiSolOp`), `\eqref{eq:Lin:a(f)_exact}`
  (`Papers.arxiv_2411_13531.spodEncoder_ltiSolOp`),
  `\eqref{eq:Lin:Gdef}`–`\eqref{eq:Lin:Raprx_proj}`
  (`Papers.arxiv_2411_13531.resolventResidualData`,
  `Papers.arxiv_2411_13531.qhat_eq_resolvent_mul_G`,
  `Papers.arxiv_2411_13531.resolvent_subspace_approx_eq_proj`),
  `\eqref{eq:Lin:Edef}`–`\eqref{eq:Lin:ROMfinal}`
  (`Papers.arxiv_2411_13531.ssopE`, `Papers.arxiv_2411_13531.ssopJ`,
  `Papers.arxiv_2411_13531.ssopGalerkinA`, `Papers.arxiv_2411_13531.ssopTruncP`,
  `Papers.arxiv_2411_13531.ssopH`, `Papers.arxiv_2411_13531.linearSSOP`,
  `Papers.arxiv_2411_13531.linearSSOP_eq_exact_of_full_subspace`).
- Appendix `\label{app:approxH}` (lines 1054–1070): `\eqref{eq:App_simul:op_dft}`
  (`Papers.arxiv_2411_13531.simTransientMatrix`,
  `Papers.arxiv_2411_13531.dft_unforced_transient_eq`,
  `Papers.arxiv_2411_13531.conjTranspose_mul_simTransientMatrix_eq`).

## Formalization Notes

- **Inverse DFT scaling of forcing (Section 2.4, line 349; Appendix A, line 927)**: under
  unnormalized `\eqref{eq:SPOD:DFT}`, assumption *(i)* omits $N_\omega^{-1}$ in
  $\mathbf{f}(t) = \frac{1}{N_\omega} \sum_{l=0}^{N_\omega-1} \hat{\mathbf{f}}_l
  e^{i\omega_l t}$ (restored on line 937; see `Papers.arxiv_2411_13531.dft_ltiSolOp`,
  `Papers.arxiv_2411_13531.dft_ltiSolOp_unscaled_forcing_discrepancy`).
- **Weight matrix in initial-condition projection (Section 2.4, lines 390 and 402)**:
  `\eqref{eq:Lin:ROMfinal}` writes $\mathbf{\Phi}^* \mathbf{q}_0$ instead of
  $\mathbf{\Phi}^* \mathbf{W} \mathbf{q}_0$
  (`Papers.arxiv_2411_13531.linearSSOP_unweighted_q0_discrepancy`);
  `Papers.arxiv_2411_13531.linearSSOP` restores $\mathbf{W}$.
- **Sign in Appendix A integral term (Appendix A, line 949)**: the displayed equation writes
  $+ \frac{1}{N_\omega}$ instead of $- \frac{1}{N_\omega}$ on the transient sum
  (`Papers.arxiv_2411_13531.appendix_a_integral_sign_discrepancy`).
-/

@[expose] public section

open NormedSpace PaperLib
open scoped BigOperators ComplexOrder Matrix MatrixOrder ZMod

namespace Papers.arxiv_2411_13531

/-! ### 3. Linear SSOP, Frequency-Domain Duhamel Formula, and Consistency (§2.4 & Appendix A) -/

section LinearSSOPSection

/-- Exact continuous-time LTI Duhamel solution operator $L[q_0, B f(t); t]$ for
$\dot{q} = A q + B f$, defined via `SpectralPod.duhamelSol`. -/
noncomputable def ltiSolOp {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ) (f : ℝ → Fin Nf → ℂ) (t : ℝ) :
    Fin Nx → ℂ := SpectralPod.duhamelSol A q₀ (fun s ↦ B *ᵥ f s) t
/-- Definitional formula for `Papers.arxiv_2411_13531.ltiSolOp`. -/
theorem ltiSolOp_def {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ) (f : ℝ → Fin Nf → ℂ) (t : ℝ) :
    ltiSolOp A B q₀ f t = SpectralPod.duhamelSol A q₀ (fun s ↦ B *ᵥ f s) t := rfl
@[simp, grind =] theorem ltiSolOp_zero {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ) (f : ℝ → Fin Nf → ℂ) :
    ltiSolOp A B q₀ f 0 = q₀ := by rw [ltiSolOp_def, SpectralPod.duhamelSol_zero]
@[simp, grind =] theorem ltiSolOp_zero_forcing {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ) (t : ℝ) :
    ltiSolOp A B q₀ 0 t = NormedSpace.exp ((t : ℂ) • A) *ᵥ q₀ := by
  rw [ltiSolOp_def]; change SpectralPod.duhamelSol A q₀ (fun _ ↦ B *ᵥ 0) t = _
  simp_rw [Matrix.mulVec_zero]; exact SpectralPod.duhamelSol_zero_forcing A q₀ t

/-- The LTI solution operator `Papers.arxiv_2411_13531.ltiSolOp A B q₀ f` solves $\dot{q} = A q +
B f$ everywhere
when `f` is continuous. -/
theorem hasDerivAt_ltiSolOp {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ) {f : ℝ → Fin Nf → ℂ}
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (ltiSolOp A B q₀ f) (A *ᵥ ltiSolOp A B q₀ f t + B *ᵥ f t) t :=
  SpectralPod.hasDerivAt_duhamelSol A q₀
    ((B.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.comp hf) t

/-- Any global solution of $q'(t) = A q(t) + B f(t)$ with $q(0) = q_0$ agrees with
`Papers.arxiv_2411_13531.ltiSolOp A B q₀ f`. -/
theorem eq_ltiSolOp_of_hasDerivAt {Nx Nf : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ) {f : ℝ → Fin Nf → ℂ}
    (hf : Continuous f) {q : ℝ → Fin Nx → ℂ} (hq0 : q 0 = q₀)
    (hq : ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + B *ᵥ f t) t) :
    q = ltiSolOp A B q₀ f :=
  SpectralPod.eq_duhamelSol_of_hasDerivAt A q₀
    ((B.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.comp hf) hq0 hq

/-- Resolvent operator $R_k = (i \omega_k I - A)^{-1}$ at frequency index `k`. -/
noncomputable def resolventOp {Nω Nx : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (k : ZMod Nω) : Matrix (Fin Nx) (Fin Nx) ℂ := ((Complex.I * ω k) • 1 - A)⁻¹
/-- Definitional formula for `Papers.arxiv_2411_13531.resolventOp`. -/
theorem resolventOp_def {Nω Nx : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (k : ZMod Nω) : resolventOp A ω k = ((Complex.I * ω k) • 1 - A)⁻¹ := rfl

/-- Left inverse identity $(i \omega_k I - A) R_k = I$ when $i \omega_k I - A$ is invertible. -/
theorem mul_resolventOp_eq_one {Nω Nx : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (k : ZMod Nω) (hRes : IsUnit ((Complex.I * ω k) • 1 - A)) :
    ((Complex.I * ω k) • 1 - A) * resolventOp A ω k = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRes)

/-- Right inverse identity $R_k (i \omega_k I - A) = I$ when $i \omega_k I - A$ is invertible. -/
theorem resolventOp_mul_eq_one {Nω Nx : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (k : ZMod Nω) (hRes : IsUnit ((Complex.I * ω k) • 1 - A)) :
    resolventOp A ω k * ((Complex.I * ω k) • 1 - A) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hRes)

/-- **Exact Frequency-Domain LTI DFT Formula**: for `[NeZero Nω]`, `0 < Δt`, `T = Nω * Δt`,
inverse-DFT forcing `f t = (Nω : ℂ)⁻¹ • ∑ l, exp (I * spodFreq Nω T l * t) • fhat l`, invertible
resolvents, and invertible geometric differences, the `k`-th DFT mode of
`Papers.arxiv_2411_13531.ltiSolOp A B q₀ f`
along `Papers.arxiv_2411_13531.timeGrid Δt` equals
$R_k B \hat{f}_k + (I - e^{(A - i\omega_k I)\Delta t})^{-1} (I - e^{AT})
(q_0 - N_\omega^{-1} \sum_l R_l B \hat{f}_l)$. -/
theorem dft_ltiSolOp {Nω Nx Nf : ℕ} [NeZero Nω] (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) (Δt T : ℝ) (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt)
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1))))
    (k : ZMod Nω) :
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    𝓕 (fun j : ZMod Nω ↦ ltiSolOp A B q₀ f (timeGrid Δt j)) k =
      R k *ᵥ (B *ᵥ fhat k) +
        ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
          (1 - NormedSpace.exp ((T : ℂ) • A))) *ᵥ
            (q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l)) := by
  have hg : ∀ t : ℝ, (fun s ↦ B *ᵥ f s) t =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω,
        Complex.exp (Complex.I * spodFreq Nω T l * t) • (B *ᵥ fhat l) := fun t ↦ by
    dsimp only; rw [hf t, Matrix.mulVec_smul, Matrix.mulVec_sum]
    exact congrArg ((Nω : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun l _ ↦ Matrix.mulVec_smul _ _ _)
  have hchar (l j : ZMod Nω) :
      Complex.exp (Complex.I * (spodFreq Nω T l : ℂ) * (((j.val : ℝ) : ℂ) * (Δt : ℂ))) =
        ZMod.stdAddChar (j * l) := by
    rw [← Complex.ofReal_mul]; exact exp_I_spodFreq_mul_timeGrid hΔt hT l j
  have hper (l : ZMod Nω) :
      Complex.exp (Complex.I * (spodFreq Nω T l : ℂ) * (((Nω : ℝ) : ℂ) * (Δt : ℂ))) = 1 := by
    rw [← Complex.ofReal_mul, ← hT]
    exact exp_I_spodFreq_mul_period Nω (hT ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne Nω))
      hΔt.ne') l
  have hduhamel := SpectralPod.dft_duhamelSol A Δt (spodFreq Nω T) hchar hper q₀
    (fun l ↦ B *ᵥ fhat l) (fun s ↦ B *ᵥ f s) hg hRes hGeom k
  have hT_coe : (((Nω : ℝ) : ℂ) * (Δt : ℂ)) = (T : ℂ) := by rw [← Complex.ofReal_mul, ← hT]
  simpa only [ltiSolOp_def, timeGrid_def, resolventOp_def, hT_coe] using hduhamel

/-- **Exact SPOD Coefficient Equation for LTI Systems**: applying
`Papers.arxiv_2411_13531.spodEncoder` to the LTI
trajectory `j ↦ ltiSolOp A B q₀ f (timeGrid Δt j)` reproduces the exact frequency-domain SPOD
coefficient formula. -/
theorem spodEncoder_ltiSolOp {Nω Nx Nf : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ) (Δt T : ℝ)
    (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1))))
    (k : ZMod Nω) :
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    spodEncoder r W Ψ (fun j : ZMod Nω ↦ ltiSolOp A B q₀ f (timeGrid Δt j)) k =
      ((Ψ k)ᴴ * W * R k * B) *ᵥ fhat k +
        ((Ψ k)ᴴ * W *
          ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
            (1 - NormedSpace.exp ((T : ℂ) • A)))) *ᵥ
            (q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ (B *ᵥ fhat l)) := by
  intro R
  rw [spodEncoder_apply, dft_ltiSolOp A B Δt T hΔt hT q₀ fhat f hf hRes hGeom k,
    Matrix.mulVec_add, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, R]

/-- Space-time inner product formulation of `Papers.arxiv_2411_13531.spodEncoder` on
`Papers.arxiv_2411_13531.ltiSolOp`. -/
theorem spodEncoder_ltiSolOp_eq_stInner {Nω Nx Nf : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ) {Δt T : ℝ}
    (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (f : ℝ → Fin Nf → ℂ)
    (k : ZMod Nω) (m : Fin (r k)) :
    spodEncoder r W Ψ (fun j : ZMod Nω ↦ ltiSolOp A B q₀ f (timeGrid Δt j)) k m =
      SpectralPod.stInner W (fun j : ZMod Nω ↦ ltiSolOp A B q₀ f (timeGrid Δt j))
        (fun j ↦ Complex.exp (Complex.I * spodFreq Nω T k * timeGrid Δt j) • (Ψ k).col m) :=
  spodEncoder_eq_stInner r W Ψ hΔt hT _ k m

/-- Resolvent residual data matrix $G_k = (i \omega_k I - A) \hat{Q}_k$. -/
def resolventResidualData {Nω Nx Nd : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (k : ZMod Nω) : Matrix (Fin Nx) (Fin Nd) ℂ :=
  ((Complex.I * ω k) • 1 - A) * Qhat k
/-- Definitional formula for `Papers.arxiv_2411_13531.resolventResidualData`. -/
theorem resolventResidualData_def {Nω Nx Nd : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (ω : ZMod Nω → ℝ) (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (k : ZMod Nω) :
    resolventResidualData A ω Qhat k = ((Complex.I * ω k) • 1 - A) * Qhat k := rfl

/-- Exact data factorization $\hat{Q}_k = R_k G_k$ whenever $i \omega_k I - A$ is invertible. -/
theorem qhat_eq_resolvent_mul_G {Nω Nx Nd : ℕ} (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (ω : ZMod Nω → ℝ) (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (k : ZMod Nω)
    (hRes : IsUnit ((Complex.I * ω k) • 1 - A)) :
    Qhat k = resolventOp A ω k * resolventResidualData A ω Qhat k := by
  rw [resolventResidualData_def, ← Matrix.mul_assoc, resolventOp_mul_eq_one A ω k hRes,
    Matrix.one_mul]

/-- **Resolvent subspace projection identity**: $\hat{Q}_k G_k^+ = R_k P_{G_k, W}$ whenever
$i \omega_k I - A$ is invertible. -/
theorem resolvent_subspace_approx_eq_proj {Nω Nx Nd : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (k : ZMod Nω)
    (hRes : IsUnit ((Complex.I * ω k) • 1 - A)) :
    Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k) =
      resolventOp A ω k * Matrix.wProj W (resolventResidualData A ω Qhat k) :=
  Matrix.mul_wPinv_eq_mul_wProj_of_eq_mul (qhat_eq_resolvent_mul_G A ω Qhat k hRes)

/-- Matrix-level exactness of $\hat{Q}_k G_k^+$ on $G_k$ whenever $i \omega_k I - A$ and
$G_k^* W G_k$ are invertible. -/
theorem resolvent_subspace_approx_mul_G_eq {Nω Nx Nd : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (k : ZMod Nω)
    (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k)) :
    (Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k)) *
        resolventResidualData A ω Qhat k = Qhat k :=
  Matrix.mul_wPinv_mul_eq_of_eq_mul hG (qhat_eq_resolvent_mul_G A ω Qhat k hRes)

/-- Exactness of $\hat{Q}_k G_k^+$ on every vector in $\mathrm{col}(G_k)$. -/
theorem resolvent_subspace_approx_mulVec_of_mem_range {Nω Nx Nd : ℕ}
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (k : ZMod Nω)
    (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k))
    {v : Fin Nx → ℂ} (hv : v ∈ LinearMap.range (resolventResidualData A ω Qhat k).mulVecLin) :
    (Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k)) *ᵥ v =
      resolventOp A ω k *ᵥ v := by
  rw [resolvent_subspace_approx_eq_proj W A ω Qhat k hRes, ← Matrix.mulVec_mulVec,
    Matrix.wProj_mulVec_eq_self_of_mem_range hG hv]

/-- Reduced forcing-to-SPOD operator $E_k = \Psi_k^* W \hat{Q}_k G_k^+ B$. -/
noncomputable def ssopE {Nx Nf Nd rk : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) : Matrix (Fin rk) (Fin Nf) ℂ :=
  Ψkᴴ * W * Qhatk * Matrix.wPinv W Gk * B
/-- Definitional formula for `Papers.arxiv_2411_13531.ssopE`. -/
theorem ssopE_def {Nx Nf Nd rk : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) :
    ssopE W Ψk Qhatk Gk B = Ψkᴴ * W * Qhatk * Matrix.wPinv W Gk * B := rfl

/-- Reduced forcing-to-intermediary-basis operator $J_k = \Phi^* W \hat{Q}_k G_k^+ B$. -/
noncomputable def ssopJ {Nx Nf Nd p1 : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) : Matrix (Fin p1) (Fin Nf) ℂ :=
  Φᴴ * W * Qhatk * Matrix.wPinv W Gk * B
/-- Definitional formula for `Papers.arxiv_2411_13531.ssopJ`. -/
theorem ssopJ_def {Nx Nf Nd p1 : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (B : Matrix (Fin Nx) (Fin Nf) ℂ) :
    ssopJ W Φ Qhatk Gk B = Φᴴ * W * Qhatk * Matrix.wPinv W Gk * B := rfl

private lemma wProj_mul_eq_self_of_col_mem_range {Nx Nf Nd : ℕ}
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} {G : Matrix (Fin Nx) (Fin Nd) ℂ}
    {B : Matrix (Fin Nx) (Fin Nf) ℂ} (hG : IsUnit (Gᴴ * W * G))
    (hcol : ∀ j : Fin Nf, B.col j ∈ LinearMap.range G.mulVecLin) :
    Matrix.wProj W G * B = B := by
  ext i j
  have hcol_eq : (Matrix.wProj W G * B).col j = Matrix.wProj W G *ᵥ B.col j := by
    ext a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
  exact congr_fun (hcol_eq.trans (Matrix.wProj_mulVec_eq_self_of_mem_range hG (hcol j))) i

/-- Exactness of `Papers.arxiv_2411_13531.ssopE` when $i \omega_k I - A$ and $G_k^* W G_k$ are
invertible and every
column of `B` lies in $\mathrm{col}(G_k)$. -/
theorem ssopE_eq_exact_of_mem_col {Nω Nx Nf Nd rk : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (k : ZMod Nω) (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k))
    (hcol : ∀ j : Fin Nf, B.col j ∈ LinearMap.range (resolventResidualData A ω Qhat k).mulVecLin) :
    ssopE W Ψk (Qhat k) (resolventResidualData A ω Qhat k) B =
      Ψkᴴ * W * resolventOp A ω k * B := by
  rw [ssopE_def]
  calc Ψkᴴ * W * Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k) * B
      = Ψkᴴ * W * (Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k)) * B := by
          simp only [Matrix.mul_assoc]
    _ = Ψkᴴ * W * resolventOp A ω k * (Matrix.wProj W (resolventResidualData A ω Qhat k) * B) := by
          rw [resolvent_subspace_approx_eq_proj W A ω Qhat k hRes]; simp only [Matrix.mul_assoc]
    _ = Ψkᴴ * W * resolventOp A ω k * B := by rw [wProj_mul_eq_self_of_col_mem_range hG hcol]

/-- Exactness of `Papers.arxiv_2411_13531.ssopJ` when $i \omega_k I - A$ and $G_k^* W G_k$ are
invertible and every
column of `B` lies in $\mathrm{col}(G_k)$. -/
theorem ssopJ_eq_exact_of_mem_col {Nω Nx Nf Nd p1 : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (k : ZMod Nω) (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k))
    (hcol : ∀ j : Fin Nf, B.col j ∈ LinearMap.range (resolventResidualData A ω Qhat k).mulVecLin) :
    ssopJ W Φ (Qhat k) (resolventResidualData A ω Qhat k) B =
      Φᴴ * W * resolventOp A ω k * B :=
  ssopE_eq_exact_of_mem_col W A Φ ω Qhat B k hRes hG hcol

/-- Galerkin reduced linear operator $\tilde{A} = \Psi_{\mathrm{full}}^* W A \Psi_{\mathrm{full}}$
in `Matrix (Fin Nd) (Fin Nd) ℂ`. -/
def ssopGalerkinA {Nx Nd : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nd) ℂ) : Matrix (Fin Nd) (Fin Nd) ℂ := Ψfullᴴ * W * A * Ψfull
/-- Definitional formula for `Papers.arxiv_2411_13531.ssopGalerkinA`. -/
theorem ssopGalerkinA_def {Nx Nd : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nd) ℂ) : ssopGalerkinA W A Ψfull = Ψfullᴴ * W * A * Ψfull := rfl

/-- Row-selection truncation matrix $P_k = [I_{r_k} \;\; 0] \in \mathbb{C}^{r_k \times N_d}$. -/
def ssopTruncP (rk Nd : ℕ) : Matrix (Fin rk) (Fin Nd) ℂ :=
  Matrix.of fun i : Fin rk ↦ fun j : Fin Nd ↦ if i.val = j.val then 1 else 0
/-- Definitional formula for `Papers.arxiv_2411_13531.ssopTruncP`. -/
theorem ssopTruncP_def (rk Nd : ℕ) :
    ssopTruncP rk Nd =
      Matrix.of fun i : Fin rk ↦ fun j : Fin Nd ↦ if i.val = j.val then 1 else 0 := rfl
@[simp, grind =] theorem ssopTruncP_apply (rk Nd : ℕ) (i : Fin rk) (j : Fin Nd) :
    ssopTruncP rk Nd i j = if i.val = j.val then 1 else 0 := rfl
@[simp] theorem ssopTruncP_self (Nx : ℕ) : ssopTruncP Nx Nx = 1 := by
  ext i j; simp [ssopTruncP_apply, Matrix.one_apply, Fin.ext_iff]

/-- Galerkin-approximated transient operator
$H_k = P_k (I - e^{(\tilde{A} - i \omega_k I)\Delta t})^{-1} (I - e^{\tilde{A} T})
\Psi_{\mathrm{full}}^* W \Phi$. -/
noncomputable def ssopH {Nx Nd p1 : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nd) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (rk : ℕ)
    (Δt T ωk : ℝ) : Matrix (Fin rk) (Fin p1) ℂ :=
  let Atilde := ssopGalerkinA W A Ψfull
  ssopTruncP rk Nd *
    (1 - NormedSpace.exp ((Δt : ℂ) • (Atilde - (Complex.I * ωk) • 1)))⁻¹ *
    (1 - NormedSpace.exp ((T : ℂ) • Atilde)) * Ψfullᴴ * W * Φ
/-- Definitional formula for `Papers.arxiv_2411_13531.ssopH`. -/
theorem ssopH_def {Nx Nd p1 : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nd) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (rk : ℕ)
    (Δt T ωk : ℝ) :
    ssopH W A Ψfull Φ rk Δt T ωk =
      ssopTruncP rk Nd *
        (1 - NormedSpace.exp ((Δt : ℂ) • (ssopGalerkinA W A Ψfull - (Complex.I * ωk) • 1)))⁻¹ *
        (1 - NormedSpace.exp ((T : ℂ) • ssopGalerkinA W A Ψfull)) * Ψfullᴴ * W * Φ := rfl

/-- **Exact Galerkin transient collapse**: when `Nd = Nx`, $\Psi_{\mathrm{full}}$ is
$W$-orthonormal, `rk ≤ Nx`, $\Psi_k$ matches the first `rk` columns of $\Psi_{\mathrm{full}}$, and
$I - e^{\Delta t (A - i \omega_k I)}$ is invertible, `Papers.arxiv_2411_13531.ssopH` equals the
exact projected
transient matrix $\Psi_k^* W (I - e^{\Delta t (A - i\omega_k I)})^{-1} (I - e^{T A}) \Phi$. -/
theorem ssopH_eq_exact_of_full_orthonormal {Nx p1 rk : ℕ} (hr : rk ≤ Nx)
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψfull : Matrix (Fin Nx) (Fin Nx) ℂ)
    (hΨfull : Matrix.IsWOrthonormal W Ψfull) (Ψk : Matrix (Fin Nx) (Fin rk) ℂ)
    (hΨk : ∀ i (m : Fin rk), Ψk i m = Ψfull i (Fin.castLE hr m))
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Δt T ωk : ℝ)
    (hGeom : IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * ωk) • 1)))) :
    ssopH W A Ψfull Φ rk Δt T ωk =
      Ψkᴴ * W *
        ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * ωk) • 1)))⁻¹ *
          (1 - NormedSpace.exp ((T : ℂ) • A))) * Φ := by
  have hQP : Ψfull * (Ψfullᴴ * W) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.wOrthProj_def]; exact hΨfull.wOrthProj_eq_one_of_card_eq rfl
  have hPQ : (Ψfullᴴ * W) * Ψfull = 1 := by
    simpa [Matrix.mul_assoc] using Matrix.isWOrthonormal_iff.mp hΨfull
  let U : (Matrix (Fin Nx) (Fin Nx) ℂ)ˣ := ⟨Ψfull, Ψfullᴴ * W, hQP, hPQ⟩
  have hexp_conj (c : ℂ) (M : Matrix (Fin Nx) (Fin Nx) ℂ) :
      NormedSpace.exp (c • (Ψfullᴴ * W * M * Ψfull)) =
        Ψfullᴴ * W * NormedSpace.exp (c • M) * Ψfull := by
    have hsmul : c • (Ψfullᴴ * W * M * Ψfull) = (↑U⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) * (c • M) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ) := by
      change c • (Ψfullᴴ * W * M * Ψfull) = (Ψfullᴴ * W) * (c • M) * Ψfull
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hsmul, Matrix.exp_units_conj']
    change (Ψfullᴴ * W) * NormedSpace.exp (c • M) * Ψfull = _
    simp only [Matrix.mul_assoc]
  have hAtilde_shift : ssopGalerkinA W A Ψfull - (Complex.I * ωk) • 1 =
      Ψfullᴴ * W * (A - (Complex.I * ωk) • 1) * Ψfull := by
    calc Ψfullᴴ * W * A * Ψfull - (Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ)
        = Ψfullᴴ * W * A * Ψfull - (Complex.I * ωk) • ((Ψfullᴴ * W) * Ψfull) := by rw [hPQ]
      _ = Ψfullᴴ * W * (A - (Complex.I * ωk) • 1) * Ψfull := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
  let X : Matrix (Fin Nx) (Fin Nx) ℂ := 1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * ωk) • 1))
  let Y : Matrix (Fin Nx) (Fin Nx) ℂ := 1 - NormedSpace.exp ((T : ℂ) • A)
  have hX_inv :
      (1 - NormedSpace.exp ((Δt : ℂ) • (ssopGalerkinA W A Ψfull - (Complex.I * ωk) • 1)))⁻¹ =
        (Ψfullᴴ * W) * X⁻¹ * Ψfull := by
    have hX_conj :
        1 - NormedSpace.exp ((Δt : ℂ) • (ssopGalerkinA W A Ψfull - (Complex.I * ωk) • 1)) =
          (Ψfullᴴ * W) * X * Ψfull := by
      rw [hAtilde_shift, hexp_conj]
      simp only [X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ, Matrix.mul_assoc]
    rw [hX_conj]; refine Matrix.inv_eq_right_inv ?_
    have hXdet : X * X⁻¹ = 1 :=
      Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det _).mp hGeom)
    calc ((Ψfullᴴ * W) * X * Ψfull) * ((Ψfullᴴ * W) * X⁻¹ * Ψfull)
        = (Ψfullᴴ * W) * X * (Ψfull * (Ψfullᴴ * W)) * X⁻¹ * Ψfull := by simp only [Matrix.mul_assoc]
      _ = (Ψfullᴴ * W) * (X * X⁻¹) * Ψfull := by
            rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXdet, Matrix.mul_one, hPQ]
  have hY_conj : 1 - NormedSpace.exp ((T : ℂ) • ssopGalerkinA W A Ψfull) =
      (Ψfullᴴ * W) * Y * Ψfull := by
    rw [ssopGalerkinA_def]
    calc 1 - NormedSpace.exp ((T : ℂ) • (Ψfullᴴ * W * A * Ψfull))
        = (Ψfullᴴ * W) * Ψfull - Ψfullᴴ * W * NormedSpace.exp ((T : ℂ) • A) * Ψfull := by
            rw [hPQ, hexp_conj]
      _ = (Ψfullᴴ * W) * Y * Ψfull := by
            simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hP_mul : ssopTruncP rk Nx * Ψfullᴴ = Ψkᴴ := by
    ext m a; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr m)]
    · simp [ssopTruncP_apply, hΨk a m]
    · intro l _ hl; simp [ssopTruncP_apply, show m.val ≠ l.val from fun h ↦ hl (Fin.ext h.symm)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [ssopH_def, hX_inv, hY_conj]
  calc ssopTruncP rk Nx * ((Ψfullᴴ * W) * X⁻¹ * Ψfull) * ((Ψfullᴴ * W) * Y * Ψfull) *
          Ψfullᴴ * W * Φ
      = (ssopTruncP rk Nx * Ψfullᴴ) * W * X⁻¹ * (Ψfull * (Ψfullᴴ * W)) * Y *
          (Ψfull * (Ψfullᴴ * W)) * Φ := by simp only [Matrix.mul_assoc]
    _ = Ψkᴴ * W * (X⁻¹ * Y) * Φ := by
          rw [hP_mul, hQP, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Linear SSOP reduced-order model equation with $W$-weighted initial-condition projection
$\Phi^* W q_0$:
$\tilde{a}_k = E_k \hat{f}_k + H_k (\Phi^* W q_0 - N_\omega^{-1} \sum_l J_l \hat{f}_l)$. -/
noncomputable def linearSSOP {Nω Nx Nf p1 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (k : ZMod Nω) : Fin rk → ℂ :=
  Ek *ᵥ fhat k + Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l)
/-- Definitional formula for `Papers.arxiv_2411_13531.linearSSOP`. -/
theorem linearSSOP_def {Nω Nx Nf p1 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (k : ZMod Nω) :
    linearSSOP W Φ Ek Hk J q₀ fhat k =
      Ek *ᵥ fhat k + Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l) := rfl
@[simp, grind =] theorem linearSSOP_apply {Nω Nx Nf p1 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (k : ZMod Nω) :
    linearSSOP W Φ Ek Hk J q₀ fhat k =
      Ek *ᵥ fhat k + Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l) := rfl

/-- **Exact-recovery consistency theorem (truncated SPOD rank `r k ≤ Nx`)**: when `Φ` (`p1 = Nx`)
and `Ψfull` (`Nd = Nx`) are $W$-orthonormal, `Ψ k` matches the first `r k` columns of `Ψfull`,
every Gram matrix $G_l^* W G_l$ is invertible, and $\mathrm{col}(B) \subseteq \mathrm{col}(G_l)$
at every frequency `l`, `Papers.arxiv_2411_13531.linearSSOP` recovers
`Papers.arxiv_2411_13531.spodEncoder` of the exact LTI trajectory
identically. -/
theorem linearSSOP_eq_exact_of_subspace_trunc {Nω Nx Nf : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (Φ : Matrix (Fin Nx) (Fin Nx) ℂ) (hΦ : Matrix.IsWOrthonormal W Φ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nx) ℂ) (hΨfull : Matrix.IsWOrthonormal W Ψfull)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ) (Δt T : ℝ) (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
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
    let Ek := ssopE W (Ψ k) (Qhat k) (G k) B
    let Hk := ssopH W A Ψfull Φ (r k) Δt T (spodFreq Nω T k)
    let J := fun l : ZMod Nω ↦ ssopJ W Φ (Qhat l) (G l) B
    linearSSOP W Φ Ek Hk J q₀ fhat k =
      spodEncoder r W Ψ (fun j : ZMod Nω ↦ ltiSolOp A B q₀ f (timeGrid Δt j)) k := by
  intro G Ek Hk J
  have hE : Ek = (Ψ k)ᴴ * W * resolventOp A (spodFreq Nω T) k * B :=
    ssopE_eq_exact_of_mem_col W A (Ψ k) (spodFreq Nω T) Qhat B k (hRes k) (hG k) (hcolB k)
  have hJl (l : ZMod Nω) : J l = Φᴴ * W * resolventOp A (spodFreq Nω T) l * B :=
    ssopJ_eq_exact_of_mem_col W A Φ (spodFreq Nω T) Qhat B l (hRes l) (hG l) (hcolB l)
  have hH : Hk = (Ψ k)ᴴ * W *
      ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
        (1 - NormedSpace.exp ((T : ℂ) • A))) * Φ :=
    ssopH_eq_exact_of_full_orthonormal hr W A Ψfull hΨfull (Ψ k) hΨk Φ Δt T (spodFreq Nω T k)
      (hGeom k)
  have hΦproj : Φ * (Φᴴ * W) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.wOrthProj_def]; exact hΦ.wOrthProj_eq_one_of_card_eq rfl
  have hvec : Φ *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l) =
      q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, resolventOp A (spodFreq Nω T) l *ᵥ (B *ᵥ fhat l) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have hq0 : Φ *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀)) = q₀ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hΦproj, Matrix.one_mulVec]
    have hsum (l : ZMod Nω) :
        Φ *ᵥ (J l *ᵥ fhat l) = resolventOp A (spodFreq Nω T) l *ᵥ (B *ᵥ fhat l) := by
      rw [hJl l, Matrix.mulVec_mulVec]
      calc (Φ * (Φᴴ * W * resolventOp A (spodFreq Nω T) l * B)) *ᵥ fhat l
          = ((Φ * (Φᴴ * W)) * resolventOp A (spodFreq Nω T) l * B) *ᵥ fhat l := by
              simp only [Matrix.mul_assoc]
        _ = resolventOp A (spodFreq Nω T) l *ᵥ (B *ᵥ fhat l) := by
              rw [hΦproj, Matrix.one_mul, Matrix.mulVec_mulVec]
    rw [hq0, Finset.sum_congr rfl fun l _ ↦ hsum l]
  have hH_app : Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l) =
      ((Ψ k)ᴴ * W *
        ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
          (1 - NormedSpace.exp ((T : ℂ) • A)))) *ᵥ
          (q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, resolventOp A (spodFreq Nω T) l *ᵥ (B *ᵥ fhat l)) := by
    rw [hH, ← Matrix.mulVec_mulVec, hvec]
  rw [linearSSOP_apply, hE, hH_app,
    spodEncoder_ltiSolOp r W Ψ A B Δt T hΔt hT q₀ fhat f hf hRes hGeom k]

/-- **Exact-recovery consistency theorem (`rk = p1 = Nd = Nx`)**: when all three subspace ranks
(`rk`, `p1`, `Nd`) equal `Nx`, `Φ` and `Ψfull` are $W$-orthonormal, `Ψ k = Ψfull`, every
Gram matrix $G_l^* W G_l$ is invertible, and $\mathrm{col}(B) \subseteq \mathrm{col}(G_l)$ at every
frequency `l`, `Papers.arxiv_2411_13531.linearSSOP` coincides identically with
`Papers.arxiv_2411_13531.spodEncoder` of the exact LTI
Duhamel trajectory. -/
theorem linearSSOP_eq_exact_of_full_subspace {Nω Nx Nf : ℕ} [NeZero Nω]
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (Φ : Matrix (Fin Nx) (Fin Nx) ℂ) (hΦ : Matrix.IsWOrthonormal W Φ)
    (Ψ : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nx) ℂ) (hΨfull : Matrix.IsWOrthonormal W Ψfull)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ) (Δt T : ℝ) (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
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
    let Ek := ssopE W (Ψ k) (Qhat k) (G k) B
    let Hk := ssopH W A Ψfull Φ Nx Δt T (spodFreq Nω T k)
    let J := fun l : ZMod Nω ↦ ssopJ W Φ (Qhat l) (G l) B
    linearSSOP W Φ Ek Hk J q₀ fhat k =
      spodEncoder (fun _ ↦ Nx) W Ψ (fun j : ZMod Nω ↦ ltiSolOp A B q₀ f (timeGrid Δt j)) k :=
  linearSSOP_eq_exact_of_subspace_trunc (fun _ ↦ Nx) W A B Φ hΦ Ψ Ψfull hΨfull Qhat Δt T hΔt
    hT q₀ fhat f hf hRes hGeom hG hcolB k le_rfl (fun i m ↦ by simp [hΨk])

end LinearSSOPSection

/-! ### 4. Simulation-Based Transient Operator Evaluation (Appendix C) -/

section SimulationTransient

/-- Simulation-based transient data matrix whose `l`-th column is the `k`-th DFT mode of the
unforced linear evolution `j ↦ exp (timeGrid Δt j • A) *ᵥ Φ.col l`. -/
noncomputable def simTransientMatrix {Nω Nx p1 : ℕ} [NeZero Nω]
    (A : Matrix (Fin Nx) (Fin Nx) ℂ) (Δt : ℝ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (k : ZMod Nω) : Matrix (Fin Nx) (Fin p1) ℂ :=
  Matrix.of fun i l ↦
    𝓕 (fun j : ZMod Nω ↦ NormedSpace.exp ((timeGrid Δt j : ℂ) • A) *ᵥ Φ.col l) k i
/-- Definitional formula for `Papers.arxiv_2411_13531.simTransientMatrix`. -/
theorem simTransientMatrix_def {Nω Nx p1 : ℕ} [NeZero Nω] (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (k : ZMod Nω) :
    simTransientMatrix A Δt Φ k =
      Matrix.of fun i l ↦
        𝓕 (fun j : ZMod Nω ↦ NormedSpace.exp ((timeGrid Δt j : ℂ) • A) *ᵥ Φ.col l) k i := rfl

/-- The `l`-th column of `Papers.arxiv_2411_13531.simTransientMatrix A Δt Φ k` is the `k`-th DFT
mode of the
unforced trajectory initialized at `Φ.col l`. -/
theorem simTransientMatrix_col_eq {Nω Nx p1 : ℕ} [NeZero Nω] (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (k : ZMod Nω) (l : Fin p1) :
    (simTransientMatrix A Δt Φ k).col l =
      𝓕 (fun j : ZMod Nω ↦ NormedSpace.exp ((timeGrid Δt j : ℂ) • A) *ᵥ Φ.col l) k := rfl

/-- Vector-level transient DFT identity:
$(I - e^{(A - i\omega_k I)\Delta t})^{-1} (I - e^{A T}) v_0 =
\mathrm{DFT}_k[e^{A t_{\mathcal{J}}} v_0]$. -/
theorem dft_unforced_transient_eq {Nω Nx : ℕ} [NeZero Nω] (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (v₀ : Fin Nx → ℂ) (k : ZMod Nω)
    (hGeom : IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))) :
    ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
        (1 - NormedSpace.exp ((T : ℂ) • A))) *ᵥ v₀ =
      𝓕 (fun j : ZMod Nω ↦ NormedSpace.exp ((timeGrid Δt j : ℂ) • A) *ᵥ v₀) k := by
  have hchar (m j : ZMod Nω) :
      Complex.exp (Complex.I * (spodFreq Nω T m : ℂ) * (((j.val : ℝ) : ℂ) * (Δt : ℂ))) =
        ZMod.stdAddChar (j * m) := by
    rw [← Complex.ofReal_mul]; exact exp_I_spodFreq_mul_timeGrid hΔt hT m j
  have hper (m : ZMod Nω) :
      Complex.exp (Complex.I * (spodFreq Nω T m : ℂ) * (((Nω : ℝ) : ℂ) * (Δt : ℂ))) = 1 := by
    rw [← Complex.ofReal_mul, ← hT]
    exact exp_I_spodFreq_mul_period Nω (hT ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne Nω))
      hΔt.ne') m
  have hdft := SpectralPod.dft_exp_smul_mulVec A Δt (spodFreq Nω T) hchar hper v₀ k hGeom
  have hT_coe : (((Nω : ℝ) : ℂ) * (Δt : ℂ)) = (T : ℂ) := by rw [← Complex.ofReal_mul, ← hT]
  have hfun : (fun j : ZMod Nω ↦ NormedSpace.exp ((((j.val : ℝ) : ℂ) * (Δt : ℂ)) • A) *ᵥ v₀) =
      fun j : ZMod Nω ↦ NormedSpace.exp ((timeGrid Δt j : ℂ) • A) *ᵥ v₀ := by
    funext j; rw [← Complex.ofReal_mul, ← timeGrid_def]
  rw [hT_coe, hfun] at hdft
  exact hdft.symm

/-- Matrix-level identification of `Papers.arxiv_2411_13531.simTransientMatrix A Δt Φ k` with
$(I - e^{(A - i\omega_k I)\Delta t})^{-1} (I - e^{T A}) \Phi$. -/
theorem simTransientMatrix_eq {Nω Nx p1 : ℕ} [NeZero Nω] (A : Matrix (Fin Nx) (Fin Nx) ℂ)
    {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (k : ZMod Nω)
    (hGeom : IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))) :
    simTransientMatrix A Δt Φ k =
      (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
        (1 - NormedSpace.exp ((T : ℂ) • A)) * Φ := by
  let M : Matrix (Fin Nx) (Fin Nx) ℂ :=
    (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
      (1 - NormedSpace.exp ((T : ℂ) • A))
  ext i l
  have hMcol : (M * Φ) i l = (M *ᵥ Φ.col l) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
  change (simTransientMatrix A Δt Φ k) i l = (M * Φ) i l
  rw [hMcol, dft_unforced_transient_eq A hΔt hT (Φ.col l) k hGeom]; rfl

/-- **Exact simulation-based transient projection identity**:
$\Psi_k^* W \, \mathrm{simTransientMatrix}(A, \Delta t, \Phi, k) =
\Psi_k^* W (I - e^{(A - i\omega_k I)\Delta t})^{-1} (I - e^{T A}) \Phi$. -/
theorem conjTranspose_mul_simTransientMatrix_eq {Nω Nx rk p1 : ℕ} [NeZero Nω]
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψk : Matrix (Fin Nx) (Fin rk) ℂ)
    {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (k : ZMod Nω)
    (hGeom : IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))) :
    Ψkᴴ * W * simTransientMatrix A Δt Φ k =
      Ψkᴴ * W * (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k) • 1)))⁻¹ *
        (1 - NormedSpace.exp ((T : ℂ) • A)) * Φ := by
  rw [simTransientMatrix_eq A hΔt hT Φ k hGeom]; simp only [Matrix.mul_assoc]

end SimulationTransient

/-! ### 5. Nontrivial `Fin 2` Joint Witness and Source Discrepancies Verifications -/

section Fin2Witnesses

private lemma complex_diag_one_four_posDef : (Matrix.diagonal ![(1 : ℂ), 4]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

private lemma complex_diag_one_four_ne_one : (Matrix.diagonal ![(1 : ℂ), 4]) ≠ 1 := fun h ↦ by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_apply_eq] at h11; norm_num at h11

/-- Coupled damped 2×2 upper-triangular witness matrix
$\begin{bmatrix}-1 & 1 \\ 0 & -2\end{bmatrix}$. -/
def SpectralPod.dampedCoupledTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 0 else -2)

/-- Entry formula for `Papers.arxiv_2411_13531.SpectralPod.dampedCoupledTwoMatrix`. -/
@[simp] theorem SpectralPod.dampedCoupledTwoMatrix_apply (i j : Fin 2) :
    SpectralPod.dampedCoupledTwoMatrix i j =
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 0 else -2) :=
  rfl

/-- The upper-right entry of `Papers.arxiv_2411_13531.SpectralPod.dampedCoupledTwoMatrix` is
nonzero. -/
theorem SpectralPod.dampedCoupledTwoMatrix_not_diag :
    SpectralPod.dampedCoupledTwoMatrix 0 1 ≠ 0 := by
  simp

private lemma isUnit_resolvent_spodFreq_dampedCoupledTwo (l : ZMod 2) :
    IsUnit ((Complex.I * spodFreq 2 2 l) • 1 - SpectralPod.dampedCoupledTwoMatrix) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    (Complex.I * spodFreq 2 2 l) • 1 - SpectralPod.dampedCoupledTwoMatrix
  change IsUnit L
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  have h10 : L 1 0 = 0 := by simp [L]
  have h00 : L 0 0 = Complex.I * spodFreq 2 2 l + 1 := by simp [L, sub_neg_eq_add]
  have h11 : L 1 1 = Complex.I * spodFreq 2 2 l + 2 := by simp [L, sub_neg_eq_add]
  rw [h10, h00, h11, mul_zero, sub_zero]
  exact mul_ne_zero (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)
    (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)

private lemma isUnit_one_sub_exp_spodFreq_dampedCoupledTwo (k : ZMod 2) :
    IsUnit (1 - NormedSpace.exp ((1 : ℂ) •
      (SpectralPod.dampedCoupledTwoMatrix - (Complex.I * spodFreq 2 2 k) • 1))) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : ℂ) • (SpectralPod.dampedCoupledTwoMatrix - (Complex.I * spodFreq 2 2 k) • 1)
  have hM_tri : M.IsUpperTriangular := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [M]
  have hexp10 : (NormedSpace.exp M) 1 0 = 0 :=
    (Matrix.BlockTriangular.exp hM_tri) (by decide : (0 : Fin 2) < 1)
  have hexp00 : (NormedSpace.exp M) 0 0 = Complex.exp (-1 - Complex.I * spodFreq 2 2 k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 0, Complex.exp_eq_exp_ℂ]; simp [M]
  have hexp11 : (NormedSpace.exp M) 1 1 = Complex.exp (-2 - Complex.I * spodFreq 2 2 k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 1, Complex.exp_eq_exp_ℂ]; simp [M]
  have hdiag_ne (c : ℝ) (hc : c < 0) :
      1 - Complex.exp ((c : ℂ) - Complex.I * spodFreq 2 2 k) ≠ 0 := by
    rw [sub_ne_zero]; intro heq; have hnorm := congrArg norm heq.symm
    rw [Complex.norm_exp, show ((c : ℂ) - Complex.I * spodFreq 2 2 k).re = c by simp,
      norm_one] at hnorm
    exact hc.ne ((Real.exp_eq_one_iff c).mp hnorm)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, zero_sub,
    one_ne_zero, hexp10, hexp00, hexp11, mul_zero, sub_zero]
  exact mul_ne_zero (by simpa using hdiag_ne (-1) (by norm_num))
    (by simpa using hdiag_ne (-2) (by norm_num))

private lemma isWOrthonormal_diag_one_half :
    Matrix.IsWOrthonormal (Matrix.diagonal ![(1 : ℂ), 4]) (Matrix.diagonal ![(1 : ℂ), 1 / 2]) := by
  rw [Matrix.isWOrthonormal_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num

/-- **Nontrivial `Fin 2` joint non-vacuity witness**: on `Nx = 2, Nω = 2, Nd = 2, Nf = 2` with
non-identity positive-definite weight $W = \mathrm{diag}(1, 4)$, non-diagonal damped matrix
$A = \mathrm{dampedCoupledTwoMatrix}$, non-diagonal forcing matrix `B`, $W$-orthonormal frames
`Φ` and `Ψfull` (distinct and non-identity), and full-rank snapshot matrices `Qhat`, all four main
theorems (`Papers.arxiv_2411_13531.dft_ltiSolOp`,
`Papers.arxiv_2411_13531.resolvent_subspace_approx_eq_proj`,
`Papers.arxiv_2411_13531.linearSSOP_eq_exact_of_full_subspace`, and
`Papers.arxiv_2411_13531.conjTranspose_mul_simTransientMatrix_eq`)
hold simultaneously. -/
theorem linearSSOP_joint_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A : Matrix (Fin 2) (Fin 2) ℂ := SpectralPod.dampedCoupledTwoMatrix
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![1, 1]]
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let Ψfull : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![2 / 5, 3 / 10]]
    let Ψ : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Ψfull
    let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![(1 : ℂ), 1], ![0, 1]]
    let q₀ : Fin 2 → ℂ := ![1, Complex.I]
    let fhat : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 0] else ![0, Complex.I]
    let f : ℝ → Fin 2 → ℂ := fun t ↦
      (2 : ℂ)⁻¹ • ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * t) • fhat l
    let G : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventResidualData A (spodFreq 2 2) Qhat
    W ≠ 1 ∧ W.PosDef ∧ A 0 1 ≠ 0 ∧ Matrix.IsWOrthonormal W Φ ∧ Matrix.IsWOrthonormal W Ψfull ∧
      (∀ k : ZMod 2,
        𝓕 (fun j : ZMod 2 ↦ ltiSolOp A B q₀ f (timeGrid 1 j)) k =
          resolventOp A (spodFreq 2 2) k *ᵥ (B *ᵥ fhat k) +
            ((1 - NormedSpace.exp ((1 : ℂ) • (A - (Complex.I * spodFreq 2 2 k) • 1)))⁻¹ *
              (1 - NormedSpace.exp ((2 : ℂ) • A))) *ᵥ
                (q₀ - (2 : ℂ)⁻¹ • ∑ l : ZMod 2, resolventOp A (spodFreq 2 2) l *ᵥ (B *ᵥ fhat l))) ∧
      (∀ k : ZMod 2,
        Qhat k * Matrix.wPinv W (G k) = resolventOp A (spodFreq 2 2) k * Matrix.wProj W (G k)) ∧
      (∀ k : ZMod 2,
        linearSSOP W Φ (ssopE W (Ψ k) (Qhat k) (G k) B)
            (ssopH W A Ψfull Φ 2 1 2 (spodFreq 2 2 k))
            (fun l ↦ ssopJ W Φ (Qhat l) (G l) B) q₀ fhat k =
          spodEncoder (fun _ ↦ 2) W Ψ (fun j : ZMod 2 ↦ ltiSolOp A B q₀ f (timeGrid 1 j)) k) ∧
      (∀ k : ZMod 2,
        (Ψ k)ᴴ * W * simTransientMatrix A 1 Φ k =
          (Ψ k)ᴴ * W * (1 - NormedSpace.exp ((1 : ℂ) • (A - (Complex.I * spodFreq 2 2 k) • 1)))⁻¹ *
            (1 - NormedSpace.exp ((2 : ℂ) • A)) * Φ) := by
  extract_lets W A B Φ Ψfull Ψ Qhat q₀ fhat f G
  have hΨfull : Matrix.IsWOrthonormal W Ψfull := by
    rw [Matrix.isWOrthonormal_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Ψfull, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num
  have hG_unit (l : ZMod 2) : IsUnit (G l) := by
    rw [show G l = ((Complex.I * spodFreq 2 2 l) • 1 - A) * Qhat l from
      resolventResidualData_def A (spodFreq 2 2) Qhat l]
    refine (isUnit_resolvent_spodFreq_dampedCoupledTwo l).mul ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [Qhat]
  have hG_inj (l : ZMod 2) : Function.Injective (G l).mulVec := fun x y hxy ↦ by
    obtain ⟨u, hu⟩ := hG_unit l
    have hmul := congrArg ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ·) hxy
    have hinv : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * G l = 1 := by
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using hmul
  have hcolB (l : ZMod 2) (j : Fin 2) : B.col j ∈ LinearMap.range (G l).mulVecLin := by
    obtain ⟨u, hu⟩ := hG_unit l
    refine ⟨((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * B).col j, ?_⟩
    change G l *ᵥ ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * B).col j = B.col j
    have hinv : G l * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext i
    have hcol_eq : (G l *ᵥ ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * B).col j) i =
        (G l * ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * B)) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply]
    rw [hcol_eq, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.col_apply]
  have hG_gram (l : ZMod 2) : IsUnit ((G l)ᴴ * W * G l) :=
    Matrix.isUnit_conjTranspose_mul_mul_of_injective complex_diag_one_four_posDef (hG_inj l)
  have hT : (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 := by norm_num
  have hΔt : (0 : ℝ) < 1 := by norm_num
  exact ⟨complex_diag_one_four_ne_one, complex_diag_one_four_posDef,
    SpectralPod.dampedCoupledTwoMatrix_not_diag, isWOrthonormal_diag_one_half, hΨfull,
    fun k ↦ dft_ltiSolOp A B 1 2 hΔt hT q₀ fhat f (fun _ ↦ rfl)
      isUnit_resolvent_spodFreq_dampedCoupledTwo isUnit_one_sub_exp_spodFreq_dampedCoupledTwo k,
    fun k ↦ resolvent_subspace_approx_eq_proj W A (spodFreq 2 2) Qhat k
      (isUnit_resolvent_spodFreq_dampedCoupledTwo k),
    fun k ↦ linearSSOP_eq_exact_of_full_subspace W A B Φ isWOrthonormal_diag_one_half Ψ Ψfull hΨfull
      Qhat 1 2 hΔt hT q₀ fhat f (fun _ ↦ rfl) isUnit_resolvent_spodFreq_dampedCoupledTwo
      isUnit_one_sub_exp_spodFreq_dampedCoupledTwo hG_gram hcolB k rfl,
    fun k ↦ conjTranspose_mul_simTransientMatrix_eq W A (Ψ k) hΔt hT Φ k
      (isUnit_one_sub_exp_spodFreq_dampedCoupledTwo k)⟩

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


/-- **Unscaled IDFT forcing witness**: for $N_\omega = 2, \Delta t = 1, T = 2$, $A = -I_2,
B = I_2, q_0 = 0$, and $\hat{f}_0 = [1, 0], \hat{f}_1 = 0$, omitting $N_\omega^{-1}$ in
$f_{\mathrm{bad}}(t) = \sum_l \hat{f}_l e^{i\omega_l t}$ gives
$\mathcal{F}[L[0, f_{\mathrm{bad}}; t_{\mathcal{J}}]](0) \neq R_0 B \hat{f}_0$. -/
theorem dft_ltiSolOp_unscaled_forcing_discrepancy :
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let fhat : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 0] else 0
    let f_bad : ℝ → Fin 2 → ℂ := fun t ↦
      ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * t) • fhat l
    let R : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventOp A (spodFreq 2 2)
    𝓕 (fun j : ZMod 2 ↦ ltiSolOp A B 0 f_bad (timeGrid 1 j)) 0 ≠ R 0 *ᵥ (B *ᵥ fhat 0) := by
  extract_lets A B fhat f_bad R
  have hRes (l : ZMod 2) : IsUnit ((Complex.I * spodFreq 2 2 l) • 1 - A) := by
    rw [show (Complex.I * spodFreq 2 2 l) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A =
        (Complex.I * spodFreq 2 2 l + 1) • 1 by simp [A, add_smul],
      Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero 2 fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre
  have hGeom (k' : ZMod 2) : IsUnit (1 - NormedSpace.exp (((1 : ℝ) : ℂ) •
      (A - (Complex.I * spodFreq 2 2 k') • 1))) := by
    have hdiag : ((1 : ℝ) : ℂ) • (A - (Complex.I * spodFreq 2 2 k') •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Matrix.diagonal (fun _ ↦ (-1 - Complex.I * spodFreq 2 2 k')) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, sub_eq_add_neg]
    have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.diagonal (NormedSpace.exp fun _ ↦ (-1 - Complex.I * spodFreq 2 2 k')) =
        Matrix.diagonal (fun _ ↦ 1 - Complex.exp (-1 - Complex.I * spodFreq 2 2 k')) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_eq_exp_ℂ]
    rw [hdiag, Matrix.exp_diagonal, hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
      isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun _ _ h0 ↦ ?_
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    have hre : (-1 - Complex.I * spodFreq 2 2 k').re = -1 := by simp
    rw [norm_one, Complex.norm_exp, hre] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hf_scaled (t : ℝ) : f_bad t = (2 : ℂ)⁻¹ •
      ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * t) • ((2 : ℂ) • fhat l) := by
    simp only [f_bad]; simp_rw [smul_comm _ (2 : ℂ), ← Finset.smul_sum, smul_smul]; norm_num
  have hdft := dft_ltiSolOp A B 1 2 (by norm_num) (by norm_num) 0 (fun l ↦ (2 : ℂ) • fhat l)
    f_bad hf_scaled hRes hGeom 0
  have hsum_kill : (0 : Fin 2 → ℂ) - ((2 : ℕ) : ℂ)⁻¹ •
      ∑ l : ZMod 2, R l *ᵥ (B *ᵥ ((2 : ℂ) • fhat l)) = -(R 0 *ᵥ (B *ᵥ fhat 0)) := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [fhat, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, smul_zero, Matrix.mulVec_zero,
      add_zero, Matrix.mulVec_smul, zero_sub, Nat.cast_ofNat, smul_smul]; norm_num
  have hR0 : R 0 = 1 := Matrix.inv_eq_right_inv (by simp [A])
  intro heq; dsimp only at hdft
  rw [heq, show resolventOp A (spodFreq 2 2) = R from rfl, hsum_kill, hR0,
    show A = -1 from rfl, neg_one_transient_fin_two] at hdft
  have h0 := congr_fun hdft 0
  simp only [B, fhat, ↓reduceIte, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
    mul_neg] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.re_ofNat] at hre
  have hexp_re : (Complex.exp (-1)).re = Real.exp (-1) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re]
  linarith [Real.exp_pos (-1 : ℝ)]

/-- **Unweighted initial-condition projection witness (`Φᴴ q₀` vs `Φᴴ W q₀`)**: for
$W = \mathrm{diag}(1, 4)$, $W$-orthonormal $\Phi = \mathrm{diag}(1, 1/2)$, and $q_0 = [0, 1]$,
$\Phi (\Phi^* q_0) = [0, 1/4] \neq q_0$, whereas $\Phi (\Phi^* W q_0) = q_0$. -/
theorem linearSSOP_unweighted_q0_discrepancy :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let q₀ : Fin 2 → ℂ := ![0, 1]
    Matrix.IsWOrthonormal W Φ ∧ Φ *ᵥ (Φᴴ *ᵥ q₀) ≠ q₀ ∧ Φ *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀)) = q₀ := by
  extract_lets W Φ q₀
  refine ⟨isWOrthonormal_diag_one_half, fun h ↦ ?_, ?_⟩
  · have h1 := congr_fun h 1; simp [Φ, q₀, Matrix.mulVec_diagonal] at h1; norm_num at h1
  · ext i; fin_cases i
    · simp [W, Φ, q₀, Matrix.mulVec_diagonal]
    · simp [W, Φ, q₀, Matrix.mulVec_diagonal, map_ofNat]; norm_num

/-- **Transient-integral sign witness**: with $A = -I_2$, $N_\omega = 2$, $\Delta t = 1$, $T = 2$,
$q_0 = 0$, and $\hat{f}_0 = [1, 0], \hat{f}_1 = 0$, the $+ N_\omega^{-1}$ sign differs strictly
from the exact $- N_\omega^{-1}$ formula in `Papers.arxiv_2411_13531.dft_ltiSolOp`. -/
theorem appendix_a_integral_sign_discrepancy :
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let R : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventOp A (spodFreq 2 2)
    let fhat : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 0] else 0
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 - NormedSpace.exp (((1 : ℝ) : ℂ) • (A - (Complex.I * spodFreq 2 2 0) • 1)))⁻¹ *
        (1 - NormedSpace.exp (((2 : ℝ) : ℂ) • A))
    R 0 *ᵥ fhat 0 + ((2 : ℂ)⁻¹ • (M *ᵥ ∑ l : ZMod 2, R l *ᵥ fhat l)) ≠
      R 0 *ᵥ fhat 0 - ((2 : ℂ)⁻¹ • (M *ᵥ ∑ l : ZMod 2, R l *ᵥ fhat l)) := by
  extract_lets A R fhat M
  have hR0 : R 0 = 1 := Matrix.inv_eq_right_inv (by simp [A])
  have hsum : ∑ l : ZMod 2, R l *ᵥ fhat l = ![1, 0] := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [fhat, show (1 : ZMod 2) ≠ 0 by decide, hR0]
  intro heq; have h0 := congr_fun heq 0
  rw [hsum, show M = (1 + Complex.exp (-1)) • 1 from neg_one_transient_fin_two, hR0] at h0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    fhat, ↓reduceIte, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
    show (2⁻¹ : ℂ).re = 1 / 2 by norm_num, show (2⁻¹ : ℂ).im = 0 by norm_num,
    zero_mul, sub_zero] at hre
  have hexp_re : (Complex.exp (-1)).re = Real.exp (-1) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re]
  linarith [Real.exp_pos (-1 : ℝ)]

end Fin2Witnesses

end Papers.arxiv_2411_13531

