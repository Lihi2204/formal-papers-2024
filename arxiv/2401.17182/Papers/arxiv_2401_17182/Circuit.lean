module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbo Li and Christopher Phillips, "Detailed
   Error Analysis of the HHL Algorithm", arXiv:2401.17182 (v1),
   https://arxiv.org/abs/2401.17182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17182.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# HHL Quantum Circuit, Filter Rotations, and State Evolution

Formalizes Section 2, Figure 1,
and Appendix A of *Detailed Error Analysis of the HHL Algorithm*
(`arXiv:2401.17182v1` by Xinbo Li and Christopher Phillips) under standard Lean axioms:

- The HHL circuit instance `HHLCircuit` bundling an `N × N` (`N = 2^n`) Hermitian matrix `A`, a
  unit input ket `|b⟩`, condition-number parameters `κ, κTilde ≥ 1`, an `n_t`-qubit clock register
  (`T = 2^{n_t}`), and Hamiltonian simulation duration `t₀ > 0`;
- Quantum Phase Estimation unitary `qpeOp` and lifted circuit operator `qpeFullOp`, intermediate
  states `initialState` (`|Φ₀⟩`), `postClockPrepState` (`|Φ₁⟩`), `postHamSimState` (`|Φ₂⟩`), and
  `postQPEState` (`|Φ₃⟩`), QPE amplitudes `qpeAmp`, approximated eigenvalues `approxEig`, and
  eigenvalue/phase residuals `eigError` and `phaseError`;
- Filter functions `filterF`, `filterG`, `filterW`, qutrit rotation kets `flagState` and
  `flagStateCutoff`, unitary qutrit rotations `flagRotSingle`, clock-controlled flag rotation
  unitaries `flagRotOp` and `flagRotCutoffOp`, and the complete HHL matrix-inversion unitary
  `invertOp` (`U_invert`);
- Pre-inverse-QPE state `preInvQPEState` (`|Φ₄⟩`), practical final state `practicalFinalState`
  (`|Φ_f⟩ = U_invert |Φ₀⟩`), ideal final state `idealFinalState` (`|Φ̄_f⟩`), and the inner-product
  expansion `inner_practicalFinalState_idealFinalState`.

## Main declarations

- `Papers.arxiv_2401_17182.HHLCircuit`: HHL linear-system and circuit instance.
- `Papers.arxiv_2401_17182.HHLCircuit.qpeOp`, `Papers.arxiv_2401_17182.HHLCircuit.qpeFullOp`:
  Quantum Phase Estimation unitary `P` and lifted unitary `P ⊗ I_S`.
- `Papers.arxiv_2401_17182.HHLCircuit.initialState`,
  `Papers.arxiv_2401_17182.HHLCircuit.postClockPrepState`,
  `Papers.arxiv_2401_17182.HHLCircuit.postHamSimState`,
  `Papers.arxiv_2401_17182.HHLCircuit.postQPEState`: intermediate states `|Φ₀⟩` through `|Φ₃⟩`.
- `Papers.arxiv_2401_17182.filterF`, `Papers.arxiv_2401_17182.filterG`,
  `Papers.arxiv_2401_17182.filterW`, `Papers.arxiv_2401_17182.flagState`,
  `Papers.arxiv_2401_17182.flagStateCutoff`: filter functions and qutrit flag states.
- `Papers.arxiv_2401_17182.flagRotSingle`, `Papers.arxiv_2401_17182.HHLCircuit.flagRotOp`,
  `Papers.arxiv_2401_17182.HHLCircuit.invertOp`: single-qutrit rotation, controlled flag rotation,
  and full `U_invert` unitary.
- `Papers.arxiv_2401_17182.HHLCircuit.practicalFinalState`,
  `Papers.arxiv_2401_17182.HHLCircuit.idealFinalState`,
  `Papers.arxiv_2401_17182.HHLCircuit.inner_practicalFinalState_idealFinalState`: practical and
  ideal final states and exact inner-product formula.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), and `\label{appd: inner product}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexInnerProductSpace Matrix

namespace Papers.arxiv_2401_17182

private lemma inner_single_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ⟪(EuclideanSpace.single a (1 : ℂ) : EuclideanSpace ℂ ι),
      EuclideanSpace.single b (1 : ℂ)⟫ = if a = b then (1 : ℂ) else 0 := by
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

private lemma norm_single_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    ‖(EuclideanSpace.single a (1 : ℂ) : EuclideanSpace ℂ ι)‖ = 1 := by
  simp

private lemma liftClockOp_prod_fun {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T))
    (ψ : EuclideanSpace ℂ (Fin N)) (f : Fin T → ℂ) :
    liftClockOp (N := N) U (WithLp.toLp 2 fun p : Fin N × Fin T ↦ ψ p.1 * f p.2) =
      WithLp.toLp 2 fun p : Fin N × Fin T ↦ ψ p.1 * U (WithLp.toLp 2 f) p.2 :=
  liftClockOp_prod U ψ (WithLp.toLp 2 f)

/-! ### HHL Circuit Instance and QPE Evolution -/

/-- Quantum circuit instance for the HHL linear-system algorithm: an `N × N` (`N = 2^n`) Hermitian
matrix `A`, a normalized right-hand side state `|b⟩`, condition-number parameters `κ, κTilde ≥ 1`,
an `n_t`-qubit clock register (`T = 2^{n_t}`), and a positive Hamiltonian simulation time `t₀`. -/
structure HHLCircuit where
  /-- Number of qubits `n` in the input/output register `I`. -/
  n : ℕ
  /-- Number of qubits `n_t` in the clock/phase register `C`. -/
  n_t : ℕ
  /-- Positivity of the input/output qubit count `n`. -/
  hn : 0 < n
  /-- Positivity of the clock qubit count `n_t`. -/
  hnt : 0 < n_t
  /-- Hermitian system matrix `A ∈ ℂ^{2^n × 2^n}`. -/
  A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  /-- Hermiticity proof for the system matrix `A`. -/
  hA : A.IsHermitian
  /-- Condition-number bound `κ` for the eigenvalues of `A`. -/
  κ : ℝ
  /-- Estimated condition-number parameter `κ̃` used in the filter functions `f` and `g`. -/
  κTilde : ℝ
  /-- Hamiltonian simulation duration `t₀`. -/
  t₀ : ℝ
  /-- Lower bound `1 ≤ κ` on the condition-number parameter. -/
  hκ : 1 ≤ κ
  /-- Lower bound `1 ≤ κ̃` on the filter condition-number parameter. -/
  hκTilde : 1 ≤ κTilde
  /-- Strict positivity `0 < t₀` of the Hamiltonian simulation duration. -/
  ht₀ : 0 < t₀
  /-- Normalized quantum state `|b⟩` encoding the right-hand side vector in register `I`. -/
  b : EuclideanSpace ℂ (Fin (2 ^ n))
  /-- Normalization proof `‖b‖ = 1` for the input state `|b⟩`. -/
  hb : ‖b‖ = 1

namespace HHLCircuit

/-- Dimension `N = 2 ^ n` of the input/output register `I`. -/
abbrev dimI (cfg : HHLCircuit) : ℕ := 2 ^ cfg.n

/-- Dimension `T = 2 ^ n_t` of the clock/phase register `C`. -/
abbrev dimC (cfg : HHLCircuit) : ℕ := 2 ^ cfg.n_t

/-- Lower bound `2 ≤ cfg.dimI` on the input/output register dimension. -/
theorem two_le_dimI (cfg : HHLCircuit) : 2 ≤ cfg.dimI := by
  have : 2 ^ 1 ≤ 2 ^ cfg.n := Nat.pow_le_pow_right (by norm_num) cfg.hn
  simpa [dimI] using this

/-- Lower bound `2 ≤ cfg.dimC` on the clock register dimension. -/
theorem two_le_dimC (cfg : HHLCircuit) : 2 ≤ cfg.dimC := by
  have : 2 ^ 1 ≤ 2 ^ cfg.n_t := Nat.pow_le_pow_right (by norm_num) cfg.hnt
  simpa [dimC] using this

/-- Positivity `0 < cfg.dimI` of the input/output register dimension. -/
theorem dimI_pos (cfg : HHLCircuit) : 0 < cfg.dimI := lt_of_lt_of_le (by norm_num) cfg.two_le_dimI

/-- Positivity `0 < cfg.dimC` of the clock register dimension. -/
theorem dimC_pos (cfg : HHLCircuit) : 0 < cfg.dimC := lt_of_lt_of_le (by norm_num) cfg.two_le_dimC

/-- Orthonormal eigenbasis `{|u_j⟩}` of the Hermitian matrix `A`. -/
noncomputable def u (cfg : HHLCircuit) (j : Fin cfg.dimI) : EuclideanSpace ℂ (Fin cfg.dimI) :=
  cfg.hA.eigenvectorBasis j

theorem u_def (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    cfg.u j = cfg.hA.eigenvectorBasis j := by rfl

/-- Orthonormality of the eigenbasis `cfg.u`. -/
theorem u_orthonormal (cfg : HHLCircuit) : Orthonormal ℂ cfg.u :=
  cfg.hA.eigenvectorBasis.orthonormal

@[simp]
theorem norm_u (cfg : HHLCircuit) (j : Fin cfg.dimI) : ‖cfg.u j‖ = 1 :=
  cfg.u_orthonormal.1 j

/-- Self-inner-product identity `⟪cfg.u j, cfg.u j⟫ = 1`. -/
theorem inner_u_self (cfg : HHLCircuit) (j : Fin cfg.dimI) : ⟪cfg.u j, cfg.u j⟫ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), cfg.norm_u j]
  norm_num

/-- Kronecker-delta inner product `⟪cfg.u j₁, cfg.u j₂⟫ = if j₁ = j₂ then 1 else 0`. -/
theorem inner_u_eq_ite (cfg : HHLCircuit) (j₁ j₂ : Fin cfg.dimI) :
    ⟪cfg.u j₁, cfg.u j₂⟫ = if j₁ = j₂ then 1 else 0 :=
  orthonormal_iff_ite.mp cfg.u_orthonormal j₁ j₂

/-- Real eigenvalues `{λ_j}` of the Hermitian matrix `A`. -/
noncomputable def eig (cfg : HHLCircuit) (j : Fin cfg.dimI) : ℝ :=
  cfg.hA.eigenvalues j

theorem eig_def (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    cfg.eig j = cfg.hA.eigenvalues j := by rfl

/-- Eigenequation `A *ᵥ |u_j⟩ = λ_j • |u_j⟩` for each eigenpair `(cfg.eig j, cfg.u j)`. -/
theorem mulVec_u (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    cfg.A *ᵥ (cfg.u j).ofLp = (cfg.eig j : ℂ) • (cfg.u j).ofLp := by
  have hdiag : (RCLike.ofReal ∘ cfg.hA.eigenvalues : Fin cfg.dimI → ℂ) =
      fun k ↦ (cfg.hA.eigenvalues k : ℂ) := by ext k; simp
  have hspec : cfg.A = (cfg.hA.eigenvectorUnitary : Matrix (Fin cfg.dimI) (Fin cfg.dimI) ℂ) *
      Matrix.diagonal (fun k ↦ (cfg.hA.eigenvalues k : ℂ)) *
      (star (cfg.hA.eigenvectorUnitary : Matrix (Fin cfg.dimI) (Fin cfg.dimI) ℂ)) := by
    have hs := cfg.hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs
    rwa [hdiag] at hs
  have hsingle : (Pi.single j (cfg.hA.eigenvalues j : ℂ) : Fin cfg.dimI → ℂ) =
      (cfg.hA.eigenvalues j : ℂ) • Pi.single j (1 : ℂ) := by ext k; simp [Pi.single_apply]
  dsimp only [u, eig]
  conv_lhs => arg 1; rw [hspec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.IsHermitian.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single, mul_one,
    hsingle, Matrix.mulVec_smul, Matrix.IsHermitian.eigenvectorUnitary_mulVec]

/-- Eigenbasis expansion coefficients `β_j = ⟨u_j, b⟩` of the input state `|b⟩`. -/
noncomputable def beta (cfg : HHLCircuit) (j : Fin cfg.dimI) : ℂ :=
  ⟪cfg.u j, cfg.b⟫

theorem beta_def (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    cfg.beta j = ⟪cfg.u j, cfg.b⟫ := by rfl

/-- Decomposition `|b⟩ = ∑_j β_j |u_j⟩` of the input ket in the eigenbasis of `A`. -/
theorem b_eq_sum_beta_smul_u (cfg : HHLCircuit) :
    cfg.b = ∑ j : Fin cfg.dimI, cfg.beta j • cfg.u j := by
  simpa [beta, u] using (cfg.hA.eigenvectorBasis.sum_repr' cfg.b).symm

/-- Parseval normalization `∑_j ‖β_j‖^2 = 1` for the eigenbasis amplitudes of `|b⟩`. -/
theorem sum_norm_sq_beta (cfg : HHLCircuit) :
    ∑ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 = 1 := by
  have h := cfg.hA.eigenvectorBasis.sum_sq_norm_inner_right cfg.b
  simpa [beta, u, cfg.hb] using h

/-- Approximated eigenvalue `λ̃_k = (2π / t₀) * k` associated with clock basis state `|k⟩_C`. -/
noncomputable def approxEig (cfg : HHLCircuit) (k : Fin cfg.dimC) : ℝ :=
  2 * Real.pi / cfg.t₀ * (k : ℝ)

theorem approxEig_def (cfg : HHLCircuit) (k : Fin cfg.dimC) :
    cfg.approxEig k = 2 * Real.pi / cfg.t₀ * (k : ℝ) := by rfl

/-- Nonnegativity `0 ≤ cfg.approxEig k` of every approximated eigenvalue. -/
theorem approxEig_nonneg (cfg : HHLCircuit) (k : Fin cfg.dimC) : 0 ≤ cfg.approxEig k := by
  rw [approxEig_def]
  positivity [cfg.ht₀]

/-- Eigenvalue approximation error `δ_λ(k|j) = λ_j - λ̃_k`. -/
noncomputable def eigError (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) : ℝ :=
  cfg.eig j - cfg.approxEig k

theorem eigError_def (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.eigError k j = cfg.eig j - cfg.approxEig k := by rfl

/-- Phase approximation error `δ(k|j) = t₀ * δ_λ(k|j) = λ_j * t₀ - 2π k`. -/
noncomputable def phaseError (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) : ℝ :=
  cfg.eig j * cfg.t₀ - 2 * Real.pi * (k : ℝ)

theorem phaseError_def (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.phaseError k j = cfg.eig j * cfg.t₀ - 2 * Real.pi * (k : ℝ) := by rfl

/-- Scaling relation `t₀ * δ_λ(k|j) = δ(k|j)` between eigenvalue and phase errors. -/
theorem t₀_mul_eigError (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.t₀ * cfg.eigError k j = cfg.phaseError k j := by
  rw [eigError_def, phaseError_def, approxEig_def]
  have ht₀ : cfg.t₀ ≠ 0 := cfg.ht₀.ne'
  field_simp [ht₀]

/-- Difference `λ̃_k - λ_j = -δ(k|j) / t₀` expressed in terms of `phaseError`. -/
theorem approxEig_sub_eig (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.approxEig k - cfg.eig j = -cfg.phaseError k j / cfg.t₀ := by
  rw [approxEig_def, phaseError_def]
  have ht₀ : cfg.t₀ ≠ 0 := cfg.ht₀.ne'
  field_simp [ht₀]
  ring

/-- QPE amplitude `α_{k|j}` after clock preparation, controlled Hamiltonian simulation, and QFT. -/
noncomputable def qpeAmp (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) : ℂ :=
  ((Real.sqrt 2 / cfg.dimC : ℝ) : ℂ) *
    ∑ τ : Fin cfg.dimC,
      ((Real.sin (Real.pi / cfg.dimC * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((cfg.eig j - cfg.approxEig k : ℝ) : ℂ) *
          ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ))

theorem qpeAmp_def (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.qpeAmp k j = ((Real.sqrt 2 / cfg.dimC : ℝ) : ℂ) *
      ∑ τ : Fin cfg.dimC,
        ((Real.sin (Real.pi / cfg.dimC * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((cfg.eig j - cfg.approxEig k : ℝ) : ℂ) *
            ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) := by rfl

/-- Quantum Phase Estimation unitary `P` on `EuclideanSpace ℂ (Fin N × Fin T)`. -/
noncomputable def qpeOp (cfg : HHLCircuit) :
    EuclideanSpace ℂ (Fin cfg.dimI × Fin cfg.dimC) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin cfg.dimI × Fin cfg.dimC) :=
  (liftClockOp (clockPrepUnitary cfg.dimC cfg.two_le_dimC)).trans
    ((controlledHamSim cfg.hA cfg.t₀).trans (liftClockOp (qftOp cfg.dimC cfg.dimC_pos)))

/-- Lifted QPE unitary `P ⊗ I_S` acting on the three-register space `HHLState N T`. -/
noncomputable def qpeFullOp (cfg : HHLCircuit) :
    HHLState cfg.dimI cfg.dimC ≃ₗᵢ[ℂ] HHLState cfg.dimI cfg.dimC :=
  liftICOp cfg.qpeOp

theorem qpeOp_def (cfg : HHLCircuit) :
    cfg.qpeOp =
      (liftClockOp (clockPrepUnitary cfg.dimC cfg.two_le_dimC)).trans
        ((controlledHamSim cfg.hA cfg.t₀).trans (liftClockOp (qftOp cfg.dimC cfg.dimC_pos))) := by
  rfl

theorem qpeFullOp_def (cfg : HHLCircuit) :
    cfg.qpeFullOp = liftICOp cfg.qpeOp := by rfl

/-- Action of `qpeFullOp` on a product eigenstate `|u_j⟩_I |0⟩_C |χ⟩_S`. -/
theorem qpeFullOp_ketProd_zero (cfg : HHLCircuit) (j : Fin cfg.dimI)
    (χ : EuclideanSpace ℂ FlagQutrit) :
    cfg.qpeFullOp (ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1) χ) =
      ∑ k : Fin cfg.dimC,
        cfg.qpeAmp k j • ketProd (cfg.u j) (EuclideanSpace.single k 1) χ := by
  have hT_pos : (0 : ℝ) < cfg.dimC := by exact_mod_cast cfg.dimC_pos
  have hstep1 :
      liftClockOp (N := cfg.dimI) (clockPrepUnitary cfg.dimC cfg.two_le_dimC)
        (WithLp.toLp 2 fun p : Fin cfg.dimI × Fin cfg.dimC ↦
          cfg.u j p.1 * EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ (1 : ℂ) p.2) =
        WithLp.toLp 2 fun p : Fin cfg.dimI × Fin cfg.dimC ↦
          cfg.u j p.1 * initClockState cfg.dimC p.2 := by
    rw [liftClockOp_prod, clockPrepUnitary_zero]
  have hstep2 :
      controlledHamSim cfg.hA cfg.t₀
        (WithLp.toLp 2 fun p : Fin cfg.dimI × Fin cfg.dimC ↦
          cfg.u j p.1 * initClockState cfg.dimC p.2) =
        WithLp.toLp 2 fun p : Fin cfg.dimI × Fin cfg.dimC ↦
          Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((p.2 : ℕ) : ℂ) *
            (cfg.eig j : ℂ)) * (cfg.u j p.1 * initClockState cfg.dimC p.2) := by
    ext ⟨i, τ⟩
    rw [controlledHamSim_apply]
    have hmulVec := hamSimMatrix_mulVec_eigenvector cfg.hA (cfg.t₀ / cfg.dimC * (τ : ℝ)) j
    have hi := congr_fun hmulVec i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc ∑ i' : Fin cfg.dimI,
          hamSimMatrix cfg.A (cfg.t₀ / cfg.dimC * (τ : ℝ)) i i' *
            (cfg.u j i' * initClockState cfg.dimC τ)
        = (∑ i' : Fin cfg.dimI,
            hamSimMatrix cfg.A (cfg.t₀ / cfg.dimC * (τ : ℝ)) i i' * cfg.u j i') *
            initClockState cfg.dimC τ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          ring
      _ = Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC * (τ : ℝ) : ℝ) : ℂ) *
            (cfg.eig j : ℂ)) * cfg.u j i * initClockState cfg.dimC τ := by
          dsimp only [u, eig]
          rw [hi]
      _ = Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
            (cfg.eig j : ℂ)) * (cfg.u j i * initClockState cfg.dimC τ) := by
          have hexp_t : Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC * (τ : ℝ) : ℝ) : ℂ) *
              (cfg.eig j : ℂ)) =
              Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
                (cfg.eig j : ℂ)) := by
            congr 1; push_cast; ring
          rw [hexp_t, mul_assoc]
  ext ⟨i, k, s⟩
  let clockIntegrand : Fin cfg.dimC → ℂ := fun τ ↦
    Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
      (cfg.eig j : ℂ)) * initClockState cfg.dimC τ
  have hlift : cfg.qpeFullOp (ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1) χ)
      (i, k, s) =
      (qftOp cfg.dimC cfg.dimC_pos (WithLp.toLp 2 clockIntegrand)) k * (cfg.u j i * χ s) := by
    have hqpe : cfg.qpeOp
        (WithLp.toLp 2 fun p : Fin cfg.dimI × Fin cfg.dimC ↦
          cfg.u j p.1 * EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ (1 : ℂ) p.2) =
        liftClockOp (qftOp cfg.dimC cfg.dimC_pos)
          (WithLp.toLp 2 fun p : Fin cfg.dimI × Fin cfg.dimC ↦
            cfg.u j p.1 * clockIntegrand p.2) := by
      simp only [qpeOp, LinearIsometryEquiv.trans_apply, hstep1, hstep2]
      congr 1; ext ⟨a, b⟩; dsimp [clockIntegrand]; ring
    rw [qpeFullOp, liftICOp_ketProd]
    dsimp only [PiLp.toLp_apply]
    rw [hqpe, liftClockOp_prod_fun (qftOp cfg.dimC cfg.dimC_pos) (cfg.u j) clockIntegrand]
    dsimp only [PiLp.toLp_apply]
    ring
  rw [hlift]
  have hsum_k : (∑ k' : Fin cfg.dimC,
      cfg.qpeAmp k' j • ketProd (cfg.u j) (EuclideanSpace.single k' 1) χ) (i, k, s) =
      cfg.qpeAmp k j * (cfg.u j i * χ s) := by
    change (WithLp.ofLp (∑ k' : Fin cfg.dimC,
      cfg.qpeAmp k' j • ketProd (cfg.u j) (EuclideanSpace.single k' 1) χ)) (i, k, s) = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, ketProd_apply, PiLp.single_apply, mul_ite,
      ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum_k]
  congr 1
  rw [qftOp_apply, qpeAmp]
  have hcoef : ((1 / Real.sqrt cfg.dimC : ℝ) : ℂ) * ((Real.sqrt (2 / cfg.dimC) : ℝ) : ℂ) =
      ((Real.sqrt 2 / cfg.dimC : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.sqrt_div (by norm_num), one_div, inv_mul_eq_div, div_div,
      Real.mul_self_sqrt hT_pos.le]
  rw [← hcoef, mul_assoc, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have htau : (WithLp.toLp 2 clockIntegrand) τ =
      Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
        (cfg.eig j : ℂ)) *
      (((Real.sqrt (2 / cfg.dimC) : ℝ) : ℂ) *
        ((Real.sin (Real.pi / cfg.dimC * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
    simp [clockIntegrand, initClockState_apply, Complex.ofReal_mul]
  rw [htau]
  have hexp :
      Complex.exp (Complex.I * ((cfg.eig j - cfg.approxEig k : ℝ) : ℂ) *
        ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) =
      Complex.exp (-Complex.I * (((2 * Real.pi / cfg.dimC : ℝ) : ℂ) * ((k : ℕ) : ℂ)) *
        ((τ : ℕ) : ℂ)) *
      Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
        (cfg.eig j : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [approxEig_def]
    have ht₀ : cfg.t₀ ≠ 0 := cfg.ht₀.ne'
    push_cast
    field_simp [ht₀]
    ring
  rw [hexp]
  ring

/-- Parseval normalization `∑_k ‖α_{k|j}‖^2 = 1` for every eigenstate index `j`. -/
theorem sum_norm_sq_qpeAmp (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    ∑ k : Fin cfg.dimC, ‖cfg.qpeAmp k j‖ ^ 2 = 1 := by
  let ψ₀ : HHLState cfg.dimI cfg.dimC :=
    ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1) (flagBasis FlagQutrit.nothing)
  have hnorm0 : ‖ψ₀‖ ^ 2 = 1 := by
    rw [norm_sq_ketProd, cfg.norm_u j, norm_single_unit, norm_flagBasis]
    norm_num
  have hnorm1 : ‖cfg.qpeFullOp ψ₀‖ ^ 2 = 1 := by
    rw [cfg.qpeFullOp.norm_map, hnorm0]
  rw [cfg.qpeFullOp_ketProd_zero] at hnorm1
  have horth : Orthonormal ℂ
      (fun k : Fin cfg.dimC ↦
        ketProd (cfg.u j) (EuclideanSpace.single k 1) (flagBasis FlagQutrit.nothing)) := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    rw [inner_ketProd, cfg.inner_u_self j, inner_single_single, inner_flagBasis]
    simp
  rw [norm_sq_sum_smul_of_orthonormal horth] at hnorm1
  exact hnorm1

/-! ### Intermediate States `|Φ₀⟩`, `|Φ₁⟩`, `|Φ₂⟩`, and `|Φ₃⟩` -/

/-- Initial three-register state `|Φ₀⟩ = |b⟩_I |0⟩_C |nothing⟩_S`. -/
noncomputable def initialState (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  ketProd cfg.b (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1) (flagBasis FlagQutrit.nothing)

/-- State `|Φ₁⟩` after preparing the sine-weighted superposition `initClockState` on register
`C`. -/
noncomputable def postClockPrepState (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  liftICOp (liftClockOp (clockPrepUnitary cfg.dimC cfg.two_le_dimC)) cfg.initialState

/-- Expansion of `|Φ₁⟩` in the eigenbasis of `A` and computational basis of `C`. -/
theorem postClockPrepState_eq (cfg : HHLCircuit) :
    cfg.postClockPrepState = ∑ j : Fin cfg.dimI, cfg.beta j •
      ketProd (cfg.u j) (initClockState cfg.dimC) (flagBasis FlagQutrit.nothing) := by
  rw [postClockPrepState, initialState, cfg.b_eq_sum_beta_smul_u, ketProd_sum_left]
  simp_rw [ketProd_smul_left, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext ⟨i, τ, s⟩
  rw [liftICOp_ketProd]
  dsimp only [PiLp.toLp_apply]
  rw [liftClockOp_prod, clockPrepUnitary_zero, ketProd_apply]

/-- State `|Φ₂⟩` after controlled Hamiltonian simulation `∑_τ exp(i A (t₀/T) τ) ⊗ |τ⟩⟨τ|`. -/
noncomputable def postHamSimState (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  liftICOp (controlledHamSim cfg.hA cfg.t₀) cfg.postClockPrepState

/-- Expansion of `|Φ₂⟩` showing the accumulated phase `exp(i λ_j (t₀ / T) τ)` on each eigenmode and
clock basis state `|τ⟩_C`. -/
theorem postHamSimState_eq (cfg : HHLCircuit) :
    cfg.postHamSimState = ∑ j : Fin cfg.dimI, cfg.beta j •
      ∑ τ : Fin cfg.dimC,
        (initClockState cfg.dimC τ *
          Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
            (cfg.eig j : ℂ))) •
          ketProd (cfg.u j) (EuclideanSpace.single τ 1) (flagBasis FlagQutrit.nothing) := by
  rw [postHamSimState, cfg.postClockPrepState_eq, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  congr 1
  ext ⟨i, τ, s⟩
  rw [liftICOp_ketProd]
  dsimp only [PiLp.toLp_apply]
  rw [controlledHamSim_apply]
  have hmulVec := hamSimMatrix_mulVec_eigenvector cfg.hA (cfg.t₀ / cfg.dimC * (τ : ℝ)) j
  have hi := congr_fun hmulVec i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  have hlhs : (∑ i' : Fin cfg.dimI,
      hamSimMatrix cfg.A (cfg.t₀ / cfg.dimC * (τ : ℝ)) i i' *
        (cfg.u j i' * initClockState cfg.dimC τ)) * flagBasis FlagQutrit.nothing s =
      (initClockState cfg.dimC τ *
        Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
          (cfg.eig j : ℂ))) * (cfg.u j i * flagBasis FlagQutrit.nothing s) := by
    have hsum_i : (∑ i' : Fin cfg.dimI,
        hamSimMatrix cfg.A (cfg.t₀ / cfg.dimC * (τ : ℝ)) i i' *
          (cfg.u j i' * initClockState cfg.dimC τ)) =
        (∑ i' : Fin cfg.dimI,
          hamSimMatrix cfg.A (cfg.t₀ / cfg.dimC * (τ : ℝ)) i i' * cfg.u j i') *
          initClockState cfg.dimC τ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_i]
    dsimp only [u, eig]
    rw [hi]
    have hexp_t : Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC * (τ : ℝ) : ℝ) : ℂ) *
        (cfg.hA.eigenvalues j : ℂ)) =
        Complex.exp (Complex.I * ((cfg.t₀ / cfg.dimC : ℝ) : ℂ) * ((τ : ℕ) : ℂ) *
          (cfg.hA.eigenvalues j : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_t]
    ring
  rw [hlhs, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, ketProd_apply, PiLp.single_apply, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- State `|Φ₃⟩ = (P ⊗ I_S) |Φ₀⟩` upon completion of Quantum Phase Estimation. -/
noncomputable def postQPEState (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  cfg.qpeFullOp cfg.initialState

/-- Expansion of `|Φ₃⟩` in terms of eigenbasis coefficients `β_j` and QPE amplitudes `α_{k|j}`. -/
theorem postQPEState_eq (cfg : HHLCircuit) :
    cfg.postQPEState = ∑ j : Fin cfg.dimI, cfg.beta j •
      ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
        ketProd (cfg.u j) (EuclideanSpace.single k 1) (flagBasis FlagQutrit.nothing) := by
  rw [postQPEState, initialState, cfg.b_eq_sum_beta_smul_u, ketProd_sum_left]
  simp_rw [ketProd_smul_left, map_sum, map_smul, cfg.qpeFullOp_ketProd_zero]

end HHLCircuit

/-! ### Filter Functions, Controlled Flag Rotation, and Full `U_invert` Unitary -/

/-- Well-conditioned filter amplitude `f(λ)`, equal to `0` on `(-∞, 1/(2κ̃)]`,
`-(1/2) cos(π κ̃ λ)` on `[1/(2κ̃), 1/κ̃]`, and `1 / (2 κ̃ λ)` on `[1/κ̃, ∞)`. -/
noncomputable def filterF (κTilde lam : ℝ) : ℝ :=
  if lam ≤ 1 / (2 * κTilde) then 0
  else if lam ≤ 1 / κTilde then -(1 / 2) * Real.cos (Real.pi * κTilde * lam)
  else 1 / (2 * κTilde * lam)

/-- Ill-conditioned filter amplitude `g(λ)`, equal to `1/2` on `(-∞, 1/(2κ̃)]`,
`(1/2) sin(π κ̃ λ)` on `[1/(2κ̃), 1/κ̃]`, and `0` on `[1/κ̃, ∞)`. -/
noncomputable def filterG (κTilde lam : ℝ) : ℝ :=
  if lam ≤ 1 / (2 * κTilde) then 1 / 2
  else if lam ≤ 1 / κTilde then (1 / 2) * Real.sin (Real.pi * κTilde * lam)
  else 0

/-- Unrotated flag amplitude `√(1 - f(λ)^2 - g(λ)^2)` on `|nothing⟩`. -/
noncomputable def filterW (κTilde lam : ℝ) : ℝ :=
  Real.sqrt (1 - filterF κTilde lam ^ 2 - filterG κTilde lam ^ 2)

theorem filterF_def (κTilde lam : ℝ) :
    filterF κTilde lam =
      if lam ≤ 1 / (2 * κTilde) then 0
      else if lam ≤ 1 / κTilde then -(1 / 2) * Real.cos (Real.pi * κTilde * lam)
      else 1 / (2 * κTilde * lam) := by rfl

theorem filterG_def (κTilde lam : ℝ) :
    filterG κTilde lam =
      if lam ≤ 1 / (2 * κTilde) then 1 / 2
      else if lam ≤ 1 / κTilde then (1 / 2) * Real.sin (Real.pi * κTilde * lam)
      else 0 := by rfl

theorem filterW_def (κTilde lam : ℝ) :
    filterW κTilde lam = Real.sqrt (1 - filterF κTilde lam ^ 2 - filterG κTilde lam ^ 2) := by
  rfl

/-- Nonnegativity `0 ≤ filterF κTilde lam` for `0 < κTilde`. -/
theorem filterF_nonneg {κTilde lam : ℝ} (hκ : 0 < κTilde) :
    0 ≤ filterF κTilde lam := by
  rw [filterF_def]
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    have hpi1 : Real.pi / 2 ≤ Real.pi * κTilde * lam := by
      have hmul : (1 / (2 * κTilde)) * (Real.pi * κTilde) ≤ lam * (Real.pi * κTilde) :=
        mul_le_mul_of_nonneg_right h1.le (by positivity)
      have hdiv : (1 / (2 * κTilde)) * (Real.pi * κTilde) = Real.pi / 2 := by
        field_simp [hκ.ne']
      nlinarith
    have hpi2 : Real.pi * κTilde * lam ≤ Real.pi + Real.pi / 2 := by
      have hmul : lam * (Real.pi * κTilde) ≤ (1 / κTilde) * (Real.pi * κTilde) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have hdiv : (1 / κTilde) * (Real.pi * κTilde) = Real.pi := by field_simp [hκ.ne']
      linarith [Real.pi_pos]
    have hcos : Real.cos (Real.pi * κTilde * lam) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hpi1 hpi2
    linarith
  · push Not at h2
    have hlam_pos : 0 < lam := lt_trans (by positivity) h2
    positivity

/-- Nonnegativity `0 ≤ filterG κTilde lam` for `0 < κTilde` and `0 ≤ lam`. -/
theorem filterG_nonneg {κTilde lam : ℝ} (hκ : 0 < κTilde) (_hlam : 0 ≤ lam) :
    0 ≤ filterG κTilde lam := by
  rw [filterG_def]
  split_ifs with h1 h2
  · norm_num
  · push Not at h1
    have hlam_pos : 0 < lam := lt_trans (by positivity) h1
    have hnonneg : 0 ≤ Real.pi * κTilde * lam := by positivity
    have hpi : Real.pi * κTilde * lam ≤ Real.pi := by
      have hmul : lam * (Real.pi * κTilde) ≤ (1 / κTilde) * (Real.pi * κTilde) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have hdiv : (1 / κTilde) * (Real.pi * κTilde) = Real.pi := by field_simp [hκ.ne']
      nlinarith
    have hsin : 0 ≤ Real.sin (Real.pi * κTilde * lam) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hpi
    positivity
  · exact le_rfl

private lemma half_neg_cos_sq_add_half_sin_sq (θ : ℝ) :
    (-(1 / 2) * Real.cos θ) ^ 2 + ((1 / 2) * Real.sin θ) ^ 2 = 1 / 4 := by
  calc (-(1 / 2) * Real.cos θ) ^ 2 + ((1 / 2) * Real.sin θ) ^ 2
      = (1 / 4) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = 1 / 4 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Strict positivity `0 < filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2` for all `lam : ℝ`
when `0 < κTilde`. -/
theorem filterF_sq_add_filterG_sq_pos {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    0 < filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 := by
  rw [filterF_def, filterG_def]
  split_ifs with h1 h2
  · norm_num
  · rw [half_neg_cos_sq_add_half_sin_sq]; norm_num
  · push Not at h2
    have hlam_pos : 0 < lam := lt_trans (by positivity) h2
    positivity

/-- Uniform upper bound `filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 ≤ 1 / 4` for `0 < κTilde`.
-/
theorem filterF_sq_add_filterG_sq_le_one_fourth {κTilde lam : ℝ} (hκ : 0 < κTilde) :
    filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 ≤ 1 / 4 := by
  rw [filterF_def, filterG_def]
  split_ifs with h1 h2
  · norm_num
  · rw [half_neg_cos_sq_add_half_sin_sq]
  · push Not at h2
    have hkl : 1 ≤ κTilde * lam := (div_le_iff₀' hκ).mp h2.le
    have hsq : 1 ≤ (κTilde * lam) ^ 2 := one_le_pow₀ hkl
    have hden : (4 : ℝ) ≤ 4 * (κTilde * lam) ^ 2 := by linarith
    rw [show (1 / (2 * κTilde * lam)) ^ 2 + 0 ^ 2 = 1 / (4 * (κTilde * lam) ^ 2) by ring]
    exact one_div_le_one_div_of_le (by norm_num) hden

/-- Lower bound `1 / (4 * κTilde ^ 2) ≤ filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2` for
`1 ≤ κTilde` and `lam ≤ 1`. -/
theorem filterF_sq_add_filterG_sq_ge {κTilde lam : ℝ} (hκ : 1 ≤ κTilde) (hlam : lam ≤ 1) :
    1 / (4 * κTilde ^ 2) ≤ filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 := by
  have hκ_pos : 0 < κTilde := lt_of_lt_of_le zero_lt_one hκ
  have hκ_sq : 1 ≤ κTilde ^ 2 := one_le_pow₀ hκ
  rw [filterF_def, filterG_def]
  split_ifs with h1 h2
  · have h4 : (4 : ℝ) ≤ 4 * κTilde ^ 2 := by linarith
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
    linarith
  · rw [half_neg_cos_sq_add_half_sin_sq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · push Not at h2
    have hlam_pos : 0 < lam := lt_trans (by positivity) h2
    have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith
    have hden : 4 * (κTilde * lam) ^ 2 ≤ 4 * κTilde ^ 2 := by nlinarith [sq_nonneg κTilde]
    rw [show (1 / (2 * κTilde * lam)) ^ 2 + 0 ^ 2 = 1 / (4 * (κTilde * lam) ^ 2) by ring]
    exact one_div_le_one_div_of_le (by positivity) hden

/-- Controlled-rotation flag ket
`|h(λ)⟩ = f(λ)|well⟩ + g(λ)|ill⟩ + √(1 - f(λ)^2 - g(λ)^2)|nothing⟩`. -/
noncomputable def flagState (κTilde lam : ℝ) : EuclideanSpace ℂ FlagQutrit :=
  (filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well +
    (filterG κTilde lam : ℂ) • flagBasis FlagQutrit.ill +
    (filterW κTilde lam : ℂ) • flagBasis FlagQutrit.nothing

/-- Clock-cutoff flag ket leaving register `S` in `|nothing⟩` for clock indices `k > K`. -/
noncomputable def flagStateCutoff (κTilde : ℝ) (K : ℕ) (k : ℕ) (lam : ℝ) :
    EuclideanSpace ℂ FlagQutrit :=
  if k ≤ K then flagState κTilde lam else flagBasis FlagQutrit.nothing

theorem flagState_def (κTilde lam : ℝ) :
    flagState κTilde lam =
      (filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well +
        (filterG κTilde lam : ℂ) • flagBasis FlagQutrit.ill +
        (filterW κTilde lam : ℂ) • flagBasis FlagQutrit.nothing := by rfl

theorem flagStateCutoff_def (κTilde : ℝ) (K k : ℕ) (lam : ℝ) :
    flagStateCutoff κTilde K k lam =
      if k ≤ K then flagState κTilde lam else flagBasis FlagQutrit.nothing := by rfl

@[simp]
theorem flagState_apply_nothing (κTilde lam : ℝ) :
    flagState κTilde lam FlagQutrit.nothing = (filterW κTilde lam : ℂ) := by
  simp [flagState]

@[simp]
theorem flagState_apply_well (κTilde lam : ℝ) :
    flagState κTilde lam FlagQutrit.well = (filterF κTilde lam : ℂ) := by
  simp [flagState]

@[simp]
theorem flagState_apply_ill (κTilde lam : ℝ) :
    flagState κTilde lam FlagQutrit.ill = (filterG κTilde lam : ℂ) := by
  simp [flagState]

/-- Squared norm `‖flagState κTilde lam‖^2 = 1` for `0 < κTilde`. -/
theorem norm_sq_flagState {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    ‖flagState κTilde lam‖ ^ 2 = 1 := by
  have hle := filterF_sq_add_filterG_sq_le_one_fourth hκ (lam := lam)
  have hsub : 0 ≤ 1 - filterF κTilde lam ^ 2 - filterG κTilde lam ^ 2 := by linarith
  have hinner : (‖flagState κTilde lam‖ ^ 2 : ℂ) = ⟪flagState κTilde lam, flagState κTilde lam⟫ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (flagState κTilde lam)).symm
  have hexp : ⟪flagState κTilde lam, flagState κTilde lam⟫ =
      ((filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 + filterW κTilde lam ^ 2 : ℝ) : ℂ) := by
    simp only [flagState, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_flagBasis, Complex.conj_ofReal]
    push_cast; ring
  rw [hexp] at hinner
  have hre : ‖flagState κTilde lam‖ ^ 2 =
      filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 + filterW κTilde lam ^ 2 := by
    exact_mod_cast hinner
  rw [hre, filterW, Real.sq_sqrt hsub]
  ring

/-- Unit norm `‖flagState κTilde lam‖ = 1` for `0 < κTilde`. -/
theorem norm_flagState {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    ‖flagState κTilde lam‖ = 1 := by
  have hsq := norm_sq_flagState hκ lam
  nlinarith [norm_nonneg (flagState κTilde lam)]

/-- Unit norm `‖flagStateCutoff κTilde K k lam‖ = 1` for `0 < κTilde`. -/
theorem norm_flagStateCutoff {κTilde : ℝ} (hκ : 0 < κTilde) (K k : ℕ) (lam : ℝ) :
    ‖flagStateCutoff κTilde K k lam‖ = 1 := by
  rw [flagStateCutoff_def]
  split_ifs
  · exact norm_flagState hκ lam
  · exact norm_flagBasis FlagQutrit.nothing

/-- Exact complex inner product between two flag kets `flagState`. -/
theorem inner_flagState_eq (κTilde lam₁ lam₂ : ℝ) :
    ⟪flagState κTilde lam₁, flagState κTilde lam₂⟫ =
      ((filterF κTilde lam₁ * filterF κTilde lam₂ +
        filterG κTilde lam₁ * filterG κTilde lam₂ +
        filterW κTilde lam₁ * filterW κTilde lam₂ : ℝ) : ℂ) := by
  simp only [flagState, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_flagBasis, Complex.conj_ofReal]
  push_cast; ring

/-- Real part of the inner product `⟪flagState κTilde lam₁, flagState κTilde lam₂⟫`. -/
theorem re_inner_flagState (κTilde lam₁ lam₂ : ℝ) :
    Complex.re ⟪flagState κTilde lam₁, flagState κTilde lam₂⟫ =
      filterF κTilde lam₁ * filterF κTilde lam₂ +
        filterG κTilde lam₁ * filterG κTilde lam₂ +
        filterW κTilde lam₁ * filterW κTilde lam₂ := by
  rw [inner_flagState_eq, Complex.ofReal_re]

/-- Vanishing imaginary part of `⟪flagState κTilde lam₁, flagState κTilde lam₂⟫`. -/
theorem im_inner_flagState (κTilde lam₁ lam₂ : ℝ) :
    Complex.im ⟪flagState κTilde lam₁, flagState κTilde lam₂⟫ = 0 := by
  rw [inner_flagState_eq, Complex.ofReal_im]

private lemma flagState_fin3_zero_nonneg (κTilde lam : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ (flagQutritSpaceEquiv (flagState κTilde lam)).ofLp ⟨0, by decide⟩ =
      (r : ℂ) := by
  refine ⟨filterW κTilde lam, Real.sqrt_nonneg _, ?_⟩
  change flagQutritSpaceEquiv (flagState κTilde lam) 0 = (filterW κTilde lam : ℂ)
  rw [flagQutritSpaceEquiv_apply, flagQutritEquivFin3_symm_zero, flagState_apply_nothing]

/-- Single-qutrit unitary on `EuclideanSpace ℂ FlagQutrit` mapping
`|nothing⟩_S ↦ flagState κTilde lam` for `0 < κTilde`. -/
noncomputable def flagRotSingle {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    EuclideanSpace ℂ FlagQutrit ≃ₗᵢ[ℂ] EuclideanSpace ℂ FlagQutrit :=
  flagQutritSpaceEquiv.trans
    ((QuantumQuery.unitaryFromZeroReal (by decide) (flagQutritSpaceEquiv (flagState κTilde lam))
      (by rw [flagQutritSpaceEquiv.norm_map, norm_flagState hκ])
      (flagState_fin3_zero_nonneg κTilde lam)).trans flagQutritSpaceEquiv.symm)

@[simp]
theorem flagRotSingle_nothing {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    flagRotSingle hκ lam (flagBasis FlagQutrit.nothing) = flagState κTilde lam := by
  have h0 : flagQutritSpaceEquiv (flagBasis FlagQutrit.nothing) =
      EuclideanSpace.single ⟨0, by decide⟩ 1 := by
    ext i
    rw [flagQutritSpaceEquiv_apply, flagBasis_apply, PiLp.single_apply]
    have heq : (FlagQutrit.nothing = flagQutritEquivFin3.symm i) ↔ i = ⟨0, by decide⟩ := by
      rw [← flagQutritEquivFin3_symm_zero]
      exact ⟨fun h ↦ (flagQutritEquivFin3.symm.injective h).symm, fun h ↦ h ▸ rfl⟩
    simp [heq]
  rw [flagRotSingle, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h0,
    QuantumQuery.unitaryFromZeroReal_zero, flagQutritSpaceEquiv.symm_apply_apply]

/-- Clock-cutoff single-qutrit unitary applying `flagRotSingle` for `k ≤ K` and the identity for
`k > K`. -/
noncomputable def flagRotCutoffSingle {κTilde : ℝ} (hκ : 0 < κTilde) (K k : ℕ) (lam : ℝ) :
    EuclideanSpace ℂ FlagQutrit ≃ₗᵢ[ℂ] EuclideanSpace ℂ FlagQutrit :=
  if k ≤ K then flagRotSingle hκ lam else LinearIsometryEquiv.refl ℂ _

@[simp]
theorem flagRotCutoffSingle_nothing {κTilde : ℝ} (hκ : 0 < κTilde) (K k : ℕ) (lam : ℝ) :
    flagRotCutoffSingle hκ K k lam (flagBasis FlagQutrit.nothing) =
      flagStateCutoff κTilde K k lam := by
  rw [flagRotCutoffSingle, flagStateCutoff_def]
  split_ifs
  · exact flagRotSingle_nothing hκ lam
  · rfl

/-! ### Final Circuit States and Appendix A Inner-Product Expansion -/

namespace HHLCircuit

/-- Strict positivity `0 < cfg.κTilde` of the filter condition-number parameter. -/
theorem κTilde_pos (cfg : HHLCircuit) : 0 < cfg.κTilde :=
  lt_of_lt_of_le zero_lt_one cfg.hκTilde

/-- Strict positivity `0 < cfg.κ` of the condition-number parameter. -/
theorem κ_pos (cfg : HHLCircuit) : 0 < cfg.κ :=
  lt_of_lt_of_le zero_lt_one cfg.hκ

/-- Clock-controlled eigenvalue-inversion flag rotation unitary `R_h` on `HHLState N T`. -/
noncomputable def flagRotOp (cfg : HHLCircuit) :
    HHLState cfg.dimI cfg.dimC ≃ₗᵢ[ℂ] HHLState cfg.dimI cfg.dimC :=
  controlledFlagOp (fun k ↦ flagRotSingle cfg.κTilde_pos (cfg.approxEig k))

/-- Clock-cutoff controlled flag rotation unitary on `HHLState N T`. -/
noncomputable def flagRotCutoffOp (cfg : HHLCircuit) (K : ℕ) :
    HHLState cfg.dimI cfg.dimC ≃ₗᵢ[ℂ] HHLState cfg.dimI cfg.dimC :=
  controlledFlagOp (fun k ↦ flagRotCutoffSingle cfg.κTilde_pos K k (cfg.approxEig k))

/-- Complete HHL matrix-inversion unitary `U_invert = (P† ⊗ I_S) ∘ R_h ∘ (P ⊗ I_S)` on
`HHLState N T`. -/
noncomputable def invertOp (cfg : HHLCircuit) :
    HHLState cfg.dimI cfg.dimC ≃ₗᵢ[ℂ] HHLState cfg.dimI cfg.dimC :=
  cfg.qpeFullOp.trans (cfg.flagRotOp.trans cfg.qpeFullOp.symm)

/-- Cutoff variant of the complete HHL matrix-inversion unitary `U_invert`. -/
noncomputable def invertCutoffOp (cfg : HHLCircuit) (K : ℕ) :
    HHLState cfg.dimI cfg.dimC ≃ₗᵢ[ℂ] HHLState cfg.dimI cfg.dimC :=
  cfg.qpeFullOp.trans ((cfg.flagRotCutoffOp K).trans cfg.qpeFullOp.symm)

/-- General pre-inverse-QPE state parameterized by a clock-indexed flag ket `flagFn k`. -/
noncomputable def preInvQPEStateWith (cfg : HHLCircuit)
    (flagFn : Fin cfg.dimC → EuclideanSpace ℂ FlagQutrit) : HHLState cfg.dimI cfg.dimC :=
  ∑ j : Fin cfg.dimI, cfg.beta j •
    ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
      ketProd (cfg.u j) (EuclideanSpace.single k 1) (flagFn k)

theorem preInvQPEStateWith_def (cfg : HHLCircuit)
    (flagFn : Fin cfg.dimC → EuclideanSpace ℂ FlagQutrit) :
    cfg.preInvQPEStateWith flagFn =
      ∑ j : Fin cfg.dimI, cfg.beta j •
        ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
          ketProd (cfg.u j) (EuclideanSpace.single k 1) (flagFn k) := by rfl

/-- State `|Φ₄⟩` after controlled flag rotation and before inverse QPE. -/
noncomputable def preInvQPEState (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  cfg.preInvQPEStateWith (fun k ↦ flagState cfg.κTilde (cfg.approxEig k))

theorem preInvQPEState_def (cfg : HHLCircuit) :
    cfg.preInvQPEState =
      cfg.preInvQPEStateWith (fun k ↦ flagState cfg.κTilde (cfg.approxEig k)) := by rfl

/-- Equality `cfg.flagRotOp cfg.postQPEState = cfg.preInvQPEState` connecting the controlled flag
rotation unitary to `|Φ₄⟩`. -/
theorem flagRotOp_postQPEState (cfg : HHLCircuit) :
    cfg.flagRotOp cfg.postQPEState = cfg.preInvQPEState := by
  rw [flagRotOp, cfg.postQPEState_eq, preInvQPEState, preInvQPEStateWith_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, controlledFlagOp_ketProd_single, flagRotSingle_nothing]

/-- Practical HHL final state `|Φ_f⟩ = (P† ⊗ I_S) |Φ₄⟩`. -/
noncomputable def practicalFinalState (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  cfg.qpeFullOp.symm cfg.preInvQPEState

/-- Equality `cfg.invertOp cfg.initialState = cfg.practicalFinalState` showing that the unitary
circuit `U_invert` prepares `|Φ_f⟩` from `|Φ₀⟩`. -/
theorem invertOp_initialState (cfg : HHLCircuit) :
    cfg.invertOp cfg.initialState = cfg.practicalFinalState := by
  rw [invertOp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    show cfg.qpeFullOp cfg.initialState = cfg.postQPEState from rfl,
    cfg.flagRotOp_postQPEState, practicalFinalState]

/-- Ideal HHL final state `|Φ̄_f⟩ = ∑_{j=0}^{N-1} β_j |u_j⟩_I |0⟩_C |h(λ_j)⟩_S`. -/
noncomputable def idealFinalState (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  ∑ j : Fin cfg.dimI, cfg.beta j •
    ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1) (flagState cfg.κTilde (cfg.eig j))

/-- Cutoff variant of `|Φ₄⟩` using `flagStateCutoff cfg.κTilde K k (cfg.approxEig k)`. -/
noncomputable def preInvQPEStateCutoff (cfg : HHLCircuit) (K : ℕ) : HHLState cfg.dimI cfg.dimC :=
  cfg.preInvQPEStateWith (fun k ↦ flagStateCutoff cfg.κTilde K k (cfg.approxEig k))

theorem preInvQPEStateCutoff_def (cfg : HHLCircuit) (K : ℕ) :
    cfg.preInvQPEStateCutoff K =
      cfg.preInvQPEStateWith (fun k ↦ flagStateCutoff cfg.κTilde K k (cfg.approxEig k)) := by rfl

/-- Cutoff variant of the practical HHL final state `|Φ_f⟩`. -/
noncomputable def practicalFinalStateCutoff (cfg : HHLCircuit) (K : ℕ) :
    HHLState cfg.dimI cfg.dimC :=
  cfg.qpeFullOp.symm (cfg.preInvQPEStateCutoff K)

/-- Equality `(cfg.invertCutoffOp K) cfg.initialState = cfg.practicalFinalStateCutoff K`. -/
theorem invertCutoffOp_initialState (cfg : HHLCircuit) (K : ℕ) :
    cfg.invertCutoffOp K cfg.initialState = cfg.practicalFinalStateCutoff K := by
  rw [invertCutoffOp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    show cfg.qpeFullOp cfg.initialState = cfg.postQPEState from rfl,
    practicalFinalStateCutoff]
  congr 1
  rw [flagRotCutoffOp, cfg.postQPEState_eq, preInvQPEStateCutoff, preInvQPEStateWith_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, controlledFlagOp_ketProd_single, flagRotCutoffSingle_nothing]

theorem practicalFinalState_def (cfg : HHLCircuit) :
    cfg.practicalFinalState = cfg.qpeFullOp.symm cfg.preInvQPEState := by rfl

theorem idealFinalState_def (cfg : HHLCircuit) :
    cfg.idealFinalState = ∑ j : Fin cfg.dimI, cfg.beta j •
      ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
        (flagState cfg.κTilde (cfg.eig j)) := by rfl

theorem practicalFinalStateCutoff_def (cfg : HHLCircuit) (K : ℕ) :
    cfg.practicalFinalStateCutoff K = cfg.qpeFullOp.symm (cfg.preInvQPEStateCutoff K) := by rfl

private lemma norm_sq_preInvQPEStateWith (cfg : HHLCircuit)
    (flagFn : Fin cfg.dimC → EuclideanSpace ℂ FlagQutrit)
    (hflag : ∀ k : Fin cfg.dimC, ‖flagFn k‖ = 1) :
    ‖cfg.preInvQPEStateWith flagFn‖ ^ 2 = 1 := by
  let v : Fin cfg.dimI × Fin cfg.dimC → HHLState cfg.dimI cfg.dimC := fun p ↦
    ketProd (cfg.u p.1) (EuclideanSpace.single p.2 1) (flagFn p.2)
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro p₁ p₂
    dsimp [v]
    rw [inner_ketProd]
    rcases eq_or_ne p₁.1 p₂.1 with hj | hj
    · rw [hj, cfg.inner_u_self p₂.1]
      rcases eq_or_ne p₁.2 p₂.2 with hk | hk
      · have hp : p₁ = p₂ := Prod.ext hj hk
        subst hp
        rw [inner_single_single]
        simp [hflag]
      · have hp : p₁ ≠ p₂ := fun h ↦ hk (congrArg Prod.snd h)
        rw [inner_single_single]
        simp [hk, hp]
    · have hp : p₁ ≠ p₂ := fun h ↦ hj (congrArg Prod.fst h)
      have hij : ⟪cfg.u p₁.1, cfg.u p₂.1⟫ = 0 := cfg.u_orthonormal.2 hj
      simp [hij, hp]
  have hrew : cfg.preInvQPEStateWith flagFn =
      ∑ p : Fin cfg.dimI × Fin cfg.dimC, (cfg.beta p.1 * cfg.qpeAmp p.2 p.1) • v p := by
    rw [preInvQPEStateWith, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
  rw [hrew, norm_sq_sum_smul_of_orthonormal horth]
  simp_rw [norm_mul, mul_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, cfg.sum_norm_sq_qpeAmp, mul_one, cfg.sum_norm_sq_beta]

/-- Squared norm `‖cfg.preInvQPEState‖^2 = 1`. -/
theorem norm_sq_preInvQPEState (cfg : HHLCircuit) : ‖cfg.preInvQPEState‖ ^ 2 = 1 :=
  cfg.norm_sq_preInvQPEStateWith _ fun k ↦ norm_flagState cfg.κTilde_pos (cfg.approxEig k)

/-- Unit norm `‖cfg.practicalFinalState‖ = 1` of the practical final state `|Φ_f⟩`. -/
theorem norm_practicalFinalState (cfg : HHLCircuit) : ‖cfg.practicalFinalState‖ = 1 := by
  rw [practicalFinalState, cfg.qpeFullOp.symm.norm_map]
  have hsq := cfg.norm_sq_preInvQPEState
  nlinarith [norm_nonneg cfg.preInvQPEState]

/-- Squared norm `‖cfg.preInvQPEStateCutoff K‖^2 = 1`. -/
theorem norm_sq_preInvQPEStateCutoff (cfg : HHLCircuit) (K : ℕ) :
    ‖cfg.preInvQPEStateCutoff K‖ ^ 2 = 1 :=
  cfg.norm_sq_preInvQPEStateWith _ fun k ↦
    norm_flagStateCutoff cfg.κTilde_pos K k (cfg.approxEig k)

/-- Unit norm `‖cfg.practicalFinalStateCutoff K‖ = 1` of the cutoff practical final state. -/
theorem norm_practicalFinalStateCutoff (cfg : HHLCircuit) (K : ℕ) :
    ‖cfg.practicalFinalStateCutoff K‖ = 1 := by
  rw [practicalFinalStateCutoff, cfg.qpeFullOp.symm.norm_map]
  have hsq := cfg.norm_sq_preInvQPEStateCutoff K
  nlinarith [norm_nonneg (cfg.preInvQPEStateCutoff K)]

/-- Unit norm `‖cfg.idealFinalState‖ = 1` of the ideal final state `|Φ̄_f⟩`. -/
theorem norm_idealFinalState (cfg : HHLCircuit) : ‖cfg.idealFinalState‖ = 1 := by
  let w : Fin cfg.dimI → HHLState cfg.dimI cfg.dimC := fun j ↦
    ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1) (flagState cfg.κTilde (cfg.eig j))
  have horth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    dsimp [w]
    rw [inner_ketProd]
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · rw [inner_single_single, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (flagState _ _),
        norm_flagState cfg.κTilde_pos]
      simp
    · have hij : ⟪cfg.u j₁, cfg.u j₂⟫ = 0 := cfg.u_orthonormal.2 hj
      simp [hij, hj]
  have hsq : ‖cfg.idealFinalState‖ ^ 2 = 1 := by
    rw [idealFinalState]
    change ‖∑ j : Fin cfg.dimI, cfg.beta j • w j‖ ^ 2 = 1
    rw [norm_sq_sum_smul_of_orthonormal horth, cfg.sum_norm_sq_beta]
  nlinarith [norm_nonneg cfg.idealFinalState]

/-- Action of `P ⊗ I_S` on the ideal final state `|Φ̄_f⟩`. -/
theorem qpeFullOp_idealFinalState (cfg : HHLCircuit) :
    cfg.qpeFullOp cfg.idealFinalState =
      ∑ j : Fin cfg.dimI, cfg.beta j •
        ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
          ketProd (cfg.u j) (EuclideanSpace.single k 1) (flagState cfg.κTilde (cfg.eig j)) := by
  rw [idealFinalState, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, cfg.qpeFullOp_ketProd_zero]

private lemma inner_invQPE_preInvQPEStateWith_idealFinalState (cfg : HHLCircuit)
    (flagFn : Fin cfg.dimC → EuclideanSpace ℂ FlagQutrit) :
    ⟪cfg.qpeFullOp.symm (cfg.preInvQPEStateWith flagFn), cfg.idealFinalState⟫ =
      ∑ j : Fin cfg.dimI, ∑ k : Fin cfg.dimC,
        ((‖cfg.beta j‖ ^ 2 : ℝ) : ℂ) * ((‖cfg.qpeAmp k j‖ ^ 2 : ℝ) : ℂ) *
          ⟪flagFn k, flagState cfg.κTilde (cfg.eig j)⟫ := by
  have hadj : ⟪cfg.qpeFullOp.symm (cfg.preInvQPEStateWith flagFn), cfg.idealFinalState⟫ =
      ⟪cfg.preInvQPEStateWith flagFn, cfg.qpeFullOp cfg.idealFinalState⟫ := by
    simpa using cfg.qpeFullOp.symm.inner_map_eq_flip
      (cfg.preInvQPEStateWith flagFn) cfg.idealFinalState
  rw [hadj, preInvQPEStateWith, qpeFullOp_idealFinalState]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_ketProd,
    cfg.inner_u_eq_ite, inner_single_single, mul_assoc]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_eq_single j' (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j') h)]
  · rw [Finset.sum_eq_single k' (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k') h)]
    · have hb : cfg.beta j' * (starRingEnd ℂ) (cfg.beta j') =
          ((‖cfg.beta j'‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have ha : cfg.qpeAmp k' j' * (starRingEnd ℂ) (cfg.qpeAmp k' j') =
          ((‖cfg.qpeAmp k' j'‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [↓reduceIte]
      rw [← hb, ← ha]
      ring
    · simp [hk]
  · simp [hj]

/-- Exact complex inner product `⟪Φ_f, Φ̄_f⟫` between the practical and ideal final states. -/
theorem inner_practicalFinalState_idealFinalState (cfg : HHLCircuit) :
    ⟪cfg.practicalFinalState, cfg.idealFinalState⟫ =
      ∑ j : Fin cfg.dimI, ∑ k : Fin cfg.dimC,
        ((‖cfg.beta j‖ ^ 2 : ℝ) : ℂ) * ((‖cfg.qpeAmp k j‖ ^ 2 : ℝ) : ℂ) *
          ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ :=
  cfg.inner_invQPE_preInvQPEStateWith_idealFinalState _

/-- Real part of `⟪Φ_f, Φ̄_f⟫` expanded over eigenstate weights `‖β_j‖^2` and QPE probabilities
`‖α_{k|j}‖^2`. -/
theorem re_inner_practicalFinalState_idealFinalState (cfg : HHLCircuit) :
    Complex.re ⟪cfg.practicalFinalState, cfg.idealFinalState⟫ =
      ∑ j : Fin cfg.dimI, ∑ k : Fin cfg.dimC,
        ‖cfg.beta j‖ ^ 2 * ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
  rw [inner_practicalFinalState_idealFinalState]
  simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact complex inner product between the cutoff practical final state and the ideal final
state. -/
theorem inner_practicalFinalStateCutoff_idealFinalState (cfg : HHLCircuit) (K : ℕ) :
    ⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫ =
      ∑ j : Fin cfg.dimI, ∑ k : Fin cfg.dimC,
        ((‖cfg.beta j‖ ^ 2 : ℝ) : ℂ) * ((‖cfg.qpeAmp k j‖ ^ 2 : ℝ) : ℂ) *
          ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ :=
  cfg.inner_invQPE_preInvQPEStateWith_idealFinalState _

/-- Real part of the inner product between the cutoff practical final state and the ideal final
state. -/
theorem re_inner_practicalFinalStateCutoff_idealFinalState (cfg : HHLCircuit) (K : ℕ) :
    Complex.re ⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫ =
      ∑ j : Fin cfg.dimI, ∑ k : Fin cfg.dimC,
        ‖cfg.beta j‖ ^ 2 * ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
            flagState cfg.κTilde (cfg.eig j)⟫ := by
  rw [inner_practicalFinalStateCutoff_idealFinalState]
  simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

end HHLCircuit

end Papers.arxiv_2401_17182
