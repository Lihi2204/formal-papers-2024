module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Belhaj, S. E. Ennadifi, L. Jebli,
   "Probing Quantum Entanglement from Quantum Correction to Newtonian Potential Energy",
   arXiv:2401.14342 (v1), https://arxiv.org/abs/2401.14342. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import Papers.arxiv_2401_14342.Evolution
public import Papers.arxiv_2401_14342.Potential
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Gravitational Entanglement Measures, Spectral Entropy, and Physical Bridge

This module formalizes Section 4 and the end-to-end physical entanglement bridge of A. Belhaj,
S. E. Ennadifi, and L. Jebli, *Probing Quantum Entanglement from Quantum Correction to Newtonian
Potential Energy* (`arXiv:2401.14342v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_14342.pureDensityMatrix`,
  `Papers.arxiv_2401_14342.pureDensityMatrix_conjTranspose`,
  `Papers.arxiv_2401_14342.pureDensityMatrix_isHermitian`,
  `Papers.arxiv_2401_14342.pureDensityMatrix_posSemidef`,
  `Papers.arxiv_2401_14342.trace_pureDensityMatrix`,
  `Papers.arxiv_2401_14342.isDensityMatrix_pureDensityMatrix`,
  `Papers.arxiv_2401_14342.statePurity`,
  `Papers.arxiv_2401_14342.statePurity_pureDensityMatrix`,
  `Papers.arxiv_2401_14342.statePurity_maximallyMixed`,
  `Papers.arxiv_2401_14342.linearEntanglementEntropy`: pure-state density operators, state
  purity, maximally mixed purity, and linear entanglement entropy.
- `Papers.arxiv_2401_14342.bipartiteDensityMatrix`,
  `Papers.arxiv_2401_14342.isDensityMatrix_bipartiteDensityMatrix`,
  `Papers.arxiv_2401_14342.statePurity_bipartiteDensityMatrix`,
  `Papers.arxiv_2401_14342.bipartiteDensityMatrix_entry_eq`,
  `Papers.arxiv_2401_14342.reducedDensityLeft`,
  `Papers.arxiv_2401_14342.reducedDensityRight`,
  `Papers.arxiv_2401_14342.realCoherenceQubitDensity`,
  `Papers.arxiv_2401_14342.reducedDensityLeft_eq`,
  `Papers.arxiv_2401_14342.reducedDensityRight_eq`,
  `Papers.arxiv_2401_14342.reducedDensityLeft_eq_reducedDensityRight`,
  `Papers.arxiv_2401_14342.isDensityMatrix_reducedDensityLeft`,
  `Papers.arxiv_2401_14342.isDensityMatrix_reducedDensityRight`: evolved bipartite density matrix,
  partial-trace single-particle reduced density matrices, and their equality.
- `Papers.arxiv_2401_14342.statePurity_realCoherenceQubitDensity`,
  `Papers.arxiv_2401_14342.statePurity_reducedDensityLeft`,
  `Papers.arxiv_2401_14342.statePurity_reducedDensityRight`,
  `Papers.arxiv_2401_14342.linearEntanglementEntropy_reducedDensityLeft`,
  `Papers.arxiv_2401_14342.linearEntanglementEntropy_reducedDensityLeft_eq_sin_sq`,
  `Papers.arxiv_2401_14342.linearEntanglementEntropy_reducedDensityLeft_pos_iff`: reduced-state
  purity, linear entanglement entropy, and exact equivalence with bipartite non-separability.
- `Papers.arxiv_2401_14342.realCoherenceQubitDensity_eq_hadamard_conj`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_realCoherenceQubitDensity`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_reducedDensityLeft`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_reducedDensityRight_eq_left`,
  `Papers.arxiv_2401_14342.reducedDensity_eigenvalue_mem_Icc`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_reducedDensityLeft_nonneg`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_reducedDensityLeft_pos_iff`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_reducedDensityLeft_le_log_two`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_reducedDensityLeft_eq_log_two_iff`,
  `Papers.arxiv_2401_14342.vonNeumannEntropy_reducedDensityLeft_maximal`: Hadamard unitary
  diagonalization, closed-form von Neumann entanglement entropy, nonnegativity, strict positivity
  iff entangled, upper bound $\log 2$, and exact half-integer-$\pi$ maximal entanglement.
- `Papers.arxiv_2401_14342.inducedPhaseShift_quantumCorrection_eq`,
  `Papers.arxiv_2401_14342.gravitational_entanglement_of_small_positive_time`,
  `Papers.arxiv_2401_14342.gravitational_maximal_entanglement_time`,
  `Papers.arxiv_2401_14342.exists_physical_separable_of_ne_two_pi_nat`,
  `Papers.arxiv_2401_14342.exists_intended_domain_gravitational_entanglement_witness`: end-to-end
  physical gravitational potential bridge, small-time entanglement, maximal entanglement time, full
  physical odd-$\pi$ separability counterexample, and intended-domain witness.

## Source correspondence

- `main.tex` (`arXiv:2401.14342v1`, Section 4):
  - Eq. (4.2): `bipartiteDensityMatrix`, `bipartiteDensityMatrix_entry_eq`
  - Eq. (4.3): `statePurity`, `statePurity_pureDensityMatrix`, `statePurity_maximallyMixed`
  - Eq. (4.4): `reducedDensityLeft`, `reducedDensityRight`, `realCoherenceQubitDensity`,
    `reducedDensityLeft_eq`, `reducedDensityRight_eq`, `reducedDensityLeft_eq_reducedDensityRight`
  - Eq. (4.5): `statePurity_reducedDensityLeft`, `statePurity_reducedDensityRight`
  - Eqs. (4.6)–(4.7) (linear entanglement entropy $\varepsilon = 1 - \mathrm{Tr}(\rho_1^2)$ and
    $\varepsilon = \frac{1 - \cos^2(\delta\phi)}{2}$): `linearEntanglementEntropy`,
    `linearEntanglementEntropy_reducedDensityLeft`,
    `linearEntanglementEntropy_reducedDensityLeft_eq_sin_sq`,
    `linearEntanglementEntropy_reducedDensityLeft_pos_iff`
  - Eqs. (4.8)–(4.9) (von Neumann entanglement entropy
    $S(\rho_1) = -\mathrm{Tr}(\rho_1 \log \rho_1)$ and maximal entanglement $S(\rho_1) = \log 2$
    at $\delta\phi = (2n + 1)\frac{\pi}{2}$):
    `realCoherenceQubitDensity_eq_hadamard_conj`, `vonNeumannEntropy_realCoherenceQubitDensity`,
    `vonNeumannEntropy_reducedDensityLeft`, `vonNeumannEntropy_reducedDensityRight_eq_left`,
    `reducedDensity_eigenvalue_mem_Icc`, `vonNeumannEntropy_reducedDensityLeft_nonneg`,
    `vonNeumannEntropy_reducedDensityLeft_pos_iff`,
    `vonNeumannEntropy_reducedDensityLeft_le_log_two`,
    `vonNeumannEntropy_reducedDensityLeft_eq_log_two_iff`,
    `vonNeumannEntropy_reducedDensityLeft_maximal`
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2401_14342

section PureDensityAndPurity

/-- Pure-state density matrix $|\psi\rangle\langle\psi|$ associated with a vector
$\psi \in \ell^2(\iota, \mathbb{C})$, having $(i, j)$ entry $\psi_i \overline{\psi_j}$. -/
noncomputable def pureDensityMatrix {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ψ.ofLp i * star (ψ.ofLp j)

/-- Definitional expansion of `pureDensityMatrix`. -/
theorem pureDensityMatrix_def {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    pureDensityMatrix ψ = Matrix.of fun i j ↦ ψ.ofLp i * star (ψ.ofLp j) :=
  rfl

/-- Entrywise evaluation of `pureDensityMatrix`. -/
@[simp, grind =]
theorem pureDensityMatrix_apply {ι : Type*} (ψ : EuclideanSpace ℂ ι) (i j : ι) :
    pureDensityMatrix ψ i j = ψ.ofLp i * star (ψ.ofLp j) :=
  rfl

/-- The conjugate transpose of a pure-state density matrix equals itself. -/
theorem pureDensityMatrix_conjTranspose {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    (pureDensityMatrix ψ)ᴴ = pureDensityMatrix ψ := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Every pure-state density matrix $|\psi\rangle\langle\psi|$ is Hermitian. -/
theorem pureDensityMatrix_isHermitian {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    (pureDensityMatrix ψ).IsHermitian :=
  pureDensityMatrix_conjTranspose ψ

/-- Every pure-state density matrix $|\psi\rangle\langle\psi|$ on a finite index type is
positive semidefinite. -/
theorem pureDensityMatrix_posSemidef {ι : Type*} [Finite ι] (ψ : EuclideanSpace ℂ ι) :
    (pureDensityMatrix ψ).PosSemidef := by
  have heq :
      pureDensityMatrix ψ = Matrix.vecMulVec (star (star ψ.ofLp)) (star ψ.ofLp) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_star_self (star ψ.ofLp)

/-- The trace of a pure-state density matrix $|\psi\rangle\langle\psi|$ equals $\|\psi\|^2$. -/
theorem trace_pureDensityMatrix {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureDensityMatrix ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  have hcast : (‖ψ‖ ^ 2 : ℂ) = (RCLike.ofReal ‖ψ‖ : ℂ) ^ 2 := rfl
  rw [hcast, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ, PiLp.inner_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, pureDensityMatrix_apply, RCLike.star_def, RCLike.mul_conj,
    inner_self_eq_norm_sq_to_K]

/-- For a normalized state vector $\psi$, `pureDensityMatrix ψ` is a quantum density matrix
(positive semidefinite with unit trace). -/
theorem isDensityMatrix_pureDensityMatrix {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : QuantumInformation.IsNormalizedState ψ) : (pureDensityMatrix ψ).IsDensityMatrix := by
  have hnorm : ‖ψ‖ = 1 := (QuantumInformation.isNormalizedState_iff ψ).mp hψ
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨pureDensityMatrix_posSemidef ψ, ?_⟩
  rw [trace_pureDensityMatrix, hnorm]
  norm_num

/-- Quantum purity $\mathcal{P}(\rho) = \mathrm{Re}\,\mathrm{Tr}(\rho^2)$ of a finite-dimensional
complex matrix $\rho$. -/
noncomputable def statePurity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  RCLike.re (ρ * ρ).trace

/-- Definitional expansion of `statePurity`. -/
theorem statePurity_def {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    statePurity ρ = RCLike.re (ρ * ρ).trace :=
  rfl

/-- Every normalized pure state $|\psi\rangle\langle\psi|$ has unit purity $\mathcal{P}(\rho) = 1$.
-/
theorem statePurity_pureDensityMatrix {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : QuantumInformation.IsNormalizedState ψ) : statePurity (pureDensityMatrix ψ) = 1 := by
  have hnorm : ‖ψ‖ = 1 := (QuantumInformation.isNormalizedState_iff ψ).mp hψ
  have htr : (pureDensityMatrix ψ).trace = 1 := by
    rw [trace_pureDensityMatrix, hnorm]
    norm_num
  have hidemp : pureDensityMatrix ψ * pureDensityMatrix ψ = pureDensityMatrix ψ := by
    ext i k
    rw [Matrix.mul_apply]
    calc
      ∑ j : ι, pureDensityMatrix ψ i j * pureDensityMatrix ψ j k
          = ∑ j : ι, ψ.ofLp i * (ψ.ofLp j * star (ψ.ofLp j)) * star (ψ.ofLp k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [pureDensityMatrix_apply]
            ring
      _ = ψ.ofLp i * (∑ j : ι, ψ.ofLp j * star (ψ.ofLp j)) * star (ψ.ofLp k) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ψ.ofLp i * (pureDensityMatrix ψ).trace * star (ψ.ofLp k) := by
            simp [Matrix.trace]
      _ = pureDensityMatrix ψ i k := by
            rw [htr, mul_one, pureDensityMatrix_apply]
  rw [statePurity_def, hidemp, htr, RCLike.one_re]

/-- On a nonempty $d$-dimensional index type, the maximally mixed state $\frac{1}{d} I_d$
attains purity $\mathcal{P}(\frac{1}{d} I_d) = \frac{1}{d}$. -/
theorem statePurity_maximallyMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    statePurity ((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ)) = (Fintype.card ι : ℝ)⁻¹ := by
  rw [statePurity_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, smul_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, RCLike.natCast_re]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- Linear entanglement entropy $\varepsilon(\rho) = 1 - \mathcal{P}(\rho) =
1 - \mathrm{Re}\,\mathrm{Tr}(\rho^2)$ of a reduced quantum state $\rho$. -/
noncomputable def linearEntanglementEntropy {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  1 - statePurity ρ

/-- Definitional expansion of `linearEntanglementEntropy`. -/
theorem linearEntanglementEntropy_def {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    linearEntanglementEntropy ρ = 1 - statePurity ρ :=
  rfl

end PureDensityAndPurity

section BipartiteAndReducedDensity

private lemma star_exp_neg_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg]

private lemma star_half_mul_exp_neg_I (x : ℝ) :
    star ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (x : ℂ))) =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
  rw [star_mul, star_div₀, star_one, star_ofNat, star_exp_neg_I_mul_ofReal]
  ring

private lemma quarter_exp_add_quarter_exp_neg (θ : ℝ) :
    (1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        (1 / 4 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) =
      ((Real.cos θ / 2 : ℝ) : ℂ) := by
  have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I := by ring
  rw [h1, h2, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  ring

/-- Time-evolved bipartite positional density matrix
$\rho(\tau) = |\psi_{12}(\tau)\rangle\langle\psi_{12}(\tau)|$. -/
noncomputable def bipartiteDensityMatrix (V_g δV_g ℏ τ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pureDensityMatrix (evolvedBipartiteState V_g δV_g ℏ τ)

/-- Definitional expansion of `bipartiteDensityMatrix`. -/
theorem bipartiteDensityMatrix_def (V_g δV_g ℏ τ : ℝ) :
    bipartiteDensityMatrix V_g δV_g ℏ τ =
      pureDensityMatrix (evolvedBipartiteState V_g δV_g ℏ τ) :=
  rfl

/-- Entrywise evaluation of `bipartiteDensityMatrix`. -/
@[simp, grind =]
theorem bipartiteDensityMatrix_apply (V_g δV_g ℏ τ : ℝ) (ab cd : Fin 2 × Fin 2) :
    bipartiteDensityMatrix V_g δV_g ℏ τ ab cd =
      (evolvedBipartiteState V_g δV_g ℏ τ).ofLp ab *
        star ((evolvedBipartiteState V_g δV_g ℏ τ).ofLp cd) :=
  rfl

/-- The evolved bipartite density matrix $\rho(\tau)$ is a density matrix at all times $\tau$. -/
theorem isDensityMatrix_bipartiteDensityMatrix (V_g δV_g ℏ τ : ℝ) :
    (bipartiteDensityMatrix V_g δV_g ℏ τ).IsDensityMatrix := by
  rw [bipartiteDensityMatrix_def]
  exact isDensityMatrix_pureDensityMatrix (isNormalizedState_evolvedBipartiteState V_g δV_g ℏ τ)

/-- The total bipartite state $\rho(\tau)$ remains pure at all times: $\mathcal{P}(\rho(\tau)) = 1$.
-/
theorem statePurity_bipartiteDensityMatrix (V_g δV_g ℏ τ : ℝ) :
    statePurity (bipartiteDensityMatrix V_g δV_g ℏ τ) = 1 := by
  rw [bipartiteDensityMatrix_def]
  exact statePurity_pureDensityMatrix (isNormalizedState_evolvedBipartiteState V_g δV_g ℏ τ)

/-- Explicit entrywise phase formula for the bipartite density matrix $\rho(\tau)$ in terms of the
induced phase shift $\delta\phi = \delta V_g \tau / \hbar$. -/
theorem bipartiteDensityMatrix_entry_eq (V_g δV_g ℏ τ : ℝ) (ab cd : Fin 2 × Fin 2) :
    bipartiteDensityMatrix V_g δV_g ℏ τ ab cd =
      (1 / 4 : ℂ) *
        (if ab.1 = ab.2 then
          if cd.1 = cd.2 then 1 else Complex.exp (Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ))
        else
          if cd.1 = cd.2 then Complex.exp (-Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ))
          else 1) := by
  rw [bipartiteDensityMatrix_apply, evolvedBipartiteState_apply, evolvedBipartiteState_apply]
  by_cases hab : ab.1 = ab.2 <;> by_cases hcd : cd.1 = cd.2
  · simp only [hab, hcd, ↓reduceIte]
    rw [star_half_mul_exp_neg_I]
    have hexp :
        Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) *
          Complex.exp (Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)))
          = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) *
              Complex.exp (Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * 1 := by rw [hexp]
  · simp only [hab, hcd, ↓reduceIte]
    rw [star_half_mul_exp_neg_I]
    have hexp :
        Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) *
          Complex.exp (Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) =
          Complex.exp (Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ)) := by
      rw [← Complex.exp_add, ← oppDirPhase_sub_sameDirPhase V_g δV_g ℏ τ]
      congr 1
      push_cast
      ring
    calc
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * (oppDirPhase V_g ℏ τ : ℂ)))
          = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) *
              Complex.exp (Complex.I * (oppDirPhase V_g ℏ τ : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * Complex.exp (Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ)) := by rw [hexp]
  · simp only [hab, hcd, ↓reduceIte]
    rw [star_half_mul_exp_neg_I]
    have hexp :
        Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) *
          Complex.exp (Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) =
          Complex.exp (-Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ)) := by
      rw [← Complex.exp_add, ← oppDirPhase_sub_sameDirPhase V_g δV_g ℏ τ]
      congr 1
      push_cast
      ring
    calc
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)))
          = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) *
              Complex.exp (Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * Complex.exp (-Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ)) := by rw [hexp]
  · simp only [hab, hcd, ↓reduceIte]
    rw [star_half_mul_exp_neg_I]
    have hexp :
        Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) *
          Complex.exp (Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * (oppDirPhase V_g ℏ τ : ℂ)))
          = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) *
              Complex.exp (Complex.I * (oppDirPhase V_g ℏ τ : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * 1 := by rw [hexp]

/-- Reduced density matrix $\rho_1(\tau) = \mathrm{Tr}_2(\rho(\tau))$ of the first particle
obtained by tracing out the second subsystem. -/
noncomputable def reducedDensityLeft (V_g δV_g ℏ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.partialTraceRight (bipartiteDensityMatrix V_g δV_g ℏ τ)

/-- Definitional expansion of `reducedDensityLeft`. -/
theorem reducedDensityLeft_def (V_g δV_g ℏ τ : ℝ) :
    reducedDensityLeft V_g δV_g ℏ τ =
      Matrix.partialTraceRight (bipartiteDensityMatrix V_g δV_g ℏ τ) :=
  rfl

/-- Reduced density matrix $\rho_2(\tau) = \mathrm{Tr}_1(\rho(\tau))$ of the second particle
obtained by tracing out the first subsystem. -/
noncomputable def reducedDensityRight (V_g δV_g ℏ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.partialTraceLeft (bipartiteDensityMatrix V_g δV_g ℏ τ)

/-- Definitional expansion of `reducedDensityRight`. -/
theorem reducedDensityRight_def (V_g δV_g ℏ τ : ℝ) :
    reducedDensityRight V_g δV_g ℏ τ =
      Matrix.partialTraceLeft (bipartiteDensityMatrix V_g δV_g ℏ τ) :=
  rfl

/-- Single-qubit density matrix $\frac{1}{2}\begin{pmatrix} 1 & c \\ c & 1 \end{pmatrix}$ with
equal diagonal populations $1/2$ and real off-diagonal coherence $c/2$. -/
noncomputable def realCoherenceQubitDensity (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℂ) else ((c / 2 : ℝ) : ℂ)

/-- Definitional expansion of `realCoherenceQubitDensity`. -/
theorem realCoherenceQubitDensity_def (c : ℝ) :
    realCoherenceQubitDensity c =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℂ) else ((c / 2 : ℝ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `realCoherenceQubitDensity`. -/
@[simp, grind =]
theorem realCoherenceQubitDensity_apply (c : ℝ) (i j : Fin 2) :
    realCoherenceQubitDensity c i j =
      if i = j then (1 / 2 : ℂ) else ((c / 2 : ℝ) : ℂ) :=
  rfl

/-- Closed-form matrix expression for the first subsystem reduced density matrix
$\rho_1(\tau) = \frac{1}{2}\begin{pmatrix} 1 & \cos(\delta\phi) \\ \cos(\delta\phi) & 1
\end{pmatrix}$. -/
theorem reducedDensityLeft_eq (V_g δV_g ℏ τ : ℝ) :
    reducedDensityLeft V_g δV_g ℏ τ =
      realCoherenceQubitDensity (Real.cos (inducedPhaseShift δV_g ℏ τ)) := by
  ext i j
  rw [reducedDensityLeft_def, Matrix.partialTraceRight_apply, Fin.sum_univ_two,
    bipartiteDensityMatrix_entry_eq, bipartiteDensityMatrix_entry_eq,
    realCoherenceQubitDensity_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one]
    norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact quarter_exp_add_quarter_exp_neg (inducedPhaseShift δV_g ℏ τ)
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [add_comm]
    exact quarter_exp_add_quarter_exp_neg (inducedPhaseShift δV_g ℏ τ)
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one]
    norm_num

/-- Closed-form matrix expression for the second subsystem reduced density matrix
$\rho_2(\tau) = \frac{1}{2}\begin{pmatrix} 1 & \cos(\delta\phi) \\ \cos(\delta\phi) & 1
\end{pmatrix}$. -/
theorem reducedDensityRight_eq (V_g δV_g ℏ τ : ℝ) :
    reducedDensityRight V_g δV_g ℏ τ =
      realCoherenceQubitDensity (Real.cos (inducedPhaseShift δV_g ℏ τ)) := by
  ext i j
  rw [reducedDensityRight_def, Matrix.partialTraceLeft_apply, Fin.sum_univ_two,
    bipartiteDensityMatrix_entry_eq, bipartiteDensityMatrix_entry_eq,
    realCoherenceQubitDensity_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one]
    norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact quarter_exp_add_quarter_exp_neg (inducedPhaseShift δV_g ℏ τ)
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [add_comm]
    exact quarter_exp_add_quarter_exp_neg (inducedPhaseShift δV_g ℏ τ)
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one]
    norm_num

/-- Symmetry of the reduced states: $\rho_1(\tau) = \rho_2(\tau)$ for all parameters. -/
theorem reducedDensityLeft_eq_reducedDensityRight (V_g δV_g ℏ τ : ℝ) :
    reducedDensityLeft V_g δV_g ℏ τ = reducedDensityRight V_g δV_g ℏ τ := by
  rw [reducedDensityLeft_eq, reducedDensityRight_eq]

/-- The first subsystem reduced density matrix $\rho_1(\tau)$ is a valid density matrix. -/
theorem isDensityMatrix_reducedDensityLeft (V_g δV_g ℏ τ : ℝ) :
    (reducedDensityLeft V_g δV_g ℏ τ).IsDensityMatrix := by
  have h := isDensityMatrix_bipartiteDensityMatrix V_g δV_g ℏ τ
  rw [reducedDensityLeft_def, Matrix.isDensityMatrix_iff]
  exact ⟨h.posSemidef.partialTraceRight, (Matrix.trace_partialTraceRight _).trans h.trace⟩

/-- The second subsystem reduced density matrix $\rho_2(\tau)$ is a valid density matrix. -/
theorem isDensityMatrix_reducedDensityRight (V_g δV_g ℏ τ : ℝ) :
    (reducedDensityRight V_g δV_g ℏ τ).IsDensityMatrix := by
  have h := isDensityMatrix_bipartiteDensityMatrix V_g δV_g ℏ τ
  rw [reducedDensityRight_def, Matrix.isDensityMatrix_iff]
  exact ⟨h.posSemidef.partialTraceLeft, (Matrix.trace_partialTraceLeft _).trans h.trace⟩

end BipartiteAndReducedDensity

section PurityAndLinearEntropy

/-- Purity of `realCoherenceQubitDensity c` equals $(1 + c^2) / 2$. -/
theorem statePurity_realCoherenceQubitDensity (c : ℝ) :
    statePurity (realCoherenceQubitDensity c) = (1 + c ^ 2) / 2 := by
  rw [statePurity_def, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, realCoherenceQubitDensity_apply,
    ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, map_add]
  have hhalf : RCLike.re ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (1 / 4 : ℝ) := by norm_num
  have hcoh : RCLike.re (((c / 2 : ℝ) : ℂ) * ((c / 2 : ℝ) : ℂ)) = (c / 2) ^ 2 := by
    simp only [RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  rw [hhalf, hcoh]
  ring

/-- Purity of the first subsystem reduced density matrix $\rho_1(\tau)$ equals
$\frac{1 + \cos^2(\delta\phi)}{2}$. -/
theorem statePurity_reducedDensityLeft (V_g δV_g ℏ τ : ℝ) :
    statePurity (reducedDensityLeft V_g δV_g ℏ τ) =
      (1 + Real.cos (inducedPhaseShift δV_g ℏ τ) ^ 2) / 2 := by
  rw [reducedDensityLeft_eq, statePurity_realCoherenceQubitDensity]

/-- Purity of the second subsystem reduced density matrix $\rho_2(\tau)$ equals
$\frac{1 + \cos^2(\delta\phi)}{2}$. -/
theorem statePurity_reducedDensityRight (V_g δV_g ℏ τ : ℝ) :
    statePurity (reducedDensityRight V_g δV_g ℏ τ) =
      (1 + Real.cos (inducedPhaseShift δV_g ℏ τ) ^ 2) / 2 := by
  rw [reducedDensityRight_eq, statePurity_realCoherenceQubitDensity]

/-- Linear entanglement entropy $\varepsilon = 1 - \mathrm{Tr}(\rho_1^2(\tau))$ expressed in
terms of $\cos(\delta\phi)$ as $\frac{1 - \cos^2(\delta\phi)}{2}$. -/
theorem linearEntanglementEntropy_reducedDensityLeft (V_g δV_g ℏ τ : ℝ) :
    linearEntanglementEntropy (reducedDensityLeft V_g δV_g ℏ τ) =
      (1 - Real.cos (inducedPhaseShift δV_g ℏ τ) ^ 2) / 2 := by
  rw [linearEntanglementEntropy_def, statePurity_reducedDensityLeft]
  ring

/-- Trigonometric sine-squared form of the linear entanglement entropy:
$\varepsilon = \frac{1}{2}\sin^2(\delta\phi)$. -/
theorem linearEntanglementEntropy_reducedDensityLeft_eq_sin_sq (V_g δV_g ℏ τ : ℝ) :
    linearEntanglementEntropy (reducedDensityLeft V_g δV_g ℏ τ) =
      Real.sin (inducedPhaseShift δV_g ℏ τ) ^ 2 / 2 := by
  rw [linearEntanglementEntropy_reducedDensityLeft]
  have h := Real.sin_sq_add_cos_sq (inducedPhaseShift δV_g ℏ τ)
  linarith

/-- Strict positivity of the linear entanglement entropy $\varepsilon > 0$ holds if and only if
the evolved bipartite state $|\psi_{12}(\tau)\rangle$ is non-separable (entangled). -/
theorem linearEntanglementEntropy_reducedDensityLeft_pos_iff (V_g δV_g ℏ τ : ℝ) :
    0 < linearEntanglementEntropy (reducedDensityLeft V_g δV_g ℏ τ) ↔
      ¬ IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) := by
  rw [linearEntanglementEntropy_reducedDensityLeft_eq_sin_sq,
    not_isSeparable_evolvedBipartiteState_iff]
  have hpos : 0 < Real.sin (inducedPhaseShift δV_g ℏ τ) ^ 2 / 2 ↔
      Real.sin (inducedPhaseShift δV_g ℏ τ) ≠ 0 := by
    constructor
    · intro h hsin
      rw [hsin] at h
      norm_num at h
    · intro hsin
      exact div_pos (sq_pos_of_ne_zero hsin) (by norm_num)
  rw [hpos, ne_eq, Real.sin_eq_zero_iff]
  constructor
  · intro hnot k hk
    exact hnot ⟨k, hk.symm⟩
  · rintro h ⟨k, hk⟩
    exact h k hk.symm

end PurityAndLinearEntropy

section VonNeumannEntropy

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
    one_div]

private lemma inv_sqrt_two_sq :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
  rw [sq, inv_sqrt_two_mul_self]

private lemma cfc_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (Matrix.diagonal fun i : ι ↦ (d i : ℂ)) =
      Matrix.diagonal fun i : ι ↦ (f (d i) : ℂ) := by
  have hD : (Matrix.diagonal fun i : ι ↦ (d i : ℂ)).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun ι ℂ).toBasis.ext fun k ↦ ?_)
  have heig : Matrix.toEuclideanLin (Matrix.diagonal fun i : ι ↦ (d i : ℂ))
      (EuclideanSpace.basisFun ι ℂ k) = (d k : ℂ) • EuclideanSpace.basisFun ι ℂ k := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma negMulLog_half_sub_add_half_add_pos_iff {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    0 < -(((1 - c) / 2) * Real.log ((1 - c) / 2) + ((1 + c) / 2) * Real.log ((1 + c) / 2)) ↔
      c ^ 2 < 1 := by
  have heq :
      -(((1 - c) / 2) * Real.log ((1 - c) / 2) + ((1 + c) / 2) * Real.log ((1 + c) / 2)) =
        Real.negMulLog ((1 - c) / 2) + Real.negMulLog ((1 + c) / 2) := by
    simp only [Real.negMulLog_def]
    ring
  rw [heq]
  rcases hc with ⟨hc1, hc2⟩
  constructor
  · intro hpos
    by_contra hnot
    rcases lt_or_eq_of_le hc1 with hlt1 | rfl
    · rcases lt_or_eq_of_le hc2 with hlt2 | rfl
      · exact hnot (by nlinarith)
      · norm_num at hpos
    · norm_num at hpos
  · intro hsq
    have hlt1 : -1 < c := by nlinarith
    have hlt2 : c < 1 := by nlinarith
    have hp0 : 0 < (1 - c) / 2 := by linarith
    have hp1 : (1 - c) / 2 < 1 := by linarith
    have hq0 : 0 < (1 + c) / 2 := by linarith
    have hq1 : (1 + c) / 2 < 1 := by linarith
    have hlp : Real.log ((1 - c) / 2) < 0 := Real.log_neg hp0 hp1
    have hlq : Real.log ((1 + c) / 2) < 0 := Real.log_neg hq0 hq1
    simp only [Real.negMulLog_def]
    nlinarith

private lemma negMulLog_half_sub_add_half_add_eq_log_two_iff {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    -(((1 - c) / 2) * Real.log ((1 - c) / 2) + ((1 + c) / 2) * Real.log ((1 + c) / 2)) =
      Real.log 2 ↔ c = 0 := by
  constructor
  · intro heq
    set p : ℝ := (1 - c) / 2
    set q : ℝ := (1 + c) / 2
    have hp : 0 ≤ p := by dsimp [p]; linarith [hc.2]
    have hq : 0 ≤ q := by dsimp [q]; linarith [hc.1]
    have h1 := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub (a := 1 / 2) (u := p)
      (by norm_num) hp
    have h2 := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub (a := 1 / 2) (u := q)
      (by norm_num) hq
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hpq_sum : p + q = 1 := by dsimp [p, q]; ring
    have hpq_log : p * Real.log p + q * Real.log q = -Real.log 2 :=
      neg_eq_iff_eq_neg.mp heq
    have hsq_le :
        (Real.sqrt p - Real.sqrt (1 / 2)) ^ 2 + (Real.sqrt q - Real.sqrt (1 / 2)) ^ 2 ≤ 0 := by
      have hrhs :
          (p * Real.log p - (1 / 2) * Real.log (1 / 2) -
              (p - 1 / 2) * (Real.log (1 / 2) + 1)) +
            (q * Real.log q - (1 / 2) * Real.log (1 / 2) -
              (q - 1 / 2) * (Real.log (1 / 2) + 1)) = 0 := by
        calc
          (p * Real.log p - (1 / 2) * Real.log (1 / 2) -
              (p - 1 / 2) * (Real.log (1 / 2) + 1)) +
            (q * Real.log q - (1 / 2) * Real.log (1 / 2) -
              (q - 1 / 2) * (Real.log (1 / 2) + 1))
              = (p * Real.log p + q * Real.log q) - Real.log (1 / 2) -
                  (p + q - 1) * (Real.log (1 / 2) + 1) := by ring
          _ = -Real.log 2 - (-Real.log 2) - (1 - 1) * (-Real.log 2 + 1) := by
                rw [hpq_log, hlog_half, hpq_sum]
          _ = 0 := by ring
      linarith
    have hsq_zero : (Real.sqrt p - Real.sqrt (1 / 2)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt (1 / 2)),
        sq_nonneg (Real.sqrt q - Real.sqrt (1 / 2))]
    have hsqrt : Real.sqrt p = Real.sqrt (1 / 2) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have hp_eq : p = 1 / 2 := by
      rw [← Real.sq_sqrt hp, hsqrt, Real.sq_sqrt (by norm_num)]
    dsimp [p] at hp_eq
    linarith
  · rintro rfl
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    norm_num [hlog_half]
    ring

/-- Unitary spectral diagonalization of `realCoherenceQubitDensity c` by the single-qubit Hadamard
matrix $H$: $\rho(c) = H\,\mathrm{diag}\bigl(\frac{1+c}{2}, \frac{1-c}{2}\bigr)\,H^\dagger$. -/
theorem realCoherenceQubitDensity_eq_hadamard_conj (c : ℝ) :
    realCoherenceQubitDensity c =
      QuantumInformation.hadamardMat *
        Matrix.diagonal (fun i : Fin 2 ↦
          if i = 0 then (((1 + c) / 2 : ℝ) : ℂ) else (((1 - c) / 2 : ℝ) : ℂ)) *
        QuantumInformation.hadamardMatᴴ := by
  ext i j
  rw [QuantumInformation.hadamardMat_isHermitian.eq]
  fin_cases i <;> fin_cases j <;>
  · simp only [realCoherenceQubitDensity_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      QuantumInformation.hadamardMat_apply, Matrix.diagonal_apply, and_self, and_true, and_false,
      mul_zero, add_zero, zero_add]
    ring_nf
    simp only [inv_sqrt_two_sq]
    push_cast
    ring

/-- Exact closed-form von Neumann entropy of `realCoherenceQubitDensity c`:
$S(\rho(c)) = -\bigl(\frac{1-c}{2}\log\frac{1-c}{2} + \frac{1+c}{2}\log\frac{1+c}{2}\bigr)$. -/
theorem vonNeumannEntropy_realCoherenceQubitDensity (c : ℝ) :
    (realCoherenceQubitDensity c).vonNeumannEntropy =
      -(((1 - c) / 2) * Real.log ((1 - c) / 2) + ((1 + c) / 2) * Real.log ((1 + c) / 2)) := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 + c) / 2 else (1 - c) / 2
  have hdiag :
      (fun i : Fin 2 ↦
        if i = 0 then (((1 + c) / 2 : ℝ) : ℂ) else (((1 - c) / 2 : ℝ) : ℂ)) =
      fun i : Fin 2 ↦ (d i : ℂ) := by
    funext i
    fin_cases i <;> rfl
  have hH : QuantumInformation.hadamardMatᴴ * QuantumInformation.hadamardMat = 1 := by
    rw [QuantumInformation.hadamardMat_isHermitian.eq, QuantumInformation.hadamardMat_mul_self]
  rw [realCoherenceQubitDensity_eq_hadamard_conj c, hdiag,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hH, Matrix.vonNeumannEntropy_def,
    cfc_diagonal Real.negMulLog d, Matrix.trace_diagonal, Fin.sum_univ_two, map_add]
  simp only [d, ↓reduceIte, Fin.isValue, one_ne_zero, RCLike.re_to_complex, Complex.ofReal_re,
    Real.negMulLog_def]
  ring

/-- Closed-form von Neumann entanglement entropy $S(\rho_1(\tau))$ of the first particle in terms
of the gravitationally induced phase shift $\delta\phi = \delta V_g \tau / \hbar$. -/
theorem vonNeumannEntropy_reducedDensityLeft (V_g δV_g ℏ τ : ℝ) :
    (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy =
      -(((1 - Real.cos (inducedPhaseShift δV_g ℏ τ)) / 2) *
          Real.log ((1 - Real.cos (inducedPhaseShift δV_g ℏ τ)) / 2) +
        ((1 + Real.cos (inducedPhaseShift δV_g ℏ τ)) / 2) *
          Real.log ((1 + Real.cos (inducedPhaseShift δV_g ℏ τ)) / 2)) := by
  rw [reducedDensityLeft_eq, vonNeumannEntropy_realCoherenceQubitDensity]

/-- The von Neumann entanglement entropies of the two subsystems coincide:
$S(\rho_2(\tau)) = S(\rho_1(\tau))$. -/
theorem vonNeumannEntropy_reducedDensityRight_eq_left (V_g δV_g ℏ τ : ℝ) :
    (reducedDensityRight V_g δV_g ℏ τ).vonNeumannEntropy =
      (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy := by
  rw [reducedDensityLeft_eq_reducedDensityRight]

/-- Both eigenvalues $\frac{1 \mp \cos\theta}{2}$ of the reduced density matrix lie in $[0, 1]$
for all $\theta \in \mathbb{R}$. -/
theorem reducedDensity_eigenvalue_mem_Icc (θ : ℝ) :
    ((1 - Real.cos θ) / 2) ∈ Set.Icc (0 : ℝ) 1 ∧
      ((1 + Real.cos θ) / 2) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Nonnegativity of the reduced-state von Neumann entanglement entropy: $S(\rho_1(\tau)) \ge 0$.
-/
theorem vonNeumannEntropy_reducedDensityLeft_nonneg (V_g δV_g ℏ τ : ℝ) :
    0 ≤ (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy :=
  (isDensityMatrix_reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy_nonneg

/-- Strict positivity of the von Neumann entanglement entropy $S(\rho_1(\tau)) > 0$ holds if and
only if the evolved bipartite state $|\psi_{12}(\tau)\rangle$ is non-separable (entangled). -/
theorem vonNeumannEntropy_reducedDensityLeft_pos_iff (V_g δV_g ℏ τ : ℝ) :
    0 < (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy ↔
      ¬ IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) := by
  rw [vonNeumannEntropy_reducedDensityLeft,
    negMulLog_half_sub_add_half_add_pos_iff ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩,
    ← linearEntanglementEntropy_reducedDensityLeft_pos_iff,
    linearEntanglementEntropy_reducedDensityLeft]
  constructor <;> intro h <;> linarith

/-- Universal qubit upper bound on the reduced-state von Neumann entanglement entropy:
$S(\rho_1(\tau)) \le \log 2$. -/
theorem vonNeumannEntropy_reducedDensityLeft_le_log_two (V_g δV_g ℏ τ : ℝ) :
    (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy ≤ Real.log 2 := by
  simpa using (isDensityMatrix_reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy_le_log_card

/-- Exact characterization of maximal entanglement: $S(\rho_1(\tau)) = \log 2$ if and only if
$\delta\phi = (2n + 1)\frac{\pi}{2}$ for some integer $n \in \mathbb{Z}$. -/
theorem vonNeumannEntropy_reducedDensityLeft_eq_log_two_iff (V_g δV_g ℏ τ : ℝ) :
    (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy = Real.log 2 ↔
      ∃ n : ℤ, inducedPhaseShift δV_g ℏ τ = (2 * (n : ℝ) + 1) * Real.pi / 2 := by
  rw [vonNeumannEntropy_reducedDensityLeft,
    negMulLog_half_sub_add_half_add_eq_log_two_iff ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩]
  exact Real.cos_eq_zero_iff

/-- Maximal entanglement entropy $S(\rho_1(\tau)) = \log 2$ whenever the accumulated phase shift
satisfies $\delta\phi = (2n + 1)\frac{\pi}{2}$ for an integer $n \in \mathbb{Z}$. -/
theorem vonNeumannEntropy_reducedDensityLeft_maximal (V_g δV_g ℏ τ : ℝ) (n : ℤ)
    (h : inducedPhaseShift δV_g ℏ τ = (2 * (n : ℝ) + 1) * Real.pi / 2) :
    (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy = Real.log 2 :=
  (vonNeumannEntropy_reducedDensityLeft_eq_log_two_iff V_g δV_g ℏ τ).mpr ⟨n, h⟩

end VonNeumannEntropy

section PhysicalBridgeAndWitnesses

/-- Substituting the harmonic-oscillator quantum correction $\delta V_g$ into
`inducedPhaseShift δV_g ℏ τ` recovers `physicalPhaseShift G m₁ m₂ d ω₁ ω₂ τ` whenever $\hbar \ne 0$.
-/
theorem inducedPhaseShift_quantumCorrection_eq (G ℏ m₁ m₂ d ω₁ ω₂ τ : ℝ) (hℏ : ℏ ≠ 0) :
    inducedPhaseShift (quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂) ℏ τ =
      physicalPhaseShift G m₁ m₂ d ω₁ ω₂ τ := by
  rw [inducedPhaseShift_def, quantumCorrectionPotential_def, physicalPhaseShift_def]
  have hdiv : -(ℏ * G * m₁ * m₂ / d ^ 3) * τ / ℏ = -(G * m₁ * m₂ * τ / d ^ 3) := by
    calc
      -(ℏ * G * m₁ * m₂ / d ^ 3) * τ / ℏ
          = -(G * m₁ * m₂ * τ / d ^ 3) * (ℏ / ℏ) := by ring
      _ = -(G * m₁ * m₂ * τ / d ^ 3) * 1 := by rw [div_self hℏ]
      _ = -(G * m₁ * m₂ * τ / d ^ 3) := by ring
  calc
    (-(ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂))) * τ / ℏ
        = (-(ℏ * G * m₁ * m₂ / d ^ 3) * τ / ℏ) *
            (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) := by ring
    _ = -(G * m₁ * m₂ * τ / d ^ 3) *
          (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) := by rw [hdiv]

/-- For strictly positive physical parameters $G, \hbar, m_1, m_2, d, \omega_1, \omega_2 > 0$ and
any small positive interaction time $0 < \tau < \frac{\pi\hbar}{|\delta V_g|}$, the gravitationally
evolved bipartite state is entangled and both the linear entanglement entropy and the von Neumann
entanglement entropy are strictly positive. -/
theorem gravitational_entanglement_of_small_positive_time
    {G ℏ m₁ m₂ d ω₁ ω₂ τ : ℝ}
    (hG : 0 < G) (hℏ : 0 < ℏ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hd : 0 < d) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hτ : 0 < τ)
    (hsmall : τ < Real.pi * ℏ / |quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂|) :
    let V_g := quantumCorrectedPotential G ℏ m₁ m₂ d ω₁ ω₂
    let δV_g := quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂
    ¬ IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) ∧
      0 < linearEntanglementEntropy (reducedDensityLeft V_g δV_g ℏ τ) ∧
      0 < (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy := by
  intro V_g δV_g
  have hneg : δV_g < 0 := quantumCorrectionPotential_neg hG hℏ hm₁ hm₂ hd hω₁ hω₂
  have habs : 0 < |δV_g| := abs_pos.mpr hneg.ne
  have hphase_abs : |inducedPhaseShift δV_g ℏ τ| = |δV_g| * τ / ℏ := by
    rw [inducedPhaseShift_def, abs_div, abs_mul, abs_of_pos hτ, abs_of_pos hℏ]
  have hphase_pos : 0 < |inducedPhaseShift δV_g ℏ τ| := by
    rw [hphase_abs]
    positivity
  have hphase_lt : |inducedPhaseShift δV_g ℏ τ| < Real.pi := by
    rw [hphase_abs, div_lt_iff₀ hℏ]
    have hmul : |δV_g| * τ < |δV_g| * (Real.pi * ℏ / |δV_g|) :=
      mul_lt_mul_of_pos_left hsmall habs
    have hcancel : |δV_g| * (Real.pi * ℏ / |δV_g|) = Real.pi * ℏ :=
      mul_div_cancel₀ _ habs.ne'
    linarith
  have hnonsep : ¬ IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) :=
    not_isSeparable_of_abs_phase_lt_pi hphase_pos hphase_lt
  exact ⟨hnonsep,
    (linearEntanglementEntropy_reducedDensityLeft_pos_iff V_g δV_g ℏ τ).mpr hnonsep,
    (vonNeumannEntropy_reducedDensityLeft_pos_iff V_g δV_g ℏ τ).mpr hnonsep⟩

/-- At the critical interaction time $\tau_{\max} = \frac{\pi\hbar}{2|\delta V_g|}$, the
gravitationally evolved bipartite state achieves maximal von Neumann entanglement entropy $\log 2$
and linear entanglement entropy $1 / 2$. -/
theorem gravitational_maximal_entanglement_time
    {G ℏ m₁ m₂ d ω₁ ω₂ : ℝ}
    (hG : 0 < G) (hℏ : 0 < ℏ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hd : 0 < d) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    let V_g := quantumCorrectedPotential G ℏ m₁ m₂ d ω₁ ω₂
    let δV_g := quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂
    let τ_max := Real.pi * ℏ / (2 * |δV_g|)
    (reducedDensityLeft V_g δV_g ℏ τ_max).vonNeumannEntropy = Real.log 2 ∧
      linearEntanglementEntropy (reducedDensityLeft V_g δV_g ℏ τ_max) = 1 / 2 := by
  intro V_g δV_g τ_max
  have hneg : δV_g < 0 := quantumCorrectionPotential_neg hG hℏ hm₁ hm₂ hd hω₁ hω₂
  have habs : |δV_g| = -δV_g := abs_of_neg hneg
  have hphase : inducedPhaseShift δV_g ℏ τ_max = (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi / 2 := by
    dsimp [τ_max]
    rw [inducedPhaseShift_def, habs]
    field_simp [hneg.ne, hℏ.ne']
    ring
  refine ⟨vonNeumannEntropy_reducedDensityLeft_maximal V_g δV_g ℏ τ_max (-1) hphase, ?_⟩
  rw [linearEntanglementEntropy_reducedDensityLeft, hphase]
  have harg : (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi / 2 = -(Real.pi / 2) := by
    push_cast
    ring
  rw [harg, Real.cos_neg, Real.cos_pi_div_two]
  norm_num

/-- Full physical counterexample to the sufficiency of
$\delta\phi \ne 2\pi n$ ($n \in \mathbb{N}_{>0}$) for entanglement: there exist strictly positive
physical parameters in the short-radius regime $r_1, r_2 < d / 100$ such that
$\delta\phi \ne 2\pi n$ for all positive integers $n \in \mathbb{N}_{>0}$, yet
`evolvedBipartiteState` is separable and both its linear and von Neumann entanglement entropies
vanish. -/
theorem exists_physical_separable_of_ne_two_pi_nat :
    ∃ G ℏ m₁ m₂ d ω₁ ω₂ r₁ r₂ τ : ℝ,
      0 < G ∧ 0 < ℏ ∧ 0 < m₁ ∧ 0 < m₂ ∧ 0 < d ∧ 0 < ω₁ ∧ 0 < ω₂ ∧
      0 < r₁ ∧ 0 < r₂ ∧ 0 < τ ∧
      r₁ < d / 100 ∧ r₂ < d / 100 ∧
      let V_g := quantumCorrectedPotential G ℏ m₁ m₂ d ω₁ ω₂
      let δV_g := quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂
      (∀ n : ℕ, 0 < n → inducedPhaseShift δV_g ℏ τ ≠ 2 * (n : ℝ) * Real.pi) ∧
      IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) ∧
      linearEntanglementEntropy (reducedDensityLeft V_g δV_g ℏ τ) = 0 ∧
      (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy = 0 := by
  refine ⟨1, 1, 1, 1, 100, 1, 1, 1 / 2, 1 / 2, 250000 * Real.pi, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by positivity, by norm_num, by norm_num, ?_⟩
  intro V_g δV_g
  have hδV : δV_g = -1 / 250000 := by
    dsimp [δV_g]
    rw [quantumCorrectionPotential_def]
    norm_num
  have hphase : inducedPhaseShift δV_g 1 (250000 * Real.pi) = -Real.pi := by
    rw [inducedPhaseShift_def, hδV]
    ring
  have hsep : IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g 1 (250000 * Real.pi)) := by
    rw [isSeparable_evolvedBipartiteState_iff]
    refine ⟨-1, ?_⟩
    rw [hphase]
    ring
  refine ⟨?_, hsep, ?_, ?_⟩
  · intro n hn
    rw [hphase]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · rw [linearEntanglementEntropy_reducedDensityLeft_eq_sin_sq, hphase, Real.sin_neg, Real.sin_pi]
    norm_num
  · rw [vonNeumannEntropy_reducedDensityLeft, hphase, Real.cos_neg, Real.cos_pi]
    norm_num

/-- Concrete intended-domain physical witness satisfying positivity of all physical parameters, the
short-radius separation regime $r_1, r_2 < d / 100$, state normalization, the Schrödinger ODE,
non-separability, strict positivity of both linear and von Neumann entanglement entropies at $\tau$,
and maximal entanglement entropy $\log 2$ at $\tau_{\max}$. -/
theorem exists_intended_domain_gravitational_entanglement_witness :
    ∃ G ℏ m₁ m₂ d ω₁ ω₂ r₁ r₂ τ τ_max : ℝ,
      0 < G ∧ 0 < ℏ ∧ 0 < m₁ ∧ 0 < m₂ ∧ 0 < d ∧ 0 < ω₁ ∧ 0 < ω₂ ∧
      0 < r₁ ∧ 0 < r₂ ∧ 0 < τ ∧ 0 < τ_max ∧
      r₁ < d / 100 ∧ r₂ < d / 100 ∧
      let V_g := quantumCorrectedPotential G ℏ m₁ m₂ d ω₁ ω₂
      let δV_g := quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂
      QuantumInformation.IsNormalizedState (evolvedBipartiteState V_g δV_g ℏ τ) ∧
      (Complex.I * (ℏ : ℂ)) •
          deriv (fun t : ℝ ↦ evolvedBipartiteState V_g δV_g ℏ t) τ =
        (gravPotentialMatrix V_g δV_g).toEuclideanLin
          (evolvedBipartiteState V_g δV_g ℏ τ) ∧
      ¬ IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) ∧
      0 < linearEntanglementEntropy (reducedDensityLeft V_g δV_g ℏ τ) ∧
      0 < (reducedDensityLeft V_g δV_g ℏ τ).vonNeumannEntropy ∧
      (reducedDensityLeft V_g δV_g ℏ τ_max).vonNeumannEntropy = Real.log 2 := by
  have hδV₀ : quantumCorrectionPotential 1 1 1 1 100 1 1 = -1 / 250000 := by
    rw [quantumCorrectionPotential_def]
    norm_num
  let τ₀ : ℝ := 25000 * Real.pi
  let τ_max₀ : ℝ := Real.pi * 1 / (2 * |quantumCorrectionPotential 1 1 1 1 100 1 1|)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hτ₀_pos : 0 < τ₀ := by positivity
  have hτ_max_pos : 0 < τ_max₀ := by
    dsimp [τ_max₀]
    rw [hδV₀]
    positivity
  refine ⟨1, 1, 1, 1, 100, 1, 1, 1 / 2, 1 / 2, τ₀, τ_max₀, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hτ₀_pos, hτ_max_pos, by norm_num, by norm_num, ?_⟩
  intro V_g δV_g
  have hsmall : τ₀ < Real.pi * 1 / |quantumCorrectionPotential 1 1 1 1 100 1 1| := by
    dsimp [τ₀]
    rw [hδV₀]
    norm_num
    linarith
  obtain ⟨hnonsep, hlin, hvN⟩ := gravitational_entanglement_of_small_positive_time
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hτ₀_pos hsmall
  obtain ⟨hmax, _⟩ := gravitational_maximal_entanglement_time
    (G := 1) (ℏ := 1) (m₁ := 1) (m₂ := 1) (d := 100) (ω₁ := 1) (ω₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨isNormalizedState_evolvedBipartiteState V_g δV_g 1 τ₀,
    schrodinger_eq_evolvedBipartiteState V_g δV_g 1 τ₀ one_ne_zero,
    hnonsep, hlin, hvN, hmax⟩

end PhysicalBridgeAndWitnesses

end Papers.arxiv_2401_14342

end
