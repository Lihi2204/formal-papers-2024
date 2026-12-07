module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Core Definitions for Commutative Quantum Circuit Expressiveness

Core objects and probabilistic setup for *Expressiveness of Commutative Quantum Circuits:
A Probabilistic Approach* (`arXiv:2404.19727`, Sections 1 and 2.1):

- Definition 1 (`def_Exp`): quantum expectation `quantumExpectation`, pairwise fidelity `fidelity`,
  frame potential `framePotential`, Haar frame potential `haarFramePotential`, and expressiveness
  `expressiveness`.
- Section 2 (`sec_General`): diagonal commutative quantum circuits `CommCircuit` with integer
  eigenvalues, Hamiltonians `CommCircuit.hamiltonian`, parameterized unitaries
  `CommCircuit.unitary`, wave-vector distribution `CommCircuit.wavePMF`, symmetrized increment
  distribution `CommCircuit.diffPMF`, partial-sum distribution `CommCircuit.sumPMF`, random-walk
  distribution `CommCircuit.walkPMF`, moments `CommCircuit.meanK` / `CommCircuit.covMatrixK` /
  `CommCircuit.covMatrixD`, lattice `CommCircuit.walkLattice`, canonical lattice volume
  `CommCircuit.latticeVolume`, and asymptotic approximations `CommCircuit.approxFramePotential` /
  `CommCircuit.approxExpressiveness`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory

/-- Computational basis of an `n`-qubit Hilbert space, indexed by bitstrings `Fin n → Bool`. -/
abbrev QubitBasis (n : ℕ) := Fin n → Bool

/-- The parameter cube `[-π, π]^N ⊆ ℝ^N` for an `N`-parameter quantum circuit. -/
noncomputable def paramBox (N : ℕ) : Set (Fin N → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi

/-- Characterization of `paramBox N` as the Cartesian product `[-π, π]^N`. -/
theorem paramBox_eq (N : ℕ) :
    paramBox N = Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi := by
  rfl

/-- `paramBox N` is compact in `Fin N → ℝ`. -/
theorem isCompact_paramBox (N : ℕ) : IsCompact (paramBox N) := by
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `paramBox N` is measurable in `Fin N → ℝ`. -/
@[measurability]
theorem measurableSet_paramBox (N : ℕ) : MeasurableSet (paramBox N) := by
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Quantum expectation `f_U(θ) = ⟨ψ₀ | U(θ) | ψ₀⟩` of a parameterized operator `U` in state `ψ₀`
(Equation `def_fU` of `arXiv:2404.19727`). -/
noncomputable def quantumExpectation {n N : ℕ}
    (U : (Fin N → ℝ) → Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (QubitBasis n)) (θ : Fin N → ℝ) : ℂ :=
  inner ℂ ψ₀ (Matrix.toEuclideanLin (U θ) ψ₀)

/-- Pairwise fidelity `F_U(θ, θ') = |⟨ψ₀ | U(θ)† U(θ') | ψ₀⟩|^2`
(Definition 1, `def_Exp` of `arXiv:2404.19727`). -/
noncomputable def fidelity {n N : ℕ}
    (U : (Fin N → ℝ) → Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (QubitBasis n)) (θ θ' : Fin N → ℝ) : ℝ :=
  ‖inner ℂ ψ₀ (Matrix.toEuclideanLin ((U θ)ᴴ * U θ') ψ₀)‖ ^ 2

/-- Frame potential `ℱ_U(t) = (2π)^(-2N) ∫_{[-π,π]^N} ∫_{[-π,π]^N} F_U(θ, θ')^t dθ' dθ`
(Definition 1, `eq_Ft` of `arXiv:2404.19727`). -/
noncomputable def framePotential {n N : ℕ}
    (U : (Fin N → ℝ) → Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (QubitBasis n)) (t : ℕ) : ℝ :=
  ((2 * Real.pi) ^ (2 * N))⁻¹ *
    ∫ θ in paramBox N, ∫ θ' in paramBox N, (fidelity U ψ₀ θ θ') ^ t

/-- Integral formula for `framePotential`. -/
theorem framePotential_eq {n N : ℕ}
    (U : (Fin N → ℝ) → Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (QubitBasis n)) (t : ℕ) :
    framePotential U ψ₀ t = ((2 * Real.pi) ^ (2 * N))⁻¹ *
      ∫ θ in paramBox N, ∫ θ' in paramBox N, (fidelity U ψ₀ θ θ') ^ t := by
  rfl

/-- Haar-random frame potential `ℱ_Haar(t) = (Nat.choose (2^n + t - 1) (2^n - 1))⁻¹`
(Definition 1, `eq_defFHaar` of `arXiv:2404.19727`). -/
noncomputable def haarFramePotential (n t : ℕ) : ℝ :=
  ((Nat.choose (2 ^ n + t - 1) (2 ^ n - 1) : ℝ))⁻¹

/-- Combinatorial formula for `haarFramePotential`. -/
theorem haarFramePotential_eq (n t : ℕ) :
    haarFramePotential n t = ((Nat.choose (2 ^ n + t - 1) (2 ^ n - 1) : ℝ))⁻¹ := by
  rfl

/-- Expressiveness `ℰ_U(t) = ℱ_Haar(t) / ℱ_U(t)`
(Definition 1, `eq_defExp` of `arXiv:2404.19727`). -/
noncomputable def expressiveness {n N : ℕ}
    (U : (Fin N → ℝ) → Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (QubitBasis n)) (t : ℕ) : ℝ :=
  haarFramePotential n t / framePotential U ψ₀ t

/-- Ratio formula for `expressiveness`. -/
theorem expressiveness_eq {n N : ℕ}
    (U : (Fin N → ℝ) → Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (QubitBasis n)) (t : ℕ) :
    expressiveness U ψ₀ t = haarFramePotential n t / framePotential U ψ₀ t := by
  rfl

/-- Positivity of the Haar-random frame potential `ℱ_Haar(t)`. -/
theorem haarFramePotential_pos (n t : ℕ) : 0 < haarFramePotential n t := by
  unfold haarFramePotential
  have hle : 2 ^ n - 1 ≤ 2 ^ n + t - 1 := by omega
  have hpos : 0 < Nat.choose (2 ^ n + t - 1) (2 ^ n - 1) := Nat.choose_pos hle
  positivity

/-- Asymptotic upper bound `ℱ_Haar(t) ≤ (2^n - 1)! / t^(2^n - 1)` for `t ≥ 1`. -/
theorem haarFramePotential_le_inv_pow (n t : ℕ) (ht : 1 ≤ t) :
    haarFramePotential n t ≤
      ((Nat.factorial (2 ^ n - 1) : ℝ)) / (t : ℝ) ^ (2 ^ n - 1) := by
  unfold haarFramePotential
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hpow : (0 : ℝ) < (t : ℝ) ^ (2 ^ n - 1) := pow_pos htpos _
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 ^ n + t - 1) (2 ^ n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ^ n - 1 ≤ 2 ^ n + t - 1)
  rw [inv_eq_one_div, div_le_div_iff₀ hchoose_pos hpow, one_mul]
  have hdesc : Nat.descFactorial (2 ^ n + t - 1) (2 ^ n - 1) =
      Nat.factorial (2 ^ n - 1) * Nat.choose (2 ^ n + t - 1) (2 ^ n - 1) :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have hbound : t ^ (2 ^ n - 1) ≤ Nat.descFactorial (2 ^ n + t - 1) (2 ^ n - 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      t ^ (2 ^ n - 1) = ∏ _i ∈ Finset.range (2 ^ n - 1), t := by simp
      _ ≤ ∏ i ∈ Finset.range (2 ^ n - 1), (2 ^ n + t - 1 - i) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        omega
  have hnat : t ^ (2 ^ n - 1) ≤
      Nat.choose (2 ^ n + t - 1) (2 ^ n - 1) * Nat.factorial (2 ^ n - 1) := by
    rw [mul_comm]
    omega
  have hcast : ((t : ℝ) ^ (2 ^ n - 1)) ≤
      (Nat.choose (2 ^ n + t - 1) (2 ^ n - 1) : ℝ) * (Nat.factorial (2 ^ n - 1) : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma toEuclideanLin_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (v : EuclideanSpace ℂ ι) (x : ι) :
    (Matrix.toEuclideanLin (Matrix.diagonal d) v).ofLp x = d x * v.ofLp x := by
  change (Matrix.toLpLin 2 2 (Matrix.diagonal d) v).ofLp x = d x * v.ofLp x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private lemma inner_complex_mul_left (z c : ℂ) :
    inner ℂ z (c * z) = ((‖z‖ ^ 2 : ℝ) : ℂ) * c := by
  rw [RCLike.inner_apply]
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm]
  ring

/-- A commutative `n`-qubit quantum circuit in its simultaneous eigenbasis with `N` diagonal
integer-eigenvalue Hamiltonians `H_j = diag(k_x^(j))` and unit initial state `|ψ₀⟩`
(Section 2, `def_Ucomm` of `arXiv:2404.19727`). -/
@[ext]
structure CommCircuit (n N : ℕ) where
  /-- Matrix `K` of integer eigenvalues `k_x^(j) ∈ ℤ` (`x ∈ {0,1}^n`, `j ∈ Fin N`). -/
  eigval : QubitBasis n → Fin N → ℤ
  /-- Normalized initial quantum state `|ψ₀⟩ ∈ ℂ^(2^n)`. -/
  psi0 : EuclideanSpace ℂ (QubitBasis n)
  /-- Unit-norm condition `‖ψ₀‖ = 1`. -/
  psi0_norm : ‖psi0‖ = 1

namespace CommCircuit

variable {n N : ℕ}

/-- The `j`-th diagonal integer-eigenvalue Hamiltonian `H_j = diag(k_x^(j))`. -/
noncomputable def hamiltonian (C : CommCircuit n N) (j : Fin N) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.diagonal fun x ↦ (C.eigval x j : ℂ)

/-- The parameterized unitary operator `U(θ) = exp(i ∑_j θ_j H_j)`
(Equation `def_Ucomm` of `arXiv:2404.19727`). -/
noncomputable def unitary (C : CommCircuit n N) (θ : Fin N → ℝ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.diagonal fun x ↦ Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (C.eigval x j : ℂ))

/-- Basis-state probability weight `|⟨ψ₀ | x⟩|^2` for `x ∈ {0,1}^n`. -/
noncomputable def basisWeight (C : CommCircuit n N) (x : QubitBasis n) : ℝ :=
  ‖C.psi0 x‖ ^ 2

/-- Formula for `basisWeight` in terms of `psi0`. -/
theorem basisWeight_eq (C : CommCircuit n N) (x : QubitBasis n) :
    C.basisWeight x = ‖C.psi0 x‖ ^ 2 := by rfl

/-- Entrywise diagonal formula for `CommCircuit.hamiltonian`. -/
theorem hamiltonian_apply (C : CommCircuit n N) (j : Fin N) (x y : QubitBasis n) :
    C.hamiltonian j x y = if x = y then (C.eigval x j : ℂ) else 0 := by
  change Matrix.diagonal (fun z ↦ (C.eigval z j : ℂ)) x y = _
  exact Matrix.diagonal_apply _ x y

/-- Pairwise commutativity of the diagonal Hamiltonians `H_i H_j = H_j H_i`. -/
theorem hamiltonian_comm (C : CommCircuit n N) (i j : Fin N) :
    C.hamiltonian i * C.hamiltonian j = C.hamiltonian j * C.hamiltonian i := by
  simp only [hamiltonian, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  exact mul_comm (C.eigval x i : ℂ) (C.eigval x j : ℂ)

/-- Every Hamiltonian `H_j` in a commutative circuit is Hermitian. -/
theorem hamiltonian_isHermitian (C : CommCircuit n N) (j : Fin N) :
    (C.hamiltonian j).IsHermitian := by
  simp only [hamiltonian, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext x
  have hst : star (C.eigval x j : ℂ) = (C.eigval x j : ℂ) := by simp
  exact hst

/-- Group composition identity `U(θ)† U(θ') = U(θ' - θ)` for commutative circuits. -/
theorem unitary_conjTranspose_mul (C : CommCircuit n N) (θ θ' : Fin N → ℝ) :
    (C.unitary θ)ᴴ * C.unitary θ' = C.unitary (θ' - θ) := by
  simp only [unitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  rw [Pi.star_apply]
  have hconj : star (Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * (C.eigval x j : ℂ))) =
      Complex.exp (-(Complex.I * ∑ j, (θ j : ℂ) * (C.eigval x j : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal, map_intCast, neg_mul]
  rw [hconj, ← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
  ring

/-- Unitarity of `U(θ)` for every parameter vector `θ ∈ ℝ^N`. -/
theorem unitary_mem_unitaryGroup (C : CommCircuit n N) (θ : Fin N → ℝ) :
    C.unitary θ ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    C.unitary_conjTranspose_mul, sub_self]
  simp [unitary]

/-- Factorization `U(θ) = exp(i θ₁ H₁) ⋯ exp(i θ_N H_N)` matching Equation `def_U`. -/
theorem unitary_eq_list_prod (C : CommCircuit n N) (θ : Fin N → ℝ) :
    C.unitary θ = (List.ofFn fun j : Fin N ↦
      Matrix.diagonal fun x : QubitBasis n ↦
        Complex.exp (Complex.I * (θ j : ℂ) * (C.eigval x j : ℂ))).prod := by
  have hlist : ∀ l : List (Fin N),
      (l.map fun j ↦ Matrix.diagonal fun x : QubitBasis n ↦
        Complex.exp (Complex.I * (θ j : ℂ) * (C.eigval x j : ℂ))).prod =
      Matrix.diagonal fun x : QubitBasis n ↦
        Complex.exp (Complex.I * (l.map fun j ↦ (θ j : ℂ) * (C.eigval x j : ℂ)).sum) := by
    intro l
    induction l with
    | nil =>
      simp [Matrix.diagonal_one]
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, Matrix.diagonal_mul_diagonal]
      congr 1
      ext x
      rw [← Complex.exp_add]
      congr 1
      ring
  have hof : (List.ofFn fun j : Fin N ↦
      Matrix.diagonal fun x : QubitBasis n ↦
        Complex.exp (Complex.I * (θ j : ℂ) * (C.eigval x j : ℂ))) =
      (List.finRange N).map fun j ↦
        Matrix.diagonal fun x : QubitBasis n ↦
          Complex.exp (Complex.I * (θ j : ℂ) * (C.eigval x j : ℂ)) := by
    rw [List.ofFn_eq_map]
  rw [hof, hlist]
  simp only [unitary]
  congr 1

/-- Nonnegativity of each basis probability weight `|⟨ψ₀ | x⟩|^2`. -/
theorem basisWeight_nonneg (C : CommCircuit n N) (x : QubitBasis n) :
    0 ≤ C.basisWeight x :=
  sq_nonneg ‖C.psi0 x‖

/-- Normalization `∑_x |⟨ψ₀ | x⟩|^2 = 1` of the basis probability weights. -/
theorem sum_basisWeight (C : CommCircuit n N) :
    ∑ x : QubitBasis n, C.basisWeight x = 1 := by
  have h := EuclideanSpace.norm_sq_eq C.psi0
  rw [C.psi0_norm, one_pow] at h
  simpa only [basisWeight, Real.norm_eq_abs, sq_abs] using h.symm

/-- Spectral sum expansion `f_U(θ) = ∑_x |⟨ψ₀ | x⟩|^2 exp(i θ · k_x)` (Equation `eq_fUfour`). -/
theorem quantumExpectation_eq_sum (C : CommCircuit n N) (θ : Fin N → ℝ) :
    quantumExpectation C.unitary C.psi0 θ =
      ∑ x : QubitBasis n, (C.basisWeight x : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (C.eigval x j : ℂ)) := by
  simp only [quantumExpectation, unitary, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toEuclideanLin_diagonal_apply, inner_complex_mul_left, C.basisWeight_eq]

/-- Translation invariance `F_U(θ, θ') = |f_U(θ' - θ)|^2` (Equation `eq_FU2Dto1D`). -/
theorem fidelity_eq_norm_sq_sub (C : CommCircuit n N) (θ θ' : Fin N → ℝ) :
    fidelity C.unitary C.psi0 θ θ' =
      ‖quantumExpectation C.unitary C.psi0 (θ' - θ)‖ ^ 2 := by
  simp only [fidelity, quantumExpectation, C.unitary_conjTranspose_mul]

/-- The probability mass function of the random basis index `X` with
`P(X = x) = |⟨ψ₀ | x⟩|^2` (Section 2.1 of `arXiv:2404.19727`). -/
noncomputable def basisPMF (C : CommCircuit n N) : PMF (QubitBasis n) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (C.basisWeight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ C.basisWeight_nonneg x), C.sum_basisWeight,
      ENNReal.ofReal_one])

/-- Point evaluation of `basisPMF`. -/
@[simp]
theorem basisPMF_apply (C : CommCircuit n N) (x : QubitBasis n) :
    C.basisPMF x = ENNReal.ofReal (C.basisWeight x) := by
  exact PMF.ofFintype_apply (f := fun y ↦ ENNReal.ofReal (C.basisWeight y)) _ x

/-- Real-valued probability `P(X = x) = |⟨ψ₀ | x⟩|^2`. -/
theorem basisPMF_toReal (C : CommCircuit n N) (x : QubitBasis n) :
    (C.basisPMF x).toReal = C.basisWeight x := by
  rw [C.basisPMF_apply, ENNReal.toReal_ofReal (C.basisWeight_nonneg x)]

/-- Probability mass function of the wave vector `K = k_X` in `ℤ^N`
(Equation `eq_pmfK` of `arXiv:2404.19727`). -/
noncomputable def wavePMF (C : CommCircuit n N) : PMF (Fin N → ℤ) :=
  C.basisPMF.map C.eigval

/-- Pushforward characterization of `wavePMF`. -/
theorem wavePMF_eq_map (C : CommCircuit n N) : C.wavePMF = C.basisPMF.map C.eigval := by rfl

/-- Probability mass function of the symmetrized difference `D = K - K'` of two i.i.d. copies of `K`
(Equation `eq_FUExp` of `arXiv:2404.19727`). -/
noncomputable def diffPMF (C : CommCircuit n N) : PMF (Fin N → ℤ) :=
  C.wavePMF.bind fun k ↦ C.wavePMF.map fun k' ↦ k - k'

/-- Difference-convolution characterization of `diffPMF`. -/
theorem diffPMF_eq_bind (C : CommCircuit n N) :
    C.diffPMF = C.wavePMF.bind fun k ↦ C.wavePMF.map fun k' ↦ k - k' := by rfl

/-- Probability mass function of the partial sum `S_t = K_1 + ... + K_t` of `t` i.i.d. copies of
`K` (used in `eq_compFUP2` and `thm:FUExpMultinomial`). -/
noncomputable def sumPMF (C : CommCircuit n N) : ℕ → PMF (Fin N → ℤ)
  | 0 => PMF.pure 0
  | t + 1 => (C.sumPMF t).bind fun s ↦ C.wavePMF.map fun k ↦ s + k

/-- Base case `S_0 = 0` for `sumPMF`. -/
@[simp]
theorem sumPMF_zero (C : CommCircuit n N) : C.sumPMF 0 = PMF.pure 0 := by rfl

/-- Step recurrence `S_{t+1} = S_t + K_{t+1}` for `sumPMF`. -/
theorem sumPMF_succ (C : CommCircuit n N) (t : ℕ) :
    C.sumPMF (t + 1) = (C.sumPMF t).bind fun s ↦ C.wavePMF.map fun k ↦ s + k := by rfl

/-- Equation characterization of `sumPMF`. -/
theorem sumPMF_eq (C : CommCircuit n N) (t : ℕ) :
    C.sumPMF t = match t with
      | 0 => PMF.pure 0
      | s + 1 => (C.sumPMF s).bind fun x ↦ C.wavePMF.map fun k ↦ x + k := by
  cases t
  · exact C.sumPMF_zero
  · exact C.sumPMF_succ _

/-- Probability mass function of the random walk `W_t = D_1 + ... + D_t`
(Equation `def_WD` of `arXiv:2404.19727`). -/
noncomputable def walkPMF (C : CommCircuit n N) : ℕ → PMF (Fin N → ℤ)
  | 0 => PMF.pure 0
  | t + 1 => (C.walkPMF t).bind fun w ↦ C.diffPMF.map fun d ↦ w + d

/-- Base case `W_0 = 0` for `walkPMF`. -/
@[simp]
theorem walkPMF_zero (C : CommCircuit n N) : C.walkPMF 0 = PMF.pure 0 := by rfl

/-- Step recurrence `W_{t+1} = W_t + D_{t+1}` for `walkPMF`. -/
theorem walkPMF_succ (C : CommCircuit n N) (t : ℕ) :
    C.walkPMF (t + 1) = (C.walkPMF t).bind fun w ↦ C.diffPMF.map fun d ↦ w + d := by rfl

/-- Finite-sum formula for `wavePMF` over basis indices. -/
theorem wavePMF_apply (C : CommCircuit n N) (k : Fin N → ℤ) :
    C.wavePMF k = ∑ x : QubitBasis n, if k = C.eigval x then C.basisPMF x else 0 := by
  rw [C.wavePMF_eq_map, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> rfl

/-- Real-valued probability mass `P(K = k)` as a sum of basis weights. -/
theorem wavePMF_toReal_eq_sum (C : CommCircuit n N) (k : Fin N → ℤ) :
    (C.wavePMF k).toReal = ∑ x : QubitBasis n, if k = C.eigval x then C.basisWeight x else 0 := by
  rw [C.wavePMF_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · exact C.basisPMF_toReal x
    · exact ENNReal.toReal_zero
  · intro x _
    split_ifs
    · exact C.basisPMF.apply_ne_top x
    · exact ENNReal.zero_ne_top

/-- Finiteness of the support of `wavePMF`. -/
theorem wavePMF_support_finite (C : CommCircuit n N) : C.wavePMF.support.Finite := by
  refine (Set.finite_range C.eigval).subset ?_
  intro k hk
  rw [PMF.mem_support_iff, C.wavePMF_apply] at hk
  by_contra hnot
  apply hk
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : k ≠ C.eigval x := fun heq ↦ hnot ⟨x, heq.symm⟩
  simp [hne]

/-- Double-sum formula for the symmetrized increment distribution `P(D = d)`. -/
theorem diffPMF_apply (C : CommCircuit n N) (d : Fin N → ℤ) :
    C.diffPMF d =
      ∑ x : QubitBasis n, ∑ y : QubitBasis n,
        if d = C.eigval x - C.eigval y then C.basisPMF x * C.basisPMF y else 0 := by
  rw [C.diffPMF_eq_bind, C.wavePMF_eq_map]
  simp only [PMF.bind_map, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply, PMF.map_comp, PMF.map_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- Real-valued double-sum formula for `P(D = d)`. -/
theorem diffPMF_toReal_eq_sum (C : CommCircuit n N) (d : Fin N → ℤ) :
    (C.diffPMF d).toReal =
      ∑ x : QubitBasis n, ∑ y : QubitBasis n,
        if d = C.eigval x - C.eigval y then C.basisWeight x * C.basisWeight y else 0 := by
  rw [C.diffPMF_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs
      · rw [ENNReal.toReal_mul, C.basisPMF_toReal, C.basisPMF_toReal]
      · exact ENNReal.toReal_zero
    · intro y _
      split_ifs
      · exact ENNReal.mul_ne_top (C.basisPMF.apply_ne_top x) (C.basisPMF.apply_ne_top y)
      · exact ENNReal.zero_ne_top
  · intro x _
    exact ENNReal.sum_ne_top.mpr fun y _ ↦ by
      split_ifs
      · exact ENNReal.mul_ne_top (C.basisPMF.apply_ne_top x) (C.basisPMF.apply_ne_top y)
      · exact ENNReal.zero_ne_top

/-- Symmetry `P(D = -d) = P(D = d)` of the symmetrized increment `D = K - K'`. -/
theorem diffPMF_symm (C : CommCircuit n N) (d : Fin N → ℤ) :
    C.diffPMF (-d) = C.diffPMF d := by
  rw [C.diffPMF_apply, C.diffPMF_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : (-d = C.eigval y - C.eigval x) ↔ (d = C.eigval x - C.eigval y) := by
    constructor <;> intro h
    · rw [← neg_neg d, h, neg_sub]
    · rw [h, neg_sub]
  simp only [heq, mul_comm]

/-- Finiteness of the support of `diffPMF`. -/
theorem diffPMF_support_finite (C : CommCircuit n N) : C.diffPMF.support.Finite := by
  refine ((Set.finite_range C.eigval).sub (Set.finite_range C.eigval)).subset ?_
  intro d hd
  rw [PMF.mem_support_iff, C.diffPMF_apply] at hd
  by_contra hnot
  apply hd
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  have hne : d ≠ C.eigval x - C.eigval y :=
    fun heq ↦ hnot ⟨C.eigval x, ⟨x, rfl⟩, C.eigval y, ⟨y, rfl⟩, heq.symm⟩
  simp [hne]

private lemma single_le_diff_sum (C : CommCircuit n N) (x y : QubitBasis n) :
    C.basisWeight x * C.basisWeight y ≤
      ∑ a : QubitBasis n, ∑ b : QubitBasis n,
        if C.eigval x - C.eigval y = C.eigval a - C.eigval b then
          C.basisWeight a * C.basisWeight b else 0 := by
  let g : QubitBasis n → QubitBasis n → ℝ := fun a b ↦
    if C.eigval x - C.eigval y = C.eigval a - C.eigval b then
      C.basisWeight a * C.basisWeight b else 0
  have hg_nn : ∀ a b, 0 ≤ g a b := fun a b ↦ by
    dsimp only [g]
    split_ifs
    · exact mul_nonneg (C.basisWeight_nonneg a) (C.basisWeight_nonneg b)
    · exact le_rfl
  calc
    C.basisWeight x * C.basisWeight y = g x y := by simp [g]
    _ ≤ ∑ b : QubitBasis n, g x b :=
      Finset.single_le_sum (f := fun b ↦ g x b) (fun b _ ↦ hg_nn x b) (Finset.mem_univ y)
    _ ≤ ∑ a : QubitBasis n, ∑ b : QubitBasis n, g a b :=
      Finset.single_le_sum (f := fun a ↦ ∑ b, g a b)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hg_nn a b) (Finset.mem_univ x)

/-- Positivity `P(D = 0) > 0` of the zero-increment probability. -/
theorem diffPMF_zero_pos (C : CommCircuit n N) : 0 < (C.diffPMF 0).toReal := by
  rw [C.diffPMF_toReal_eq_sum]
  have hdiag : ∑ x : QubitBasis n, C.basisWeight x ^ 2 ≤
      ∑ x : QubitBasis n, ∑ y : QubitBasis n,
        if (0 : Fin N → ℤ) = C.eigval x - C.eigval y then
          C.basisWeight x * C.basisWeight y else 0 := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    let f : QubitBasis n → ℝ := fun y ↦
      if (0 : Fin N → ℤ) = C.eigval x - C.eigval y then
        C.basisWeight x * C.basisWeight y else 0
    have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ by
      dsimp only [f]
      split_ifs
      · exact mul_nonneg (C.basisWeight_nonneg x) (C.basisWeight_nonneg y)
      · exact le_rfl
    calc
      C.basisWeight x ^ 2 = f x := by simp [f, sq]
      _ ≤ ∑ y : QubitBasis n, f y :=
        Finset.single_le_sum (f := f) (fun y _ ↦ hf_nn y) (Finset.mem_univ x)
  have hpos : 0 < ∑ x : QubitBasis n, C.basisWeight x ^ 2 := by
    have hsum1 := C.sum_basisWeight
    have hex : ∃ x : QubitBasis n, 0 < C.basisWeight x := by
      by_contra h
      push Not at h
      have hzero : ∑ x : QubitBasis n, C.basisWeight x = 0 :=
        Finset.sum_eq_zero fun x _ ↦ le_antisymm (h x) (C.basisWeight_nonneg x)
      linarith
    obtain ⟨x₀, hx₀⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_pos hx₀)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (C.basisWeight x)) (Finset.mem_univ x₀))
  exact lt_of_lt_of_le hpos hdiag

/-- Non-vanishing of `C.diffPMF 0`. -/
theorem diffPMF_zero_ne_zero (C : CommCircuit n N) : C.diffPMF 0 ≠ 0 := by
  intro h
  have hp := C.diffPMF_zero_pos
  rw [h, ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

/-- Finiteness of the support of the partial-sum distribution `S_t`. -/
theorem sumPMF_support_finite (C : CommCircuit n N) (t : ℕ) : (C.sumPMF t).support.Finite := by
  induction t with
  | zero =>
    simp [sumPMF]
  | succ t ih =>
    refine (ih.add C.wavePMF_support_finite).subset ?_
    intro s hs
    simp only [sumPMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    exact ⟨a, ha, b, hb, rfl⟩

/-- Finiteness of the support of the random-walk distribution `W_t`. -/
theorem walkPMF_support_finite (C : CommCircuit n N) (t : ℕ) : (C.walkPMF t).support.Finite := by
  induction t with
  | zero =>
    simp [walkPMF]
  | succ t ih =>
    refine (ih.add C.diffPMF_support_finite).subset ?_
    intro w hw
    simp only [walkPMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    exact ⟨a, ha, b, hb, rfl⟩

/-- Positivity `P(W_t = 0) > 0` of the return probability at every step `t`. -/
theorem walkPMF_zero_pos (C : CommCircuit n N) (t : ℕ) : 0 < (C.walkPMF t 0).toReal := by
  induction t with
  | zero =>
    simp [walkPMF]
  | succ t ih =>
    have h0 : C.walkPMF t 0 * C.diffPMF 0 ≤ C.walkPMF (t + 1) 0 := by
      simp only [walkPMF, PMF.bind_apply, PMF.map_apply]
      have h1 : C.diffPMF 0 ≤
          ∑' d : Fin N → ℤ, (if (0 : Fin N → ℤ) = 0 + d then C.diffPMF d else 0) := by
        simp
      have h2 : C.walkPMF t 0 *
            (∑' d : Fin N → ℤ, if (0 : Fin N → ℤ) = 0 + d then C.diffPMF d else 0) ≤
          ∑' w : Fin N → ℤ, C.walkPMF t w *
            (∑' d : Fin N → ℤ, if (0 : Fin N → ℤ) = w + d then C.diffPMF d else 0) :=
        le_tsum (f := fun w : Fin N → ℤ ↦
          C.walkPMF t w *
            ∑' d : Fin N → ℤ, if (0 : Fin N → ℤ) = w + d then C.diffPMF d else 0) 0
      calc
        C.walkPMF t 0 * C.diffPMF 0
          ≤ C.walkPMF t 0 *
              (∑' d : Fin N → ℤ, if (0 : Fin N → ℤ) = 0 + d then C.diffPMF d else 0) :=
            mul_le_mul_right h1 _
        _ ≤ ∑' w : Fin N → ℤ, C.walkPMF t w *
              (∑' d : Fin N → ℤ, if (0 : Fin N → ℤ) = w + d then C.diffPMF d else 0) := h2
        _ = _ := by
          refine tsum_congr fun w ↦ ?_
          congr 1
          refine tsum_congr fun d ↦ ?_
          split_ifs <;> rfl
    have hreal : (C.walkPMF t 0).toReal * (C.diffPMF 0).toReal ≤ (C.walkPMF (t + 1) 0).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono ((C.walkPMF (t + 1)).apply_ne_top 0) h0
    exact lt_of_lt_of_le (mul_pos ih C.diffPMF_zero_pos) hreal

/-- Identification `W_t ∼ S_t - S'_t` for two i.i.d. partial sums `S_t, S'_t`. -/
theorem walkPMF_eq_sumPMF_diff (C : CommCircuit n N) (t : ℕ) :
    C.walkPMF t = (C.sumPMF t).bind fun s ↦ (C.sumPMF t).map fun s' ↦ s - s' := by
  induction t with
  | zero =>
    ext x
    simp only [C.walkPMF_zero, C.sumPMF_zero, PMF.pure_bind, PMF.pure_apply, PMF.map_apply]
    rw [tsum_eq_single (0 : Fin N → ℤ)]
    · simp
    · intro a ha
      simp [ha]
  | succ t ih =>
    simp only [walkPMF, sumPMF, ih, diffPMF, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    congr 1
    funext s
    rw [PMF.bind_comm]
    congr 1
    funext k
    congr 1
    funext s'
    congr 1
    funext k'
    abel

/-- Collision identity `P(W_t = 0) = ∑_s P(S_t = s)^2`. -/
theorem walkPMF_zero_eq_tsum_sumPMF_sq (C : CommCircuit n N) (t : ℕ) :
    (C.walkPMF t 0).toReal = ∑' s : Fin N → ℤ, ((C.sumPMF t s).toReal) ^ 2 := by
  have hfin := C.sumPMF_support_finite t
  have happly : C.walkPMF t 0 = ∑' s : Fin N → ℤ, C.sumPMF t s * C.sumPMF t s := by
    rw [C.walkPMF_eq_sumPMF_diff, PMF.bind_apply]
    refine tsum_congr fun s ↦ ?_
    congr 1
    rw [PMF.map_apply]
    have hsub : ∀ s' : Fin N → ℤ,
        (if (0 : Fin N → ℤ) = s - s' then C.sumPMF t s' else 0) =
        (if s' = s then C.sumPMF t s' else 0) := fun s' ↦ by
      by_cases h : s' = s
      · subst h; simp
      · have h2 : (0 : Fin N → ℤ) ≠ s - s' := fun heq ↦ h (sub_eq_zero.mp heq.symm).symm
        simp [h, h2]
    refine (tsum_congr fun s' ↦ ?_).trans (tsum_ite_eq s fun s' ↦ C.sumPMF t s')
    convert hsub s'
  rw [happly]
  have hsupp : Function.support (fun s : Fin N → ℤ ↦ C.sumPMF t s * C.sumPMF t s) ⊆
      (C.sumPMF t).support := by
    intro s hs
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hs
    exact (PMF.mem_support_iff _ _).mpr hs.1
  have hsuppR : Function.support (fun s : Fin N → ℤ ↦ ((C.sumPMF t s).toReal) ^ 2) ⊆
      (C.sumPMF t).support := by
    intro s hs
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff] at hs
    rw [PMF.mem_support_iff]
    intro h0
    apply hs
    rw [h0, ENNReal.toReal_zero]
  rw [tsum_eq_sum (s := hfin.toFinset) (fun s hs ↦ by
    by_contra hne
    exact hs (hfin.mem_toFinset.mpr (hsupp hne)))]
  rw [tsum_eq_sum (s := hfin.toFinset) (fun s hs ↦ by
    by_contra hne
    exact hs (hfin.mem_toFinset.mpr (hsuppR hne)))]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_mul, sq]
  · intro s _
    exact ENNReal.mul_ne_top ((C.sumPMF t).apply_ne_top s) ((C.sumPMF t).apply_ne_top s)

private lemma tsum_pmf_toReal_mul {α : Type*} (p : PMF α) (hp : p.support.Finite) (g : α → ℂ) :
    ∑' a, ((p a).toReal : ℂ) * g a = ∑ a ∈ hp.toFinset, ((p a).toReal : ℂ) * g a := by
  refine tsum_eq_sum fun a ha ↦ ?_
  have h0 : p a = 0 := by
    by_contra hne
    exact ha (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
  simp [h0]

private lemma tsum_pmf_bind_mul {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (q : α → PMF β) (hq : ∀ a ∈ p.support, (q a).support.Finite)
    (hsupp : (p.bind q).support.Finite) (g : β → ℂ) :
    ∑' b, (((p.bind q) b).toReal : ℂ) * g b =
      ∑ a ∈ hp.toFinset, ((p a).toReal : ℂ) * ∑' b, ((q a b).toReal : ℂ) * g b := by
  rw [tsum_pmf_toReal_mul (p.bind q) hsupp g]
  have hterm : ∀ b ∈ hsupp.toFinset,
      (((p.bind q) b).toReal : ℂ) * g b =
        ∑ a ∈ hp.toFinset, ((p a).toReal : ℂ) * (((q a b).toReal : ℂ) * g b) := by
    intro b _
    have hbind : (p.bind q) b = ∑ a ∈ hp.toFinset, p a * q a b := by
      rw [PMF.bind_apply]
      refine tsum_eq_sum fun a ha ↦ ?_
      have h0 : p a = 0 := by
        by_contra hne
        exact ha (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
      simp [h0]
    rw [hbind, ENNReal.toReal_sum]
    · push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ENNReal.toReal_mul]
      push_cast
      ring
    · intro a _
      exact ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have ha' : a ∈ p.support := hp.mem_toFinset.mp ha
  rw [tsum_pmf_toReal_mul (q a) (hq a ha') g]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro b hb
    rw [Set.Finite.mem_toFinset] at hb ⊢
    rw [PMF.support_bind]
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha', hb⟩⟩
  · intro b _ hb
    have h0 : q a b = 0 := by
      by_contra hne
      exact hb ((hq a ha').mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0]

private lemma tsum_pmf_map_mul {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (f : α → β) (g : β → ℂ) :
    ∑' b, (((p.map f) b).toReal : ℂ) * g b =
      ∑' a, ((p a).toReal : ℂ) * g (f a) := by
  have hmap_fin : (p.map f).support.Finite := by
    rw [PMF.support_map]
    exact hp.image f
  have hbind : p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl
  rw [hbind, tsum_pmf_bind_mul p hp (fun a ↦ PMF.pure (f a))
    (fun a _ ↦ by simp) (by simpa [← hbind] using hmap_fin) g]
  rw [tsum_pmf_toReal_mul p hp (fun a ↦ g (f a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb
    simp [PMF.pure_apply_of_ne _ _ hb]

/-- Characteristic function representation `f_U(θ) = 𝔼[exp(i θ · K)]` (Equation `eq_fUExp`). -/
theorem quantumExpectation_eq_charFun_wavePMF (C : CommCircuit n N) (θ : Fin N → ℝ) :
    quantumExpectation C.unitary C.psi0 θ =
      ∑' k : Fin N → ℤ, ((C.wavePMF k).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (k j : ℂ)) := by
  rw [C.quantumExpectation_eq_sum]
  symm
  rw [wavePMF, tsum_pmf_map_mul C.basisPMF (Set.toFinite _) C.eigval, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [C.basisPMF_toReal]

/-- Characteristic function representation `F_U(0, θ) = 𝔼[exp(i θ · D)]` (Equation `eq_FUExp`). -/
theorem fidelity_eq_charFun_diffPMF (C : CommCircuit n N) (θ : Fin N → ℝ) :
    (fidelity C.unitary C.psi0 0 θ : ℂ) =
      ∑' d : Fin N → ℤ, ((C.diffPMF d).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ)) := by
  rw [C.fidelity_eq_norm_sq_sub, sub_zero]
  have hnorm : ((‖quantumExpectation C.unitary C.psi0 θ‖ ^ 2 : ℝ) : ℂ) =
      quantumExpectation C.unitary C.psi0 θ * conj (quantumExpectation C.unitary C.psi0 θ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm, C.quantumExpectation_eq_sum, map_sum, Finset.sum_mul_sum]
  symm
  have hfin := C.diffPMF_support_finite
  rw [tsum_pmf_toReal_mul C.diffPMF hfin]
  have hsum : ∀ d ∈ hfin.toFinset,
      ((C.diffPMF d).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ)) =
      ∑ x : QubitBasis n, ∑ y : QubitBasis n,
        if d = C.eigval x - C.eigval y then
          ((C.basisWeight x * C.basisWeight y : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * ((C.eigval x j - C.eigval y j) : ℂ))
        else 0 := by
    intro d _
    rw [C.diffPMF_toReal_eq_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hd
    · simp only [hd, Pi.sub_apply, Int.cast_sub, Complex.ofReal_mul]
    · simp
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmem : C.eigval x - C.eigval y ∈ hfin.toFinset ∨
      C.basisWeight x * C.basisWeight y = 0 := by
    by_cases h0 : C.basisWeight x * C.basisWeight y = 0
    · exact Or.inr h0
    · left
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff]
      intro hdiff
      have hto := C.diffPMF_toReal_eq_sum (C.eigval x - C.eigval y)
      rw [hdiff, ENNReal.toReal_zero] at hto
      have hge := C.single_le_diff_sum x y
      have hpos : 0 < C.basisWeight x * C.basisWeight y :=
        lt_of_le_of_ne (mul_nonneg (C.basisWeight_nonneg x) (C.basisWeight_nonneg y)) (Ne.symm h0)
      linarith
  have hexp :
      ((C.basisWeight x : ℂ) *
        Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * (C.eigval x j : ℂ))) *
      conj ((C.basisWeight y : ℂ) *
        Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * (C.eigval y j : ℂ))) =
      ((C.basisWeight x * C.basisWeight y : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * ((C.eigval x j - C.eigval y j) : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I * ∑ j, (θ j : ℂ) * (C.eigval y j : ℂ)) =
        -(Complex.I * ∑ j, (θ j : ℂ) * (C.eigval y j : ℂ)) := by
      simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal, map_intCast, neg_mul]
    rw [hconj]
    push_cast
    calc
      (C.basisWeight x : ℂ) *
          Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * (C.eigval x j : ℂ)) *
          ((C.basisWeight y : ℂ) *
            Complex.exp (-(Complex.I * ∑ j, (θ j : ℂ) * (C.eigval y j : ℂ))))
        = (C.basisWeight x : ℂ) * (C.basisWeight y : ℂ) *
            (Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * (C.eigval x j : ℂ)) *
              Complex.exp (-(Complex.I * ∑ j, (θ j : ℂ) * (C.eigval y j : ℂ)))) := by ring
      _ = (C.basisWeight x : ℂ) * (C.basisWeight y : ℂ) *
            Complex.exp (Complex.I * ∑ j,
              (θ j : ℂ) * ((C.eigval x j : ℂ) - (C.eigval y j : ℂ))) := by
        rw [← Complex.exp_add]
        congr 2
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
  rcases hmem with hmem | h0
  · rw [Finset.sum_ite_eq' hfin.toFinset (C.eigval x - C.eigval y),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn), hexp]
  · rw [hexp, h0, Complex.ofReal_zero, zero_mul]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs
    · simp
    · rfl

/-- Characteristic function representation `F_U(0, θ)^t = 𝔼[exp(i θ · W_t)]`. -/
theorem fidelity_pow_eq_charFun_walkPMF (C : CommCircuit n N) (θ : Fin N → ℝ) (t : ℕ) :
    ((fidelity C.unitary C.psi0 0 θ) ^ t : ℂ) =
      ∑' w : Fin N → ℤ, ((C.walkPMF t w).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) := by
  induction t with
  | zero =>
    simp only [pow_zero, walkPMF]
    rw [tsum_eq_single (0 : Fin N → ℤ)]
    · simp
    · intro w hw
      simp [PMF.pure_apply_of_ne _ _ hw]
  | succ t ih =>
    rw [pow_succ, ih, C.fidelity_eq_charFun_diffPMF]
    symm
    have hfin_t := C.walkPMF_support_finite t
    have hfin_d := C.diffPMF_support_finite
    have hfin_s := C.walkPMF_support_finite (t + 1)
    rw [walkPMF, tsum_pmf_bind_mul (C.walkPMF t) hfin_t
      (fun w ↦ C.diffPMF.map fun d ↦ w + d)
      (fun w _ ↦ by rw [PMF.support_map]; exact hfin_d.image _) hfin_s]
    rw [tsum_pmf_toReal_mul (C.walkPMF t) hfin_t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [tsum_pmf_map_mul C.diffPMF hfin_d]
    have hfact : ∀ d : Fin N → ℤ,
        ((C.diffPMF d).toReal : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * ((w + d) j : ℂ)) =
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) *
          (((C.diffPMF d).toReal : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ))) := by
      intro d
      have hexp : Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * ((w + d) j : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) *
          Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
      rw [hexp]
      ring
    simp_rw [hfact, tsum_mul_left]
    ring

/-- Real cosine-sum expansion `F_U(0, θ) = ∑_d P(D = d) cos(θ · d)`. -/
theorem fidelity_eq_real_cos_sum (C : CommCircuit n N) (θ : Fin N → ℝ) :
    fidelity C.unitary C.psi0 0 θ =
      ∑' d : Fin N → ℤ, (C.diffPMF d).toReal * Real.cos (∑ j : Fin N, θ j * (d j : ℝ)) := by
  have h := congr_arg Complex.re (C.fidelity_eq_charFun_diffPMF θ)
  rw [Complex.ofReal_re] at h
  rw [h]
  have hfin := C.diffPMF_support_finite
  rw [tsum_pmf_toReal_mul C.diffPMF hfin]
  rw [tsum_eq_sum (s := hfin.toFinset) (fun d hd ↦ by
    have h0 : C.diffPMF d = 0 := by
      by_contra hne
      exact hd (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0])]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have harg : Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ) =
      (((∑ j : Fin N, θ j * (d j : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Expected value `𝔼[K^(j)]` of the `j`-th component of `K` (Section 2.1 of `arXiv:2404.19727`). -/
noncomputable def meanK (C : CommCircuit n N) (j : Fin N) : ℝ :=
  ∑ x : QubitBasis n, C.basisWeight x * (C.eigval x j : ℝ)

/-- Explicit sum formula for `meanK`. -/
theorem meanK_eq (C : CommCircuit n N) (j : Fin N) :
    C.meanK j = ∑ x : QubitBasis n, C.basisWeight x * (C.eigval x j : ℝ) := by rfl

/-- Covariance matrix `Var(K)` of `K` (Section 2.1 of `arXiv:2404.19727`). -/
noncomputable def covMatrixK (C : CommCircuit n N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (∑ x : QubitBasis n, C.basisWeight x * (C.eigval x i : ℝ) * (C.eigval x j : ℝ)) -
      C.meanK i * C.meanK j

/-- Entrywise formula for `covMatrixK`. -/
theorem covMatrixK_apply (C : CommCircuit n N) (i j : Fin N) :
    C.covMatrixK i j =
      (∑ x : QubitBasis n, C.basisWeight x * (C.eigval x i : ℝ) * (C.eigval x j : ℝ)) -
        C.meanK i * C.meanK j := by rfl

/-- Covariance matrix `Var(D)` of the symmetrized increment `D = K - K'`. -/
noncomputable def covMatrixD (C : CommCircuit n N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∑' d : Fin N → ℤ, (C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ)

/-- Entrywise formula for `covMatrixD`. -/
theorem covMatrixD_apply (C : CommCircuit n N) (i j : Fin N) :
    C.covMatrixD i j = ∑' d : Fin N → ℤ, (C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) := by rfl

/-- Quantum expectation formula `𝔼[K^(j)] = ⟨ψ₀ | H_j | ψ₀⟩`. -/
theorem meanK_eq_quantumExpectation (C : CommCircuit n N) (j : Fin N) :
    (C.meanK j : ℂ) = inner ℂ C.psi0 (Matrix.toEuclideanLin (C.hamiltonian j) C.psi0) := by
  rw [C.meanK_eq]
  simp only [hamiltonian, basisWeight, PiLp.inner_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toEuclideanLin_diagonal_apply, inner_complex_mul_left]

/-- Quantum covariance formula
`Var(K)_{i,j} = ⟨ψ₀ | H_i H_j | ψ₀⟩ - ⟨ψ₀ | H_i | ψ₀⟩ ⟨ψ₀ | H_j | ψ₀⟩`. -/
theorem covMatrixK_eq_quantum (C : CommCircuit n N) (i j : Fin N) :
    (C.covMatrixK i j : ℂ) =
      inner ℂ C.psi0 (Matrix.toEuclideanLin (C.hamiltonian i * C.hamiltonian j) C.psi0) -
        inner ℂ C.psi0 (Matrix.toEuclideanLin (C.hamiltonian i) C.psi0) *
        inner ℂ C.psi0 (Matrix.toEuclideanLin (C.hamiltonian j) C.psi0) := by
  simp only [covMatrixK, Matrix.of_apply, Complex.ofReal_sub, Complex.ofReal_mul,
    C.meanK_eq_quantumExpectation]
  congr 1
  simp only [hamiltonian, Matrix.diagonal_mul_diagonal, basisWeight, PiLp.inner_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toEuclideanLin_diagonal_apply, inner_complex_mul_left]
  ring

/-- Symmetry (Hermitianness) of `Var(K)`. -/
theorem covMatrixK_isHermitian (C : CommCircuit n N) : C.covMatrixK.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, C.covMatrixK_apply]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ by ring
  · ring

/-- Quadratic form `vᵀ Var(K) v = ∑_x |⟨ψ₀ | x⟩|^2 (v · (k_x - 𝔼[K]))^2`. -/
theorem covMatrixK_quadForm (C : CommCircuit n N) (v : Fin N → ℝ) :
    dotProduct v (C.covMatrixK.mulVec v) =
      ∑ x : QubitBasis n, C.basisWeight x *
        (∑ j : Fin N, v j * ((C.eigval x j : ℝ) - C.meanK j)) ^ 2 := by
  have hsum1 := C.sum_basisWeight
  have hexpand : ∀ x : QubitBasis n,
      (∑ j : Fin N, v j * ((C.eigval x j : ℝ) - C.meanK j)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N,
          v i * v j * (((C.eigval x i : ℝ) - C.meanK i) * ((C.eigval x j : ℝ) - C.meanK j)) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcov :
      ∑ x : QubitBasis n,
        C.basisWeight x *
          (v i * v j * (((C.eigval x i : ℝ) - C.meanK i) * ((C.eigval x j : ℝ) - C.meanK j))) =
      v i * (C.covMatrixK i j * v j) := by
    have hfactor : ∀ x : QubitBasis n,
        C.basisWeight x *
          (v i * v j * (((C.eigval x i : ℝ) - C.meanK i) * ((C.eigval x j : ℝ) - C.meanK j))) =
        (v i * v j) * (C.basisWeight x * (C.eigval x i : ℝ) * (C.eigval x j : ℝ)
          - C.basisWeight x * (C.eigval x i : ℝ) * C.meanK j
          - C.basisWeight x * C.meanK i * (C.eigval x j : ℝ)
          + C.basisWeight x * (C.meanK i * C.meanK j)) := fun x ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x : QubitBasis n, C.basisWeight x * (C.eigval x i : ℝ) * C.meanK j =
        C.meanK i * C.meanK j := by
      rw [← Finset.sum_mul]; rfl
    have h2 : ∑ x : QubitBasis n, C.basisWeight x * C.meanK i * (C.eigval x j : ℝ) =
        C.meanK i * C.meanK j := by
      calc
        ∑ x : QubitBasis n, C.basisWeight x * C.meanK i * (C.eigval x j : ℝ)
          = C.meanK i * ∑ x : QubitBasis n, C.basisWeight x * (C.eigval x j : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = C.meanK i * C.meanK j := rfl
    have h3 : ∑ x : QubitBasis n, C.basisWeight x * (C.meanK i * C.meanK j) =
        C.meanK i * C.meanK j := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    rw [h1, h2, h3]
    change (v i * v j) *
        ((∑ x, C.basisWeight x * (C.eigval x i : ℝ) * (C.eigval x j : ℝ)) -
          C.meanK i * C.meanK j - C.meanK i * C.meanK j + C.meanK i * C.meanK j) =
      v i * (((∑ x, C.basisWeight x * (C.eigval x i : ℝ) * (C.eigval x j : ℝ)) -
          C.meanK i * C.meanK j) * v j)
    ring
  exact hcov.symm

/-- Positive semidefiniteness of the covariance matrix `Var(K)`. -/
theorem covMatrixK_posSemidef (C : CommCircuit n N) : C.covMatrixK.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨C.covMatrixK_isHermitian, fun v ↦ ?_⟩
  simp only [star_trivial, C.covMatrixK_quadForm]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (C.basisWeight_nonneg x) (sq_nonneg _)

/-- Symmetrized covariance identity `Var(D) = 2 Var(K)`. -/
theorem covMatrixD_eq_two_smul_covMatrixK (C : CommCircuit n N) :
    C.covMatrixD = (2 : ℝ) • C.covMatrixK := by
  ext i j
  simp only [covMatrixD, covMatrixK, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hfin := C.diffPMF_support_finite
  rw [tsum_eq_sum (s := hfin.toFinset) (fun d hd ↦ by
    have h0 : C.diffPMF d = 0 := by
      by_contra hne
      exact hd (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0])]
  have hterm : ∀ d ∈ hfin.toFinset,
      (C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) =
      ∑ x : QubitBasis n, ∑ y : QubitBasis n,
        if d = C.eigval x - C.eigval y then
          C.basisWeight x * C.basisWeight y *
            (((C.eigval x i : ℝ) - (C.eigval y i : ℝ)) *
              ((C.eigval x j : ℝ) - (C.eigval y j : ℝ)))
        else 0 := by
    intro d _
    rw [C.diffPMF_toReal_eq_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hd
    · simp only [hd, Pi.sub_apply, Int.cast_sub]
      ring
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hdouble :
      ∑ x : QubitBasis n, ∑ d ∈ hfin.toFinset, ∑ y : QubitBasis n,
        (if d = C.eigval x - C.eigval y then
          C.basisWeight x * C.basisWeight y *
            (((C.eigval x i : ℝ) - (C.eigval y i : ℝ)) *
              ((C.eigval x j : ℝ) - (C.eigval y j : ℝ)))
        else 0) =
      ∑ x : QubitBasis n, ∑ y : QubitBasis n,
        C.basisWeight x * C.basisWeight y *
          (((C.eigval x i : ℝ) - (C.eigval y i : ℝ)) *
            ((C.eigval x j : ℝ) - (C.eigval y j : ℝ))) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h0 : C.basisWeight x * C.basisWeight y = 0
    · simp [h0]
    · have hmem : C.eigval x - C.eigval y ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset, PMF.mem_support_iff]
        intro hdiff
        have hto := C.diffPMF_toReal_eq_sum (C.eigval x - C.eigval y)
        rw [hdiff, ENNReal.toReal_zero] at hto
        have hpos : 0 < C.basisWeight x * C.basisWeight y :=
          lt_of_le_of_ne (mul_nonneg (C.basisWeight_nonneg x) (C.basisWeight_nonneg y)) (Ne.symm h0)
        have hge := C.single_le_diff_sum x y
        linarith
      rw [Finset.sum_ite_eq' hfin.toFinset (C.eigval x - C.eigval y),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn)]
  rw [hdouble]
  have hsum1 := C.sum_basisWeight
  have hexp : ∀ x y : QubitBasis n,
      C.basisWeight x * C.basisWeight y *
        (((C.eigval x i : ℝ) - (C.eigval y i : ℝ)) *
          ((C.eigval x j : ℝ) - (C.eigval y j : ℝ))) =
      (C.basisWeight x * (C.eigval x i : ℝ) * (C.eigval x j : ℝ)) * C.basisWeight y
      + C.basisWeight x * (C.basisWeight y * (C.eigval y i : ℝ) * (C.eigval y j : ℝ))
      - (C.basisWeight x * (C.eigval x i : ℝ)) * (C.basisWeight y * (C.eigval y j : ℝ))
      - (C.basisWeight x * (C.eigval x j : ℝ)) * (C.basisWeight y * (C.eigval y i : ℝ)) :=
    fun x y ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hsum1, mul_one, one_mul]
  change (∑ x, C.basisWeight x * (C.eigval x i : ℝ) * (C.eigval x j : ℝ)) +
      (∑ y, C.basisWeight y * (C.eigval y i : ℝ) * (C.eigval y j : ℝ)) -
      C.meanK i * C.meanK j - C.meanK j * C.meanK i = _
  ring

/-- Quadratic form `vᵀ Var(D) v = ∑_d P(D = d) (v · d)^2`. -/
theorem covMatrixD_quadForm (C : CommCircuit n N) (v : Fin N → ℝ) :
    dotProduct v (C.covMatrixD.mulVec v) =
      ∑' d : Fin N → ℤ, (C.diffPMF d).toReal * (∑ j : Fin N, v j * (d j : ℝ)) ^ 2 := by
  have hfin := C.diffPMF_support_finite
  rw [tsum_eq_sum (s := hfin.toFinset) (fun d hd ↦ by
    have h0 : C.diffPMF d = 0 := by
      by_contra hne
      exact hd (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0])]
  simp only [dotProduct, Matrix.mulVec, covMatrixD, Matrix.of_apply]
  have hinner : ∀ i j : Fin N,
      ∑' d : Fin N → ℤ, (C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) =
        ∑ d ∈ hfin.toFinset, (C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) := fun i j ↦
    tsum_eq_sum fun d hd ↦ by
      have h0 : C.diffPMF d = 0 := by
        by_contra hne
        exact hd (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
      simp [h0]
  simp_rw [hinner, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, ∑ d ∈ hfin.toFinset,
        v i * ((C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) * v j) =
      ∑ d ∈ hfin.toFinset,
        (C.diffPMF d).toReal * (∑ j : Fin N, v j * (d j : ℝ)) ^ 2 := by
    calc
      ∑ i : Fin N, ∑ j : Fin N, ∑ d ∈ hfin.toFinset,
          v i * ((C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) * v j)
        = ∑ i : Fin N, ∑ d ∈ hfin.toFinset, ∑ j : Fin N,
          v i * ((C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) * v j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ d ∈ hfin.toFinset, ∑ i : Fin N, ∑ j : Fin N,
          v i * ((C.diffPMF d).toReal * (d i : ℝ) * (d j : ℝ) * v j) := Finset.sum_comm
      _ = ∑ d ∈ hfin.toFinset,
          (C.diffPMF d).toReal * (∑ j : Fin N, v j * (d j : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hswap]
  rw [Finset.sum_comm]

/-- Support `Δ` of the symmetrized increment random variable `D = K - K'`
(Equation `def_bDelta` of `arXiv:2404.19727`, restricted to positive-probability increments). -/
noncomputable def supportDiff (C : CommCircuit n N) : Set (Fin N → ℤ) :=
  C.diffPMF.support

/-- Equality identifying `supportDiff` with `diffPMF.support`. -/
theorem supportDiff_eq (C : CommCircuit n N) : C.supportDiff = C.diffPMF.support := by rfl

/-- Membership characterization for `supportDiff`. -/
theorem mem_supportDiff_iff (C : CommCircuit n N) (d : Fin N → ℤ) :
    d ∈ C.supportDiff ↔ C.diffPMF d ≠ 0 :=
  PMF.mem_support_iff C.diffPMF d

/-- Any difference `k_x - k_y` of basis states with positive weights belongs to `supportDiff`. -/
theorem mem_supportDiff_of_basisWeight_pos (C : CommCircuit n N) {x y : QubitBasis n}
    (hx : 0 < C.basisWeight x) (hy : 0 < C.basisWeight y) :
    C.eigval x - C.eigval y ∈ C.supportDiff := by
  rw [C.mem_supportDiff_iff]
  intro h0
  have hto := C.diffPMF_toReal_eq_sum (C.eigval x - C.eigval y)
  rw [h0, ENNReal.toReal_zero] at hto
  have hge := C.single_le_diff_sum x y
  have hpos : 0 < C.basisWeight x * C.basisWeight y := mul_pos hx hy
  linarith

/-- The discrete lattice `lat(W) = span_ℤ(Δ) ⊆ ℤ^N` of the random walk `W`
(Equation `eq_latWspan` of `arXiv:2404.19727`). -/
noncomputable def walkLattice (C : CommCircuit n N) : AddSubgroup (Fin N → ℤ) :=
  AddSubgroup.closure C.supportDiff

/-- Closure characterization of `walkLattice`. -/
theorem walkLattice_eq_closure (C : CommCircuit n N) :
    C.walkLattice = AddSubgroup.closure C.supportDiff := by rfl

/-- Every increment in `supportDiff` belongs to `walkLattice`. -/
theorem mem_walkLattice_of_mem_supportDiff (C : CommCircuit n N) {d : Fin N → ℤ}
    (hd : d ∈ C.supportDiff) : d ∈ C.walkLattice := by
  exact C.walkLattice_eq_closure ▸ AddSubgroup.subset_closure hd

/-- Equation `eq_latWspan`: `lat(W) = span_ℕ(Δ) = span_ℤ(Δ)` by symmetry of `D`. -/
theorem walkLattice_eq_natSpan (C : CommCircuit n N) :
    (C.walkLattice : Set (Fin N → ℤ)) =
      (AddSubmonoid.closure C.supportDiff : Set (Fin N → ℤ)) := by
  have hneg : ∀ y ∈ AddSubmonoid.closure C.supportDiff,
      -y ∈ AddSubmonoid.closure C.supportDiff := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem z hz =>
      refine AddSubmonoid.subset_closure ?_
      rw [supportDiff, PMF.mem_support_iff, C.diffPMF_symm]
      exact (PMF.mem_support_iff _ _).mp hz
    | zero => rw [neg_zero]; exact AddSubmonoid.zero_mem _
    | add _ _ _ _ ha hb => rw [neg_add]; exact AddSubmonoid.add_mem _ ha hb
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ AddSubgroup.closure C.supportDiff at hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact AddSubmonoid.subset_closure hy
    | zero => exact AddSubmonoid.zero_mem _
    | add _ _ _ _ ha hb => exact AddSubmonoid.add_mem _ ha hb
    | neg y _ hy => exact hneg y hy
  · intro x hx
    exact AddSubmonoid.closure_le.mpr AddSubgroup.subset_closure hx

/-- Canonical lattice volume `V_U = [ℤ^N : lat(W)]` (covolume of `lat(W) ⊆ ℤ^N`;
when `lat(W)` has full rank `N`, equals `|det(B)|` for any `ℤ`-basis `B` of `lat(W)`). -/
noncomputable def latticeVolume (C : CommCircuit n N) : ℕ :=
  C.walkLattice.index

/-- Index characterization of `latticeVolume`. -/
theorem latticeVolume_eq_index (C : CommCircuit n N) :
    C.latticeVolume = C.walkLattice.index := by rfl

/-- Equivalence between positive definiteness of `Var(K)`, full `ℝ`-span of `supportDiff`,
and non-degeneracy of the symmetrized increment distribution. -/
theorem covMatrixK_posDef_iff_supportDiff_span (C : CommCircuit n N) :
    C.covMatrixK.PosDef ↔
      ∀ v : Fin N → ℝ, (∀ d ∈ C.supportDiff, ∑ j : Fin N, v j * (d j : ℝ) = 0) → v = 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩ v hv
    by_contra hne
    have hD : dotProduct v (C.covMatrixD.mulVec v) = 0 := by
      rw [C.covMatrixD_quadForm]
      have hzero : (fun d : Fin N → ℤ ↦
          (C.diffPMF d).toReal * (∑ j : Fin N, v j * (d j : ℝ)) ^ 2) = fun _ ↦ 0 := by
        ext d
        by_cases hd : d ∈ C.supportDiff
        · simp [hv d hd]
        · have h0 : C.diffPMF d = 0 := by
            by_contra hne'
            exact hd ((PMF.mem_support_iff _ _).mpr hne')
          simp [h0]
      rw [hzero, tsum_zero]
    rw [C.covMatrixD_eq_two_smul_covMatrixK, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at hD
    have hKpos : 0 < dotProduct v (C.covMatrixK.mulVec v) := by
      simpa only [star_trivial] using hpos hne
    linarith
  · intro horth
    refine ⟨C.covMatrixK_isHermitian, fun {v} hne ↦ ?_⟩
    simp only [star_trivial]
    have hK_nn : 0 ≤ dotProduct v (C.covMatrixK.mulVec v) := by
      simpa only [star_trivial] using C.covMatrixK_posSemidef.dotProduct_mulVec_nonneg v
    have hD_nn : 0 ≤ dotProduct v (C.covMatrixD.mulVec v) := by
      rw [C.covMatrixD_eq_two_smul_covMatrixK, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
    have hD_pos : 0 < dotProduct v (C.covMatrixD.mulVec v) := by
      by_contra hle
      have hD0 : dotProduct v (C.covMatrixD.mulVec v) = 0 := le_antisymm (not_lt.mp hle) hD_nn
      rw [C.covMatrixD_quadForm] at hD0
      have hfin := C.diffPMF_support_finite
      rw [tsum_eq_sum (s := hfin.toFinset) (fun d hd ↦ by
        have h0 : C.diffPMF d = 0 := by
          by_contra hne'
          exact hd (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne'))
        simp [h0])] at hD0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp hD0
      apply hne
      apply horth
      intro d hd
      have hmem := hfin.mem_toFinset.mpr hd
      have hprod := hall d hmem
      have hpos_d : 0 < (C.diffPMF d).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hd) (C.diffPMF.apply_ne_top d)
      rcases mul_eq_zero.mp hprod with h0 | hsq
      · linarith
      · exact sq_eq_zero_iff.mp hsq
    rw [C.covMatrixD_eq_two_smul_covMatrixK, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at hD_pos
    linarith

/-- Positive definiteness of `Var(K)` is equivalent to `det(Var(K)) ≠ 0`. -/
theorem covMatrixK_posDef_iff_det_ne_zero (C : CommCircuit n N) :
    C.covMatrixK.PosDef ↔ C.covMatrixK.det ≠ 0 := by
  have hH := C.covMatrixK_isHermitian
  have hpsd := C.covMatrixK_posSemidef
  rw [hH.posDef_iff_eigenvalues_pos, hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  constructor
  · intro hpos
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  · intro hprod i
    have hnn := hpsd.eigenvalues_nonneg i
    have hne : hH.eigenvalues i ≠ 0 := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- Approximate frame potential `ℱ̃_U(t) = V_U / ((4πt)^(N/2) √det(Var(K)))`
(Theorem 2, `thm_CLTBound` of `arXiv:2404.19727`). -/
noncomputable def approxFramePotential (C : CommCircuit n N) (t : ℕ) : ℝ :=
  (C.latticeVolume : ℝ) /
    ((4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * Real.sqrt C.covMatrixK.det)

/-- Closed-form equation for `approxFramePotential`. -/
theorem approxFramePotential_eq (C : CommCircuit n N) (t : ℕ) :
    C.approxFramePotential t = (C.latticeVolume : ℝ) /
      ((4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * Real.sqrt C.covMatrixK.det) := by rfl

/-- Approximate expressiveness `ℰ̃_U(t) = (√det(Var(K)) / V_U) (4πt)^(N/2) ℱ_Haar(t)`
(Corollary 2, `cor_exp` of `arXiv:2404.19727`). -/
noncomputable def approxExpressiveness (C : CommCircuit n N) (t : ℕ) : ℝ :=
  Real.sqrt C.covMatrixK.det / (C.latticeVolume : ℝ) *
    (4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * haarFramePotential n t

/-- Closed-form equation for `approxExpressiveness`. -/
theorem approxExpressiveness_eq (C : CommCircuit n N) (t : ℕ) :
    C.approxExpressiveness t = Real.sqrt C.covMatrixK.det / (C.latticeVolume : ℝ) *
      (4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * haarFramePotential n t := by rfl

/-- Ratio identity `ℰ̃_U(t) = ℱ_Haar(t) / ℱ̃_U(t)`. -/
theorem approxExpressiveness_eq_haar_div_approxFramePotential (C : CommCircuit n N) (t : ℕ) :
    C.approxExpressiveness t = haarFramePotential n t / C.approxFramePotential t := by
  rw [C.approxExpressiveness_eq, C.approxFramePotential_eq, div_div_eq_mul_div, div_mul_eq_mul_div]
  ring

end CommCircuit

end Papers.arxiv_2404_19727
