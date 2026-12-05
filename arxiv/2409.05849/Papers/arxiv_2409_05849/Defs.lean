module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Wasserstein Compilation

This module defines the mathematical objects of *Quantum Wasserstein Compilation: Unitary
Compilation using the Quantum Earth Mover's Distance* (arXiv:2409.05849) on top of canonical
`Mathlib`, `TauCeti`, and `CslibFrontier` carriers:

- Multi-qubit Hilbert spaces `QubitSpace n` (`EuclideanSpace ℂ (Fin n → Bool)`), density matrices
  (`Cslib.Quantum.IsDensityMatrix`), pure states (`Cslib.Quantum.pureState`), trace norm
  (`Matrix.traceNorm`), trace distance (`Cslib.Quantum.traceDistance`), and fidelity
  (`quantumFidelity`, built from `Cslib.Quantum.rootFidelity`).
- The unitarily invariant Fubini–Study probability measure `fubiniStudyMeasure` on unit state
  vectors, induced from `TauCeti.Probability.uniformSphereMeasure`.
- Unitary compilation figures of merit and cost functions:
  average fidelity (`averageFidelity`, Eq. `eq:haar-av-fid`), set-average fidelity
  (`setAverageFidelity`, Eq. `eq:set-avg-fidelity`), Hilbert–Schmidt test cost
  (`hstCost`, Eq. `eq:HST`), and Loschmidt echo test cost (`letCost`, Eq. `eq:LET`).
- Single-qubit and subsystem partial traces (`partialTraceQubit`, `partialTraceFirst`,
  `partialTraceLast`, `tensorIdentityQubit`, `IsHermitian.tensorIdentityQubit`), the quantum
  Lipschitz constant (`quantumLipschitzNorm`), the primal and dual quantum Wasserstein distance of
  order 1 (`quantumW1Norm`, `quantumW1Dist`, `quantumW1Dual`, Proposition `prop:dual-form-EM` /
  Eq. `eqn:dual-EM`).
- The ideal quantum Wasserstein compilation cost (`qwcCost`, Definition `def:qwc` /
  Eq. `eq:CEM-exact`), $n$-qubit Pauli strings and $k$-local observables (`pauliString`,
  `IsKLocalObservable`, Eq. `eq:hamiltonian`), the $k$-local Wasserstein distance
  (`kLocalW1Dist`, Eq. `eq:k-local-EM`), the empirical QWC cost (`empiricalQwcCost`,
  Eq. `eq:empirical_CEM`), the discriminator linear program (`IsLpFeasible`,
  `lpW1Dist`), and the single-qubit $U_3$ Euler decomposition (`rotY`, `rotZ`, `u3Gate`,
  Eq. `eq:u3-gate`).

All declarations live in `namespace Papers.arxiv_2409_05849`.
-/

public section

noncomputable section

open Matrix MeasureTheory Metric
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2409_05849

/-! ### Multi-qubit Hilbert spaces and unitary action -/

/-- Computational basis indices for an `n`-qubit quantum system. -/
abbrev QubitIndex (n : ℕ) : Type := Fin n → Bool

/-- State space `ℋₙ = (ℂ²)⊗ⁿ ≅ ℂ^{2ⁿ}` of an `n`-qubit quantum system. -/
abbrev QubitSpace (n : ℕ) : Type := EuclideanSpace ℂ (QubitIndex n)

/-- Complex linear operators on the `n`-qubit Hilbert space `ℋₙ`. -/
abbrev QubitMatrix (n : ℕ) : Type := Matrix (QubitIndex n) (QubitIndex n) ℂ

/-- Action of a unitary matrix `U` on a state vector `ψ ∈ ℂ^ι`. -/
@[expose] def applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ ψ.ofLp)

/-- Action of a unitary matrix preserves the Euclidean norm of a state vector. -/
theorem norm_applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖applyUnitary U ψ‖ = ‖ψ‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (U : Matrix ι ι ℂ)).mp U.2 ψ

/-- Action of a unitary matrix restricted to the unit sphere of pure state vectors. -/
@[expose] def applyUnitarySphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : sphere (0 : EuclideanSpace ℂ ι) 1) :
    sphere (0 : EuclideanSpace ℂ ι) 1 :=
  ⟨applyUnitary U ψ.1, by
    simpa only [mem_sphere_zero_iff_norm, norm_applyUnitary] using ψ.2⟩

/-- Pure-state density matrix `|U ψ⟩⟨U ψ|` equals `U |ψ⟩⟨ψ| Uᴴ`. -/
theorem pureState_applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.pureState (applyUnitary U ψ) =
      (U : Matrix ι ι ℂ) * Cslib.Quantum.pureState ψ * (U : Matrix ι ι ℂ)ᴴ := by
  ext i j
  have hlhs : Cslib.Quantum.pureState (applyUnitary U ψ) i j =
      ∑ k, ∑ l, (U : Matrix ι ι ℂ) i k * ψ.ofLp k *
        (star ((U : Matrix ι ι ℂ) j l) * star (ψ.ofLp l)) := by
    simp only [Cslib.Quantum.pureState_apply, applyUnitary, Matrix.mulVec, dotProduct,
      star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have hrhs : ((U : Matrix ι ι ℂ) * Cslib.Quantum.pureState ψ * (U : Matrix ι ι ℂ)ᴴ) i j =
      ∑ l, ∑ k, (U : Matrix ι ι ℂ) i k * (ψ.ofLp k * star (ψ.ofLp l)) *
        star ((U : Matrix ι ι ℂ) j l) := by
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### Complex-to-real isometric identification and Fubini–Study measure -/

/-- Real-linear isometric equivalence identifying `ℂ^ι` with `ℝ^{ι ⊕ ι}` via real and imaginary
parts, used to transport `TauCeti.Probability.uniformSphereMeasure` to complex unit spheres. -/
@[expose] def complexRealEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun z := WithLp.toLp 2 (Sum.elim (fun i ↦ (z.ofLp i).re) (fun i ↦ (z.ofLp i).im))
  invFun x := WithLp.toLp 2 fun i ↦
    ((x.ofLp (Sum.inl i) : ℂ) + (x.ofLp (Sum.inr i) : ℂ) * Complex.I)
  left_inv z := by
    ext i
    simp [Complex.re_add_im]
  right_inv x := by
    ext k
    cases k <;> simp
  map_add' z w := by
    ext k
    cases k <;> simp
  map_smul' r z := by
    ext k
    cases k <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((z.ofLp i).re) ^ 2 + ((z.ofLp i).im) ^ 2 = ‖z.ofLp i‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Sphere homeomorphism induced by `(complexRealEquiv ι).symm`. -/
@[expose] def complexRealSphereSymm (ι : Type*) [Fintype ι] :
    sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 :=
  fun x ↦ ⟨(complexRealEquiv ι).symm x.1, by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using x.2⟩

/-- The unitarily invariant Fubini–Study probability measure on pure state vectors in `ℂ^ι`,
defined as the pushforward of `TauCeti.Probability.uniformSphereMeasure` on `ℝ^{ι ⊕ ι}` along
the isometric identification `complexRealSphereSymm ι`. Since pure-state observables are invariant
under global phases, integration against `fubiniStudyMeasure ι` coincides with integration over
complex projective space `ℂP^{|ι|-1}` under the normalized Fubini–Study measure. -/
def fubiniStudyMeasure (ι : Type*) [Fintype ι] : Measure (sphere (0 : EuclideanSpace ℂ ι) 1) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).map
    (complexRealSphereSymm ι)

/-- Continuity of `complexRealSphereSymm`. -/
@[fun_prop]
theorem continuous_complexRealSphereSymm (ι : Type*) [Fintype ι] :
    Continuous (complexRealSphereSymm ι) :=
  ((complexRealEquiv ι).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Measurability of `complexRealSphereSymm`. -/
@[fun_prop]
theorem measurable_complexRealSphereSymm (ι : Type*) [Fintype ι] :
    Measurable (complexRealSphereSymm ι) :=
  (continuous_complexRealSphereSymm ι).measurable

/-- `fubiniStudyMeasure ι` is a probability measure whenever `ι` is nonempty. -/
theorem isProbabilityMeasure_fubiniStudyMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (fubiniStudyMeasure ι) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (ι ⊕ ι)) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟨0, EuclideanSpace.single (Sum.inl i₀) (1 : ℝ), ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (ι ⊕ ι) ↦ v.ofLp (Sum.inl i₀)) h
    simp at h0
  exact ⟨by
    rw [fubiniStudyMeasure, Measure.map_apply (measurable_complexRealSphereSymm ι) .univ,
      Set.preimage_univ, measure_univ]⟩

/-! ### Fidelity and unitary compilation cost functions (Section 2.1–2.2) -/

/-- Uhlmann–Jozsa quantum fidelity `F(ρ, σ) = (Tr √(√ρ σ √ρ))² = (rootFidelity ρ σ)²`,
matching the squared-fidelity convention of Section 2.3 and Appendix A of arXiv:2409.05849. -/
def quantumFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (Cslib.Quantum.rootFidelity ρ σ) ^ 2

/-- Pure-state fidelity `F(|ψ⟩, |φ⟩) = |⟨ψ | φ⟩|²`. -/
def pureFidelity {ι : Type*} [Fintype ι]
    (ψ φ : EuclideanSpace ℂ ι) : ℝ :=
  ‖@inner ℂ _ _ ψ φ‖ ^ 2

/-- **Definition 1 (Average Fidelity, `eq:haar-av-fid`)**:
`F̄(U, V) = ∫ dψ |⟨ψ | V† U | ψ⟩|²` with respect to the unitarily invariant Fubini–Study
probability measure on pure states. -/
def averageFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) : ℝ :=
  ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
    pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1) ∂fubiniStudyMeasure ι

/-- **Set-average state fidelity (`eq:set-avg-fidelity`)**:
`F(U, V, 𝒜) = (1 / |𝒜|) ∑_{ψ ∈ 𝒜} |⟨ψ | V† U | ψ⟩|²`. -/
def setAverageFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (A : Finset (sphere (0 : EuclideanSpace ℂ ι) 1)) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ ψ ∈ A, pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)

/-- **Hilbert–Schmidt test cost (`eq:HST`)**:
`C_HST(U, V) = 1 - |Tr(V† U)|² / d²` (for `n` qubits, `d² = 4ⁿ`). -/
def hstCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) : ℝ :=
  1 - ‖((V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)).trace‖ ^ 2 / ((Fintype.card ι : ℝ) ^ 2)

/-- **Loschmidt echo test cost (`eq:LET`)**:
`C_LET(U, V, 𝒜) = 1 - (1 / |𝒜|) ∑_{ψ ∈ 𝒜} |⟨ψ | V† U | ψ⟩|² = 1 - F(U, V, 𝒜)`. -/
def letCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (A : Finset (sphere (0 : EuclideanSpace ℂ ι) 1)) : ℝ :=
  1 - setAverageFidelity U V A

/-- Pure-state overlap `|⟨V ψ | U ψ⟩|²` equals `|⟨ψ | V† U | ψ⟩|²`. -/
theorem pureFidelity_applyUnitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureFidelity (applyUnitary V ψ) (applyUnitary U ψ) =
      ‖@inner ℂ _ _ ψ
        (WithLp.toLp 2 (((V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *ᵥ ψ.ofLp))‖ ^ 2 := by
  unfold pureFidelity applyUnitary
  congr 2
  have h1 : @inner ℂ _ _ (WithLp.toLp 2 ((V : Matrix ι ι ℂ) *ᵥ ψ.ofLp))
      (WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ ψ.ofLp)) =
      ∑ j, ∑ k, ∑ l, (U : Matrix ι ι ℂ) j l * ψ.ofLp l *
        (star ((V : Matrix ι ι ℂ) j k) * star (ψ.ofLp k)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
      Pi.star_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
  have h2 : @inner ℂ _ _ ψ
      (WithLp.toLp 2 (((V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *ᵥ ψ.ofLp)) =
      ∑ k, ∑ l, ∑ j, star ((V : Matrix ι ι ℂ) j k) * (U : Matrix ι ι ℂ) j l *
        ψ.ofLp l * star (ψ.ofLp k) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Multi-qubit partial traces and tensor embeddings -/

/-- Equivalence splitting an `n`-qubit bitstring into qubit `i` and the remaining `n - 1` qubits. -/
@[expose] def qubitSplitEquiv {n : ℕ} (i : Fin n) :
    QubitIndex n ≃ Bool × ({j : Fin n // j ≠ i} → Bool) where
  toFun x := (x i, fun j ↦ x j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [h]
  right_inv p := by
    rcases p with ⟨b, y⟩
    ext
    · simp
    · rename_i j
      simp [j.2]

/-- Partial trace `Trᵢ` over qubit `i` of an `n`-qubit operator, reusing
`Cslib.Quantum.partialTraceLeft` via `qubitSplitEquiv i`. -/
def partialTraceQubit {n : ℕ} (i : Fin n) (X : QubitMatrix n) :
    Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ :=
  Cslib.Quantum.partialTraceLeft
    (X.submatrix (qubitSplitEquiv i).symm (qubitSplitEquiv i).symm)

/-- Embedding `Iᵢ ⊗ K` of an operator `K` on the complementary `n - 1` qubits into `n` qubits,
acting as the identity on qubit `i`. -/
def tensorIdentityQubit {n : ℕ} (i : Fin n)
    (K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ) :
    QubitMatrix n :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ K).submatrix (qubitSplitEquiv i) (qubitSplitEquiv i)

/-- Equivalence splitting an `n`-qubit bitstring into the first `k` qubits and the remaining
`n - k` qubits (for `k ≤ n`). -/
@[expose] def subsystemSplitEquiv {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    QubitIndex n ≃ QubitIndex k × QubitIndex (n - k) where
  toFun x :=
    (fun j ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩,
     fun j ↦ x ⟨k + j.1, by omega⟩)
  invFun p j :=
    if h : j.1 < k then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - k, by omega⟩
  left_inv x := by
    funext j
    by_cases h : j.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext j
    · simp [j.2]
    · have h : ¬ k + j.1 < k := by omega
      simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)

/-- Reduced operator `ρ_{1..k} = Tr_{k+1..n}(ρ)` on the first `k` qubits. -/
def partialTraceLast {n : ℕ} (k : ℕ) (hk : k ≤ n) (X : QubitMatrix n) : QubitMatrix k :=
  Cslib.Quantum.partialTraceRight
    (X.submatrix (subsystemSplitEquiv k hk).symm (subsystemSplitEquiv k hk).symm)

/-- Reduced operator `ρ_{k+1..n} = Tr_{1..k}(ρ)` on the last `n - k` qubits. -/
def partialTraceFirst {n : ℕ} (k : ℕ) (hk : k ≤ n) (X : QubitMatrix n) : QubitMatrix (n - k) :=
  Cslib.Quantum.partialTraceLeft
    (X.submatrix (subsystemSplitEquiv k hk).symm (subsystemSplitEquiv k hk).symm)

/-- Tensor product `A ⊗ B` of a `k`-qubit operator and an `(n - k)`-qubit operator as an
`n`-qubit operator. -/
def tensorSplit {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : QubitMatrix k) (B : QubitMatrix (n - k)) : QubitMatrix n :=
  (A ⊗ₖ B).submatrix (subsystemSplitEquiv k hk) (subsystemSplitEquiv k hk)

/-! ### Quantum Lipschitz constant and Quantum Wasserstein distance of order 1 (Section 2.3) -/

/-- Single-qubit Lipschitz oscillation `∂ᵢ H = 2 inf_{K = Kᴴ} ‖H - Iᵢ ⊗ K‖_∞`
(De Palma et al., 2021, Definition 8), where `‖·‖` is the Euclidean operator norm. -/
def qubitLipschitz {n : ℕ} (i : Fin n) (H : QubitMatrix n) : ℝ :=
  2 * sInf { r : ℝ | ∃ K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ,
    K.IsHermitian ∧ r = ‖H - tensorIdentityQubit i K‖ }

/-- **Quantum Lipschitz constant** `‖H‖_L = max_{i ∈ [n]} ∂ᵢ H` (De Palma et al., 2021).
For `n = 0` qubits, the maximum over the empty set is `0`. -/
def quantumLipschitzNorm {n : ℕ} (H : QubitMatrix n) : ℝ :=
  Finset.univ.fold max 0 fun i : Fin n ↦ qubitLipschitz i H

/-- Valid primal decompositions of a traceless Hermitian operator `X = ∑ᵢ X⁽ⁱ⁾` with each `X⁽ⁱ⁾`
Hermitian and `Trᵢ(X⁽ⁱ⁾) = 0`. -/
def IsW1Decomposition {n : ℕ} (X : QubitMatrix n) (D : Fin n → QubitMatrix n) : Prop :=
  (∀ i, (D i).IsHermitian ∧ partialTraceQubit i (D i) = 0) ∧ ∑ i, D i = X

/-- **Primal quantum Wasserstein norm of order 1** (De Palma et al., 2021, Definition 7):
`‖X‖_{W₁} = (1 / 2) inf { ∑ᵢ ‖X⁽ⁱ⁾‖₁ : X⁽ⁱ⁾ = (X⁽ⁱ⁾)ᴴ, Trᵢ(X⁽ⁱ⁾) = 0, ∑ᵢ X⁽ⁱ⁾ = X }`. -/
def quantumW1Norm {n : ℕ} (X : QubitMatrix n) : ℝ :=
  sInf { r : ℝ | ∃ D : Fin n → QubitMatrix n,
    IsW1Decomposition X D ∧ r = (1 / 2 : ℝ) * ∑ i, (D i).traceNorm }

/-- **Quantum Wasserstein distance of order 1** between two `n`-qubit states:
`W₁(ρ, σ) = ‖ρ - σ‖_{W₁}`. -/
def quantumW1Dist {n : ℕ} (ρ σ : QubitMatrix n) : ℝ :=
  quantumW1Norm (ρ - σ)

/-- **Dual formulation of the quantum `W₁` distance** (`prop:dual-form-EM`, `eqn:dual-EM`):
`sup { Re Tr[H (ρ - σ)] : H ∈ 𝒪(ℋₙ), ‖H‖_L ≤ 1 }`. -/
def quantumW1Dual {n : ℕ} (ρ σ : QubitMatrix n) : ℝ :=
  sSup { r : ℝ | ∃ H : QubitMatrix n,
    H.IsHermitian ∧ quantumLipschitzNorm H ≤ 1 ∧ r = (H * (ρ - σ)).trace.re }

/-! ### Ideal QWC cost (Section 4.1) -/

/-- **Definition 2 (Quantum Wasserstein Compilation Cost, `def:qwc`, `eq:CEM-exact`)**:
`C_{QW}(U, V) = ∫ dψ W₁(U|ψ⟩, V|ψ⟩)²` over the Fubini–Study measure on `n`-qubit pure states. -/
def qwcCost {n : ℕ} (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) : ℝ :=
  ∫ ψ : sphere (0 : QubitSpace n) 1,
    (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
      (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2 ∂fubiniStudyMeasure (QubitIndex n)

/-! ### Pauli strings, k-local observables, empirical cost, and LP (Section 4.2–4.4) -/

/-- Single-qubit Pauli alphabet `{I, X, Y, Z}`. -/
inductive PauliLetter : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- `Fintype` instance on `PauliLetter` (cardinality `4`). -/
instance : Fintype PauliLetter where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

/-- Single-qubit Pauli matrix `Y = [[0, -i], [i, 0]]` indexed by `Bool`, complementing
`Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`. -/
def pauliY : Matrix Bool Bool ℂ :=
  fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- Single-qubit Pauli matrix associated with a `PauliLetter`, reusing `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ`. -/
def pauliMatrix : PauliLetter → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

/-- `n`-qubit Pauli string operator `H_P = ⨂_{j=1}^n σ_{P_j}^{(j)}` (`eq:hamiltonian`). -/
def pauliString {n : ℕ} (P : Fin n → PauliLetter) : QubitMatrix n :=
  fun x y ↦ ∏ j : Fin n, pauliMatrix (P j) (x j) (y j)

/-- Support of a Pauli string: the set of qubits on which it acts non-trivially (`P j ≠ I`). -/
def pauliSupport {n : ℕ} (P : Fin n → PauliLetter) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ P j ≠ .I

/-- Locality (Hamming weight) of an `n`-qubit Pauli string: number of non-identity factors. -/
def pauliWeight {n : ℕ} (P : Fin n → PauliLetter) : ℕ :=
  (pauliSupport P).card

/-- Weighted Pauli Hamiltonian `H = ∑_P w_P H_P` (`eq:hamiltonian`). -/
def pauliHamiltonian {n : ℕ} (w : (Fin n → PauliLetter) → ℝ) : QubitMatrix n :=
  ∑ P : Fin n → PauliLetter, (w P : ℂ) • pauliString P

/-- An `n`-qubit Hermitian observable `H` is `k`-local (`H ∈ 𝒪ₙ^{(k)}`) if it is a real linear
combination of Pauli strings of weight at most `k`. -/
def IsKLocalObservable {n : ℕ} (k : ℕ) (H : QubitMatrix n) : Prop :=
  ∃ w : (Fin n → PauliLetter) → ℝ,
    (∀ P, pauliWeight P > k → w P = 0) ∧ H = pauliHamiltonian w

/-- **`k`-local quantum Wasserstein distance** (`eq:k-local-EM`):
`W₁^{(k)}(ρ, σ) = max { Re Tr[H (ρ - σ)] : H ∈ 𝒪ₙ^{(k)}, ‖H‖_L ≤ 1 }`.
(Note: Eq. `eq:k-local-EM` in `main.tex:420` writes strict `< 1` inside `max`; see
`Papers/arxiv_2409_05849/README.md` `## Formalization Notes` for the attainment disproof on `< 1`
and the proof that the supremum over `< 1` equals the maximum over `≤ 1`.) -/
def kLocalW1Dist {n : ℕ} (k : ℕ) (ρ σ : QubitMatrix n) : ℝ :=
  sSup { r : ℝ | ∃ H : QubitMatrix n,
    IsKLocalObservable k H ∧ quantumLipschitzNorm H ≤ 1 ∧ r = (H * (ρ - σ)).trace.re }

/-- **Empirical `k`-local QWC cost** (`eq:empirical_CEM`):
`C̃_{QW}^{(k)}(U, V, 𝒜) = (1 / |𝒜|) ∑_{ψ ∈ 𝒜} (W₁^{(k)}(U|ψ⟩, V|ψ⟩))²`. -/
def empiricalQwcCost {n : ℕ} (k : ℕ)
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1)) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
    (kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary U ψ.1))
      (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2

/-- **Empirical full QWC cost** (`prop:gradients`, Appendix B):
`C̃_{QW}(U, V, 𝒜) = (1 / |𝒜|) ∑_{ψ ∈ 𝒜} (W₁(U|ψ⟩, V|ψ⟩))²`. -/
def empiricalQwcCostFull {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1)) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
    (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
      (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2

/-- Non-identity `k`-local Pauli strings used as variables of the discriminator linear program
(Section 4.4, `main.tex:476-481`). -/
abbrev ActivePauliIndex (n k : ℕ) : Type :=
  { P : Fin n → PauliLetter // 1 ≤ pauliWeight P ∧ pauliWeight P ≤ k }

/-- Discriminator LP feasibility condition (`main.tex:479`):
`∑_{m : i ∈ ℐ_m} |w_m| ≤ 1/2` for every qubit `i ∈ Fin n`. -/
def IsLpFeasible {n k : ℕ} (w : ActivePauliIndex n k → ℝ) : Prop :=
  ∀ i : Fin n, ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, |w P| ≤ (1 / 2 : ℝ)

/-- Weighted Pauli Hamiltonian built from discriminator LP weights `w`. -/
def lpHamiltonian {n k : ℕ} (w : ActivePauliIndex n k → ℝ) : QubitMatrix n :=
  ∑ P : ActivePauliIndex n k, (w P : ℂ) • pauliString P.1

/-- Expectation-value difference vector `c_m = Re Tr(ρ H_m) - Re Tr(σ H_m)` (`main.tex:475`). -/
def pauliExpectDiff {n k : ℕ} (ρ σ : QubitMatrix n) (P : ActivePauliIndex n k) : ℝ :=
  (ρ * pauliString P.1).trace.re - (σ * pauliString P.1).trace.re

/-- Optimal value of the `k`-local discriminator linear program (`main.tex:476-481`):
`max { ∑_m w_m c_m : ∀ i, ∑_{m : i ∈ ℐ_m} |w_m| ≤ 1/2 }`. -/
def lpW1Dist {n : ℕ} (k : ℕ) (ρ σ : QubitMatrix n) : ℝ :=
  sSup { r : ℝ | ∃ w : ActivePauliIndex n k → ℝ,
    IsLpFeasible w ∧ r = ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P }

/-! ### Single-qubit rotation gates and Euler `U₃` decomposition (Section 4.3, `eq:u3-gate`) -/

/-- Single-qubit Z-rotation gate `R_Z(α) = diag(e^{-iα/2}, e^{iα/2})`. -/
def rotZ (α : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦
    if b then Complex.exp ((α / 2 : ℂ) * Complex.I)
    else Complex.exp (-(α / 2 : ℂ) * Complex.I)

/-- Single-qubit Y-rotation gate
`R_Y(β) = [[cos(β/2), -sin(β/2)], [sin(β/2), cos(β/2)]]`. -/
def rotY (β : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => (Real.cos (β / 2) : ℂ)
    | false, true => -(Real.sin (β / 2) : ℂ)
    | true, false => (Real.sin (β / 2) : ℂ)
    | true, true => (Real.cos (β / 2) : ℂ)

/-- Single-qubit `SU(2)` gate `U₃(θ, φ, λ) = R_Z(λ) R_Y(φ) R_Z(θ)` (`eq:u3-gate`). -/
def u3Gate (θ φ lam : ℝ) : Matrix Bool Bool ℂ :=
  rotZ lam * rotY φ * rotZ θ

/-! ### Semantic API lemmas for partial traces, Lipschitz constant, and `W₁` -/

/-- Entrywise formula for the single-qubit partial trace `partialTraceQubit`. -/
theorem partialTraceQubit_apply {n : ℕ} (i : Fin n) (X : QubitMatrix n)
    (y z : {j : Fin n // j ≠ i} → Bool) :
    partialTraceQubit i X y z =
      ∑ b : Bool, X ((qubitSplitEquiv i).symm (b, y)) ((qubitSplitEquiv i).symm (b, z)) := by
  simp only [partialTraceQubit, Cslib.Quantum.partialTraceLeft_apply, Matrix.submatrix_apply]

/-- Entrywise formula for `tensorIdentityQubit`. -/
theorem tensorIdentityQubit_apply {n : ℕ} (i : Fin n)
    (K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ)
    (x y : QubitIndex n) :
    tensorIdentityQubit i K x y =
      (if x i = y i then (1 : ℂ) else 0) * K (fun j ↦ x j.1) (fun j ↦ y j.1) := by
  simp only [tensorIdentityQubit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, qubitSplitEquiv, Equiv.coe_fn_mk]

/-- `partialTraceQubit i` is additive. -/
theorem partialTraceQubit_add {n : ℕ} (i : Fin n) (X Y : QubitMatrix n) :
    partialTraceQubit i (X + Y) = partialTraceQubit i X + partialTraceQubit i Y := by
  ext y z
  simp [partialTraceQubit_apply, Finset.sum_add_distrib]

/-- `partialTraceQubit i` preserves negation. -/
theorem partialTraceQubit_neg {n : ℕ} (i : Fin n) (X : QubitMatrix n) :
    partialTraceQubit i (-X) = -partialTraceQubit i X := by
  ext y z
  simp [partialTraceQubit_apply, Finset.sum_neg_distrib]

/-- `partialTraceQubit i` preserves subtraction. -/
theorem partialTraceQubit_sub {n : ℕ} (i : Fin n) (X Y : QubitMatrix n) :
    partialTraceQubit i (X - Y) = partialTraceQubit i X - partialTraceQubit i Y := by
  rw [sub_eq_add_neg, partialTraceQubit_add, partialTraceQubit_neg, sub_eq_add_neg]

/-- `partialTraceQubit i` is homogeneous under complex scalar multiplication. -/
theorem partialTraceQubit_smul {n : ℕ} (i : Fin n) (c : ℂ) (X : QubitMatrix n) :
    partialTraceQubit i (c • X) = c • partialTraceQubit i X := by
  ext y z
  simp only [partialTraceQubit_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- `partialTraceQubit i` maps `0` to `0`. -/
@[simp] theorem partialTraceQubit_zero {n : ℕ} (i : Fin n) :
    partialTraceQubit i 0 = 0 := by
  ext y z
  simp [partialTraceQubit_apply]

/-- `partialTraceQubit i` preserves the trace. -/
theorem trace_partialTraceQubit {n : ℕ} (i : Fin n) (X : QubitMatrix n) :
    (partialTraceQubit i X).trace = X.trace := by
  unfold partialTraceQubit
  rw [Cslib.Quantum.trace_partialTraceLeft]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (qubitSplitEquiv i).symm.sum_comp (fun x ↦ X x x)

/-- `partialTraceQubit i` preserves conjugate transpose. -/
theorem conjTranspose_partialTraceQubit {n : ℕ} (i : Fin n) (X : QubitMatrix n) :
    (partialTraceQubit i X)ᴴ = partialTraceQubit i Xᴴ := by
  ext y z
  simp [partialTraceQubit_apply, Matrix.conjTranspose_apply]

/-- `partialTraceQubit i` preserves Hermiticity. -/
theorem IsHermitian.partialTraceQubit {n : ℕ} {X : QubitMatrix n} (hX : X.IsHermitian)
    (i : Fin n) : (partialTraceQubit i X).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_partialTraceQubit, hX.eq]

/-- `tensorIdentityQubit i` preserves addition. -/
theorem tensorIdentityQubit_add {n : ℕ} (i : Fin n)
    (A B : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ) :
    tensorIdentityQubit i (A + B) = tensorIdentityQubit i A + tensorIdentityQubit i B := by
  ext x y
  simp [tensorIdentityQubit_apply, mul_add]

/-- `tensorIdentityQubit i` preserves subtraction. -/
theorem tensorIdentityQubit_sub {n : ℕ} (i : Fin n)
    (A B : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ) :
    tensorIdentityQubit i (A - B) = tensorIdentityQubit i A - tensorIdentityQubit i B := by
  ext x y
  simp [tensorIdentityQubit_apply, mul_sub]

/-- `tensorIdentityQubit i` preserves scalar multiplication. -/
theorem tensorIdentityQubit_smul {n : ℕ} (i : Fin n) (c : ℂ)
    (K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ) :
    tensorIdentityQubit i (c • K) = c • tensorIdentityQubit i K := by
  ext x y
  simp [tensorIdentityQubit_apply, mul_left_comm]

/-- `tensorIdentityQubit i` maps `0` to `0`. -/
@[simp] theorem tensorIdentityQubit_zero {n : ℕ} (i : Fin n) :
    tensorIdentityQubit i 0 = 0 := by
  ext x y
  simp [tensorIdentityQubit_apply]

/-- `tensorIdentityQubit i` preserves conjugate transpose. -/
theorem conjTranspose_tensorIdentityQubit {n : ℕ} (i : Fin n)
    (K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ) :
    (tensorIdentityQubit i K)ᴴ = tensorIdentityQubit i Kᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorIdentityQubit_apply, star_mul']
  by_cases h : y i = x i
  · simp only [h, ↓reduceIte, star_one, one_mul]
  · have h' : x i ≠ y i := fun hc ↦ h hc.symm
    simp only [h, h', ↓reduceIte, star_zero, zero_mul]

/-- `tensorIdentityQubit i` preserves Hermiticity. -/
theorem IsHermitian.tensorIdentityQubit {n : ℕ} {i : Fin n}
    {K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ}
    (hK : K.IsHermitian) : (tensorIdentityQubit i K).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_tensorIdentityQubit, hK.eq]

/-- Adjointness of `tensorIdentityQubit i` and `partialTraceQubit i` under the trace pairing:
`Tr((Iᵢ ⊗ K) X) = Tr(K · Trᵢ(X))`. -/
theorem trace_tensorIdentityQubit_mul {n : ℕ} (i : Fin n)
    (K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ)
    (X : QubitMatrix n) :
    (tensorIdentityQubit i K * X).trace = (K * partialTraceQubit i X).trace := by
  have h1 : (tensorIdentityQubit i K * X).trace =
      ∑ x : QubitIndex n, ∑ y : QubitIndex n, tensorIdentityQubit i K x y * X y x := rfl
  rw [h1, ← (qubitSplitEquiv i).symm.sum_comp]
  simp_rw [← (qubitSplitEquiv i).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (b b' : Bool) (u v : {j : Fin n // j ≠ i} → Bool),
      tensorIdentityQubit i K ((qubitSplitEquiv i).symm (b, u))
        ((qubitSplitEquiv i).symm (b', v)) =
        (if b = b' then (1 : ℂ) else 0) * K u v := by
    intro b b' u v
    simp [tensorIdentityQubit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  simp_rw [hterm, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceQubit_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  calc ∑ b : Bool, ∑ b' : Bool, ∑ v,
        (if b = b' then K u v *
          X ((qubitSplitEquiv i).symm (b', v)) ((qubitSplitEquiv i).symm (b, u)) else 0)
      = ∑ b : Bool, ∑ v, K u v *
          X ((qubitSplitEquiv i).symm (b, v)) ((qubitSplitEquiv i).symm (b, u)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'
          simp [Ne.symm hb']
        · simp
    _ = ∑ v, ∑ b : Bool, K u v *
          X ((qubitSplitEquiv i).symm (b, v)) ((qubitSplitEquiv i).symm (b, u)) :=
        Finset.sum_comm

/-- `Trᵢ(Iᵢ ⊗ K) = 2 • K`. -/
theorem partialTraceQubit_tensorIdentityQubit {n : ℕ} (i : Fin n)
    (K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ) :
    partialTraceQubit i (tensorIdentityQubit i K) = (2 : ℂ) • K := by
  ext u v
  simp only [partialTraceQubit_apply, tensorIdentityQubit, Matrix.submatrix_apply,
    Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
    Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `qubitLipschitz i H` is always nonnegative. -/
theorem qubitLipschitz_nonneg {n : ℕ} (i : Fin n) (H : QubitMatrix n) :
    0 ≤ qubitLipschitz i H := by
  unfold qubitLipschitz
  refine mul_nonneg (by norm_num) (Real.sInf_nonneg ?_)
  rintro r ⟨K, -, rfl⟩
  exact norm_nonneg _

/-- Upper bound for `qubitLipschitz i H` from any Hermitian `K` on the complementary qubits. -/
theorem qubitLipschitz_le {n : ℕ} (i : Fin n) (H : QubitMatrix n)
    {K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ}
    (hK : K.IsHermitian) :
    qubitLipschitz i H ≤ 2 * ‖H - tensorIdentityQubit i K‖ := by
  unfold qubitLipschitz
  refine mul_le_mul_of_nonneg_left (csInf_le ?_ ⟨K, hK, rfl⟩) (by norm_num)
  refine ⟨0, ?_⟩
  rintro r ⟨K', -, rfl⟩
  exact norm_nonneg _

/-- Lower bound for `qubitLipschitz i H` from a uniform lower bound over all Hermitian `K`. -/
theorem le_qubitLipschitz {n : ℕ} (i : Fin n) (H : QubitMatrix n) {c : ℝ}
    (hc : ∀ K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ,
      K.IsHermitian → c ≤ 2 * ‖H - tensorIdentityQubit i K‖) :
    c ≤ qubitLipschitz i H := by
  unfold qubitLipschitz
  have hne : { r : ℝ | ∃ K : Matrix ({j : Fin n // j ≠ i} → Bool)
      ({j : Fin n // j ≠ i} → Bool) ℂ,
      K.IsHermitian ∧ r = ‖H - tensorIdentityQubit i K‖ }.Nonempty :=
    ⟨‖H - tensorIdentityQubit i 0‖, 0, Matrix.isHermitian_zero, rfl⟩
  have hle : c / 2 ≤ sInf { r : ℝ | ∃ K : Matrix ({j : Fin n // j ≠ i} → Bool)
      ({j : Fin n // j ≠ i} → Bool) ℂ,
      K.IsHermitian ∧ r = ‖H - tensorIdentityQubit i K‖ } := by
    refine le_csInf hne ?_
    rintro r ⟨K, hK, rfl⟩
    have := hc K hK
    linarith
  linarith

/-- `quantumLipschitzNorm H` is always nonnegative. -/
theorem quantumLipschitzNorm_nonneg {n : ℕ} (H : QubitMatrix n) :
    0 ≤ quantumLipschitzNorm H := by
  unfold quantumLipschitzNorm
  exact ((Finset.fold_max_le (quantumLipschitzNorm H)).mp le_rfl).1

/-- Each single-qubit oscillation `qubitLipschitz i H` is at most `quantumLipschitzNorm H`. -/
theorem qubitLipschitz_le_quantumLipschitzNorm {n : ℕ} (i : Fin n) (H : QubitMatrix n) :
    qubitLipschitz i H ≤ quantumLipschitzNorm H := by
  unfold quantumLipschitzNorm
  exact ((Finset.fold_max_le (quantumLipschitzNorm H)).mp le_rfl).2 i (Finset.mem_univ i)

/-- Characterization of `quantumLipschitzNorm H ≤ c` for `0 ≤ c`. -/
theorem quantumLipschitzNorm_le_iff {n : ℕ} (H : QubitMatrix n) {c : ℝ} (hc : 0 ≤ c) :
    quantumLipschitzNorm H ≤ c ↔ ∀ i : Fin n, qubitLipschitz i H ≤ c := by
  unfold quantumLipschitzNorm
  rw [Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hc, fun i _ ↦ h i⟩⟩

/-- Upper bound on `quantumW1Norm X` from any valid decomposition `D`. -/
theorem quantumW1Norm_le_of_decomp {n : ℕ} {X : QubitMatrix n} {D : Fin n → QubitMatrix n}
    (hD : IsW1Decomposition X D) :
    quantumW1Norm X ≤ (1 / 2 : ℝ) * ∑ i, (D i).traceNorm := by
  unfold quantumW1Norm
  refine csInf_le ?_ ⟨D, hD, rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨D', -, rfl⟩
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Matrix.traceNorm_nonneg (D' i))

/-- Lower bound on `quantumW1Norm X` when the decomposition set is nonempty. -/
theorem le_quantumW1Norm {n : ℕ} {X : QubitMatrix n} {c : ℝ}
    (hne : ∃ D : Fin n → QubitMatrix n, IsW1Decomposition X D)
    (hc : ∀ D : Fin n → QubitMatrix n, IsW1Decomposition X D →
      c ≤ (1 / 2 : ℝ) * ∑ i, (D i).traceNorm) :
    c ≤ quantumW1Norm X := by
  unfold quantumW1Norm
  obtain ⟨D₀, hD₀⟩ := hne
  refine le_csInf ⟨(1 / 2 : ℝ) * ∑ i, (D₀ i).traceNorm, D₀, hD₀, rfl⟩ ?_
  rintro r ⟨D, hD, rfl⟩
  exact hc D hD

/-- `quantumW1Norm X` is always nonnegative. -/
theorem quantumW1Norm_nonneg {n : ℕ} (X : QubitMatrix n) : 0 ≤ quantumW1Norm X := by
  unfold quantumW1Norm
  refine Real.sInf_nonneg ?_
  rintro r ⟨D, -, rfl⟩
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Matrix.traceNorm_nonneg (D i))

/-- `quantumW1Dist ρ σ` is always nonnegative. -/
theorem quantumW1Dist_nonneg {n : ℕ} (ρ σ : QubitMatrix n) : 0 ≤ quantumW1Dist ρ σ :=
  quantumW1Norm_nonneg (ρ - σ)

/-- Characterization of `IsW1Decomposition`. -/
theorem isW1Decomposition_iff {n : ℕ} {X : QubitMatrix n} {D : Fin n → QubitMatrix n} :
    IsW1Decomposition X D ↔
      (∀ i, (D i).IsHermitian ∧ partialTraceQubit i (D i) = 0) ∧ ∑ i, D i = X := by
  unfold IsW1Decomposition; rfl

/-- `quantumW1Dist ρ σ` equals `quantumW1Norm (ρ - σ)`. -/
theorem quantumW1Dist_eq_norm_sub {n : ℕ} (ρ σ : QubitMatrix n) :
    quantumW1Dist ρ σ = quantumW1Norm (ρ - σ) := by
  unfold quantumW1Dist; rfl

/-- Characterization of `quantumW1Dual` as a supremum. -/
theorem quantumW1Dual_eq_sSup {n : ℕ} (ρ σ : QubitMatrix n) :
    quantumW1Dual ρ σ = sSup { r : ℝ | ∃ H : QubitMatrix n,
      H.IsHermitian ∧ quantumLipschitzNorm H ≤ 1 ∧ r = (H * (ρ - σ)).trace.re } := by
  unfold quantumW1Dual; rfl

/-- Characterization of `quantumFidelity` in terms of `Cslib.Quantum.rootFidelity`. -/
theorem quantumFidelity_eq_rootFidelity_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    quantumFidelity ρ σ = (Cslib.Quantum.rootFidelity ρ σ) ^ 2 := by
  unfold quantumFidelity; rfl

/-- Characterization of `pureFidelity` as squared inner product norm. -/
theorem pureFidelity_eq_norm_inner_sq {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureFidelity ψ φ = ‖@inner ℂ _ _ ψ φ‖ ^ 2 := by
  unfold pureFidelity; rfl

/-- Characterization of `averageFidelity` as a Fubini–Study integral. -/
theorem averageFidelity_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) :
    averageFidelity U V = ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
      pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1) ∂fubiniStudyMeasure ι := by
  unfold averageFidelity; rfl

/-- Characterization of `setAverageFidelity`. -/
theorem setAverageFidelity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (A : Finset (sphere (0 : EuclideanSpace ℂ ι) 1)) :
    setAverageFidelity U V A =
      (A.card : ℝ)⁻¹ * ∑ ψ ∈ A, pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1) := by
  unfold setAverageFidelity; rfl

/-- Characterization of `hstCost`. -/
theorem hstCost_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : Matrix.unitaryGroup ι ℂ) :
    hstCost U V =
      1 - ‖((V : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)).trace‖ ^ 2 / ((Fintype.card ι : ℝ) ^ 2) := by
  unfold hstCost; rfl

/-- Characterization of `letCost`. -/
theorem letCost_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (A : Finset (sphere (0 : EuclideanSpace ℂ ι) 1)) :
    letCost U V A = 1 - setAverageFidelity U V A := by
  unfold letCost; rfl

/-- Characterization of `fubiniStudyMeasure` as pushforward of `uniformSphereMeasure`. -/
theorem fubiniStudyMeasure_eq_map (ι : Type*) [Fintype ι] :
    fubiniStudyMeasure ι =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).map
        (complexRealSphereSymm ι) := by
  unfold fubiniStudyMeasure; rfl

/-- Characterization of `qwcCost` as a Fubini–Study integral. -/
theorem qwcCost_eq_integral {n : ℕ} (U V : Matrix.unitaryGroup (QubitIndex n) ℂ) :
    qwcCost U V = ∫ ψ : sphere (0 : QubitSpace n) 1,
      (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2 ∂fubiniStudyMeasure (QubitIndex n) := by
  unfold qwcCost; rfl

/-- Characterization of `partialTraceLast` via `Cslib.Quantum.partialTraceRight`. -/
theorem partialTraceLast_eq {n : ℕ} (k : ℕ) (hk : k ≤ n) (X : QubitMatrix n) :
    partialTraceLast k hk X =
      Cslib.Quantum.partialTraceRight
        (X.submatrix (subsystemSplitEquiv k hk).symm (subsystemSplitEquiv k hk).symm) := by
  unfold partialTraceLast; rfl

/-- Characterization of `partialTraceFirst` via `Cslib.Quantum.partialTraceLeft`. -/
theorem partialTraceFirst_eq {n : ℕ} (k : ℕ) (hk : k ≤ n) (X : QubitMatrix n) :
    partialTraceFirst k hk X =
      Cslib.Quantum.partialTraceLeft
        (X.submatrix (subsystemSplitEquiv k hk).symm (subsystemSplitEquiv k hk).symm) := by
  unfold partialTraceFirst; rfl

/-- Characterization of `tensorSplit` via Kronecker product. -/
theorem tensorSplit_eq {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : QubitMatrix k) (B : QubitMatrix (n - k)) :
    tensorSplit k hk A B =
      (A ⊗ₖ B).submatrix (subsystemSplitEquiv k hk) (subsystemSplitEquiv k hk) := by
  unfold tensorSplit; rfl

/-- Entrywise formula for `pauliY`. -/
theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  unfold pauliY; rfl

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [pauliY, Matrix.conjTranspose_apply]

/-- `pauliY` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [pauliY, Matrix.mul_apply]

/-- Evaluation of `pauliMatrix` on `PauliLetter.I`. -/
theorem pauliMatrix_I : pauliMatrix .I = 1 := by unfold pauliMatrix; rfl
/-- Evaluation of `pauliMatrix` on `PauliLetter.X`. -/
theorem pauliMatrix_X : pauliMatrix .X = Cslib.Quantum.pauliX := by unfold pauliMatrix; rfl
/-- Evaluation of `pauliMatrix` on `PauliLetter.Y`. -/
theorem pauliMatrix_Y : pauliMatrix .Y = pauliY := by unfold pauliMatrix; rfl
/-- Evaluation of `pauliMatrix` on `PauliLetter.Z`. -/
theorem pauliMatrix_Z : pauliMatrix .Z = Cslib.Quantum.pauliZ := by unfold pauliMatrix; rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (p : PauliLetter) : (pauliMatrix p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to `1`. -/
theorem pauliMatrix_mul_self (p : PauliLetter) : pauliMatrix p * pauliMatrix p = 1 := by
  cases p
  · exact Matrix.one_mul 1
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Trace orthogonality of single-qubit Pauli matrices: `Tr(σ_p σ_q) = 2 δ_{p, q}`. -/
theorem trace_pauliMatrix_mul (p q : PauliLetter) :
    (pauliMatrix p * pauliMatrix q).trace = if p = q then (2 : ℂ) else 0 := by
  cases p <;> cases q <;>
    simp [pauliMatrix, pauliY, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] <;>
    ring

/-- Entrywise formula for `pauliString`. -/
theorem pauliString_apply {n : ℕ} (P : Fin n → PauliLetter) (x y : QubitIndex n) :
    pauliString P x y = ∏ j : Fin n, pauliMatrix (P j) (x j) (y j) := by
  unfold pauliString; rfl

/-- Membership in `pauliSupport P`. -/
theorem mem_pauliSupport {n : ℕ} {P : Fin n → PauliLetter} {j : Fin n} :
    j ∈ pauliSupport P ↔ P j ≠ .I := by
  simp [pauliSupport]

/-- `pauliWeight P` is the cardinality of `pauliSupport P`. -/
theorem pauliWeight_eq_card {n : ℕ} (P : Fin n → PauliLetter) :
    pauliWeight P = (pauliSupport P).card := by
  unfold pauliWeight; rfl

/-- Expansion of `pauliHamiltonian`. -/
theorem pauliHamiltonian_eq {n : ℕ} (w : (Fin n → PauliLetter) → ℝ) :
    pauliHamiltonian w = ∑ P : Fin n → PauliLetter, (w P : ℂ) • pauliString P := by
  unfold pauliHamiltonian; rfl

/-- Characterization of `IsKLocalObservable`. -/
theorem isKLocalObservable_iff {n : ℕ} {k : ℕ} {H : QubitMatrix n} :
    IsKLocalObservable k H ↔
      ∃ w : (Fin n → PauliLetter) → ℝ,
        (∀ P, pauliWeight P > k → w P = 0) ∧ H = pauliHamiltonian w := by
  unfold IsKLocalObservable; rfl

/-- Characterization of `kLocalW1Dist` as a supremum. -/
theorem kLocalW1Dist_eq_sSup {n : ℕ} (k : ℕ) (ρ σ : QubitMatrix n) :
    kLocalW1Dist k ρ σ = sSup { r : ℝ | ∃ H : QubitMatrix n,
      IsKLocalObservable k H ∧ quantumLipschitzNorm H ≤ 1 ∧ r = (H * (ρ - σ)).trace.re } := by
  unfold kLocalW1Dist; rfl

/-- Characterization of `empiricalQwcCost`. -/
theorem empiricalQwcCost_eq {n : ℕ} (k : ℕ)
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1)) :
    empiricalQwcCost k U V A =
      (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        (kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary U ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2 := by
  unfold empiricalQwcCost; rfl

/-- Characterization of `empiricalQwcCostFull`. -/
theorem empiricalQwcCostFull_eq {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1)) :
    empiricalQwcCostFull U V A =
      (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2 := by
  unfold empiricalQwcCostFull; rfl

/-- Characterization of `IsLpFeasible`. -/
theorem isLpFeasible_iff {n k : ℕ} {w : ActivePauliIndex n k → ℝ} :
    IsLpFeasible w ↔
      ∀ i : Fin n, ∑ P : ActivePauliIndex n k with i ∈ pauliSupport P.1, |w P| ≤ (1 / 2 : ℝ) := by
  unfold IsLpFeasible; rfl

/-- Expansion of `lpHamiltonian`. -/
theorem lpHamiltonian_eq {n k : ℕ} (w : ActivePauliIndex n k → ℝ) :
    lpHamiltonian w = ∑ P : ActivePauliIndex n k, (w P : ℂ) • pauliString P.1 := by
  unfold lpHamiltonian; rfl

/-- Expansion of `pauliExpectDiff`. -/
theorem pauliExpectDiff_eq {n k : ℕ} (ρ σ : QubitMatrix n) (P : ActivePauliIndex n k) :
    pauliExpectDiff ρ σ P = (ρ * pauliString P.1).trace.re - (σ * pauliString P.1).trace.re := by
  unfold pauliExpectDiff; rfl

/-- Characterization of `lpW1Dist` as a supremum. -/
theorem lpW1Dist_eq_sSup {n : ℕ} (k : ℕ) (ρ σ : QubitMatrix n) :
    lpW1Dist k ρ σ = sSup { r : ℝ | ∃ w : ActivePauliIndex n k → ℝ,
      IsLpFeasible w ∧ r = ∑ P : ActivePauliIndex n k, w P * pauliExpectDiff ρ σ P } := by
  unfold lpW1Dist; rfl

/-- Entrywise formula for `rotZ`. -/
theorem rotZ_apply (α : ℝ) (b c : Bool) :
    rotZ α b c = if b = c then
      (if b then Complex.exp ((α / 2 : ℂ) * Complex.I)
       else Complex.exp (-(α / 2 : ℂ) * Complex.I)) else 0 := by
  simp [rotZ, Matrix.diagonal_apply]

/-- Entrywise formula for `rotY`. -/
theorem rotY_apply (β : ℝ) (b c : Bool) :
    rotY β b c = match b, c with
      | false, false => (Real.cos (β / 2) : ℂ)
      | false, true => -(Real.sin (β / 2) : ℂ)
      | true, false => (Real.sin (β / 2) : ℂ)
      | true, true => (Real.cos (β / 2) : ℂ) := by
  unfold rotY; rfl

/-- Formula for `u3Gate` as a product of `rotZ` and `rotY`. -/
theorem u3Gate_eq (θ φ lam : ℝ) : u3Gate θ φ lam = rotZ lam * rotY φ * rotZ θ := by
  unfold u3Gate; rfl

/-- Cardinality of the `n`-qubit computational basis index type: `|QubitIndex n| = 2^n`. -/
theorem card_qubitIndex (n : ℕ) : Fintype.card (QubitIndex n) = 2 ^ n := by
  simp [QubitIndex]

/-- Underlying coordinate vector of `applyUnitary U ψ`. -/
theorem applyUnitary_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (applyUnitary U ψ).ofLp = (U : Matrix ι ι ℂ) *ᵥ ψ.ofLp := rfl

/-- Evaluation of `(qubitSplitEquiv i).symm (b, u)` at coordinate `j`. -/
theorem qubitSplitEquiv_symm_apply {n : ℕ} (i : Fin n) (b : Bool)
    (u : {j : Fin n // j ≠ i} → Bool) (j : Fin n) :
    (qubitSplitEquiv i).symm (b, u) j = if h : j = i then b else u ⟨j, h⟩ := rfl

/-- Evaluation of `(qubitSplitEquiv i).symm (b, u)` at the distinguished qubit `i`. -/
theorem qubitSplitEquiv_symm_self {n : ℕ} (i : Fin n) (b : Bool)
    (u : {j : Fin n // j ≠ i} → Bool) :
    (qubitSplitEquiv i).symm (b, u) i = b := by
  simp [qubitSplitEquiv_symm_apply]

/-- Evaluation of `(qubitSplitEquiv i).symm (b, u)` at a qubit `j ≠ i`. -/
theorem qubitSplitEquiv_symm_ne {n : ℕ} (i : Fin n) (b : Bool)
    (u : {j : Fin n // j ≠ i} → Bool) {j : Fin n} (hj : j ≠ i) :
    (qubitSplitEquiv i).symm (b, u) j = u ⟨j, hj⟩ := by
  simp [qubitSplitEquiv_symm_apply, hj]

/-- First-subsystem projection of `subsystemSplitEquiv k hk`. -/
theorem subsystemSplitEquiv_fst {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : QubitIndex n) (j : Fin k) :
    (subsystemSplitEquiv k hk x).1 j = x ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl

/-- Second-subsystem projection of `subsystemSplitEquiv k hk`. -/
theorem subsystemSplitEquiv_snd {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : QubitIndex n)
    (j : Fin (n - k)) :
    (subsystemSplitEquiv k hk x).2 j = x ⟨k + j.1, by omega⟩ := rfl

/-- Evaluation of `(subsystemSplitEquiv k hk).symm (a, b)` at coordinate `j`. -/
theorem subsystemSplitEquiv_symm_apply {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (a : QubitIndex k) (b : QubitIndex (n - k)) (j : Fin n) :
    (subsystemSplitEquiv k hk).symm (a, b) j =
      if h : j.1 < k then a ⟨j.1, h⟩ else b ⟨j.1 - k, by omega⟩ := rfl

end Papers.arxiv_2409_05849
