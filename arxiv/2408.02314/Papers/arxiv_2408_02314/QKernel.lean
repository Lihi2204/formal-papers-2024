module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid El Maouaki, Nouhaila Innan, Alberto
   Marchisio, Taoufik Said, Mohamed Bennai, Muhammad Shafique, "Quantum Clustering for
   Cybersecurity", arXiv:2408.02314, https://arxiv.org/abs/2408.02314, DOI:
   https://doi.org/10.1109/QCE60285.2024.10243. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02314.ClassicalClustering
public import Papers.arxiv_2408_02314.QCSWAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QkernelK-Means, Mercer Positivity, and QCSWAP Equivalence (`arXiv:2408.02314`, §II-C-2)

Formalizes the **QkernelK-means** quantum kernel method from Section II-C-2 (`main.tex:154–161`)
and its `N`-qubit (`2`-qubit for `N = 2`) circuit realization (`main.tex:171`) of El Maouaki et al.,
*"Quantum Clustering for Cybersecurity"* (`arXiv:2408.02314`), together with the exact mathematical
equivalence between QCSWAPK-means and QkernelK-means and the first-qubit vs. ground-state
measurement analysis for `main.tex:171`.

## Main definitions

* `Papers.arxiv_2408_02314.quantumKernelState`, `quantumKernel`, `quantumKernelMatrix`,
  `quantumKernelDist`: unitary feature-map quantum kernel
  `K(x, c) = |⟨ψ(c) | ψ(x)⟩|^2 = |⟨0 | U†(c) U(x) | 0⟩|^2`, its Gram matrix, and its induced
  Hilbert–Schmidt distance (`main.tex:158`).
* `Papers.arxiv_2408_02314.qkernelAngleCircuit`: `N`-qubit angle-encoding QkernelK-means circuit
  `U(x)` followed by `U(-c)` (`2` qubits for `N = 2`, `main.tex:171`).
* `Papers.arxiv_2408_02314.firstQubitZeroEvent`: marginal measurement event `{y | y 0 = false}`.
* `Papers.arxiv_2408_02314.argmaxFin`, `qcswapAssign`, `qkernelAssign`, `qcswapStep`,
  `qkernelStep`: deterministic maximum-similarity cluster assignment and iterative quantum K-means
  updates (`main.tex:107, 152, 160`).

## Main results

* `quantumKernel_eq_inner_adjoint`, `quantumKernel_eq_measureProb`: exact agreement of the quantum
  kernel with `|⟨0 | U†(c) U(x) | 0⟩|^2` and ground-state probability (`main.tex:158–160`).
* `quantumKernel_symm`, `quantumKernel_nonneg`, `quantumKernel_le_one`, `quantumKernel_self`,
  `quantumKernelMatrix_posSemidef`, `quantumKernelDist_triangle`: symmetry, `[0, 1]` bounds,
  Mercer positive semidefiniteness of the kernel matrix, and triangle inequality of the induced
  distance.
* `qkernelAngleCircuit_groundProb_eq`: exact ground-state probability `∏_i cos(x_i - c_i)^2` on
  `N` qubits (`2` qubits for `N = 2`).
* `qkernelAngleCircuit_firstQubitZeroProb_eq`, `qkernelAngle_twoQubit_firstQubit_ne_kernel`:
  proves that measuring only the first qubit (`main.tex:171`) yields marginal probability
  `cos(x_0 - c_0)^2` (ignoring features `i ≥ 1`), with an explicit 2-qubit counterexample where
  first-qubit probability is `1` while the full quantum kernel `K(x, c)` is `0`.
* `cswapProb_eq_quantumKernel`, `qcswapCircuit_prob_eq_quantumKernel`,
  `qcswapAssign_eq_qkernelAssign`, `qcswapIter_eq_qkernelIter`: exact affine identity
  `P_CSWAP(|0⟩) = (1 + K(x, c)) / 2` and exact equality of QCSWAPK-means and QkernelK-means cluster
  assignments and iterates at every step `t : ℕ`, with `N + 1` fewer qubits (`2` vs. `5`).
* `nonvacuity_quantumClustering_twoFeature`: unconditional non-degenerate witness on 4 distinct
  2-feature points in `[0, π / 2]^2` exercising all main classical and quantum clustering results.
-/

public section

namespace Papers.arxiv_2408_02314

open Cslib.Quantum Finset Matrix
open scoped RealInnerProductSpace

/-! ### Pure-State Hilbert–Schmidt Helpers -/

section PureStateHelpers

variable {ι : Type*} [Fintype ι]

/-- Trace inner product of pure-state density matrices equals squared state overlap:
`Tr(|ψ⟩⟨ψ| · |φ⟩⟨φ|) = |⟨ψ | φ⟩|^2`. -/
theorem trace_pureState_mul_pureState (ψ φ : EuclideanSpace ℂ ι) :
    (pureState ψ * pureState φ).trace = (‖inner ℂ ψ φ‖ ^ 2 : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  have hfact :
      (∑ i : ι, ∑ j : ι, ψ.ofLp i * star (ψ.ofLp j) * (φ.ofLp j * star (φ.ofLp i))) =
        (∑ j : ι, φ.ofLp j * star (ψ.ofLp j)) * (∑ i : ι, ψ.ofLp i * star (φ.ofLp i)) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfact]
  have h1 : (∑ j : ι, φ.ofLp j * star (ψ.ofLp j)) = inner ℂ ψ φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rfl
  have h2 : (∑ i : ι, ψ.ofLp i * star (φ.ofLp i)) = star (inner ℂ ψ φ) := by
    rw [Complex.star_def, inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rfl
  rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private noncomputable def pureStateVec (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p ↦ pureState ψ p.1 p.2

private theorem norm_pureStateVec_sub_sq {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ‖pureStateVec ψ - pureStateVec φ‖ ^ 2 = 2 * (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have hnorm_sq : ∀ ξ : EuclideanSpace ℂ ι, ‖ξ‖ = 1 → ‖pureStateVec ξ‖ ^ 2 = 1 := fun ξ hξ ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hpt : ∀ a b : ι, ‖(pureStateVec ξ).ofLp (a, b)‖ ^ 2 = ‖ξ.ofLp a‖ ^ 2 * ‖ξ.ofLp b‖ ^ 2 :=
      fun a b ↦ by
        simp [pureStateVec, pureState_apply, mul_pow]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hξ]
    norm_num
  have hinner : inner ℂ (pureStateVec ψ) (pureStateVec φ) = (‖inner ℂ ψ φ‖ ^ 2 : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    have htr := trace_pureState_mul_pureState ψ φ
    rw [Matrix.trace] at htr
    simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply] at htr
    have heq :
        (∑ a : ι, ∑ b : ι, (pureStateVec φ).ofLp (a, b) * star ((pureStateVec ψ).ofLp (a, b))) =
          ∑ a : ι, ∑ b : ι, ψ.ofLp a * star (ψ.ofLp b) * (φ.ofLp b * star (φ.ofLp a)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [pureStateVec, pureState_apply, star_mul', star_star]
      ring
    rw [← htr]
    simpa only [Pi.star_apply] using heq
  rw [norm_sub_sq (𝕜 := ℂ), hnorm_sq ψ hψ, hnorm_sq φ hφ, hinner]
  simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

end PureStateHelpers

/-! ### General Unitary Quantum Kernel and Mercer Positivity -/

section QuantumKernel

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary-encoded quantum feature state `|ψ(x)⟩ = U(x)|b₀⟩` (Section II-C-2, `main.tex:156`). -/
noncomputable def quantumKernelState (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x : X) :
    EuclideanSpace ℂ ι :=
  unitaryEquiv (U x) (ket b₀)

/-- Every unitary-encoded quantum feature state is a unit vector. -/
theorem norm_quantumKernelState (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x : X) :
    ‖quantumKernelState U b₀ x‖ = 1 := by
  rw [quantumKernelState, (unitaryEquiv (U x)).norm_map, norm_ket]

/-- Quantum kernel similarity `K(x, c) = |⟨ψ(c) | ψ(x)⟩|^2` (Section II-C-2, `main.tex:158`). -/
noncomputable def quantumKernel (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) : ℝ :=
  ‖inner ℂ (quantumKernelState U b₀ c) (quantumKernelState U b₀ x)‖ ^ 2

/-- Adjoint-unitary identity (`main.tex:158`):
`K(x, c) = |⟨b₀ | U†(c) U(x) | b₀⟩|^2`. -/
theorem quantumKernel_eq_inner_adjoint (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    quantumKernel U b₀ x c =
      ‖inner ℂ (ket b₀) (unitaryEquiv (star (U c) * U x) (ket b₀))‖ ^ 2 := by
  rw [quantumKernel, quantumKernelState, quantumKernelState]
  have hiso := (unitaryEquiv (star (U c))).inner_map_map
    (unitaryEquiv (U c) (ket b₀)) (unitaryEquiv (U x) (ket b₀))
  rw [← hiso, ← unitaryEquiv_mul, ← unitaryEquiv_mul, Unitary.star_mul_self (U c), unitaryEquiv_one]

/-- Ground-state measurement probability identity (`main.tex:158–160`):
`K(x, c)` equals the probability of measuring `U†(c) U(x) |b₀⟩` in the ground state `|b₀⟩`. -/
theorem quantumKernel_eq_measureProb (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    quantumKernel U b₀ x c =
      measureProb (unitaryEquiv (star (U c) * U x) (ket b₀)) {b₀} := by
  rw [quantumKernel_eq_inner_adjoint, measureProb, Finset.sum_singleton]
  congr 1
  have hinner :
      inner ℂ (ket b₀) (unitaryEquiv (star (U c) * U x) (ket b₀)) =
        (unitaryEquiv (star (U c) * U x) (ket b₀)).ofLp b₀ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, ket_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hinner]

/-- Symmetry of the quantum kernel: `K(x, c) = K(c, x)`. -/
theorem quantumKernel_symm (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    quantumKernel U b₀ x c = quantumKernel U b₀ c x := by
  rw [quantumKernel, quantumKernel, ← inner_conj_symm, RCLike.norm_conj]

/-- Nonnegativity of the quantum kernel: `0 ≤ K(x, c)`. -/
theorem quantumKernel_nonneg (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    0 ≤ quantumKernel U b₀ x c :=
  sq_nonneg _

/-- Upper bound of the quantum kernel: `K(x, c) ≤ 1`. -/
theorem quantumKernel_le_one (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    quantumKernel U b₀ x c ≤ 1 := by
  rw [quantumKernel]
  have hcs : ‖inner ℂ (quantumKernelState U b₀ c) (quantumKernelState U b₀ x)‖ ≤ 1 := by
    calc
      ‖inner ℂ (quantumKernelState U b₀ c) (quantumKernelState U b₀ x)‖
          ≤ ‖quantumKernelState U b₀ c‖ * ‖quantumKernelState U b₀ x‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_quantumKernelState, norm_quantumKernelState, mul_one]
  nlinarith [norm_nonneg (inner ℂ (quantumKernelState U b₀ c) (quantumKernelState U b₀ x))]

/-- Self-similarity of the quantum kernel: `K(x, x) = 1`. -/
@[simp] theorem quantumKernel_self (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x : X) :
    quantumKernel U b₀ x x = 1 := by
  rw [quantumKernel, inner_self_eq_norm_sq_to_K, norm_quantumKernelState]
  norm_num

/-- Quantum kernel Gram matrix `G_{ij} = K(x_i, x_j)` for a finite sample `pts : Fin M → X`. -/
noncomputable def quantumKernelMatrix {M : ℕ} (U : X → unitaryGroup ι ℂ) (b₀ : ι)
    (pts : Fin M → X) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ quantumKernel U b₀ (pts i) (pts j)

/-- **Mercer positive semidefiniteness**: for any unitary feature map `U` and finite sample `pts`,
the quantum kernel matrix `G_{ij} = K(x_i, x_j)` is positive semidefinite. -/
theorem quantumKernelMatrix_posSemidef {M : ℕ} (U : X → unitaryGroup ι ℂ) (b₀ : ι)
    (pts : Fin M → X) : (quantumKernelMatrix U b₀ pts).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp [quantumKernelMatrix, quantumKernel_symm]
  · simp only [star_trivial]
    let ρ : Fin M → Matrix ι ι ℂ := fun i ↦ pureState (quantumKernelState U b₀ (pts i))
    let A : Matrix ι ι ℂ := ∑ i : Fin M, (v i : ℂ) • ρ i
    have hρH : ∀ i : Fin M, (ρ i)ᴴ = ρ i := fun i ↦ by
      ext a b
      simp only [ρ, conjTranspose_apply, pureState_apply, star_mul', star_star, mul_comm]
    have hAH : Aᴴ = A := by
      simp only [A, conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hρH]
    have htr_nonneg : 0 ≤ (Aᴴ * A).trace.re := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
      have hmul : (star (A b a) * A b a).re = ‖A b a‖ ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [hmul]
      exact sq_nonneg _
    have htr_eq : (Aᴴ * A).trace.re = v ⬝ᵥ (quantumKernelMatrix U b₀ pts *ᵥ v) := by
      rw [hAH]
      have hAA : A * A = ∑ i : Fin M, ∑ j : Fin M, ((v i * v j : ℝ) : ℂ) • (ρ i * ρ j) := by
        dsimp only [A]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
        rw [mul_comm (v j : ℂ)]
      rw [hAA, Matrix.trace_sum]
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, quantumKernelMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [trace_pureState_mul_pureState, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      change v i * v j * quantumKernel U b₀ (pts j) (pts i) =
        v i * (quantumKernel U b₀ (pts i) (pts j) * v j)
      rw [quantumKernel_symm]
      ring
    linarith

/-- Quantum kernel distance `d_K(x, c) = √(1 - K(x, c))` induced by the Hilbert–Schmidt norm on
pure-state density matrices. -/
noncomputable def quantumKernelDist (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) : ℝ :=
  Real.sqrt (1 - quantumKernel U b₀ x c)

/-- Nonnegativity of `quantumKernelDist`. -/
theorem quantumKernelDist_nonneg (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    0 ≤ quantumKernelDist U b₀ x c :=
  Real.sqrt_nonneg _

/-- Self-distance vanishes: `d_K(x, x) = 0`. -/
@[simp] theorem quantumKernelDist_self (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x : X) :
    quantumKernelDist U b₀ x x = 0 := by
  simp [quantumKernelDist]

/-- Symmetry of `quantumKernelDist`. -/
theorem quantumKernelDist_symm (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    quantumKernelDist U b₀ x c = quantumKernelDist U b₀ c x := by
  rw [quantumKernelDist, quantumKernelDist, quantumKernel_symm]

/-- Triangle inequality for the quantum kernel distance `d_K(x, z) ≤ d_K(x, y) + d_K(y, z)`. -/
theorem quantumKernelDist_triangle (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x y z : X) :
    quantumKernelDist U b₀ x z ≤ quantumKernelDist U b₀ x y + quantumKernelDist U b₀ y z := by
  have hrel : ∀ u v : X,
      Real.sqrt 2 * quantumKernelDist U b₀ u v =
        ‖pureStateVec (quantumKernelState U b₀ u) - pureStateVec (quantumKernelState U b₀ v)‖ :=
    fun u v ↦ by
      have hsq : (Real.sqrt 2 * quantumKernelDist U b₀ u v) ^ 2 =
          ‖pureStateVec (quantumKernelState U b₀ u) -
            pureStateVec (quantumKernelState U b₀ v)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), quantumKernelDist,
          Real.sq_sqrt (sub_nonneg.mpr (quantumKernel_le_one U b₀ u v)),
          norm_pureStateVec_sub_sq (norm_quantumKernelState U b₀ u)
            (norm_quantumKernelState U b₀ v),
          quantumKernel_symm]
        rfl
      exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (quantumKernelDist_nonneg U b₀ u v))
        (norm_nonneg _)).mp hsq
  have htri :
      ‖pureStateVec (quantumKernelState U b₀ x) - pureStateVec (quantumKernelState U b₀ z)‖ ≤
        ‖pureStateVec (quantumKernelState U b₀ x) - pureStateVec (quantumKernelState U b₀ y)‖ +
          ‖pureStateVec (quantumKernelState U b₀ y) - pureStateVec (quantumKernelState U b₀ z)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [← hrel x z, ← hrel x y, ← hrel y z, ← mul_add] at htri
  exact le_of_mul_le_mul_left htri (Real.sqrt_pos.mpr (by norm_num))

end QuantumKernel

/-! ### `N`-Qubit Angle-Encoded QkernelK-Means Circuit and First-Qubit Marginal Analysis -/

section AngleQKernel

variable {N : ℕ}

/-- `N`-qubit QkernelK-means circuit `U(-c) U(x)` (`2` qubits for `N = 2`, `main.tex:158, 171`). -/
noncomputable def qkernelAngleCircuit (x c : Fin N → ℝ) : Circuit N :=
  angleEncodeCircuit x ++ angleEncodeCircuit (-c)

/-- Running `qkernelAngleCircuit x c` from `|0…0⟩` produces `|ψ(x - c)⟩`. -/
theorem run_qkernelAngleCircuit (x c : Fin N → ℝ) :
    Circuit.run (qkernelAngleCircuit x c) (zeroBits N) = angleEncodeState (x - c) := by
  rw [Circuit.run, qkernelAngleCircuit, Circuit.eval, Circuit.matrix_append,
    ← star_angleEncodeCircuit_matrix, angleEncodeCircuit_adjoint_mul]
  exact run_angleEncodeCircuit (x - c)

/-- Exact ground-state (`|0…0⟩`) measurement probability of `qkernelAngleCircuit x c`
(`main.tex:158–160`): equals the quantum kernel `∏_i cos(x_i - c_i)^2`. -/
theorem qkernelAngleCircuit_groundProb_eq (x c : Fin N → ℝ) :
    measureProb (Circuit.run (qkernelAngleCircuit x c) (zeroBits N)) {zeroBits N} =
      ∏ i : Fin N, Real.cos (x i - c i) ^ 2 := by
  rw [run_qkernelAngleCircuit, measureProb, Finset.sum_singleton, angleEncodeState_apply,
    norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [zeroBits_apply, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- `qkernelAngleCircuit_groundProb_eq` coincides with `quantumKernel` for `angleEncodeCircuit`. -/
theorem qkernelAngleCircuit_groundProb_eq_quantumKernel (x c : Fin N → ℝ) :
    measureProb (Circuit.run (qkernelAngleCircuit x c) (zeroBits N)) {zeroBits N} =
      quantumKernel (fun z : Fin N → ℝ ↦ Circuit.matrix (angleEncodeCircuit z))
        (zeroBits N) x c := by
  rw [quantumKernel_eq_measureProb, angleEncodeCircuit_adjoint_mul,
    qkernelAngleCircuit_groundProb_eq]
  change _ = measureProb (Circuit.run (angleEncodeCircuit (x - c)) (zeroBits N)) {zeroBits N}
  rw [run_angleEncodeCircuit, ← run_qkernelAngleCircuit, qkernelAngleCircuit_groundProb_eq]

/-- Marginal event `{y | y 0 = false}` measuring only the first qubit (`main.tex:171`). -/
def firstQubitZeroEvent (hN : 0 < N) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun y ↦ y ⟨0, hN⟩ = false

/-- Measuring only the first qubit of `qkernelAngleCircuit x c` (`main.tex:171`) yields marginal
probability `cos(x_0 - c_0)^2`, completely independent of coordinates `i ≥ 1`. -/
theorem qkernelAngleCircuit_firstQubitZeroProb_eq (hN : 0 < N) (x c : Fin N → ℝ) :
    measureProb (Circuit.run (qkernelAngleCircuit x c) (zeroBits N)) (firstQubitZeroEvent hN) =
      Real.cos (x ⟨0, hN⟩ - c ⟨0, hN⟩) ^ 2 := by
  rw [run_qkernelAngleCircuit, measureProb]
  have hterm : ∀ b : Fin N → Bool,
      ‖(angleEncodeState (x - c)).ofLp b‖ ^ 2 =
        ∏ i : Fin N, if b i then Real.sin (x i - c i) ^ 2 else Real.cos (x i - c i) ^ 2 :=
    fun b ↦ by
      rw [angleEncodeState_apply, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases b i <;>
        simp only [Pi.sub_apply, Bool.false_eq_true, ↓reduceIte, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  let i₀ : Fin N := ⟨0, hN⟩
  have hsum :
      (∑ b ∈ firstQubitZeroEvent hN,
        ∏ i : Fin N, if b i then Real.sin (x i - c i) ^ 2 else Real.cos (x i - c i) ^ 2) =
      ∑ r : {j : Fin N // j ≠ i₀} → Bool,
        Real.cos (x i₀ - c i₀) ^ 2 *
          ∏ j : {j : Fin N // j ≠ i₀},
            if r j then Real.sin (x j.1 - c j.1) ^ 2 else Real.cos (x j.1 - c j.1) ^ 2 := by
    refine Finset.sum_bij (fun b _ ↦ fun j : {j : Fin N // j ≠ i₀} ↦ b j.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ heq ↦ by
        simp only [firstQubitZeroEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        funext j
        by_cases hj : j = i₀
        · subst hj
          exact hb₁.trans hb₂.symm
        · exact congrFun heq ⟨j, hj⟩)
      (fun r _ ↦ ⟨fun j ↦ if hj : j = i₀ then false else r ⟨j, hj⟩, by
        simp [firstQubitZeroEvent, i₀], by
        funext ⟨j, hj⟩
        simp [hj]⟩)
      (fun b hb ↦ by
        simp only [firstQubitZeroEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
          (fun _ _ ↦ rfl))
  rw [hsum, ← Finset.mul_sum,
    ← Fintype.prod_sum fun (j : {j : Fin N // j ≠ i₀}) (d : Bool) ↦
      if d then Real.sin (x j.1 - c j.1) ^ 2 else Real.cos (x j.1 - c j.1) ^ 2]
  have hone : ∀ j : {j : Fin N // j ≠ i₀},
      (∑ d : Bool, if d then Real.sin (x j.1 - c j.1) ^ 2 else Real.cos (x j.1 - c j.1) ^ 2) = 1 :=
    fun j ↦ by
      rw [Fintype.sum_bool]
      simp [Real.sin_sq_add_cos_sq]
  simp only [hone, Finset.prod_const_one, mul_one, i₀]

/-- **Formalization note witness (`main.tex:171` vs. `main.tex:158–160`)**:
on `N = 2` qubits with product angle encoding, measuring only the first qubit (`main.tex:171`) does
not recover the quantum kernel `K(x, c)` (`main.tex:158–160`). For `x = (0, 0)` and
`c = (0, π / 2)` (both in `[0, π]^2`), the first-qubit marginal probability is `1` whereas the
ground-state `|00⟩` kernel probability is `0`. -/
theorem qkernelAngle_twoQubit_firstQubit_ne_kernel :
    let x : Fin 2 → ℝ := ![0, 0]
    let c : Fin 2 → ℝ := ![0, Real.pi / 2]
    (∀ i, 0 ≤ x i ∧ x i ≤ Real.pi) ∧
    (∀ i, 0 ≤ c i ∧ c i ≤ Real.pi) ∧
    measureProb (Circuit.run (qkernelAngleCircuit x c) (zeroBits 2))
        (firstQubitZeroEvent (by omega)) = 1 ∧
    measureProb (Circuit.run (qkernelAngleCircuit x c) (zeroBits 2)) {zeroBits 2} = 0 ∧
    measureProb (Circuit.run (qkernelAngleCircuit x c) (zeroBits 2))
        (firstQubitZeroEvent (by omega)) ≠
      measureProb (Circuit.run (qkernelAngleCircuit x c) (zeroBits 2)) {zeroBits 2} := by
  dsimp only
  have h1 :
      measureProb (Circuit.run (qkernelAngleCircuit ![0, 0] ![0, Real.pi / 2]) (zeroBits 2))
        (firstQubitZeroEvent (by omega)) = 1 := by
    rw [qkernelAngleCircuit_firstQubitZeroProb_eq]
    simp
  have h2 :
      measureProb (Circuit.run (qkernelAngleCircuit ![0, 0] ![0, Real.pi / 2]) (zeroBits 2))
        {zeroBits 2} = 0 := by
    rw [qkernelAngleCircuit_groundProb_eq, Fin.prod_univ_two]
    simp [Real.cos_neg, Real.cos_pi_div_two]
  refine ⟨fun i ↦ by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        exact ⟨le_rfl, Real.pi_pos.le⟩,
    fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        exact ⟨le_rfl, Real.pi_pos.le⟩
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end AngleQKernel

/-! ### Exact Equivalence of QCSWAPK-Means and QkernelK-Means -/

section MethodEquivalence

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- **Affine identity relating QCSWAPK-means and QkernelK-means**:
for any unitary feature map `U`, the CSWAP ancilla-`|0⟩` probability is `(1 + K(x, c)) / 2`. -/
theorem cswapProb_eq_quantumKernel (U : X → unitaryGroup ι ℂ) (b₀ : ι) (x c : X) :
    measureProb
        (unitaryEquiv swapTestUnitary
          (triState (ket false) (quantumKernelState U b₀ x) (quantumKernelState U b₀ c)))
        ancillaZeroEvent =
      (1 + quantumKernel U b₀ x c) / 2 := by
  rw [swapTest_ancillaZeroProb_eq (norm_quantumKernelState U b₀ x) (norm_quantumKernelState U b₀ c),
    quantumKernel_symm]
  rfl

/-- **Gate-level QCSWAP / Qkernel identity**: for any `N`-qubit state-preparation circuit family
`C : X → Circuit N`, the `(2 * N + 1)`-qubit QCSWAP acceptance probability equals
`(1 + K(x, c)) / 2`. -/
theorem qcswapCircuit_prob_eq_quantumKernel {N : ℕ} (C : X → Circuit N) (x c : X) :
    measureProb (Circuit.run (qcswapCircuit (C x) (C c)) (zeroBits (2 * N + 1)))
        (qubitAncillaZeroEvent N) =
      (1 + quantumKernel (fun z ↦ Circuit.matrix (C z)) (zeroBits N) x c) / 2 := by
  rw [qcswapCircuit_ancillaZeroProb, quantumKernel_symm]
  rfl

/-- Order isomorphism between QCSWAP acceptance probability and quantum kernel similarity (`≤`). -/
theorem cswapProb_le_iff_quantumKernel_le {N : ℕ} (C : X → Circuit N) (x c₁ c₂ : X) :
    measureProb (Circuit.run (qcswapCircuit (C x) (C c₁)) (zeroBits (2 * N + 1)))
        (qubitAncillaZeroEvent N) ≤
      measureProb (Circuit.run (qcswapCircuit (C x) (C c₂)) (zeroBits (2 * N + 1)))
        (qubitAncillaZeroEvent N) ↔
      quantumKernel (fun z ↦ Circuit.matrix (C z)) (zeroBits N) x c₁ ≤
        quantumKernel (fun z ↦ Circuit.matrix (C z)) (zeroBits N) x c₂ := by
  rw [qcswapCircuit_prob_eq_quantumKernel, qcswapCircuit_prob_eq_quantumKernel]
  constructor <;> intro h <;> linarith

/-- Order isomorphism between QCSWAP acceptance probability and quantum kernel similarity (`<`). -/
theorem cswapProb_lt_iff_quantumKernel_lt {N : ℕ} (C : X → Circuit N) (x c₁ c₂ : X) :
    measureProb (Circuit.run (qcswapCircuit (C x) (C c₁)) (zeroBits (2 * N + 1)))
        (qubitAncillaZeroEvent N) <
      measureProb (Circuit.run (qcswapCircuit (C x) (C c₂)) (zeroBits (2 * N + 1)))
        (qubitAncillaZeroEvent N) ↔
      quantumKernel (fun z ↦ Circuit.matrix (C z)) (zeroBits N) x c₁ <
        quantumKernel (fun z ↦ Circuit.matrix (C z)) (zeroBits N) x c₂ := by
  rw [qcswapCircuit_prob_eq_quantumKernel, qcswapCircuit_prob_eq_quantumKernel]
  constructor <;> intro h <;> linarith

/-- Deterministic smallest-index maximizer of a similarity score on `Fin K` (`0 < K`). -/
noncomputable def argmaxFin {K : ℕ} (hK : 0 < K) (s : Fin K → ℝ) : Fin K :=
  argminFin hK fun k ↦ -s k

/-- `argmaxFin hK s` attains the maximum of `s` over `Fin K`. -/
theorem le_argmaxFin {K : ℕ} (hK : 0 < K) (s : Fin K → ℝ) (j : Fin K) :
    s j ≤ s (argmaxFin hK s) := by
  rw [argmaxFin]
  have h := argminFin_le hK (fun k ↦ -s k) j
  linarith

/-- Two similarity scores with identical strict order induce the exact same `argmaxFin`. -/
theorem argmaxFin_congr_order {K : ℕ} (hK : 0 < K) (s₁ s₂ : Fin K → ℝ)
    (hord : ∀ i j, s₁ i < s₁ j ↔ s₂ i < s₂ j) :
    argmaxFin hK s₁ = argmaxFin hK s₂ := by
  rw [argmaxFin, argmaxFin]
  refine argminFin_congr_order hK (fun k ↦ -s₁ k) (fun k ↦ -s₂ k) fun i j ↦ ?_
  have h := hord j i
  exact ⟨fun hlt ↦ neg_lt_neg (h.mp (neg_lt_neg_iff.mp hlt)),
    fun hlt ↦ neg_lt_neg (h.mpr (neg_lt_neg_iff.mp hlt))⟩

/-- QCSWAPK-means cluster assignment step: assigns each point `x m` to the centroid maximizing the
CSWAP ancilla-`|0⟩` acceptance probability (Section II-C-1, `main.tex:152`). -/
noncomputable def qcswapAssign {M N K : ℕ} (hK : 0 < K)
    (C : EuclideanSpace ℝ (Fin N) → Circuit N)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    Fin M → Fin K :=
  fun m ↦ argmaxFin hK fun k ↦
    measureProb (Circuit.run (qcswapCircuit (C (x m)) (C (c k))) (zeroBits (2 * N + 1)))
      (qubitAncillaZeroEvent N)

/-- QkernelK-means cluster assignment step: assigns each point `x m` to the centroid maximizing the
quantum kernel `K(x m, c k)` (Section II-C-2, `main.tex:160`). -/
noncomputable def qkernelAssign {M N K : ℕ} (hK : 0 < K)
    (C : EuclideanSpace ℝ (Fin N) → Circuit N)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    Fin M → Fin K :=
  fun m ↦ argmaxFin hK fun k ↦
    quantumKernel (fun z ↦ Circuit.matrix (C z)) (zeroBits N) (x m) (c k)

/-- **Exact assignment equivalence**: QCSWAPK-means and QkernelK-means produce identical cluster
assignments for every encoding circuit `C`, dataset `x`, and centroid tuple `c`. -/
theorem qcswapAssign_eq_qkernelAssign {M N K : ℕ} (hK : 0 < K)
    (C : EuclideanSpace ℝ (Fin N) → Circuit N)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    qcswapAssign hK C x c = qkernelAssign hK C x c := by
  funext m
  exact argmaxFin_congr_order hK _ _ fun i j ↦
    cswapProb_lt_iff_quantumKernel_lt C (x m) (c i) (c j)

/-- One full iteration of QCSWAPK-means (CSWAP assignment followed by classical centroid update,
`main.tex:107, 152`). -/
noncomputable def qcswapStep {M N K : ℕ} (hK : 0 < K)
    (C : EuclideanSpace ℝ (Fin N) → Circuit N)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    Fin K → EuclideanSpace ℝ (Fin N) :=
  updateCentroids x (qcswapAssign hK C x c) c

/-- One full iteration of QkernelK-means (quantum-kernel assignment followed by classical centroid
update, `main.tex:107, 160`). -/
noncomputable def qkernelStep {M N K : ℕ} (hK : 0 < K)
    (C : EuclideanSpace ℝ (Fin N) → Circuit N)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    Fin K → EuclideanSpace ℝ (Fin N) :=
  updateCentroids x (qkernelAssign hK C x c) c

/-- Single-step equivalence of QCSWAPK-means and QkernelK-means. -/
theorem qcswapStep_eq_qkernelStep {M N K : ℕ} (hK : 0 < K)
    (C : EuclideanSpace ℝ (Fin N) → Circuit N)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    qcswapStep hK C x c = qkernelStep hK C x c := by
  rw [qcswapStep, qkernelStep, qcswapAssign_eq_qkernelAssign]

/-- **Multi-iteration trajectory equivalence**: starting from identical initial centroids `c₀`,
QCSWAPK-means and QkernelK-means produce identical centroid tuples at every iteration `t : ℕ`. -/
theorem qcswapIter_eq_qkernelIter {M N K : ℕ} (hK : 0 < K)
    (C : EuclideanSpace ℝ (Fin N) → Circuit N)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (c₀ : Fin K → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    (qcswapStep hK C x)^[t] c₀ = (qkernelStep hK C x)^[t] c₀ := by
  have hstep : qcswapStep hK C x = qkernelStep hK C x :=
    funext fun c ↦ qcswapStep_eq_qkernelStep hK C x c
  rw [hstep]

end MethodEquivalence

/-! ### Non-Degenerate Intended-Domain Joint Witness -/

section NonVacuityWitness

/-- Concrete 2-feature, 4-point dataset in `[0, π / 2]^2` with two well-separated nontrivial
clusters around `(0, 0)` and `(π / 3, π / 3)` (all points distinct). -/
noncomputable def samplePoints : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, Real.pi / 6]
  | ⟨2, _⟩ => WithLp.toLp 2 ![Real.pi / 3, Real.pi / 3]
  | ⟨3, _⟩ => WithLp.toLp 2 ![Real.pi / 3, Real.pi / 2]

/-- Concrete 2-cluster assignment partitioning `samplePoints` into `{0, 1}` and `{2, 3}`. -/
def sampleAssign : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Unconditional non-degenerate intended-domain witness verifying that the classical clustering
Laplacian, ANOVA / Calinski–Harabasz decomposition, 5-qubit QCSWAPK-means, and 2-qubit
QkernelK-means hypotheses are jointly inhabited with nontrivial positive quantities. -/
theorem nonvacuity_quantumClustering_twoFeature :
    (weightedLaplacian (gaussianAffinity 1 samplePoints)).PosSemidef ∧
    0 < partitionWSSE samplePoints sampleAssign ∧
    0 < bcss samplePoints sampleAssign ∧
    tss samplePoints = bcss samplePoints sampleAssign + partitionWSSE samplePoints sampleAssign ∧
    (1 / 2 : ℝ) <
      measureProb
        (Circuit.run (qcswapAngleCircuit (samplePoints 0).ofLp (samplePoints 1).ofLp)
          (zeroBits 5))
        (qubitAncillaZeroEvent 2) ∧
    measureProb
        (Circuit.run (qcswapAngleCircuit (samplePoints 0).ofLp (samplePoints 1).ofLp)
          (zeroBits 5))
        (qubitAncillaZeroEvent 2) < 1 ∧
    measureProb
        (Circuit.run (qkernelAngleCircuit (samplePoints 0).ofLp (samplePoints 1).ofLp)
          (zeroBits 2))
        {zeroBits 2} = 3 / 4 := by
  have hpsd : (weightedLaplacian (gaussianAffinity 1 samplePoints)).PosSemidef :=
    gaussianLaplacian_posSemidef 1 samplePoints
  have hker :
      measureProb
        (Circuit.run (qkernelAngleCircuit (samplePoints 0).ofLp (samplePoints 1).ofLp)
          (zeroBits 2))
        {zeroBits 2} = 3 / 4 := by
    rw [qkernelAngleCircuit_groundProb_eq, Fin.prod_univ_two]
    simp only [samplePoints, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, Real.cos_zero, one_pow, zero_sub, Real.cos_neg, Real.cos_pi_div_six, one_mul]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcswap :
      measureProb
        (Circuit.run (qcswapAngleCircuit (samplePoints 0).ofLp (samplePoints 1).ofLp)
          (zeroBits 5))
        (qubitAncillaZeroEvent 2) = 7 / 8 := by
    rw [qcswapAngleCircuit_ancillaZeroProb, Fin.prod_univ_two]
    simp only [samplePoints, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, Real.cos_zero, one_pow, zero_sub, Real.cos_neg, Real.cos_pi_div_six, one_mul]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hwsse_pos : 0 < partitionWSSE samplePoints sampleAssign := by
    refine partitionWSSE_pos_of_ne (m₁ := 0) (m₂ := 1) rfl fun h ↦ ?_
    have hcoord := congrFun (congrArg WithLp.ofLp h) 1
    simp only [samplePoints, Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
    linarith [Real.pi_pos]
  have hc0 : clusterFinset sampleAssign 0 = {0, 1} := by
    ext m
    rw [mem_clusterFinset_iff]
    fin_cases m <;> simp [sampleAssign]
  have hbcss_pos : 0 < bcss samplePoints sampleAssign := by
    refine bcss_pos_of_mean_ne (k₀ := 0) (by rw [hc0]; exact ⟨0, by simp⟩) fun h ↦ ?_
    have hcoord := congrFun (congrArg WithLp.ofLp h) 0
    rw [clusterMean_apply, globalMean_apply, hc0, Fin.sum_univ_four,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] at hcoord
    simp only [samplePoints, Matrix.cons_val_zero, Nat.cast_ofNat] at hcoord
    linarith [Real.pi_pos]
  refine ⟨hpsd, hwsse_pos, hbcss_pos, tss_eq_bcss_add_partitionWSSE samplePoints sampleAssign,
    ?_, ?_, hker⟩ <;> linarith [hcswap]

end NonVacuityWitness

end Papers.arxiv_2408_02314
