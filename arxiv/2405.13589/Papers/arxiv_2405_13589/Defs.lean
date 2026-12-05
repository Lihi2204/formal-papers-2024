module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Rajabzadeh Dizaji, Ariq Haqq, Alicia
   B. Magann, Christian Arenz, "Hamiltonian simulation in Zeno subspaces", arXiv:2405.13589,
   https://arxiv.org/abs/2405.13589. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2405_13589.Identities

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Zeno Hamiltonian Simulation Setup, SELECT/PREPARE, Exact Trotterization, and LCU Block Encoding

Core definitions and algebraic identities from Sections 2, 2.1, and 2.3 of
*Hamiltonian simulation in Zeno subspaces* (`arXiv:2405.13589`).

## Main definitions

* `Papers.arxiv_2405_13589.totalWeight`, `Papers.arxiv_2405_13589.prob`,
  `Papers.arxiv_2405_13589.totalHamiltonian`: Hamiltonian decomposition `H = ∑ h_j H_j`
  (Eq. `eq:original`).
* `Papers.arxiv_2405_13589.extendedTerm`, `Papers.arxiv_2405_13589.extendedHamiltonian`:
  commuting extended Hamiltonian `H̃ = ∑ H_j ⊗ |j⟩⟨j|` (Eq. `eq:ExtendedH`).
* `Papers.arxiv_2405_13589.prepareState`, `Papers.arxiv_2405_13589.ancillaProj`,
  `Papers.arxiv_2405_13589.extendedProj`: ancilla state `|φ⟩ = ∑ √p_j |j⟩` and Zeno projectors
  `P = |φ⟩⟨φ|`, `P̃ = 1 ⊗ P` (Eq. `eq:preparestate`).
* `Papers.arxiv_2405_13589.termUnitary`, `Papers.arxiv_2405_13589.selectUnitary`,
  `Papers.arxiv_2405_13589.lcuStep`, `Papers.arxiv_2405_13589.blockEncode`: `SELECT` operator
  `Ũ(Δt) = exp(-i λ H̃ Δt)` and LCU block encoding (Eq. `eq:selectop`, Section 2.3).
* `Papers.arxiv_2405_13589.reflectionOp`, `Papers.arxiv_2405_13589.extendedReflection`:
  ancilla reflection `R = 2 P - 1` and `R̃ = 1 ⊗ R` (Section 2, Appendix C–D).

## Main results

* `Papers.arxiv_2405_13589.extendedTerm_commute`: terms of `H̃` pairwise commute.
* `Papers.arxiv_2405_13589.totalWeight_smul_extendedProj_mul_extendedHamiltonian_mul_extendedProj`
  (`λ P̃ H̃ P̃ = H ⊗ P`).
* `Papers.arxiv_2405_13589.selectUnitary_eq_sum_kronecker`,
  `Papers.arxiv_2405_13589.selectUnitary_eq_trotterProd`: `SELECT` and exact Trotter identities.
* `Papers.arxiv_2405_13589.extendedProj_mul_selectUnitary_mul_extendedProj`,
  `Papers.arxiv_2405_13589.blockEncode_selectUnitary`: one Zeno step as LCU block encoding.
* `Papers.arxiv_2405_13589.norm_lcuStep_sub_firstOrder_le`: first-order truncated Taylor LCU
  bound.
-/

public section

namespace Papers.arxiv_2405_13589

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-! ### Hamiltonian Decomposition and Extended Space Definitions -/

/-- Total coefficient weight `λ = ∑_j h_j` (Section 2, line 142). -/
def totalWeight {α : Type*} [Fintype α] (h : α → ℝ) : ℝ :=
  ∑ j : α, h j

/-- Normalized probability distribution `p_j = h_j / λ` (Section 2, line 142). -/
noncomputable def prob {α : Type*} [Fintype α] (h : α → ℝ) (j : α) : ℝ :=
  h j / totalWeight h

/-- Target Hamiltonian `H = ∑_j h_j H_j` (Section 2, Eq. `eq:original`). -/
def totalHamiltonian {ι α : Type*} [Fintype α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ j : α, (h j : ℂ) • H j

/-- Extended Hamiltonian term `H̃_j = H_j ⊗ |j⟩⟨j|` (Section 2, line 132). -/
def extendedTerm {ι α : Type*} [DecidableEq α] (H : α → Matrix ι ι ℂ) (j : α) :
    Matrix (ι × α) (ι × α) ℂ :=
  H j ⊗ₖ Matrix.single j j (1 : ℂ)

/-- Extended commuting Hamiltonian `H̃ = ∑_j H̃_j` (Section 2, Eq. `eq:ExtendedH`). -/
def extendedHamiltonian {ι α : Type*} [Fintype α] [DecidableEq α] (H : α → Matrix ι ι ℂ) :
    Matrix (ι × α) (ι × α) ℂ :=
  ∑ j : α, extendedTerm H j

/-- Ancilla superposition state `|φ⟩ = ∑_j √p_j |j⟩` (Section 2, Eq. `eq:preparestate`). -/
noncomputable def prepareState {α : Type*} [Fintype α] (h : α → ℝ) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun j => (Real.sqrt (prob h j) : ℂ))

/-- Ancilla Zeno projector `P = |φ⟩⟨φ|` (Section 2, line 137). -/
noncomputable def ancillaProj {α : Type*} [Fintype α] (h : α → ℝ) : Matrix α α ℂ :=
  Cslib.Quantum.pureState (prepareState h)

/-- Composite-system Zeno projector `P̃ = 1 ⊗ P` (Section 2, line 137). -/
noncomputable def extendedProj {ι α : Type*} [DecidableEq ι] [Fintype α] (h : α → ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ ancillaProj h

/-- Single-term short-time unitary `U_j(Δt) = exp(-i λ H_j Δt)` (Section 2.1, line 193). -/
noncomputable def termUnitary {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) (j : α) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)) • H j)

/-- Composite-system `SELECT` unitary `Ũ(Δt) = exp(-i λ H̃ Δt)` (Section 2, line 164). -/
noncomputable def selectUnitary {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  NormedSpace.exp ((-Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)) • extendedHamiltonian H)

/-- Target-register linear combination of unitaries `∑_j p_j U_j(Δt)` (Section 2.3, Eq. 12). -/
noncomputable def lcuStep {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) : Matrix ι ι ℂ :=
  ∑ j : α, (prob h j : ℂ) • termUnitary h H Δt j

/-- Ancilla reflection operator `R = 2 P - 1` (Section 2, line 176). -/
noncomputable def reflectionOp {α : Type*} [Fintype α] [DecidableEq α] (h : α → ℝ) :
    Matrix α α ℂ :=
  (2 : ℂ) • ancillaProj h - 1

/-- Composite-system reflection operator `R̃ = 1 ⊗ R` (Section 2, line 176). -/
noncomputable def extendedReflection {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]
    (h : α → ℝ) : Matrix (ι × α) (ι × α) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ reflectionOp h

/-- Block-encoding extraction `(1 ⊗ ⟨a₀| V†) M (1 ⊗ V |a₀⟩)` on the target register
(Section 2.3, lines 259–262). -/
def blockEncode {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (V : Matrix α α ℂ) (a₀ : α) (M : Matrix (ι × α) (ι × α) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i i' =>
    (((1 : Matrix ι ι ℂ) ⊗ₖ Vᴴ) * M * ((1 : Matrix ι ι ℂ) ⊗ₖ V)) (i, a₀) (i', a₀)

/-! ### Basic Properties of Weights, Target Hamiltonian, and Extended Hamiltonian -/

/-- Sum expansion of `totalWeight`. -/
theorem totalWeight_eq_sum {α : Type*} [Fintype α] (h : α → ℝ) :
    totalWeight h = ∑ j : α, h j := by
  rw [totalWeight]

/-- Quotient formula for `prob`. -/
theorem prob_eq_div {α : Type*} [Fintype α] (h : α → ℝ) (j : α) :
    prob h j = h j / totalWeight h := by
  rw [prob]

/-- Sum expansion of `totalHamiltonian`. -/
theorem totalHamiltonian_eq_sum {ι α : Type*} [Fintype α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) :
    totalHamiltonian h H = ∑ j : α, (h j : ℂ) • H j := by
  rw [totalHamiltonian]

/-- Kronecker expansion of `extendedTerm`. -/
theorem extendedTerm_eq_kronecker {ι α : Type*} [DecidableEq α]
    (H : α → Matrix ι ι ℂ) (j : α) :
    extendedTerm H j = H j ⊗ₖ Matrix.single j j (1 : ℂ) := by
  rw [extendedTerm]

/-- Sum expansion of `extendedHamiltonian`. -/
theorem extendedHamiltonian_eq_sum {ι α : Type*} [Fintype α] [DecidableEq α]
    (H : α → Matrix ι ι ℂ) :
    extendedHamiltonian H = ∑ j : α, extendedTerm H j := by
  rw [extendedHamiltonian]

/-- Pure-state expansion of `ancillaProj`. -/
theorem ancillaProj_eq_pureState {α : Type*} [Fintype α] (h : α → ℝ) :
    ancillaProj h = Cslib.Quantum.pureState (prepareState h) := by
  rw [ancillaProj]

/-- Kronecker expansion of `extendedProj`. -/
theorem extendedProj_eq_kronecker {ι α : Type*} [DecidableEq ι] [Fintype α] (h : α → ℝ) :
    extendedProj (ι := ι) h = (1 : Matrix ι ι ℂ) ⊗ₖ ancillaProj h := by
  rw [extendedProj]

/-- Exponential expansion of `termUnitary`. -/
theorem termUnitary_eq_exp {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) (j : α) :
    termUnitary h H Δt j =
      NormedSpace.exp ((-Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)) • H j) := by
  rw [termUnitary]

/-- Exponential expansion of `selectUnitary`. -/
theorem selectUnitary_eq_exp {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    selectUnitary h H Δt =
      NormedSpace.exp ((-Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)) • extendedHamiltonian H) := by
  rw [selectUnitary]

/-- Sum expansion of `lcuStep`. -/
theorem lcuStep_eq_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    lcuStep h H Δt = ∑ j : α, (prob h j : ℂ) • termUnitary h H Δt j := by
  rw [lcuStep]

/-- Kronecker expansion of `extendedReflection`. -/
theorem extendedReflection_eq_kronecker {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]
    (h : α → ℝ) :
    extendedReflection (ι := ι) h = (1 : Matrix ι ι ℂ) ⊗ₖ reflectionOp h := by
  rw [extendedReflection]

/-- Nonnegativity of `prob h j` when `h ≥ 0`. -/
theorem prob_nonneg {α : Type*} [Fintype α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (j : α) :
    0 ≤ prob h j :=
  div_nonneg (hh j) (Finset.sum_nonneg fun k _ => hh k)

/-- The probabilities `p_j` sum to `1` when `λ > 0`. -/
theorem sum_prob {α : Type*} [Fintype α] {h : α → ℝ} (hlam : 0 < totalWeight h) :
    ∑ j : α, prob h j = 1 := by
  simp only [prob, ← Finset.sum_div, totalWeight]
  exact div_self hlam.ne'

/-- `λ * p_j = h_j` when `λ > 0`. -/
theorem totalWeight_mul_prob {α : Type*} [Fintype α] {h : α → ℝ} (hlam : 0 < totalWeight h)
    (j : α) : totalWeight h * prob h j = h j :=
  mul_div_cancel₀ (h j) hlam.ne'

/-- The target Hamiltonian `H = ∑ h_j H_j` is Hermitian when each `H_j` is Hermitian. -/
theorem totalHamiltonian_isHermitian {ι α : Type*} [Fintype α] (h : α → ℝ)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) :
    (totalHamiltonian h H).IsHermitian := by
  rw [totalHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, (hH j).eq]
  simp

/-- Spectral norm bound `‖H‖ ≤ λ` when `h_j ≥ 0` and `‖H_j‖ ≤ 1`. -/
theorem l2_opNorm_totalHamiltonian_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {h : α → ℝ} {H : α → Matrix ι ι ℂ} (hh : ∀ j, 0 ≤ h j) (hnorm : ∀ j, ‖H j‖ ≤ 1) :
    ‖totalHamiltonian h H‖ ≤ totalWeight h := by
  rw [totalHamiltonian, totalWeight]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh j)]
  simpa using mul_le_mul_of_nonneg_left (hnorm j) (hh j)

/-- Product of two extended Hamiltonian terms `H̃_j * H̃_k = δ_{jk} (H_j H_k ⊗ |j⟩⟨j|)`. -/
theorem extendedTerm_mul_eq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (H : α → Matrix ι ι ℂ) (j k : α) :
    extendedTerm H j * extendedTerm H k =
      if j = k then (H j * H k) ⊗ₖ Matrix.single j j (1 : ℂ) else 0 := by
  simp only [extendedTerm, ← Matrix.mul_kronecker_mul]
  by_cases hjk : j = k
  · subst hjk
    simp [Matrix.single_mul_single_same]
  · simp [hjk, Matrix.single_mul_single_of_ne]

/-- The constituent terms `H̃_j` of the extended Hamiltonian mutually commute
(Section 2, line 132). -/
theorem extendedTerm_commute {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (H : α → Matrix ι ι ℂ) (j k : α) :
    Commute (extendedTerm H j) (extendedTerm H k) := by
  rw [Commute, SemiconjBy, extendedTerm_mul_eq, extendedTerm_mul_eq]
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [hjk, Ne.symm hjk]

/-- Each extended term `H̃_j` is Hermitian when `H_j` is Hermitian. -/
theorem extendedTerm_isHermitian {ι α : Type*} [DecidableEq α] {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (j : α) : (extendedTerm H j).IsHermitian := by
  rw [extendedTerm, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (hH j).eq,
    Matrix.conjTranspose_single, star_one]

/-- The extended Hamiltonian `H̃` is Hermitian when every `H_j` is Hermitian. -/
theorem extendedHamiltonian_isHermitian {ι α : Type*} [Fintype α] [DecidableEq α]
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) :
    (extendedHamiltonian H).IsHermitian := by
  rw [extendedHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (extendedTerm_isHermitian hH j).eq

/-- Each term evolution `termUnitary h H Δt j` is unitary when `H j` is Hermitian. -/
theorem termUnitary_mem_unitaryGroup {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : α → ℝ) {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ) (j : α) :
    termUnitary h H Δt j ∈ Matrix.unitaryGroup ι ℂ := by
  rw [termUnitary_eq_exp]
  exact exp_neg_I_smul_mem_unitaryGroup (hH j) (totalWeight h * Δt)

/-- `selectUnitary h H Δt` is unitary when every `H j` is Hermitian. -/
theorem selectUnitary_mem_unitaryGroup {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (h : α → ℝ) {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ) :
    selectUnitary h H Δt ∈ Matrix.unitaryGroup (ι × α) ℂ := by
  rw [selectUnitary_eq_exp]
  exact exp_neg_I_smul_mem_unitaryGroup (extendedHamiltonian_isHermitian hH) (totalWeight h * Δt)

/-- `‖selectUnitary h H Δt‖ ≤ 1` when every `H j` is Hermitian. -/
theorem norm_selectUnitary_le_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (h : α → ℝ) {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ) :
    ‖selectUnitary h H Δt‖ ≤ 1 :=
  norm_le_one_of_mem_unitaryGroup (selectUnitary_mem_unitaryGroup h hH Δt)

/-- Spectral norm bound `‖H̃‖ ≤ 1` when `‖H_j‖ ≤ 1` for all `j` (Appendix B.1, line 412). -/
theorem l2_opNorm_extendedHamiltonian_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {H : α → Matrix ι ι ℂ} (hnorm : ∀ j, ‖H j‖ ≤ 1) :
    ‖extendedHamiltonian H‖ ≤ 1 :=
  l2_opNorm_sum_kronecker_single_le H zero_le_one hnorm

/-- Lower bound `‖H j‖ ≤ ‖H̃‖` for each constituent term `H_j`. -/
theorem l2_opNorm_le_extendedHamiltonian {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (H : α → Matrix ι ι ℂ) (j : α) :
    ‖H j‖ ≤ ‖extendedHamiltonian H‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (extendedHamiltonian H)) fun v => ?_
  let w : EuclideanSpace ℂ (ι × α) := Cslib.Quantum.prodState v (Cslib.Quantum.ket j)
  have hw_norm : ‖w‖ = ‖v‖ := by
    rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, mul_one]
  have hmul : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) w =
      Cslib.Quantum.prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H j) v)
        (Cslib.Quantum.ket j) := by
    ext ⟨i, k⟩
    simp only [Matrix.ofLp_toEuclideanCLM, extendedHamiltonian, extendedTerm,
      Matrix.sum_mulVec, Finset.sum_apply, Cslib.Quantum.prodState_apply,
      Cslib.Quantum.kronecker_mulVec_prodState, w]
    have hsingle : ∀ l : α, (Matrix.single l l (1 : ℂ) *ᵥ (Cslib.Quantum.ket j).ofLp) k =
        if l = k ∧ l = j then 1 else 0 := by
      intro l
      simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Cslib.Quantum.ket_apply]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [hsingle]
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk; simp [Cslib.Quantum.ket_apply]
      · simp [hjk, Ne.symm hjk, Cslib.Quantum.ket_apply]
    · intro l _ hlj
      have : ¬ (l = k ∧ l = j) := fun h => hlj h.2
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H j) v‖
      = ‖Cslib.Quantum.prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H j) v)
          (Cslib.Quantum.ket j)‖ := by
        rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, mul_one]
    _ = ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H) w‖ := by
        rw [hmul]
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedHamiltonian H)‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖extendedHamiltonian H‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hw_norm]

/-- Exact spectral norm `‖H̃‖ = 1` when `α` is nonempty and `‖H_j‖ = 1` for all `j`
(Appendix B.1, line 412). -/
theorem l2_opNorm_extendedHamiltonian_eq_one {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Nonempty α] {H : α → Matrix ι ι ℂ}
    (hnorm : ∀ j, ‖H j‖ = 1) : ‖extendedHamiltonian H‖ = 1 := by
  refine le_antisymm (l2_opNorm_extendedHamiltonian_le fun j => (hnorm j).le) ?_
  obtain ⟨j⟩ := ‹Nonempty α›
  exact (hnorm j).symm ▸ l2_opNorm_le_extendedHamiltonian H j

/-! ### Ancilla State `|φ⟩`, Projectors `P` and `P̃`, and Zeno Subspace Projection -/

/-- Expansion `|φ⟩ = ∑_j √p_j |j⟩` in the computational basis (Eq. `eq:preparestate`). -/
theorem prepareState_eq_sum_ket {α : Type*} [Fintype α] [DecidableEq α] (h : α → ℝ) :
    prepareState h = ∑ j : α, (Real.sqrt (prob h j) : ℂ) • Cslib.Quantum.ket j := by
  symm
  simpa [prepareState] using Cslib.Quantum.sum_smul_ket (prepareState h)

/-- Coordinate formula for `prepareState h`. -/
theorem prepareState_apply {α : Type*} [Fintype α] (h : α → ℝ) (j : α) :
    (prepareState h).ofLp j = (Real.sqrt (prob h j) : ℂ) := by
  rw [prepareState]

/-- The ancilla state `|φ⟩` is normalized when `h ≥ 0` and `λ > 0`. -/
theorem norm_prepareState {α : Type*} [Fintype α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hlam : 0 < totalWeight h) : ‖prepareState h‖ = 1 := by
  have hsq : ‖prepareState h‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : α, ‖(prepareState h).ofLp j‖ ^ 2
        = ∑ j : α, prob h j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [prepareState_apply, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (prob_nonneg hh j)]
      _ = 1 := sum_prob hlam
  nlinarith [norm_nonneg (prepareState h)]

/-- Entry formula for the ancilla projector `P = |φ⟩⟨φ|`. -/
theorem ancillaProj_apply {α : Type*} [Fintype α] (h : α → ℝ) (j k : α) :
    ancillaProj h j k = (Real.sqrt (prob h j) : ℂ) * (Real.sqrt (prob h k) : ℂ) := by
  rw [ancillaProj, Cslib.Quantum.pureState_apply, prepareState_apply, prepareState_apply]
  simp

/-- `P = |φ⟩⟨φ|` is an orthogonal projection when `h ≥ 0` and `λ > 0`. -/
theorem isOrthogonalProj_ancillaProj {α : Type*} [Fintype α] {h : α → ℝ}
    (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) : IsOrthogonalProj (ancillaProj h) := by
  rw [isOrthogonalProj_iff]
  refine ⟨?_, Cslib.Quantum.pureState_mul_self_of_norm_eq_one _ (norm_prepareState hh hlam)⟩
  ext j k
  simp [Matrix.conjTranspose_apply, ancillaProj_apply, mul_comm]

/-- `P̃ = 1 ⊗ P` is an orthogonal projection when `h ≥ 0` and `λ > 0`. -/
theorem isOrthogonalProj_extendedProj {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) :
    IsOrthogonalProj (extendedProj (ι := ι) h) := by
  have hP := isOrthogonalProj_ancillaProj hh hlam
  rw [isOrthogonalProj_iff]
  refine ⟨?_, ?_⟩
  · rw [extendedProj, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hP.isHermitian.eq]
  · rw [extendedProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP.mul_self]

/-- `P *ᵥ |φ⟩ = |φ⟩`. -/
theorem ancillaProj_mulVec_prepareState {α : Type*} [Fintype α] {h : α → ℝ}
    (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) :
    ancillaProj h *ᵥ (prepareState h).ofLp = (prepareState h).ofLp := by
  ext j
  simp only [Matrix.mulVec, dotProduct, ancillaProj_apply, prepareState_apply]
  calc ∑ k : α, (Real.sqrt (prob h j) : ℂ) * (Real.sqrt (prob h k) : ℂ) *
          (Real.sqrt (prob h k) : ℂ)
      = (Real.sqrt (prob h j) : ℂ) *
          ∑ k : α, ((Real.sqrt (prob h k) * Real.sqrt (prob h k) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
    _ = (Real.sqrt (prob h j) : ℂ) * ((∑ k : α, prob h k : ℝ) : ℂ) := by
        congr 1
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        exact_mod_cast Real.mul_self_sqrt (prob_nonneg hh k)
    _ = (Real.sqrt (prob h j) : ℂ) := by rw [sum_prob hlam]; simp

/-- `P̃ (|ψ₀⟩ ⊗ |φ⟩) = |ψ₀⟩ ⊗ |φ⟩`. -/
theorem extendedProj_toEuclideanCLM_prodState {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    (ψ₀ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h)
        (Cslib.Quantum.prodState ψ₀ (prepareState h)) =
      Cslib.Quantum.prodState ψ₀ (prepareState h) := by
  ext p
  rw [Matrix.ofLp_toEuclideanCLM, extendedProj, Cslib.Quantum.kronecker_mulVec_prodState,
    Matrix.one_mulVec, ancillaProj_mulVec_prepareState hh hlam, Cslib.Quantum.prodState_apply]

/-- Ancilla sandwich identity `P |j⟩⟨j| P = p_j P`. -/
theorem ancillaProj_mul_single_mul_ancillaProj {α : Type*} [Fintype α] [DecidableEq α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (j : α) :
    ancillaProj h * Matrix.single j j (1 : ℂ) * ancillaProj h = (prob h j : ℂ) • ancillaProj h := by
  ext a b
  simp only [Matrix.mul_apply, ancillaProj_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp only [and_self, ↓reduceIte, mul_one]
      have hsq : (Real.sqrt (prob h j) : ℂ) * (Real.sqrt (prob h j) : ℂ) = (prob h j : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (prob_nonneg hh j)
      calc (Real.sqrt (prob h a) : ℂ) * (Real.sqrt (prob h j) : ℂ) *
            ((Real.sqrt (prob h j) : ℂ) * (Real.sqrt (prob h b) : ℂ))
          = ((Real.sqrt (prob h j) : ℂ) * (Real.sqrt (prob h j) : ℂ)) *
              ((Real.sqrt (prob h a) : ℂ) * (Real.sqrt (prob h b) : ℂ)) := by ring
        _ = (prob h j : ℂ) * ((Real.sqrt (prob h a) : ℂ) * (Real.sqrt (prob h b) : ℂ)) := by
            rw [hsq]
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hkj
    have : ∑ x : α, (Real.sqrt (prob h a) : ℂ) * (Real.sqrt (prob h x) : ℂ) *
        (if j = x ∧ j = k then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ¬ (j = x ∧ j = k) := fun hx => hkj hx.2.symm
      simp [this]
    rw [this, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Key Zeno subspace projection identity `λ P̃ H̃ P̃ = H ⊗ P` (Section 2, line 142). -/
theorem totalWeight_smul_extendedProj_mul_extendedHamiltonian_mul_extendedProj
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) (H : α → Matrix ι ι ℂ) :
    (totalWeight h : ℂ) • (extendedProj h * extendedHamiltonian H * extendedProj h) =
      totalHamiltonian h H ⊗ₖ ancillaProj h := by
  simp only [extendedProj, extendedHamiltonian, extendedTerm, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum]
  rw [totalHamiltonian, sum_kronecker]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ancillaProj_mul_single_mul_ancillaProj hh j, Matrix.kronecker_smul, smul_smul,
    ← Matrix.smul_kronecker]
  congr 2
  exact_mod_cast totalWeight_mul_prob hlam j

/-! ### `SELECT`, Exact Trotterization, `PREPARE`, and LCU Block Encoding (Sections 2.1 & 2.3) -/

/-- `SELECT` operator identity `Ũ(Δt) = ∑_j U_j(Δt) ⊗ |j⟩⟨j|` (Section 2.1, Eq. `eq:selectop`). -/
theorem selectUnitary_eq_sum_kronecker {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    selectUnitary h H Δt = ∑ j : α, termUnitary h H Δt j ⊗ₖ Matrix.single j j (1 : ℂ) := by
  let c : ℂ := -Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)
  have hpow : ∀ k : ℕ,
      (c • extendedHamiltonian H) ^ k =
        ∑ j : α, ((c • H j) ^ k) ⊗ₖ Matrix.single j j (1 : ℂ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have hsum1 : ∑ j : α, Matrix.single j j (1 : ℂ) = (1 : Matrix α α ℂ) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hja; simp [hja]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · simp only [hab, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : ¬ (j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
          simp [this]
      rw [← kronecker_sum, hsum1, Matrix.one_kronecker_one]
    | succ k ih =>
      rw [pow_succ, ih, extendedHamiltonian, Finset.smul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single j]
      · rw [extendedTerm, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
          Matrix.single_mul_single_same, mul_one, ← Matrix.smul_kronecker, ← Matrix.mul_smul,
          ← pow_succ]
      · intro l _ hlj
        rw [extendedTerm, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
          Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hlj), Matrix.kronecker_zero, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsumL : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (c • extendedHamiltonian H) ^ k)
      (selectUnitary h H Δt) := by
    simpa [selectUnitary, c, NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (c • extendedHamiltonian H)
  have hsumR : HasSum
      (fun k : ℕ => ∑ j : α, ((k.factorial : ℂ)⁻¹ • (c • H j) ^ k) ⊗ₖ Matrix.single j j (1 : ℂ))
      (∑ j : α, termUnitary h H Δt j ⊗ₖ Matrix.single j j (1 : ℂ)) := by
    refine hasSum_sum fun j _ => ?_
    let f : Matrix ι ι ℂ →L[ℂ] Matrix (ι × α) (ι × α) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => X ⊗ₖ Matrix.single j j (1 : ℂ)
          map_add' := fun X Y => Matrix.add_kronecker X Y _
          map_smul' := fun r X => Matrix.smul_kronecker r X _ }
    have hj := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (c • H j)).map f f.continuous
    refine hj.congr_fun fun k => ?_
    simp [f, NormedSpace.expSeries_apply_eq]
  have hsumL' : HasSum
      (fun k : ℕ => ∑ j : α, ((k.factorial : ℂ)⁻¹ • (c • H j) ^ k) ⊗ₖ Matrix.single j j (1 : ℂ))
      (selectUnitary h H Δt) := by
    refine hsumL.congr_fun fun k => ?_
    rw [hpow k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_kronecker]
  exact hsumL'.unique hsumR

/-- Exact first-order Trotterization on the extended space (Section 2.3, line 255):
because the terms `H̃_j` mutually commute, `Ũ(Δt) = ∏_j exp(-i λ H̃_j Δt)` in any order. -/
theorem selectUnitary_eq_trotterProd {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    selectUnitary h H Δt =
      Finset.univ.noncommProd
        (fun j : α => NormedSpace.exp ((-Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)) •
          extendedTerm H j))
        (fun j _ k _ _ => by
          have hc : Commute ((-Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)) • extendedTerm H j)
              ((-Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)) • extendedTerm H k) :=
            ((extendedTerm_commute H j k).smul_left _).smul_right _
          exact (hc.exp_left).exp_right) := by
  let c : ℂ := -Complex.I * ((totalWeight h * Δt : ℝ) : ℂ)
  change NormedSpace.exp (c • extendedHamiltonian H) =
    Finset.univ.noncommProd (fun j => NormedSpace.exp (c • extendedTerm H j)) _
  rw [extendedHamiltonian, Finset.smul_sum]
  have hcomm : ∀ j ∈ (Finset.univ : Finset α), ∀ k ∈ (Finset.univ : Finset α),
      Commute (c • extendedTerm H j) (c • extendedTerm H k) := fun j _ k _ =>
    ((extendedTerm_commute H j k).smul_left c).smul_right c
  suffices ∀ (s : Finset α)
      (hs : Set.Pairwise (↑s : Set α) (fun j k => Commute (NormedSpace.exp (c • extendedTerm H j))
        (NormedSpace.exp (c • extendedTerm H k)))),
      NormedSpace.exp (∑ j ∈ s, c • extendedTerm H j) =
        s.noncommProd (fun j => NormedSpace.exp (c • extendedTerm H j)) hs by
    exact this Finset.univ _
  intro s
  induction s using Finset.cons_induction with
  | empty => intro _; simp
  | cons a s ha ih =>
    intro hs
    rw [Finset.sum_cons, Finset.noncommProd_cons]
    have hcomm_sum : Commute (c • extendedTerm H a) (∑ j ∈ s, c • extendedTerm H j) :=
      Commute.sum_right s _ _ fun j _ => hcomm a (Finset.mem_univ a) j (Finset.mem_univ j)
    rw [matrix_exp_add_of_commute hcomm_sum, ih]

/-- One Zeno step as a tensor-product block encoding:
`P̃ Ũ(Δt) P̃ = (∑_j p_j U_j(Δt)) ⊗ P` (Section 2.3, line 258). -/
theorem extendedProj_mul_selectUnitary_mul_extendedProj
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    extendedProj h * selectUnitary h H Δt * extendedProj h =
      lcuStep h H Δt ⊗ₖ ancillaProj h := by
  rw [selectUnitary_eq_sum_kronecker, extendedProj, Matrix.mul_sum, Matrix.sum_mul,
    lcuStep, sum_kronecker]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ancillaProj_mul_single_mul_ancillaProj hh j, Matrix.kronecker_smul, Matrix.smul_kronecker]

/-- Existence of a `PREPARE` unitary `V ∈ U(α)` mapping any chosen computational basis state `|a₀⟩`
to `|φ⟩` (Section 2, line 164). -/
theorem exists_prepareUnitary {α : Type*} [Fintype α] [DecidableEq α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) (a₀ : α) :
    ∃ V ∈ Matrix.unitaryGroup α ℂ,
      V *ᵥ (Cslib.Quantum.ket a₀).ofLp = (prepareState h).ofLp := by
  let col : Matrix α Unit ℂ := Matrix.of fun k _ => (prepareState h).ofLp k
  have hcol : colᴴ * col = 1 := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      col]
    have hnorm := norm_prepareState hh hlam
    have hsq : ∑ k : α, ‖(prepareState h).ofLp k‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm, one_pow]
    have hterm : ∀ k : α, star ((prepareState h).ofLp k) * (prepareState h).ofLp k =
        ((‖(prepareState h).ofLp k‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    exact_mod_cast hsq
  obtain ⟨V, hV, hVeq⟩ := Matrix.exists_unitary_extension col hcol
    (j := fun _ : Unit => a₀) (fun _ _ _ => rfl)
  refine ⟨V, hV, ?_⟩
  ext k
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single a₀]
  · simpa [col] using hVeq k ()
  · intro b _ hba; simp [hba]
  · intro ha₀; exact absurd (Finset.mem_univ a₀) ha₀

/-- Any unitary `V` with `V |a₀⟩ = |φ⟩` conjugates `|a₀⟩⟨a₀|` to `P = |φ⟩⟨φ|`. -/
theorem conj_single_eq_ancillaProj {α : Type*} [Fintype α] [DecidableEq α]
    {h : α → ℝ} {V : Matrix α α ℂ} {a₀ : α}
    (hV : V *ᵥ (Cslib.Quantum.ket a₀).ofLp = (prepareState h).ofLp) :
    V * Matrix.single a₀ a₀ (1 : ℂ) * Vᴴ = ancillaProj h := by
  have hcol : ∀ k : α, V k a₀ = (prepareState h).ofLp k := by
    intro k
    have hk := congrFun hV k
    simpa [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using hk
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
    ancillaProj, Cslib.Quantum.pureState_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single a₀]
    · simp [hcol a, hcol b]
    · intro x _ hxa; simp [hxa.symm]
    · intro ha; exact absurd (Finset.mem_univ a₀) ha
  · intro x _ hxa
    have : ∑ y : α, V a y * (if a₀ = y ∧ a₀ = x then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have : ¬ (a₀ = y ∧ a₀ = x) := fun hx => hxa hx.2.symm
      simp [this]
    rw [this, zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a₀) ha

/-- Block-encoding identity (Section 2.3, Eq. 12, lines 259–262):
`(1 ⊗ ⟨a₀| V†) Ũ(Δt) (1 ⊗ V |a₀⟩) = ∑_j p_j U_j(Δt)`. -/
theorem blockEncode_selectUnitary {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j)
    (H : α → Matrix ι ι ℂ) (Δt : ℝ) {V : Matrix α α ℂ} {a₀ : α}
    (hV : V *ᵥ (Cslib.Quantum.ket a₀).ofLp = (prepareState h).ofLp) :
    blockEncode V a₀ (selectUnitary h H Δt) = lcuStep h H Δt := by
  have hcol : ∀ k : α, V k a₀ = (prepareState h).ofLp k := by
    intro k
    have hk := congrFun hV k
    simpa [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using hk
  rw [selectUnitary_eq_sum_kronecker]
  ext i i'
  simp only [blockEncode, Matrix.of_apply, Matrix.mul_sum, Matrix.sum_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, lcuStep, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmid : (Vᴴ * Matrix.single j j (1 : ℂ) * V) a₀ a₀ = (prob h j : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp only [and_self, ↓reduceIte, mul_one, hcol j, prepareState_apply, Complex.star_def,
          Complex.conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt (prob_nonneg hh j)
      · intro x _ hxj; simp [hxj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro x _ hxj
      have : ∑ y : α, star (V y a₀) * (if j = y ∧ j = x then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have : ¬ (j = y ∧ j = x) := fun hx => hxj hx.2.symm
        simp [this]
      rw [this, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hmid, mul_comm]

/-- First-order Taylor approximation of the LCU block encoding (Section 2.3, line 263):
`‖∑_j p_j U_j(Δt) - (1 - i H Δt)‖ ≤ (λ Δt)^2 / 2`. -/
theorem norm_lcuStep_sub_firstOrder_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) {H : α → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (Δt : ℝ) :
    ‖lcuStep h H Δt - ((1 : Matrix ι ι ℂ) - (Complex.I * (Δt : ℂ)) • totalHamiltonian h H)‖ ≤
      (totalWeight h * Δt) ^ 2 / 2 := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hdecomp :
      lcuStep h H Δt - ((1 : Matrix ι ι ℂ) - (Complex.I * (Δt : ℂ)) • totalHamiltonian h H) =
        ∑ j : α, (prob h j : ℂ) •
          (termUnitary h H Δt j -
            ((1 : Matrix ι ι ℂ) + (totalWeight h * Δt) • ((-Complex.I) • H j))) := by
    simp only [lcuStep, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_smul]
    have hsum_p : (∑ j : α, (prob h j : ℂ)) = 1 := by exact_mod_cast sum_prob hlam
    have hlin : ∑ j : α, (prob h j : ℂ) • ((totalWeight h * Δt) • ((-Complex.I) • H j)) =
        -((Complex.I * (Δt : ℂ)) • totalHamiltonian h H) := by
      rw [totalHamiltonian, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext r c
      simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Complex.real_smul]
      have hmul : (totalWeight h : ℂ) * (prob h j : ℂ) = (h j : ℂ) := by
        exact_mod_cast totalWeight_mul_prob hlam j
      calc (prob h j : ℂ) * ((totalWeight h * Δt : ℝ) * (-Complex.I * H j r c))
          = -((Complex.I * (Δt : ℂ)) * (((totalWeight h : ℂ) * (prob h j : ℂ)) * H j r c)) := by
            push_cast; ring
        _ = -((Complex.I * (Δt : ℂ)) * ((h j : ℂ) * H j r c)) := by rw [hmul]
    rw [hsum_p, one_smul, hlin]
    abel
  rw [hdecomp]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : α, ‖(prob h j : ℂ) •
          (termUnitary h H Δt j -
            ((1 : Matrix ι ι ℂ) + (totalWeight h * Δt) • ((-Complex.I) • H j)))‖
      ≤ ∑ j : α, prob h j * ((totalWeight h * Δt) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (prob_nonneg hh j)]
        refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hh j)
        have hterm : termUnitary h H Δt j =
            NormedSpace.exp ((totalWeight h * Δt) • ((-Complex.I) • H j)) := by
          rw [termUnitary]
          congr 1
          ext r c
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
          push_cast; ring
        rw [hterm]
        have hbd := norm_exp_sub_taylorSum_le ((-Complex.I) • H j) (totalWeight h * Δt) 1
          (M := 1) (fun s _ => by
            have hsc : s • ((-Complex.I) • H j) = (-Complex.I * (s : ℂ)) • H j := by
              ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
            rw [hsc]
            calc ‖((-Complex.I) • H j) ^ 2 * NormedSpace.exp ((-Complex.I * (s : ℂ)) • H j)‖
                ≤ ‖((-Complex.I) • H j) ^ 2‖ *
                    ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • H j)‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ ‖(-Complex.I) • H j‖ ^ 2 * 1 := by
                  gcongr
                  · exact norm_pow_le' _ (by omega)
                  · exact norm_exp_neg_I_smul_le_one (hH j) s
              _ ≤ 1 ^ 2 * 1 := by
                  have hn : ‖(-Complex.I) • H j‖ ≤ 1 := by
                    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hnorm j
                  gcongr
              _ = 1 := by ring)
        refine (by simpa [Finset.sum_range_succ] using hbd :
          ‖NormedSpace.exp ((totalWeight h * Δt) • (-Complex.I) • H j) -
            (1 + (totalWeight h * Δt) • (-Complex.I) • H j)‖ ≤
            |totalWeight h * Δt| ^ 2 / 2).trans_eq ?_
        rw [sq_abs]
    _ = (∑ j : α, prob h j) * ((totalWeight h * Δt) ^ 2 / 2) := (Finset.sum_mul _ _ _).symm
    _ = (totalWeight h * Δt) ^ 2 / 2 := by rw [sum_prob hlam, one_mul]

/-! ### Reflection Operator `R = 2 P - 1` and `R̃ = 1 ⊗ R` -/

/-- `R̃ = 2 P̃ - 1`. -/
theorem extendedReflection_eq_two_mul_sub_one {ι α : Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) :
    extendedReflection (ι := ι) h = (2 : ℂ) • extendedProj (ι := ι) h - 1 := by
  ext ⟨i, a⟩ ⟨i', b⟩
  simp only [extendedReflection, reflectionOp, extendedProj, Matrix.kroneckerMap_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases hi : i = i'
  · subst hi; simp [mul_sub]
  · simp [hi]

/-- `R̃` is Hermitian when `h ≥ 0` and `λ > 0`. -/
theorem extendedReflection_isHermitian {ι α : Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) :
    (extendedReflection (ι := ι) h).IsHermitian := by
  have hPa := (isOrthogonalProj_ancillaProj hh hlam).isHermitian
  rw [extendedReflection_eq_two_mul_sub_one, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, extendedProj, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hPa.eq, Matrix.conjTranspose_one]
  simp

/-- `R̃` is involutory: `R̃ * R̃ = 1`. -/
theorem extendedReflection_mul_self {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) :
    extendedReflection (ι := ι) h * extendedReflection (ι := ι) h =
      (1 : Matrix (ι × α) (ι × α) ℂ) := by
  have hP := (isOrthogonalProj_extendedProj (ι := ι) hh hlam).mul_self
  rw [extendedReflection_eq_two_mul_sub_one, sub_mul, mul_sub, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, hP, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    smul_smul]
  have h4 : (2 : ℂ) * 2 = 4 := by norm_num
  rw [h4]
  have h22 : (4 : ℂ) • extendedProj (ι := ι) h =
      (2 : ℂ) • extendedProj (ι := ι) h + (2 : ℂ) • extendedProj (ι := ι) h := by
    rw [← add_smul]; norm_num
  rw [h22]
  abel

/-- `R̃` is unitary. -/
theorem extendedReflection_mem_unitaryGroup {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) :
    extendedReflection (ι := ι) h ∈ Matrix.unitaryGroup (ι × α) ℂ :=
  (extendedReflection_isHermitian hh hlam).mem_unitaryGroup_of_mul_self
    (extendedReflection_mul_self hh hlam)

/-- `P̃ * R̃ = P̃`. -/
theorem extendedProj_mul_extendedReflection {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) :
    extendedProj (ι := ι) h * extendedReflection (ι := ι) h = extendedProj (ι := ι) h := by
  have hP := (isOrthogonalProj_extendedProj (ι := ι) hh hlam).mul_self
  rw [extendedReflection_eq_two_mul_sub_one, mul_sub, Matrix.mul_smul, hP, Matrix.mul_one,
    two_smul, add_sub_cancel_right]

/-- `R̃ * P̃ = P̃`. -/
theorem extendedReflection_mul_extendedProj {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h) :
    extendedReflection (ι := ι) h * extendedProj (ι := ι) h = extendedProj (ι := ι) h := by
  have hP := (isOrthogonalProj_extendedProj (ι := ι) hh hlam).mul_self
  rw [extendedReflection_eq_two_mul_sub_one, sub_mul, Matrix.smul_mul, hP, Matrix.one_mul,
    two_smul, add_sub_cancel_right]

/-- `R̃ (|ψ₀⟩ ⊗ |φ⟩) = |ψ₀⟩ ⊗ |φ⟩`. -/
theorem extendedReflection_toEuclideanCLM_prodState {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    (ψ₀ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedReflection h)
        (Cslib.Quantum.prodState ψ₀ (prepareState h)) =
      Cslib.Quantum.prodState ψ₀ (prepareState h) := by
  have h1 := extendedProj_toEuclideanCLM_prodState hh hlam ψ₀
  calc Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedReflection h)
          (Cslib.Quantum.prodState ψ₀ (prepareState h))
      = Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedReflection h)
          (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h)
            (Cslib.Quantum.prodState ψ₀ (prepareState h))) := by rw [h1]
    _ = Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedReflection h * extendedProj h)
          (Cslib.Quantum.prodState ψ₀ (prepareState h)) := by rw [map_mul]; rfl
    _ = Cslib.Quantum.prodState ψ₀ (prepareState h) := by
        rw [extendedReflection_mul_extendedProj hh hlam, h1]

end Papers.arxiv_2405_13589
