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
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2405_13589.Defs
public import Papers.arxiv_2405_13589.FirstOrder
public import Papers.arxiv_2405_13589.Identities
public import Papers.arxiv_2405_13589.QDriftDiamond
public import Papers.arxiv_2405_13589.SecondOrder
public import Papers.arxiv_2405_13589.UnitaryKicks

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Degenerate Joint Witnesses and Formalization-Note Counterexamples

Provides concrete non-degenerate intended-domain witnesses (a non-commuting single-qubit Pauli
`X, Z` decomposition with non-uniform weights `h = (1, 2)` and a three-term Pauli `X, Y, Z`
decomposition) demonstrating joint satisfiability of every main theorem in
`Papers.arxiv_2405_13589`, together with compiling counterexamples for the two minor source
discrepancies recorded in `Papers/arxiv_2405_13589/README.md` (`## Formalization Notes`).

## Main definitions

* `Papers.arxiv_2405_13589.pauliX`, `Papers.arxiv_2405_13589.pauliZ`: single-qubit Pauli
  matrices on `Fin 2`.
* `Papers.arxiv_2405_13589.witnessH2`, `Papers.arxiv_2405_13589.witnessWeights2`,
  `Papers.arxiv_2405_13589.witnessPsi0`, `Papers.arxiv_2405_13589.witnessMubState`,
  `Papers.arxiv_2405_13589.witnessPerp2`: non-degenerate two-term system (`d = 2, L = 2`).

## Main results

* `Papers.arxiv_2405_13589.witness_joint_nonvacuity`: simultaneous instantiation of all main
  first-order, MUB, second-order, unitary-kick, rank-1 `H^⊥`, partial-trace, and QDRIFT
  diamond-distance theorems on non-commuting Pauli `X, Z` with non-uniform weights `(1, 2)`.
* `Papers.arxiv_2405_13589.witness_complementProj_ne_pureState_fin3`: concrete `L = 3` witness
  that the complementary ancilla projector `1 - P` is not rank-1 (`Appendix D`, lines 654–662).
* `Papers.arxiv_2405_13589.counterexample_appendixB2_unscaled_time`: concrete counterexample
  showing the missing `1/N` scaling in the display `(P e^{-i H t} P)^N` (`Appendix B.2`, line 428).
-/

public section

namespace Papers.arxiv_2405_13589

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-! ### Concrete Non-Commuting Pauli-X / Pauli-Z System (`d = 2`, `L = 2`) -/

/-- Single-qubit Pauli-X matrix `σ_x = !![0, 1; 1, 0]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli-Z matrix `σ_z = !![1, 0; 0, -1]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Non-commuting two-term Hamiltonian family `H₀ = σ_x`, `H₁ = σ_z`. -/
def witnessH2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliZ]

/-- Non-uniform positive weights `h = (1, 2)` with total weight `λ = 3`. -/
def witnessWeights2 : Fin 2 → ℝ := ![1, 2]

/-- Computational basis input state `|ψ₀⟩ = |0⟩ ∈ ℂ²`. -/
noncomputable def witnessPsi0 : EuclideanSpace ℂ (Fin 2) := Cslib.Quantum.ket (0 : Fin 2)

/-- Mutually unbiased ancilla state `|+⟩ = (|0⟩ + |1⟩) / √2 ∈ ℂ²`. -/
noncomputable def witnessMubState : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]

/-- Orthogonal complement state `|φ⊥⟩ = √(2/3)|0⟩ - √(1/3)|1⟩` for `h = (1, 2)`. -/
noncomputable def witnessPerp2 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(Real.sqrt (2 / 3 : ℝ) : ℂ), -((Real.sqrt (1 / 3 : ℝ) : ℂ))]

/-- `pauliX` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

/-- `pauliZ` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-- `pauliX * pauliX = 1`. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliZ * pauliZ = 1`. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliX` and `pauliZ` do not commute. -/
theorem pauliX_pauliZ_not_commute : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Spectral norm of `pauliX` is at most `1`. -/
theorem l2_opNorm_pauliX_le_one : ‖pauliX‖ ≤ 1 := by
  have hu : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    pauliX_isHermitian.mem_unitaryGroup_of_mul_self pauliX_mul_self
  exact norm_le_one_of_mem_unitaryGroup hu

/-- Spectral norm of `pauliZ` is at most `1`. -/
theorem l2_opNorm_pauliZ_le_one : ‖pauliZ‖ ≤ 1 := by
  have hu : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    pauliZ_isHermitian.mem_unitaryGroup_of_mul_self pauliZ_mul_self
  exact norm_le_one_of_mem_unitaryGroup hu

/-- Total weight of `witnessWeights2` is `3`. -/
theorem totalWeight_witnessWeights2 : totalWeight witnessWeights2 = 3 := by
  rw [totalWeight_eq_sum, Fin.sum_univ_two]
  simp [witnessWeights2]
  norm_num

/-- `witnessPerp2` spans the rank-1 orthogonal complement `1 - P` for `h = (1, 2)`. -/
theorem complement_ancillaProj_witnessWeights2 :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - ancillaProj witnessWeights2 =
      Cslib.Quantum.pureState witnessPerp2 := by
  have hp0 : prob witnessWeights2 0 = 1 / 3 := by
    rw [prob_eq_div, totalWeight_witnessWeights2]; simp [witnessWeights2]
  have hp1 : prob witnessWeights2 1 = 2 / 3 := by
    rw [prob_eq_div, totalWeight_witnessWeights2]; simp [witnessWeights2]
  have hsq1 : (Real.sqrt (1 / 3 : ℝ) : ℂ) * (Real.sqrt (1 / 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hsq2 : (Real.sqrt (2 / 3 : ℝ) : ℂ) * (Real.sqrt (2 / 3 : ℝ) : ℂ) = ((2 / 3 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Matrix.sub_apply, Matrix.one_apply_eq, ancillaProj_apply, hp0,
      Cslib.Quantum.pureState_apply, witnessPerp2, Matrix.cons_val_zero, Complex.star_def,
      Complex.conj_ofReal]
    rw [hsq1, hsq2]
    push_cast; norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_sub, ancillaProj_apply, hp0, hp1,
      Cslib.Quantum.pureState_apply, witnessPerp2, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_neg, Complex.star_def, Complex.conj_ofReal]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_sub, ancillaProj_apply, hp0, hp1,
      Cslib.Quantum.pureState_apply, witnessPerp2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal]
    ring
  · simp only [Fin.mk_one, Matrix.sub_apply, Matrix.one_apply_eq, ancillaProj_apply, hp1,
      Cslib.Quantum.pureState_apply, witnessPerp2, Matrix.cons_val_one, Matrix.cons_val_zero,
      star_neg, Complex.star_def, Complex.conj_ofReal, mul_neg, neg_mul, neg_neg]
    rw [hsq1, hsq2]
    push_cast; norm_num

/-- Joint non-vacuity witness instantiating every main theorem of `Papers.arxiv_2405_13589`
simultaneously on the non-commuting Pauli `X, Z` system with non-uniform weights `h = (1, 2)`,
input state `|0⟩`, simulation time `t = 1`, step count `N = 100`, precision `ε = 1/10`, and
MUB state `|+⟩`. -/
theorem witness_joint_nonvacuity :
    pauliX * pauliZ ≠ pauliZ * pauliX ∧
    ‖(firstOrderZenoStep witnessWeights2 witnessH2 (1 / (100 : ℕ))) ^ 100 -
        NormedSpace.exp ((-Complex.I * (1 : ℂ)) • totalHamiltonian witnessWeights2 witnessH2) ⊗ₖ
          ancillaProj witnessWeights2‖ ≤ 9 / 100 ∧
    1 - 18 / 100 ≤ (firstOrderStepSuccessProb witnessWeights2 witnessH2 (1 / (100 : ℕ))
        witnessPsi0) ^ 100 ∧
    1 - 18 / 100 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)
        ((firstOrderZenoStep witnessWeights2 witnessH2 (1 / (100 : ℕ))) ^ 100)
        (Cslib.Quantum.prodState witnessPsi0 (prepareState witnessWeights2))‖ ^ 2 ∧
    ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Cslib.Quantum.pureState witnessMubState *
        NormedSpace.exp ((-Complex.I * (((2 : ℝ) * (1 / (100 : ℝ))) : ℂ)) •
          mubExtendedHamiltonian witnessWeights2 witnessH2) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Cslib.Quantum.pureState witnessMubState)) ^ 100 -
      NormedSpace.exp ((-Complex.I * (1 : ℂ)) • totalHamiltonian witnessWeights2 witnessH2) ⊗ₖ
        Cslib.Quantum.pureState witnessMubState‖ ≤ 16 / 100 ∧
    ‖(secondOrderZenoStep witnessWeights2 witnessH2 (1 / (100 : ℕ))) ^ 100 -
        NormedSpace.exp ((-Complex.I * (1 : ℂ)) • totalHamiltonian witnessWeights2 witnessH2) ⊗ₖ
          ancillaProj witnessWeights2‖ ≤ 9 / 10000 ∧
    1 - 36 / 10000 ≤ (secondOrderStepSuccessProb witnessWeights2 witnessH2 (1 / (100 : ℕ))
        witnessPsi0) ^ 100 ∧
    1 - 36 / 10000 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)
        ((secondOrderZenoStep witnessWeights2 witnessH2 (1 / (100 : ℕ))) ^ 100)
        (Cslib.Quantum.prodState witnessPsi0 (prepareState witnessWeights2))‖ ^ 2 ∧
    ‖(extendedReflection witnessWeights2 *
          selectUnitary witnessWeights2 witnessH2 (1 / (100 : ℕ))) ^ 100 -
        extendedReflection witnessWeights2 ^ 100 *
          NormedSpace.exp ((-Complex.I * (1 : ℂ)) •
            ((totalWeight witnessWeights2 : ℂ) •
              (extendedProj witnessWeights2 * extendedHamiltonian witnessH2 *
                  extendedProj witnessWeights2 +
                extendedComplementProj witnessWeights2 * extendedHamiltonian witnessH2 *
                  extendedComplementProj witnessWeights2)))‖ ≤
      (2 / (100 : ℝ)) * (1 / Real.sqrt 2 + 1) * 3 * 7 ∧
    (totalWeight witnessWeights2 : ℂ) •
        (extendedComplementProj witnessWeights2 * extendedHamiltonian witnessH2 *
          extendedComplementProj witnessWeights2) =
      ((totalWeight witnessWeights2 : ℂ) •
        ∑ j : Fin 2, ((‖witnessPerp2.ofLp j‖ ^ 2 : ℝ) : ℂ) • witnessH2 j) ⊗ₖ
          Cslib.Quantum.pureState witnessPerp2 ∧
    Cslib.Quantum.partialTraceRight
        (Cslib.Quantum.pureState (zenoPostSelectState witnessWeights2 witnessH2 (1 / 100)
          witnessPsi0)) =
      qdriftChannel witnessWeights2 witnessH2 (1 / 100) (Cslib.Quantum.pureState witnessPsi0) ∧
    diamondNorm (qdriftChannel witnessWeights2 witnessH2 (1 / (100 : ℕ)) ^ 100 -
        targetUnitaryChannel witnessWeights2 witnessH2 1) ≤ 36 / 100 := by
  have hh : ∀ j : Fin 2, 0 ≤ witnessWeights2 j := fun j => by
    fin_cases j <;> simp [witnessWeights2]
  have hlam_eq : totalWeight witnessWeights2 = 3 := totalWeight_witnessWeights2
  have hlam : 0 < totalWeight witnessWeights2 := by rw [hlam_eq]; norm_num
  have hH : ∀ j : Fin 2, (witnessH2 j).IsHermitian := fun j => by
    fin_cases j
    · exact pauliX_isHermitian
    · exact pauliZ_isHermitian
  have hnorm : ∀ j : Fin 2, ‖witnessH2 j‖ ≤ 1 := fun j => by
    fin_cases j
    · exact l2_opNorm_pauliX_le_one
    · exact l2_opNorm_pauliZ_le_one
  have hψ₀ : ‖witnessPsi0‖ = 1 := Cslib.Quantum.norm_ket (0 : Fin 2)
  have hN : 0 < (100 : ℕ) := by norm_num
  have ha : ∀ j : Fin 2, ‖witnessMubState.ofLp j‖ ^ 2 = (Fintype.card (Fin 2) : ℝ)⁻¹ := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, witnessMubState, Matrix.cons_val_zero, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Fintype.card_fin, Nat.cast_ofNat]
    · simp only [Fin.mk_one, witnessMubState, Matrix.cons_val_one, Matrix.cons_val_zero, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Fintype.card_fin, Nat.cast_ofNat]
  have hhΛ : ∀ j : Fin 2, |witnessWeights2 j| ≤ 2 := fun j => by
    fin_cases j <;> simp [witnessWeights2]
  refine ⟨pauliX_pauliZ_not_commute, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := firstOrder_zeno_error_bound hh hlam hH hnorm 1 hN
    rw [hlam_eq] at h1
    simpa [one_div] using h1.trans_eq (by norm_num)
  · have h2 := firstOrder_successProb_pow_ge hh hlam hH hnorm 1 hN hψ₀
    rw [hlam_eq] at h2
    refine (le_of_eq (by norm_num)).trans h2
  · have h3 := firstOrder_multiStepSuccessProb_ge hh hlam hH hnorm 1 hN hψ₀
    rw [hlam_eq] at h3
    refine (le_of_eq (by norm_num)).trans h3
  · have h4 := mub_zeno_error_bound witnessWeights2 hH hnorm ha (Λ := 2) (by norm_num) hhΛ 1 hN
    simpa [Fintype.card_fin] using h4.trans_eq (by norm_num)
  · have h5 := secondOrder_zeno_error_bound hh hlam hH hnorm (by norm_num : (0 : ℝ) ≤ 1) hN
    rw [hlam_eq] at h5
    simpa [one_div] using h5.trans_eq (by norm_num)
  · have h6 := secondOrder_successProb_pow_ge hh hlam hH hnorm (by norm_num : (0 : ℝ) ≤ 1) hN hψ₀
    rw [hlam_eq] at h6
    refine (le_of_eq (by norm_num)).trans h6
  · have h7 := secondOrder_multiStepSuccessProb_ge hh hlam hH hnorm
      (by norm_num : (0 : ℝ) ≤ 1) hN hψ₀
    rw [hlam_eq] at h7
    refine (le_of_eq (by norm_num)).trans h7
  · have h8 := unitaryKicks_zeno_error_bound hh hlam hH hnorm (by norm_num : (0 : ℝ) ≤ 1) hN
    rw [hlam_eq] at h8 ⊢
    simpa [Complex.ofReal_one] using h8.trans_eq (by norm_num)
  · exact rankOne_perp_hamiltonian_eq witnessWeights2 witnessH2
      complement_ancillaProj_witnessWeights2
  · exact partialTraceRight_zenoPostSelectState_eq_qdrift hh witnessH2 (1 / 100) witnessPsi0
  · have h11 := qdrift_diamondDistance_le hh hlam hH hnorm 1 hN
    rw [hlam_eq] at h11
    simpa [one_div] using h11.trans_eq (by norm_num)

/-! ### Formalization-Note Counterexamples -/

/-- Concrete `L = 3` (`Fin 3`) witness for the Appendix D (`lines 654–662`) rank-1 formalization
note: with uniform positive weights `h = (1, 1, 1)`, the complementary ancilla projector `1 - P`
has trace `2` and cannot equal `|φ⊥⟩⟨φ⊥|` for any ancilla vector `φ⊥ ∈ ℂ³`. -/
theorem witness_complementProj_ne_pureState_fin3 (φperp : EuclideanSpace ℂ (Fin 3)) :
    (1 : Matrix (Fin 3) (Fin 3) ℂ) - ancillaProj (fun _ : Fin 3 => (1 : ℝ)) ≠
      Cslib.Quantum.pureState φperp := by
  refine complementProj_ne_pureState_of_three_le_card
    (fun _ => zero_le_one) ?_ (by simp) φperp
  rw [totalWeight_eq_sum]
  simp

/-- Concrete counterexample for the Appendix B.2 (`main.tex:428`) displayed quote
`(P e^{-i H t} P)^N` (missing the `1/N` scaling factor present in Eq. `eq:ZenoLimit` and line 433):
for `n = Fin 1`, `P = 1` (orthogonal projection), `H = 1` (Hermitian), `t = π`, and `N = 2`,
the unscaled iterate `(P e^{-i H t} P)^N = 1` differs from `e^{-i P H P t} P = -1` by norm `2`. -/
theorem counterexample_appendixB2_unscaled_time :
    ∃ (P H : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ) (N : ℕ),
      H.IsHermitian ∧ IsOrthogonalProj P ∧ 0 < N ∧
      ‖(P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * P) ^ N -
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • (P * H * P)) * P‖ = 2 := by
  refine ⟨1, 1, Real.pi, 2, Matrix.isHermitian_one,
    (isOrthogonalProj_iff 1).mpr ⟨Matrix.isHermitian_one, Matrix.mul_one 1⟩, by norm_num, ?_⟩
  have hexp_one : ∀ z : ℂ, NormedSpace.exp (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Complex.exp z • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro z
    have hsumL : HasSum
        (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ^ k)
        (NormedSpace.exp (z • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    have hsumR : HasSum
        (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (Complex.exp z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      let f : ℂ →L[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun c => c • (1 : Matrix (Fin 1) (Fin 1) ℂ)
            map_add' := fun a b => add_smul a b _
            map_smul' := fun a b => by simp [smul_smul] }
      have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) z).map f f.continuous
      rw [← Complex.exp_eq_exp_ℂ] at h
      refine h.congr_fun fun k => ?_
      change ((k.factorial : ℂ)⁻¹ * z ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        ((NormedSpace.expSeries ℂ ℂ k) (fun _ => z)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul]
    have hsumL' : HasSum
        (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (NormedSpace.exp (z • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
      refine hsumL.congr_fun fun k => ?_
      rw [smul_pow, one_pow, smul_smul]
    exact hsumL'.unique hsumR
  have hexp_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  simp only [Matrix.one_mul, Matrix.mul_one, hexp_one, hexp_pi, neg_one_smul]
  have hsq : (-(1 : Matrix (Fin 1) (Fin 1) ℂ)) ^ 2 = 1 := by simp [sq]
  rw [hsq, sub_neg_eq_add, ← two_smul ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ), norm_smul]
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by simp)
  rw [h1]
  norm_num

end Papers.arxiv_2405_13589
