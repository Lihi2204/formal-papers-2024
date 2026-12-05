module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Hofer-Szabó, Szilárd Szalay,
   "Noncommuting common causes revisited", arXiv:2411.05468 (v1),
   https://arxiv.org/abs/2411.05468v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_05468.TwoQubit

/-!
# Canonical Two-Qubit Space and Shared Common-Cause Families

This module defines the canonical two-qubit Hilbert space `TwoQubitSpace = Qubit ⊗[ℂ] Qubit`
(`Qubit = EuclideanSpace ℂ (Fin 2)`), its computational and Hadamard (`|+⟩, |-⟩`) kets, standard
local events `stdEventA`, `stdEventB`, the maximally entangled Bell state vector `bell0Vec`,
general 4-vector atomic-partition and rank-two coarse-graining criteria, and
the shared two-qubit vector and projection families used across Sections 3.2, 4.2, and 5.2 of
Gábor Hofer-Szabó and Szilárd Szalay, *Noncommuting common causes revisited* (`arXiv:2411.05468v1`):
`ccsClassVec`, `ccsGaborVec`, `ccsClassUVec`, `ccsTwistVec`, `ccsBellVec`, `ccsHyperVec`,
`ccsNtratVec`, `ccsNtratUVec`, `ccs22Ntrat`, and `ccs22NtratU`.

## Main declarations

* `Papers.arxiv_2411_05468.Qubit`, `Papers.arxiv_2411_05468.TwoQubitSpace`,
  `Papers.arxiv_2411_05468.stdQubitBasis`, `Papers.arxiv_2411_05468.stdTwoQubitBasis`,
  `Papers.arxiv_2411_05468.qubitKet0`, `Papers.arxiv_2411_05468.qubitKet1`,
  `Papers.arxiv_2411_05468.qubitKetPlus`, `Papers.arxiv_2411_05468.qubitKetMinus`,
  `Papers.arxiv_2411_05468.stdEventA`, `Papers.arxiv_2411_05468.stdEventB`,
  `Papers.arxiv_2411_05468.mkTwoQubitVec`, `Papers.arxiv_2411_05468.bell0Vec`.
* `Papers.arxiv_2411_05468.orthonormal_fin4_of_upper`,
  `Papers.arxiv_2411_05468.isAtomicPartition_of_orthonormal_fin4`,
  `Papers.arxiv_2411_05468.isPartition_pair_of_fin4`.
* `Papers.arxiv_2411_05468.ccsClassVec`, `Papers.arxiv_2411_05468.ccsGaborVec`,
  `Papers.arxiv_2411_05468.ccsClassUVec`, `Papers.arxiv_2411_05468.ccsTwistVec`,
  `Papers.arxiv_2411_05468.ccsBellVec`, `Papers.arxiv_2411_05468.ccsHyperVec`,
  `Papers.arxiv_2411_05468.ccsNtratVec`, `Papers.arxiv_2411_05468.ccsNtratUVec`,
  `Papers.arxiv_2411_05468.ccs22Ntrat`, `Papers.arxiv_2411_05468.ccs22NtratU`, together with
  their evaluation, unit-norm, and partition theorems.

## Source correspondence

* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{sec:prob.2x2}`, `\label{sec:CCSprod.examples}`
  (`\label{eq:CCSclass}`–`\label{eq:CCS22ntratU}`).

## Formalization Notes

None in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace TensorProduct

namespace Papers.arxiv_2411_05468

/-- Canonical single-qubit Hilbert space `ℂ² = EuclideanSpace ℂ (Fin 2)`. -/
abbrev Qubit := EuclideanSpace ℂ (Fin 2)

/-- Canonical two-qubit Hilbert space `Qubit ⊗[ℂ] Qubit`. -/
abbrev TwoQubitSpace := Qubit ⊗[ℂ] Qubit

/-- Computational basis `{|0⟩, |1⟩}` of `Qubit`. -/
noncomputable def stdQubitBasis : OrthonormalBasis (Fin 2) ℂ Qubit :=
  EuclideanSpace.basisFun (Fin 2) ℂ

lemma stdQubitBasis_def : stdQubitBasis = EuclideanSpace.basisFun (Fin 2) ℂ := by rfl

/-- Computational basis `{|00⟩, |01⟩, |10⟩, |11⟩}` of `TwoQubitSpace`. -/
noncomputable def stdTwoQubitBasis : OrthonormalBasis (Fin 2 × Fin 2) ℂ TwoQubitSpace :=
  twoQubitBasis stdQubitBasis stdQubitBasis

lemma stdTwoQubitBasis_def : stdTwoQubitBasis = twoQubitBasis stdQubitBasis stdQubitBasis := by rfl

@[simp]
lemma stdTwoQubitBasis_apply (ij : Fin 2 × Fin 2) :
    stdTwoQubitBasis ij = stdQubitBasis ij.1 ⊗ₜ[ℂ] stdQubitBasis ij.2 := by
  rw [stdTwoQubitBasis_def, twoQubitBasis_apply]

/-- Dimension `dim_ℂ(TwoQubitSpace) = 4`. -/
theorem finrank_twoQubitSpace : Module.finrank ℂ TwoQubitSpace = 4 := by
  rw [Module.finrank_eq_card_basis stdTwoQubitBasis.toBasis]
  decide

/-- Qubit computational ket `|0⟩`. -/
noncomputable def qubitKet0 : Qubit := stdQubitBasis 0

lemma qubitKet0_def : qubitKet0 = stdQubitBasis 0 := by rfl

/-- Qubit computational ket `|1⟩`. -/
noncomputable def qubitKet1 : Qubit := stdQubitBasis 1

lemma qubitKet1_def : qubitKet1 = stdQubitBasis 1 := by rfl

/-- Qubit plus ket `|+⟩ := (|0⟩ + |1⟩) / √2` (`L940`). -/
noncomputable def qubitKetPlus : Qubit :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (qubitKet0 + qubitKet1)

lemma qubitKetPlus_def : qubitKetPlus = ((Real.sqrt 2 : ℂ)⁻¹) • (qubitKet0 + qubitKet1) := by rfl

/-- Qubit minus ket `|-⟩ := (-|0⟩ + |1⟩) / √2` (`L940`). -/
noncomputable def qubitKetMinus : Qubit :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (-qubitKet0 + qubitKet1)

lemma qubitKetMinus_def : qubitKetMinus = ((Real.sqrt 2 : ℂ)⁻¹) • (-qubitKet0 + qubitKet1) := by
  rfl

/-- Standard two-qubit event `A = |0⟩⟨0| ⊗ I`. -/
noncomputable def stdEventA : TwoQubitSpace →L[ℂ] TwoQubitSpace :=
  twoQubitLeftEvent stdQubitBasis stdQubitBasis

@[simp]
lemma stdEventA_def : stdEventA = twoQubitLeftEvent stdQubitBasis stdQubitBasis := by rfl

/-- Standard two-qubit event `B = I ⊗ |0⟩⟨0|`. -/
noncomputable def stdEventB : TwoQubitSpace →L[ℂ] TwoQubitSpace :=
  twoQubitRightEvent stdQubitBasis stdQubitBasis

@[simp]
lemma stdEventB_def : stdEventB = twoQubitRightEvent stdQubitBasis stdQubitBasis := by rfl

/-- `stdEventA` is a projection. -/
theorem isStarProjection_stdEventA : IsStarProjection stdEventA :=
  isStarProjection_twoQubitLeftEvent stdQubitBasis stdQubitBasis

/-- `stdEventB` is a projection. -/
theorem isStarProjection_stdEventB : IsStarProjection stdEventB :=
  isStarProjection_twoQubitRightEvent stdQubitBasis stdQubitBasis

/-- `stdEventA` and `stdEventB` commute. -/
theorem commute_stdEvents : Commute stdEventA stdEventB :=
  commute_twoQubitEvents stdQubitBasis stdQubitBasis

/-- Shorthand constructor `c00 |00⟩ + c01 |01⟩ + c10 |10⟩ + c11 |11⟩` on `TwoQubitSpace`. -/
noncomputable def mkTwoQubitVec (c00 c01 c10 c11 : ℂ) : TwoQubitSpace :=
  twoQubitVec stdQubitBasis stdQubitBasis c00 c01 c10 c11

@[simp]
lemma mkTwoQubitVec_def (c00 c01 c10 c11 : ℂ) :
    mkTwoQubitVec c00 c01 c10 c11 =
      twoQubitVec stdQubitBasis stdQubitBasis c00 c01 c10 c11 := by rfl

/-- Scalar multiplication on `mkTwoQubitVec` acts componentwise. -/
theorem smul_mkTwoQubitVec (a c00 c01 c10 c11 : ℂ) :
    a • mkTwoQubitVec c00 c01 c10 c11 =
      mkTwoQubitVec (a * c00) (a * c01) (a * c10) (a * c11) := by
  simp only [mkTwoQubitVec_def, twoQubitVec_def, smul_add, smul_smul]

/-- Addition on `mkTwoQubitVec` acts componentwise. -/
theorem add_mkTwoQubitVec (a00 a01 a10 a11 b00 b01 b10 b11 : ℂ) :
    mkTwoQubitVec a00 a01 a10 a11 + mkTwoQubitVec b00 b01 b10 b11 =
      mkTwoQubitVec (a00 + b00) (a01 + b01) (a10 + b10) (a11 + b11) := by
  simp only [mkTwoQubitVec_def, twoQubitVec_def, add_smul]
  abel

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, h2, one_div]

/-- Expansion `|+⟩ ⊗ |+⟩ = (|00⟩ + |01⟩ + |10⟩ + |11⟩) / 2`. -/
theorem qubitKetPlus_tmul_qubitKetPlus :
    qubitKetPlus ⊗ₜ[ℂ] qubitKetPlus = mkTwoQubitVec (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  rw [eq_twoQubitVec stdQubitBasis stdQubitBasis (qubitKetPlus ⊗ₜ[ℂ] qubitKetPlus),
    mkTwoQubitVec_def]
  congr 1 <;> simp [qubitKetPlus_def, qubitKet0_def, qubitKet1_def, inner_add_right,
    inner_smul_right, stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), inv_sqrt_two_mul_self]

/-- Expansion `|+⟩ ⊗ |-⟩ = (-|00⟩ + |01⟩ - |10⟩ + |11⟩) / 2`. -/
theorem qubitKetPlus_tmul_qubitKetMinus :
    qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus = mkTwoQubitVec (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) := by
  rw [eq_twoQubitVec stdQubitBasis stdQubitBasis (qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus),
    mkTwoQubitVec_def]
  congr 1 <;> simp [qubitKetPlus_def, qubitKetMinus_def, qubitKet0_def, qubitKet1_def,
    inner_add_right, inner_smul_right, stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), inv_sqrt_two_mul_self] <;> ring

/-- Expansion `|-⟩ ⊗ |+⟩ = (-|00⟩ - |01⟩ + |10⟩ + |11⟩) / 2`. -/
theorem qubitKetMinus_tmul_qubitKetPlus :
    qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus = mkTwoQubitVec (-1 / 2) (-1 / 2) (1 / 2) (1 / 2) := by
  rw [eq_twoQubitVec stdQubitBasis stdQubitBasis (qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus),
    mkTwoQubitVec_def]
  congr 1 <;> simp [qubitKetPlus_def, qubitKetMinus_def, qubitKet0_def, qubitKet1_def,
    inner_add_right, inner_smul_right, stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), inv_sqrt_two_mul_self] <;> ring

/-- Expansion `|-⟩ ⊗ |-⟩ = (|00⟩ - |01⟩ - |10⟩ + |11⟩) / 2`. -/
theorem qubitKetMinus_tmul_qubitKetMinus :
    qubitKetMinus ⊗ₜ[ℂ] qubitKetMinus = mkTwoQubitVec (1 / 2) (-1 / 2) (-1 / 2) (1 / 2) := by
  rw [eq_twoQubitVec stdQubitBasis stdQubitBasis (qubitKetMinus ⊗ₜ[ℂ] qubitKetMinus),
    mkTwoQubitVec_def]
  congr 1 <;> simp [qubitKetMinus_def, qubitKet0_def, qubitKet1_def, inner_add_right,
    inner_smul_right, stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), inv_sqrt_two_mul_self] <;> ring

/-- Orthonormality criterion on `Fin 4` from squared norms and the 6 upper-triangular inner
products. -/
theorem orthonormal_fin4_of_upper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {γ : Fin 4 → H} (hnorm : ∀ k, ‖γ k‖ ^ 2 = 1)
    (h01 : ⟪γ 0, γ 1⟫_ℂ = 0) (h02 : ⟪γ 0, γ 2⟫_ℂ = 0) (h03 : ⟪γ 0, γ 3⟫_ℂ = 0)
    (h12 : ⟪γ 1, γ 2⟫_ℂ = 0) (h13 : ⟪γ 1, γ 3⟫_ℂ = 0) (h23 : ⟪γ 2, γ 3⟫_ℂ = 0) :
    Orthonormal ℂ γ := by
  refine ⟨fun k ↦ ?_, fun {i j} hij ↦ ?_⟩
  · nlinarith [hnorm k, norm_nonneg (γ k)]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h03
    · exact inner_eq_zero_symm.mp h01
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · exact inner_eq_zero_symm.mp h02
    · exact inner_eq_zero_symm.mp h12
    · exact absurd rfl hij
    · exact h23
    · exact inner_eq_zero_symm.mp h03
    · exact inner_eq_zero_symm.mp h13
    · exact inner_eq_zero_symm.mp h23
    · exact absurd rfl hij

/-- Any orthonormal 4-tuple in `TwoQubitSpace` forms an `OrthonormalBasis (Fin 4) ℂ TwoQubitSpace`.
-/
noncomputable def orthonormalBasisOfOrthonormalFin4 {γ : Fin 4 → TwoQubitSpace}
    (hon : Orthonormal ℂ γ) : OrthonormalBasis (Fin 4) ℂ TwoQubitSpace :=
  OrthonormalBasis.mk hon <| le_of_eq
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [finrank_twoQubitSpace]; decide)).symm

@[simp]
lemma orthonormalBasisOfOrthonormalFin4_apply {γ : Fin 4 → TwoQubitSpace}
    (hon : Orthonormal ℂ γ) (k : Fin 4) :
    orthonormalBasisOfOrthonormalFin4 hon k = γ k := by
  rw [orthonormalBasisOfOrthonormalFin4, OrthonormalBasis.coe_mk]

/-- Any orthonormal 4-tuple in `TwoQubitSpace` induces an atomic partition
`fun k ↦ projVec (γ k)`. -/
theorem isAtomicPartition_of_orthonormal_fin4 {γ : Fin 4 → TwoQubitSpace}
    (hon : Orthonormal ℂ γ) : IsAtomicPartition (fun k ↦ projVec (γ k)) := by
  simpa using isAtomicPartition_orthonormalBasis (orthonormalBasisOfOrthonormalFin4 hon)

/-- Coarse-graining a 4-element projection partition `P` into `(P 0 + P 1, P 2 + P 3)` yields a
2-element projection partition. -/
theorem isPartition_pair_of_fin4 {N : Type*} [CStarAlgebra N] {P : Fin 4 → N}
    (hP : IsPartition P) :
    IsPartition (fun | (0 : Fin 2) => P 0 + P 1 | 1 => P 2 + P 3) := by
  rcases isPartition_iff.mp hP with ⟨hproj, horth, hsum⟩
  rw [isPartition_iff]
  have add_proj {i j : Fin 4} (hij : i ≠ j) : IsStarProjection (P i + P j) := by
    refine ⟨?_, (hproj i).isSelfAdjoint.add (hproj j).isSelfAdjoint⟩
    rw [IsIdempotentElem, mul_add, add_mul, add_mul, (hproj i).isIdempotentElem.eq,
      (hproj j).isIdempotentElem.eq, horth hij, horth hij.symm, add_zero, zero_add]
  refine ⟨fun k ↦ ?_, fun {i j} hij ↦ ?_, ?_⟩
  · fin_cases k
    · exact add_proj (by decide)
    · exact add_proj (by decide)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp only
      rw [mul_add, add_mul, add_mul, horth (by decide), horth (by decide), horth (by decide),
        horth (by decide)]
      simp
    · dsimp only
      rw [mul_add, add_mul, add_mul, horth (by decide), horth (by decide), horth (by decide),
        horth (by decide)]
      simp
    · exact absurd rfl hij
  · rw [Fin.sum_univ_two]
    dsimp only
    rw [Fin.sum_univ_four] at hsum
    rw [← add_assoc, ← hsum]

/-- Maximally entangled Bell state vector `|ψ⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bell0Vec : TwoQubitSpace :=
  mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹) 0 0 ((Real.sqrt 2 : ℂ)⁻¹)

lemma bell0Vec_def :
    bell0Vec = mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹) 0 0 ((Real.sqrt 2 : ℂ)⁻¹) := by rfl

/-- `bell0Vec` has unit norm. -/
theorem norm_bell0Vec : ‖bell0Vec‖ = 1 := by
  have hsq : ‖bell0Vec‖ ^ 2 = 1 := by
    rw [bell0Vec_def, mkTwoQubitVec_def, norm_sq_twoQubitVec]
    simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), norm_zero,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg bell0Vec]

/-- Classical computational-basis vector family `\label{eq:CCSclass}` (`L912–916`). -/
noncomputable def ccsClassVec : Fin 4 → TwoQubitSpace
  | 0 => mkTwoQubitVec 1 0 0 0
  | 1 => mkTwoQubitVec 0 1 0 0
  | 2 => mkTwoQubitVec 0 0 1 0
  | 3 => mkTwoQubitVec 0 0 0 1

@[simp] lemma ccsClassVec_0 : ccsClassVec 0 = mkTwoQubitVec 1 0 0 0 := by rfl
@[simp] lemma ccsClassVec_1 : ccsClassVec 1 = mkTwoQubitVec 0 1 0 0 := by rfl
@[simp] lemma ccsClassVec_2 : ccsClassVec 2 = mkTwoQubitVec 0 0 1 0 := by rfl
@[simp] lemma ccsClassVec_3 : ccsClassVec 3 = mkTwoQubitVec 0 0 0 1 := by rfl

/-- `ccsClassVec` is orthonormal. -/
theorem orthonormal_ccsClassVec : Orthonormal ℂ ccsClassVec := by
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k <;> simp [norm_sq_twoQubitVec]
  all_goals simp [inner_twoQubitVec]

/-- `ccsClassVec` defines an atomic partition. -/
theorem isAtomicPartition_ccsClassVec : IsAtomicPartition (fun k ↦ projVec (ccsClassVec k)) :=
  isAtomicPartition_of_orthonormal_fin4 orthonormal_ccsClassVec

/-- Plus-minus product vector family `\label{eq:CCSGabor}` (`L924–929`). -/
noncomputable def ccsGaborVec : Fin 4 → TwoQubitSpace
  | 0 => mkTwoQubitVec (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  | 1 => mkTwoQubitVec (-1 / 2) (1 / 2) (-1 / 2) (1 / 2)
  | 2 => mkTwoQubitVec (-1 / 2) (-1 / 2) (1 / 2) (1 / 2)
  | 3 => mkTwoQubitVec (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)

@[simp] lemma ccsGaborVec_0 : ccsGaborVec 0 = mkTwoQubitVec (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  rfl
@[simp] lemma ccsGaborVec_1 :
    ccsGaborVec 1 = mkTwoQubitVec (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) := by rfl
@[simp] lemma ccsGaborVec_2 :
    ccsGaborVec 2 = mkTwoQubitVec (-1 / 2) (-1 / 2) (1 / 2) (1 / 2) := by rfl
@[simp] lemma ccsGaborVec_3 :
    ccsGaborVec 3 = mkTwoQubitVec (1 / 2) (-1 / 2) (-1 / 2) (1 / 2) := by rfl

/-- `ccsGaborVec` is orthonormal. -/
theorem orthonormal_ccsGaborVec : Orthonormal ℂ ccsGaborVec := by
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k <;> simp [norm_sq_twoQubitVec] <;> norm_num
  all_goals simp [inner_twoQubitVec]; norm_num

/-- `ccsGaborVec` defines an atomic partition. -/
theorem isAtomicPartition_ccsGaborVec : IsAtomicPartition (fun k ↦ projVec (ccsGaborVec k)) :=
  isAtomicPartition_of_orthonormal_fin4 orthonormal_ccsGaborVec

/-- Locally rotated product vector family `\label{eq:CCSclassU}` (`L950–960`). -/
noncomputable def ccsClassUVec (θ : ℝ) : Fin 4 → TwoQubitSpace :=
  let c : ℂ := Real.cos (θ / 2)
  let s : ℂ := Real.sin (θ / 2)
  fun
  | 0 => mkTwoQubitVec (c * c) (c * s) (s * c) (s * s)
  | 1 => mkTwoQubitVec (-(c * s)) (c * c) (-(s * s)) (s * c)
  | 2 => mkTwoQubitVec (-(s * c)) (-(s * s)) (c * c) (c * s)
  | 3 => mkTwoQubitVec (s * s) (-(s * c)) (-(c * s)) (c * c)

lemma ccsClassUVec_0 (θ : ℝ) :
    ccsClassUVec θ 0 = mkTwoQubitVec (Real.cos (θ / 2) * Real.cos (θ / 2))
      (Real.cos (θ / 2) * Real.sin (θ / 2)) (Real.sin (θ / 2) * Real.cos (θ / 2))
      (Real.sin (θ / 2) * Real.sin (θ / 2)) := by rfl

lemma ccsClassUVec_1 (θ : ℝ) :
    ccsClassUVec θ 1 = mkTwoQubitVec (-(Real.cos (θ / 2) * Real.sin (θ / 2)))
      (Real.cos (θ / 2) * Real.cos (θ / 2)) (-(Real.sin (θ / 2) * Real.sin (θ / 2)))
      (Real.sin (θ / 2) * Real.cos (θ / 2)) := by rfl

lemma ccsClassUVec_2 (θ : ℝ) :
    ccsClassUVec θ 2 = mkTwoQubitVec (-(Real.sin (θ / 2) * Real.cos (θ / 2)))
      (-(Real.sin (θ / 2) * Real.sin (θ / 2))) (Real.cos (θ / 2) * Real.cos (θ / 2))
      (Real.cos (θ / 2) * Real.sin (θ / 2)) := by rfl

lemma ccsClassUVec_3 (θ : ℝ) :
    ccsClassUVec θ 3 = mkTwoQubitVec (Real.sin (θ / 2) * Real.sin (θ / 2))
      (-(Real.sin (θ / 2) * Real.cos (θ / 2))) (-(Real.cos (θ / 2) * Real.sin (θ / 2)))
      (Real.cos (θ / 2) * Real.cos (θ / 2)) := by rfl

/-- `ccsClassUVec θ` is orthonormal for every `θ : ℝ`. -/
theorem orthonormal_ccsClassUVec (θ : ℝ) : Orthonormal ℂ (ccsClassUVec θ) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsClassUVec_0, ccsClassUVec_1,
        ccsClassUVec_2, ccsClassUVec_3, mkTwoQubitVec_def, norm_sq_twoQubitVec, norm_neg,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] <;>
      linear_combination (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 + 1) * hcs
  all_goals
    simp only [ccsClassUVec_0, ccsClassUVec_1, ccsClassUVec_2, ccsClassUVec_3, mkTwoQubitVec_def,
      inner_twoQubitVec, RCLike.star_def, map_neg, map_mul, Complex.conj_ofReal]
    ring

/-- `ccsClassUVec θ` defines an atomic partition. -/
theorem isAtomicPartition_ccsClassUVec (θ : ℝ) :
    IsAtomicPartition (fun k ↦ projVec (ccsClassUVec θ k)) :=
  isAtomicPartition_of_orthonormal_fin4 (orthonormal_ccsClassUVec θ)

/-- Diagonal-unitary twisted vector family `\label{eq:CCStwist}` (`L979–989`). -/
noncomputable def ccsTwistVec (θ : ℝ) : Fin 4 → TwoQubitSpace :=
  let c : ℂ := Real.cos (θ / 2)
  let s : ℂ := Real.sin (θ / 2)
  fun
  | 0 => mkTwoQubitVec (c * c) (c * s) (s * c) (-(s * s))
  | 1 => mkTwoQubitVec (-(c * s)) (c * c) (-(s * s)) (-(s * c))
  | 2 => mkTwoQubitVec (-(s * c)) (-(s * s)) (c * c) (-(c * s))
  | 3 => mkTwoQubitVec (s * s) (-(s * c)) (-(c * s)) (-(c * c))

lemma ccsTwistVec_0 (θ : ℝ) :
    ccsTwistVec θ 0 = mkTwoQubitVec (Real.cos (θ / 2) * Real.cos (θ / 2))
      (Real.cos (θ / 2) * Real.sin (θ / 2)) (Real.sin (θ / 2) * Real.cos (θ / 2))
      (-(Real.sin (θ / 2) * Real.sin (θ / 2))) := by rfl

lemma ccsTwistVec_1 (θ : ℝ) :
    ccsTwistVec θ 1 = mkTwoQubitVec (-(Real.cos (θ / 2) * Real.sin (θ / 2)))
      (Real.cos (θ / 2) * Real.cos (θ / 2)) (-(Real.sin (θ / 2) * Real.sin (θ / 2)))
      (-(Real.sin (θ / 2) * Real.cos (θ / 2))) := by rfl

lemma ccsTwistVec_2 (θ : ℝ) :
    ccsTwistVec θ 2 = mkTwoQubitVec (-(Real.sin (θ / 2) * Real.cos (θ / 2)))
      (-(Real.sin (θ / 2) * Real.sin (θ / 2))) (Real.cos (θ / 2) * Real.cos (θ / 2))
      (-(Real.cos (θ / 2) * Real.sin (θ / 2))) := by rfl

lemma ccsTwistVec_3 (θ : ℝ) :
    ccsTwistVec θ 3 = mkTwoQubitVec (Real.sin (θ / 2) * Real.sin (θ / 2))
      (-(Real.sin (θ / 2) * Real.cos (θ / 2))) (-(Real.cos (θ / 2) * Real.sin (θ / 2)))
      (-(Real.cos (θ / 2) * Real.cos (θ / 2))) := by rfl

/-- `ccsTwistVec θ` is orthonormal for every `θ : ℝ`. -/
theorem orthonormal_ccsTwistVec (θ : ℝ) : Orthonormal ℂ (ccsTwistVec θ) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsTwistVec_0, ccsTwistVec_1,
        ccsTwistVec_2, ccsTwistVec_3, mkTwoQubitVec_def, norm_sq_twoQubitVec, norm_neg,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] <;>
      linear_combination (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 + 1) * hcs
  all_goals
    simp only [ccsTwistVec_0, ccsTwistVec_1, ccsTwistVec_2, ccsTwistVec_3, mkTwoQubitVec_def,
      inner_twoQubitVec, RCLike.star_def, map_neg, map_mul, Complex.conj_ofReal]
    ring

/-- `ccsTwistVec θ` defines an atomic partition. -/
theorem isAtomicPartition_ccsTwistVec (θ : ℝ) :
    IsAtomicPartition (fun k ↦ projVec (ccsTwistVec θ k)) :=
  isAtomicPartition_of_orthonormal_fin4 (orthonormal_ccsTwistVec θ)

/-- Bell-like weakly trivial nonproduct vector family `\label{eq:CCSBell}` (`L1008–1014`). -/
noncomputable def ccsBellVec (θ : ℝ) : Fin 4 → TwoQubitSpace :=
  let c : ℂ := Real.cos (θ / 2) / Real.sqrt 2
  let s : ℂ := Real.sin (θ / 2) / Real.sqrt 2
  fun
  | 0 => mkTwoQubitVec c c (-s) s
  | 1 => mkTwoQubitVec (-c) c s s
  | 2 => mkTwoQubitVec (-s) s (-c) (-c)
  | 3 => mkTwoQubitVec s s c (-c)

lemma ccsBellVec_0 (θ : ℝ) :
    ccsBellVec θ 0 = mkTwoQubitVec (Real.cos (θ / 2) / Real.sqrt 2)
      (Real.cos (θ / 2) / Real.sqrt 2) (-(Real.sin (θ / 2) / Real.sqrt 2))
      (Real.sin (θ / 2) / Real.sqrt 2) := by rfl

lemma ccsBellVec_1 (θ : ℝ) :
    ccsBellVec θ 1 = mkTwoQubitVec (-(Real.cos (θ / 2) / Real.sqrt 2))
      (Real.cos (θ / 2) / Real.sqrt 2) (Real.sin (θ / 2) / Real.sqrt 2)
      (Real.sin (θ / 2) / Real.sqrt 2) := by rfl

lemma ccsBellVec_2 (θ : ℝ) :
    ccsBellVec θ 2 = mkTwoQubitVec (-(Real.sin (θ / 2) / Real.sqrt 2))
      (Real.sin (θ / 2) / Real.sqrt 2) (-(Real.cos (θ / 2) / Real.sqrt 2))
      (-(Real.cos (θ / 2) / Real.sqrt 2)) := by rfl

lemma ccsBellVec_3 (θ : ℝ) :
    ccsBellVec θ 3 = mkTwoQubitVec (Real.sin (θ / 2) / Real.sqrt 2)
      (Real.sin (θ / 2) / Real.sqrt 2) (Real.cos (θ / 2) / Real.sqrt 2)
      (-(Real.cos (θ / 2) / Real.sqrt 2)) := by rfl

/-- `ccsBellVec θ` is orthonormal for every `θ : ℝ`. -/
theorem orthonormal_ccsBellVec (θ : ℝ) : Orthonormal ℂ (ccsBellVec θ) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsBellVec_0, ccsBellVec_1,
        ccsBellVec_2, ccsBellVec_3, mkTwoQubitVec_def, norm_sq_twoQubitVec, norm_neg,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      linarith
  all_goals
    simp only [ccsBellVec_0, ccsBellVec_1, ccsBellVec_2, ccsBellVec_3, mkTwoQubitVec_def,
      inner_twoQubitVec, RCLike.star_def, map_neg, map_div₀, Complex.conj_ofReal]
    ring

/-- `ccsBellVec θ` defines an atomic partition. -/
theorem isAtomicPartition_ccsBellVec (θ : ℝ) :
    IsAtomicPartition (fun k ↦ projVec (ccsBellVec θ k)) :=
  isAtomicPartition_of_orthonormal_fin4 (orthonormal_ccsBellVec θ)

/-- Positive normalization factor `(2(cosh ξ + cosh ζ))^{-1/2}` of `\label{eq:CCShyper}`. -/
noncomputable def ccsHyperNorm (ξ ζ : ℝ) : ℝ :=
  (Real.sqrt (2 * (Real.cosh ξ + Real.cosh ζ)))⁻¹

lemma ccsHyperNorm_def (ξ ζ : ℝ) :
    ccsHyperNorm ξ ζ = (Real.sqrt (2 * (Real.cosh ξ + Real.cosh ζ)))⁻¹ := by rfl

/-- Exponentially parametrized nonproduct vector family `\label{eq:CCShyper}` (`L1029–1037`). -/
noncomputable def ccsHyperVec (ξ ζ : ℝ) : Fin 4 → TwoQubitSpace :=
  let N : ℂ := ccsHyperNorm ξ ζ
  let eξp : ℂ := Real.exp (ξ / 2)
  let eξm : ℂ := Real.exp (-ξ / 2)
  let eζp : ℂ := Real.exp (ζ / 2)
  let eζm : ℂ := Real.exp (-ζ / 2)
  fun
  | 0 => mkTwoQubitVec (N * eξp) (N * eζp) (N * eζm) (-(N * eξm))
  | 1 => mkTwoQubitVec (N * eξm) (N * eζm) (-(N * eζp)) (N * eξp)
  | 2 => mkTwoQubitVec (N * eζp) (-(N * eξp)) (N * eξm) (N * eζm)
  | 3 => mkTwoQubitVec (-(N * eζm)) (N * eξm) (N * eξp) (N * eζp)

lemma ccsHyperVec_0 (ξ ζ : ℝ) :
    ccsHyperVec ξ ζ 0 = mkTwoQubitVec (ccsHyperNorm ξ ζ * Real.exp (ξ / 2))
      (ccsHyperNorm ξ ζ * Real.exp (ζ / 2)) (ccsHyperNorm ξ ζ * Real.exp (-ζ / 2))
      (-(ccsHyperNorm ξ ζ * Real.exp (-ξ / 2))) := by rfl

lemma ccsHyperVec_1 (ξ ζ : ℝ) :
    ccsHyperVec ξ ζ 1 = mkTwoQubitVec (ccsHyperNorm ξ ζ * Real.exp (-ξ / 2))
      (ccsHyperNorm ξ ζ * Real.exp (-ζ / 2)) (-(ccsHyperNorm ξ ζ * Real.exp (ζ / 2)))
      (ccsHyperNorm ξ ζ * Real.exp (ξ / 2)) := by rfl

lemma ccsHyperVec_2 (ξ ζ : ℝ) :
    ccsHyperVec ξ ζ 2 = mkTwoQubitVec (ccsHyperNorm ξ ζ * Real.exp (ζ / 2))
      (-(ccsHyperNorm ξ ζ * Real.exp (ξ / 2))) (ccsHyperNorm ξ ζ * Real.exp (-ξ / 2))
      (ccsHyperNorm ξ ζ * Real.exp (-ζ / 2)) := by rfl

lemma ccsHyperVec_3 (ξ ζ : ℝ) :
    ccsHyperVec ξ ζ 3 = mkTwoQubitVec (-(ccsHyperNorm ξ ζ * Real.exp (-ζ / 2)))
      (ccsHyperNorm ξ ζ * Real.exp (-ξ / 2)) (ccsHyperNorm ξ ζ * Real.exp (ξ / 2))
      (ccsHyperNorm ξ ζ * Real.exp (ζ / 2)) := by rfl

/-- `ccsHyperNorm ξ ζ` is strictly positive. -/
theorem ccsHyperNorm_pos (ξ ζ : ℝ) : 0 < ccsHyperNorm ξ ζ := by
  rw [ccsHyperNorm_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [Real.cosh_pos ξ, Real.cosh_pos ζ]))

/-- `ccsHyperVec ξ ζ` is orthonormal for all `ξ, ζ : ℝ`. -/
theorem orthonormal_ccsHyperVec (ξ ζ : ℝ) : Orthonormal ℂ (ccsHyperVec ξ ζ) := by
  have hden_pos : 0 < 2 * (Real.cosh ξ + Real.cosh ζ) := by
    linarith [Real.cosh_pos ξ, Real.cosh_pos ζ]
  have hexp_sum : Real.exp (ξ / 2) ^ 2 + Real.exp (-ξ / 2) ^ 2 +
      Real.exp (ζ / 2) ^ 2 + Real.exp (-ζ / 2) ^ 2 = 2 * (Real.cosh ξ + Real.cosh ζ) := by
    rw [sq, ← Real.exp_add, sq, ← Real.exp_add, sq, ← Real.exp_add, sq, ← Real.exp_add,
      Real.cosh_eq, Real.cosh_eq]
    ring_nf
  have hNsq : ccsHyperNorm ξ ζ ^ 2 = (2 * (Real.cosh ξ + Real.cosh ζ))⁻¹ := by
    rw [ccsHyperNorm_def, inv_pow, Real.sq_sqrt hden_pos.le]
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsHyperVec_0, ccsHyperVec_1,
        ccsHyperVec_2, ccsHyperVec_3, mkTwoQubitVec_def, norm_sq_twoQubitVec, norm_neg,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hNsq] <;>
      linear_combination (2 * (Real.cosh ξ + Real.cosh ζ))⁻¹ * hexp_sum +
        inv_mul_cancel₀ hden_pos.ne'
  all_goals
    simp only [ccsHyperVec_0, ccsHyperVec_1, ccsHyperVec_2, ccsHyperVec_3, mkTwoQubitVec_def,
      inner_twoQubitVec, RCLike.star_def, map_neg, map_mul, Complex.conj_ofReal]
    ring

/-- `ccsHyperVec ξ ζ` defines an atomic partition. -/
theorem isAtomicPartition_ccsHyperVec (ξ ζ : ℝ) :
    IsAtomicPartition (fun k ↦ projVec (ccsHyperVec ξ ζ k)) :=
  isAtomicPartition_of_orthonormal_fin4 (orthonormal_ccsHyperVec ξ ζ)

/-- Nontrivial atomic vector family `\label{eq:CCSntrat}` (`L1061–1067`). -/
noncomputable def ccsNtratVec (θ : ℝ) : Fin 4 → TwoQubitSpace :=
  let c : ℂ := Real.cos (θ / 2)
  let s : ℂ := Real.sin (θ / 2)
  fun
  | 0 => mkTwoQubitVec 1 0 0 0
  | 1 => mkTwoQubitVec 0 c s 0
  | 2 => mkTwoQubitVec 0 (-s) c 0
  | 3 => mkTwoQubitVec 0 0 0 1

@[simp] lemma ccsNtratVec_0 (θ : ℝ) : ccsNtratVec θ 0 = mkTwoQubitVec 1 0 0 0 := by rfl
lemma ccsNtratVec_1 (θ : ℝ) :
    ccsNtratVec θ 1 = mkTwoQubitVec 0 (Real.cos (θ / 2)) (Real.sin (θ / 2)) 0 := by rfl
lemma ccsNtratVec_2 (θ : ℝ) :
    ccsNtratVec θ 2 = mkTwoQubitVec 0 (-(Real.sin (θ / 2))) (Real.cos (θ / 2)) 0 := by rfl
@[simp] lemma ccsNtratVec_3 (θ : ℝ) : ccsNtratVec θ 3 = mkTwoQubitVec 0 0 0 1 := by rfl

/-- `ccsNtratVec θ` is orthonormal for every `θ : ℝ`. -/
theorem orthonormal_ccsNtratVec (θ : ℝ) : Orthonormal ℂ (ccsNtratVec θ) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k
    · simp [norm_sq_twoQubitVec]
    · simp only [Fin.mk_one, ccsNtratVec_1, mkTwoQubitVec_def, norm_sq_twoQubitVec, norm_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]; linarith
    · simp only [Fin.reduceFinMk, ccsNtratVec_2, mkTwoQubitVec_def, norm_sq_twoQubitVec, norm_zero,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]; linarith
    · simp [norm_sq_twoQubitVec]
  · simp [ccsNtratVec_1, inner_twoQubitVec]
  · simp [ccsNtratVec_2, inner_twoQubitVec]
  · simp [inner_twoQubitVec]
  · simp only [ccsNtratVec_1, ccsNtratVec_2, mkTwoQubitVec_def, inner_twoQubitVec,
      RCLike.star_def, map_zero, Complex.conj_ofReal]; ring
  · simp [ccsNtratVec_1, inner_twoQubitVec]
  · simp [ccsNtratVec_2, inner_twoQubitVec]

/-- `ccsNtratVec θ` defines an atomic partition. -/
theorem isAtomicPartition_ccsNtratVec (θ : ℝ) :
    IsAtomicPartition (fun k ↦ projVec (ccsNtratVec θ k)) :=
  isAtomicPartition_of_orthonormal_fin4 (orthonormal_ccsNtratVec θ)

/-- Locally rotated nontrivial atomic vector family `\label{eq:CCSntratU}` (`L1091–1097`). -/
noncomputable def ccsNtratUVec (θ : ℝ) : Fin 4 → TwoQubitSpace :=
  let c : ℂ := Real.cos (θ / 2)
  let s : ℂ := Real.sin (θ / 2)
  fun
  | 0 => qubitKetPlus ⊗ₜ[ℂ] qubitKetPlus
  | 1 => c • (qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus) + s • (qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus)
  | 2 => (-s) • (qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus) + c • (qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus)
  | 3 => qubitKetMinus ⊗ₜ[ℂ] qubitKetMinus

lemma ccsNtratUVec_0 (θ : ℝ) : ccsNtratUVec θ 0 = qubitKetPlus ⊗ₜ[ℂ] qubitKetPlus := by rfl

lemma ccsNtratUVec_1 (θ : ℝ) :
    ccsNtratUVec θ 1 = (Real.cos (θ / 2) : ℂ) • (qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus) +
      (Real.sin (θ / 2) : ℂ) • (qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus) := by rfl

lemma ccsNtratUVec_2 (θ : ℝ) :
    ccsNtratUVec θ 2 = (-(Real.sin (θ / 2) : ℂ)) • (qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus) +
      (Real.cos (θ / 2) : ℂ) • (qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus) := by rfl

lemma ccsNtratUVec_3 (θ : ℝ) : ccsNtratUVec θ 3 = qubitKetMinus ⊗ₜ[ℂ] qubitKetMinus := by rfl

/-- Computational-basis expansion of `ccsNtratUVec θ 1`. -/
theorem ccsNtratUVec_1_eq_mk (θ : ℝ) :
    ccsNtratUVec θ 1 = mkTwoQubitVec
      ((-(Real.cos (θ / 2) + Real.sin (θ / 2)) / 2 : ℝ))
      (((Real.cos (θ / 2) - Real.sin (θ / 2)) / 2 : ℝ))
      (((-Real.cos (θ / 2) + Real.sin (θ / 2)) / 2 : ℝ))
      (((Real.cos (θ / 2) + Real.sin (θ / 2)) / 2 : ℝ)) := by
  rw [ccsNtratUVec_1, qubitKetPlus_tmul_qubitKetMinus, qubitKetMinus_tmul_qubitKetPlus,
    smul_mkTwoQubitVec, smul_mkTwoQubitVec, add_mkTwoQubitVec]
  congr 1 <;> push_cast <;> ring

/-- Computational-basis expansion of `ccsNtratUVec θ 2`. -/
theorem ccsNtratUVec_2_eq_mk (θ : ℝ) :
    ccsNtratUVec θ 2 = mkTwoQubitVec
      (((Real.sin (θ / 2) - Real.cos (θ / 2)) / 2 : ℝ))
      ((-(Real.sin (θ / 2) + Real.cos (θ / 2)) / 2 : ℝ))
      (((Real.sin (θ / 2) + Real.cos (θ / 2)) / 2 : ℝ))
      (((-Real.sin (θ / 2) + Real.cos (θ / 2)) / 2 : ℝ)) := by
  rw [ccsNtratUVec_2, qubitKetPlus_tmul_qubitKetMinus, qubitKetMinus_tmul_qubitKetPlus,
    smul_mkTwoQubitVec, smul_mkTwoQubitVec, add_mkTwoQubitVec]
  congr 1 <;> push_cast <;> ring

/-- `ccsNtratUVec θ` is orthonormal for every `θ : ℝ`. -/
theorem orthonormal_ccsNtratUVec (θ : ℝ) : Orthonormal ℂ (ccsNtratUVec θ) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k
    · simp [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus, norm_sq_twoQubitVec]; norm_num
    · simp only [Fin.mk_one, ccsNtratUVec_1_eq_mk, mkTwoQubitVec_def, norm_sq_twoQubitVec,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    · simp only [Fin.reduceFinMk, ccsNtratUVec_2_eq_mk, mkTwoQubitVec_def, norm_sq_twoQubitVec,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    · simp [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus, norm_sq_twoQubitVec]; norm_num
  all_goals
    simp only [ccsNtratUVec_0, ccsNtratUVec_1_eq_mk, ccsNtratUVec_2_eq_mk, ccsNtratUVec_3,
      qubitKetPlus_tmul_qubitKetPlus, qubitKetMinus_tmul_qubitKetMinus, mkTwoQubitVec_def,
      inner_twoQubitVec, RCLike.star_def, Complex.conj_ofReal]
    push_cast
    ring

/-- `ccsNtratUVec θ` defines an atomic partition. -/
theorem isAtomicPartition_ccsNtratUVec (θ : ℝ) :
    IsAtomicPartition (fun k ↦ projVec (ccsNtratUVec θ k)) :=
  isAtomicPartition_of_orthonormal_fin4 (orthonormal_ccsNtratUVec θ)

/-- Rank-two nonatomic partition `\label{eq:CCS22ntrat}` (`L1130–1131`). -/
noncomputable def ccs22Ntrat (θ : ℝ) : Fin 2 → (TwoQubitSpace →L[ℂ] TwoQubitSpace)
  | 0 => projVec (ccsNtratVec θ 0) + projVec (ccsNtratVec θ 1)
  | 1 => projVec (ccsNtratVec θ 2) + projVec (ccsNtratVec θ 3)

@[simp]
lemma ccs22Ntrat_0 (θ : ℝ) :
    ccs22Ntrat θ 0 = projVec (ccsNtratVec θ 0) + projVec (ccsNtratVec θ 1) := by rfl

@[simp]
lemma ccs22Ntrat_1 (θ : ℝ) :
    ccs22Ntrat θ 1 = projVec (ccsNtratVec θ 2) + projVec (ccsNtratVec θ 3) := by rfl

/-- `ccs22Ntrat θ` is a partition of unity. -/
theorem isPartition_ccs22Ntrat (θ : ℝ) : IsPartition (ccs22Ntrat θ) := by
  have h := isPartition_pair_of_fin4 (isAtomicPartition_iff.mp (isAtomicPartition_ccsNtratVec θ)).1
  convert h using 1
  ext k; fin_cases k <;> rfl

/-- Locally rotated rank-two nonatomic partition `\label{eq:CCS22ntratU}` (`L1151–1152`). -/
noncomputable def ccs22NtratU (θ : ℝ) : Fin 2 → (TwoQubitSpace →L[ℂ] TwoQubitSpace)
  | 0 => projVec (ccsNtratUVec θ 0) + projVec (ccsNtratUVec θ 1)
  | 1 => projVec (ccsNtratUVec θ 2) + projVec (ccsNtratUVec θ 3)

@[simp]
lemma ccs22NtratU_0 (θ : ℝ) :
    ccs22NtratU θ 0 = projVec (ccsNtratUVec θ 0) + projVec (ccsNtratUVec θ 1) := by rfl

@[simp]
lemma ccs22NtratU_1 (θ : ℝ) :
    ccs22NtratU θ 1 = projVec (ccsNtratUVec θ 2) + projVec (ccsNtratUVec θ 3) := by rfl

/-- `ccs22NtratU θ` is a partition of unity. -/
theorem isPartition_ccs22NtratU (θ : ℝ) : IsPartition (ccs22NtratU θ) := by
  have h := isPartition_pair_of_fin4 (isAtomicPartition_iff.mp (isAtomicPartition_ccsNtratUVec θ)).1
  convert h using 1
  ext k; fin_cases k <;> rfl

end Papers.arxiv_2411_05468
