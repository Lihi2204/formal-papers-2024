module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuru Kikuchi, "Towards A Post-Quantum
   Cryptography in Blockchain I: Basic Review on Theoretical Cryptography and Quantum
   Information Theory", arXiv:2407.18966, https://arxiv.org/abs/2407.18966. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.Teleportation
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Qubits, Entanglement, Quantum Gates, and Quantum Teleportation

Formalizes Section 3.1 and the first part of Section 3.2 (Quantum Teleportation) of
`arXiv:2407.18966` (`main.tex`, lines 570–716):

- **Single-qubit bases (`main.tex:571-579`)**: computational basis `B_z = {|0⟩, |1⟩}` and
  Hadamard basis `B_x = {|+⟩, |-⟩}`, with orthonormality (`orthonormal_basisZ`,
  `orthonormal_basisX`).
- **Density operators, pure states, and entanglement (`main.tex:588-601`)**: characterization of
  pure density matrices via idempotence (`isDensityMatrix_pure_iff_sq_eq_self`), the four Bell
  states `|Ψ₁^±⟩, |Ψ₂^±⟩` (`orthonormal_bellBasis`), and proof that every Bell state is both pure
  (`ρ² = ρ`) and entangled (not separable, `bellStates_pure_and_entangled`).
- **Quantum gates (`main.tex:603-671`)**: outer products `|a⟩⟨b|`, Pauli matrices `I, X, Y, Z`,
  phase-shift gate `R_φ` (`R_π = Z`, `R_{π/4} = T`), Hadamard gate `H` (`H|0⟩ = |+⟩`,
  `H|1⟩ = |-⟩`, `H|+⟩ = |0⟩`, `H|-⟩ = |1⟩`), and CNOT gate (`CNOT |0, b⟩ = |0, b⟩`,
  `CNOT |1, b⟩ = |1, !b⟩`).
- **Quantum teleportation (`main.tex:674-716`)**: exact 3-qubit Bell-basis decomposition
  (`teleportInput_bell_expansion`), all four Pauli recovery gates (`teleport_bell_recovery_table`),
  and the full teleportation protocol (`quantum_teleportation_protocol`).

## Formalization notes

1. At `main.tex:596`, the prose equates "pure state" with "separable state" on `H₁ ⊗ H₂`; in fact
   all four Bell states are pure (`ρ² = ρ`) yet non-separable (`bellStates_pure_and_entangled`).
2. At `main.tex:660`, `CNOT |1⟩ ⊗ |b⟩ = |0⟩ ⊗ |1 - b⟩` has a typo in the control qubit (`|0⟩`
   instead of `|1⟩`), whereas the matrix at `main.tex:664-670` is the standard CNOT matrix mapping
   `|1⟩ ⊗ |b⟩ ↦ |1⟩ ⊗ |1 - b⟩` (`cnot_actions`).
3. In the teleportation expansion (`main.tex:686, 694-696`), the leading factor `1/2` on line 686
   should be `1/√2`, and the third and fourth Bell-basis summands have Bob's qubit
   `β|0⟩ + α|1⟩ = X|ψ⟩` and `α|1⟩ - β|0⟩ = X Z |ψ⟩` (`teleportInput_bell_expansion`). For the
   `|Ψ₁⁻⟩` outcome, `Y` recovers `-i |ψ⟩` (the same physical pure state `|ψ⟩⟨ψ|`, and `Z X = i Y`
   recovers `|ψ⟩` with phase `+1`).
-/

public section

namespace Papers.arxiv_2407_18966

open Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker

/-! ### Qubit bases `B_z` and `B_x` (`main.tex:571-579`) -/

/-- Computational basis state `|0⟩ ∈ ℂ²` (`main.tex:575`). -/
noncomputable abbrev ketZero : EuclideanSpace ℂ Bool := ket false

/-- Computational basis state `|1⟩ ∈ ℂ²` (`main.tex:575`). -/
noncomputable abbrev ketOne : EuclideanSpace ℂ Bool := ket true

/-- Hadamard basis state `|+⟩ = (|0⟩ + |1⟩) / √2` (`main.tex:577`). -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ketZero + ketOne)

/-- Hadamard basis state `|-⟩ = (|0⟩ - |1⟩) / √2` (`main.tex:577`). -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ketZero - ketOne)

/-- The computational basis `B_z = {|0⟩, |1⟩}` is orthonormal (`main.tex:575`). -/
theorem orthonormal_basisZ :
    Orthonormal ℂ (fun b : Bool => if b then ketOne else ketZero) := by
  rw [orthonormal_iff_ite]
  intro a b
  cases a <;> cases b <;>
    simp [ketZero, ketOne, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]

/-- The Hadamard basis `B_x = {|+⟩, |-⟩}` is orthonormal (`main.tex:577-579`). -/
theorem orthonormal_basisX :
    Orthonormal ℂ (fun b : Bool => if b then ketMinus else ketPlus) := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [pow_two, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [orthonormal_iff_ite]
  intro a b
  cases a <;> cases b <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, ketPlus, ketMinus, ketZero,
      ketOne, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool,
      WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.star_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, ket_apply, smul_eq_mul, star_mul', star_add, star_sub,
      Complex.star_def, map_zero, map_one, Complex.conj_ofReal] <;>
    first | (ring_nf; done) | (ring_nf; rw [hs]; norm_num)

/-! ### Density operators, pure states, and Bell states (`main.tex:588-601`) -/

/-- **Pure-state characterization** (`main.tex:592-595`): a density matrix `ρ` on `ℂ^ι` satisfies
`ρ * ρ = ρ` if and only if `ρ = |ψ⟩⟨ψ|` for some unit vector `ψ ∈ ℂ^ι`. -/
theorem isDensityMatrix_pure_iff_sq_eq_self {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ * ρ = ρ ↔ ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ ρ = pureState ψ := by
  classical
  constructor
  · intro hsq
    let hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    let d : ι → ℝ := hH.eigenvalues
    have hUU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hspec : ρ = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := hH.spectral_theorem
    have hsq_spec : ρ * ρ = U * diagonal (fun i => ((d i * d i : ℝ) : ℂ)) * Uᴴ := by
      calc
        ρ * ρ = (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) *
            (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) := by rw [hspec]
        _ = U * diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
            diagonal (fun i => (d i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => (d i : ℂ)) * diagonal (fun i => (d i : ℂ))) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => ((d i * d i : ℝ) : ℂ)) * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; ext i; push_cast; rfl
    have hdiag_eq : diagonal (fun i => ((d i * d i : ℝ) : ℂ)) =
        diagonal (fun i => (d i : ℂ)) := by
      have hconj := congrArg (fun M => Uᴴ * M * U) (hsq_spec.symm.trans (hsq.trans hspec))
      simpa only [Matrix.mul_assoc, hUU', Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_assoc Uᴴ U] using hconj
    have heig_idem : ∀ i : ι, d i = 0 ∨ d i = 1 := by
      intro i
      have hi := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hdiag_eq
      simp only [diagonal_apply_eq, Complex.ofReal_re] at hi
      have hfac : d i * (d i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hsum : ∑ i : ι, d i = 1 := by
      have ht := hH.trace_eq_sum_eigenvalues
      rw [hρ.trace_eq_one] at ht
      change (1 : ℂ) = ∑ i : ι, (d i : ℂ) at ht
      exact_mod_cast ht.symm
    let S : Finset ι := Finset.univ.filter (fun i => d i = 1)
    have hsum_card : ∑ i : ι, d i = (S.card : ℝ) := by
      calc
        ∑ i : ι, d i = ∑ i : ι, if i ∈ S then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases heig_idem i with h0 | h1
          · simp [S, h0]
          · simp [S, h1]
        _ = (S.card : ℝ) := by simp
    have hcard : S.card = 1 := by
      have : (S.card : ℝ) = 1 := hsum_card.symm.trans hsum
      exact_mod_cast this
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hd_eq : ∀ i : ι, d i = if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hmem : i ∈ S := by rw [hi₀]; exact Finset.mem_singleton_self i
        simpa [S] using (Finset.mem_filter.mp hmem).2
      · have hnot : i ∉ S := by rw [hi₀]; simp [hi]
        have hne1 : d i ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        rcases heig_idem i with h0 | h1
        · simp [hi, h0]
        · exact absurd h1 hne1
    let ψ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j => U j i₀)
    have hnorm_sq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (Uᴴ * U) i₀ i₀ = 1 := by rw [hUU', Matrix.one_apply_eq]
      have hre := congrArg Complex.re h1
      rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ψ, conjTranspose_apply, Complex.star_def]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hnorm : ‖ψ‖ = 1 := by
      nlinarith [norm_nonneg ψ]
    refine ⟨ψ, hnorm, ?_⟩
    rw [hspec]
    ext j k
    simp only [Matrix.mul_apply, pureState_apply, ψ, conjTranspose_apply]
    have hinner : ∀ a : ι,
        (∑ x : ι, U j x * diagonal (fun i => (d i : ℂ)) x a) = U j a * (d a : ℂ) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [diagonal_apply_ne _ hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single i₀]
    · simp [hd_eq i₀]
    · intro a _ ha; simp [hd_eq a, ha]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · rintro ⟨ψ, hψ, rfl⟩
    exact pureState_mul_self_of_norm_eq_one ψ hψ

/-- Separability predicate for a bipartite state vector `Ψ ∈ ℂ^{ι × κ}` (`main.tex:596`):
`Ψ` is separable iff `Ψ = ψ₁ ⊗ ψ₂` for some `ψ₁ ∈ ℂ^ι`, `ψ₂ ∈ ℂ^κ`. -/
def IsSeparableBipartite {ι κ : Type*} (Ψ : EuclideanSpace ℂ (ι × κ)) : Prop :=
  ∃ (ψ₁ : EuclideanSpace ℂ ι) (ψ₂ : EuclideanSpace ℂ κ), Ψ = prodState ψ₁ ψ₂

/-- Bell state `|Ψ₁⁺⟩ = (|01⟩ + |10⟩) / √2` (`main.tex:598`). -/
noncomputable def bellPsi1Plus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))

/-- Bell state `|Ψ₁⁻⟩ = (|01⟩ - |10⟩) / √2` (`main.tex:598`). -/
noncomputable def bellPsi1Minus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) - ket (true, false))

/-- Bell state `|Ψ₂⁺⟩ = (|00⟩ + |11⟩) / √2` (`main.tex:599`). -/
noncomputable def bellPsi2Plus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, false) + ket (true, true))

/-- Bell state `|Ψ₂⁻⟩ = (|00⟩ - |11⟩) / √2` (`main.tex:599`). -/
noncomputable def bellPsi2Minus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, false) - ket (true, true))

/-- `bellPsi2Plus` coincides with `Cslib.Quantum.bell`. -/
theorem bellPsi2Plus_eq_bell : bellPsi2Plus = bell := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp [bellPsi2Plus, bell_apply, ket_apply]

/-- The four Bell states indexed by `Bool × Bool` (`(false,false) ↦ Ψ₂⁺`, `(false,true) ↦ Ψ₂⁻`,
`(true,false) ↦ Ψ₁⁺`, `(true,true) ↦ Ψ₁⁻`, matching `main.tex:701`). -/
noncomputable def bellBasis : Bool × Bool → EuclideanSpace ℂ (Bool × Bool)
  | (false, false) => bellPsi2Plus
  | (false, true) => bellPsi2Minus
  | (true, false) => bellPsi1Plus
  | (true, true) => bellPsi1Minus

/-- Coordinate formula for `bellBasis (false, false) = |Ψ₂⁺⟩`. -/
theorem bellBasis_false_false_ofLp (x : Bool × Bool) :
    (bellBasis (false, false)).ofLp x =
      if x = (false, false) ∨ x = (true, true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> simp [bellBasis, bellPsi2Plus, ket_apply]

/-- Coordinate formula for `bellBasis (false, true) = |Ψ₂⁻⟩`. -/
theorem bellBasis_false_true_ofLp (x : Bool × Bool) :
    (bellBasis (false, true)).ofLp x =
      if x = (false, false) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if x = (true, true) then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> simp [bellBasis, bellPsi2Minus, ket_apply]

/-- Coordinate formula for `bellBasis (true, false) = |Ψ₁⁺⟩`. -/
theorem bellBasis_true_false_ofLp (x : Bool × Bool) :
    (bellBasis (true, false)).ofLp x =
      if x = (false, true) ∨ x = (true, false) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> simp [bellBasis, bellPsi1Plus, ket_apply]

/-- Coordinate formula for `bellBasis (true, true) = |Ψ₁⁻⟩`. -/
theorem bellBasis_true_true_ofLp (x : Bool × Bool) :
    (bellBasis (true, true)).ofLp x =
      if x = (false, true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if x = (true, false) then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> simp [bellBasis, bellPsi1Minus, ket_apply]

/-- The four Bell states form an orthonormal basis of `ℂ² ⊗ ℂ²` (`main.tex:596-600`). -/
theorem orthonormal_bellBasis : Orthonormal ℂ bellBasis := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [pow_two, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [orthonormal_iff_ite]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp only [bellBasis, bellPsi1Plus, bellPsi1Minus, bellPsi2Plus, bellPsi2Minus,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.star_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, ket_apply, smul_eq_mul, star_mul', star_add, star_sub,
      Complex.star_def, map_zero, map_one, Complex.conj_ofReal, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul, mul_one, mul_neg, neg_mul] <;>
    first | (ring_nf; done) | (ring_nf; rw [hs]; norm_num)

private theorem det_prodState_eq_zero (ψ₁ ψ₂ : EuclideanSpace ℂ Bool) :
    (prodState ψ₁ ψ₂).ofLp (false, false) * (prodState ψ₁ ψ₂).ofLp (true, true) -
      (prodState ψ₁ ψ₂).ofLp (false, true) * (prodState ψ₁ ψ₂).ofLp (true, false) = 0 := by
  simp only [prodState_apply]
  ring

/-- Every Bell state has unit norm, yields a pure density matrix (`ρ² = ρ`), and is entangled
(not separable), refuting the prose slip at `main.tex:596` conflating pure and separable states. -/
theorem bellStates_pure_and_entangled (idx : Bool × Bool) :
    ‖bellBasis idx‖ = 1 ∧
      pureState (bellBasis idx) * pureState (bellBasis idx) = pureState (bellBasis idx) ∧
      ¬ IsSeparableBipartite (bellBasis idx) := by
  have hnorm : ‖bellBasis idx‖ = 1 := orthonormal_bellBasis.1 idx
  refine ⟨hnorm, pureState_mul_self_of_norm_eq_one _ hnorm, ?_⟩
  rintro ⟨ψ₁, ψ₂, hEq⟩
  have hdet := det_prodState_eq_zero ψ₁ ψ₂
  rw [← hEq] at hdet
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rcases idx with ⟨a, b⟩
  cases a <;> cases b <;>
    simp only [bellBasis, bellPsi1Plus, bellPsi1Minus, bellPsi2Plus, bellPsi2Minus,
      WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, ket_apply, smul_eq_mul, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub,
      mul_zero, mul_one, mul_neg, neg_neg] at hdet
  · rw [hs] at hdet; norm_num at hdet
  · rw [hs] at hdet; norm_num at hdet
  · rw [hs] at hdet; norm_num at hdet
  · rw [hs] at hdet; norm_num at hdet

/-! ### Outer products, Pauli gates, phase-shift, Hadamard, and CNOT (`main.tex:603-671`) -/

/-- Outer product `|a⟩⟨b|` on `ℂ²` (`main.tex:606-628`). -/
def ketBra (a b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.single a b 1

/-- `ketBra a b` coincides with the outer product `vecMulVec |a⟩ ⟨b|`. -/
theorem ketBra_eq_vecMulVec (a b : Bool) :
    ketBra a b = Matrix.vecMulVec (ket a).ofLp (star (ket b).ofLp) := by
  ext i j
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp [ketBra, Matrix.vecMulVec_apply, ket_apply]

/-- Identity 1-qubit gate `I` (`main.tex:632`). -/
def pauliI : Matrix Bool Bool ℂ := 1

/-- Pauli-Y 1-qubit gate `Y = -i |0⟩⟨1| + i |1⟩⟨0|` (`main.tex:634`). -/
def pauliY : Matrix Bool Bool ℂ :=
  (-Complex.I) • ketBra false true + Complex.I • ketBra true false

/-- Outer-product decompositions of the four Pauli matrices `I, X, Y, Z` (`main.tex:632-635`). -/
theorem pauli_outer_product_formulas :
    pauliI = ketBra false false + ketBra true true ∧
      pauliX = ketBra false true + ketBra true false ∧
      pauliY = (-Complex.I) • ketBra false true + Complex.I • ketBra true false ∧
      pauliZ = ketBra false false - ketBra true true := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · ext i j; cases i <;> cases j <;> simp [pauliI, ketBra]
  · ext i j; cases i <;> cases j <;> simp [pauliX_apply, ketBra]
  · ext i j; cases i <;> cases j <;> simp [pauliZ_apply, ketBra]

/-- `pauliY` is Hermitian, involutive (`Y² = I`), unitary, and equals `-i Z X`. -/
theorem pauliY_properties :
    pauliY.IsHermitian ∧ pauliY * pauliY = 1 ∧ pauliY ∈ unitaryGroup Bool ℂ ∧
      pauliY = (-Complex.I) • (pauliZ * pauliX) := by
  have hH : pauliY.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    cases i <;> cases j <;> simp [pauliY, ketBra, conjTranspose_apply]
  have hsq : pauliY * pauliY = 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [pauliY, ketBra, Matrix.mul_apply, Complex.I_mul_I]
  have hU : pauliY ∈ unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hH.eq, hsq]
  have hZX : pauliY = (-Complex.I) • (pauliZ * pauliX) := by
    ext i j
    cases i <;> cases j <;>
      simp [pauliY, ketBra, Matrix.mul_apply, pauliZ_apply, pauliX_apply]
  exact ⟨hH, hsq, hU, hZX⟩

/-- Phase-shift 1-qubit gate `R_φ = |0⟩⟨0| + e^{iφ} |1⟩⟨1|` (`main.tex:637`). -/
noncomputable def phaseShift (φ : ℝ) : Matrix Bool Bool ℂ :=
  ketBra false false + Complex.exp (Complex.I * (φ : ℂ)) • ketBra true true

/-- `R_φ` is unitary for every `φ : ℝ`, satisfies `R_φ |1⟩ = e^{iφ} |1⟩`, specializes at `φ = π`
to `Z`, and at `φ = π / 4` matches `Cslib.Quantum.Gate.phaseT` (`main.tex:637`). -/
theorem phaseShift_properties (φ : ℝ) :
    phaseShift φ ∈ unitaryGroup Bool ℂ ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) (phaseShift φ) ketOne =
        Complex.exp (Complex.I * (φ : ℂ)) • ketOne ∧
      phaseShift Real.pi = pauliZ ∧
      (∀ y x : Fin 1 → Bool,
        (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
          phaseShift (Real.pi / 4) (y 0) (x 0)) := by
  have hexp_mul :
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    cases i <;> cases j <;>
      simp [phaseShift, ketBra, Matrix.mul_apply, star_eq_conjTranspose, hexp_mul]
  · ext b
    cases b <;>
      simp [phaseShift, ketBra, ketOne, toEuclideanCLM_ket, ket_apply]
  · ext i j
    cases i <;> cases j <;>
      simp [phaseShift, ketBra, pauliZ_apply, mul_comm Complex.I, Complex.exp_pi_mul_I]
  · intro y x
    rw [Gate.phaseT_apply]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp [phaseShift, ketBra]

/-- The Hadamard matrix is involutive: `H * H = I`. -/
theorem hadamardMatrix_mul_self_eq_one :
    Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [pow_two, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Gate.hadamardMatrix, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, ↓reduceIte] <;>
    first | (ring_nf; done) | (ring_nf; rw [hs]; norm_num)

/-- Actions of the Hadamard gate `H` on `B_z` and `B_x` (`main.tex:648-653`):
`H|0⟩ = |+⟩`, `H|1⟩ = |-⟩`, `H|+⟩ = |0⟩`, `H|-⟩ = |1⟩`. -/
theorem hadamard_actions :
    toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix ketZero = ketPlus ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix ketOne = ketMinus ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix ketPlus = ketZero ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix ketMinus = ketOne := by
  have hH0 : toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix ketZero = ketPlus := by
    ext b
    rw [toEuclideanCLM_ket]
    cases b <;> simp [Gate.hadamardMatrix, ketPlus, ketZero, ketOne, ket_apply]
  have hH1 : toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix ketOne = ketMinus := by
    ext b
    rw [toEuclideanCLM_ket]
    cases b <;> simp [Gate.hadamardMatrix, ketMinus, ketZero, ketOne, ket_apply]
  have hinv : ∀ ψ : EuclideanSpace ℂ Bool,
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix
        (toEuclideanCLM (n := Bool) (𝕜 := ℂ) Gate.hadamardMatrix ψ) = ψ := by
    intro ψ
    ext b
    change (Gate.hadamardMatrix *ᵥ (Gate.hadamardMatrix *ᵥ ψ.ofLp)) b = ψ.ofLp b
    rw [Matrix.mulVec_mulVec, hadamardMatrix_mul_self_eq_one, Matrix.one_mulVec]
  exact ⟨hH0, hH1, hH0 ▸ hinv ketZero, hH1 ▸ hinv ketOne⟩

/-- Actions of the CNOT gate on computational basis states (`main.tex:659-670`):
`CNOT |0, b⟩ = |0, b⟩` and `CNOT |1, b⟩ = |1, !b⟩` (correcting the `|0⟩ ⊗ |1-b⟩` typo at
`main.tex:660` to match the matrix at `main.tex:664-670`). -/
theorem cnot_actions (b : Bool) :
    toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) Gate.cnotMatrix (ket (false, b)) = ket (false, b) ∧
      toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) Gate.cnotMatrix (ket (true, b)) =
        ket (true, !b) := by
  constructor
  · ext ⟨x, y⟩
    rw [toEuclideanCLM_ket]
    cases b <;> cases x <;> cases y <;> simp [Gate.cnotMatrix_apply, ket_apply]
  · ext ⟨x, y⟩
    rw [toEuclideanCLM_ket]
    cases b <;> cases x <;> cases y <;> simp [Gate.cnotMatrix_apply, ket_apply]

/-! ### Quantum teleportation (`main.tex:674-716`) -/

/-- **Bell-basis expansion of the teleportation initial state** (`main.tex:685-697`):
`|ψ⟩ ⊗ |Ψ₂⁺⟩ = (1/2) (|Ψ₂⁺⟩ ⊗ |ψ⟩ + |Ψ₂⁻⟩ ⊗ Z|ψ⟩ + |Ψ₁⁺⟩ ⊗ X|ψ⟩ + |Ψ₁⁻⟩ ⊗ X Z|ψ⟩)`.
(Corrects the copy-paste typos at `main.tex:686, 694-696`.) -/
theorem teleportInput_bell_expansion (ψ : EuclideanSpace ℂ Bool) :
    teleportInput ψ =
      (1 / 2 : ℂ) •
        (prodState bellPsi2Plus ψ +
          prodState bellPsi2Minus (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ ψ) +
          prodState bellPsi1Plus (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliX ψ) +
          prodState bellPsi1Minus (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ)) := by
  ext ⟨⟨a, b⟩, c⟩
  change (teleportInput ψ).ofLp ((a, b), c) = _
  rw [teleportInput_apply, bell_apply]
  have hX (x : Bool) : (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliX ψ).ofLp x = ψ.ofLp (!x) := by
    change (pauliX *ᵥ ψ.ofLp) x = ψ.ofLp (!x)
    exact pauliX_mulVec ψ.ofLp x
  have hZ (x : Bool) :
      (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ ψ).ofLp x = (if x then -1 else 1) * ψ.ofLp x := by
    change (pauliZ *ᵥ ψ.ofLp) x = _
    exact pauliZ_mulVec ψ.ofLp x
  have hXZ (x : Bool) :
      (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ).ofLp x =
        (if !x then -1 else 1) * ψ.ofLp (!x) := by
    change ((pauliX * pauliZ) *ᵥ ψ.ofLp) x = _
    rw [← Matrix.mulVec_mulVec, pauliX_mulVec, pauliZ_mulVec]
  cases a <;> cases b <;> cases c <;>
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      prodState_apply, bellPsi1Plus, bellPsi1Minus, bellPsi2Plus, bellPsi2Minus, ket_apply,
      WithLp.ofLp_sub, Pi.sub_apply, hX, hZ, hXZ, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_false, Bool.not_true, and_self, and_false, false_and,
      ↓reduceIte] <;>
    ring

/-- **Bob's Pauli recovery table** (`main.tex:705-714`): for each of the four Bell outcomes
`(Ψ₂⁺, Ψ₂⁻, Ψ₁⁺, Ψ₁⁻)`, applying `(I, Z, X, Z X)` recovers `|ψ⟩` exactly, and applying `Y` on
the `Ψ₁⁻` branch recovers `-i |ψ⟩` (identical physical state `|ψ⟩⟨ψ|`). -/
theorem teleport_bell_recovery_table (ψ : EuclideanSpace ℂ Bool) :
    toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliI ψ = ψ ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ
        (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ ψ) = ψ ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliX
        (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliX ψ) = ψ ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliZ * pauliX)
        (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ) = ψ ∧
      toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliY
        (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ) = (-Complex.I) • ψ ∧
      pureState (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliY
        (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ)) = pureState ψ := by
  have hI : toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliI ψ = ψ := by
    ext b; change ((1 : Matrix Bool Bool ℂ) *ᵥ ψ.ofLp) b = ψ.ofLp b; simp
  have hZ : toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ
      (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ ψ) = ψ := by
    ext b; change (pauliZ *ᵥ (pauliZ *ᵥ ψ.ofLp)) b = ψ.ofLp b
    rw [Matrix.mulVec_mulVec, pauliZ_mul_self, Matrix.one_mulVec]
  have hX : toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliX
      (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliX ψ) = ψ := by
    ext b; change (pauliX *ᵥ (pauliX *ᵥ ψ.ofLp)) b = ψ.ofLp b
    rw [Matrix.mulVec_mulVec, pauliX_mul_self, Matrix.one_mulVec]
  have hZX : toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliZ * pauliX)
      (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ) = ψ := by
    ext b
    change ((pauliZ * pauliX) *ᵥ ((pauliX * pauliZ) *ᵥ ψ.ofLp)) b = ψ.ofLp b
    rw [Matrix.mulVec_mulVec]
    have hmul : (pauliZ * pauliX) * (pauliX * pauliZ) = 1 := by
      calc
        (pauliZ * pauliX) * (pauliX * pauliZ) = pauliZ * (pauliX * pauliX) * pauliZ := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [pauliX_mul_self, Matrix.mul_one, pauliZ_mul_self]
    rw [hmul, Matrix.one_mulVec]
  have hY : toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliY
      (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ) = (-Complex.I) • ψ := by
    have hYeq : pauliY = (-Complex.I) • (pauliZ * pauliX) := pauliY_properties.2.2.2
    ext b
    change (pauliY *ᵥ ((pauliX * pauliZ) *ᵥ ψ.ofLp)) b = (-Complex.I) * ψ.ofLp b
    rw [hYeq, Matrix.smul_mulVec]
    have h1 := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp b) hZX
    change ((pauliZ * pauliX) *ᵥ ((pauliX * pauliZ) *ᵥ ψ.ofLp)) b = ψ.ofLp b at h1
    rw [Pi.smul_apply, smul_eq_mul, h1]
  have hpure : pureState (toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliY
      (toEuclideanCLM (n := Bool) (𝕜 := ℂ) (pauliX * pauliZ) ψ)) = pureState ψ := by
    rw [hY]
    exact pureState_smul_of_norm_eq_one (-Complex.I) (by simp) ψ
  exact ⟨hI, hZ, hX, hZX, hY, hpure⟩

/-- **Quantum teleportation protocol** (`main.tex:674-716`): Alice's Bell-basis measurement
produces a uniform 2-bit classical outcome on `Bool × Bool`, and for every outcome `(a, b)`,
Bob's correction `Z^a X^b` restores his post-measurement qubit to `ψ`. -/
theorem quantum_teleportation_protocol (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1) :
    (measure (teleportState ψ) ((norm_teleportState ψ).trans hψ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
      ∀ a b : Bool,
        unitaryEquiv (teleportCorrection a b) (postMeasure (a, b) (teleportState ψ)) = ψ :=
  teleportation ψ hψ

end Papers.arxiv_2407_18966

end
