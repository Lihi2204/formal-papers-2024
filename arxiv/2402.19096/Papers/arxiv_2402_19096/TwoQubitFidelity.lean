module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Floquet Circuit Unitarity, Two-Qubit Dual Unitarity, and Minimal-Model Fidelity

Formalizes unitarity of the periodic `2L`-qubit Floquet brickwork circuit `floquetOperator`,
explicit matrix formulas and dual-unitarity of `twoQubitGate` gates with `J₁ = J₂ = π / 4`, and
the closed-form Uhlmann fidelity `F(\rho_\infty, \rho_{\tilde{U}})` for `minimalGate ε₁ ε₂`
from Section 2 (`sec:setting` and `sec:minexample`) of `arXiv:2402.19096v2`.

## Main declarations
- `oddBrickLayer_mem_unitaryGroup`, `floquetOperator_mem_unitaryGroup`: unitarity of the odd
  brickwork layer and the Floquet circuit `U = U_o U_e`.
- `twoQubitGate_isDualUnitary`, `minimalGate_zero_isDualUnitary`: dual-unitarity of the
  interaction family `twoQubitGate ![π/4, π/4, J₃]` and the unperturbed minimal-model gate.
- `uhlmannFidelity_minimalGate_general`, `uhlmannFidelity_minimalGate`,
  `uhlmannFidelity_minimalGate_extremal`: exact Uhlmann fidelity
  `cos(ε₁)^2 cos(ε₂)^2` on `|ε₁|, |ε₂| ≤ π / 4` and Case I / Case II extremality.

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v2`), Sec. 2
  (`sec:setting`, Eqs. `eq:evolutionoperator`, `eq:gatesVW`, `eq:duallocalgate`, `eq:model`,
  `eq:epsdef`, line 784).
-/

public section

open Matrix Complex
open scoped Kronecker MatrixOrder ComplexOrder

namespace Papers.arxiv_2402_19096

private lemma kronecker_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ Matrix.unitaryGroup m ℂ) (hB : B ∈ Matrix.unitaryGroup n ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  change (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1
  have hconj : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [star_mul, mul_comm]
  rw [hconj, ← Matrix.mul_kronecker_mul]
  have hAA : A * Aᴴ = 1 := hA
  have hBB : B * Bᴴ = 1 := hB
  rw [hAA, hBB, Matrix.one_kronecker_one]

/-- The half-site shifted brickwork layer `oddBrickLayer G` is unitary whenever each local
gate `G j` is unitary. -/
theorem oddBrickLayer_mem_unitaryGroup {m : ℕ} [NeZero m]
    {G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hG : ∀ j, G j ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    oddBrickLayer G ∈ Matrix.unitaryGroup (Fin (2 * m) → Fin 2) ℂ := by
  rw [oddBrickLayer_def]
  have : NeZero (2 * m) := ⟨by simp [NeZero.ne m]⟩
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (evenBrickLayer_mem_unitaryGroup hG))
    (siteShift_mem_unitaryGroup (2 * m))
  exact Unitary.star_mem (siteShift_mem_unitaryGroup (2 * m))

/-- The Floquet operator `floquetOperator L V W uOdd vOdd uEven vEven` is unitary when `V, W`
are two-qubit unitaries and all single-site gates `uOdd, vOdd, uEven, vEven` are unitary. -/
theorem floquetOperator_mem_unitaryGroup (L : ℕ) [NeZero L]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    {uOdd vOdd uEven vEven : Fin L → Matrix (Fin 2) (Fin 2) ℂ}
    (huO : ∀ x, uOdd x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvO : ∀ x, vOdd x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huE : ∀ x, uEven x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvE : ∀ x, vEven x ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    floquetOperator L V W uOdd vOdd uEven vEven ∈
      Matrix.unitaryGroup (Fin (2 * L) → Fin 2) ℂ := by
  rw [floquetOperator_def]
  refine Submonoid.mul_mem _ (evenBrickLayer_mem_unitaryGroup fun x ↦ ?_)
    (oddBrickLayer_mem_unitaryGroup fun x ↦ ?_)
  · exact Submonoid.mul_mem _ hV (kronecker_mem_unitaryGroup (huO x) (hvO x))
  · exact Submonoid.mul_mem _ hW (kronecker_mem_unitaryGroup (huE x) (hvE x))

private lemma xxCoupling_mul_self (k : Fin 3) :
    xxCoupling k * xxCoupling k = 1 := by
  rw [xxCoupling_def, ← Matrix.mul_kronecker_mul, pauliMat_mul_self, Matrix.one_kronecker_one]

private lemma commute_xxCoupling (j k : Fin 3) :
    Commute (xxCoupling j) (xxCoupling k) := by
  rw [Commute, SemiconjBy, xxCoupling_def, xxCoupling_def,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  by_cases h : j = k
  · subst h; rfl
  · have hdot : pauliVec j ⬝ᵥ pauliVec k = 0 := by
      fin_cases j <;> fin_cases k <;> simp_all [dotProduct]
    have hdot' : pauliVec k ⬝ᵥ pauliVec j = 0 := by rwa [dotProduct_comm]
    have hjk : pauliMat j * pauliMat k = I • TauCeti.pauli (pauliVec j ⨯₃ pauliVec k) := by
      rw [pauliMat_def, pauliMat_def, TauCeti.pauli_mul_pauli, hdot]
      simp
    have hkj : pauliMat k * pauliMat j = -(I • TauCeti.pauli (pauliVec j ⨯₃ pauliVec k)) := by
      rw [pauliMat_def, pauliMat_def, TauCeti.pauli_mul_pauli, hdot']
      have hcr : pauliVec k ⨯₃ pauliVec j = -(pauliVec j ⨯₃ pauliVec k) :=
        (cross_anticomm (pauliVec j) (pauliVec k)).symm
      rw [hcr, map_neg, smul_neg]
      simp
    rw [hjk, hkj]
    ext ⟨i₁, i₂⟩ ⟨l₁, l₂⟩
    simp

private lemma exp_smul_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ) (hE : E * E = E) (z : ℂ) :
    NormedSpace.exp (z • E) = 1 + (Complex.exp z - 1) • E := by
  have hpow : ∀ k : ℕ, (z • E) ^ (k + 1) = z ^ (k + 1) • E := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, hE, ← pow_succ]
  have hexp : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m)) (Complex.exp z) := by
    have h0 : HasSum (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹ • z ^ m)) (Complex.exp z) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat (𝔸 := ℂ)]
      simpa only [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℚ) (𝔸 := ℂ) z).hasSum
    simpa [Rat.smul_def] using h0
  have h1 : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1)) (Complex.exp z - 1) := by
    simpa [Nat.factorial_zero, pow_zero] using
      (hasSum_nat_add_iff' (f := fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m)) 1).mpr hexp
  let ofHom : (n → n → ℂ) →+ Matrix n n ℂ :=
    { toFun := Matrix.of, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hpi : HasSum (fun m : ℕ ↦ fun i j ↦ ((m.factorial : ℚ)⁻¹ • (z • E) ^ m) i j)
      (fun i j ↦ (1 + (Complex.exp z - 1) • E) i j) := by
    rw [Pi.hasSum]; intro i; rw [Pi.hasSum]; intro j
    rw [← hasSum_nat_add_iff' (f := fun m ↦ ((m.factorial : ℚ)⁻¹ • (z • E) ^ m) i j) 1]
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact (h1.mul_right (E i j)).congr_fun fun k ↦ by simp [Rat.smul_def, hpow k, mul_assoc]
  rw [NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix n n ℂ)]
  exact (hpi.map ofHom (continuous_matrixOf.mpr continuous_id)).tsum_eq

private lemma exp_I_mul_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix n n ℂ) + (I * (Real.sin θ : ℂ)) • A := by
  let P : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + A)
  let Q : Matrix n n ℂ := (1 / 2 : ℂ) • (1 - A)
  have hPP : P * P = P := by
    dsimp [P]; rw [smul_mul_smul_comm]
    rw [show (1 + A) * (1 + A) = (2 : ℂ) • (1 + A) by
      simp [add_mul, mul_add, hA, two_smul]; abel, smul_smul]; norm_num
  have hQQ : Q * Q = Q := by
    dsimp [Q]; rw [smul_mul_smul_comm]
    rw [show (1 - A) * (1 - A) = (2 : ℂ) • (1 - A) by
      simp [sub_mul, mul_sub, hA, two_smul]; abel, smul_smul]; norm_num
  have hPQ : P * Q = 0 := by
    dsimp [P, Q]; rw [smul_mul_smul_comm,
      show (1 + A) * (1 - A) = 0 by simp [add_mul, mul_sub, hA]; abel, smul_zero]
  have hQP : Q * P = 0 := by
    dsimp [P, Q]; rw [smul_mul_smul_comm,
      show (1 - A) * (1 + A) = 0 by simp [sub_mul, mul_add, hA], smul_zero]
  have hadd : P + Q = 1 := by dsimp [P, Q]; ext i j; simp; ring
  have hsub : P - Q = A := by dsimp [P, Q]; ext i j; simp; ring
  have hsplit : (I * (θ : ℂ)) • A = (I * (θ : ℂ)) • P + (-(I * (θ : ℂ))) • Q := by
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hsub]
  have hcomm : Commute ((I * (θ : ℂ)) • P) ((-(I * (θ : ℂ))) • Q) :=
    Commute.smul_right (Commute.smul_left (by simp [Commute, SemiconjBy, hPQ, hQP]) _) _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_idempotent P hPP,
    exp_smul_idempotent Q hQQ]
  have hprod :
      (1 + (Complex.exp (I * (θ : ℂ)) - 1) • P) *
          (1 + (Complex.exp (-(I * (θ : ℂ))) - 1) • Q) =
        Complex.exp (I * (θ : ℂ)) • P + Complex.exp (-(I * (θ : ℂ))) • Q := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hPQ, smul_zero, add_zero]
    rw [← hadd]; ext i j; simp; ring
  have hexp_pos : Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_neg : Complex.exp (-(I * (θ : ℂ))) = (Real.cos θ : ℂ) - I * (Real.sin θ : ℂ) := by
    rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hprod, hexp_pos, hexp_neg]; ext i j; simp [P, Q]; ring

private lemma twoQubitGate_eq_factors (J : Fin 3 → ℝ) :
    twoQubitGate J =
      ((Real.cos (J 0) : ℂ) • 1 + (I * (Real.sin (J 0) : ℂ)) • xxCoupling 0) *
        ((Real.cos (J 1) : ℂ) • 1 + (I * (Real.sin (J 1) : ℂ)) • xxCoupling 1) *
        ((Real.cos (J 2) : ℂ) • 1 + (I * (Real.sin (J 2) : ℂ)) • xxCoupling 2) := by
  rw [twoQubitGate_def, Fin.sum_univ_three, smul_add, smul_add]
  simp only [smul_smul]
  have h01 : Commute ((I * (J 0 : ℂ)) • xxCoupling 0) ((I * (J 1 : ℂ)) • xxCoupling 1) :=
    (commute_xxCoupling 0 1).smul_left _ |>.smul_right _
  have h02 : Commute ((I * (J 0 : ℂ)) • xxCoupling 0) ((I * (J 2 : ℂ)) • xxCoupling 2) :=
    (commute_xxCoupling 0 2).smul_left _ |>.smul_right _
  have h12 : Commute ((I * (J 1 : ℂ)) • xxCoupling 1) ((I * (J 2 : ℂ)) • xxCoupling 2) :=
    (commute_xxCoupling 1 2).smul_left _ |>.smul_right _
  rw [Matrix.exp_add_of_commute _ _ (h02.add_left h12),
    Matrix.exp_add_of_commute _ _ h01,
    exp_I_mul_of_sq_eq_one _ (xxCoupling_mul_self 0),
    exp_I_mul_of_sq_eq_one _ (xxCoupling_mul_self 1),
    exp_I_mul_of_sq_eq_one _ (xxCoupling_mul_self 2)]

/-- Explicit computational-basis matrix entry formula for `twoQubitGate J`. -/
lemma twoQubitGate_formula (J : Fin 3 → ℝ) :
    twoQubitGate J =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦
        if p = (0, 0) ∧ q = (0, 0) ∨ p = (1, 1) ∧ q = (1, 1) then
          Complex.exp (I * (J 2 : ℂ)) * (Real.cos (J 0 - J 1) : ℂ)
        else if p = (0, 0) ∧ q = (1, 1) ∨ p = (1, 1) ∧ q = (0, 0) then
          Complex.exp (I * (J 2 : ℂ)) * (I * (Real.sin (J 0 - J 1) : ℂ))
        else if p = (0, 1) ∧ q = (0, 1) ∨ p = (1, 0) ∧ q = (1, 0) then
          Complex.exp (-(I * (J 2 : ℂ))) * (Real.cos (J 0 + J 1) : ℂ)
        else if p = (0, 1) ∧ q = (1, 0) ∨ p = (1, 0) ∧ q = (0, 1) then
          Complex.exp (-(I * (J 2 : ℂ))) * (I * (Real.sin (J 0 + J 1) : ℂ))
        else 0 := by
  rw [twoQubitGate_eq_factors]
  have hcs :
      Complex.exp (I * (J 2 : ℂ)) =
        (Real.cos (J 2) : ℂ) + I * (Real.sin (J 2) : ℂ) := by
    rw [mul_comm I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hcs' :
      Complex.exp (-(I * (J 2 : ℂ))) =
        (Real.cos (J 2) : ℂ) - I * (Real.sin (J 2) : ℂ) := by
    have hneg : -(I * (J 2 : ℂ)) = ((-J 2 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, xxCoupling_apply, pauliMat_def, TauCeti.pauli_apply, pauliVec_apply,
    smul_eq_mul, Matrix.of_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Fin.sum_univ_two, hcs, hcs', Real.cos_sub, Real.sin_sub, Real.cos_add,
      Real.sin_add] <;>
    ring_nf <;>
    simp [hI2, hI3] <;>
    ring

/-- A two-qubit interaction gate `twoQubitGate ![π/4, π/4, J₃]` is dual-unitary for every
`J₃ : ℝ`. -/
theorem twoQubitGate_isDualUnitary (J₃ : ℝ) :
    IsDualUnitary (twoQubitGate ![Real.pi / 4, Real.pi / 4, J₃]) := by
  rw [isDualUnitary_iff]
  refine ⟨twoQubitGate_mem_unitaryGroup _, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  change reshuffleGate _ * (reshuffleGate _)ᴴ = 1
  have hform := twoQubitGate_formula ![Real.pi / 4, Real.pi / 4, J₃]
  have hv0 : ![Real.pi / 4, Real.pi / 4, J₃] 0 = Real.pi / 4 := rfl
  have hv1 : ![Real.pi / 4, Real.pi / 4, J₃] 1 = Real.pi / 4 := rfl
  have hv2 : ![Real.pi / 4, Real.pi / 4, J₃] 2 = J₃ := rfl
  have hsub : (Real.pi / 4 : ℝ) - Real.pi / 4 = 0 := sub_self _
  have hadd : (Real.pi / 4 : ℝ) + Real.pi / 4 = Real.pi / 2 := by ring
  have hexp1 : Complex.exp (I * (J₃ : ℂ)) * starRingEnd ℂ (Complex.exp (I * (J₃ : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp2 :
      Complex.exp (-(I * (J₃ : ℂ))) * starRingEnd ℂ (Complex.exp (-(I * (J₃ : ℂ)))) = 1 := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hexp2' :
      -(Complex.exp (-(I * (J₃ : ℂ))) * I *
          (starRingEnd ℂ (Complex.exp (-(I * (J₃ : ℂ)))) * I)) = 1 := by
    calc -(Complex.exp (-(I * (J₃ : ℂ))) * I *
            (starRingEnd ℂ (Complex.exp (-(I * (J₃ : ℂ)))) * I))
        = (Complex.exp (-(I * (J₃ : ℂ))) *
            starRingEnd ℂ (Complex.exp (-(I * (J₃ : ℂ))))) * -(I ^ 2) := by ring
      _ = 1 := by rw [hexp2, Complex.I_sq]; ring
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    reshuffleGate_apply, hform, Matrix.of_apply, Matrix.one_apply, hv0, hv1, hv2, hsub, hadd,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  fin_cases k <;> fin_cases i <;> fin_cases l <;> fin_cases j <;>
    simp [Fin.sum_univ_two, hexp1, hexp2']

/-- The unperturbed minimal-model gate `minimalGate 0 0` is dual-unitary. -/
theorem minimalGate_zero_isDualUnitary :
    IsDualUnitary (minimalGate 0 0) := by
  rw [minimalGate_def]
  simpa using twoQubitGate_isDualUnitary 0

private lemma schattenNorm_one_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    Matrix.schattenNorm 1 A = (A.trace).re := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef hA,
    CFC.rpow_eq_cfc_real hA.nonneg]
  have h1 : cfc (fun x : ℝ ↦ x ^ (1 : ℝ)) A = cfc (fun x : ℝ ↦ x) A :=
    cfc_congr fun x _ ↦ Real.rpow_one x
  rw [h1, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  simp

private lemma uhlmannFidelity_minimalGate_aux (ε₁ ε₂ : ℝ) :
    let U := reshuffleGate (minimalGate ε₁ ε₂)
    uhlmannFidelity ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ((1 / 4 : ℂ) • (U * Uᴴ)) =
      ((|Real.cos (ε₂ - ε₁) + Real.sin (ε₁ + ε₂)| +
          |Real.cos (ε₂ - ε₁) - Real.sin (ε₁ + ε₂)| +
          |Real.sin (ε₂ - ε₁) + Real.cos (ε₁ + ε₂)| +
          |Real.sin (ε₂ - ε₁) - Real.cos (ε₁ + ε₂)|) / 4) ^ 2 := by
  intro U
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦
      if p = (0, 0) ∧ q = (0, 0) ∨ p = (0, 0) ∧ q = (1, 1) ∨
          p = (1, 1) ∧ q = (0, 0) ∨ p = (0, 1) ∧ q = (0, 1) ∨
          p = (0, 1) ∧ q = (1, 0) ∨ p = (1, 0) ∧ q = (0, 1) then (s : ℂ)
      else if p = (1, 1) ∧ q = (1, 1) ∨ p = (1, 0) ∧ q = (1, 0) then -(s : ℂ)
      else 0
  have hQHQ : Qᴴ * Q = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Q,
      Matrix.of_apply, Matrix.one_apply]
    have hs_eq : (s : ℂ) * (s : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
      exact_mod_cast (by linarith [hs2] : s * s + s * s = 1)
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Fin.sum_univ_two, hs_eq]
  let α : ℝ := ε₂ - ε₁
  let β : ℝ := ε₁ + ε₂
  let d : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p = (0, 0) then |Real.cos α + Real.sin β| / 2
    else if p = (1, 1) then |Real.cos α - Real.sin β| / 2
    else if p = (0, 1) then |Real.sin α + Real.cos β| / 2
    else |Real.sin α - Real.cos β| / 2
  have hd_nonneg : ∀ p, 0 ≤ d p := by
    intro p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only [d] <;> split_ifs <;> positivity
  let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal fun p ↦ (d p : ℂ)
  let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Q * D * Qᴴ
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro p
    exact_mod_cast hd_nonneg p
  have hS_psd : S.PosSemidef := by
    simpa [S, Matrix.mul_assoc] using hD_psd.mul_mul_conjTranspose_same Q
  have hS_sq : S * S = (1 / 4 : ℂ) • (U * Uᴴ) := by
    have hSS : S * S = Q * (D * D) * Qᴴ := by
      dsimp [S]
      calc (Q * D * Qᴴ) * (Q * D * Qᴴ)
          = Q * D * (Qᴴ * Q) * D * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = Q * (D * D) * Qᴴ := by rw [hQHQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hSS]
    have hform :
        minimalGate ε₁ ε₂ =
          Matrix.of fun p q : Fin 2 × Fin 2 ↦
            if p = (0, 0) ∧ q = (0, 0) ∨ p = (1, 1) ∧ q = (1, 1) then (Real.cos α : ℂ)
            else if p = (0, 0) ∧ q = (1, 1) ∨ p = (1, 1) ∧ q = (0, 0) then
              I * (Real.sin α : ℂ)
            else if p = (0, 1) ∧ q = (0, 1) ∨ p = (1, 0) ∧ q = (1, 0) then (Real.sin β : ℂ)
            else if p = (0, 1) ∧ q = (1, 0) ∨ p = (1, 0) ∧ q = (0, 1) then
              I * (Real.cos β : ℂ)
            else 0 := by
      have hv0 : ![Real.pi / 4 - ε₁, Real.pi / 4 - ε₂, (0 : ℝ)] 0 = Real.pi / 4 - ε₁ := rfl
      have hv1 : ![Real.pi / 4 - ε₁, Real.pi / 4 - ε₂, (0 : ℝ)] 1 = Real.pi / 4 - ε₂ := rfl
      have hv2 : ![Real.pi / 4 - ε₁, Real.pi / 4 - ε₂, (0 : ℝ)] 2 = 0 := rfl
      have h0 : (Real.pi / 4 - ε₁) - (Real.pi / 4 - ε₂) = α := by dsimp [α]; ring
      have h1 : (Real.pi / 4 - ε₁) + (Real.pi / 4 - ε₂) = Real.pi / 2 - β := by
        dsimp [β]; ring
      rw [minimalGate_def, twoQubitGate_formula, hv0, hv1, hv2, h0, h1,
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      ext ⟨a, b⟩ ⟨c, e⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> simp
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [U, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply, reshuffleGate_apply, hform, Matrix.of_apply, D,
      Matrix.diagonal_apply, Q, d]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    all_goals
      field_simp
      try simp only [Complex.I_sq]
      norm_cast
      simp only [sq_abs]
      rw [hs2]
      push_cast
      ring
  have hq4 : (0 : ℂ) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  have hq2 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  have hρ₁_psd : ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hq4
  have hρ₂_psd : ((1 / 4 : ℂ) • (U * Uᴴ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose U).smul hq4
  have hhalf_one_psd :
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hq2
  have hsqrt₁ :
      CFC.sqrt ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [CFC.sqrt_eq_iff _ _ hρ₁_psd.nonneg hhalf_one_psd.nonneg, smul_mul_smul_comm,
      Matrix.one_mul]
    norm_num
  have hsqrt₂ : CFC.sqrt ((1 / 4 : ℂ) • (U * Uᴴ)) = S := by
    rw [CFC.sqrt_eq_iff _ _ hρ₂_psd.nonneg hS_psd.nonneg, hS_sq]
  rw [uhlmannFidelity_def, hsqrt₁, hsqrt₂, smul_mul_assoc, Matrix.one_mul]
  have hhalfS : ((1 / 2 : ℂ) • S).PosSemidef := hS_psd.smul hq2
  rw [schattenNorm_one_of_posSemidef hhalfS, Matrix.trace_smul, smul_eq_mul]
  have hStr : S.trace = ∑ p : Fin 2 × Fin 2, (d p : ℂ) := by
    dsimp [S]
    rw [Matrix.trace_mul_cycle, hQHQ, Matrix.one_mul, Matrix.trace_diagonal]
  rw [hStr]
  have hre :
      ((1 / 2 : ℂ) * ∑ p : Fin 2 × Fin 2, (d p : ℂ)).re =
        (∑ p : Fin 2 × Fin 2, d p) / 2 := by
    simp only [← Complex.ofReal_sum]
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hre]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, d]
  norm_num
  ring

private lemma abs_add_add_abs_sub (a b : ℝ) :
    |a + b| + |a - b| = 2 * max |a| |b| := by
  rcases le_total 0 (a + b) with h1 | h1 <;> rcases le_total 0 (a - b) with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith : 0 ≤ a),
      max_eq_left (by rw [abs_le]; constructor <;> linarith)]; ring
  · rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonneg (by linarith : 0 ≤ b),
      max_eq_right (by rw [abs_le]; constructor <;> linarith)]; ring
  · rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonpos (by linarith : b ≤ 0),
      max_eq_right (by rw [abs_le]; constructor <;> linarith)]; ring
  · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith : a ≤ 0),
      max_eq_left (by rw [abs_le]; constructor <;> linarith)]; ring

private lemma div_two_sq_of_abs_add_sub {u v : ℝ} (huv : v ^ 2 ≤ u ^ 2) :
    ((|u + v| + |u - v|) / 2) ^ 2 = u ^ 2 := by
  have hle : |v| ≤ |u| :=
    (sq_le_sq₀ (abs_nonneg v) (abs_nonneg u)).mp (by simpa [sq_abs] using huv)
  rw [abs_add_add_abs_sub, max_eq_left hle, mul_div_cancel_left₀ _ (by norm_num), sq_abs]

/-- Exact Uhlmann fidelity `F(ρ_∞, ρ_{\tilde{U}})` for the minimal-model gate
`minimalGate ε₁ ε₂` across all real parameters `ε₁, ε₂`. -/
theorem uhlmannFidelity_minimalGate_general (ε₁ ε₂ : ℝ) :
    uhlmannFidelity ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ((1 / 4 : ℂ) •
          (reshuffleGate (minimalGate ε₁ ε₂) * (reshuffleGate (minimalGate ε₁ ε₂))ᴴ)) =
      max (Real.cos ε₁ ^ 2) (Real.sin ε₁ ^ 2) * max (Real.cos ε₂ ^ 2) (Real.sin ε₂ ^ 2) := by
  rw [uhlmannFidelity_minimalGate_aux]
  have h1 := abs_add_add_abs_sub (Real.cos (ε₂ - ε₁)) (Real.sin (ε₁ + ε₂))
  have h2 := abs_add_add_abs_sub (Real.cos (ε₁ + ε₂)) (Real.sin (ε₂ - ε₁))
  have hadd2 : |Real.sin (ε₂ - ε₁) + Real.cos (ε₁ + ε₂)| +
      |Real.sin (ε₂ - ε₁) - Real.cos (ε₁ + ε₂)| =
      2 * max |Real.cos (ε₁ + ε₂)| |Real.sin (ε₂ - ε₁)| := by
    rw [add_comm (Real.sin _), abs_sub_comm (Real.sin _), h2]
  rw [show (|Real.cos (ε₂ - ε₁) + Real.sin (ε₁ + ε₂)| +
        |Real.cos (ε₂ - ε₁) - Real.sin (ε₁ + ε₂)| +
        |Real.sin (ε₂ - ε₁) + Real.cos (ε₁ + ε₂)| +
        |Real.sin (ε₂ - ε₁) - Real.cos (ε₁ + ε₂)|) / 4 =
      (max |Real.cos (ε₂ - ε₁)| |Real.sin (ε₁ + ε₂)| +
        max |Real.cos (ε₁ + ε₂)| |Real.sin (ε₂ - ε₁)|) / 2 by linarith]
  have hdiff1 : Real.cos (ε₂ - ε₁) ^ 2 - Real.sin (ε₁ + ε₂) ^ 2 =
      (Real.cos ε₁ ^ 2 - Real.sin ε₁ ^ 2) * (Real.cos ε₂ ^ 2 - Real.sin ε₂ ^ 2) := by
    rw [Real.cos_sub, Real.sin_add]
    nlinarith [Real.sin_sq_add_cos_sq ε₁, Real.sin_sq_add_cos_sq ε₂]
  have hdiff2 : Real.cos (ε₁ + ε₂) ^ 2 - Real.sin (ε₂ - ε₁) ^ 2 =
      (Real.cos ε₁ ^ 2 - Real.sin ε₁ ^ 2) * (Real.cos ε₂ ^ 2 - Real.sin ε₂ ^ 2) := by
    rw [Real.cos_add, Real.sin_sub]
    nlinarith [Real.sin_sq_add_cos_sq ε₁, Real.sin_sq_add_cos_sq ε₂]
  have hsq : ∀ x y : ℝ, x ^ 2 ≤ y ^ 2 → |x| ≤ |y| := fun x y h ↦
    (sq_le_sq₀ (abs_nonneg x) (abs_nonneg y)).mp (by simpa [sq_abs] using h)
  by_cases hc1 : Real.sin ε₁ ^ 2 ≤ Real.cos ε₁ ^ 2 <;>
    by_cases hc2 : Real.sin ε₂ ^ 2 ≤ Real.cos ε₂ ^ 2
  · have hp : 0 ≤ (Real.cos ε₁ ^ 2 - Real.sin ε₁ ^ 2) * (Real.cos ε₂ ^ 2 - Real.sin ε₂ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hc2)
    rw [max_eq_left (hsq _ _ (by linarith)), max_eq_left (hsq _ _ (by linarith)),
      max_eq_left hc1, max_eq_left hc2,
      show Real.cos (ε₂ - ε₁) = Real.cos ε₁ * Real.cos ε₂ + Real.sin ε₁ * Real.sin ε₂ by
        rw [Real.cos_sub]; ring,
      Real.cos_add, div_two_sq_of_abs_add_sub (by
        rw [mul_pow, mul_pow]; exact mul_le_mul hc1 hc2 (sq_nonneg _) (sq_nonneg _)), mul_pow]
  · have hn : (Real.cos ε₁ ^ 2 - Real.sin ε₁ ^ 2) * (Real.cos ε₂ ^ 2 - Real.sin ε₂ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc1) (sub_nonpos.mpr (le_of_not_ge hc2))
    rw [max_eq_right (hsq _ _ (by linarith)), max_eq_right (hsq _ _ (by linarith)),
      max_eq_left hc1, max_eq_right (le_of_not_ge hc2),
      show Real.sin (ε₁ + ε₂) = Real.cos ε₁ * Real.sin ε₂ + Real.sin ε₁ * Real.cos ε₂ by
        rw [Real.sin_add]; ring,
      show Real.sin (ε₂ - ε₁) = Real.cos ε₁ * Real.sin ε₂ - Real.sin ε₁ * Real.cos ε₂ by
        rw [Real.sin_sub]; ring,
      div_two_sq_of_abs_add_sub (by
        rw [mul_pow, mul_pow]; exact mul_le_mul hc1 (le_of_not_ge hc2) (sq_nonneg _) (sq_nonneg _)),
      mul_pow]
  · have hn : (Real.cos ε₁ ^ 2 - Real.sin ε₁ ^ 2) * (Real.cos ε₂ ^ 2 - Real.sin ε₂ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hc1)) (sub_nonneg.mpr hc2)
    rw [max_eq_right (hsq _ _ (by linarith)), max_eq_right (hsq _ _ (by linarith)),
      max_eq_right (le_of_not_ge hc1), max_eq_left hc2, Real.sin_add,
      show Real.sin (ε₂ - ε₁) = -(Real.sin ε₁ * Real.cos ε₂ - Real.cos ε₁ * Real.sin ε₂) by
        rw [Real.sin_sub]; ring,
      abs_neg, div_two_sq_of_abs_add_sub (by
        rw [mul_pow, mul_pow]; exact mul_le_mul (le_of_not_ge hc1) hc2 (sq_nonneg _) (sq_nonneg _)),
      mul_pow]
  · have hp : 0 ≤ (Real.cos ε₁ ^ 2 - Real.sin ε₁ ^ 2) * (Real.cos ε₂ ^ 2 - Real.sin ε₂ ^ 2) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge hc1))
        (sub_nonpos.mpr (le_of_not_ge hc2))
    rw [max_eq_left (hsq _ _ (by linarith)), max_eq_left (hsq _ _ (by linarith)),
      max_eq_right (le_of_not_ge hc1), max_eq_right (le_of_not_ge hc2),
      show Real.cos (ε₂ - ε₁) = Real.sin ε₁ * Real.sin ε₂ + Real.cos ε₁ * Real.cos ε₂ by
        rw [Real.cos_sub]; ring,
      show Real.cos (ε₁ + ε₂) = -(Real.sin ε₁ * Real.sin ε₂ - Real.cos ε₁ * Real.cos ε₂) by
        rw [Real.cos_add]; ring,
      abs_neg, div_two_sq_of_abs_add_sub (by
        rw [mul_pow, mul_pow]
        exact mul_le_mul (le_of_not_ge hc1) (le_of_not_ge hc2) (sq_nonneg _) (sq_nonneg _)),
      mul_pow]

private lemma sin_sq_le_cos_sq_of_abs_le_pi_div_four {x : ℝ} (hx : |x| ≤ Real.pi / 4) :
    Real.sin x ^ 2 ≤ Real.cos x ^ 2 := by
  have hcos_sq : Real.cos x ^ 2 - Real.sin x ^ 2 = Real.cos (2 * x) :=
    (Real.cos_two_mul' x).symm
  have h2 : Real.cos (2 * x) ≥ 0 := by
    rw [← Real.cos_abs]
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [abs_nonneg (2 * x), Real.pi_pos]
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
  linarith

/-- On the physical parameter box `|ε₁| ≤ π/4, |ε₂| ≤ π/4`, the Uhlmann fidelity between
the maximally mixed state and `ρ_{\tilde{U}}` equals `cos(ε₁)^2 * cos(ε₂)^2` (line 784). -/
theorem uhlmannFidelity_minimalGate {ε₁ ε₂ : ℝ}
    (h₁ : |ε₁| ≤ Real.pi / 4) (h₂ : |ε₂| ≤ Real.pi / 4) :
    uhlmannFidelity ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ((1 / 4 : ℂ) •
          (reshuffleGate (minimalGate ε₁ ε₂) * (reshuffleGate (minimalGate ε₁ ε₂))ᴴ)) =
      Real.cos ε₁ ^ 2 * Real.cos ε₂ ^ 2 := by
  rw [uhlmannFidelity_minimalGate_general,
    max_eq_left (sin_sq_le_cos_sq_of_abs_le_pi_div_four h₁),
    max_eq_left (sin_sq_le_cos_sq_of_abs_le_pi_div_four h₂)]

/-- Case I (`ε₂ = 0`) and Case II (`ε₂ = ε₁`) maximize and minimize the dual-unitarity fidelity
`F(ρ_∞, ρ_{\tilde{U}})` over `0 ≤ ε₂ ≤ ε₁ ≤ π / 4`. -/
theorem uhlmannFidelity_minimalGate_extremal {ε₁ ε₂ : ℝ}
    (h₀ : 0 ≤ ε₂) (h₂₁ : ε₂ ≤ ε₁) (h₁ : ε₁ ≤ Real.pi / 4) :
    uhlmannFidelity ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ((1 / 4 : ℂ) •
          (reshuffleGate (minimalGate ε₁ ε₁) * (reshuffleGate (minimalGate ε₁ ε₁))ᴴ)) ≤
      uhlmannFidelity ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ((1 / 4 : ℂ) •
          (reshuffleGate (minimalGate ε₁ ε₂) * (reshuffleGate (minimalGate ε₁ ε₂))ᴴ)) ∧
    uhlmannFidelity ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ((1 / 4 : ℂ) •
          (reshuffleGate (minimalGate ε₁ ε₂) * (reshuffleGate (minimalGate ε₁ ε₂))ᴴ)) ≤
      uhlmannFidelity ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ((1 / 4 : ℂ) •
          (reshuffleGate (minimalGate ε₁ 0) * (reshuffleGate (minimalGate ε₁ 0))ᴴ)) := by
  have ha1 : |ε₁| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith [Real.pi_pos], h₁⟩
  have ha2 : |ε₂| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith [Real.pi_pos], h₂₁.trans h₁⟩
  have ha0 : |(0 : ℝ)| ≤ Real.pi / 4 := by simp only [abs_zero]; positivity
  rw [uhlmannFidelity_minimalGate ha1 ha1, uhlmannFidelity_minimalGate ha1 ha2,
    uhlmannFidelity_minimalGate ha1 ha0, Real.cos_zero, one_pow, mul_one]
  have hpi : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
  have h01 : 0 ≤ ε₁ := h₀.trans h₂₁
  have hcos1 : 0 ≤ Real.cos ε₁ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_le : Real.cos ε₁ ≤ Real.cos ε₂ :=
    Real.strictAntiOn_cos.antitoneOn ⟨h₀, (h₂₁.trans h₁).trans hpi⟩ ⟨h01, h₁.trans hpi⟩ h₂₁
  have hcos_sq_le : Real.cos ε₁ ^ 2 ≤ Real.cos ε₂ ^ 2 :=
    (sq_le_sq₀ hcos1 (hcos1.trans hcos_le)).mpr hcos_le
  have hcos2_sq_le : Real.cos ε₂ ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_le_one ε₂]
  constructor
  · exact mul_le_mul_of_nonneg_left hcos_sq_le (sq_nonneg _)
  · exact mul_le_of_le_one_right (sq_nonneg _) hcos2_sq_le

end Papers.arxiv_2402_19096
