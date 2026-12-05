module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Vishnu Iyer, William
   Kretschmer, Daniel Liang, "Agnostic Tomography of Stabilizer Product States",
   arXiv:2404.03813, https://arxiv.org/abs/2404.03813, DOI:
   https://doi.org/10.22331/q-2026-03-13-2027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2404_03813.PauliWeyl

/-!
# Stabilizer States, Stabilizer Product States, and S-Basis Measurements

This module formalizes Section 2.3 and Equation (eq:stabilizer_sum) of
Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`):

* Unsigned stabilizer groups `Stab_±(|ψ⟩)` and general stabilizer states (`|Stab_±(|ψ⟩)| = 2^n`).
* Single-qubit stabilizer states `|0⟩, |1⟩, |+⟩, |-⟩, |i⟩, |-i⟩` and `n`-qubit stabilizer product
  states `StabProd_n = {|0⟩, |1⟩, |+⟩, |-⟩, |i⟩, |-i⟩}^{⊗ n}`.
* Stabilizer product fidelity `F_{StabProd_n}` for pure states and mixed states.
* The projective `S`-basis measurement `stabProdBasisPOVM` for any stabilizer product group `S`.
* Exact symplectic self-duality `∑_{x ∈ S} (-1)^{[x, a]} = 2^n · 1_{a ∈ S}` and the signed
  stabilizer-group expansion `|φ⟩⟨φ| = 2^{-n} ∑_{x ∈ S} tr(W_x |φ⟩⟨φ|) W_x` for every
  stabilizer state `|φ⟩`.

## Main definitions

* `Papers.arxiv_2404_03813.unsignedStabGroup`
* `Papers.arxiv_2404_03813.IsStabilizerState`
* `Papers.arxiv_2404_03813.stab1State`
* `Papers.arxiv_2404_03813.StabProdDesc`
* `Papers.arxiv_2404_03813.stabProdState`
* `Papers.arxiv_2404_03813.stabProdFidelityPure`
* `Papers.arxiv_2404_03813.stabProdFidelity`
* `Papers.arxiv_2404_03813.stabProdBasisPOVM`

## Main results

* `Papers.arxiv_2404_03813.trace_pureState_mul`,
  `Papers.arxiv_2404_03813.trace_pureState_mul_pureState_re`
* `Papers.arxiv_2404_03813.unsignedStabGroup_stabProdState`
* `Papers.arxiv_2404_03813.isStabilizerState_stabProdState`
* `Papers.arxiv_2404_03813.stabProdFidelity_pureState`
* `Papers.arxiv_2404_03813.sum_signVal_symplecticInner_stab`
* `Papers.arxiv_2404_03813.pureState_eq_avg_signed_stab`

## References

* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Section 2.3 and Appendix A.3.
-/

public section

namespace Papers.arxiv_2404_03813

open Finset BigOperators Matrix
open Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-! ### Unsigned stabilizer group and general stabilizer states -/

/-- The unsigned stabilizer group `Stab_±(|ψ⟩) = {P ∈ 𝒫_n : P|ψ⟩ = ±|ψ⟩}` (`main.tex:464`). -/
noncomputable def unsignedStabGroup {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) : Finset (WeylIndex n) := by
  classical
  exact Finset.univ.filter fun x : WeylIndex n =>
    weylOp x *ᵥ ψ.ofLp = ψ.ofLp ∨ weylOp x *ᵥ ψ.ofLp = -ψ.ofLp

lemma mem_unsignedStabGroup_iff {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → Bool))
    (x : WeylIndex n) :
    x ∈ unsignedStabGroup ψ ↔
      weylOp x *ᵥ ψ.ofLp = ψ.ofLp ∨ weylOp x *ᵥ ψ.ofLp = -ψ.ofLp := by
  classical
  simp [unsignedStabGroup]

/-- A pure `n`-qubit state `|ψ⟩` is a **stabilizer state** iff `‖ψ‖ = 1` and
`|Stab_±(|ψ⟩)| = 2^n` (`main.tex:466`). -/
structure IsStabilizerState {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → Bool)) : Prop where
  /-- A stabilizer state is a unit vector. -/
  norm_eq_one : ‖ψ‖ = 1
  /-- Its unsigned stabilizer group has cardinality `2^n`. -/
  card_unsignedStabGroup : #(unsignedStabGroup ψ) = 2 ^ n

/-! ### Trace and inner-product identities for pure states -/

/-- `tr(A |ψ⟩⟨ψ|) = ⟨ψ|A|ψ⟩ = star ψ ⬝ᵥ (A *ᵥ ψ)`. -/
lemma trace_mul_pureState {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  have hp : pureState ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    ext i j; exact pureState_apply ψ i j
  rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- `tr(|φ⟩⟨φ| ρ) = ⟨φ|ρ|φ⟩`. -/
lemma trace_pureState_mul {ι : Type*} [Fintype ι]
    (φ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    (pureState φ * ρ).trace = star φ.ofLp ⬝ᵥ (ρ *ᵥ φ.ofLp) := by
  rw [Matrix.trace_mul_comm, trace_mul_pureState]

/-- `star φ ⬝ᵥ ψ = inner ℂ φ ψ` on `EuclideanSpace ℂ ι`. -/
lemma dotProduct_star_eq_inner {ι : Type*} [Fintype ι]
    (φ ψ : EuclideanSpace ℂ ι) :
    star φ.ofLp ⬝ᵥ ψ.ofLp = inner ℂ φ ψ := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Pi.star_apply, RCLike.inner_apply, mul_comm, Complex.star_def]

/-- `tr(|φ⟩⟨φ| |ψ⟩⟨ψ|) = ‖⟨φ|ψ⟩‖^2` (as a complex number). -/
lemma trace_pureState_mul_pureState {ι : Type*} [Fintype ι]
    (φ ψ : EuclideanSpace ℂ ι) :
    (pureState φ * pureState ψ).trace = ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_pureState_mul]
  have hmv : pureState ψ *ᵥ φ.ofLp = (star ψ.ofLp ⬝ᵥ φ.ofLp) • ψ.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmv, dotProduct_smul, smul_eq_mul, dotProduct_star_eq_inner, dotProduct_star_eq_inner,
    ← inner_conj_symm φ ψ, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.norm_conj]

/-- Real part of `tr(|φ⟩⟨φ| |ψ⟩⟨ψ|)` equals `‖⟨φ|ψ⟩‖^2`. -/
lemma trace_pureState_mul_pureState_re {ι : Type*} [Fintype ι]
    (φ ψ : EuclideanSpace ℂ ι) :
    ((pureState φ * pureState ψ).trace).re = ‖inner ℂ φ ψ‖ ^ 2 := by
  rw [trace_pureState_mul_pureState, Complex.ofReal_re]

/-- For a Hermitian matrix `H` and pure state `|ψ⟩`, `tr(H |ψ⟩⟨ψ|)` is real. -/
lemma trace_hermitian_mul_pureState_im {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (H * pureState ψ).trace.im = 0 := by
  have hconj : star (H * pureState ψ).trace = (H * pureState ψ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq,
      (posSemidef_pureState ψ).isHermitian.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For a Weyl operator `W_x` and pure state `|ψ⟩`, `tr(W_x |ψ⟩⟨ψ|)` is real. -/
lemma trace_weylOp_mul_pureState_im {n : ℕ} (x : WeylIndex n)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    (weylOp x * pureState ψ).trace.im = 0 :=
  trace_hermitian_mul_pureState_im (weylOp_isHermitian x) ψ

/-- For a Hermitian density matrix `ρ`, `tr(W_x ρ)` is real. -/
lemma trace_weylOp_mul_hermitian_im {n : ℕ} (x : WeylIndex n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (weylOp x * ρ).trace.im = 0 := by
  have hconj : star (weylOp x * ρ).trace = (weylOp x * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      (weylOp_isHermitian x).eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- `tr(A * A) = 2^{-n} ∑_x tr(W_x A)^2` for any complex matrix `A`. -/
lemma trace_mul_self_eq_sum_trace_weylOp_sq {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (A * A).trace = ((2 : ℂ) ^ n)⁻¹ * ∑ x : WeylIndex n, (weylOp x * A).trace ^ 2 := by
  conv_lhs => rw [matrix_eq_sum_trace_weylOp A]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_weylOp_mul]
  have hinner : ∀ x : WeylIndex n,
      ∑ y : WeylIndex n,
        (weylOp x * A).trace * (weylOp y * A).trace * (if x = y then (2 : ℂ) ^ n else 0) =
      (2 : ℂ) ^ n * (weylOp x * A).trace ^ 2 := fun x => by
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx; simp [hyx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hinner, ← Finset.mul_sum]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2ne]

/-! ### Single-qubit stabilizer states -/

private noncomputable def invSqrt2C : ℂ := ((Real.sqrt 2 : ℂ))⁻¹

private lemma invSqrt2C_mul_self : invSqrt2C * invSqrt2C = (2 : ℂ)⁻¹ := by
  dsimp only [invSqrt2C]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma invSqrt2C_sq : invSqrt2C ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, invSqrt2C_mul_self]

private lemma star_invSqrt2C : star invSqrt2C = invSqrt2C := by
  dsimp only [invSqrt2C]
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The 6 single-qubit stabilizer states (`main.tex:470-481`), indexed by Pauli axis
`a ∈ {X, Y, Z}` and eigenvalue sign `s : Bool` (`false ↦ +1`, `true ↦ -1`):
* `(.Z, false) = |0⟩`, `(.Z, true) = |1⟩`
* `(.X, false) = |+⟩`, `(.X, true) = |-⟩`
* `(.Y, false) = |i⟩`, `(.Y, true) = |-i⟩`. -/
noncomputable def stab1State (a : PauliAxis) (s : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 <| match a, s with
    | .Z, false => fun b => if b then 0 else 1
    | .Z, true => fun b => if b then 1 else 0
    | .X, false => fun _ => invSqrt2C
    | .X, true => fun b => if b then -invSqrt2C else invSqrt2C
    | .Y, false => fun b => if b then Complex.I * invSqrt2C else invSqrt2C
    | .Y, true => fun b => if b then -Complex.I * invSqrt2C else invSqrt2C

lemma stab1State_Z_false_apply (b : Bool) :
    (stab1State .Z false).ofLp b = if b then 0 else 1 := by rfl

/-- Eigenstate relations for single-qubit stabilizer states (`main.tex:483-495`):
`X|±⟩ = ±|±⟩`, `Y|±i⟩ = ±|±i⟩`, `Z|0⟩ = |0⟩`, `Z|1⟩ = -|1⟩`. -/
theorem pauli1Mat_mulVec_stab1State (a : PauliAxis) (s : Bool) :
    a.toPauli1.toMatrix *ᵥ (stab1State a s).ofLp =
      (signVal s : ℂ) • (stab1State a s).ofLp := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul]
  cases a <;> cases s <;> cases b <;>
    simp only [PauliAxis.toPauli1_X, PauliAxis.toPauli1_Y, PauliAxis.toPauli1_Z,
      Pauli1.toMatrix_X, Pauli1.toMatrix_Y, Pauli1.toMatrix_Z,
      stab1State, pauliX_apply, pauliY_apply, pauliZ_apply, signVal_false, signVal_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.ofReal_one, Complex.ofReal_neg] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Orthonormality of single-qubit stabilizer states along the same axis. -/
theorem inner_stab1State (a : PauliAxis) (s t : Bool) :
    inner ℂ (stab1State a s) (stab1State a t) = if s = t then 1 else 0 := by
  rw [← dotProduct_star_eq_inner]
  simp only [dotProduct, Fintype.sum_bool, Pi.star_apply]
  cases a <;> cases s <;> cases t <;>
    simp only [stab1State, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      star_mul', star_neg, star_one, star_zero, Complex.star_def, Complex.conj_I,
      show (starRingEnd ℂ) invSqrt2C = invSqrt2C from star_invSqrt2C] <;>
    ring_nf <;> simp only [invSqrt2C_sq, Complex.I_sq] <;> norm_num

/-- Every single-qubit stabilizer state has unit norm. -/
theorem norm_stab1State (a : PauliAxis) (s : Bool) : ‖stab1State a s‖ = 1 := by
  have h := inner_stab1State a s s
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h
  have hsq : ‖stab1State a s‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (stab1State a s)]

/-- Single-qubit Pauli expectation values on `stab1State a s`:
`1` for `I`, `±1` for `a`, and `0` for the other two non-identity Paulis. -/
theorem pauli1Mat_expect_stab1State (a : PauliAxis) (s : Bool) (P : Pauli1) :
    star (stab1State a s).ofLp ⬝ᵥ (P.toMatrix *ᵥ (stab1State a s).ofLp) =
      if P = .I then 1 else if P = a.toPauli1 then (signVal s : ℂ) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.star_apply]
  cases a <;> cases s <;> cases P <;>
    simp only [PauliAxis.toPauli1_X, PauliAxis.toPauli1_Y, PauliAxis.toPauli1_Z,
      Pauli1.toMatrix_I, Pauli1.toMatrix_X, Pauli1.toMatrix_Y, Pauli1.toMatrix_Z,
      stab1State, pauliX_apply, pauliY_apply, pauliZ_apply, Matrix.one_apply,
      signVal_false, signVal_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false, reduceCtorEq, ↓reduceIte,
      Complex.ofReal_one, Complex.ofReal_neg, star_mul', star_neg, star_one, star_zero,
      Complex.star_def, Complex.conj_I,
      show (starRingEnd ℂ) invSqrt2C = invSqrt2C from star_invSqrt2C] <;>
    ring_nf <;> simp only [invSqrt2C_sq, Complex.I_sq] <;> norm_num

/-- Single-qubit completeness relation: `∑_s |φ_{a,s}⟩⟨φ_{a,s}| = I`. -/
lemma sum_pureState_stab1State (a : PauliAxis) :
    ∑ s : Bool, pureState (stab1State a s) = 1 := by
  ext u v
  simp only [Matrix.sum_apply, Fintype.sum_bool, pureState_apply, Matrix.one_apply]
  cases a <;> cases u <;> cases v <;>
    simp only [stab1State, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      star_mul', star_neg, star_one, star_zero, Complex.star_def, Complex.conj_I,
      show (starRingEnd ℂ) invSqrt2C = invSqrt2C from star_invSqrt2C] <;>
    ring_nf <;> simp only [invSqrt2C_sq, Complex.I_sq] <;> norm_num

/-! ### `n`-qubit stabilizer product states and `S`-basis measurements -/

/-- Classical description of an `n`-qubit stabilizer product state:
a stabilizer product group (`axes : Fin n → PauliAxis`) and `n` eigenvalue signs
(`signs : Fin n → Bool`), specifying one of the `6^n` states in `StabProd_n` (`main.tex:470`). -/
abbrev StabProdDesc (n : ℕ) : Type := StabProdGroup n × (Fin n → Bool)

/-- The `n`-qubit stabilizer product state `⊗_{j=1}^n |φ_{axes j, signs j}⟩` (`main.tex:470`). -/
noncomputable def stabProdState {n : ℕ} (axes : StabProdGroup n) (signs : Fin n → Bool) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun u : Fin n → Bool => ∏ j : Fin n, (stab1State (axes j) (signs j)).ofLp (u j)

lemma stabProdState_apply {n : ℕ} (axes : StabProdGroup n) (signs : Fin n → Bool)
    (u : Fin n → Bool) :
    (stabProdState axes signs).ofLp u = ∏ j : Fin n, (stab1State (axes j) (signs j)).ofLp (u j) :=
  by rfl

/-- Inner product of two stabilizer product states sharing the same axes:
they form an orthonormal basis of `ℂ^{2^n}` (`main.tex:506`). -/
theorem inner_stabProdState_same_axes {n : ℕ} (axes : StabProdGroup n)
    (s t : Fin n → Bool) :
    inner ℂ (stabProdState axes s) (stabProdState axes t) = if s = t then 1 else 0 := by
  rw [← dotProduct_star_eq_inner]
  simp only [dotProduct, Pi.star_apply, stabProdState_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b =>
    star ((stab1State (axes j) (s j)).ofLp b) * (stab1State (axes j) (t j)).ofLp b)]
  have hfactor : ∀ j : Fin n,
      ∑ b : Bool, star ((stab1State (axes j) (s j)).ofLp b) *
        (stab1State (axes j) (t j)).ofLp b =
      if s j = t j then 1 else 0 := fun j => by
    have h := inner_stab1State (axes j) (s j) (t j)
    rw [← dotProduct_star_eq_inner] at h
    simpa [dotProduct, Pi.star_apply] using h
  simp_rw [hfactor]
  by_cases hst : s = t
  · subst hst; simp
  · simp only [hst, ↓reduceIte]
    have hex : ∃ j : Fin n, s j ≠ t j := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Every `n`-qubit stabilizer product state has unit norm. -/
theorem norm_stabProdState {n : ℕ} (axes : StabProdGroup n) (signs : Fin n → Bool) :
    ‖stabProdState axes signs‖ = 1 := by
  have h := inner_stabProdState_same_axes axes signs signs
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h
  have hsq : ‖stabProdState axes signs‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (stabProdState axes signs)]

/-- Action of a Weyl operator `W_x` on `stabProdState axes signs` factorizes across qubits. -/
lemma weylOp_mulVec_stabProdState {n : ℕ} (x : WeylIndex n)
    (axes : StabProdGroup n) (signs : Fin n → Bool) (u : Fin n → Bool) :
    (weylOp x *ᵥ (stabProdState axes signs).ofLp) u =
      ∏ j : Fin n, ((weylCoord x j).toMatrix *ᵥ (stab1State (axes j) (signs j)).ofLp) (u j) := by
  simp only [Matrix.mulVec, dotProduct, weylOp_apply_eq_prod, stabProdState_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j b =>
    (weylCoord x j).toMatrix (u j) b * (stab1State (axes j) (signs j)).ofLp b)).symm

/-- Expectation value `⟨φ|W_x|φ⟩` on a stabilizer product state factorizes across qubits. -/
lemma expect_weylOp_stabProdState {n : ℕ} (x : WeylIndex n)
    (axes : StabProdGroup n) (signs : Fin n → Bool) :
    star (stabProdState axes signs).ofLp ⬝ᵥ (weylOp x *ᵥ (stabProdState axes signs).ofLp) =
      ∏ j : Fin n,
        if weylCoord x j = .I then (1 : ℂ)
        else if weylCoord x j = (axes j).toPauli1 then (signVal (signs j) : ℂ) else 0 := by
  simp only [dotProduct, Pi.star_apply, stabProdState_apply, weylOp_mulVec_stabProdState,
    star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b =>
    star ((stab1State (axes j) (signs j)).ofLp b) *
      ((weylCoord x j).toMatrix *ᵥ (stab1State (axes j) (signs j)).ofLp) b)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := pauli1Mat_expect_stab1State (axes j) (signs j) (weylCoord x j)
  simpa [dotProduct, Pi.star_apply] using h

/-- The unsigned stabilizer group of `stabProdState axes signs` is precisely
`stabProdGroupSet axes` (`main.tex:505`). -/
theorem unsignedStabGroup_stabProdState {n : ℕ} (axes : StabProdGroup n) (signs : Fin n → Bool) :
    unsignedStabGroup (stabProdState axes signs) = stabProdGroupSet axes := by
  ext x
  rw [mem_unsignedStabGroup_iff, mem_stabProdGroupSet_iff]
  constructor
  · intro hx j
    by_contra hnot
    push Not at hnot
    have hexp := expect_weylOp_stabProdState x axes signs
    have h0 : star (stabProdState axes signs).ofLp ⬝ᵥ
        (weylOp x *ᵥ (stabProdState axes signs).ofLp) = 0 := by
      rw [hexp]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hnot.1, hnot.2])
    have h1 : star (stabProdState axes signs).ofLp ⬝ᵥ (stabProdState axes signs).ofLp = 1 := by
      rw [dotProduct_star_eq_inner, inner_self_eq_norm_sq_to_K, norm_stabProdState]
      simp
    rcases hx with hpos | hneg
    · rw [hpos, h1] at h0; exact one_ne_zero h0
    · rw [hneg, dotProduct_neg, h1] at h0; norm_num at h0
  · intro hx
    have hmv : ∀ u : Fin n → Bool,
        (weylOp x *ᵥ (stabProdState axes signs).ofLp) u =
        (∏ j : Fin n, if weylCoord x j = .I then (1 : ℂ) else (signVal (signs j) : ℂ)) *
          (stabProdState axes signs).ofLp u := fun u => by
      rw [weylOp_mulVec_stabProdState, stabProdState_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases hx j with hI | hA
      · simp [hI, Pauli1.toMatrix_I]
      · rw [hA]
        have heig := congrFun (pauli1Mat_mulVec_stab1State (axes j) (signs j)) (u j)
        simp only [Pi.smul_apply, smul_eq_mul] at heig
        simp [PauliAxis.toPauli1_ne_I, heig]
    have hprod_pm : (∏ j : Fin n,
        if weylCoord x j = .I then (1 : ℂ) else (signVal (signs j) : ℂ)) = 1 ∨
        (∏ j : Fin n,
        if weylCoord x j = .I then (1 : ℂ) else (signVal (signs j) : ℂ)) = -1 := by
      have hpm : ∀ j : Fin n,
          (if weylCoord x j = .I then (1 : ℂ) else (signVal (signs j) : ℂ)) = 1 ∨
          (if weylCoord x j = .I then (1 : ℂ) else (signVal (signs j) : ℂ)) = -1 := fun j => by
        split_ifs
        · exact Or.inl rfl
        · cases signs j <;> simp [signVal]
      have hsq : (∏ j : Fin n,
          if weylCoord x j = .I then (1 : ℂ) else (signVal (signs j) : ℂ)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun j _ => ?_
        rcases hpm j with h | h <;> simp [h]
      exact sq_eq_one_iff.mp hsq
    rcases hprod_pm with h1 | hm1
    · left; ext u; rw [hmv u, h1, one_mul]
    · right; ext u; rw [hmv u, hm1, neg_one_mul]; rfl

/-- Every stabilizer product state is a stabilizer state (`main.tex:467`). -/
theorem isStabilizerState_stabProdState {n : ℕ} (axes : StabProdGroup n) (signs : Fin n → Bool) :
    IsStabilizerState (stabProdState axes signs) :=
  ⟨norm_stabProdState axes signs, by
    rw [unsignedStabGroup_stabProdState, card_stabProdGroupSet]⟩

/-- **Stabilizer product fidelity** of a pure state `|ψ⟩` (`main.tex:498`):
`F_{StabProd_n}(|ψ⟩) = max_{|φ⟩ ∈ StabProd_n} |⟨φ|ψ⟩|^2`. -/
noncomputable def stabProdFidelityPure {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun d : StabProdDesc n =>
    ‖inner ℂ (stabProdState d.1 d.2) ψ‖ ^ 2

/-- **Stabilizer product fidelity** of a mixed state `ρ` (`main.tex:1030`):
`F_{StabProd_n}(ρ) = max_{|φ⟩ ∈ StabProd_n} ⟨φ|ρ|φ⟩`. -/
noncomputable def stabProdFidelity {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun d : StabProdDesc n =>
    ((pureState (stabProdState d.1 d.2) * ρ).trace).re

/-- Pure-state and mixed-state stabilizer product fidelities agree on `|ψ⟩⟨ψ|`. -/
theorem stabProdFidelity_pureState {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    stabProdFidelity (pureState ψ) = stabProdFidelityPure ψ := by
  dsimp only [stabProdFidelity, stabProdFidelityPure]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun d _ => ?_
  exact trace_pureState_mul_pureState_re (stabProdState d.1 d.2) ψ

/-- There exists an optimal stabilizer product state attaining `stabProdFidelity ρ`. -/
lemma exists_stabProdDesc_eq_stabProdFidelity {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∃ d : StabProdDesc n,
      ((pureState (stabProdState d.1 d.2) * ρ).trace).re = stabProdFidelity ρ := by
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun d : StabProdDesc n => ((pureState (stabProdState d.1 d.2) * ρ).trace).re)
  exact ⟨d, hd.symm⟩

/-- Every stabilizer product state has fidelity at most `stabProdFidelity ρ`. -/
lemma fidelity_le_stabProdFidelity {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (d : StabProdDesc n) :
    ((pureState (stabProdState d.1 d.2) * ρ).trace).re ≤ stabProdFidelity ρ :=
  Finset.le_sup' (f := fun d : StabProdDesc n =>
    ((pureState (stabProdState d.1 d.2) * ρ).trace).re) (Finset.mem_univ d)

/-- The projective **`S`-basis measurement** associated with a stabilizer product group
`axes : StabProdGroup n` (`main.tex:506-515`): measuring each qubit in the eigenbasis of
`axes j ∈ {X, Y, Z}` yields outcome `signs : Fin n → Bool` with effect
`|φ_{axes, signs}⟩⟨φ_{axes, signs}|`. -/
noncomputable def stabProdBasisPOVM {n : ℕ} (axes : StabProdGroup n) :
    POVM (Fin n → Bool) (Fin n → Bool) where
  effect signs := pureState (stabProdState axes signs)
  posSemidef signs := posSemidef_pureState (stabProdState axes signs)
  sum_effect := by
    ext u v
    simp only [Matrix.sum_apply, pureState_apply, stabProdState_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j s =>
      (stab1State (axes j) s).ofLp (u j) * star ((stab1State (axes j) s).ofLp (v j)))]
    have hcoord : ∀ j : Fin n,
        ∑ s : Bool, (stab1State (axes j) s).ofLp (u j) *
          star ((stab1State (axes j) s).ofLp (v j)) =
        if u j = v j then 1 else 0 := fun j => by
      have h := congrFun (congrFun (sum_pureState_stab1State (axes j)) (u j)) (v j)
      simpa [Matrix.sum_apply, pureState_apply, Matrix.one_apply] using h
    simp_rw [hcoord, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      have hex : ∃ j : Fin n, u j ≠ v j := by
        by_contra hall; push Not at hall; exact huv (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma stabProdBasisPOVM_densityProb {n : ℕ} (axes : StabProdGroup n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (signs : Fin n → Bool) :
    (stabProdBasisPOVM axes).densityProb ρ signs =
      ((pureState (stabProdState axes signs) * ρ).trace).re := by rfl

lemma stabProdBasisPOVM_prob {n : ℕ} (axes : StabProdGroup n)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (signs : Fin n → Bool) :
    (stabProdBasisPOVM axes).prob ψ signs =
      ‖inner ℂ (stabProdState axes signs) ψ‖ ^ 2 := by
  rw [← POVM.densityProb_pureState, stabProdBasisPOVM_densityProb, trace_pureState_mul_pureState_re]

/-! ### Symplectic self-duality and stabilizer expansion for general stabilizer states -/

lemma zero_mem_unsignedStabGroup {n : ℕ} (φ : EuclideanSpace ℂ (Fin n → Bool)) :
    (0 : WeylIndex n) ∈ unsignedStabGroup φ := by
  rw [mem_unsignedStabGroup_iff, weylOp_zero, Matrix.one_mulVec]
  exact Or.inl rfl

lemma unsignedStabGroup_add_mem {n : ℕ} {φ : EuclideanSpace ℂ (Fin n → Bool)}
    (hφ : ‖φ‖ = 1) {x y : WeylIndex n}
    (hx : x ∈ unsignedStabGroup φ) (hy : y ∈ unsignedStabGroup φ) :
    x + y ∈ unsignedStabGroup φ := by
  rw [mem_unsignedStabGroup_iff] at hx hy ⊢
  obtain ⟨α, hα, hmul⟩ := weylOp_mul_eq_phase_mul x y
  have hφne : φ.ofLp ≠ 0 := by
    intro h0
    have hnorm : ‖φ‖ = 0 := by
      have : φ = 0 := WithLp.ofLp_injective 2 h0
      simp [this]
    linarith
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hα
    exact zero_ne_one hα
  have hxy : weylOp x *ᵥ (weylOp y *ᵥ φ.ofLp) = φ.ofLp ∨
      weylOp x *ᵥ (weylOp y *ᵥ φ.ofLp) = -φ.ofLp := by
    rcases hx with hx1 | hx1 <;> rcases hy with hy1 | hy1
    · left; rw [hy1, hx1]
    · right; rw [hy1, Matrix.mulVec_neg, hx1]
    · right; rw [hy1, hx1]
    · left; rw [hy1, Matrix.mulVec_neg, hx1, neg_neg]
  rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec] at hxy
  have hstep : ∀ s : ℂ, (s = 1 ∨ s = -1) → α • (weylOp (x + y) *ᵥ φ.ofLp) = s • φ.ofLp →
      weylOp (x + y) *ᵥ φ.ofLp = φ.ofLp ∨ weylOp (x + y) *ᵥ φ.ofLp = -φ.ofLp := by
    intro s hs hEq
    have hmv : weylOp (x + y) *ᵥ φ.ofLp = (α⁻¹ * s) • φ.ofLp := by
      have := congrArg (fun v => α⁻¹ • v) hEq
      simp only [smul_smul, inv_mul_cancel₀ hα_ne, one_smul] at this
      exact this
    have hsq_vec : ((α⁻¹ * s) ^ 2) • φ.ofLp = φ.ofLp := by
      calc ((α⁻¹ * s) ^ 2) • φ.ofLp
          = (α⁻¹ * s) • ((α⁻¹ * s) • φ.ofLp) := by rw [smul_smul, sq]
        _ = (α⁻¹ * s) • (weylOp (x + y) *ᵥ φ.ofLp) := by rw [hmv]
        _ = weylOp (x + y) *ᵥ ((α⁻¹ * s) • φ.ofLp) := by rw [Matrix.mulVec_smul]
        _ = weylOp (x + y) *ᵥ (weylOp (x + y) *ᵥ φ.ofLp) := by rw [hmv]
        _ = φ.ofLp := by rw [Matrix.mulVec_mulVec, weylOp_mul_self, Matrix.one_mulVec]
    have hsub : ((α⁻¹ * s) ^ 2 - 1) • φ.ofLp = 0 := by
      rw [sub_smul, one_smul, hsq_vec, sub_self]
    have hsq1 : (α⁻¹ * s) ^ 2 = 1 := by
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hφne
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · left; rw [hmv, h1, one_smul]
    · right; rw [hmv, hm1, neg_one_smul]
  rcases hxy with h1 | hm1
  · exact hstep 1 (Or.inl rfl) (by simpa using h1)
  · exact hstep (-1) (Or.inr rfl) (by simpa using hm1)

/-- Any two elements of `Stab_±(|φ⟩)` commute (`symplecticInner x y = false`). -/
lemma symplecticInner_eq_false_of_mem_unsignedStabGroup {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : ‖φ‖ = 1) {x y : WeylIndex n}
    (hx : x ∈ unsignedStabGroup φ) (hy : y ∈ unsignedStabGroup φ) :
    symplecticInner x y = false := by
  rw [mem_unsignedStabGroup_iff] at hx hy
  have hφne : φ.ofLp ≠ 0 := by
    intro h0
    have hnorm : ‖φ‖ = 0 := by
      have : φ = 0 := WithLp.ofLp_injective 2 h0
      simp [this]
    linarith
  have hcomm_vec : (weylOp x * weylOp y) *ᵥ φ.ofLp = (weylOp y * weylOp x) *ᵥ φ.ofLp := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rcases hx with hx1 | hx1 <;> rcases hy with hy1 | hy1 <;>
      simp [hx1, hy1, Matrix.mulVec_neg]
  rw [weylOp_mul_comm_sign x y, Matrix.smul_mulVec] at hcomm_vec
  have hmv_ne : (weylOp y * weylOp x) *ᵥ φ.ofLp ≠ 0 := by
    rw [← Matrix.mulVec_mulVec]
    rcases hx with hx1 | hx1 <;> rcases hy with hy1 | hy1 <;>
      simp [hx1, hy1, Matrix.mulVec_neg, hφne]
  cases hsymp : symplecticInner x y
  · rfl
  · exfalso
    rw [hsymp] at hcomm_vec
    simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at hcomm_vec
    have h2 : (2 : ℂ) • ((weylOp y * weylOp x) *ᵥ φ.ofLp) = 0 := by
      calc (2 : ℂ) • ((weylOp y * weylOp x) *ᵥ φ.ofLp)
          = (weylOp y * weylOp x) *ᵥ φ.ofLp + (weylOp y * weylOp x) *ᵥ φ.ofLp := by
            rw [two_smul]
        _ = -((weylOp y * weylOp x) *ᵥ φ.ofLp) + (weylOp y * weylOp x) *ᵥ φ.ofLp := by
            conv_lhs => lhs; rw [← hcomm_vec]
        _ = 0 := neg_add_cancel _
    rcases smul_eq_zero.mp h2 with h20 | h0
    · norm_num at h20
    · exact hmv_ne h0

/-- Symplectic Fourier orthogonality of a stabilizer group (`main.tex:999-1003`):
for any stabilizer state `|φ⟩` with `S = Stab_±(|φ⟩)` and any `a ∈ 𝔽₂^{2n}`,
`∑_{x ∈ S} (-1)^{[x, a]} = 2^n` if `a ∈ S`, and `0` otherwise. -/
theorem sum_signVal_symplecticInner_stab {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : IsStabilizerState φ) (a : WeylIndex n) :
    ∑ x ∈ unsignedStabGroup φ, signVal (symplecticInner x a) =
      if a ∈ unsignedStabGroup φ then (2 : ℝ) ^ n else 0 := by
  let S : Finset (WeylIndex n) := unsignedStabGroup φ
  let Sperp : Finset (WeylIndex n) :=
    Finset.univ.filter fun b : WeylIndex n => ∀ y ∈ S, symplecticInner y b = false
  have hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S :=
    fun _ hx _ hy => unsignedStabGroup_add_mem hφ.1 hx hy
  have hS_sub : S ⊆ Sperp := by
    intro b hb
    simp only [Sperp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun y hy => symplecticInner_eq_false_of_mem_unsignedStabGroup hφ.1 hy hb
  have hsum_perp : ∀ b : WeylIndex n,
      ∑ x ∈ S, signVal (symplecticInner x b) = if b ∈ Sperp then (2 : ℝ) ^ n else 0 := by
    intro b
    by_cases hb : b ∈ Sperp
    · simp only [hb, ↓reduceIte]
      have hterm : ∀ x ∈ S, signVal (symplecticInner x b) = 1 := fun x hx => by
        rw [(Finset.mem_filter.mp hb).2 x hx]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : #S = 2 ^ n := hφ.2
      rw [hc]
      norm_cast
    · simp only [hb, ↓reduceIte]
      have hex : ∃ y ∈ S, symplecticInner y b = true := by
        simp only [Sperp, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        push Not at hb
        obtain ⟨y, hy, hne⟩ := hb
        exact ⟨y, hy, Bool.eq_true_of_not_eq_false hne⟩
      obtain ⟨y, hy, hyb⟩ := hex
      have hbij : ∑ x ∈ S, signVal (symplecticInner (x + y) b) =
          ∑ x ∈ S, signVal (symplecticInner x b) := by
        refine Finset.sum_bij (fun x _ => x + y) (fun x hx => hS_add x hx y hy) ?_ ?_
          (fun _ _ => rfl)
        · intro x₁ _ x₂ _ hEq
          calc x₁ = x₁ + y + y := (weylIndex_add_cancel_right x₁ y).symm
            _ = x₂ + y + y := by rw [hEq]
            _ = x₂ := weylIndex_add_cancel_right x₂ y
        · intro z hz
          exact ⟨z + y, hS_add z hz y hy, weylIndex_add_cancel_right z y⟩
      have hneg : ∑ x ∈ S, signVal (symplecticInner (x + y) b) =
          -(∑ x ∈ S, signVal (symplecticInner x b)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [symplecticInner_add_left, signVal_add, hyb]
        simp [signVal]
      linarith
  have hcard_perp : #Sperp = 2 ^ n := by
    have hLHS : ∑ b : WeylIndex n, ∑ x ∈ S, signVal (symplecticInner x b) =
        (#Sperp : ℝ) * (2 : ℝ) ^ n := by
      simp_rw [hsum_perp, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      congr 3
      ext b; simp
    have hRHS : ∑ b : WeylIndex n, ∑ x ∈ S, signVal (symplecticInner x b) =
        (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [Finset.sum_comm]
      have hinner : ∀ x : WeylIndex n,
          ∑ b : WeylIndex n, signVal (symplecticInner x b) =
          if x = 0 then (2 : ℝ) ^ n * (2 : ℝ) ^ n else 0 := fun x => by
        rw [sum_signVal_symplecticInner x]
        split_ifs
        · rw [← mul_pow]; norm_num
        · rfl
      simp_rw [hinner]
      rw [Finset.sum_eq_single (0 : WeylIndex n)]
      · simp
      · intro x _ hx0; simp [hx0]
      · intro h; exact absurd (zero_mem_unsignedStabGroup φ) h
    have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    have heqR : (#Sperp : ℝ) = (2 : ℝ) ^ n := mul_right_cancel₀ h2ne (hLHS.symm.trans hRHS)
    exact_mod_cast heqR
  have hSeq : S = Sperp := Finset.eq_of_subset_of_card_le hS_sub (by rw [hcard_perp, hφ.2])
  rw [hsum_perp a, ← hSeq]

/-- For every `x ∈ Stab_±(|φ⟩)`, `tr(W_x |φ⟩⟨φ|) ∈ {1, -1}`. -/
lemma trace_weylOp_mul_pureState_mem_pm_one {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : ‖φ‖ = 1)
    {x : WeylIndex n} (hx : x ∈ unsignedStabGroup φ) :
    (weylOp x * pureState φ).trace = 1 ∨ (weylOp x * pureState φ).trace = -1 := by
  rw [trace_mul_pureState]
  have h1 : star φ.ofLp ⬝ᵥ φ.ofLp = 1 := by
    rw [dotProduct_star_eq_inner, inner_self_eq_norm_sq_to_K, hφ]; simp
  rcases (mem_unsignedStabGroup_iff φ x).mp hx with hpos | hneg
  · left; rw [hpos, h1]
  · right; rw [hneg, dotProduct_neg, h1]

/-- For every `x ∉ Stab_±(|φ⟩)` of a stabilizer state `|φ⟩`, `tr(W_x |φ⟩⟨φ|) = 0`. -/
lemma trace_weylOp_mul_pureState_eq_zero_of_not_mem {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : IsStabilizerState φ)
    {x : WeylIndex n} (hx : x ∉ unsignedStabGroup φ) :
    (weylOp x * pureState φ).trace = 0 := by
  have htot_c := trace_mul_self_eq_sum_trace_weylOp_sq (pureState φ)
  have hpure_sq : (pureState φ * pureState φ).trace = 1 := by
    rw [trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K, hφ.1]
    simp
  rw [hpure_sq] at htot_c
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hsum_c : ∑ y : WeylIndex n, (weylOp y * pureState φ).trace ^ 2 = (2 : ℂ) ^ n := by
    have := congrArg (fun z : ℂ => (2 : ℂ) ^ n * z) htot_c
    simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at this
    exact this.symm
  have hsum_re : ∑ y : WeylIndex n, ((weylOp y * pureState φ).trace.re) ^ 2 = (2 : ℝ) ^ n := by
    have hre := congrArg Complex.re hsum_c
    rw [Complex.re_sum] at hre
    have hterm : ∀ y : WeylIndex n,
        ((weylOp y * pureState φ).trace ^ 2).re = ((weylOp y * pureState φ).trace.re) ^ 2 := by
      intro y
      rw [sq, sq, Complex.mul_re, trace_weylOp_mul_pureState_im y φ]
      ring
    simp_rw [hterm] at hre
    have h2re : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h2re] at hre
    exact hre
  have hsplit := Finset.sum_add_sum_compl (unsignedStabGroup φ)
    (fun y => ((weylOp y * pureState φ).trace.re) ^ 2)
  have hS_sum : ∑ y ∈ unsignedStabGroup φ, ((weylOp y * pureState φ).trace.re) ^ 2 =
      (2 : ℝ) ^ n := by
    have h1 : ∀ y ∈ unsignedStabGroup φ, ((weylOp y * pureState φ).trace.re) ^ 2 = 1 := by
      intro y hy
      rcases trace_weylOp_mul_pureState_mem_pm_one hφ.1 hy with h | h <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hφ.2]
    norm_cast
  have hcompl_zero :
      ∑ y ∈ (unsignedStabGroup φ)ᶜ, ((weylOp y * pureState φ).trace.re) ^ 2 = 0 := by
    linarith
  have hx_sq : ((weylOp x * pureState φ).trace.re) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hcompl_zero x
      (Finset.mem_compl.mpr hx)
  have hx_re : (weylOp x * pureState φ).trace.re = 0 := sq_eq_zero_iff.mp hx_sq
  exact Complex.ext hx_re (trace_weylOp_mul_pureState_im x φ)

/-- **Signed stabilizer-group density expansion** (`eq:stabilizer_sum`, `main.tex:1014`,
Audenaert–Plenio Eq. (2)):
for every stabilizer state `|φ⟩`, `|φ⟩⟨φ| = 2^{-n} ∑_{x ∈ Stab_±(|φ⟩)} tr(W_x |φ⟩⟨φ|) W_x`. -/
theorem pureState_eq_avg_signed_stab {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : IsStabilizerState φ) :
    pureState φ =
      ((2 : ℂ) ^ n)⁻¹ •
        ∑ x ∈ unsignedStabGroup φ, (weylOp x * pureState φ).trace • weylOp x := by
  conv_lhs => rw [matrix_eq_sum_trace_weylOp (pureState φ)]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [trace_weylOp_mul_pureState_eq_zero_of_not_mem hφ hx, zero_smul]

end Papers.arxiv_2404_03813
