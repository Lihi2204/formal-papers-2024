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

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.PauliTwirl
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles

/-!
# Pauli Operators, Weyl Operators, Local Commutation, and Local Span

This module formalizes Section 2.2 (Pauli operators), Section 2.4 (local commutation `[[P, Q]]` and
local span `⟨⟨S⟩⟩`), and Appendix A.1 (Weyl operators `W_x` and symplectic product `[x, y]`) of
Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`), building on `Cslib.Quantum.pauliString`,
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`.

## Main definitions

* `Papers.arxiv_2404_03813.PauliAxis`: non-identity single-qubit Pauli axis (`X`, `Y`, `Z`).
* `Papers.arxiv_2404_03813.Pauli1`: single-qubit Pauli label (`I`, `X`, `Y`, `Z`).
* `Papers.arxiv_2404_03813.WeylIndex`: phase-space label `x = (a, b) ∈ 𝔽₂^{2n}`.
* `Papers.arxiv_2404_03813.symplecticInner`: symplectic product `[x, y]` over `𝔽₂^{2n}`.
* `Papers.arxiv_2404_03813.weylOp`: Weyl operator `W_x = i^{a' · b'} X^a Z^b`.
* `Papers.arxiv_2404_03813.localAnticommCount`, `LocallyCommutes`: `[[P, Q]]` and `[[P, Q]] = 0`.
* `Papers.arxiv_2404_03813.activeQubits`, `localSpan`: active support `T` and local span `⟨⟨S⟩⟩`.

## Main results

* `Papers.arxiv_2404_03813.weylOp_isHermitian`, `weylOp_mul_self`, `weylOp_mem_unitaryGroup`
* `Papers.arxiv_2404_03813.weylOp_mul_comm_sign`: `W_x W_y = (-1)^{[x, y]} W_y W_x`.
* `Papers.arxiv_2404_03813.weylOp_mul_eq_phase_mul`: `W_x W_y = α W_{x+y}` with `α^4 = 1`.
* `Papers.arxiv_2404_03813.trace_weylOp_mul`: `tr(W_x W_y) = 2^n δ_{x, y}`.
* `Papers.arxiv_2404_03813.matrix_eq_sum_trace_weylOp`: Pauli basis expansion
  `A = 2^{-n} ∑_x tr(W_x A) W_x`.
* `Papers.arxiv_2404_03813.card_localSpan`: `|⟨⟨S⟩⟩| = 2^{|T|}`.
* `Papers.arxiv_2404_03813.card_extensions_localSpan`: there are exactly `3^{n - |T|}`
  stabilizer product groups extending `⟨⟨S⟩⟩`.

## References

* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Sections 2.2, 2.4, and Appendix A.1.
* D. Gross, S. Nezami, M. Walter, *Schur–Weyl duality for the Clifford group with applications*,
  Commun. Math. Phys. 385:1325–1393 (2021).
-/

public section

namespace Papers.arxiv_2404_03813

open Matrix Finset BigOperators Cslib.BitString Cslib.Quantum

/-! ### Single-qubit Pauli labels -/

/-- Non-identity single-qubit Pauli axes `{X, Y, Z}`. -/
inductive PauliAxis : Type
  | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype PauliAxis where
  elems := {.X, .Y, .Z}
  complete := by rintro (_ | _ | _) <;> simp

instance : Nonempty PauliAxis := ⟨.X⟩

@[simp] lemma card_pauliAxis : Fintype.card PauliAxis = 3 := rfl

/-- Single-qubit unsigned Pauli labels `{I, X, Y, Z}`. -/
inductive Pauli1 : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := by rintro (_ | _ | _ | _) <;> simp

@[simp] lemma card_pauli1 : Fintype.card Pauli1 = 4 := rfl

/-- Embed a non-identity Pauli axis `{X, Y, Z}` into `{I, X, Y, Z}`. -/
def PauliAxis.toPauli1 : PauliAxis → Pauli1
  | .X => .X
  | .Y => .Y
  | .Z => .Z

lemma PauliAxis.toPauli1_X : PauliAxis.X.toPauli1 = .X := by rfl
lemma PauliAxis.toPauli1_Y : PauliAxis.Y.toPauli1 = .Y := by rfl
lemma PauliAxis.toPauli1_Z : PauliAxis.Z.toPauli1 = .Z := by rfl

lemma PauliAxis.toPauli1_injective : Function.Injective PauliAxis.toPauli1 := by
  rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | cases h

lemma PauliAxis.toPauli1_ne_I (a : PauliAxis) : a.toPauli1 ≠ .I := by
  cases a <;> decide

/-- Convert a pair of bits `(a, b) ∈ 𝔽₂²` into a single-qubit Pauli `i^{ab} X^a Z^b`. -/
def Pauli1.ofBits : Bool → Bool → Pauli1
  | false, false => .I
  | true, false => .X
  | true, true => .Y
  | false, true => .Z

/-- Convert a single-qubit Pauli into its `(a, b) ∈ 𝔽₂²` label. -/
def Pauli1.toBits : Pauli1 → Bool × Bool
  | .I => (false, false)
  | .X => (true, false)
  | .Y => (true, true)
  | .Z => (false, true)

/-- Bijection between `{I, X, Y, Z}` and `Bool × Bool`. -/
def Pauli1.equivBits : Pauli1 ≃ Bool × Bool where
  toFun := Pauli1.toBits
  invFun p := Pauli1.ofBits p.1 p.2
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl

/-- Matrix representation of a single-qubit Pauli operator in `Matrix Bool Bool ℂ`. -/
noncomputable def Pauli1.toMatrix : Pauli1 → Matrix Bool Bool ℂ
  | .I => 1
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

lemma Pauli1.toMatrix_I : Pauli1.I.toMatrix = 1 := by rfl
lemma Pauli1.toMatrix_X : Pauli1.X.toMatrix = pauliX := by rfl
lemma Pauli1.toMatrix_Y : Pauli1.Y.toMatrix = pauliY := by rfl
lemma Pauli1.toMatrix_Z : Pauli1.Z.toMatrix = pauliZ := by rfl

lemma Pauli1.toMatrix_isHermitian (P : Pauli1) : P.toMatrix.IsHermitian := by
  cases P
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

lemma Pauli1.toMatrix_mul_self (P : Pauli1) : P.toMatrix * P.toMatrix = 1 := by
  cases P
  · simp [toMatrix]
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Single-qubit commutation predicate on `{I, X, Y, Z}`: `P Q = Q P`. -/
def Pauli1.commutes (P Q : Pauli1) : Bool :=
  match P, Q with
  | .I, _ => true
  | _, .I => true
  | .X, .X => true
  | .Y, .Y => true
  | .Z, .Z => true
  | _, _ => false

lemma Pauli1.commutes_iff_matrix_comm (P Q : Pauli1) :
    P.commutes Q = true ↔ P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix := by
  cases P <;> cases Q <;> simp only [commutes, toMatrix, one_mul, mul_one, false_iff,
    Bool.false_eq_true]
  · intro h
    have h1 := pauliX_mul_pauliY
    have h2 : pauliY * pauliX = 0 := by
      have : (2 : ℂ) • (pauliY * pauliX) = 0 := by
        rw [two_smul]
        calc pauliY * pauliX + pauliY * pauliX
            = pauliX * pauliY + pauliY * pauliX := by rw [h]
          _ = -(pauliY * pauliX) + pauliY * pauliX := by rw [h1]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have h3 : (pauliY * pauliX) false false = 0 := by rw [h2]; rfl
    simp [Matrix.mul_apply, pauliX_apply, pauliY_apply] at h3
  · intro h
    have h1 := pauliZ_mul_pauliX
    have h2 : pauliX * pauliZ = 0 := by
      have : (2 : ℂ) • (pauliX * pauliZ) = 0 := by
        rw [two_smul]
        calc pauliX * pauliZ + pauliX * pauliZ
            = pauliX * pauliZ + pauliZ * pauliX := by rw [h]
          _ = pauliX * pauliZ + -(pauliX * pauliZ) := by rw [h1]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have h3 : (pauliX * pauliZ) false true = 0 := by rw [h2]; rfl
    simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply] at h3
  · intro h
    have h1 := pauliX_mul_pauliY
    have h2 : pauliY * pauliX = 0 := by
      have : (2 : ℂ) • (pauliY * pauliX) = 0 := by
        rw [two_smul]
        calc pauliY * pauliX + pauliY * pauliX
            = pauliY * pauliX + pauliX * pauliY := by rw [h]
          _ = pauliY * pauliX + -(pauliY * pauliX) := by rw [h1]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have h3 : (pauliY * pauliX) false false = 0 := by rw [h2]; rfl
    simp [Matrix.mul_apply, pauliX_apply, pauliY_apply] at h3
  · intro h
    have h1 := pauliZ_mul_pauliY
    have h2 : pauliY * pauliZ = 0 := by
      have : (2 : ℂ) • (pauliY * pauliZ) = 0 := by
        rw [two_smul]
        calc pauliY * pauliZ + pauliY * pauliZ
            = pauliY * pauliZ + pauliZ * pauliY := by rw [h]
          _ = pauliY * pauliZ + -(pauliY * pauliZ) := by rw [h1]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have h3 : (pauliY * pauliZ) false true = 0 := by rw [h2]; rfl
    simp [Matrix.mul_apply, pauliY_apply, pauliZ_apply] at h3
  · intro h
    have h1 := pauliZ_mul_pauliX
    have h2 : pauliX * pauliZ = 0 := by
      have : (2 : ℂ) • (pauliX * pauliZ) = 0 := by
        rw [two_smul]
        calc pauliX * pauliZ + pauliX * pauliZ
            = pauliZ * pauliX + pauliX * pauliZ := by rw [h]
          _ = -(pauliX * pauliZ) + pauliX * pauliZ := by rw [h1]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have h3 : (pauliX * pauliZ) false true = 0 := by rw [h2]; rfl
    simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply] at h3
  · intro h
    have h1 := pauliZ_mul_pauliY
    have h2 : pauliY * pauliZ = 0 := by
      have : (2 : ℂ) • (pauliY * pauliZ) = 0 := by
        rw [two_smul]
        calc pauliY * pauliZ + pauliY * pauliZ
            = pauliZ * pauliY + pauliY * pauliZ := by rw [h]
          _ = -(pauliY * pauliZ) + pauliY * pauliZ := by rw [h1]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have h3 : (pauliY * pauliZ) false true = 0 := by rw [h2]; rfl
    simp [Matrix.mul_apply, pauliY_apply, pauliZ_apply] at h3

/-! ### `n`-qubit Weyl operators and symplectic product -/

/-- Phase-space index `x = (a, b) ∈ 𝔽₂^{2n}` identifying unsigned `n`-qubit Pauli operators. -/
abbrev WeylIndex (n : ℕ) : Type := (Fin n → Bool) × (Fin n → Bool)

lemma card_weylIndex (n : ℕ) : Fintype.card (WeylIndex n) = 4 ^ n := by
  simp [WeylIndex, Fintype.card_prod, Fintype.card_bool, ← mul_pow]

lemma weylIndex_add_self {n : ℕ} (x : WeylIndex n) : x + x = 0 := by
  ext j
  · change (x.1 j ^^ x.1 j) = false; exact Bool.xor_self _
  · change (x.2 j ^^ x.2 j) = false; exact Bool.xor_self _

lemma weylIndex_add_cancel_right {n : ℕ} (x y : WeylIndex n) : x + y + y = x := by
  rw [add_assoc, weylIndex_add_self, add_zero]

lemma weylIndex_add_cancel_left {n : ℕ} (x y : WeylIndex n) : x + (x + y) = y := by
  rw [← add_assoc, weylIndex_add_self, zero_add]

/-- Coordinatewise `j`-th single-qubit Pauli of `x = (a, b) ∈ 𝔽₂^{2n}`. -/
def weylCoord {n : ℕ} (x : WeylIndex n) (j : Fin n) : Pauli1 :=
  Pauli1.ofBits (x.1 j) (x.2 j)

/-- Bijection between `WeylIndex n` and `n`-tuples `Fin n → Pauli1`. -/
def weylIndexEquivPauliTuple (n : ℕ) : WeylIndex n ≃ (Fin n → Pauli1) where
  toFun x j := weylCoord x j
  invFun P := (fun j => (P j).toBits.1, fun j => (P j).toBits.2)
  left_inv x := by
    ext j <;> simp [weylCoord, Pauli1.ofBits, Pauli1.toBits] <;>
      cases x.1 j <;> cases x.2 j <;> rfl
  right_inv P := by
    ext j
    simp only [weylCoord]
    cases P j <;> rfl

lemma weylIndexEquivPauliTuple_apply {n : ℕ} (x : WeylIndex n) (j : Fin n) :
    weylIndexEquivPauliTuple n x j = weylCoord x j := by rfl

/-- Symplectic inner product `[x, y] = a · d + b · c` over `𝔽₂^{2n}` (`main.tex:897`). -/
def symplecticInner {n : ℕ} (x y : WeylIndex n) : Bool :=
  x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1

lemma symplecticInner_comm {n : ℕ} (x y : WeylIndex n) :
    symplecticInner x y = symplecticInner y x := by
  simp only [symplecticInner, dotProduct_comm x.1 y.2, dotProduct_comm x.2 y.1, add_comm]

lemma symplecticInner_self {n : ℕ} (x : WeylIndex n) : symplecticInner x x = false := by
  simp only [symplecticInner, dotProduct_comm x.2 x.1]
  exact Bool.xor_self _

lemma symplecticInner_add_left {n : ℕ} (x y z : WeylIndex n) :
    symplecticInner (x + y) z = symplecticInner x z + symplecticInner y z := by
  simp only [symplecticInner, Prod.fst_add, Prod.snd_add, add_dotProduct]
  abel

lemma symplecticInner_add_right {n : ℕ} (x y z : WeylIndex n) :
    symplecticInner x (y + z) = symplecticInner x y + symplecticInner x z := by
  rw [symplecticInner_comm, symplecticInner_add_left, symplecticInner_comm y x,
    symplecticInner_comm z x]

lemma signVal_add (a b : Bool) : signVal (a + b) = signVal a * signVal b :=
  signVal_xor a b

private lemma signVal_zero : signVal (0 : Bool) = 1 := rfl

lemma symplecticInner_zero_left {n : ℕ} (y : WeylIndex n) : symplecticInner 0 y = false := by
  simp [symplecticInner]; rfl

lemma symplecticInner_zero_right {n : ℕ} (x : WeylIndex n) : symplecticInner x 0 = false := by
  simp [symplecticInner]; rfl

/-- Symplectic character orthogonality:
`∑_{y ∈ 𝔽₂^{2n}} (-1)^{[x, y]} = 4^n` if `x = 0` and `0` otherwise. -/
theorem sum_signVal_symplecticInner {n : ℕ} (x : WeylIndex n) :
    ∑ y : WeylIndex n, signVal (symplecticInner x y) = if x = 0 then (4 : ℝ) ^ n else 0 := by
  rw [Fintype.sum_prod_type]
  have hrew : ∀ a b : Fin n → Bool,
      signVal (symplecticInner x (a, b)) = signVal (x.2 ⬝ᵥ a) * signVal (x.1 ⬝ᵥ b) := by
    intro a b
    simp only [symplecticInner, signVal_add, mul_comm]
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 := sum_signVal_dotProduct_mul_signVal_dotProduct x.2 (0 : Fin n → Bool)
  have h2 := sum_signVal_dotProduct_mul_signVal_dotProduct x.1 (0 : Fin n → Bool)
  simp only [Fintype.card_fin] at h1 h2
  have h0dot : ∀ y : Fin n → Bool, signVal ((0 : Fin n → Bool) ⬝ᵥ y) = 1 := fun y => by
    simp [signVal_zero]
  simp_rw [h0dot, mul_one] at h1 h2
  rw [h1, h2]
  by_cases hx : x = 0
  · subst hx
    simp only [Prod.fst_zero, Prod.snd_zero, ↓reduceIte, ← mul_pow]
    norm_num
  · have hne : x.2 ≠ 0 ∨ x.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (Prod.ext hall.2 hall.1)
    rcases hne with h2ne | h1ne
    · simp [hx, h2ne]
    · simp [hx, h1ne]

/-- Number of qubit positions `j` where `x` has both `X` and `Z` (i.e., `Y`), matching `a' · b'`
in `W_x = i^{a' · b'} X^a Z^b` (`main.tex:890-892`). -/
def yCount {n : ℕ} (x : WeylIndex n) : ℕ :=
  #(Finset.univ.filter fun j : Fin n => x.1 j = true ∧ x.2 j = true)

/-- The **Weyl operator** `W_x = i^{a' · b'} (X^{a₁} Z^{b₁}) ⊗ ⋯ ⊗ (X^{aₙ} Z^{bₙ})`
(`main.tex:890-892`), realized directly on `Cslib.Quantum.pauliString`. -/
noncomputable def weylOp {n : ℕ} (x : WeylIndex n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ yCount x) • pauliString x.1 x.2

lemma weylOp_zero (n : ℕ) : weylOp (0 : WeylIndex n) = 1 := by
  simp [weylOp, yCount, pauliString, pauliXPow_zero, pauliZPow_zero]

lemma weylOp_apply {n : ℕ} (x : WeylIndex n) (u v : Fin n → Bool) :
    weylOp x u v =
      (Complex.I ^ yCount x) * (if v = u + x.1 then (signVal (x.2 ⬝ᵥ v) : ℂ) else 0) := by
  simp [weylOp, pauliString_apply]

/-- Tensor-product formula: `(W_x)_{u, v} = ∏_{j} ((weylCoord x j).toMatrix)_{u j, v j}`. -/
theorem weylOp_apply_eq_prod {n : ℕ} (x : WeylIndex n) (u v : Fin n → Bool) :
    weylOp x u v = ∏ j : Fin n, (weylCoord x j).toMatrix (u j) (v j) := by
  rw [weylOp_apply]
  have hsingle : ∀ j : Fin n,
      (weylCoord x j).toMatrix (u j) (v j) =
        (if x.1 j = true ∧ x.2 j = true then Complex.I else 1) *
          (if v j = (u + x.1) j then (signVal (x.2 j && v j) : ℂ) else 0) := by
    intro j
    change (Pauli1.ofBits (x.1 j) (x.2 j)).toMatrix (u j) (v j) =
      (if x.1 j = true ∧ x.2 j = true then Complex.I else 1) *
        (if v j = (u j ^^ x.1 j) then (signVal (x.2 j && v j) : ℂ) else 0)
    cases hx1 : x.1 j <;> cases hx2 : x.2 j <;> cases hu : u j <;> cases hv : v j <;>
      simp [Pauli1.ofBits, Pauli1.toMatrix, pauliX_apply, pauliY_apply, pauliZ_apply, signVal]
  simp_rw [hsingle, Finset.prod_mul_distrib]
  have hI : ∏ j : Fin n, (if x.1 j = true ∧ x.2 j = true then Complex.I else 1) =
      Complex.I ^ yCount x := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  rw [hI]
  congr 1
  by_cases huv : v = u + x.1
  · subst huv
    simp only [↓reduceIte]
    have hdot : (signVal (x.2 ⬝ᵥ (u + x.1)) : ℂ) =
        ∏ j : Fin n, (signVal (x.2 j && (u + x.1) j) : ℂ) := by
      have hdot_real : signVal (x.2 ⬝ᵥ (u + x.1)) =
          ∏ j : Fin n, signVal (x.2 j && (u + x.1) j) := by
        change signVal (∑ j : Fin n, x.2 j * (u + x.1) j) = _
        have hsum_sign : ∀ (s : Finset (Fin n)) (f : Fin n → Bool),
            signVal (∑ j ∈ s, f j) = ∏ j ∈ s, signVal (f j) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp [signVal_zero]
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.prod_cons, ← ih]
            exact signVal_add (f a) (∑ j ∈ s, f j)
        exact hsum_sign Finset.univ (fun j => x.2 j && (u + x.1) j)
      rw [hdot_real, Complex.ofReal_prod]
    exact hdot
  · simp only [huv, ↓reduceIte]
    have hex : ∃ j : Fin n, v j ≠ (u + x.1) j := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    obtain ⟨j, hj⟩ := hex
    have h0 : (if v j = (u + x.1) j then (signVal (x.2 j && v j) : ℂ) else 0) = 0 := by
      split_ifs with h
      · exact absurd h hj
      · rfl
    exact (Finset.prod_eq_zero (Finset.mem_univ j) h0).symm

lemma I_pow_two_mul_yCount {n : ℕ} (x : WeylIndex n) :
    (Complex.I ^ yCount x) ^ 2 = (signVal (x.1 ⬝ᵥ x.2) : ℂ) := by
  rw [← pow_mul, mul_comm (yCount x) 2, pow_mul, Complex.I_sq]
  have hmod : (x.1 ⬝ᵥ x.2) = decide (Odd (yCount x)) := by
    have hsum_parity : ∀ (s : Finset (Fin n)) (f : Fin n → Bool),
        (∑ j ∈ s, f j) = decide (Odd #(s.filter fun j => f j = true)) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp; rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, ih, Finset.filter_cons]
        cases hfa : f a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (false ^^ decide (Odd #(s.filter fun j => f j = true))) = _
          simp
        · simp only [↓reduceIte, Finset.card_cons]
          change (true ^^ decide (Odd #(s.filter fun j => f j = true))) =
            decide (Odd (#(s.filter fun j => f j = true) + 1))
          by_cases hodd : Odd #(s.filter fun j => f j = true)
          · have heven : ¬ Odd (#(s.filter fun j => f j = true) + 1) := by
              rw [Nat.odd_add_one]; exact not_not.mpr hodd
            simp [hodd, heven]
          · have hodd1 : Odd (#(s.filter fun j => f j = true) + 1) := by
              rw [Nat.odd_add_one]; exact hodd
            simp [hodd, hodd1]
    have h := hsum_parity Finset.univ (fun j => x.1 j * x.2 j)
    have hfilt : (Finset.univ.filter fun j : Fin n => x.1 j * x.2 j = true) =
        (Finset.univ.filter fun j : Fin n => x.1 j = true ∧ x.2 j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (x.1 j && x.2 j) = true ↔ _
      simp
    rw [hfilt] at h
    exact h
  rw [hmod]
  by_cases hodd : Odd (yCount x)
  · simp [hodd, hodd.neg_one_pow]
  · have heven : Even (yCount x) := Nat.not_odd_iff_even.mp hodd
    simp [hodd, heven.neg_one_pow]

/-- Every Weyl operator `W_x` is Hermitian (`W_xᴴ = W_x`). -/
theorem weylOp_isHermitian {n : ℕ} (x : WeylIndex n) : (weylOp x).IsHermitian := by
  ext u v
  rw [conjTranspose_apply, weylOp_apply_eq_prod, weylOp_apply_eq_prod, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hH := (weylCoord x j).toMatrix_isHermitian
  have := congrFun (congrFun hH (u j)) (v j)
  simpa [conjTranspose_apply, Complex.star_def] using this

/-- Every Weyl operator squares to the identity (`W_x² = 1`). -/
theorem weylOp_mul_self {n : ℕ} (x : WeylIndex n) : weylOp x * weylOp x = 1 := by
  unfold weylOp
  rw [smul_mul_smul_comm, ← sq, I_pow_two_mul_yCount]
  unfold pauliString
  calc (signVal (x.1 ⬝ᵥ x.2) : ℂ) •
          (pauliXPow x.1 * pauliZPow x.2 * (pauliXPow x.1 * pauliZPow x.2))
      = (signVal (x.1 ⬝ᵥ x.2) : ℂ) •
          (pauliXPow x.1 * (pauliZPow x.2 * pauliXPow x.1) * pauliZPow x.2) := by
        simp only [Matrix.mul_assoc]
    _ = (signVal (x.1 ⬝ᵥ x.2) : ℂ) •
          (pauliXPow x.1 * ((signVal (x.1 ⬝ᵥ x.2) : ℂ) • (pauliXPow x.1 * pauliZPow x.2)) *
            pauliZPow x.2) := by
        rw [pauliZPow_mul_pauliXPow]
    _ = ((signVal (x.1 ⬝ᵥ x.2) : ℂ) * (signVal (x.1 ⬝ᵥ x.2) : ℂ)) •
          ((pauliXPow x.1 * pauliXPow x.1) * (pauliZPow x.2 * pauliZPow x.2)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = 1 := by
        rw [← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_smul,
          pauliXPow_mul_self, pauliZPow_mul_self, mul_one]

/-- Every Weyl operator is unitary (`W_x ∈ unitaryGroup`). -/
theorem weylOp_mem_unitaryGroup {n : ℕ} (x : WeylIndex n) :
    weylOp x ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change weylOp x * (weylOp x)ᴴ = 1
  rw [(weylOp_isHermitian x).eq, weylOp_mul_self]

/-- Multiplication of Weyl operators up to a fourth root of unity:
`W_x W_y = α W_{x + y}` with `α⁴ = 1`. -/
theorem weylOp_mul_eq_phase_mul {n : ℕ} (x y : WeylIndex n) :
    ∃ α : ℂ, α ^ 4 = 1 ∧ weylOp x * weylOp y = α • weylOp (x + y) := by
  let α : ℂ := Complex.I ^ yCount x * Complex.I ^ yCount y *
    (signVal (y.1 ⬝ᵥ x.2) : ℂ) * (Complex.I ^ yCount (x + y))⁻¹
  refine ⟨α, ?_, ?_⟩
  · dsimp only [α]
    rw [mul_pow, mul_pow, mul_pow, inv_pow]
    have hI4 : ∀ k : ℕ, (Complex.I ^ k) ^ 4 = 1 := fun k => by
      rw [← pow_mul, mul_comm k 4, pow_mul, Complex.I_pow_four, one_pow]
    have hs4 : (signVal (y.1 ⬝ᵥ x.2) : ℂ) ^ 4 = 1 := by
      have : (signVal (y.1 ⬝ᵥ x.2) : ℂ) ^ 2 = 1 := by
        rw [sq, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
      calc (signVal (y.1 ⬝ᵥ x.2) : ℂ) ^ 4 = ((signVal (y.1 ⬝ᵥ x.2) : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [this, one_pow]
    rw [hI4, hI4, hI4, hs4]
    norm_num
  · unfold weylOp pauliString
    have hmul : pauliXPow x.1 * pauliZPow x.2 * (pauliXPow y.1 * pauliZPow y.2) =
        (signVal (y.1 ⬝ᵥ x.2) : ℂ) • (pauliXPow (x.1 + y.1) * pauliZPow (x.2 + y.2)) := by
      calc pauliXPow x.1 * pauliZPow x.2 * (pauliXPow y.1 * pauliZPow y.2)
          = pauliXPow x.1 * (pauliZPow x.2 * pauliXPow y.1) * pauliZPow y.2 := by
            simp only [Matrix.mul_assoc]
        _ = pauliXPow x.1 * ((signVal (y.1 ⬝ᵥ x.2) : ℂ) • (pauliXPow y.1 * pauliZPow x.2)) *
              pauliZPow y.2 := by
            rw [pauliZPow_mul_pauliXPow]
        _ = (signVal (y.1 ⬝ᵥ x.2) : ℂ) •
              ((pauliXPow x.1 * pauliXPow y.1) * (pauliZPow x.2 * pauliZPow y.2)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (signVal (y.1 ⬝ᵥ x.2) : ℂ) • (pauliXPow (x.1 + y.1) * pauliZPow (x.2 + y.2)) := by
            rw [pauliXPow_mul, pauliZPow_mul]
    rw [smul_mul_smul_comm, hmul, smul_smul, smul_smul]
    congr 1
    dsimp only [α]
    have hIne : Complex.I ^ yCount (x + y) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    field_simp [hIne]

/-- Commutation relation (`main.tex:899`): `W_x W_y = (-1)^{[x, y]} W_y W_x`. -/
theorem weylOp_mul_comm_sign {n : ℕ} (x y : WeylIndex n) :
    weylOp x * weylOp y = (signVal (symplecticInner x y) : ℂ) • (weylOp y * weylOp x) := by
  unfold weylOp pauliString
  have h1 : pauliXPow x.1 * pauliZPow x.2 * (pauliXPow y.1 * pauliZPow y.2) =
      (signVal (y.1 ⬝ᵥ x.2) : ℂ) • (pauliXPow (x.1 + y.1) * pauliZPow (x.2 + y.2)) := by
    calc pauliXPow x.1 * pauliZPow x.2 * (pauliXPow y.1 * pauliZPow y.2)
        = pauliXPow x.1 * (pauliZPow x.2 * pauliXPow y.1) * pauliZPow y.2 := by
          simp only [Matrix.mul_assoc]
      _ = pauliXPow x.1 * ((signVal (y.1 ⬝ᵥ x.2) : ℂ) • (pauliXPow y.1 * pauliZPow x.2)) *
            pauliZPow y.2 := by
          rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (y.1 ⬝ᵥ x.2) : ℂ) •
            ((pauliXPow x.1 * pauliXPow y.1) * (pauliZPow x.2 * pauliZPow y.2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (y.1 ⬝ᵥ x.2) : ℂ) • (pauliXPow (x.1 + y.1) * pauliZPow (x.2 + y.2)) := by
          rw [pauliXPow_mul, pauliZPow_mul]
  have h2 : pauliXPow y.1 * pauliZPow y.2 * (pauliXPow x.1 * pauliZPow x.2) =
      (signVal (x.1 ⬝ᵥ y.2) : ℂ) • (pauliXPow (x.1 + y.1) * pauliZPow (x.2 + y.2)) := by
    calc pauliXPow y.1 * pauliZPow y.2 * (pauliXPow x.1 * pauliZPow x.2)
        = pauliXPow y.1 * (pauliZPow y.2 * pauliXPow x.1) * pauliZPow x.2 := by
          simp only [Matrix.mul_assoc]
      _ = pauliXPow y.1 * ((signVal (x.1 ⬝ᵥ y.2) : ℂ) • (pauliXPow x.1 * pauliZPow y.2)) *
            pauliZPow x.2 := by
          rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (x.1 ⬝ᵥ y.2) : ℂ) •
            ((pauliXPow y.1 * pauliXPow x.1) * (pauliZPow y.2 * pauliZPow x.2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (x.1 ⬝ᵥ y.2) : ℂ) • (pauliXPow (x.1 + y.1) * pauliZPow (x.2 + y.2)) := by
          rw [pauliXPow_mul, pauliZPow_mul, add_comm y.1 x.1, add_comm y.2 x.2]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, smul_smul, smul_smul, smul_smul]
  congr 1
  have hsign : (signVal (y.1 ⬝ᵥ x.2) : ℂ) =
      (signVal (symplecticInner x y) : ℂ) * (signVal (x.1 ⬝ᵥ y.2) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [symplecticInner, dotProduct_comm x.2 y.1]
    rw [signVal_add, mul_assoc, mul_comm (signVal (y.1 ⬝ᵥ x.2)), ← mul_assoc,
      signVal_mul_self, one_mul]
  rw [hsign]
  ring

/-- `W_x` and `W_y` commute iff `[x, y] = false` (`main.tex:899`). -/
theorem weylOp_commute_iff {n : ℕ} (x y : WeylIndex n) :
    weylOp x * weylOp y = weylOp y * weylOp x ↔ symplecticInner x y = false := by
  rw [weylOp_mul_comm_sign]
  cases h : symplecticInner x y
  · simp
  · simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      Bool.true_eq_false, iff_false]
    intro heq
    have h0 : weylOp y * weylOp x = 0 := by
      have h2 : (2 : ℂ) • (weylOp y * weylOp x) = 0 := by
        rw [two_smul]
        calc weylOp y * weylOp x + weylOp y * weylOp x
            = -(weylOp y * weylOp x) + weylOp y * weylOp x := by rw [heq]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have h1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
      calc (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          = weylOp y * (weylOp y * weylOp x) * weylOp x := by
            rw [← Matrix.mul_assoc, weylOp_mul_self, one_mul, weylOp_mul_self]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hdiag := congrFun (congrFun h1 0) 0
    simp at hdiag

/-- Trace of a Weyl operator: `tr(W_x) = 2^n` if `x = 0` and `0` otherwise. -/
theorem trace_weylOp {n : ℕ} (x : WeylIndex n) :
    (weylOp x).trace = if x = 0 then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, weylOp_apply, ← Finset.mul_sum]
  by_cases ha : x.1 = 0
  · have hcond : ∀ u : Fin n → Bool, u = u + x.1 := fun u => by simp [ha]
    have hite : ∀ u : Fin n → Bool,
        (if u = u + x.1 then (signVal (x.2 ⬝ᵥ u) : ℂ) else 0) = (signVal (x.2 ⬝ᵥ u) : ℂ) :=
      fun u => by simp only [← hcond u, ↓reduceIte]
    simp_rw [hite]
    have hsum : ∑ u : Fin n → Bool, (signVal (x.2 ⬝ᵥ u) : ℂ) =
        if x.2 = 0 then (2 : ℂ) ^ n else 0 := by
      rw [← Complex.ofReal_sum]
      have h := sum_signVal_dotProduct_mul_signVal_dotProduct x.2 (0 : Fin n → Bool)
      simp only [Fintype.card_fin] at h
      have h0dot : ∀ u : Fin n → Bool, signVal ((0 : Fin n → Bool) ⬝ᵥ u) = 1 := fun u => by
        simp [signVal_zero]
      simp_rw [h0dot, mul_one] at h
      rw [h]
      split_ifs <;> simp
    rw [hsum]
    by_cases hb : x.2 = 0
    · have hx0 : x = 0 := Prod.ext ha hb
      subst hx0
      simp [yCount]
    · have hxne : x ≠ 0 := fun h => hb (by rw [h]; rfl)
      simp [hb, hxne]
  · have hxne : x ≠ 0 := fun h => ha (by rw [h]; rfl)
    have hcond : ∀ u : Fin n → Bool, u ≠ u + x.1 := fun u h => ha (by simpa using h.symm)
    have hite : ∀ u : Fin n → Bool,
        (if u = u + x.1 then (signVal (x.2 ⬝ᵥ u) : ℂ) else 0) = 0 :=
      fun u => by simp [hcond u]
    simp_rw [hite, Finset.sum_const_zero, mul_zero]
    simp [hxne]

/-- Hilbert–Schmidt orthogonality of Weyl operators (`main.tex:929`):
`tr(W_x W_y) = 2^n δ_{x, y}`. -/
theorem trace_weylOp_mul {n : ℕ} (x y : WeylIndex n) :
    (weylOp x * weylOp y).trace = if x = y then (2 : ℂ) ^ n else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [weylOp_mul_self, ↓reduceIte, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_cast
  · obtain ⟨α, _, hmul⟩ := weylOp_mul_eq_phase_mul x y
    simp only [hxy, ↓reduceIte, hmul, Matrix.trace_smul, trace_weylOp]
    have hne : x + y ≠ 0 := by
      intro h0
      apply hxy
      have h1 : x.1 = y.1 := by
        have := congrArg Prod.fst h0
        ext j
        have hj := congrFun this j
        change (x.1 j ^^ y.1 j) = false at hj
        cases hx1 : x.1 j <;> cases hy1 : y.1 j <;> simp_all
      have h2 : x.2 = y.2 := by
        have := congrArg Prod.snd h0
        ext j
        have hj := congrFun this j
        change (x.2 j ^^ y.2 j) = false at hj
        cases hx2 : x.2 j <;> cases hy2 : y.2 j <;> simp_all
      exact Prod.ext h1 h2
    simp [hne]

/-- **Pauli / Weyl basis expansion** (`main.tex:449`, `main.tex:922`):
every `2^n × 2^n` complex matrix `A` decomposes as `A = 2^{-n} ∑_x tr(W_x A) W_x`. -/
theorem matrix_eq_sum_trace_weylOp {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ((2 : ℂ) ^ n)⁻¹ • ∑ x : WeylIndex n, (weylOp x * A).trace • weylOp x := by
  -- Directly compute entry `(u, v)` via Walsh–Hadamard orthogonality.
  ext u v
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm : ∀ x : WeylIndex n,
      (weylOp x * A).trace * weylOp x u v =
      ∑ r : Fin n → Bool,
        A (r + x.1) r * (signVal (x.2 ⬝ᵥ (r + x.1)) : ℂ) *
          (if v = u + x.1 then (signVal (x.2 ⬝ᵥ v) : ℂ) else 0) *
          (Complex.I ^ yCount x) ^ 2 := by
    intro x
    rw [Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have hsum_r : ∑ s : Fin n → Bool, weylOp x r s * A s r =
        Complex.I ^ yCount x * (signVal (x.2 ⬝ᵥ (r + x.1)) : ℂ) * A (r + x.1) r := by
      rw [Finset.sum_eq_single (r + x.1)]
      · simp [weylOp_apply]
      · intro s _ hs
        simp [weylOp_apply, hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_r, weylOp_apply]
    ring
  simp_rw [hterm, I_pow_two_mul_yCount]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin n → Bool,
      ∑ b : Fin n → Bool, ∑ r : Fin n → Bool,
        A (r + a) r * (signVal (b ⬝ᵥ (r + a)) : ℂ) *
          (if v = u + a then (signVal (b ⬝ᵥ v) : ℂ) else 0) *
          (signVal (a ⬝ᵥ b) : ℂ) =
      if a = u + v then (2 : ℂ) ^ n * A u v else 0 := by
    intro a
    by_cases hav : v = u + a
    · have ha_eq : a = u + v := by
        rw [hav, Cslib.BitString.add_cancel_left]
      have hite : ∀ b : Fin n → Bool,
          (if v = u + a then (signVal (b ⬝ᵥ v) : ℂ) else 0) = (signVal (b ⬝ᵥ v) : ℂ) :=
        fun _ => by simp only [hav, ↓reduceIte]
      have hrhs : (if a = u + v then (2 : ℂ) ^ n * A u v else 0) = (2 : ℂ) ^ n * A u v := by
        simp only [ha_eq, ↓reduceIte]
      rw [hrhs]
      simp_rw [hite]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single v]
      · have hva : v + a = u := by
          rw [ha_eq, add_comm u v, Cslib.BitString.add_cancel_left]
        rw [hva]
        have hsign1 : ∀ b : Fin n → Bool,
            (signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
          intro b
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
          congr 1
          rw [dotProduct_comm a b, ha_eq, dotProduct_add, signVal_add]
          have h1 := signVal_mul_self (b ⬝ᵥ u)
          have h2 := signVal_mul_self (b ⬝ᵥ v)
          nlinarith
        have hsum1 : ∑ b : Fin n → Bool,
            A u v * (signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) =
            (2 : ℂ) ^ n * A u v := by
          have : ∀ b : Fin n → Bool,
              A u v * (signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) =
              A u v := fun b => by
            calc A u v * (signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) *
                  (signVal (a ⬝ᵥ b) : ℂ)
                = A u v * ((signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) *
                  (signVal (a ⬝ᵥ b) : ℂ)) := by ring
              _ = A u v := by rw [hsign1 b, mul_one]
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          norm_cast
        exact hsum1
      · intro r _ hrv
        have hsum0 : ∑ b : Fin n → Bool,
            (signVal (b ⬝ᵥ (r + a)) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 0 := by
          have hrew : ∀ b : Fin n → Bool,
              (signVal (b ⬝ᵥ (r + a)) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) =
              (signVal ((r + v) ⬝ᵥ b) : ℂ) := fun b => by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1
            rw [dotProduct_comm b (r + a), dotProduct_comm b v, add_dotProduct, add_dotProduct,
              signVal_add, signVal_add]
            have h := signVal_mul_self (a ⬝ᵥ b)
            calc signVal (r ⬝ᵥ b) * signVal (a ⬝ᵥ b) * signVal (v ⬝ᵥ b) * signVal (a ⬝ᵥ b)
                = signVal (r ⬝ᵥ b) * signVal (v ⬝ᵥ b) *
                    (signVal (a ⬝ᵥ b) * signVal (a ⬝ᵥ b)) := by ring
              _ = signVal (r ⬝ᵥ b) * signVal (v ⬝ᵥ b) := by rw [h, mul_one]
          simp_rw [hrew, ← Complex.ofReal_sum]
          have h := sum_signVal_dotProduct_mul_signVal_dotProduct (r + v) (0 : Fin n → Bool)
          simp only [Fintype.card_fin] at h
          have h0dot : ∀ b : Fin n → Bool, signVal ((0 : Fin n → Bool) ⬝ᵥ b) = 1 := fun b => by
            simp [signVal_zero]
          simp_rw [h0dot, mul_one] at h
          rw [h]
          have hne : r + v ≠ 0 := by
            intro h0; apply hrv; ext j
            have hj := congrFun h0 j
            change (r j ^^ v j) = false at hj
            cases hrj : r j <;> cases hvj : v j <;>
              simp only [hrj, hvj, Bool.xor_false, Bool.xor_true] at hj <;>
              first | rfl | cases hj
          simp [hne]
        calc ∑ b : Fin n → Bool,
              A (r + a) r * (signVal (b ⬝ᵥ (r + a)) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) *
                (signVal (a ⬝ᵥ b) : ℂ)
            = A (r + a) r * ∑ b : Fin n → Bool,
              (signVal (b ⬝ᵥ (r + a)) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ) *
                (signVal (a ⬝ᵥ b) : ℂ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hsum0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have ha_ne : a ≠ u + v := by
        intro h; apply hav; rw [h, Cslib.BitString.add_cancel_left]
      simp [ha_ne, hav]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (u + v)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2ne]

/-- For any Hermitian matrix `ρ` (in particular any density matrix) and any Weyl operator `W_x`,
`tr(W_x ρ)` is real (`(tr(W_x ρ)).im = 0`). -/
lemma trace_weylOp_mul_isReal {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.IsHermitian) (x : WeylIndex n) :
    ((weylOp x * ρ).trace).im = 0 := by
  have hstar : star (weylOp x * ρ).trace = (weylOp x * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      hρ.eq, (weylOp_isHermitian x).eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hstar

lemma trace_weylOp_mul_eq_re {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.IsHermitian) (x : WeylIndex n) :
    (weylOp x * ρ).trace = (((weylOp x * ρ).trace.re : ℝ) : ℂ) :=
  (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (trace_weylOp_mul_isReal hρ x))).symm

/-! ### Section 2.4: Local commutation `[[P, Q]]` and local span `⟨⟨S⟩⟩` -/

/-- Number of qubit positions on which `P` and `Q` anticommute: `[[P, Q]]` (`main.tex:522`). -/
def localAnticommCount {n : ℕ} (x y : WeylIndex n) : ℕ :=
  #(Finset.univ.filter fun j : Fin n => (weylCoord x j).commutes (weylCoord y j) = false)

/-- Two Pauli operators `P, Q ∈ 𝒫_n` locally commute iff `[[P, Q]] = 0` (`main.tex:524`). -/
def LocallyCommutes {n : ℕ} (x y : WeylIndex n) : Prop :=
  localAnticommCount x y = 0

instance {n : ℕ} : DecidableRel (@LocallyCommutes n) := fun x y =>
  inferInstanceAs (Decidable (localAnticommCount x y = 0))

lemma locallyCommutes_iff {n : ℕ} (x y : WeylIndex n) :
    LocallyCommutes x y ↔ ∀ j : Fin n, (weylCoord x j).commutes (weylCoord y j) = true := by
  simp only [LocallyCommutes, localAnticommCount, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, Bool.not_eq_false]

lemma locallyCommutes_refl {n : ℕ} (x : WeylIndex n) : LocallyCommutes x x := by
  rw [locallyCommutes_iff]
  intro j
  cases weylCoord x j <;> rfl

lemma locallyCommutes_symm {n : ℕ} {x y : WeylIndex n} (h : LocallyCommutes x y) :
    LocallyCommutes y x := by
  rw [locallyCommutes_iff] at h ⊢
  intro j
  have := h j
  cases hx : weylCoord x j <;> cases hy : weylCoord y j <;> simp_all [Pauli1.commutes]

/-- Local commutation implies global commutation (`[x, y] = 0`). -/
lemma symplecticInner_eq_false_of_locallyCommutes {n : ℕ} {x y : WeylIndex n}
    (h : LocallyCommutes x y) : symplecticInner x y = false := by
  rw [locallyCommutes_iff] at h
  have hcoord : ∀ j : Fin n, ((x.1 j && y.2 j) ^^ (x.2 j && y.1 j)) = false := by
    intro j
    have hj := h j
    unfold weylCoord at hj
    cases hx1 : x.1 j <;> cases hx2 : x.2 j <;> cases hy1 : y.1 j <;> cases hy2 : y.2 j <;>
      simp_all [Pauli1.ofBits, Pauli1.commutes]
  simp only [symplecticInner, dotProduct, ← Finset.sum_add_distrib]
  have hzero : ∀ j : Fin n, (x.1 j * y.2 j + x.2 j * y.1 j) = (0 : Bool) := fun j => hcoord j
  simp [hzero]; rfl

/-- Active qubit support `T(S) = {j ∈ [n] : ∃ P ∈ S, P_j ≠ I}` (`main.tex:527`). -/
def activeQubits {n : ℕ} (S : Finset (WeylIndex n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => ∃ x ∈ S, weylCoord x j ≠ .I

lemma mem_activeQubits_iff {n : ℕ} (S : Finset (WeylIndex n)) (j : Fin n) :
    j ∈ activeQubits S ↔ ∃ x ∈ S, weylCoord x j ≠ .I := by
  simp [activeQubits]

/-- A stabilizer product group `{I, P₁} ⊗ ⋯ ⊗ {I, Pₙ}` specified by single-qubit axes
`P₁, …, Pₙ ∈ {X, Y, Z}` (`main.tex:502`). -/
abbrev StabProdGroup (n : ℕ) : Type := Fin n → PauliAxis

/-- Underlying finset of unsigned Pauli operators in a stabilizer product group. -/
def stabProdGroupSet {n : ℕ} (axes : StabProdGroup n) : Finset (WeylIndex n) :=
  Finset.univ.filter fun x : WeylIndex n =>
    ∀ j : Fin n, weylCoord x j = .I ∨ weylCoord x j = (axes j).toPauli1

lemma mem_stabProdGroupSet_iff {n : ℕ} (axes : StabProdGroup n) (x : WeylIndex n) :
    x ∈ stabProdGroupSet axes ↔
      ∀ j : Fin n, weylCoord x j = .I ∨ weylCoord x j = (axes j).toPauli1 := by
  simp [stabProdGroupSet]

lemma weylCoord_equiv_symm {n : ℕ} (P : Fin n → Pauli1) (j : Fin n) :
    weylCoord ((weylIndexEquivPauliTuple n).symm P) j = P j :=
  congrFun ((weylIndexEquivPauliTuple n).apply_symm_apply P) j

lemma card_stabProdGroupSet {n : ℕ} (axes : StabProdGroup n) :
    #(stabProdGroupSet axes) = 2 ^ n := by
  let e : (Fin n → Bool) ≃ {x : WeylIndex n // x ∈ stabProdGroupSet axes} :=
    { toFun := fun b =>
        ⟨(weylIndexEquivPauliTuple n).symm (fun j => if b j then (axes j).toPauli1 else .I), by
          simp only [stabProdGroupSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j
          rw [weylCoord_equiv_symm]
          split_ifs <;> simp⟩
      invFun := fun ⟨x, _⟩ j => decide (weylCoord x j ≠ .I)
      left_inv := fun b => by
        ext j
        dsimp only
        rw [weylCoord_equiv_symm]
        cases b j
        · simp
        · simp [PauliAxis.toPauli1_ne_I]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        apply (weylIndexEquivPauliTuple n).injective
        rw [(weylIndexEquivPauliTuple n).apply_symm_apply]
        ext j
        have hj := (Finset.mem_filter.mp hx).2 j
        rcases hj with hI | hA
        · simp [weylIndexEquivPauliTuple, hI]
        · simp [weylIndexEquivPauliTuple, hA, PauliAxis.toPauli1_ne_I] }
  have h1 : #(stabProdGroupSet axes) =
      Fintype.card {x : WeylIndex n // x ∈ stabProdGroupSet axes} :=
    (Fintype.card_coe _).symm
  rw [h1, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

lemma locallyCommutes_of_mem_stabProdGroupSet {n : ℕ} (axes : StabProdGroup n)
    {x y : WeylIndex n} (hx : x ∈ stabProdGroupSet axes) (hy : y ∈ stabProdGroupSet axes) :
    LocallyCommutes x y := by
  rw [locallyCommutes_iff]
  intro j
  have hxj := (Finset.mem_filter.mp hx).2 j
  have hyj := (Finset.mem_filter.mp hy).2 j
  rcases hxj with h1 | h1 <;> rcases hyj with h2 | h2 <;> rw [h1, h2]
  · rfl
  · cases axes j <;> rfl
  · cases axes j <;> rfl
  · cases axes j <;> rfl

/-- The **local span** `⟨⟨S⟩⟩` of a locally commuting set `S ⊆ 𝒫_n` (`main.tex:532`):
all Paulis `x` whose `j`-th coordinate is either `I` or agrees with some element of `S` at `j`. -/
def localSpan {n : ℕ} (S : Finset (WeylIndex n)) : Finset (WeylIndex n) :=
  Finset.univ.filter fun x : WeylIndex n =>
    ∀ j : Fin n, weylCoord x j = .I ∨ ∃ y ∈ S, weylCoord x j = weylCoord y j

lemma subset_localSpan {n : ℕ} (S : Finset (WeylIndex n)) : S ⊆ localSpan S := by
  intro x hx
  simp only [localSpan, Finset.mem_filter, Finset.mem_univ, true_and]
  intro j
  exact Or.inr ⟨x, hx, rfl⟩

/-- Unique non-identity single-qubit Pauli on an active coordinate of a locally commuting set. -/
lemma unique_nonidentity_coord {n : ℕ} {S : Finset (WeylIndex n)}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, LocallyCommutes x y)
    {j : Fin n} {x y : WeylIndex n} (hx : x ∈ S) (hy : y ∈ S)
    (hxne : weylCoord x j ≠ .I) (hyne : weylCoord y j ≠ .I) :
    weylCoord x j = weylCoord y j := by
  have hc := (locallyCommutes_iff x y).mp (hcomm x hx y hy) j
  cases hx' : weylCoord x j <;> cases hy' : weylCoord y j <;>
    simp_all [Pauli1.commutes]

/-- Cardinality of the local span (`main.tex:534`): `|⟨⟨S⟩⟩| = 2^{|T(S)|}` whenever `S` is
pairwise locally commuting. -/
theorem card_localSpan {n : ℕ} {S : Finset (WeylIndex n)}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, LocallyCommutes x y) :
    #(localSpan S) = 2 ^ #(activeQubits S) := by
  classical
  -- For each active qubit j ∈ activeQubits S, choose its unique non-identity Pauli W_j
  have hW : ∀ j ∈ activeQubits S, ∃ w : Pauli1, w ≠ .I ∧
      (∀ y ∈ S, weylCoord y j = .I ∨ weylCoord y j = w) ∧ ∃ y ∈ S, weylCoord y j = w := by
    intro j hj
    obtain ⟨y₀, hy₀, hy₀ne⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨weylCoord y₀ j, hy₀ne, fun y hy => ?_, y₀, hy₀, rfl⟩
    by_cases hyI : weylCoord y j = .I
    · exact Or.inl hyI
    · exact Or.inr (unique_nonidentity_coord hcomm hy hy₀ hyI hy₀ne)
  let W : Fin n → Pauli1 := fun j =>
    if hj : j ∈ activeQubits S then (hW j hj).choose else .I
  have hW_ne : ∀ j ∈ activeQubits S, W j ≠ .I := fun j hj => by
    simp only [W, hj, ↓reduceDIte]; exact (hW j hj).choose_spec.1
  have hW_mem : ∀ j ∈ activeQubits S, ∃ y ∈ S, weylCoord y j = W j := fun j hj => by
    simp only [W, hj, ↓reduceDIte]; exact (hW j hj).choose_spec.2.2
  have hW_all : ∀ j ∈ activeQubits S, ∀ y ∈ S, weylCoord y j = .I ∨ weylCoord y j = W j :=
    fun j hj => by simp only [W, hj, ↓reduceDIte]; exact (hW j hj).choose_spec.2.1
  have hspan_char : ∀ x : WeylIndex n,
      x ∈ localSpan S ↔
        ∀ j : Fin n, weylCoord x j = .I ∨ (j ∈ activeQubits S ∧ weylCoord x j = W j) := by
    intro x
    simp only [localSpan, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx j
      rcases hx j with hI | ⟨y, hy, hEq⟩
      · exact Or.inl hI
      · by_cases hxI : weylCoord x j = .I
        · exact Or.inl hxI
        · have hj : j ∈ activeQubits S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, y, hy, hEq ▸ hxI⟩
          rcases hW_all j hj y hy with hyI | hyW
          · exact absurd (hEq.trans hyI) hxI
          · exact Or.inr ⟨hj, hEq.trans hyW⟩
    · intro hx j
      rcases hx j with hI | ⟨hj, hEq⟩
      · exact Or.inl hI
      · obtain ⟨y, hy, hyW⟩ := hW_mem j hj
        exact Or.inr ⟨y, hy, hEq.trans hyW.symm⟩
  -- Bijection (activeQubits S → Bool) ≃ {x // x ∈ localSpan S}
  let e : (activeQubits S → Bool) ≃ {x : WeylIndex n // x ∈ localSpan S} :=
    { toFun := fun b =>
        ⟨(weylIndexEquivPauliTuple n).symm
          (fun j => if hj : j ∈ activeQubits S then (if b ⟨j, hj⟩ then W j else .I) else .I), by
          rw [hspan_char]
          intro j
          rw [weylCoord_equiv_symm]
          by_cases hj : j ∈ activeQubits S
          · simp only [hj, ↓reduceDIte]
            cases b ⟨j, hj⟩ <;> simp
          · simp [hj]⟩
      invFun := fun ⟨x, _⟩ j => decide (weylCoord x j.1 ≠ .I)
      left_inv := fun b => by
        ext ⟨j, hj⟩
        dsimp only
        rw [weylCoord_equiv_symm]
        simp only [hj, ↓reduceDIte]
        cases b ⟨j, hj⟩
        · simp
        · simp [hW_ne j hj]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        apply (weylIndexEquivPauliTuple n).injective
        rw [(weylIndexEquivPauliTuple n).apply_symm_apply]
        ext j
        change _ = weylCoord x j
        rcases (hspan_char x).mp hx j with hI | ⟨hj, hW'⟩
        · by_cases hj : j ∈ activeQubits S <;> simp [hj, hI]
        · simp [hj, hW', hW_ne j hj] }
  have h1 : #(localSpan S) = Fintype.card {x : WeylIndex n // x ∈ localSpan S} :=
    (Fintype.card_coe _).symm
  rw [h1, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

lemma locallyCommutes_of_mem_localSpan {n : ℕ} {S : Finset (WeylIndex n)}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, LocallyCommutes x y)
    {x y : WeylIndex n} (hx : x ∈ localSpan S) (hy : y ∈ localSpan S) :
    LocallyCommutes x y := by
  rw [locallyCommutes_iff]
  intro j
  rcases (Finset.mem_filter.mp hx).2 j with hxI | ⟨u, hu, hxu⟩
  · rw [hxI]; cases weylCoord y j <;> rfl
  · rcases (Finset.mem_filter.mp hy).2 j with hyI | ⟨v, hv, hyv⟩
    · rw [hyI]; cases weylCoord x j <;> rfl
    · rw [hxu, hyv]
      exact (locallyCommutes_iff u v).mp (hcomm u hu v hv) j

/-- All stabilizer product groups `S̄` that extend `localSpan S` (equivalently `S ⊆ S̄`). -/
def extensionsOfLocalSpan {n : ℕ} (S : Finset (WeylIndex n)) : Finset (StabProdGroup n) :=
  Finset.univ.filter fun axes : StabProdGroup n => localSpan S ⊆ stabProdGroupSet axes

lemma mem_extensionsOfLocalSpan_iff {n : ℕ} (S : Finset (WeylIndex n)) (axes : StabProdGroup n) :
    axes ∈ extensionsOfLocalSpan S ↔ S ⊆ stabProdGroupSet axes := by
  simp only [extensionsOfLocalSpan, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact (subset_localSpan S).trans
  · intro hS x hx
    simp only [stabProdGroupSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rcases (Finset.mem_filter.mp hx).2 j with hI | ⟨y, hy, hEq⟩
    · exact Or.inl hI
    · rw [hEq]; exact (Finset.mem_filter.mp (hS hy)).2 j

/-- Number of stabilizer product group extensions (`main.tex:534`):
for any pairwise locally commuting set `S`, there are exactly `3^{n - |T(S)|}` stabilizer product
groups extending `⟨⟨S⟩⟩`. -/
theorem card_extensionsOfLocalSpan {n : ℕ} {S : Finset (WeylIndex n)}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, LocallyCommutes x y) :
    #(extensionsOfLocalSpan S) = 3 ^ (n - #(activeQubits S)) := by
  classical
  -- On active qubits j ∈ activeQubits S, axes j is uniquely determined
  have hAxis : ∀ j ∈ activeQubits S, ∃ a : PauliAxis,
      (∀ y ∈ S, weylCoord y j = .I ∨ weylCoord y j = a.toPauli1) ∧
      ∃ y ∈ S, weylCoord y j = a.toPauli1 := by
    intro j hj
    obtain ⟨y₀, hy₀, hy₀ne⟩ := (Finset.mem_filter.mp hj).2
    have hex_a : ∃ a : PauliAxis, weylCoord y₀ j = a.toPauli1 := by
      cases h : weylCoord y₀ j
      · exact absurd h hy₀ne
      · exact ⟨.X, rfl⟩
      · exact ⟨.Y, rfl⟩
      · exact ⟨.Z, rfl⟩
    obtain ⟨a, ha⟩ := hex_a
    refine ⟨a, fun y hy => ?_, y₀, hy₀, ha⟩
    by_cases hyI : weylCoord y j = .I
    · exact Or.inl hyI
    · exact Or.inr ((unique_nonidentity_coord hcomm hy hy₀ hyI hy₀ne).trans ha)
  let fixedAxis : (j : Fin n) → j ∈ activeQubits S → PauliAxis :=
    fun j hj => (hAxis j hj).choose
  have hfixed_mem : ∀ j (hj : j ∈ activeQubits S),
      ∃ y ∈ S, weylCoord y j = (fixedAxis j hj).toPauli1 :=
    fun j hj => (hAxis j hj).choose_spec.2
  have hfixed_all : ∀ j (hj : j ∈ activeQubits S), ∀ y ∈ S,
      weylCoord y j = .I ∨ weylCoord y j = (fixedAxis j hj).toPauli1 :=
    fun j hj => (hAxis j hj).choose_spec.1
  have hchar : ∀ axes : StabProdGroup n,
      axes ∈ extensionsOfLocalSpan S ↔ ∀ j (hj : j ∈ activeQubits S), axes j = fixedAxis j hj := by
    intro axes
    rw [mem_extensionsOfLocalSpan_iff]
    constructor
    · intro hS j hj
      obtain ⟨y, hy, hyEq⟩ := hfixed_mem j hj
      rcases (Finset.mem_filter.mp (hS hy)).2 j with hI | hA
      · exact absurd (hyEq.symm.trans hI) (PauliAxis.toPauli1_ne_I _)
      · exact PauliAxis.toPauli1_injective (hA.symm.trans hyEq)
    · intro hfix y hy
      simp only [stabProdGroupSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      by_cases hyI : weylCoord y j = .I
      · exact Or.inl hyI
      · have hj : j ∈ activeQubits S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, y, hy, hyI⟩
        rw [hfix j hj]
        exact hfixed_all j hj y hy
  -- Bijection (Tcompl → PauliAxis) ≃ {axes // axes ∈ extensionsOfLocalSpan S}
  let Tcompl : Finset (Fin n) := (activeQubits S)ᶜ
  let e : (Tcompl → PauliAxis) ≃ {axes : StabProdGroup n // axes ∈ extensionsOfLocalSpan S} :=
    { toFun := fun f =>
        ⟨fun j => if hj : j ∈ activeQubits S then fixedAxis j hj
            else f ⟨j, Finset.mem_compl.mpr hj⟩,
          (hchar _).mpr fun j hj => by simp [hj]⟩
      invFun := fun ⟨axes, _⟩ j => axes j.1
      left_inv := fun f => by
        ext ⟨j, hj⟩
        have hnot : j ∉ activeQubits S := Finset.mem_compl.mp hj
        simp [hnot]
      right_inv := fun ⟨axes, haxes⟩ => by
        apply Subtype.ext
        ext j
        by_cases hj : j ∈ activeQubits S
        · simp [hj, (hchar axes).mp haxes j hj]
        · simp [hj] }
  have h1 : #(extensionsOfLocalSpan S) =
      Fintype.card {axes : StabProdGroup n // axes ∈ extensionsOfLocalSpan S} :=
    (Fintype.card_coe _).symm
  rw [h1, ← Fintype.card_congr e, Fintype.card_fun, card_pauliAxis, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin]

end Papers.arxiv_2404_03813
