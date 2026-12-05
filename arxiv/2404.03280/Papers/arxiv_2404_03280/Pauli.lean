module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Faster and shorter synthesis of Hamiltonian simulation circuits", arXiv:2404.03280,
   https://arxiv.org/abs/2404.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Operators, Vectorization, Pauli Rotations, and the Clifford Group

This module formalizes the Pauli-operator, vectorization, Pauli-rotation, and Clifford-group
foundations in Section 2.1 ("Preliminaries") of Timothée Goubault de Brugière and Simon Martiel,
*Faster and shorter synthesis of Hamiltonian simulation circuits* (`arXiv:2404.03280`), built
directly on `Cslib.Quantum` (`CslibFrontier`) and Mathlib's matrix exponential and unitary group.

## Main definitions

* `Papers.arxiv_2404_03280.singlePauliMatrix`: 2-bit-indexed single-qubit Pauli matrix
  `I=(0,0), X=(0,1), Z=(1,0), Y=(1,1)` via `Cslib.Quantum.{pauliX, pauliY, pauliZ}`.
* `Papers.arxiv_2404_03280.PauliVec`: `2n`-bit symplectic encoding of `P ∈ 𝒫⁺ₙ`, with
  `PauliVec.toF2Vec : PauliVec n ≃ (Fin (2 * n) → ZMod 2)`, `support`, `supportSize`, and
  `symplecticForm`.
* `Papers.arxiv_2404_03280.pauliPlusMatrix`: the `2ⁿ × 2ⁿ` Hermitian unitary matrix of a
  vectorized Pauli operator in `𝒫⁺ₙ`, realized via `Cslib.Quantum.pauliString`.
* `Papers.arxiv_2404_03280.IsPauliPlus`, `IsPauliStar`, `IsPauliGroup`: the nested subsets
  `𝒫⁺ₙ ⊂ 𝒫*ₙ ⊂ 𝒫ₙ` with phases `+1`, `±1`, and `±1, ±i`.
* `Papers.arxiv_2404_03280.pauliRotation`: the Pauli rotation `R_P(θ) = exp(-i (θ / 2) P)`.
* `Papers.arxiv_2404_03280.IsClifford`, `IsSpecialClifford`: the `n`-qubit Clifford group.

## Main results

* `Papers.arxiv_2404_03280.pauliPlusMatrix_apply_eq_prod`: exact tensor-product entry formula.
* `Papers.arxiv_2404_03280.pauliPlusMatrix_mul_comm`, `commute_pauliPlusMatrix_iff`:
  symplectic commutation law `P_v P_w = (-1)^{ω(v, w)} P_w P_v`.
* `Papers.arxiv_2404_03280.pauliRotation_eq_cos_sub_sin`:
  `exp(-i (θ / 2) P) = cos(θ / 2) I - i sin(θ / 2) P` for every involution `P² = 1`.
* `Papers.arxiv_2404_03280.pauliRotation_mul_clifford`, `clifford_mul_pauliRotation`:
  weak commutation `R_P(θ) U = U R_{U† P U}(θ)` for every unitary `U` and `P ∈ 𝒫*ₙ`.
* `Papers.arxiv_2404_03280.symplecticForm_conj_invariant`: Clifford conjugation preserves
  commutation relations.
-/

public section

namespace Papers.arxiv_2404_03280

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Single-qubit Pauli matrices and 2-bit encoding -/

/-- Single-qubit Pauli matrix indexed by the 2-bit encoding of Section 2.1 (`main.tex:105`):
`(0, 0) ↦ I`, `(0, 1) ↦ X`, `(1, 0) ↦ Z`, `(1, 1) ↦ Y`. -/
noncomputable def singlePauliMatrix (z x : Bool) : Matrix Bool Bool ℂ :=
  match z, x with
  | false, false => 1
  | false, true => pauliX
  | true, false => pauliZ
  | true, true => pauliY

@[simp]
theorem singlePauliMatrix_false_false : singlePauliMatrix false false = 1 := by rfl

@[simp]
theorem singlePauliMatrix_false_true : singlePauliMatrix false true = pauliX := by rfl

@[simp]
theorem singlePauliMatrix_true_false : singlePauliMatrix true false = pauliZ := by rfl

@[simp]
theorem singlePauliMatrix_true_true : singlePauliMatrix true true = pauliY := by rfl

/-- Entrywise formula for `singlePauliMatrix z x`. -/
theorem singlePauliMatrix_apply (z x y w : Bool) :
    singlePauliMatrix z x y w =
      if w = (y ^^ x) then
        (if z && x then Complex.I else 1) * (signVal (z && w) : ℂ)
      else 0 := by
  cases z <;> cases x <;> cases y <;> cases w <;>
    simp [singlePauliMatrix, pauliX_apply, pauliZ_apply, pauliY_apply]

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem singlePauliMatrix_isHermitian (z x : Bool) : (singlePauliMatrix z x).IsHermitian := by
  cases z <;> cases x
  · exact isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliZ_isHermitian
  · exact pauliY_isHermitian

/-- Every single-qubit Pauli matrix is an involution. -/
@[simp]
theorem singlePauliMatrix_mul_self (z x : Bool) :
    singlePauliMatrix z x * singlePauliMatrix z x = 1 := by
  cases z <;> cases x
  · exact Matrix.mul_one 1
  · exact pauliX_mul_self
  · exact pauliZ_mul_self
  · exact pauliY_mul_self

/-! ### Vectorized `n`-qubit Pauli operators (`𝒫⁺ₙ`) -/

/-- Symplectic `2n`-bit encoding of an `n`-qubit unsigned Pauli operator `P ∈ 𝒫⁺ₙ`
(`main.tex:104-112`): `z` encodes the first `n` bits (the `Z` part) and `x` encodes the last `n`
bits (the `X` part), so qubit `i` carries `(z i, x i)` with `I=(0,0)`, `X=(0,1)`, `Z=(1,0)`,
`Y=(1,1)`. -/
@[ext]
structure PauliVec (n : ℕ) where
  /-- The `Z` part (first `n` bits of the encoding). -/
  z : Fin n → Bool
  /-- The `X` part (last `n` bits of the encoding). -/
  x : Fin n → Bool
  deriving DecidableEq

namespace PauliVec

private lemma zmod_two_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Equivalence between `PauliVec n` and `Fin (2 * n) → ZMod 2` matching the paper's layout
`[z₀ … z_{n-1} | x₀ … x_{n-1}]ᵀ` (`main.tex:106-111`). -/
@[expose] def toF2Vec (n : ℕ) : PauliVec n ≃ (Fin (2 * n) → ZMod 2) where
  toFun v k :=
    if h : k.1 < n then
      if v.z ⟨k.1, h⟩ then 1 else 0
    else
      if v.x ⟨k.1 - n, by omega⟩ then 1 else 0
  invFun f :=
    { z := fun i => decide (f ⟨i.1, by omega⟩ = 1)
      x := fun i => decide (f ⟨n + i.1, by omega⟩ = 1) }
  left_inv v := by
    ext i
    · have hi : i.1 < n := i.2
      simp only [hi, ↓reduceDIte]
      cases v.z i <;> decide
    · have hi : ¬(n + i.1 < n) := by omega
      have hsub : n + i.1 - n = i.1 := Nat.add_sub_cancel_left n i.1
      simp only [hi, ↓reduceDIte, hsub]
      cases v.x i <;> decide
  right_inv f := by
    funext k
    by_cases hk : k.1 < n
    · simp only [hk, ↓reduceDIte]
      rcases zmod_two_eq_zero_or_one (f k) with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [hk, ↓reduceDIte]
      have hadd : (⟨n + (k.1 - n), by omega⟩ : Fin (2 * n)) = k :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk))
      simp only [hadd]
      rcases zmod_two_eq_zero_or_one (f k) with h0 | h1
      · simp [h0]
      · simp [h1]

/-- The `Z`-component of `toF2Vec n v` sits in the first `n` entries. -/
theorem toF2Vec_apply_z {n : ℕ} (v : PauliVec n) (i : Fin n) :
    toF2Vec n v ⟨i.1, by omega⟩ = if v.z i then 1 else 0 := by
  simp [toF2Vec, i.2]

/-- The `X`-component of `toF2Vec n v` sits in the last `n` entries. -/
theorem toF2Vec_apply_x {n : ℕ} (v : PauliVec n) (i : Fin n) :
    toF2Vec n v ⟨n + i.1, by omega⟩ = if v.x i then 1 else 0 := by
  have h1 : ¬(n + i.1 < n) := by omega
  have h2 : (⟨n + i.1 - n, by omega⟩ : Fin n) = i :=
    Fin.ext (Nat.add_sub_cancel_left n i.1)
  simp only [toF2Vec, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]

/-- The identity Pauli operator `I^{⊗ n}`. -/
@[expose] def id (n : ℕ) : PauliVec n := ⟨fun _ => false, fun _ => false⟩

@[simp] theorem id_z (n : ℕ) (i : Fin n) : (id n).z i = false := by rfl
@[simp] theorem id_x (n : ℕ) (i : Fin n) : (id n).x i = false := by rfl

/-- Whether qubit `q` carries a non-identity Pauli matrix in `v`. -/
@[expose] def isNonId {n : ℕ} (v : PauliVec n) (q : Fin n) : Bool :=
  v.z q || v.x q

@[simp]
theorem isNonId_eq_false_iff {n : ℕ} (v : PauliVec n) (q : Fin n) :
    v.isNonId q = false ↔ v.z q = false ∧ v.x q = false := by
  simp [isNonId]

@[simp]
theorem isNonId_eq_true_iff {n : ℕ} (v : PauliVec n) (q : Fin n) :
    v.isNonId q = true ↔ v.z q = true ∨ v.x q = true := by
  simp [isNonId]

theorem isNonId_congr {n : ℕ} {v w : PauliVec n} {q : Fin n}
    (hz : v.z q = w.z q) (hx : v.x q = w.x q) : v.isNonId q = w.isNonId q := by
  simp only [isNonId, hz, hx]

/-- The support of a Pauli operator: the set of qubits on which it acts non-trivially
(`main.tex:101`). -/
@[expose] def support {n : ℕ} (v : PauliVec n) : Finset (Fin n) :=
  Finset.univ.filter fun q => v.isNonId q

theorem mem_support_iff {n : ℕ} (v : PauliVec n) (q : Fin n) :
    q ∈ v.support ↔ v.isNonId q = true := by
  simp [support]

/-- The support size of a Pauli operator: the number of its non-`I` terms (`main.tex:101`). -/
@[expose] def supportSize {n : ℕ} (v : PauliVec n) : ℕ :=
  v.support.card

@[simp]
theorem supportSize_id (n : ℕ) : (id n).supportSize = 0 := by
  simp [supportSize, support, isNonId]

theorem supportSize_le (n : ℕ) (v : PauliVec n) : v.supportSize ≤ n := by
  rw [supportSize]
  simpa [Fintype.card_fin] using Finset.card_le_univ v.support

theorem supportSize_eq_of_isNonId_eq {n : ℕ} {v w : PauliVec n}
    (h : ∀ q : Fin n, v.isNonId q = w.isNonId q) : v.supportSize = w.supportSize := by
  simp only [supportSize, support]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h q]

theorem supportSize_pos_iff {n : ℕ} {v : PauliVec n} :
    1 ≤ v.supportSize ↔ ∃ q : Fin n, v.isNonId q = true := by
  rw [supportSize, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, (mem_support_iff v q).mp hq⟩
  · rintro ⟨q, hq⟩; exact ⟨q, (mem_support_iff v q).mpr hq⟩

theorem exists_two_mem_support {n : ℕ} {v : PauliVec n} (hv : 2 ≤ v.supportSize) :
    ∃ a b : Fin n, a ≠ b ∧ v.isNonId a = true ∧ v.isNonId b = true := by
  have hcard : 1 < v.support.card := by rw [supportSize] at hv; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact ⟨a, b, hab, (mem_support_iff v a).mp ha, (mem_support_iff v b).mp hb⟩

theorem supportSize_split_pair {n : ℕ} (v : PauliVec n) {i j : Fin n} (hij : i ≠ j) :
    v.supportSize =
      (if v.isNonId i then 1 else 0) + (if v.isNonId j then 1 else 0) +
        (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true).card := by
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert i (insert j ((Finset.univ.erase i).erase j)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    by_cases hki : k = i
    · exact Or.inl hki
    · by_cases hkj : k = j
      · exact Or.inr (Or.inl hkj)
      · exact Or.inr (Or.inr ⟨hkj, hki, trivial⟩)
  have hj_not : j ∉ (Finset.univ.erase i).erase j := by simp
  simp only [supportSize, support]
  conv_lhs => rw [hsplit]
  rw [Finset.filter_insert, Finset.filter_insert]
  have hstep1 :
      (if v.isNonId i = true then
          insert i (if v.isNonId j = true then
            insert j (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true)
          else ((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true)
        else if v.isNonId j = true then
          insert j (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true)
        else ((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true).card =
      (if v.isNonId i then 1 else 0) +
        (if v.isNonId j = true then
          insert j (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true)
        else ((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true).card := by
    have hi_not' : i ∉ (if v.isNonId j = true then
          insert j (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true)
        else ((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true) := by
      split_ifs
      · simp [hij]
      · intro hm; exact (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_of_mem_filter i hm)).2).1 rfl
    cases h : v.isNonId i with
    | true => simp only [↓reduceIte, Finset.card_insert_of_notMem hi_not']; omega
    | false => simp
  have hstep2 :
      (if v.isNonId j = true then
          insert j (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true)
        else ((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true).card =
      (if v.isNonId j then 1 else 0) +
        (((Finset.univ.erase i).erase j).filter fun k => v.isNonId k = true).card := by
    cases h : v.isNonId j with
    | true =>
      simp only [↓reduceIte, Finset.card_insert_of_notMem
        (fun hm => hj_not (Finset.mem_of_mem_filter j hm))]
      omega
    | false => simp
  rw [hstep1, hstep2]
  omega

theorem supportSize_eq_zero_iff {n : ℕ} (v : PauliVec n) :
    v.supportSize = 0 ↔ v = id n := by
  rw [supportSize, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    ext q
    · have hq := h q
      simp only [mem_support_iff, isNonId_eq_true_iff, not_or, Bool.not_eq_true] at hq
      exact hq.1
    · have hq := h q
      simp only [mem_support_iff, isNonId_eq_true_iff, not_or, Bool.not_eq_true] at hq
      exact hq.2
  · rintro rfl q hq
    simp [mem_support_iff, isNonId] at hq

/-- Number of `Y` positions in `v` (where both `z q = true` and `x q = true`). -/
def yCount {n : ℕ} (v : PauliVec n) : ℕ :=
  (Finset.univ.filter fun q => v.z q && v.x q).card

/-- Binary symplectic inner product `ω(v, w) = ∑ᵢ (z_v(i) x_w(i) ⊕ x_v(i) z_w(i))` over `𝔽₂`.
Two Pauli operators commute iff `symplecticForm v w = false`. -/
@[expose] def symplecticForm {n : ℕ} (v w : PauliVec n) : Bool :=
  (v.z ⬝ᵥ w.x) ^^ (v.x ⬝ᵥ w.z)

@[simp]
theorem symplecticForm_self {n : ℕ} (v : PauliVec n) : symplecticForm v v = false := by
  simp only [symplecticForm]
  rw [dotProduct_comm v.x v.z, Bool.xor_self]

theorem symplecticForm_comm {n : ℕ} (v w : PauliVec n) :
    symplecticForm v w = symplecticForm w v := by
  simp only [symplecticForm]
  rw [dotProduct_comm v.z w.x, dotProduct_comm v.x w.z, Bool.xor_comm]

/-- Whether `v` is a diagonal Pauli operator (pure `I`/`Z`, i.e. `x = 0`). -/
def IsDiagonal {n : ℕ} (v : PauliVec n) : Prop :=
  ∀ q : Fin n, v.x q = false

theorem symplecticForm_of_isDiagonal {n : ℕ} {v w : PauliVec n}
    (hv : v.IsDiagonal) (hw : w.IsDiagonal) : symplecticForm v w = false := by
  have hx1 : v.x = 0 := funext hv
  have hx2 : w.x = 0 := funext hw
  simp [symplecticForm, hx1, hx2]

/-- Example from `main.tex:101`: `I ⊗ Z ⊗ X ⊗ I ⊗ Z` has support size `3`. -/
theorem example_supportSize_five :
    (⟨![false, true, false, false, true], ![false, false, true, false, false]⟩ :
      PauliVec 5).supportSize = 3 := by
  decide

/-- Example from `main.tex:107-109`: `XIYZ ∈ 𝒫⁺₄` encodes as `[0, 0, 1, 1 | 1, 0, 1, 0]ᵀ`. -/
theorem example_encoding_XIYZ :
    toF2Vec 4 ⟨![false, false, true, true], ![true, false, true, false]⟩ =
      ![0, 0, 1, 1, 1, 0, 1, 0] := by
  decide

end PauliVec

/-! ### Matrix semantics of `𝒫⁺ₙ ⊂ 𝒫*ₙ ⊂ 𝒫ₙ` -/

/-- The `2ⁿ × 2ⁿ` matrix of a vectorized Pauli operator `v ∈ 𝒫⁺ₙ`, built directly on
`Cslib.Quantum.pauliString v.x v.z = X^{v.x} Z^{v.z}` with the phase `i^{yCount v}` that converts
each `X Z` factor into `Y = i X Z`. -/
noncomputable def pauliPlusMatrix {n : ℕ} (v : PauliVec n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ v.yCount) • pauliString v.x v.z

private theorem signVal_dotProduct_eq_prod {n : ℕ} (a b : Fin n → Bool) :
    (signVal (a ⬝ᵥ b) : ℂ) = ∏ k : Fin n, (signVal (a k && b k) : ℂ) := by
  have hdot : a ⬝ᵥ b = ∑ k : Fin n, (a k && b k) := rfl
  rw [hdot]
  have hfin : ∀ s : Finset (Fin n),
      (signVal (∑ k ∈ s, (a k && b k)) : ℂ) = ∏ k ∈ s, (signVal (a k && b k) : ℂ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [show (0 : Bool) = false from rfl]
    | cons k s hk ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      have hadd : ((a k && b k) + ∑ j ∈ s, (a j && b j) : Bool) =
          ((a k && b k) ^^ ∑ j ∈ s, (a j && b j)) := rfl
      rw [hadd, signVal_xor, Complex.ofReal_mul, ih]
  exact hfin Finset.univ

private theorem complex_I_pow_yCount_eq_prod {n : ℕ} (v : PauliVec n) :
    Complex.I ^ v.yCount = ∏ k : Fin n, if v.z k && v.x k then Complex.I else 1 := by
  rw [PauliVec.yCount, ← Finset.prod_const, ← Finset.prod_filter]

/-- **Tensor-product entry formula**: `pauliPlusMatrix v` has `(y, w)` entry equal to the
product of the single-qubit Pauli matrix entries `singlePauliMatrix (v.z k) (v.x k) (y k) (w k)`. -/
theorem pauliPlusMatrix_apply_eq_prod {n : ℕ} (v : PauliVec n) (y w : Fin n → Bool) :
    pauliPlusMatrix v y w = ∏ k : Fin n, singlePauliMatrix (v.z k) (v.x k) (y k) (w k) := by
  rw [pauliPlusMatrix, Matrix.smul_apply, pauliString_apply, smul_eq_mul]
  by_cases h : w = y + v.x
  · rw [ite_eq_left h, complex_I_pow_yCount_eq_prod, signVal_dotProduct_eq_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : w k = (y k ^^ v.x k) := congrFun h k
    rw [singlePauliMatrix_apply, ite_eq_left hk]
  · rw [ite_eq_right h, mul_zero]
    have hex : ∃ k : Fin n, w k ≠ (y k ^^ v.x k) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [singlePauliMatrix_apply, ite_eq_right hk])

@[simp]
theorem pauliPlusMatrix_id (n : ℕ) : pauliPlusMatrix (PauliVec.id n) = 1 := by
  ext y w
  rw [pauliPlusMatrix_apply_eq_prod, Matrix.one_apply]
  by_cases h : y = w
  · subst h
    simp [singlePauliMatrix]
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin n, y k ≠ w k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [singlePauliMatrix, hk])

/-- Every unsigned Pauli operator `P ∈ 𝒫⁺ₙ` is Hermitian. -/
theorem pauliPlusMatrix_isHermitian {n : ℕ} (v : PauliVec n) :
    (pauliPlusMatrix v).IsHermitian := by
  ext y w
  rw [conjTranspose_apply, pauliPlusMatrix_apply_eq_prod, pauliPlusMatrix_apply_eq_prod,
    Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hH := congrFun (congrFun (singlePauliMatrix_isHermitian (v.z k) (v.x k)).eq (y k)) (w k)
  simpa [conjTranspose_apply, Complex.star_def] using hH

/-- Every unsigned Pauli operator `P ∈ 𝒫⁺ₙ` is an involution (`P² = I`). -/
@[simp]
theorem pauliPlusMatrix_mul_self {n : ℕ} (v : PauliVec n) :
    pauliPlusMatrix v * pauliPlusMatrix v = 1 := by
  rw [pauliPlusMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← two_mul,
    pow_mul, Complex.I_sq, pauliString, mul_assoc, ← mul_assoc (pauliZPow v.z),
    pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : pauliXPow v.x * (pauliXPow v.x * pauliZPow v.z * pauliZPow v.z) = 1 := by
    calc pauliXPow v.x * (pauliXPow v.x * pauliZPow v.z * pauliZPow v.z)
        = (pauliXPow v.x * pauliXPow v.x) * (pauliZPow v.z * pauliZPow v.z) := by
          simp only [mul_assoc]
      _ = 1 := by rw [pauliXPow_mul_self, pauliZPow_mul_self, Matrix.one_mul]
  rw [hprod]
  have hsign : (signVal (v.x ⬝ᵥ v.z) : ℂ) = (-1 : ℂ) ^ v.yCount := by
    rw [signVal_dotProduct_eq_prod]
    have hp : ∏ k : Fin n, (signVal (v.x k && v.z k) : ℂ) =
        ∏ k : Fin n, if v.z k && v.x k then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun k _ => ?_
      cases v.z k <;> cases v.x k <;> simp
    rw [hp, ← Finset.prod_filter, Finset.prod_const, PauliVec.yCount]
  rw [hsign, ← mul_pow]
  norm_num

/-- Every unsigned Pauli operator `P ∈ 𝒫⁺ₙ` is unitary. -/
theorem pauliPlusMatrix_mem_unitaryGroup {n : ℕ} (v : PauliVec n) :
    pauliPlusMatrix v ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, (pauliPlusMatrix_isHermitian v).eq,
    pauliPlusMatrix_mul_self]

/-- Symplectic commutation relation for unsigned Pauli operators:
`P_v P_w = (-1)^{ω(v, w)} P_w P_v`. -/
theorem pauliPlusMatrix_mul_comm {n : ℕ} (v w : PauliVec n) :
    pauliPlusMatrix v * pauliPlusMatrix w =
      (signVal (PauliVec.symplecticForm v w) : ℂ) • (pauliPlusMatrix w * pauliPlusMatrix v) := by
  simp only [pauliPlusMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliString]
  have h1 : pauliXPow v.x * pauliZPow v.z * (pauliXPow w.x * pauliZPow w.z) =
      (signVal (w.x ⬝ᵥ v.z) : ℂ) • (pauliXPow (v.x + w.x) * pauliZPow (v.z + w.z)) := by
    calc pauliXPow v.x * pauliZPow v.z * (pauliXPow w.x * pauliZPow w.z)
        = pauliXPow v.x * ((pauliZPow v.z * pauliXPow w.x) * pauliZPow w.z) := by
          simp only [mul_assoc]
      _ = pauliXPow v.x *
            (((signVal (w.x ⬝ᵥ v.z) : ℂ) • (pauliXPow w.x * pauliZPow v.z)) * pauliZPow w.z) := by
          rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (w.x ⬝ᵥ v.z) : ℂ) •
            ((pauliXPow v.x * pauliXPow w.x) * (pauliZPow v.z * pauliZPow w.z)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
      _ = (signVal (w.x ⬝ᵥ v.z) : ℂ) • (pauliXPow (v.x + w.x) * pauliZPow (v.z + w.z)) := by
          rw [pauliXPow_mul, pauliZPow_mul]
  have h2 : pauliXPow w.x * pauliZPow w.z * (pauliXPow v.x * pauliZPow v.z) =
      (signVal (v.x ⬝ᵥ w.z) : ℂ) • (pauliXPow (v.x + w.x) * pauliZPow (v.z + w.z)) := by
    calc pauliXPow w.x * pauliZPow w.z * (pauliXPow v.x * pauliZPow v.z)
        = pauliXPow w.x * ((pauliZPow w.z * pauliXPow v.x) * pauliZPow v.z) := by
          simp only [mul_assoc]
      _ = pauliXPow w.x *
            (((signVal (v.x ⬝ᵥ w.z) : ℂ) • (pauliXPow v.x * pauliZPow w.z)) * pauliZPow v.z) := by
          rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (v.x ⬝ᵥ w.z) : ℂ) •
            ((pauliXPow w.x * pauliXPow v.x) * (pauliZPow w.z * pauliZPow v.z)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
      _ = (signVal (v.x ⬝ᵥ w.z) : ℂ) • (pauliXPow (v.x + w.x) * pauliZPow (v.z + w.z)) := by
          rw [pauliXPow_mul, pauliZPow_mul, add_comm w.x v.x, add_comm w.z v.z]
  rw [h1, h2, smul_smul, smul_smul, PauliVec.symplecticForm, signVal_xor, Complex.ofReal_mul,
    dotProduct_comm v.z w.x]
  congr 1
  have hsq : (signVal (v.x ⬝ᵥ w.z) : ℂ) * (signVal (v.x ⬝ᵥ w.z) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (v.x ⬝ᵥ w.z)
  linear_combination -(Complex.I ^ v.yCount * Complex.I ^ w.yCount * (signVal (w.x ⬝ᵥ v.z) : ℂ)) *
    hsq

/-- Two unsigned Pauli operators commute iff their symplectic pairing vanishes. -/
theorem commute_pauliPlusMatrix_iff {n : ℕ} (v w : PauliVec n) :
    Commute (pauliPlusMatrix v) (pauliPlusMatrix w) ↔ PauliVec.symplecticForm v w = false := by
  change pauliPlusMatrix v * pauliPlusMatrix w = pauliPlusMatrix w * pauliPlusMatrix v ↔ _
  rw [pauliPlusMatrix_mul_comm]
  constructor
  · intro h
    cases hs : PauliVec.symplecticForm v w
    · rfl
    · rw [hs, signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
      have h2 : (2 : ℂ) • (pauliPlusMatrix w * pauliPlusMatrix v) = 0 := by
        rw [two_smul]
        nth_rw 1 [← h]
        exact neg_add_cancel _
      have h0 : pauliPlusMatrix w * pauliPlusMatrix v = 0 :=
        (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hid : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
        calc (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
            = pauliPlusMatrix v * (pauliPlusMatrix w * pauliPlusMatrix w) * pauliPlusMatrix v := by
              rw [pauliPlusMatrix_mul_self, Matrix.mul_one, pauliPlusMatrix_mul_self]
          _ = pauliPlusMatrix v * pauliPlusMatrix w * (pauliPlusMatrix w * pauliPlusMatrix v) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero]
      have h10 : (1 : ℂ) = 0 := by
        simpa using congrFun (congrFun hid (fun _ => false)) (fun _ => false)
      exact absurd h10 one_ne_zero
  · intro h
    rw [h, signVal_false, Complex.ofReal_one, one_smul]

private theorem pauliPlusMatrix_zero_apply {n : ℕ} (v : PauliVec n) :
    pauliPlusMatrix v 0 v.x = Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ v.x) : ℂ) := by
  simp [pauliPlusMatrix, pauliString_apply]

/-- Two unsigned Pauli operators have the same matrix (up to any nonzero scalar) iff they have the
same vector encoding. -/
theorem pauliPlusMatrix_eq_smul_iff {n : ℕ} {v w : PauliVec n} {c : ℂ} (hc : c ≠ 0) :
    pauliPlusMatrix v = c • pauliPlusMatrix w ↔ v = w ∧ c = 1 := by
  constructor
  · intro h
    have hx : v.x = w.x := by
      have h0 := congrFun (congrFun h (0 : Fin n → Bool)) v.x
      rw [Matrix.smul_apply, smul_eq_mul, pauliPlusMatrix_zero_apply] at h0
      simp only [pauliPlusMatrix, Matrix.smul_apply, pauliString_apply, smul_eq_mul,
        zero_add] at h0
      by_cases hxw : v.x = w.x
      · exact hxw
      · rw [ite_eq_right hxw, mul_zero, mul_zero] at h0
        have hlhs : Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ v.x) : ℂ) ≠ 0 := by
          apply mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
          cases v.z ⬝ᵥ v.x <;> simp
        exact absurd h0 hlhs
    have hz : v.z = w.z := by
      funext k
      have h0 := congrFun (congrFun h (0 : Fin n → Bool)) v.x
      rw [Matrix.smul_apply, smul_eq_mul, pauliPlusMatrix_zero_apply, hx,
        pauliPlusMatrix_zero_apply] at h0
      let ek : Fin n → Bool := fun i => if i = k then true else false
      have hk := congrFun (congrFun h ek) (ek + v.x)
      simp only [pauliPlusMatrix, Matrix.smul_apply, pauliString_apply, smul_eq_mul, hx,
        ↓reduceIte] at hk
      have hne0 : Complex.I ^ w.yCount ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      have hs0 : (signVal (w.z ⬝ᵥ w.x) : ℂ) ≠ 0 := by cases w.z ⬝ᵥ w.x <;> simp
      have hdot_ek (u : Fin n → Bool) : u ⬝ᵥ ek = u k := by
        change ∑ i : Fin n, (u i && (if i = k then true else false)) = u k
        have hzero : ∀ i ∈ Finset.univ, i ≠ k → (u i && (if i = k then true else false)) = 0 :=
          fun i _ hik => by simp [hik]; rfl
        rw [Finset.sum_eq_single k hzero (fun hk' => absurd (mem_univ k) hk')]
        simp
      have hdot_v : v.z ⬝ᵥ (ek + w.x) = (v.z k ^^ (v.z ⬝ᵥ w.x)) := by
        rw [dotProduct_add, hdot_ek]; rfl
      have hdot_w : w.z ⬝ᵥ (ek + w.x) = (w.z k ^^ (w.z ⬝ᵥ w.x)) := by
        rw [dotProduct_add, hdot_ek]; rfl
      rw [hdot_v, hdot_w, signVal_xor, signVal_xor, Complex.ofReal_mul, Complex.ofReal_mul] at hk
      have h0' : Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ w.x) : ℂ) =
          c * (Complex.I ^ w.yCount * (signVal (w.z ⬝ᵥ w.x) : ℂ)) := by
        simpa [hx] using h0
      have hratio : (signVal (v.z k) : ℂ) *
          (c * (Complex.I ^ w.yCount * (signVal (w.z ⬝ᵥ w.x) : ℂ))) =
          (signVal (w.z k) : ℂ) *
          (c * (Complex.I ^ w.yCount * (signVal (w.z ⬝ᵥ w.x) : ℂ))) := by
        calc (signVal (v.z k) : ℂ) * (c * (Complex.I ^ w.yCount * (signVal (w.z ⬝ᵥ w.x) : ℂ)))
            = (signVal (v.z k) : ℂ) * (Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ w.x) : ℂ)) := by
              rw [h0']
          _ = Complex.I ^ v.yCount * ((signVal (v.z k) : ℂ) * (signVal (v.z ⬝ᵥ w.x) : ℂ)) := by
              ring
          _ = c * (Complex.I ^ w.yCount *
                ((signVal (w.z k) : ℂ) * (signVal (w.z ⬝ᵥ w.x) : ℂ))) := hk
          _ = (signVal (w.z k) : ℂ) *
                (c * (Complex.I ^ w.yCount * (signVal (w.z ⬝ᵥ w.x) : ℂ))) := by ring
      have hunit : c * (Complex.I ^ w.yCount * (signVal (w.z ⬝ᵥ w.x) : ℂ)) ≠ 0 :=
        mul_ne_zero hc (mul_ne_zero hne0 hs0)
      have hs_eq : (signVal (v.z k) : ℂ) = (signVal (w.z k) : ℂ) := mul_right_cancel₀ hunit hratio
      cases hvz : v.z k <;> cases hwz : w.z k <;> simp only [hvz, hwz, signVal_false, signVal_true,
        Complex.ofReal_one, Complex.ofReal_neg] at hs_eq ⊢ <;> norm_num at hs_eq
    have hvw : v = w := PauliVec.ext hz hx
    subst hvw
    refine ⟨rfl, ?_⟩
    have h0 := congrFun (congrFun h (0 : Fin n → Bool)) v.x
    rw [Matrix.smul_apply, smul_eq_mul, pauliPlusMatrix_zero_apply] at h0
    have hlhs : Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ v.x) : ℂ) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      cases v.z ⬝ᵥ v.x <;> simp
    have : 1 * (Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ v.x) : ℂ)) =
        c * (Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ v.x) : ℂ)) := by
      simpa [one_mul] using h0
    exact (mul_right_cancel₀ hlhs this).symm
  · rintro ⟨rfl, rfl⟩
    simp

/-- `pauliPlusMatrix` is injective on `PauliVec n`. -/
theorem pauliPlusMatrix_injective {n : ℕ} : Function.Injective (pauliPlusMatrix (n := n)) := by
  intro v w h
  have h1 : pauliPlusMatrix v = (1 : ℂ) • pauliPlusMatrix w := by simpa using h
  exact ((pauliPlusMatrix_eq_smul_iff one_ne_zero).mp h1).1

/-- Membership in `𝒫⁺ₙ`: unsigned `n`-qubit Pauli operators (overall phase `+1`, `main.tex:90`). -/
def IsPauliPlus {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ v : PauliVec n, P = pauliPlusMatrix v

/-- Membership in `𝒫*ₙ`: Hermitian `n`-qubit Pauli operators (overall phase `±1`,
`main.tex:90`). -/
def IsPauliStar {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ v : PauliVec n, P = s • pauliPlusMatrix v

/-- Membership in `𝒫ₙ`: the full `n`-qubit Pauli group (overall phase `±1, ±i`,
`main.tex:90`). -/
def IsPauliGroup {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
    ∃ v : PauliVec n, P = c • pauliPlusMatrix v

theorem isPauliPlus_iff {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsPauliPlus P ↔ ∃ v : PauliVec n, P = pauliPlusMatrix v := Iff.rfl

theorem isPauliStar_iff {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsPauliStar P ↔ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ v : PauliVec n, P = s • pauliPlusMatrix v :=
  Iff.rfl

theorem isPauliGroup_iff {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsPauliGroup P ↔
      ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
        ∃ v : PauliVec n, P = c • pauliPlusMatrix v :=
  Iff.rfl

theorem isPauliStar_pauliPlusMatrix {n : ℕ} (v : PauliVec n) :
    IsPauliStar (pauliPlusMatrix v) :=
  ⟨1, Or.inl rfl, v, by simp⟩

theorem isPauliStar_smul {n : ℕ} {s : ℂ} (hs : s = 1 ∨ s = -1) (v : PauliVec n) :
    IsPauliStar (s • pauliPlusMatrix v) :=
  ⟨s, hs, v, rfl⟩

theorem IsPauliPlus.isPauliStar {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsPauliPlus P) : IsPauliStar P := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨1, Or.inl rfl, v, by simp⟩

theorem IsPauliStar.isPauliGroup {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsPauliStar P) : IsPauliGroup P := by
  obtain ⟨s, hs, v, rfl⟩ := h
  exact ⟨s, hs.imp_right Or.inl, v, rfl⟩

theorem IsPauliStar.isHermitian {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsPauliStar P) : P.IsHermitian := by
  obtain ⟨s, hs, v, rfl⟩ := h
  rcases hs with rfl | rfl
  · simpa using pauliPlusMatrix_isHermitian v
  · rw [neg_one_smul]
    exact (pauliPlusMatrix_isHermitian v).neg

theorem IsPauliStar.mul_self {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsPauliStar P) : P * P = 1 := by
  obtain ⟨s, hs, v, rfl⟩ := h
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliPlusMatrix_mul_self]
  rcases hs with rfl | rfl <;> simp

/-- Every Hermitian matrix in `𝒫ₙ` actually lies in `𝒫*ₙ` (overall phase `±1`). -/
theorem isPauliStar_of_isPauliGroup_of_isHermitian {n : ℕ}
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsPauliGroup P) (hH : P.IsHermitian) :
    IsPauliStar P := by
  obtain ⟨c, hc, v, rfl⟩ := hP
  have hconj : (starRingEnd ℂ) c • pauliPlusMatrix v = c • pauliPlusMatrix v := by
    have h1 := hH.eq
    rw [conjTranspose_smul, (pauliPlusMatrix_isHermitian v).eq] at h1
    exact h1
  have h0 := congrFun (congrFun hconj (0 : Fin n → Bool)) v.x
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    pauliPlusMatrix_zero_apply] at h0
  have hlhs : Complex.I ^ v.yCount * (signVal (v.z ⬝ᵥ v.x) : ℂ) ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    cases v.z ⬝ᵥ v.x <;> simp
  have hc_real : (starRingEnd ℂ) c = c := mul_right_cancel₀ hlhs h0
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, v, rfl⟩
  · exact ⟨-1, Or.inr rfl, v, rfl⟩
  · rw [Complex.conj_I] at hc_real
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -hc_real
    exact absurd ((mul_eq_zero.mp this).resolve_left (by norm_num)) Complex.I_ne_zero
  · rw [map_neg, Complex.conj_I, neg_neg] at hc_real
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination hc_real
    exact absurd ((mul_eq_zero.mp this).resolve_left (by norm_num)) Complex.I_ne_zero

/-! ### Pauli rotations and weak commutation with Clifford operators -/

/-- The **Pauli rotation** `R_P(θ) = exp(-i (θ / 2) P)` (`main.tex:91`). -/
noncomputable def pauliRotation {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp (((-Complex.I * ((θ / 2 : ℝ) : ℂ)) : ℂ) • P)

/-- **Closed-form Pauli rotation formula** (`main.tex:91`): for every matrix involution `P² = 1`
and angle `θ ∈ ℝ`, `R_P(θ) = exp(-i (θ / 2) P) = cos(θ / 2) I - i sin(θ / 2) P`. -/
theorem pauliRotation_eq_cos_sub_sin {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hP : P * P = 1) (θ : ℝ) :
    pauliRotation P θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • P := by
  let Qp : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (2⁻¹ : ℂ) • (1 + P)
  let Qm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (2⁻¹ : ℂ) • (1 - P)
  have hQp_add_Qm : Qp + Qm = 1 := by
    ext y w; simp only [Qp, Qm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hQp_sub_Qm : Qp - Qm = P := by
    ext y w; simp only [Qp, Qm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hP_mul_Qp : P * Qp = Qp := by
    simp only [Qp, Matrix.mul_smul, mul_add, Matrix.mul_one, hP, add_comm]
  have hP_mul_Qm : P * Qm = -Qm := by
    simp only [Qm, Matrix.mul_smul, mul_sub, Matrix.mul_one, hP]
    ext y w; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hPpow : ∀ k : ℕ, P ^ k = Qp + (-1 : ℂ) ^ k • Qm := by
    intro k
    induction k with
    | zero => simpa using hQp_add_Qm.symm
    | succ k ih =>
      rw [pow_succ', ih, mul_add, hP_mul_Qp, Matrix.mul_smul, hP_mul_Qm, smul_neg, pow_succ,
        mul_neg_one, neg_smul]
  let z : ℂ := -Complex.I * ((θ / 2 : ℝ) : ℂ)
  have hterm : ∀ k : ℕ,
      (k.factorial⁻¹ : ℚ) • (z • P) ^ k =
        (z ^ k / (k.factorial : ℂ)) • Qp + ((-z) ^ k / (k.factorial : ℂ)) • Qm := by
    intro k
    rw [smul_pow, hPpow k]
    ext y w
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Rat.smul_def, Rat.cast_inv,
      Rat.cast_natCast, neg_eq_neg_one_mul z, mul_pow]
    ring
  have hsum1 : HasSum (fun k : ℕ => (z ^ k / (k.factorial : ℂ)) • Qp) (Complex.exp z • Qp) := by
    have hexp : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    exact hexp.smul_const Qp
  have hsum2 : HasSum (fun k : ℕ => ((-z) ^ k / (k.factorial : ℂ)) • Qm)
      (Complex.exp (-z) • Qm) := by
    have hexp : HasSum (fun k : ℕ => (-z) ^ k / (k.factorial : ℂ)) (Complex.exp (-z)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-z)
    exact hexp.smul_const Qm
  have hexp_eq : pauliRotation P θ = Complex.exp z • Qp + Complex.exp (-z) • Qm := by
    rw [pauliRotation, NormedSpace.exp_eq_tsum_rat]
    change ∑' k : ℕ, (k.factorial⁻¹ : ℚ) • (z • P) ^ k = _
    simp_rw [hterm]
    exact (hsum1.add hsum2).tsum_eq
  rw [hexp_eq]
  have hcos : (Real.cos (θ / 2) : ℂ) = (Complex.exp z + Complex.exp (-z)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    have hz1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = -z := by simp only [z]; ring
    have hz2 : -((θ / 2 : ℝ) : ℂ) * Complex.I = z := by simp only [z]; ring
    rw [hz1, hz2, add_comm]
  have hsin : Complex.I * (Real.sin (θ / 2) : ℂ) = (Complex.exp (-z) - Complex.exp z) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hz1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = -z := by simp only [z]; ring
    have hz2 : -((θ / 2 : ℝ) : ℂ) * Complex.I = z := by simp only [z]; ring
    rw [hz1, hz2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp
    linear_combination (Complex.exp z - Complex.exp (-z)) * hI2
  ext y w
  simp only [Qp, Qm, hcos, hsin, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Every Pauli rotation `R_P(θ)` for `P ∈ 𝒫*ₙ` is unitary (`main.tex:91`). -/
theorem pauliRotation_mem_unitaryGroup {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hP : IsPauliStar P) (θ : ℝ) :
    pauliRotation P θ ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [pauliRotation_eq_cos_sub_sin hP.mul_self θ, Matrix.mem_unitaryGroup_iff,
    star_eq_conjTranspose, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, hP.isHermitian.eq]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_sub, sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul, hP.mul_self]
  have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (-Complex.I * (Real.sin (θ / 2) : ℂ)) * (Complex.I * (Real.sin (θ / 2) : ℂ))) = 1 := by
    have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination h1 - (Real.sin (θ / 2) : ℂ) ^ 2 * hI2
  ext y w
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y w * hcs

/-- Pauli rotations of commuting involutions commute. -/
theorem pauliRotation_commute_of_commute {n : ℕ}
    {P Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : P * P = 1) (hQ : Q * Q = 1)
    (hPQ : Commute P Q) (θ₁ θ₂ : ℝ) :
    Commute (pauliRotation P θ₁) (pauliRotation Q θ₂) := by
  rw [pauliRotation_eq_cos_sub_sin hP, pauliRotation_eq_cos_sub_sin hQ]
  change _ * _ = _ * _
  simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    Matrix.mul_one]
  rw [hPQ.eq]
  ext y w
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The **`n`-qubit Clifford group** (`main.tex:94-96`): unitary operators stabilizing `𝒫ₙ`
under conjugation. (Note: `main.tex:96` writes `U ∈ SU(2ⁿ)`, whereas conjugation `U† P U` is
invariant under global phase `e^{iφ}`, so standard gates `H, S, CNOT ∈ U(2ⁿ)` act identically to
their `SU(2ⁿ)` representatives; `IsSpecialClifford` adds `det U = 1`.) -/
def IsClifford {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ P, IsPauliGroup P → IsPauliGroup (U.1ᴴ * P * U.1)

/-- The special-unitary Clifford group `𝒞ₙ ⊂ SU(2ⁿ)` (`main.tex:96`). -/
def IsSpecialClifford {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  IsClifford U ∧ U.1.det = 1

theorem isClifford_iff {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ} :
    IsClifford U ↔ ∀ P, IsPauliGroup P → IsPauliGroup (U.1ᴴ * P * U.1) := Iff.rfl

theorem isClifford_one (n : ℕ) : IsClifford (1 : unitaryGroup (Fin n → Bool) ℂ) := by
  intro P hP
  simpa using hP

theorem isClifford_mul {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U * V) := by
  intro P hP
  have h1 : (U * V).1ᴴ * P * (U * V).1 = V.1ᴴ * (U.1ᴴ * P * U.1) * V.1 := by
    simp [conjTranspose_mul, mul_assoc]
  rw [h1]
  exact hV _ (hU P hP)

/-- If `U` is Clifford and `P ∈ 𝒫*ₙ`, then `U† P U ∈ 𝒫*ₙ`. -/
theorem clifford_conj_isPauliStar {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ} (hU : IsClifford U)
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsPauliStar P) :
    IsPauliStar (U.1ᴴ * P * U.1) := by
  refine isPauliStar_of_isPauliGroup_of_isHermitian (hU P hP.isPauliGroup) ?_
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hP.isHermitian.eq, mul_assoc]

/-- The inverse of a Clifford unitary is Clifford. -/
theorem isClifford_inv {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ} (hU : IsClifford U) :
    IsClifford U⁻¹ := by
  intro P hP
  have hUinv : (U⁻¹ : unitaryGroup (Fin n → Bool) ℂ).1 = U.1ᴴ := rfl
  have h1 : U⁻¹.1ᴴ * P * U⁻¹.1 = U.1 * P * U.1ᴴ := by
    rw [hUinv, conjTranspose_conjTranspose]
  rw [h1]
  obtain ⟨c, hc, w, rfl⟩ := hP
  have hmap : ∀ v : PauliVec n, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ∃ v' : PauliVec n, U.1ᴴ * pauliPlusMatrix v * U.1 = s • pauliPlusMatrix v' := by
    intro v
    exact clifford_conj_isPauliStar hU (isPauliStar_pauliPlusMatrix v)
  classical
  let f : PauliVec n → PauliVec n := fun v => (hmap v).choose_spec.2.choose
  have hf_spec : ∀ v : PauliVec n, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      U.1ᴴ * pauliPlusMatrix v * U.1 = s • pauliPlusMatrix (f v) := fun v =>
    ⟨(hmap v).choose, (hmap v).choose_spec.1, (hmap v).choose_spec.2.choose_spec⟩
  have hU_mul : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hfeq
    obtain ⟨s₁, hs₁, hv₁⟩ := hf_spec v₁
    obtain ⟨s₂, hs₂, hv₂⟩ := hf_spec v₂
    have hs₂_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
    have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    rw [hfeq] at hv₁
    have hmat : U.1ᴴ * pauliPlusMatrix v₁ * U.1 =
        (s₁ * s₂⁻¹) • (U.1ᴴ * pauliPlusMatrix v₂ * U.1) := by
      rw [hv₁, hv₂, smul_smul, mul_assoc, inv_mul_cancel₀ hs₂_ne, mul_one]
    have hconj := congrArg (fun M => U.1 * M * U.1ᴴ) hmat
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, hU_mul, Matrix.mul_one,
      ← mul_assoc U.1 U.1ᴴ, Matrix.one_mul] at hconj
    exact ((pauliPlusMatrix_eq_smul_iff (mul_ne_zero hs₁_ne (inv_ne_zero hs₂_ne))).mp hconj).1
  have : Finite (PauliVec n) :=
    Finite.of_equiv (Fin (2 * n) → ZMod 2) (PauliVec.toF2Vec n).symm
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  obtain ⟨v, rfl⟩ := hf_surj w
  obtain ⟨s, hs, hv⟩ := hf_spec v
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfwd : U.1 * pauliPlusMatrix (f v) * U.1ᴴ = s • pauliPlusMatrix v := by
    calc U.1 * pauliPlusMatrix (f v) * U.1ᴴ
        = s • (U.1 * (s • pauliPlusMatrix (f v)) * U.1ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, one_smul]
      _ = s • (U.1 * (U.1ᴴ * pauliPlusMatrix v * U.1) * U.1ᴴ) := by rw [hv]
      _ = s • ((U.1 * U.1ᴴ) * pauliPlusMatrix v * (U.1 * U.1ᴴ)) := by simp only [mul_assoc]
      _ = s • pauliPlusMatrix v := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨c * s, ?_, v, ?_⟩
  · rcases hc with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> simp
  · rw [Matrix.mul_smul, Matrix.smul_mul, hfwd, smul_smul]

/-- **Weak commutation of Clifford operators and Pauli rotations** (`main.tex:98-99`):
for every unitary `U` and `P ∈ 𝒫*ₙ`, letting `P' = U† P U`, we have `R_P(θ) U = U R_{P'}(θ)`. -/
theorem pauliRotation_mul_clifford {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsPauliStar P) (θ : ℝ) :
    pauliRotation P θ * U.1 = U.1 * pauliRotation (U.1ᴴ * P * U.1) θ := by
  have hU_mul : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mul' : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hP'sq : (U.1ᴴ * P * U.1) * (U.1ᴴ * P * U.1) = 1 := by
    calc (U.1ᴴ * P * U.1) * (U.1ᴴ * P * U.1)
        = U.1ᴴ * P * (U.1 * U.1ᴴ) * P * U.1 := by simp only [mul_assoc]
      _ = U.1ᴴ * (P * P) * U.1 := by rw [hU_mul, Matrix.mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hP.mul_self, Matrix.mul_one, hU_mul']
  rw [pauliRotation_eq_cos_sub_sin hP.mul_self θ, pauliRotation_eq_cos_sub_sin hP'sq θ]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  congr 1
  calc P * U.1 = (U.1 * U.1ᴴ) * P * U.1 := by rw [hU_mul, Matrix.one_mul]
    _ = U.1 * (U.1ᴴ * P * U.1) := by simp only [mul_assoc]

/-- Forward weak commutation: `U R_P(θ) = R_{U P U†}(θ) U`. -/
theorem clifford_mul_pauliRotation {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsPauliStar P) (θ : ℝ) :
    U.1 * pauliRotation P θ = pauliRotation (U.1 * P * U.1ᴴ) θ * U.1 := by
  have hU_mul : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mul' : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hPsq : (U.1 * P * U.1ᴴ) * (U.1 * P * U.1ᴴ) = 1 := by
    calc (U.1 * P * U.1ᴴ) * (U.1 * P * U.1ᴴ)
        = U.1 * P * (U.1ᴴ * U.1) * P * U.1ᴴ := by simp only [mul_assoc]
      _ = U.1 * (P * P) * U.1ᴴ := by rw [hU_mul', Matrix.mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hP.mul_self, Matrix.mul_one, hU_mul]
  rw [pauliRotation_eq_cos_sub_sin hP.mul_self θ, pauliRotation_eq_cos_sub_sin hPsq θ]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  congr 1
  calc U.1 * P = U.1 * P * (U.1ᴴ * U.1) := by rw [hU_mul', Matrix.mul_one]
    _ = U.1 * P * U.1ᴴ * U.1 := by simp only [mul_assoc]

/-- Helper: if `U` maps every `P ∈ 𝒫⁺ₙ` to `±P'` under `U · P · U†` (with a surjection on
`PauliVec n`), then `U` is in the Clifford group `IsClifford U`. -/
theorem isClifford_of_fwd_bijective {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (f : PauliVec n → PauliVec n) (hf : Function.Surjective f)
    (hconj : ∀ v : PauliVec n, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      U.1 * pauliPlusMatrix v * U.1ᴴ = s • pauliPlusMatrix (f v)) :
    IsClifford U := by
  intro P hP
  obtain ⟨c, hc, w, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hf w
  obtain ⟨s, hs, hv⟩ := hconj v
  have hU1 : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hinv : U.1ᴴ * pauliPlusMatrix (f v) * U.1 = s • pauliPlusMatrix v := by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc U.1ᴴ * pauliPlusMatrix (f v) * U.1
        = s • (U.1ᴴ * (s • pauliPlusMatrix (f v)) * U.1) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_smul]
      _ = s • (U.1ᴴ * (U.1 * pauliPlusMatrix v * U.1ᴴ) * U.1) := by rw [hv]
      _ = s • ((U.1ᴴ * U.1) * pauliPlusMatrix v * (U.1ᴴ * U.1)) := by simp only [mul_assoc]
      _ = s • pauliPlusMatrix v := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨c * s, ?_, v, ?_⟩
  · rcases hc with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> simp
  · rw [Matrix.mul_smul, Matrix.smul_mul, hinv, smul_smul]

/-- Every unitary conjugation preserving `𝒫*ₙ` preserves the symplectic commutation relation. -/
theorem symplecticForm_conj_invariant {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    {v w v' w' : PauliVec n} {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hv : U.1 * pauliPlusMatrix v * U.1ᴴ = s₁ • pauliPlusMatrix v')
    (hw : U.1 * pauliPlusMatrix w * U.1ᴴ = s₂ • pauliPlusMatrix w') :
    PauliVec.symplecticForm v' w' = PauliVec.symplecticForm v w := by
  have hU' : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hiff : Commute (pauliPlusMatrix v') (pauliPlusMatrix w') ↔
      Commute (pauliPlusMatrix v) (pauliPlusMatrix w) := by
    change pauliPlusMatrix v' * pauliPlusMatrix w' = pauliPlusMatrix w' * pauliPlusMatrix v' ↔
      pauliPlusMatrix v * pauliPlusMatrix w = pauliPlusMatrix w * pauliPlusMatrix v
    have hs12 : s₁ * s₂ ≠ 0 := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
    have hmul1 : U.1 * (pauliPlusMatrix v * pauliPlusMatrix w) * U.1ᴴ =
        (s₁ * s₂) • (pauliPlusMatrix v' * pauliPlusMatrix w') := by
      calc U.1 * (pauliPlusMatrix v * pauliPlusMatrix w) * U.1ᴴ
          = (U.1 * pauliPlusMatrix v * U.1ᴴ) * (U.1 * pauliPlusMatrix w * U.1ᴴ) := by
            simp only [mul_assoc]
            rw [← mul_assoc U.1ᴴ U.1, hU', Matrix.one_mul]
        _ = (s₁ • pauliPlusMatrix v') * (s₂ • pauliPlusMatrix w') := by rw [hv, hw]
        _ = (s₁ * s₂) • (pauliPlusMatrix v' * pauliPlusMatrix w') := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm s₂ s₁]
    have hmul2 : U.1 * (pauliPlusMatrix w * pauliPlusMatrix v) * U.1ᴴ =
        (s₁ * s₂) • (pauliPlusMatrix w' * pauliPlusMatrix v') := by
      calc U.1 * (pauliPlusMatrix w * pauliPlusMatrix v) * U.1ᴴ
          = (U.1 * pauliPlusMatrix w * U.1ᴴ) * (U.1 * pauliPlusMatrix v * U.1ᴴ) := by
            simp only [mul_assoc]
            rw [← mul_assoc U.1ᴴ U.1, hU', Matrix.one_mul]
        _ = (s₂ • pauliPlusMatrix w') * (s₁ • pauliPlusMatrix v') := by rw [hv, hw]
        _ = (s₁ * s₂) • (pauliPlusMatrix w' * pauliPlusMatrix v') := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    constructor
    · intro h
      have heq : U.1 * (pauliPlusMatrix v * pauliPlusMatrix w) * U.1ᴴ =
          U.1 * (pauliPlusMatrix w * pauliPlusMatrix v) * U.1ᴴ := by
        rw [hmul1, hmul2, h]
      have hconj := congrArg (fun M => U.1ᴴ * M * U.1) heq
      simpa only [mul_assoc, hU', Matrix.mul_one, ← mul_assoc U.1ᴴ U.1, Matrix.one_mul] using hconj
    · intro h
      have heq : (s₁ * s₂) • (pauliPlusMatrix v' * pauliPlusMatrix w') =
          (s₁ * s₂) • (pauliPlusMatrix w' * pauliPlusMatrix v') := by
        rw [← hmul1, ← hmul2, h]
      exact smul_right_injective _ hs12 heq
  have h1 := (commute_pauliPlusMatrix_iff v' w').symm.trans
    (hiff.trans (commute_pauliPlusMatrix_iff v w))
  cases hvw' : PauliVec.symplecticForm v' w' <;> cases hvw : PauliVec.symplecticForm v w <;>
    simp [hvw', hvw] at h1 ⊢

end Papers.arxiv_2404_03280
