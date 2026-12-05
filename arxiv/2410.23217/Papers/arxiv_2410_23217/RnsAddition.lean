module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Gaur, Himanshu Thapliyal,
   "Crosstalk Attack Resilient RNS Quantum Addition", arXiv:2410.23217,
   https://arxiv.org/abs/2410.23217. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Residue Number System (RNS) Parallel Quantum Addition (`arXiv:2410.23217`, Sections III & V)

This module formalizes the mathematical foundation of Residue Number System (RNS) based Parallel
Quantum Addition (PQA) from Bhaskar Gaur and Himanshu Thapliyal, *Crosstalk Attack Resilient RNS
Quantum Addition* (`arXiv:2410.23217`, Sections III and V, Figure 2, and Table I):

1. **Canonical RNS moduli family `(2^k - 1, 2^k, 2^k + 1)`** (`main.tex:251, 289`): pairwise
   coprimality for all `k ≥ 1`, exact dynamic range `M(k) = 2^(3k) - 2^k`, and the strict bound
   `M(k) < 2^(3k)`.
2. **Chinese Remainder Theorem carry-free arithmetic** (`main.tex:233`): the ring isomorphism
   `ZMod (m₁ * m₂ * m₃) ≃+* ZMod m₁ × ZMod m₂ × ZMod m₃` for any pairwise coprime triple
   `(m₁, m₂, m₃)`.
3. **Quantum Modulo Adder (QMA) and Parallel Quantum Addition (PQA)** (`main.tex:233, 240, 251`):
   reversible unitary QMA operators `|a, b⟩ ↦ |a, a + b (mod m)⟩`, the carry-free Kronecker
   product `pqaUnitary m₁ m₂ m₃ = U_{m₁} ⊗ U_{m₂} ⊗ U_{m₃}` on three independent residue
   registers, and unitary intertwining with full modular quantum addition `qmaUnitary (m₁*m₂*m₃)`
   on arbitrary quantum superpositions.
4. **Table I moduli sets** (`main.tex:268-271`): pairwise coprimality and dynamic ranges of
   `(3, 4, 5)`, `(4, 5, 9)`, `(5, 8, 9)`, and `(7, 8, 9)`, including explicit dynamic-range
   overflow witnesses for the maximum-input `6`-bit (`31 + 31 = 62 ≥ 60`) and `9`-bit
   (`255 + 255 = 510 ≥ 504`) test cases (`main.tex:251`).

## Main definitions

* `Papers.arxiv_2410_23217.rnsRingEquiv`: three-modulus CRT ring isomorphism.
* `Papers.arxiv_2410_23217.qmaUnitary`: unitary Quantum Modulo Adder on `ZMod m × ZMod m`.
* `Papers.arxiv_2410_23217.pqaUnitary`: parallel tensor-product QMA unitary on three independent
  residue registers.
* `Papers.arxiv_2410_23217.rnsEncode`: linear isometric equivalence implementing unitary RNS
  encoding between the full register and three parallel residue registers.

## Main results

* `Papers.arxiv_2410_23217.rnsModuliTriple_coprime_12`,
  `Papers.arxiv_2410_23217.rnsModuliTriple_coprime_23`,
  `Papers.arxiv_2410_23217.rnsModuliTriple_coprime_13`: pairwise coprimality of
  `(2^k - 1, 2^k, 2^k + 1)` for `k ≥ 1`.
* `Papers.arxiv_2410_23217.rnsDynamicRange`: `(2^k - 1) * 2^k * (2^k + 1) = 2^(3*k) - 2^k`.
* `Papers.arxiv_2410_23217.pqa_intertwines_qma`: RNS encoding intertwines the parallel tensor
  product `pqaUnitary m₁ m₂ m₃` with full modular quantum addition `qmaUnitary (m₁ * m₂ * m₃)`
  on all quantum superpositions.
* `Papers.arxiv_2410_23217.pqa_eval_nat_add`: exact integer addition for inputs with
  `A + B < m₁ * m₂ * m₃`.
-/

public section

namespace Papers.arxiv_2410_23217

open Cslib.Quantum Matrix
open scoped Kronecker

/-! ### Pairwise coprimality and dynamic range of `(2^k - 1, 2^k, 2^k + 1)` -/

/-- `2^k - 1` and `2^k` are coprime for every `k : ℕ`. -/
theorem rnsModuliTriple_coprime_12 (k : ℕ) : Nat.Coprime (2 ^ k - 1) (2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have heq : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel h1).symm
  rw [heq]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

/-- `2^k` and `2^k + 1` are coprime for every `k : ℕ`. -/
theorem rnsModuliTriple_coprime_23 (k : ℕ) : Nat.Coprime (2 ^ k) (2 ^ k + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

/-- `2^k - 1` and `2^k + 1` are coprime for every `k ≥ 1` (their difference is `2` and `2^k - 1`
is odd). -/
theorem rnsModuliTriple_coprime_13 {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (2 ^ k - 1) (2 ^ k + 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hdiff : 2 ^ k + 1 = (2 ^ k - 1) + 2 := by omega
  rw [hdiff, Nat.coprime_self_add_right]
  have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hmod : (2 ^ k - 1) % 2 = 1 := by
    obtain ⟨q, hq⟩ := hdvd
    omega
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]
  norm_num

/-- Exact dynamic range of the canonical RNS triple `(2^k - 1, 2^k, 2^k + 1)` for `k ≥ 1`:
`M(k) = (2^k - 1) · 2^k · (2^k + 1) = 2^(3k) - 2^k`. -/
theorem rnsDynamicRange {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ k - 1) * 2 ^ k * (2 ^ k + 1) = 2 ^ (3 * k) - 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : 2 ^ k ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [h1, hle]
  have hpow : ((2 : ℤ) ^ (3 * k)) = ((2 : ℤ) ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm]
  rw [hpow]
  ring

/-- For every `k ≥ 1`, the canonical RNS dynamic range `(2^k - 1) · 2^k · (2^k + 1)` is strictly
less than `2^(3k)` (short by `2^k` states). -/
theorem rnsDynamicRange_lt_pow {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ k - 1) * 2 ^ k * (2 ^ k + 1) < 2 ^ (3 * k) := by
  rw [rnsDynamicRange hk]
  exact Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity))

/-! ### Three-modulus Chinese Remainder Theorem ring isomorphism -/

/-- Associativity ring isomorphism `(A × B) × C ≃+* A × B × C`. -/
private def prodAssocRingEquiv (A B C : Type*) [Semiring A] [Semiring B] [Semiring C] :
    (A × B) × C ≃+* A × B × C where
  toFun x := (x.1.1, x.1.2, x.2)
  invFun y := ((y.1, y.2.1), y.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  map_mul' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ rfl
  map_add' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Three-modulus RNS ring isomorphism
`ZMod (m₁ * m₂ * m₃) ≃+* ZMod m₁ × ZMod m₂ × ZMod m₃` for pairwise coprime moduli
`(m₁, m₂, m₃)`, constructed directly from Mathlib's `ZMod.chineseRemainder`. -/
def rnsRingEquiv {m₁ m₂ m₃ : ℕ}
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃) :
    ZMod (m₁ * m₂ * m₃) ≃+* ZMod m₁ × ZMod m₂ × ZMod m₃ :=
  ((ZMod.chineseRemainder (h13.mul_left h23)).trans
    (RingEquiv.prodCongr (ZMod.chineseRemainder h12) (RingEquiv.refl (ZMod m₃)))).trans
    (prodAssocRingEquiv (ZMod m₁) (ZMod m₂) (ZMod m₃))

/-- Carry-free parallel addition in the RNS representation (`main.tex:233`). -/
theorem rnsRingEquiv_add {m₁ m₂ m₃ : ℕ}
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃)
    (a b : ZMod (m₁ * m₂ * m₃)) :
    rnsRingEquiv h12 h13 h23 (a + b) =
      ((rnsRingEquiv h12 h13 h23 a).1 + (rnsRingEquiv h12 h13 h23 b).1,
       (rnsRingEquiv h12 h13 h23 a).2.1 + (rnsRingEquiv h12 h13 h23 b).2.1,
       (rnsRingEquiv h12 h13 h23 a).2.2 + (rnsRingEquiv h12 h13 h23 b).2.2) := by
  rw [map_add]
  rfl

/-- Carry-free parallel subtraction in the RNS representation (`main.tex:233`). -/
theorem rnsRingEquiv_sub {m₁ m₂ m₃ : ℕ}
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃)
    (a b : ZMod (m₁ * m₂ * m₃)) :
    rnsRingEquiv h12 h13 h23 (a - b) =
      ((rnsRingEquiv h12 h13 h23 a).1 - (rnsRingEquiv h12 h13 h23 b).1,
       (rnsRingEquiv h12 h13 h23 a).2.1 - (rnsRingEquiv h12 h13 h23 b).2.1,
       (rnsRingEquiv h12 h13 h23 a).2.2 - (rnsRingEquiv h12 h13 h23 b).2.2) := by
  rw [map_sub]
  rfl

/-- Carry-free parallel multiplication in the RNS representation (`main.tex:233`). -/
theorem rnsRingEquiv_mul {m₁ m₂ m₃ : ℕ}
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃)
    (a b : ZMod (m₁ * m₂ * m₃)) :
    rnsRingEquiv h12 h13 h23 (a * b) =
      ((rnsRingEquiv h12 h13 h23 a).1 * (rnsRingEquiv h12 h13 h23 b).1,
       (rnsRingEquiv h12 h13 h23 a).2.1 * (rnsRingEquiv h12 h13 h23 b).2.1,
       (rnsRingEquiv h12 h13 h23 a).2.2 * (rnsRingEquiv h12 h13 h23 b).2.2) := by
  rw [map_mul]
  rfl

/-! ### Quantum Modulo Adder (QMA) and Parallel Quantum Addition (PQA) -/

/-- Classical reversible modular-addition permutation `(a, b) ↦ (a, a + b)` on `ZMod m × ZMod m`. -/
def qmaPerm (m : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Unitary **Quantum Modulo Adder (QMA)** `U_m |a, b⟩ = |a, a + b (mod m)⟩` in
`unitaryGroup (ZMod m × ZMod m) ℂ`. -/
noncomputable def qmaUnitary (m : ℕ) [NeZero m] : unitaryGroup (ZMod m × ZMod m) ℂ :=
  ⟨(qmaPerm m)⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- Action of `qmaUnitary m` on computational basis states:
`U_m |a, b⟩ = |a, a + b⟩`. -/
theorem qmaUnitary_eval_ket (m : ℕ) [NeZero m] (a b : ZMod m) :
    unitaryEquiv (qmaUnitary m) (ket (a, b)) = ket (a, a + b) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hcol (z : ZMod m × ZMod m) :
      (qmaUnitary m : Matrix _ _ ℂ) y z * (ket (a, b)).ofLp z =
        if z = (a, b) then (if y = (a, a + b) then 1 else 0) else 0 := by
    rw [ket_apply]
    by_cases hz : z = (a, b)
    · subst hz
      by_cases hy : y = (a, a + b)
      · subst hy
        simp [qmaUnitary, qmaPerm]
      · have hne : (qmaPerm m).symm y ≠ (a, b) := by
          intro h
          apply hy
          have h' := congrArg (qmaPerm m) h
          simpa [qmaPerm] using h'
        simp [qmaUnitary, hy, hne]
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ ↦ hcol z]
  simp [ket_apply]

/-- Combined state-space index of three parallel QMA residue registers for moduli `(m₁, m₂, m₃)`. -/
abbrev RnsAddReg (m₁ m₂ m₃ : ℕ) : Type :=
  (ZMod m₁ × ZMod m₁) × (ZMod m₂ × ZMod m₂) × (ZMod m₃ × ZMod m₃)

/-- Carry-free **RNS Parallel Quantum Addition (PQA)** unitary operator
`U_{m₁} ⊗ U_{m₂} ⊗ U_{m₃}` acting independently on the three disjoint residue registers
`(ZMod m₁)², (ZMod m₂)², (ZMod m₃)²` with zero cross-register carry wires. -/
noncomputable def pqaUnitary (m₁ m₂ m₃ : ℕ) [NeZero m₁] [NeZero m₂] [NeZero m₃] :
    unitaryGroup (RnsAddReg m₁ m₂ m₃) ℂ :=
  ⟨(qmaUnitary m₁ : Matrix _ _ ℂ) ⊗ₖ
    ((qmaUnitary m₂ : Matrix _ _ ℂ) ⊗ₖ (qmaUnitary m₃ : Matrix _ _ ℂ)),
    Matrix.kronecker_mem_unitary (qmaUnitary m₁).2
      (Matrix.kronecker_mem_unitary (qmaUnitary m₂).2 (qmaUnitary m₃).2)⟩

/-- Action of `pqaUnitary m₁ m₂ m₃` on a product basis ket of the three parallel residue
registers. -/
theorem pqaUnitary_eval_ket (m₁ m₂ m₃ : ℕ) [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (a₁ b₁ : ZMod m₁) (a₂ b₂ : ZMod m₂) (a₃ b₃ : ZMod m₃) :
    unitaryEquiv (pqaUnitary m₁ m₂ m₃) (ket ((a₁, b₁), (a₂, b₂), (a₃, b₃))) =
      ket ((a₁, a₁ + b₁), (a₂, a₂ + b₂), (a₃, a₃ + b₃)) := by
  ext ⟨p₁, p₂, p₃⟩
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hterm (z : RnsAddReg m₁ m₂ m₃) :
      (pqaUnitary m₁ m₂ m₃ : Matrix _ _ ℂ) (p₁, p₂, p₃) z *
          (ket ((a₁, b₁), (a₂, b₂), (a₃, b₃))).ofLp z =
        if z = ((a₁, b₁), (a₂, b₂), (a₃, b₃)) then
          (pqaUnitary m₁ m₂ m₃ : Matrix _ _ ℂ) (p₁, p₂, p₃) ((a₁, b₁), (a₂, b₂), (a₃, b₃))
        else 0 := by
    rw [ket_apply]
    by_cases hz : z = ((a₁, b₁), (a₂, b₂), (a₃, b₃))
    · subst hz; simp
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ket_apply]
  change (qmaUnitary m₁ : Matrix _ _ ℂ) p₁ (a₁, b₁) *
      ((qmaUnitary m₂ : Matrix _ _ ℂ) p₂ (a₂, b₂) *
        (qmaUnitary m₃ : Matrix _ _ ℂ) p₃ (a₃, b₃)) = _
  have hq (m : ℕ) [NeZero m] (p : ZMod m × ZMod m) (a b : ZMod m) :
      (qmaUnitary m : Matrix _ _ ℂ) p (a, b) = if p = (a, a + b) then 1 else 0 := by
    have h := congrArg (fun v : EuclideanSpace ℂ (ZMod m × ZMod m) ↦ v.ofLp p)
      (qmaUnitary_eval_ket m a b)
    rw [unitaryEquiv_apply, ket_apply, Matrix.mulVec, dotProduct] at h
    have hsum : ∑ x : ZMod m × ZMod m, (qmaUnitary m : Matrix _ _ ℂ) p x * (ket (a, b)).ofLp x =
        (qmaUnitary m : Matrix _ _ ℂ) p (a, b) := by
      have ht (x : ZMod m × ZMod m) :
          (qmaUnitary m : Matrix _ _ ℂ) p x * (ket (a, b)).ofLp x =
            if x = (a, b) then (qmaUnitary m : Matrix _ _ ℂ) p (a, b) else 0 := by
        rw [ket_apply]
        by_cases hx : x = (a, b)
        · subst hx; simp
        · simp [hx]
      rw [Finset.sum_congr rfl fun x _ ↦ ht x]
      simp
    rw [hsum] at h
    exact h
  rw [hq m₁ p₁ a₁ b₁, hq m₂ p₂ a₂ b₂, hq m₃ p₃ a₃ b₃]
  by_cases h1 : p₁ = (a₁, a₁ + b₁) <;>
    by_cases h2 : p₂ = (a₂, a₂ + b₂) <;>
    by_cases h3 : p₃ = (a₃, a₃ + b₃) <;>
    simp [h1, h2, h3]

/-- Basis bijection encoding a full-register operand pair `(a, b) ∈ (ZMod (m₁*m₂*m₃))²` into three
parallel RNS residue pairs `((a₁, b₁), (a₂, b₂), (a₃, b₃))`. -/
def rnsEncodeEquiv {m₁ m₂ m₃ : ℕ}
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃) :
    ZMod (m₁ * m₂ * m₃) × ZMod (m₁ * m₂ * m₃) ≃ RnsAddReg m₁ m₂ m₃ where
  toFun p :=
    let ea := rnsRingEquiv h12 h13 h23 p.1
    let eb := rnsRingEquiv h12 h13 h23 p.2
    ((ea.1, eb.1), (ea.2.1, eb.2.1), (ea.2.2, eb.2.2))
  invFun q :=
    ((rnsRingEquiv h12 h13 h23).symm (q.1.1, q.2.1.1, q.2.2.1),
     (rnsRingEquiv h12 h13 h23).symm (q.1.2, q.2.1.2, q.2.2.2))
  left_inv p := by
    ext <;> simp
  right_inv q := by
    rcases q with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨a₃, b₃⟩⟩
    simp

/-- Unitary (linear isometric equivalence) RNS basis-change encoder from the full-adder Hilbert
space `ℂ^{(ZMod M)²}` onto the parallel residue Hilbert space `ℂ^{RnsAddReg m₁ m₂ m₃}`. -/
noncomputable def rnsEncode {m₁ m₂ m₃ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃) :
    EuclideanSpace ℂ (ZMod (m₁ * m₂ * m₃) × ZMod (m₁ * m₂ * m₃)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (RnsAddReg m₁ m₂ m₃) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rnsEncodeEquiv h12 h13 h23)

/-- `rnsEncode` maps each computational basis ket `|a, b⟩` to its encoded residue ket. -/
theorem rnsEncode_ket {m₁ m₂ m₃ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃)
    (a b : ZMod (m₁ * m₂ * m₃)) :
    rnsEncode h12 h13 h23 (ket (a, b)) = ket (rnsEncodeEquiv h12 h13 h23 (a, b)) := by
  ext q
  rw [rnsEncode, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, ket_apply,
    ket_apply]
  exact if_congr (Equiv.symm_apply_eq _) rfl rfl

/-- **Master RNS Parallel Quantum Addition (PQA) Correctness Theorem** (`main.tex:233, 240, 251`):
for any pairwise coprime positive moduli `(m₁, m₂, m₃)` and every quantum superposition
`ψ ∈ ℂ^{(ZMod M)²}` (`M = m₁ · m₂ · m₃`), encoding into RNS, executing the three independent
carry-free Quantum Modulo Adders in parallel (`pqaUnitary m₁ m₂ m₃`), and decoding back via CRT
equals full modular quantum addition `qmaUnitary (m₁ * m₂ * m₃)`. -/
theorem pqa_intertwines_qma {m₁ m₂ m₃ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃)
    (ψ : EuclideanSpace ℂ (ZMod (m₁ * m₂ * m₃) × ZMod (m₁ * m₂ * m₃))) :
    (rnsEncode h12 h13 h23).symm
      (unitaryEquiv (pqaUnitary m₁ m₂ m₃) (rnsEncode h12 h13 h23 ψ)) =
      unitaryEquiv (qmaUnitary (m₁ * m₂ * m₃)) ψ := by
  have hket (a b : ZMod (m₁ * m₂ * m₃)) :
      (rnsEncode h12 h13 h23).symm
        (unitaryEquiv (pqaUnitary m₁ m₂ m₃) (rnsEncode h12 h13 h23 (ket (a, b)))) =
        unitaryEquiv (qmaUnitary (m₁ * m₂ * m₃)) (ket (a, b)) := by
    rw [rnsEncode_ket, rnsEncodeEquiv, Equiv.coe_fn_mk, pqaUnitary_eval_ket, qmaUnitary_eval_ket]
    have hsum :
        (((rnsRingEquiv h12 h13 h23 a).1,
            (rnsRingEquiv h12 h13 h23 a).1 + (rnsRingEquiv h12 h13 h23 b).1),
         ((rnsRingEquiv h12 h13 h23 a).2.1,
            (rnsRingEquiv h12 h13 h23 a).2.1 + (rnsRingEquiv h12 h13 h23 b).2.1),
         ((rnsRingEquiv h12 h13 h23 a).2.2,
            (rnsRingEquiv h12 h13 h23 a).2.2 + (rnsRingEquiv h12 h13 h23 b).2.2)) =
          rnsEncodeEquiv h12 h13 h23 (a, a + b) := by
      simp [rnsEncodeEquiv, rnsRingEquiv_add]
    rw [hsum, ← rnsEncode_ket, LinearIsometryEquiv.symm_apply_apply]
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, hket a b]

/-- Exact integer addition via RNS Parallel Quantum Addition whenever `A + B < m₁ * m₂ * m₃`. -/
theorem pqa_eval_nat_add {m₁ m₂ m₃ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃)
    {A B : ℕ} (hAB : A + B < m₁ * m₂ * m₃) :
    (rnsEncode h12 h13 h23).symm
      (unitaryEquiv (pqaUnitary m₁ m₂ m₃)
        (rnsEncode h12 h13 h23 (ket ((A : ZMod (m₁ * m₂ * m₃)), (B : ZMod (m₁ * m₂ * m₃)))))) =
      ket ((A : ZMod (m₁ * m₂ * m₃)), ((A + B : ℕ) : ZMod (m₁ * m₂ * m₃))) ∧
    (((A : ZMod (m₁ * m₂ * m₃)) + (B : ZMod (m₁ * m₂ * m₃))).val = A + B) := by
  refine ⟨?_, ?_⟩
  · rw [pqa_intertwines_qma, qmaUnitary_eval_ket, Nat.cast_add]
  · rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hAB]

/-- Instantiation of `pqa_intertwines_qma` on the canonical RNS triple `(2^k - 1, 2^k, 2^k + 1)`
for every `k ≥ 1` (`main.tex:251, 289`). -/
theorem rnsCanonicalTriple_pqa_intertwines {k : ℕ} (hk : 1 ≤ k)
    (ψ : EuclideanSpace ℂ
      (ZMod ((2 ^ k - 1) * 2 ^ k * (2 ^ k + 1)) × ZMod ((2 ^ k - 1) * 2 ^ k * (2 ^ k + 1)))) :
    let _ : NeZero (2 ^ k - 1) := ⟨by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega⟩
    (rnsEncode (rnsModuliTriple_coprime_12 k) (rnsModuliTriple_coprime_13 hk)
        (rnsModuliTriple_coprime_23 k)).symm
      (unitaryEquiv (pqaUnitary (2 ^ k - 1) (2 ^ k) (2 ^ k + 1))
        (rnsEncode (rnsModuliTriple_coprime_12 k) (rnsModuliTriple_coprime_13 hk)
          (rnsModuliTriple_coprime_23 k) ψ)) =
      unitaryEquiv (qmaUnitary ((2 ^ k - 1) * 2 ^ k * (2 ^ k + 1))) ψ := by
  have hne : NeZero (2 ^ k - 1) := ⟨by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega⟩
  exact pqa_intertwines_qma (rnsModuliTriple_coprime_12 k) (rnsModuliTriple_coprime_13 hk)
    (rnsModuliTriple_coprime_23 k) ψ

/-! ### Table I RNS moduli sets (`main.tex:268-271`) and dynamic-range bounds -/

/-- Table I (`main.tex:268`), `6`-qubit adder RNS set `(3, 4, 5)`: pairwise coprime with dynamic
range `M = 60 < 2^6 = 64`. For the maximum `6`-bit QFA input `A = B = 2^5 - 1 = 31`
(`main.tex:251`), the true sum `62` overflows modulo `60` to `2`. -/
theorem table1_size6_rns :
    Nat.Coprime 3 4 ∧ Nat.Coprime 3 5 ∧ Nat.Coprime 4 5 ∧
      3 * 4 * 5 = 60 ∧ 3 * 4 * 5 < 2 ^ 6 ∧
      ((31 : ZMod (3 * 4 * 5)) + (31 : ZMod (3 * 4 * 5))).val = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  decide

/-- Table I (`main.tex:269`), `7`-qubit adder RNS set `(4, 5, 9)`: pairwise coprime with dynamic
range `M = 180 ≥ 2^7 = 128` (accommodates all `7`-bit sums without overflow). -/
theorem table1_size7_rns :
    Nat.Coprime 4 5 ∧ Nat.Coprime 4 9 ∧ Nat.Coprime 5 9 ∧
      4 * 5 * 9 = 180 ∧ 2 ^ 7 ≤ 4 * 5 * 9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table I (`main.tex:270`), `8`-qubit adder RNS set `(5, 8, 9)`: pairwise coprime with dynamic
range `M = 360 ≥ 2^8 = 256` (accommodates all `8`-bit sums without overflow). -/
theorem table1_size8_rns :
    Nat.Coprime 5 8 ∧ Nat.Coprime 5 9 ∧ Nat.Coprime 8 9 ∧
      5 * 8 * 9 = 360 ∧ 2 ^ 8 ≤ 5 * 8 * 9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table I (`main.tex:271`), `9`-qubit adder RNS set `(7, 8, 9)`: pairwise coprime with dynamic
range `M = 504 < 2^9 = 512`. For the maximum `9`-bit QFA input `A = B = 2^8 - 1 = 255`
(`main.tex:251`), the true sum `510` overflows modulo `504` to `6`. -/
theorem table1_size9_rns :
    Nat.Coprime 7 8 ∧ Nat.Coprime 7 9 ∧ Nat.Coprime 8 9 ∧
      7 * 8 * 9 = 504 ∧ 7 * 8 * 9 < 2 ^ 9 ∧
      ((255 : ZMod (7 * 8 * 9)) + (255 : ZMod (7 * 8 * 9))).val = 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  decide

end Papers.arxiv_2410_23217

end
