module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Rumyantsev, "Fast matrix
   representation for Clifford algebras", arXiv:2410.06103, https://arxiv.org/abs/2410.06103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Papers.arxiv_2410_06103.SpinorStructure
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Grade Parity, Half-Spin Sectors, and Complex Clifford Representations

Formalization of the grade-parity and half-spin structure of Section 2.5 (lines 533–535) and
the complex Clifford representation `F_ℂ` and subalgebra embeddings of Section 2.6 (lines
536–565, including Lemma 2.3) of Gleb Rumyantsev, *"Fast matrix representation for Clifford
algebras"* (`arXiv:2410.06103`), in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06103.xorParity`, `Papers.arxiv_2410_06103.xorParity_triangle`,
  `Papers.arxiv_2410_06103.xorParity_xor_left`:
  `ℤ/2ℤ` matrix entry grade parity assigned by the Hamming weight of `i ⊕ j`.
- `Papers.arxiv_2410_06103.parityAut_eq_of_mem_even`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_parityAut_apply_xorParity`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_even_entry_eq_zero`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_even_mul_entry`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_even_mul_eq_zero_of_entry_eq_zero`:
  checkerboard vanishing of odd-parity entries for even multivectors and preservation of
  entry-grade parity under multiplication by even multivectors.
- `Papers.arxiv_2410_06103.EvenParityIndex`, `Papers.arxiv_2410_06103.OddParityIndex`,
  `Papers.arxiv_2410_06103.halfSpinEvenHom`, `Papers.arxiv_2410_06103.halfSpinOddHom`,
  `Papers.arxiv_2410_06103.halfSpinProdHom`,
  `Papers.arxiv_2410_06103.halfSpinProdHom_injective`:
  explicit decomposition of `CliffordAlgebra.even (splitForm R n n)` into two chiral half-spin
  matrix representations indexed by vertex Hamming-weight parity.
- `Papers.arxiv_2410_06103.ComplexClifford`, `Papers.arxiv_2410_06103.complexGen`,
  `Papers.arxiv_2410_06103.complexCliffordIsoBaseChange`,
  `Papers.arxiv_2410_06103.complexToSplitIsometry`,
  `Papers.arxiv_2410_06103.complexToSplitEquiv`,
  `Papers.arxiv_2410_06103.fastComplexEquiv`:
  complex Clifford algebra `ℂl(2n)`, identification with the complexification of `Cl(2n, 0)`,
  explicit `ℂ`-algebra isomorphism `c : ℂl(2n) ≃ₐ[ℂ] Cl_ℂ(n, n)`, and fast complex matrix
  representation `F_ℂ(x) = F(c(x))`.
- `Papers.arxiv_2410_06103.isHermitian_fastComplexEquiv_gen`,
  `Papers.arxiv_2410_06103.fastComplexEquiv_one_zero`,
  `Papers.arxiv_2410_06103.fastComplexEquiv_one_one`:
  Hermiticity of every complex generator matrix `F_ℂ(e'_k)` for `0 ≤ k < 2n` (Lemma 2.3) and
  explicit `2 × 2` Pauli matrices for `n = 1`.
- `Papers.arxiv_2410_06103.complexSplitProdFun`,
  `Papers.arxiv_2410_06103.complexSplitProdIsometryEquiv`,
  `Papers.arxiv_2410_06103.complexSplitIsometry`,
  `Papers.arxiv_2410_06103.complexSplitEmbed`,
  `Papers.arxiv_2410_06103.complexSplitEmbed_injective`,
  `Papers.arxiv_2410_06103.realToComplexVec`,
  `Papers.arxiv_2410_06103.realToComplexSplit`,
  `Papers.arxiv_2410_06103.realToComplexSplit_injective`,
  `Papers.arxiv_2410_06103.realSplitEmbed`,
  `Papers.arxiv_2410_06103.realSplitEmbed_injective`,
  `Papers.arxiv_2410_06103.tauCetiRealCliffordEmbed`,
  `Papers.arxiv_2410_06103.tauCetiRealCliffordEmbed_injective`:
  injective embeddings of arbitrary complex and real Clifford algebras `Cl(p, q)` into
  `ℂl(2 ⌈(p + q) / 2⌉)`.

## Source correspondence

- Section 2.5 (`clifft.tex`, lines 533–535): `xorParity`, `xorParity_triangle`,
  `xorParity_xor_left`, `parityAut_eq_of_mem_even`, `fastMatrixEquiv_parityAut_apply_xorParity`,
  `fastMatrixEquiv_even_entry_eq_zero`, `fastMatrixEquiv_mem_even_entry_eq_zero`,
  `fastMatrixEquiv_even_mul_entry`, `fastMatrixEquiv_even_mul_eq_zero_of_entry_eq_zero`,
  `fastMatrixEquiv_mem_even_mul_eq_zero_of_entry_eq_zero`,
  `fastMatrixEquiv_posBlade_mul_minIdealProj_eq_zero_of_xorParity_ne`,
  `EvenParityIndex`, `OddParityIndex`, `halfSpinEvenHom`, `halfSpinOddHom`,
  `halfSpinProdHom`, `halfSpinProdHom_injective`.
- Section 2.6 (`clifft.tex`, lines 536–565):
  - Equations `(540)`–`(545)`: `ComplexClifford`, `complexGen`, `complexPiEquivTensor`,
    `complexBaseChangeIsometry`, `complexCliffordIsoBaseChange`, `complexToSplitFun`,
    `complexToSplitIsometry`, `complexToSplitEquiv`.
  - Equation `(551)`: `fastComplexEquiv`.
  - Lines `554`–`555`: `complexSplitEmbed`, `complexSplitEmbed_injective`,
    `realToComplexSplit`, `realToComplexSplit_injective`, `realSplitEmbed`,
    `realSplitEmbed_injective`, `tauCetiRealCliffordEmbed`, `tauCetiRealCliffordEmbed_injective`.
  - Lemma 2.3 (`clifft.tex`, lines 558–564): `isHermitian_fastComplexEquiv_gen`,
    `fastComplexEquiv_one_zero`, `fastComplexEquiv_one_one`, `sampleComplexCl2`.

## Formalization Notes

- Proof of Lemma 2.3 (`clifft.tex`, lines 562–563): the printed proof swaps the parity of `k`,
  stating that `F_ℂ(e'_k) = F(e_{k/2})` for odd `k` and `F_ℂ(e'_k) = F(i ẽ_{(k-1)/2})` for
  even `k`. By Equation `(540)`, `e'_{2m} ↦ e_m` holds for even `k = 2m` and
  `e'_{2m+1} ↦ -i ẽ_m` holds for odd `k = 2m + 1` (verified explicitly for `n = 1` in
  `fastComplexEquiv_one_zero` and `fastComplexEquiv_one_one`). Lemma 2.3 itself holds as
  stated (`isHermitian_fastComplexEquiv_gen`).
-/

@[expose] public section

namespace Papers.arxiv_2410_06103

open scoped Matrix TensorProduct

/-! ### 1. Section 2.5: Matrix grade parity and half-spin representations -/

section GradeParity

/-- XOR Hamming-weight parity `((bitWeight n (i ⊕ j) : ℕ) : ZMod 2)` assigning a `ℤ/2ℤ` grade
parity to every matrix entry `(i, j)`. -/
def xorParity {n : ℕ} (i j : Fin (2 ^ n)) : ZMod 2 :=
  ((bitWeight n ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩ : ℕ) : ZMod 2)

/-- Defining formula for `xorParity`. -/
theorem xorParity_def {n : ℕ} (i j : Fin (2 ^ n)) :
    xorParity i j =
      ((bitWeight n ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩ : ℕ) : ZMod 2) := rfl

/-- Diagonal entries have zero grade parity (`xorParity i i = 0`). -/
@[simp]
theorem xorParity_self {n : ℕ} (i : Fin (2 ^ n)) : xorParity i i = 0 := by
  have hz : (⟨i.val ^^^ i.val, Nat.xor_lt_two_pow i.isLt i.isLt⟩ : Fin (2 ^ n)) = 0 :=
    Fin.ext (Nat.xor_self i.val)
  rw [xorParity_def, hz, bitWeight_zero_val, Nat.cast_zero]

/-- `xorParity` is symmetric (`xorParity i j = xorParity j i`). -/
theorem xorParity_comm {n : ℕ} (i j : Fin (2 ^ n)) : xorParity i j = xorParity j i := by
  have hcomm : (⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩ : Fin (2 ^ n)) =
      ⟨j.val ^^^ i.val, Nat.xor_lt_two_pow j.isLt i.isLt⟩ := Fin.ext (Nat.xor_comm i.val j.val)
  rw [xorParity_def, xorParity_def, hcomm]

private lemma bitWeight_xor_zmod_two {n : ℕ} (i j : Fin (2 ^ n)) :
    ((bitWeight n ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩ : ℕ) : ZMod 2) =
      (bitWeight n i : ZMod 2) + (bitWeight n j : ZMod 2) := by
  simp only [bitWeight_def, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Nat.testBit_xor]
  cases Nat.testBit i.val k.val <;> cases Nat.testBit j.val k.val <;> decide

private lemma zmod_two_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

/-- Triangle identity `xorParity i k + xorParity k j = xorParity i j` in `ZMod 2`. -/
theorem xorParity_triangle {n : ℕ} (i j k : Fin (2 ^ n)) :
    xorParity i k + xorParity k j = xorParity i j := by
  rw [xorParity_def, xorParity_def, xorParity_def, bitWeight_xor_zmod_two,
    bitWeight_xor_zmod_two, bitWeight_xor_zmod_two]
  calc ((bitWeight n i : ZMod 2) + (bitWeight n k : ZMod 2)) +
        ((bitWeight n k : ZMod 2) + (bitWeight n j : ZMod 2)) =
      (bitWeight n i : ZMod 2) + ((bitWeight n k : ZMod 2) + (bitWeight n k : ZMod 2)) +
        (bitWeight n j : ZMod 2) := by ring
    _ = (bitWeight n i : ZMod 2) + (bitWeight n j : ZMod 2) := by rw [zmod_two_add_self, add_zero]

/-- Grade parity of `(σ ⊕ ρ, σ)` equals the Hamming weight parity `(bitWeight n ρ : ZMod 2)`. -/
theorem xorParity_xor_left {n : ℕ} (σ ρ : Fin (2 ^ n)) :
    xorParity ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ σ =
      (bitWeight n ρ : ZMod 2) := by
  have h : (⟨(σ.val ^^^ ρ.val) ^^^ σ.val,
      Nat.xor_lt_two_pow (Nat.xor_lt_two_pow σ.isLt ρ.isLt) σ.isLt⟩ : Fin (2 ^ n)) = ρ := by
    apply Fin.ext; change (σ.val ^^^ ρ.val) ^^^ σ.val = ρ.val
    rw [Nat.xor_comm]; apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_xor]
  rw [xorParity_def, h]

private lemma xorParity_blockIndexEquiv (n : ℕ) (b₁ b₂ : Fin 2) (r₁ r₂ : Fin (2 ^ n)) :
    xorParity (blockIndexEquiv n (b₁, r₁)) (blockIndexEquiv n (b₂, r₂)) =
      xorParity r₁ r₂ + ((b₁.val ^^^ b₂.val : ℕ) : ZMod 2) := by
  rw [xorParity_def, fin_xor_blockIndexEquiv, bitWeight_succ, Nat.cast_add, xorParity_def]

private lemma zmod_two_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Every even multivector `m ∈ CliffordAlgebra.even (splitForm R n n)` is fixed by `parityAut`. -/
theorem parityAut_eq_of_mem_even (R : Type*) [CommRing R] (n : ℕ) {m : SplitClifford R n n}
    (hm : m ∈ CliffordAlgebra.even (splitForm R n n)) : parityAut R n n m = m :=
  CliffordAlgebra.involute_eq_of_mem_even hm

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Entrywise action of `parityAut R n n` on `fastMatrixEquiv R n m`: multiplies entry `(i, k)`
by `1` when `xorParity i k = 0` and `-1` when `xorParity i k ≠ 0`. -/
theorem fastMatrixEquiv_parityAut_apply_xorParity (n : ℕ) (m : SplitClifford R n n)
    (i k : Fin (2 ^ n)) :
    (fastMatrixEquiv R n (parityAut R n n m)) i k =
      (if xorParity i k = 0 then (1 : R) else -1) * (fastMatrixEquiv R n m) i k := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega); have hk : k = 0 := Fin.ext (by omega); subst hi hk
    rw [xorParity_self, ite_eq_left rfl, one_mul, splitCliffordZero_eq_algebraMap R m,
      parityAut_apply, CliffordAlgebra.involute.commutes]
  | succ n ih =>
    obtain ⟨⟨A00, A01, A10, A11⟩, rfl, _⟩ := existsUnique_bladeQuarter R n n m
    have hp : parityAut R (n + 1) (n + 1) (bladeQuarter R n n A00 A01 A10 A11) =
        bladeQuarter R n n (parityAut R n n A00) (-parityAut R n n A01)
          (-parityAut R n n A10) (parityAut R n n A11) := by
      simp only [bladeQuarter_def, map_add, map_mul, parityAut_embedSplit, parityAut_posGen,
        parityAut_negGen, map_neg, neg_mul, mul_neg, neg_neg]
    rw [hp, fastMatrixEquiv_bladeQuarter, fastMatrixEquiv_bladeQuarter]
    simp only [map_add, map_sub, map_neg, parityAut_parityAut]
    obtain ⟨⟨bi, ri⟩, rfl⟩ := (blockIndexEquiv n).surjective i
    obtain ⟨⟨bk, rk⟩, rfl⟩ := (blockIndexEquiv n).surjective k
    rw [xorParity_blockIndexEquiv]
    rcases zmod_two_eq_zero_or_one (xorParity ri rk) with hrik | hrik <;>
      rcases Fin.exists_fin_two.mp ⟨bi, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨bk, rfl⟩ with rfl | rfl <;>
      simp only [blockIndexEquiv_zero, blockIndexEquiv_one, assembleBlocks_zero_zero,
        assembleBlocks_zero_one, assembleBlocks_one_zero, assembleBlocks_one_one,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Fin.val_zero, Fin.val_one,
        Nat.zero_xor, Nat.xor_zero, Nat.xor_self, Nat.cast_zero, Nat.cast_one, add_zero, zero_add,
        hrik, zmod_two_one_add_one, one_ne_zero, ↓reduceIte, one_mul, neg_one_mul,
        ih A00 ri rk, ih A01 ri rk, ih A10 ri rk, ih A11 ri rk] <;>
      ring

/-- Any `parityAut`-invariant element `m` (`parityAut R n n m = m`) has zero matrix entry at
`(i, k)` whenever `xorParity i k ≠ 0`. -/
theorem fastMatrixEquiv_even_entry_eq_zero (n : ℕ) {m : SplitClifford R n n}
    (hm : parityAut R n n m = m) {i k : Fin (2 ^ n)} (hik : xorParity i k ≠ 0) :
    (fastMatrixEquiv R n m) i k = 0 := by
  have h := fastMatrixEquiv_parityAut_apply_xorParity R n m i k
  rw [hm, ite_eq_right hik, neg_one_mul] at h
  have h2 : (2 : R) * (fastMatrixEquiv R n m) i k = 0 := by
    calc (2 : R) * (fastMatrixEquiv R n m) i k =
          (fastMatrixEquiv R n m) i k + (fastMatrixEquiv R n m) i k := two_mul _
      _ = (fastMatrixEquiv R n m) i k + -(fastMatrixEquiv R n m) i k :=
          congrArg ((fastMatrixEquiv R n m) i k + ·) h
      _ = 0 := add_neg_cancel _
  calc (fastMatrixEquiv R n m) i k = ⅟(2 : R) * ((2 : R) * (fastMatrixEquiv R n m) i k) := by
        rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = 0 := by rw [h2, mul_zero]

/-- Every even multivector `m ∈ CliffordAlgebra.even (splitForm R n n)` has zero matrix entry at
`(i, k)` whenever `xorParity i k ≠ 0`. -/
theorem fastMatrixEquiv_mem_even_entry_eq_zero (n : ℕ) {m : SplitClifford R n n}
    (hm : m ∈ CliffordAlgebra.even (splitForm R n n)) {i k : Fin (2 ^ n)}
    (hik : xorParity i k ≠ 0) : (fastMatrixEquiv R n m) i k = 0 :=
  fastMatrixEquiv_even_entry_eq_zero R n (parityAut_eq_of_mem_even R n hm) hik

/-- Under left multiplication by an even multivector (`parityAut R n n m = m`), entry `(i, j)` of
`fastMatrixEquiv R n (m * a)` depends only on indices `k` with `xorParity k j = xorParity i j`. -/
theorem fastMatrixEquiv_even_mul_entry (n : ℕ) {m : SplitClifford R n n}
    (hm : parityAut R n n m = m) (a : SplitClifford R n n) (i j : Fin (2 ^ n)) :
    (fastMatrixEquiv R n (m * a)) i j =
      ∑ k : Fin (2 ^ n),
        if xorParity k j = xorParity i j then
          (fastMatrixEquiv R n m) i k * (fastMatrixEquiv R n a) k j
        else 0 := by
  rw [map_mul, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : xorParity k j = xorParity i j
  · rw [ite_eq_left hkj]
  · rw [ite_eq_right hkj]
    have hik : xorParity i k ≠ 0 := fun h0 ↦ by
      have htri := xorParity_triangle i j k; rw [h0, zero_add] at htri; exact hkj htri
    rw [fastMatrixEquiv_even_entry_eq_zero R n hm hik, zero_mul]

/-- Grade-parity preservation under multiplication by an even multivector: if every entry
`(k, j)` of `fastMatrixEquiv R n a` of grade parity `p` vanishes, then every entry `(i, j)` of
`fastMatrixEquiv R n (m * a)` of grade parity `p` also vanishes. -/
theorem fastMatrixEquiv_even_mul_eq_zero_of_entry_eq_zero (n : ℕ) {m : SplitClifford R n n}
    (hm : parityAut R n n m = m) (a : SplitClifford R n n) (j : Fin (2 ^ n)) (p : ZMod 2)
    (ha : ∀ k : Fin (2 ^ n), xorParity k j = p → (fastMatrixEquiv R n a) k j = 0)
    (i : Fin (2 ^ n)) (hi : xorParity i j = p) :
    (fastMatrixEquiv R n (m * a)) i j = 0 := by
  rw [fastMatrixEquiv_even_mul_entry R n hm a i j]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hkj
  · rw [ha k (hkj.trans hi), mul_zero]
  · rfl

/-- Grade-parity preservation stated directly for `m ∈ CliffordAlgebra.even (splitForm R n n)`. -/
theorem fastMatrixEquiv_mem_even_mul_eq_zero_of_entry_eq_zero (n : ℕ) {m : SplitClifford R n n}
    (hm : m ∈ CliffordAlgebra.even (splitForm R n n)) (a : SplitClifford R n n)
    (j : Fin (2 ^ n)) (p : ZMod 2)
    (ha : ∀ k : Fin (2 ^ n), xorParity k j = p → (fastMatrixEquiv R n a) k j = 0)
    (i : Fin (2 ^ n)) (hi : xorParity i j = p) :
    (fastMatrixEquiv R n (m * a)) i j = 0 :=
  fastMatrixEquiv_even_mul_eq_zero_of_entry_eq_zero R n (parityAut_eq_of_mem_even R n hm)
    a j p ha i hi

/-- In `fastMatrixEquiv R n (posBlade R n ρ * minIdealProj R n σ)`, every entry `(i, j)` whose
grade parity `xorParity i j` differs from the blade grade parity `(bitWeight n ρ : ZMod 2)` is
zero. -/
theorem fastMatrixEquiv_posBlade_mul_minIdealProj_eq_zero_of_xorParity_ne
    (n : ℕ) (ρ σ i j : Fin (2 ^ n)) (h : xorParity i j ≠ (bitWeight n ρ : ZMod 2)) :
    (fastMatrixEquiv R n (posBlade R n ρ * minIdealProj R n σ)) i j = 0 := by
  rw [fastMatrixEquiv_posBlade_mul_minIdealProj_apply]
  split_ifs with hij
  · exfalso; apply h
    have hi : i = ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ := Fin.ext hij.1.symm
    rw [hi, hij.2]; exact xorParity_xor_left j ρ
  · rfl

/-- Even-parity matrix index subtype `{i : Fin (2 ^ n) // xorParity i 0 = 0}` indexing the first
chiral half-spin representation. -/
abbrev EvenParityIndex (n : ℕ) := {i : Fin (2 ^ n) // xorParity i 0 = 0}

/-- Odd-parity matrix index subtype `{i : Fin (2 ^ n) // xorParity i 0 = 1}` indexing the second
chiral half-spin representation. -/
abbrev OddParityIndex (n : ℕ) := {i : Fin (2 ^ n) // xorParity i 0 = 1}

noncomputable section HalfSpin

private lemma xorParity_ne_zero_of_eq_one {n : ℕ} {i k : Fin (2 ^ n)}
    (hi : xorParity i 0 = 0) (hk : xorParity k 0 = 1) : xorParity i k ≠ 0 := by
  have htri := xorParity_triangle i 0 k
  rw [hi, hk] at htri
  intro h0
  rw [h0, zero_add] at htri
  exact one_ne_zero htri

private lemma xorParity_ne_zero_of_one_zero {n : ℕ} {i k : Fin (2 ^ n)}
    (hi : xorParity i 0 = 1) (hk : xorParity k 0 = 0) : xorParity i k ≠ 0 := by
  have htri := xorParity_triangle i 0 k
  rw [hi, hk, add_zero] at htri
  intro h0
  rw [h0] at htri
  exact zero_ne_one htri

/-- First chiral half-spin representation of `CliffordAlgebra.even (splitForm R n n)` obtained by
restricting `fastMatrixEquiv R n` to `EvenParityIndex n`. -/
def halfSpinEvenHom (n : ℕ) :
    CliffordAlgebra.even (splitForm R n n) →ₐ[R]
      Matrix (EvenParityIndex n) (EvenParityIndex n) R where
  toFun m := Matrix.of fun i j ↦ (fastMatrixEquiv R n m) i.1 j.1
  map_one' := by
    ext i j
    simp only [OneMemClass.coe_one, map_one, Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff]
  map_mul' m₁ m₂ := by
    ext i j
    simp only [Subalgebra.coe_mul, map_mul, Matrix.mul_apply, Matrix.of_apply]
    have hsum :
        (∑ k : Fin (2 ^ n), (fastMatrixEquiv R n m₁) i.1 k * (fastMatrixEquiv R n m₂) k j.1) =
          ∑ k : Fin (2 ^ n),
            if xorParity k 0 = 0 then
              (fastMatrixEquiv R n m₁) i.1 k * (fastMatrixEquiv R n m₂) k j.1
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · rcases zmod_two_eq_zero_or_one (xorParity k 0) with hk0 | hk1
        · exact False.elim (hk hk0)
        · have hik : xorParity i.1 k ≠ 0 := xorParity_ne_zero_of_eq_one i.2 hk1
          rw [fastMatrixEquiv_mem_even_entry_eq_zero R n m₁.2 hik, zero_mul]
    rw [hsum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ by simpa using h)
      (fun k _ ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  map_zero' := by ext i j; simp
  map_add' m₁ m₂ := by ext i j; simp
  commutes' r := by
    ext i j
    change (fastMatrixEquiv R n (algebraMap R (SplitClifford R n n) r)) i.1 j.1 =
      (algebraMap R (Matrix (EvenParityIndex n) (EvenParityIndex n) R) r) i j
    rw [AlgEquiv.commutes, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    simp [Subtype.ext_iff]

/-- Second chiral half-spin representation of `CliffordAlgebra.even (splitForm R n n)` obtained by
restricting `fastMatrixEquiv R n` to `OddParityIndex n`. -/
def halfSpinOddHom (n : ℕ) :
    CliffordAlgebra.even (splitForm R n n) →ₐ[R]
      Matrix (OddParityIndex n) (OddParityIndex n) R where
  toFun m := Matrix.of fun i j ↦ (fastMatrixEquiv R n m) i.1 j.1
  map_one' := by
    ext i j
    simp only [OneMemClass.coe_one, map_one, Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff]
  map_mul' m₁ m₂ := by
    ext i j
    simp only [Subalgebra.coe_mul, map_mul, Matrix.mul_apply, Matrix.of_apply]
    have hsum :
        (∑ k : Fin (2 ^ n), (fastMatrixEquiv R n m₁) i.1 k * (fastMatrixEquiv R n m₂) k j.1) =
          ∑ k : Fin (2 ^ n),
            if xorParity k 0 = 1 then
              (fastMatrixEquiv R n m₁) i.1 k * (fastMatrixEquiv R n m₂) k j.1
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · rcases zmod_two_eq_zero_or_one (xorParity k 0) with hk0 | hk1
        · have hik : xorParity i.1 k ≠ 0 := xorParity_ne_zero_of_one_zero i.2 hk0
          rw [fastMatrixEquiv_mem_even_entry_eq_zero R n m₁.2 hik, zero_mul]
        · exact False.elim (hk hk1)
    rw [hsum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ by simpa using h)
      (fun k _ ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  map_zero' := by ext i j; simp
  map_add' m₁ m₂ := by ext i j; simp
  commutes' r := by
    ext i j
    change (fastMatrixEquiv R n (algebraMap R (SplitClifford R n n) r)) i.1 j.1 =
      (algebraMap R (Matrix (OddParityIndex n) (OddParityIndex n) R) r) i j
    rw [AlgEquiv.commutes, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    simp [Subtype.ext_iff]

/-- Combined half-spin block representation of `CliffordAlgebra.even (splitForm R n n)` into the
product of even- and odd-parity matrix algebras. -/
def halfSpinProdHom (n : ℕ) :
    CliffordAlgebra.even (splitForm R n n) →ₐ[R]
      Matrix (EvenParityIndex n) (EvenParityIndex n) R ×
        Matrix (OddParityIndex n) (OddParityIndex n) R :=
  AlgHom.prod (halfSpinEvenHom R n) (halfSpinOddHom R n)

/-- Defining formula for `halfSpinProdHom`. -/
theorem halfSpinProdHom_def (n : ℕ) :
    halfSpinProdHom R n = AlgHom.prod (halfSpinEvenHom R n) (halfSpinOddHom R n) := rfl

/-- `halfSpinProdHom R n` is injective on `CliffordAlgebra.even (splitForm R n n)`. -/
theorem halfSpinProdHom_injective (n : ℕ) : Function.Injective (halfSpinProdHom R n) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  have hev : halfSpinEvenHom R n m = 0 := congrArg Prod.fst hm
  have hod : halfSpinOddHom R n m = 0 := congrArg Prod.snd hm
  have hmat : fastMatrixEquiv R n (m : SplitClifford R n n) = 0 := by
    ext i j
    rcases zmod_two_eq_zero_or_one (xorParity i 0) with hi0 | hi1 <;>
      rcases zmod_two_eq_zero_or_one (xorParity j 0) with hj0 | hj1
    · exact congrArg
        (fun M : Matrix (EvenParityIndex n) (EvenParityIndex n) R ↦ M ⟨i, hi0⟩ ⟨j, hj0⟩) hev
    · exact fastMatrixEquiv_mem_even_entry_eq_zero R n m.2 (xorParity_ne_zero_of_eq_one hi0 hj1)
    · exact fastMatrixEquiv_mem_even_entry_eq_zero R n m.2 (xorParity_ne_zero_of_one_zero hi1 hj0)
    · exact congrArg
        (fun M : Matrix (OddParityIndex n) (OddParityIndex n) R ↦ M ⟨i, hi1⟩ ⟨j, hj1⟩) hod
  exact Subtype.ext ((fastMatrixEquiv R n).injective (hmat.trans (map_zero _).symm))

end HalfSpin

end GradeParity

/-! ### 2. Section 2.6: Complex Clifford algebra `ℂl(2n)`, Hermiticity, and embeddings -/

section ComplexCase

noncomputable section

/-- Complex Clifford algebra `ℂl(2n) = SplitClifford ℂ (2 * n) 0`. -/
abbrev ComplexClifford (n : ℕ) := SplitClifford ℂ (2 * n) 0

/-- Standard `k`-th generator `e'_k` (`0 ≤ k < 2n`) of `ComplexClifford n`, squaring to `1`. -/
def complexGen (n : ℕ) (k : Fin (2 * n)) : ComplexClifford n := posGen ℂ (2 * n) 0 k

/-- Defining formula for `complexGen`. -/
theorem complexGen_def (n : ℕ) (k : Fin (2 * n)) :
    complexGen n k = posGen ℂ (2 * n) 0 k := rfl

/-- Every generator `e'_k` of `ComplexClifford n` squares to `1`. -/
@[simp]
theorem complexGen_mul_self (n : ℕ) (k : Fin (2 * n)) :
    complexGen n k * complexGen n k = 1 := posGen_mul_self ℂ (2 * n) 0 k

/-- Distinct generators of `ComplexClifford n` anticommute. -/
theorem complexGen_mul_complexGen_of_ne {n : ℕ} {j k : Fin (2 * n)} (hjk : j ≠ k) :
    complexGen n j * complexGen n k = -(complexGen n k * complexGen n j) :=
  posGen_mul_posGen_of_ne ℂ (2 * n) 0 hjk

/-- Canonical `ℂ`-linear equivalence
`(Fin (2 * n + 0) → ℂ) ≃ₗ[ℂ] (ℂ ⊗[ℝ] (Fin (2 * n + 0) → ℝ))`. -/
def complexPiEquivTensor (n : ℕ) :
    (Fin (2 * n + 0) → ℂ) ≃ₗ[ℂ] (ℂ ⊗[ℝ] (Fin (2 * n + 0) → ℝ)) :=
  (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin (2 * n + 0))).symm

/-- Defining formula for `complexPiEquivTensor`. -/
theorem complexPiEquivTensor_def (n : ℕ) :
    complexPiEquivTensor n = (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin (2 * n + 0))).symm := rfl

@[simp]
private lemma complexPiEquivTensor_symm_tmul (n : ℕ) (z : ℂ) (f : Fin (2 * n + 0) → ℝ) :
    (complexPiEquivTensor n).symm (z ⊗ₜ f) = fun i ↦ z * (f i : ℂ) := by
  rw [complexPiEquivTensor_def, LinearEquiv.symm_symm, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  ext i; rw [Complex.real_smul, mul_comm]

@[simp]
private lemma complexPiEquivTensor_single (n : ℕ) (i : Fin (2 * n + 0)) :
    complexPiEquivTensor n (Pi.single i (1 : ℂ)) = (1 : ℂ) ⊗ₜ Pi.single i (1 : ℝ) := by
  rw [complexPiEquivTensor_def, TensorProduct.piScalarRight_symm_single]

private lemma complexBaseChange_comp_eq (n : ℕ) :
    (splitForm ℂ (2 * n) 0).comp (complexPiEquivTensor n).symm.toLinearMap =
      (TauCeti.realCliffordForm (2 * n) 0).baseChange ℂ := by
  apply baseChange_ext; intro m
  simp only [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
    complexPiEquivTensor_symm_tmul, one_mul, splitForm_apply, QuadraticForm.baseChange_tmul,
    TauCeti.realCliffordForm_apply, Complex.real_smul, mul_one, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < 2 * n := i.isLt
  rw [splitWeight_of_lt hi, TauCeti.realCliffordWeight_of_lt hi]; simp

/-- Quadratic-form isometry between `splitForm ℂ (2 * n) 0` and the complexification
`(TauCeti.realCliffordForm (2 * n) 0).baseChange ℂ`. -/
def complexBaseChangeIsometry (n : ℕ) :
    (splitForm ℂ (2 * n) 0).IsometryEquiv
      ((TauCeti.realCliffordForm (2 * n) 0).baseChange ℂ) where
  toLinearEquiv := complexPiEquivTensor n
  map_app' v := by
    have h := congrArg (fun Q ↦ Q (complexPiEquivTensor n v)) (complexBaseChange_comp_eq n)
    simpa using h.symm

/-- Algebra isomorphism identifying `ComplexClifford n` with the complexification
`CliffordAlgebra ((TauCeti.realCliffordForm (2 * n) 0).baseChange ℂ)`. -/
def complexCliffordIsoBaseChange (n : ℕ) :
    ComplexClifford n ≃ₐ[ℂ]
      CliffordAlgebra ((TauCeti.realCliffordForm (2 * n) 0).baseChange ℂ) :=
  CliffordAlgebra.equivOfIsometry (complexBaseChangeIsometry n)

/-- Defining formula for `complexCliffordIsoBaseChange`. -/
theorem complexCliffordIsoBaseChange_def (n : ℕ) :
    complexCliffordIsoBaseChange n =
      CliffordAlgebra.equivOfIsometry (complexBaseChangeIsometry n) := rfl

/-- `complexCliffordIsoBaseChange n` maps `complexGen n k` to
`CliffordAlgebra.ι _ (1 ⊗ₜ Pi.single (Fin.castAdd 0 k) (1 : ℝ))`. -/
@[simp]
theorem complexCliffordIsoBaseChange_gen (n : ℕ) (k : Fin (2 * n)) :
    complexCliffordIsoBaseChange n (complexGen n k) =
      CliffordAlgebra.ι ((TauCeti.realCliffordForm (2 * n) 0).baseChange ℂ)
        ((1 : ℂ) ⊗ₜ Pi.single (Fin.castAdd 0 k) (1 : ℝ)) := by
  rw [complexCliffordIsoBaseChange_def, complexGen_def, posGen_def, posVec_def,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  exact congrArg (CliffordAlgebra.ι ((TauCeti.realCliffordForm (2 * n) 0).baseChange ℂ))
    (complexPiEquivTensor_single n (Fin.castAdd 0 k))

private lemma sum_two_mul_fin (n : ℕ) (f : Fin (2 * n) → ℂ) :
    (∑ j : Fin (2 * n), f j) =
      ∑ k : Fin n, (f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : (∑ j : Fin (2 * (n + 1)), f j) =
        ∑ j : Fin (2 * n + 2), f ⟨j.val, by omega⟩ :=
      Fintype.sum_equiv (Fin.castOrderIso (by ring)).toEquiv _ _ fun _ ↦ rfl
    rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
    have hsub : (∑ x : Fin (2 * n), f ⟨(x.castSucc.castSucc : Fin (2 * n + 2)).val, by omega⟩) =
        ∑ k : Fin n, (f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩) :=
      ih (fun j ↦ f ⟨j.val, by omega⟩)
    rw [hsub, Fin.sum_univ_castSucc]; rfl

private lemma neg_I_mul_I : -Complex.I * Complex.I = (1 : ℂ) := by
  calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := neg_mul _ _
    _ = 1 := by rw [Complex.I_mul_I, neg_neg]

private lemma I_mul_neg_I : Complex.I * -Complex.I = (1 : ℂ) := by
  calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := mul_neg _ _
    _ = 1 := by rw [Complex.I_mul_I, neg_neg]

/-- Coordinate map underlying `complexToSplitIsometry`. -/
def complexToSplitFun (n : ℕ) (v : Fin (2 * n + 0) → ℂ) (i : Fin (n + n)) : ℂ :=
  if _ : (i : ℕ) < n then v ⟨2 * i.val, by omega⟩
  else -Complex.I * v ⟨2 * (i.val - n) + 1, by omega⟩

/-- Defining formula for `complexToSplitFun`. -/
theorem complexToSplitFun_def (n : ℕ) (v : Fin (2 * n + 0) → ℂ) (i : Fin (n + n)) :
    complexToSplitFun n v i =
      if _ : (i : ℕ) < n then v ⟨2 * i.val, by omega⟩
      else -Complex.I * v ⟨2 * (i.val - n) + 1, by omega⟩ := rfl

@[simp]
private lemma complexToSplitFun_castAdd (n : ℕ) (v : Fin (2 * n + 0) → ℂ) (k : Fin n) :
    complexToSplitFun n v (Fin.castAdd n k) = v ⟨2 * k.val, by omega⟩ :=
  dite_eq_left k.isLt

private lemma complexToSplitFun_natAdd (n : ℕ) (v : Fin (2 * n + 0) → ℂ) (k : Fin n) :
    complexToSplitFun n v (Fin.natAdd n k) = -Complex.I * v ⟨2 * k.val + 1, by omega⟩ := by
  have hk : ¬ ((Fin.natAdd n k : Fin (n + n)) : ℕ) < n := by simp
  rw [complexToSplitFun_def, dite_eq_right hk]; simp

/-- Explicit `ℂ`-quadratic form isometry `(splitForm ℂ (2 * n) 0).IsometryEquiv (splitForm ℂ n n)`
sending `e'_{2k} ↦ e_k` and `e'_{2k+1} ↦ -i • ẽ_k` (with inverse `e_k ↦ e'_{2k}` and
`ẽ_k ↦ i • e'_{2k+1}`). -/
def complexToSplitIsometry (n : ℕ) :
    (splitForm ℂ (2 * n) 0).IsometryEquiv (splitForm ℂ n n) where
  toFun := complexToSplitFun n
  invFun w j :=
    if _ : j.val % 2 = 0 then w ⟨j.val / 2, by omega⟩
    else Complex.I * w ⟨n + j.val / 2, by omega⟩
  left_inv v := funext fun j ↦ by
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · have hj' : (⟨j.val / 2, by omega⟩ : Fin (n + n)) =
          Fin.castAdd n ⟨j.val / 2, by omega⟩ := rfl
      rw [dite_eq_left hj, hj', complexToSplitFun_castAdd]
      exact congrArg v (Fin.ext (by simp; omega))
    · have hne : j.val % 2 ≠ 0 := by omega
      have hj' : (⟨n + j.val / 2, by omega⟩ : Fin (n + n)) =
          Fin.natAdd n ⟨j.val / 2, by omega⟩ := Fin.ext rfl
      rw [dite_eq_right hne, hj', complexToSplitFun_natAdd, ← mul_assoc, I_mul_neg_I, one_mul]
      exact congrArg v (Fin.ext (by simp; omega))
  right_inv w := funext fun i ↦ by
    dsimp only
    induction i using Fin.addCases with
    | left k =>
      have hmod : (2 * k.val) % 2 = 0 := by omega
      rw [complexToSplitFun_castAdd, dite_eq_left hmod]
      exact congrArg w (Fin.ext (by simp))
    | right k =>
      have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
      rw [complexToSplitFun_natAdd, dite_eq_right hmod, ← mul_assoc, neg_I_mul_I, one_mul]
      exact congrArg w (Fin.ext (by simp; omega))
  map_add' u v := funext fun i ↦ by
    induction i using Fin.addCases with
    | left k => simp
    | right k => simp only [complexToSplitFun_natAdd, Pi.add_apply]; ring
  map_smul' c v := funext fun i ↦ by
    induction i using Fin.addCases with
    | left k => simp [smul_eq_mul]
    | right k =>
      simp only [complexToSplitFun_natAdd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  map_app' v := by
    have hL : splitForm ℂ n n (complexToSplitFun n v) =
        ∑ k : Fin n, (v ⟨2 * k.val, by omega⟩ * v ⟨2 * k.val, by omega⟩ +
          v ⟨2 * k.val + 1, by omega⟩ * v ⟨2 * k.val + 1, by omega⟩) := by
      simp only [splitForm_apply, Fin.sum_univ_add, splitWeight_castAdd, splitWeight_natAdd,
        complexToSplitFun_castAdd, complexToSplitFun_natAdd, one_mul, neg_one_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc v ⟨2 * k.val, by omega⟩ * v ⟨2 * k.val, by omega⟩ +
            -((-Complex.I * v ⟨2 * k.val + 1, by omega⟩) *
              (-Complex.I * v ⟨2 * k.val + 1, by omega⟩)) =
            v ⟨2 * k.val, by omega⟩ * v ⟨2 * k.val, by omega⟩ +
              -(Complex.I * Complex.I) *
                (v ⟨2 * k.val + 1, by omega⟩ * v ⟨2 * k.val + 1, by omega⟩) := by ring
        _ = v ⟨2 * k.val, by omega⟩ * v ⟨2 * k.val, by omega⟩ +
              v ⟨2 * k.val + 1, by omega⟩ * v ⟨2 * k.val + 1, by omega⟩ := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
    have hR : splitForm ℂ (2 * n) 0 v = ∑ j : Fin (2 * n + 0), v j * v j := by
      rw [splitForm_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [splitWeight_of_lt j.isLt, one_mul]
    rw [hL, hR]; exact (sum_two_mul_fin n fun j ↦ v j * v j).symm

/-- Defining formula for `complexToSplitIsometry`. -/
theorem complexToSplitIsometry_def (n : ℕ) :
    (complexToSplitIsometry n : (Fin (2 * n + 0) → ℂ) → Fin (n + n) → ℂ) =
      complexToSplitFun n := rfl

/-- Evaluation of `complexToSplitIsometry n` on positive coordinates `Fin.castAdd n k`. -/
@[simp]
theorem complexToSplitIsometry_apply_castAdd (n : ℕ) (v : Fin (2 * n + 0) → ℂ) (k : Fin n) :
    complexToSplitIsometry n v (Fin.castAdd n k) = v ⟨2 * k.val, by omega⟩ :=
  complexToSplitFun_castAdd n v k

/-- Evaluation of `complexToSplitIsometry n` on negative coordinates `Fin.natAdd n k`. -/
theorem complexToSplitIsometry_apply_natAdd (n : ℕ) (v : Fin (2 * n + 0) → ℂ) (k : Fin n) :
    complexToSplitIsometry n v (Fin.natAdd n k) = -Complex.I * v ⟨2 * k.val + 1, by omega⟩ :=
  complexToSplitFun_natAdd n v k

private lemma ite_fin_eq {α : Type*} [Zero α] {m₁ m₂ : ℕ} {a b : Fin m₁} {c d : Fin m₂}
    (x : α) (h : (a = b) ↔ (c = d)) :
    (if a = b then x else 0) = (if c = d then x else 0) := by
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left (h.mp hab)]
  · rw [ite_eq_right hab, ite_eq_right (fun hcd ↦ hab (h.mpr hcd))]

/-- Action of `complexToSplitIsometry n` on `posVec ℂ (2 * n) 0 ⟨2 * k.val, _⟩`. -/
@[simp]
theorem complexToSplitIsometry_posVec_even (n : ℕ) (k : Fin n) :
    complexToSplitIsometry n (posVec ℂ (2 * n) 0 ⟨2 * k.val, by omega⟩) = posVec ℂ n n k := by
  ext i; induction i using Fin.addCases with
  | left j =>
    simp only [complexToSplitIsometry_apply_castAdd, posVec_apply, Pi.single_apply]
    exact ite_fin_eq 1 (by simp [Fin.ext_iff])
  | right j =>
    simp only [complexToSplitIsometry_apply_natAdd, posVec_apply, Pi.single_apply]
    have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n + 0)) ≠
        Fin.castAdd 0 (⟨2 * k.val, by omega⟩ : Fin (2 * n)) :=
      Fin.ext_iff.not.mpr (by dsimp; omega)
    have h2 : Fin.natAdd n j ≠ Fin.castAdd n k := Fin.ext_iff.not.mpr (by dsimp; omega)
    rw [ite_eq_right h1, ite_eq_right h2, mul_zero]

/-- Action of `complexToSplitIsometry n` on `posVec ℂ (2 * n) 0 ⟨2 * k.val + 1, _⟩`. -/
@[simp]
theorem complexToSplitIsometry_posVec_odd (n : ℕ) (k : Fin n) :
    complexToSplitIsometry n (posVec ℂ (2 * n) 0 ⟨2 * k.val + 1, by omega⟩) =
      -Complex.I • negVec ℂ n n k := by
  ext i; induction i using Fin.addCases with
  | left j =>
    simp only [complexToSplitIsometry_apply_castAdd, Pi.smul_apply, posVec_apply, negVec_apply,
      Pi.single_apply, smul_eq_mul]
    have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * n + 0)) ≠
        Fin.castAdd 0 (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) :=
      Fin.ext_iff.not.mpr (by dsimp; omega)
    have h2 : Fin.castAdd n j ≠ Fin.natAdd n k := Fin.ext_iff.not.mpr (by dsimp; omega)
    rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  | right j =>
    simp only [complexToSplitIsometry_apply_natAdd, Pi.smul_apply, posVec_apply, negVec_apply,
      Pi.single_apply, smul_eq_mul]
    have hiff : ((⟨2 * j.val + 1, by omega⟩ : Fin (2 * n + 0)) =
        Fin.castAdd 0 ⟨2 * k.val + 1, by omega⟩) ↔ (Fin.natAdd n j = Fin.natAdd n k) := by
      simp [Fin.ext_iff]
    rw [ite_fin_eq (1 : ℂ) hiff]

/-- Explicit `ℂ`-algebra isomorphism `ComplexClifford n ≃ₐ[ℂ] SplitClifford ℂ n n`
(Equation (540) of `clifft.tex`). -/
def complexToSplitEquiv (n : ℕ) : ComplexClifford n ≃ₐ[ℂ] SplitClifford ℂ n n :=
  CliffordAlgebra.equivOfIsometry (complexToSplitIsometry n)

/-- Defining formula for `complexToSplitEquiv`. -/
theorem complexToSplitEquiv_def (n : ℕ) :
    complexToSplitEquiv n = CliffordAlgebra.equivOfIsometry (complexToSplitIsometry n) := rfl

/-- `complexToSplitEquiv n` maps `e'_{2k}` to `e_k`. -/
@[simp]
theorem complexToSplitEquiv_evenGen (n : ℕ) (k : Fin n) :
    complexToSplitEquiv n (complexGen n ⟨2 * k.val, by omega⟩) = posGen ℂ n n k := by
  rw [complexToSplitEquiv_def, complexGen_def, posGen_def, posGen_def,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ι _ (complexToSplitIsometry n _) = _
  rw [complexToSplitIsometry_posVec_even]

/-- `complexToSplitEquiv n` maps `e'_{2k+1}` to `-i • ẽ_k`. -/
@[simp]
theorem complexToSplitEquiv_oddGen (n : ℕ) (k : Fin n) :
    complexToSplitEquiv n (complexGen n ⟨2 * k.val + 1, by omega⟩) =
      -Complex.I • negGen ℂ n n k := by
  rw [complexToSplitEquiv_def, complexGen_def, posGen_def, negGen_def,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ι _ (complexToSplitIsometry n _) = _
  rw [complexToSplitIsometry_posVec_odd, map_smul]

/-- Inverse of `complexToSplitEquiv n` maps `e_k` to `e'_{2k}`. -/
@[simp]
theorem complexToSplitEquiv_symm_posGen (n : ℕ) (k : Fin n) :
    (complexToSplitEquiv n).symm (posGen ℂ n n k) =
      complexGen n ⟨2 * k.val, by omega⟩ := (complexToSplitEquiv n).injective (by simp)

/-- Inverse of `complexToSplitEquiv n` maps `ẽ_k` to `i • e'_{2k+1}`
(`i • e'_{2k+1} ↔ ẽ_k` in Equation (540)). -/
@[simp]
theorem complexToSplitEquiv_symm_negGen (n : ℕ) (k : Fin n) :
    (complexToSplitEquiv n).symm (negGen ℂ n n k) =
      Complex.I • complexGen n ⟨2 * k.val + 1, by omega⟩ := by
  apply (complexToSplitEquiv n).injective
  simp only [AlgEquiv.apply_symm_apply, map_smul, complexToSplitEquiv_oddGen, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Fast complex matrix representation `F_ℂ : ComplexClifford n ≃ₐ[ℂ] M_{2^n}(ℂ)` defined by
`F_ℂ(x) = F(c(x))` (Equation (551) of `clifft.tex`). -/
def fastComplexEquiv (n : ℕ) :
    ComplexClifford n ≃ₐ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (complexToSplitEquiv n).trans (fastMatrixEquiv ℂ n)

/-- Defining formula for `fastComplexEquiv`. -/
theorem fastComplexEquiv_def (n : ℕ) :
    fastComplexEquiv n = (complexToSplitEquiv n).trans (fastMatrixEquiv ℂ n) := rfl

/-- Application formula `F_ℂ(x) = F(c(x))` for `fastComplexEquiv`. -/
theorem fastComplexEquiv_apply (n : ℕ) (x : ComplexClifford n) :
    fastComplexEquiv n x = fastMatrixEquiv ℂ n (complexToSplitEquiv n x) := rfl

/-- Action of `fastComplexEquiv n` on an even generator `e'_{2k}`. -/
@[simp]
theorem fastComplexEquiv_evenGen (n : ℕ) (k : Fin n) :
    fastComplexEquiv n (complexGen n ⟨2 * k.val, by omega⟩) =
      fastMatrixEquiv ℂ n (posGen ℂ n n k) := by
  rw [fastComplexEquiv_apply, complexToSplitEquiv_evenGen]

/-- Action of `fastComplexEquiv n` on an odd generator `e'_{2k+1}`. -/
@[simp]
theorem fastComplexEquiv_oddGen (n : ℕ) (k : Fin n) :
    fastComplexEquiv n (complexGen n ⟨2 * k.val + 1, by omega⟩) =
      -Complex.I • fastMatrixEquiv ℂ n (negGen ℂ n n k) := by
  rw [fastComplexEquiv_apply, complexToSplitEquiv_oddGen, map_smul]

private lemma star_assembleBlocks_complex {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h00 : ∀ r c, star (B00 r c) = B00 r c) (h01 : ∀ r c, star (B01 r c) = B01 r c)
    (h10 : ∀ r c, star (B10 r c) = B10 r c) (h11 : ∀ r c, star (B11 r c) = B11 r c)
    (r c : Fin (2 ^ (n + 1))) :
    star (assembleBlocks ℂ B00 B01 B10 B11 r c) = assembleBlocks ℂ B00 B01 B10 B11 r c := by
  obtain ⟨⟨br, rr⟩, rfl⟩ := (blockIndexEquiv n).surjective r
  obtain ⟨⟨bc, cc⟩, rfl⟩ := (blockIndexEquiv n).surjective c
  rcases Fin.exists_fin_two.mp ⟨br, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨bc, rfl⟩ with rfl | rfl <;> simp [h00, h01, h10, h11]

private lemma star_fastMatrixEquiv_posGen (n : ℕ) (j : Fin n) (r c : Fin (2 ^ n)) :
    star ((fastMatrixEquiv ℂ n (posGen ℂ n n j)) r c) =
      (fastMatrixEquiv ℂ n (posGen ℂ n n j)) r c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [fastMatrixEquiv_posGen_last]
      refine star_assembleBlocks_complex _ _ _ _ ?_ ?_ ?_ ?_ r c <;> simp [Matrix.one_apply]
    | cast k =>
      rw [fastMatrixEquiv_posGen_castSucc]
      refine star_assembleBlocks_complex _ _ _ _ (ih k) ?_ ?_ ?_ r c <;> simp [ih k]

private lemma star_fastMatrixEquiv_negGen (n : ℕ) (j : Fin n) (r c : Fin (2 ^ n)) :
    star ((fastMatrixEquiv ℂ n (negGen ℂ n n j)) r c) =
      (fastMatrixEquiv ℂ n (negGen ℂ n n j)) r c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [fastMatrixEquiv_negGen_last]
      refine star_assembleBlocks_complex _ _ _ _ ?_ ?_ ?_ ?_ r c <;> simp [Matrix.one_apply]
    | cast k =>
      rw [fastMatrixEquiv_negGen_castSucc]
      refine star_assembleBlocks_complex _ _ _ _ (ih k) ?_ ?_ ?_ r c <;> simp [ih k]

private lemma fin_two_mul_cases {n : ℕ} (k : Fin (2 * n)) :
    (∃ j : Fin n, k = ⟨2 * j.val, by omega⟩) ∨
      (∃ j : Fin n, k = ⟨2 * j.val + 1, by omega⟩) := by
  let j : Fin n := ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
  · left; exact ⟨j, Fin.ext (by dsimp [j]; omega)⟩
  · right; exact ⟨j, Fin.ext (by dsimp [j]; omega)⟩

/-- **Lemma 2.3** (`clifft.tex`, lines 558–564): for every `n : ℕ` and `k : Fin (2 * n)`, the
complex matrix representation `fastComplexEquiv n (complexGen n k)` of the `k`-th generator
`e'_k` is Hermitian. -/
theorem isHermitian_fastComplexEquiv_gen (n : ℕ) (k : Fin (2 * n)) :
    (fastComplexEquiv n (complexGen n k)).IsHermitian := by
  rcases fin_two_mul_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [fastComplexEquiv_evenGen]; refine Matrix.IsHermitian.ext fun r c ↦ ?_
    rw [star_fastMatrixEquiv_posGen]
    exact congr_fun₂ (fastMatrixEquiv_posGen_transpose ℂ n j) r c
  · rw [fastComplexEquiv_oddGen]; refine Matrix.IsHermitian.ext fun r c ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', star_neg, Complex.star_def,
      Complex.conj_I, neg_neg, star_fastMatrixEquiv_negGen]
    have htr : (fastMatrixEquiv ℂ n (negGen ℂ n n j)) c r =
        -(fastMatrixEquiv ℂ n (negGen ℂ n n j)) r c := by
      have h := congr_fun₂ (fastMatrixEquiv_negGen_transpose ℂ n j) r c; simpa using h
    rw [htr]; ring

/-- Explicit `2 × 2` Pauli-X matrix `fastComplexEquiv 1 (complexGen 1 0)` for `n = 1` (`k = 0`). -/
theorem fastComplexEquiv_one_zero :
    fastComplexEquiv 1 (complexGen 1 0) =
      Matrix.of (m := Fin 2) (n := Fin 2) ![![0, 1], ![1, 0]] := by
  have hk : (0 : Fin (2 * 1)) = ⟨2 * (0 : Fin 1).val, by omega⟩ := rfl
  rw [hk, fastComplexEquiv_evenGen]
  change fastMatrixEquiv ℂ 1 (posGen ℂ 1 1 (Fin.last 0)) = _
  rw [fastMatrixEquiv_posGen_last]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `2 × 2` Pauli-Y matrix `fastComplexEquiv 1 (complexGen 1 1)` for `n = 1` (`k = 1`). -/
theorem fastComplexEquiv_one_one :
    fastComplexEquiv 1 (complexGen 1 1) =
      Matrix.of (m := Fin 2) (n := Fin 2) ![![0, -Complex.I], ![Complex.I, 0]] := by
  have hk : (1 : Fin (2 * 1)) = ⟨2 * (0 : Fin 1).val + 1, by omega⟩ := rfl
  rw [hk, fastComplexEquiv_oddGen]
  change -Complex.I • fastMatrixEquiv ℂ 1 (negGen ℂ 1 1 (Fin.last 0)) = _
  rw [fastMatrixEquiv_negGen_last]
  have hmat : assembleBlocks ℂ (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) 1 (-1) 0 =
      Matrix.of (m := Fin 2) (n := Fin 2) ![![0, 1], ![-1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hmat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Witness to the index-parity swap in the printed proof of Lemma 2.3 (lines 562–563 of
`clifft.tex`): for `n = 1`, the even-index generator `e'_0` has real symmetric image
`F_ℂ(e'_0) = F_1(e_0) ≠ F_1(±i ẽ_0)` while the odd-index generator `e'_1` has imaginary
antisymmetric image `F_ℂ(e'_1) = F_1(-i ẽ_0) ≠ F_1(e_0)`. -/
theorem isHermitian_fastComplexEquiv_gen_proof_erratum :
    fastComplexEquiv 1 (complexGen 1 0) ≠
        fastMatrixEquiv ℂ 1 (Complex.I • negGen ℂ 1 1 0) ∧
      fastComplexEquiv 1 (complexGen 1 1) ≠
        fastMatrixEquiv ℂ 1 (posGen ℂ 1 1 0) := by
  have hmat1 : assembleBlocks ℂ (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) 1 1 0 =
      Matrix.of (m := Fin 2) (n := Fin 2) ![![0, 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmat2 : assembleBlocks ℂ (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) 1 (-1) 0 =
      Matrix.of (m := Fin 2) (n := Fin 2) ![![0, 1], ![-1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    have hn : (0 : Fin 1) = Fin.last 0 := rfl
    rw [fastComplexEquiv_one_zero, map_smul, hn, fastMatrixEquiv_negGen_last, hmat2] at h01
    have h1I : (1 : ℂ) = Complex.I := by simpa using h01
    have him := congrArg Complex.im h1I
    simp at him
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    have hn : (0 : Fin 1) = Fin.last 0 := rfl
    rw [fastComplexEquiv_one_one, hn, fastMatrixEquiv_posGen_last, hmat1] at h01
    have hI1 : (-Complex.I : ℂ) = 1 := by simpa using h01
    have him := congrArg Complex.im hI1
    simp at him

/-- Non-degenerate multivector witness in `ComplexClifford 1` (`ℂl(2)`) combining scalar, `e'_0`,
and `e'_1` components. -/
def sampleComplexCl2 : ComplexClifford 1 :=
  2 + 3 • complexGen 1 0 + 5 • complexGen 1 1

/-- Defining formula for `sampleComplexCl2`. -/
theorem sampleComplexCl2_def :
    sampleComplexCl2 = 2 + 3 • complexGen 1 0 + 5 • complexGen 1 1 := rfl

/-- `sampleComplexCl2` is nonzero and its Hermitian generator components satisfy
`fastComplexEquiv_one_zero` and `fastComplexEquiv_one_one`. -/
theorem fastComplexEquiv_sampleComplexCl2_entry_zero_one :
    sampleComplexCl2 ≠ 0 ∧
      (fastComplexEquiv 1 sampleComplexCl2) 0 1 = 3 - 5 * Complex.I := by
  have h01 : (fastComplexEquiv 1 sampleComplexCl2) 0 1 = 3 - 5 * Complex.I := by
    rw [sampleComplexCl2_def, map_add, map_add, map_ofNat, map_nsmul, map_nsmul,
      fastComplexEquiv_one_zero, fastComplexEquiv_one_one, ← Nat.cast_smul_eq_nsmul ℂ 3,
      ← Nat.cast_smul_eq_nsmul ℂ 5]
    simp only [Matrix.add_apply, Matrix.ofNat_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_ne_one, ↓reduceIte,
      CharP.cast_eq_zero]
    ring
  refine ⟨fun h0 ↦ ?_, h01⟩
  rw [h0, map_zero, Matrix.zero_apply] at h01
  have hre := congrArg Complex.re h01
  simp at hre

/-! ### 3. Embeddings of general `Cl(p, q)` over `ℂ` and `ℝ` into `ℂl(2 ⌈(p + q) / 2⌉)` -/

section SubalgebraEmbeddings

/-- Coordinate map underlying `complexSplitProdIsometryEquiv`. -/
def complexSplitProdFun (p q : ℕ)
    (vw : (Fin (p + q) → ℂ) × (Fin (2 * ((p + q + 1) / 2) - (p + q)) → ℂ))
    (j : Fin (2 * ((p + q + 1) / 2) + 0)) : ℂ :=
  if hp : (j : ℕ) < p then vw.1 ⟨j.val, by omega⟩
  else if hq : (j : ℕ) < p + q then Complex.I * vw.1 ⟨j.val, by omega⟩
  else vw.2 ⟨j.val - (p + q), by omega⟩

/-- Defining formula for `complexSplitProdFun`. -/
theorem complexSplitProdFun_def (p q : ℕ)
    (vw : (Fin (p + q) → ℂ) × (Fin (2 * ((p + q + 1) / 2) - (p + q)) → ℂ))
    (j : Fin (2 * ((p + q + 1) / 2) + 0)) :
    complexSplitProdFun p q vw j =
      if hp : (j : ℕ) < p then vw.1 ⟨j.val, by omega⟩
      else if hq : (j : ℕ) < p + q then Complex.I * vw.1 ⟨j.val, by omega⟩
      else vw.2 ⟨j.val - (p + q), by omega⟩ := rfl

private lemma complexSplitProdFun_lt_p (p q : ℕ)
    (vw : (Fin (p + q) → ℂ) × (Fin (2 * ((p + q + 1) / 2) - (p + q)) → ℂ))
    (j : Fin (2 * ((p + q + 1) / 2) + 0)) (hp : (j : ℕ) < p) :
    complexSplitProdFun p q vw j = vw.1 ⟨j.val, by omega⟩ :=
  dite_eq_left hp

private lemma complexSplitProdFun_lt_add (p q : ℕ)
    (vw : (Fin (p + q) → ℂ) × (Fin (2 * ((p + q + 1) / 2) - (p + q)) → ℂ))
    (j : Fin (2 * ((p + q + 1) / 2) + 0)) (hp : ¬ (j : ℕ) < p) (hq : (j : ℕ) < p + q) :
    complexSplitProdFun p q vw j = Complex.I * vw.1 ⟨j.val, by omega⟩ := by
  rw [complexSplitProdFun_def, dite_eq_right hp, dite_eq_left hq]

private lemma complexSplitProdFun_ge_add (p q : ℕ)
    (vw : (Fin (p + q) → ℂ) × (Fin (2 * ((p + q + 1) / 2) - (p + q)) → ℂ))
    (j : Fin (2 * ((p + q + 1) / 2) + 0)) (hp : ¬ (j : ℕ) < p) (hq : ¬ (j : ℕ) < p + q) :
    complexSplitProdFun p q vw j = vw.2 ⟨j.val - (p + q), by omega⟩ := by
  rw [complexSplitProdFun_def, dite_eq_right hp, dite_eq_right hq]

/-- Quadratic-form isometry equivalence identifying `(splitForm ℂ p q).prod (splitForm ℂ m 0)`
with `splitForm ℂ (2 * ((p + q + 1) / 2)) 0`, where `m = 2 * ((p + q + 1) / 2) - (p + q)`. -/
def complexSplitProdIsometryEquiv (p q : ℕ) :
    ((splitForm ℂ p q).prod (splitForm ℂ (2 * ((p + q + 1) / 2) - (p + q)) 0)).IsometryEquiv
      (splitForm ℂ (2 * ((p + q + 1) / 2)) 0) where
  toFun := complexSplitProdFun p q
  invFun u :=
    (fun i ↦ if hi : (i : ℕ) < p then u ⟨i.val, by omega⟩ else -Complex.I * u ⟨i.val, by omega⟩,
     fun k ↦ u ⟨p + q + k.val, by omega⟩)
  left_inv vw := by
    rcases vw with ⟨v, w⟩
    ext i
    · dsimp only
      by_cases hi : (i : ℕ) < p
      · rw [dite_eq_left hi, complexSplitProdFun_lt_p p q (v, w) ⟨i.val, by omega⟩ hi]
      · have hq : (⟨i.val, by omega⟩ : Fin (2 * ((p + q + 1) / 2) + 0)).val < p + q := i.isLt
        rw [dite_eq_right hi, complexSplitProdFun_lt_add p q (v, w) ⟨i.val, by omega⟩ hi hq,
          ← mul_assoc, neg_I_mul_I, one_mul]
    · dsimp only
      have hp : ¬ (p + q + i.val) < p := by omega
      have hq : ¬ (p + q + i.val) < p + q := by omega
      rw [complexSplitProdFun_ge_add p q (v, w) ⟨p + q + i.val, by omega⟩ hp hq]
      exact congrArg w (Fin.ext (by simp))
  right_inv u := funext fun j ↦ by
    by_cases hp : (j : ℕ) < p
    · rw [complexSplitProdFun_lt_p p q _ j hp]
      dsimp only
      rw [dite_eq_left hp]
    · by_cases hq : (j : ℕ) < p + q
      · rw [complexSplitProdFun_lt_add p q _ j hp hq]
        dsimp only
        rw [dite_eq_right hp, ← mul_assoc, I_mul_neg_I, one_mul]
      · rw [complexSplitProdFun_ge_add p q _ j hp hq]
        exact congrArg u (Fin.ext (by simp; omega))
  map_add' x y := funext fun j ↦ by
    rcases x with ⟨v₁, w₁⟩
    rcases y with ⟨v₂, w₂⟩
    change complexSplitProdFun p q (v₁ + v₂, w₁ + w₂) j =
      complexSplitProdFun p q (v₁, w₁) j + complexSplitProdFun p q (v₂, w₂) j
    by_cases hp : (j : ℕ) < p
    · rw [complexSplitProdFun_lt_p p q _ j hp, complexSplitProdFun_lt_p p q _ j hp,
        complexSplitProdFun_lt_p p q _ j hp]
      rfl
    · by_cases hq : (j : ℕ) < p + q
      · rw [complexSplitProdFun_lt_add p q _ j hp hq, complexSplitProdFun_lt_add p q _ j hp hq,
          complexSplitProdFun_lt_add p q _ j hp hq]
        dsimp only
        rw [Pi.add_apply]
        ring
      · rw [complexSplitProdFun_ge_add p q _ j hp hq, complexSplitProdFun_ge_add p q _ j hp hq,
          complexSplitProdFun_ge_add p q _ j hp hq]
        rfl
  map_smul' c x := funext fun j ↦ by
    rcases x with ⟨v, w⟩
    change complexSplitProdFun p q (c • v, c • w) j = c * complexSplitProdFun p q (v, w) j
    by_cases hp : (j : ℕ) < p
    · rw [complexSplitProdFun_lt_p p q _ j hp, complexSplitProdFun_lt_p p q _ j hp]
      rfl
    · by_cases hq : (j : ℕ) < p + q
      · rw [complexSplitProdFun_lt_add p q _ j hp hq, complexSplitProdFun_lt_add p q _ j hp hq]
        dsimp only
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      · rw [complexSplitProdFun_ge_add p q _ j hp hq, complexSplitProdFun_ge_add p q _ j hp hq]
        rfl
  map_app' vw := by
    rcases vw with ⟨v, w⟩
    let m := 2 * ((p + q + 1) / 2) - (p + q)
    have hm : (p + q) + m = 2 * ((p + q + 1) / 2) + 0 := by omega
    have hsplit : (∑ j : Fin (2 * ((p + q + 1) / 2) + 0),
        complexSplitProdFun p q (v, w) j * complexSplitProdFun p q (v, w) j) =
        (∑ i : Fin (p + q), complexSplitProdFun p q (v, w) ⟨i.val, by omega⟩ *
          complexSplitProdFun p q (v, w) ⟨i.val, by omega⟩) +
        (∑ k : Fin m, complexSplitProdFun p q (v, w) ⟨(p + q) + k.val, by omega⟩ *
          complexSplitProdFun p q (v, w) ⟨(p + q) + k.val, by omega⟩) := by
      have hcast := (Fintype.sum_equiv (Fin.castOrderIso hm).toEquiv
        (fun x : Fin ((p + q) + m) ↦
          complexSplitProdFun p q (v, w) (Fin.castOrderIso hm x) *
          complexSplitProdFun p q (v, w) (Fin.castOrderIso hm x))
        (fun j : Fin (2 * ((p + q + 1) / 2) + 0) ↦
          complexSplitProdFun p q (v, w) j * complexSplitProdFun p q (v, w) j)
        (fun _ ↦ rfl)).symm
      rw [hcast, Fin.sum_univ_add]
      rfl
    have hpq : (∑ i : Fin (p + q), complexSplitProdFun p q (v, w) ⟨i.val, by omega⟩ *
        complexSplitProdFun p q (v, w) ⟨i.val, by omega⟩) = splitForm ℂ p q v := by
      rw [Fin.sum_univ_add, splitForm_apply, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (⟨(Fin.castAdd q k : Fin (p + q)).val, by omega⟩ :
            Fin (2 * ((p + q + 1) / 2) + 0)).val < p := k.isLt
        rw [complexSplitProdFun_lt_p p q (v, w) _ hk, splitWeight_castAdd, one_mul]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk1 : ¬ (⟨(Fin.natAdd p k : Fin (p + q)).val, by omega⟩ :
            Fin (2 * ((p + q + 1) / 2) + 0)).val < p := by simp
        have hk2 : (⟨(Fin.natAdd p k : Fin (p + q)).val, by omega⟩ :
            Fin (2 * ((p + q + 1) / 2) + 0)).val < p + q := by simp
        rw [complexSplitProdFun_lt_add p q (v, w) _ hk1 hk2, splitWeight_natAdd, neg_one_mul]
        calc (Complex.I * v (Fin.natAdd p k)) * (Complex.I * v (Fin.natAdd p k)) =
              (Complex.I * Complex.I) * (v (Fin.natAdd p k) * v (Fin.natAdd p k)) := by ring
          _ = -(v (Fin.natAdd p k) * v (Fin.natAdd p k)) := by
              rw [Complex.I_mul_I, neg_one_mul]
    have hrem : (∑ k : Fin m, complexSplitProdFun p q (v, w) ⟨(p + q) + k.val, by omega⟩ *
        complexSplitProdFun p q (v, w) ⟨(p + q) + k.val, by omega⟩) = splitForm ℂ m 0 w := by
      rw [splitForm_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : ¬ (p + q + k.val) < p := by omega
      have hk2 : ¬ (p + q + k.val) < p + q := by omega
      rw [complexSplitProdFun_ge_add p q (v, w) _ hk1 hk2, splitWeight_of_lt k.isLt, one_mul]
      exact congrArg (fun x ↦ x * x) (congrArg w (Fin.ext (by simp)))
    have hR : splitForm ℂ (2 * ((p + q + 1) / 2)) 0 (complexSplitProdFun p q (v, w)) =
        ∑ j : Fin (2 * ((p + q + 1) / 2) + 0),
          complexSplitProdFun p q (v, w) j * complexSplitProdFun p q (v, w) j := by
      rw [splitForm_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [splitWeight_of_lt j.isLt, one_mul]
    rw [hR, hsplit, hpq, hrem, QuadraticMap.prod_apply]

/-- Application formula for `complexSplitProdIsometryEquiv`. -/
@[simp]
theorem complexSplitProdIsometryEquiv_apply (p q : ℕ)
    (vw : (Fin (p + q) → ℂ) × (Fin (2 * ((p + q + 1) / 2) - (p + q)) → ℂ)) :
    complexSplitProdIsometryEquiv p q vw = complexSplitProdFun p q vw := rfl

/-- Quadratic-form isometry embedding `splitForm ℂ p q` into
`splitForm ℂ (2 * ((p + q + 1) / 2)) 0`. -/
def complexSplitIsometry (p q : ℕ) :
    splitForm ℂ p q →qᵢ splitForm ℂ (2 * ((p + q + 1) / 2)) 0 :=
  (complexSplitProdIsometryEquiv p q).toIsometry.comp
    (.inl (splitForm ℂ p q) (splitForm ℂ (2 * ((p + q + 1) / 2) - (p + q)) 0))

/-- Defining formula for `complexSplitIsometry`. -/
theorem complexSplitIsometry_def (p q : ℕ) :
    complexSplitIsometry p q =
      (complexSplitProdIsometryEquiv p q).toIsometry.comp
        (.inl (splitForm ℂ p q) (splitForm ℂ (2 * ((p + q + 1) / 2) - (p + q)) 0)) := rfl

private lemma complexSplitIsometry_posVec (p q : ℕ) (k : Fin p) :
    complexSplitIsometry p q (posVec ℂ p q k) =
      posVec ℂ (2 * ((p + q + 1) / 2)) 0 ⟨k.val, by omega⟩ := by
  rw [complexSplitIsometry_def, QuadraticMap.Isometry.comp_apply, QuadraticMap.Isometry.inl_apply]
  change complexSplitProdIsometryEquiv p q (posVec ℂ p q k, 0) = _
  rw [complexSplitProdIsometryEquiv_apply]
  ext j
  by_cases hp : (j : ℕ) < p
  · rw [complexSplitProdFun_lt_p p q (posVec ℂ p q k, 0) j hp]
    dsimp only
    rw [posVec_apply, posVec_apply, Pi.single_apply, Pi.single_apply]
    exact ite_fin_eq 1 (by simp [Fin.ext_iff])
  · by_cases hq : (j : ℕ) < p + q
    · rw [complexSplitProdFun_lt_add p q (posVec ℂ p q k, 0) j hp hq]
      dsimp only
      rw [posVec_apply, posVec_apply, Pi.single_apply, Pi.single_apply]
      have h1 : (⟨j.val, by omega⟩ : Fin (p + q)) ≠ Fin.castAdd q k :=
        Fin.ext_iff.not.mpr (by dsimp; omega)
      have h2 : j ≠ Fin.castAdd 0 ⟨k.val, by omega⟩ := Fin.ext_iff.not.mpr (by dsimp; omega)
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
    · rw [complexSplitProdFun_ge_add p q (posVec ℂ p q k, 0) j hp hq]
      dsimp only
      rw [Pi.zero_apply, posVec_apply, Pi.single_apply]
      have h2 : j ≠ Fin.castAdd 0 ⟨k.val, by omega⟩ := Fin.ext_iff.not.mpr (by dsimp; omega)
      rw [ite_eq_right h2]

private lemma complexSplitIsometry_negVec (p q : ℕ) (k : Fin q) :
    complexSplitIsometry p q (negVec ℂ p q k) =
      Complex.I • posVec ℂ (2 * ((p + q + 1) / 2)) 0 ⟨p + k.val, by omega⟩ := by
  rw [complexSplitIsometry_def, QuadraticMap.Isometry.comp_apply, QuadraticMap.Isometry.inl_apply]
  change complexSplitProdIsometryEquiv p q (negVec ℂ p q k, 0) = _
  rw [complexSplitProdIsometryEquiv_apply]
  ext j
  by_cases hp : (j : ℕ) < p
  · rw [complexSplitProdFun_lt_p p q (negVec ℂ p q k, 0) j hp]
    dsimp only
    rw [Pi.smul_apply, negVec_apply, posVec_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
    have h1 : (⟨j.val, by omega⟩ : Fin (p + q)) ≠ Fin.natAdd p k :=
      Fin.ext_iff.not.mpr (by dsimp; omega)
    have h2 : j ≠ Fin.castAdd 0 ⟨p + k.val, by omega⟩ := Fin.ext_iff.not.mpr (by dsimp; omega)
    rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  · by_cases hq : (j : ℕ) < p + q
    · rw [complexSplitProdFun_lt_add p q (negVec ℂ p q k, 0) j hp hq]
      dsimp only
      rw [Pi.smul_apply, negVec_apply, posVec_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
      have hiff : ((⟨j.val, by omega⟩ : Fin (p + q)) = Fin.natAdd p k) ↔
          (j = Fin.castAdd 0 ⟨p + k.val, by omega⟩) := by
        simp [Fin.ext_iff]
      rw [ite_fin_eq (1 : ℂ) hiff]
    · rw [complexSplitProdFun_ge_add p q (negVec ℂ p q k, 0) j hp hq]
      dsimp only
      rw [Pi.zero_apply, Pi.smul_apply, posVec_apply, Pi.single_apply, smul_eq_mul]
      have h2 : j ≠ Fin.castAdd 0 ⟨p + k.val, by omega⟩ := Fin.ext_iff.not.mpr (by dsimp; omega)
      rw [ite_eq_right h2, mul_zero]

/-- Canonical `ℂ`-algebra embedding `SplitClifford ℂ p q →ₐ[ℂ] ComplexClifford ((p + q + 1) / 2)`
sending `e_k ↦ e'_k` (`k < p`) and `ẽ_k ↦ i • e'_{p + k}` (`k < q`). -/
def complexSplitEmbed (p q : ℕ) :
    SplitClifford ℂ p q →ₐ[ℂ] ComplexClifford ((p + q + 1) / 2) :=
  CliffordAlgebra.map (complexSplitIsometry p q)

/-- Defining formula for `complexSplitEmbed`. -/
theorem complexSplitEmbed_def (p q : ℕ) :
    complexSplitEmbed p q = CliffordAlgebra.map (complexSplitIsometry p q) := rfl

/-- `complexSplitEmbed p q` sends `posGen ℂ p q k` to `complexGen _ ⟨k.val, _⟩`. -/
@[simp]
theorem complexSplitEmbed_posGen (p q : ℕ) (k : Fin p) :
    complexSplitEmbed p q (posGen ℂ p q k) =
      complexGen ((p + q + 1) / 2) ⟨k.val, by omega⟩ := by
  rw [complexSplitEmbed_def, posGen_def, complexGen_def, posGen_def,
    CliffordAlgebra.map_apply_ι, complexSplitIsometry_posVec]

/-- `complexSplitEmbed p q` sends `negGen ℂ p q k` to `Complex.I • complexGen _ ⟨p + k.val, _⟩`. -/
@[simp]
theorem complexSplitEmbed_negGen (p q : ℕ) (k : Fin q) :
    complexSplitEmbed p q (negGen ℂ p q k) =
      Complex.I • complexGen ((p + q + 1) / 2) ⟨p + k.val, by omega⟩ := by
  rw [complexSplitEmbed_def, negGen_def, complexGen_def, posGen_def,
    CliffordAlgebra.map_apply_ι, complexSplitIsometry_negVec, map_smul]

private def splitBilin (R : Type*) [CommRing R] (p q : ℕ) :
    LinearMap.BilinForm R (Fin (p + q) → R) :=
  LinearMap.mk₂ R (fun u v ↦ ∑ i : Fin (p + q), (-splitWeight R p q i) * (u i * v i))
    (fun u₁ u₂ v ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring)
    (fun u v₁ v₂ ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring)

private lemma splitBilin_toQuadraticMap (R : Type*) [CommRing R] (p q : ℕ) :
    (splitBilin R p q).toQuadraticMap = 0 - splitForm R p q := by
  ext v
  change (∑ i : Fin (p + q), (-splitWeight R p q i) * (v i * v i)) = 0 - splitForm R p q v
  rw [zero_sub, splitForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_mul]

private lemma splitBilin_basis_lt (R : Type*) [CommRing R] (p q : ℕ)
    {i j : Fin (p + q)} (hij : i < j) :
    splitBilin R p q (Pi.basisFun R (Fin (p + q)) i) (Pi.basisFun R (Fin (p + q)) j) = 0 := by
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  change (∑ k : Fin (p + q), (-splitWeight R p q k) *
    ((Pi.single i (1 : R) : Fin (p + q) → R) k *
      (Pi.single j (1 : R) : Fin (p + q) → R) k)) = 0
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    rw [Pi.single_eq_of_ne (ne_of_lt hij), mul_zero, mul_zero]
  · rw [Pi.single_eq_of_ne hki, zero_mul, mul_zero]

private lemma splitClifford_free (R : Type*) [CommRing R] (p q : ℕ) :
    Module.Free R (SplitClifford R p q) :=
  Module.Free.of_basis
    (CliffordAlgebra.charFreeBasis (splitForm R p q) (Pi.basisFun R (Fin (p + q)))
      (splitBilin_toQuadraticMap R p q))

private lemma splitClifford_faithfulSMul (R : Type*) [CommRing R] (p q : ℕ) :
    FaithfulSMul R (SplitClifford R p q) := by
  let b := CliffordAlgebra.charFreeBasis (splitForm R p q) (Pi.basisFun R (Fin (p + q)))
    (splitBilin_toQuadraticMap R p q)
  refine ⟨fun {r₁ r₂} h ↦ ?_⟩
  have hb := h (b ∅)
  rw [CliffordAlgebra.charFreeBasis_empty, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
    at hb
  exact CliffordAlgebra.algebraMap_injective_of_bilin (splitBilin_toQuadraticMap R p q) hb

/-- `complexSplitEmbed p q` is injective for all `p, q : ℕ`. -/
theorem complexSplitEmbed_injective (p q : ℕ) : Function.Injective (complexSplitEmbed p q) := by
  let m := 2 * ((p + q + 1) / 2) - (p + q)
  have hfree : Module.Free ℂ (SplitClifford ℂ p q) := splitClifford_free ℂ p q
  have hfaith : FaithfulSMul ℂ (SplitClifford ℂ m 0) := splitClifford_faithfulSMul ℂ m 0
  have hinl : Function.Injective
      (CliffordAlgebra.map (.inl (splitForm ℂ p q) (splitForm ℂ m 0))) :=
    CliffordAlgebra.map_inl_injective (splitForm ℂ p q) (splitForm ℂ m 0)
  have hcomp : ∀ x : SplitClifford ℂ p q,
      complexSplitEmbed p q x =
        CliffordAlgebra.equivOfIsometry (complexSplitProdIsometryEquiv p q)
          (CliffordAlgebra.map (.inl (splitForm ℂ p q) (splitForm ℂ m 0)) x) := by
    intro x
    rw [complexSplitEmbed_def, complexSplitIsometry_def, CliffordAlgebra.equivOfIsometry_apply]
    exact AlgHom.congr_fun
      (CliffordAlgebra.map_comp_map (complexSplitProdIsometryEquiv p q).toIsometry
        (.inl (splitForm ℂ p q) (splitForm ℂ m 0))).symm x
  intro x y hxy
  rw [hcomp x, hcomp y] at hxy
  exact hinl ((CliffordAlgebra.equivOfIsometry (complexSplitProdIsometryEquiv p q)).injective hxy)

/-- Coordinate inclusion `(Fin (p + q) → ℝ) →ₗ[ℝ] SplitClifford ℂ p q` underlying
`realToComplexSplit`. -/
def realToComplexVec (p q : ℕ) : (Fin (p + q) → ℝ) →ₗ[ℝ] SplitClifford ℂ p q where
  toFun v := CliffordAlgebra.ι (splitForm ℂ p q) (fun i ↦ (v i : ℂ))
  map_add' u v := by
    have hfun : (fun i ↦ ((u + v) i : ℂ)) = (fun i ↦ (u i : ℂ)) + (fun i ↦ (v i : ℂ)) :=
      funext fun i ↦ Complex.ofReal_add (u i) (v i)
    rw [hfun, map_add]
  map_smul' r v := by
    have hfun : (fun i ↦ ((r • v) i : ℂ)) = (r : ℂ) • (fun i ↦ (v i : ℂ)) :=
      funext fun i ↦ Complex.ofReal_mul r (v i)
    rw [RingHom.id_apply, hfun, map_smul]
    rfl

/-- Defining formula for `realToComplexVec`. -/
theorem realToComplexVec_def (p q : ℕ) (v : Fin (p + q) → ℝ) :
    realToComplexVec p q v = CliffordAlgebra.ι (splitForm ℂ p q) (fun i ↦ (v i : ℂ)) := rfl

/-- Canonical `ℝ`-algebra embedding `SplitClifford ℝ p q →ₐ[ℝ] SplitClifford ℂ p q`. -/
def realToComplexSplit (p q : ℕ) : SplitClifford ℝ p q →ₐ[ℝ] SplitClifford ℂ p q :=
  CliffordAlgebra.lift (splitForm ℝ p q)
    ⟨realToComplexVec p q, fun v ↦ by
      change CliffordAlgebra.ι (splitForm ℂ p q) (fun i ↦ (v i : ℂ)) *
          CliffordAlgebra.ι (splitForm ℂ p q) (fun i ↦ (v i : ℂ)) =
        algebraMap ℝ (SplitClifford ℂ p q) (splitForm ℝ p q v)
      rw [CliffordAlgebra.ι_sq_scalar]
      have hform : splitForm ℂ p q (fun i ↦ (v i : ℂ)) = ((splitForm ℝ p q v : ℝ) : ℂ) := by
        simp only [splitForm_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : (i : ℕ) < p
        · rw [splitWeight_of_lt hi, splitWeight_of_lt hi, Complex.ofReal_one]
        · have hle : p ≤ (i : ℕ) := not_lt.mp hi
          rw [splitWeight_of_le hle, splitWeight_of_le hle, Complex.ofReal_neg, Complex.ofReal_one]
      rw [hform]
      rfl⟩

/-- Defining formula for `realToComplexSplit`. -/
theorem realToComplexSplit_def (p q : ℕ) :
    realToComplexSplit p q =
      CliffordAlgebra.lift (splitForm ℝ p q)
        ⟨realToComplexVec p q, fun v ↦ by
          change CliffordAlgebra.ι (splitForm ℂ p q) (fun i ↦ (v i : ℂ)) *
              CliffordAlgebra.ι (splitForm ℂ p q) (fun i ↦ (v i : ℂ)) =
            algebraMap ℝ (SplitClifford ℂ p q) (splitForm ℝ p q v)
          rw [CliffordAlgebra.ι_sq_scalar]
          have hform : splitForm ℂ p q (fun i ↦ (v i : ℂ)) = ((splitForm ℝ p q v : ℝ) : ℂ) := by
            simp only [splitForm_apply, Complex.ofReal_sum, Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : (i : ℕ) < p
            · rw [splitWeight_of_lt hi, splitWeight_of_lt hi, Complex.ofReal_one]
            · have hle : p ≤ (i : ℕ) := not_lt.mp hi
              rw [splitWeight_of_le hle, splitWeight_of_le hle, Complex.ofReal_neg,
                Complex.ofReal_one]
          rw [hform]
          rfl⟩ := rfl

private lemma realToComplexSplit_ι_single (p q : ℕ) (i : Fin (p + q)) :
    realToComplexSplit p q (CliffordAlgebra.ι (splitForm ℝ p q) (Pi.single i (1 : ℝ))) =
      CliffordAlgebra.ι (splitForm ℂ p q) (Pi.single i (1 : ℂ)) := by
  rw [realToComplexSplit_def, CliffordAlgebra.lift_ι_apply, realToComplexVec_def]
  congr 1
  ext k
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

private lemma realToComplexSplit_ι_basisFun (p q : ℕ) (i : Fin (p + q)) :
    realToComplexSplit p q
        (CliffordAlgebra.ι (splitForm ℝ p q) (Pi.basisFun ℝ (Fin (p + q)) i)) =
      CliffordAlgebra.ι (splitForm ℂ p q) (Pi.basisFun ℂ (Fin (p + q)) i) := by
  rw [Pi.basisFun_apply, Pi.basisFun_apply, realToComplexSplit_ι_single]

/-- `realToComplexSplit p q` sends `posGen ℝ p q k` to `posGen ℂ p q k`. -/
@[simp]
theorem realToComplexSplit_posGen (p q : ℕ) (k : Fin p) :
    realToComplexSplit p q (posGen ℝ p q k) = posGen ℂ p q k := by
  rw [posGen_def, posVec_def, posGen_def, posVec_def, realToComplexSplit_ι_single]

/-- `realToComplexSplit p q` sends `negGen ℝ p q k` to `negGen ℂ p q k`. -/
@[simp]
theorem realToComplexSplit_negGen (p q : ℕ) (k : Fin q) :
    realToComplexSplit p q (negGen ℝ p q k) = negGen ℂ p q k := by
  rw [negGen_def, negVec_def, negGen_def, negVec_def, realToComplexSplit_ι_single]

/-- `realToComplexSplit p q` is injective for all `p, q : ℕ`. -/
theorem realToComplexSplit_injective (p q : ℕ) : Function.Injective (realToComplexSplit p q) := by
  let bR := CliffordAlgebra.charFreeBasis (splitForm ℝ p q) (Pi.basisFun ℝ (Fin (p + q)))
    (splitBilin_toQuadraticMap ℝ p q)
  let bC := CliffordAlgebra.charFreeBasis (splitForm ℂ p q) (Pi.basisFun ℂ (Fin (p + q)))
    (splitBilin_toQuadraticMap ℂ p q)
  have hmap : ∀ s : Finset (Fin (p + q)), realToComplexSplit p q (bR s) = bC s := by
    intro s
    rw [CliffordAlgebra.charFreeBasis_eq_prod_map_sort_of_lt_zero _ _ _
        (splitBilin_basis_lt ℝ p q),
      CliffordAlgebra.charFreeBasis_eq_prod_map_sort_of_lt_zero _ _ _
        (splitBilin_basis_lt ℂ p q),
      map_list_prod, List.map_map, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ ↦ realToComplexSplit_ι_basisFun p q i
  have hlin : LinearIndependent ℝ (fun s : Finset (Fin (p + q)) ↦ bC s) :=
    bC.linearIndependent.restrict_scalars (R := ℝ)
      (fun r₁ r₂ h ↦ Complex.ofReal_injective (by simpa [Complex.real_smul] using h))
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hcomb : (∑ s : Finset (Fin (p + q)), bR.repr x s • bR s) = x := bR.sum_repr x
  have h0 : ∑ s : Finset (Fin (p + q)), (bR.repr x s : ℝ) • bC s = 0 := by
    calc ∑ s : Finset (Fin (p + q)), (bR.repr x s : ℝ) • bC s =
          ∑ s : Finset (Fin (p + q)),
            (bR.repr x s : ℝ) • realToComplexSplit p q (bR s) := by simp_rw [hmap]
      _ = realToComplexSplit p q (∑ s : Finset (Fin (p + q)), bR.repr x s • bR s) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact (map_smul (realToComplexSplit p q) (bR.repr x s) (bR s)).symm
      _ = realToComplexSplit p q x := by rw [hcomb]
      _ = 0 := hx
  have hzero := (linearIndependent_iff'.mp hlin) Finset.univ (fun s ↦ bR.repr x s) h0
  rw [← hcomb]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [hzero s hs, zero_smul]

/-- Canonical `ℝ`-algebra embedding `SplitClifford ℝ p q →ₐ[ℝ] ComplexClifford ((p + q + 1) / 2)`
realizing any real Clifford algebra `Cl(p, q)` as a subalgebra of `ℂl(2 ⌈(p + q) / 2⌉)`. -/
def realSplitEmbed (p q : ℕ) :
    SplitClifford ℝ p q →ₐ[ℝ] ComplexClifford ((p + q + 1) / 2) :=
  ((complexSplitEmbed p q).restrictScalars ℝ).comp (realToComplexSplit p q)

/-- Defining formula for `realSplitEmbed`. -/
theorem realSplitEmbed_def (p q : ℕ) :
    realSplitEmbed p q =
      ((complexSplitEmbed p q).restrictScalars ℝ).comp (realToComplexSplit p q) := rfl

/-- `realSplitEmbed p q` sends `posGen ℝ p q k` to `complexGen _ ⟨k.val, _⟩`. -/
@[simp]
theorem realSplitEmbed_posGen (p q : ℕ) (k : Fin p) :
    realSplitEmbed p q (posGen ℝ p q k) =
      complexGen ((p + q + 1) / 2) ⟨k.val, by omega⟩ := by
  rw [realSplitEmbed_def, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    realToComplexSplit_posGen, complexSplitEmbed_posGen]

/-- `realSplitEmbed p q` sends `negGen ℝ p q k` to `Complex.I • complexGen _ ⟨p + k.val, _⟩`. -/
@[simp]
theorem realSplitEmbed_negGen (p q : ℕ) (k : Fin q) :
    realSplitEmbed p q (negGen ℝ p q k) =
      Complex.I • complexGen ((p + q + 1) / 2) ⟨p + k.val, by omega⟩ := by
  rw [realSplitEmbed_def, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    realToComplexSplit_negGen, complexSplitEmbed_negGen]

/-- `realSplitEmbed p q` is injective for all `p, q : ℕ`. -/
theorem realSplitEmbed_injective (p q : ℕ) : Function.Injective (realSplitEmbed p q) :=
  (complexSplitEmbed_injective p q).comp (realToComplexSplit_injective p q)

/-- Canonical `ℝ`-algebra embedding of `CliffordAlgebra (TauCeti.realCliffordForm p q)` into
`ComplexClifford ((p + q + 1) / 2)`. -/
def tauCetiRealCliffordEmbed (p q : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →ₐ[ℝ] ComplexClifford ((p + q + 1) / 2) :=
  (realSplitEmbed p q).comp
    (CliffordAlgebra.equivOfIsometry
      { toLinearEquiv := LinearEquiv.refl ℝ (Fin (p + q) → ℝ)
        map_app' := fun v ↦ by simp [splitForm_real_eq] }).toAlgHom

/-- Defining formula for `tauCetiRealCliffordEmbed`. -/
theorem tauCetiRealCliffordEmbed_def (p q : ℕ) :
    tauCetiRealCliffordEmbed p q =
      (realSplitEmbed p q).comp
        (CliffordAlgebra.equivOfIsometry
          { toLinearEquiv := LinearEquiv.refl ℝ (Fin (p + q) → ℝ)
            map_app' := fun v ↦ by simp [splitForm_real_eq] }).toAlgHom := rfl

/-- `tauCetiRealCliffordEmbed p q` is injective for all `p, q : ℕ`. -/
theorem tauCetiRealCliffordEmbed_injective (p q : ℕ) :
    Function.Injective (tauCetiRealCliffordEmbed p q) :=
  (realSplitEmbed_injective p q).comp (CliffordAlgebra.equivOfIsometry _).injective

end SubalgebraEmbeddings

end

end ComplexCase

end Papers.arxiv_2410_06103
