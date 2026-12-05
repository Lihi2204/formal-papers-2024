module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debrup Chakraborty, Sebati Ghosh,
   Cuauhtemoc Mancillas-Lopez, Palash Sarkar, "Fast Low Level Disk Encryption Using FPGAs",
   arXiv:2408.14113, https://arxiv.org/abs/2408.14113. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

/-!
# Preliminaries for FAST and AEZ (`arXiv:2408.14113`, Section 2)

Formalizes the binary string operations, parsing, finite field representation `GF(2^n)` via an
irreducible/primitive polynomial `ψ(α)` over `GF(2)`, doubling operation `α X(α) mod ψ(α)`, and
the concrete `n = 128` polynomial `ψ(α) = α¹²⁸ + α⁷ + α² + α + 1` used by both FAST and AEZ
in `main.tex` (Section 2, lines 194–236 and 396–400).

## Main definitions

* `Papers.arxiv_2408_14113.binN`: the `n`-bit binary representation `bin_n(i)` of `i` in
  `Cslib.BitString n` (lines 203, 224).
* `Papers.arxiv_2408_14113.parseN`: the three-part split `parse_n(Y) = (Y₁, Y₂, Y₃)` for
  `len(Y) ≥ 2n` (lines 204–206).
* `Papers.arxiv_2408_14113.bitStringEquivAdjoinRoot`: additive isomorphism identifying
  `Cslib.BitString n` (with bitwise XOR) with `AdjoinRoot ψ` for any monic polynomial `ψ` of
  degree `n` over `ZMod 2` (lines 227–231).
* `Papers.arxiv_2408_14113.fieldDouble`: the doubling map `X(α) ↦ α · X(α) mod ψ(α)` on
  `AdjoinRoot ψ` (lines 233–234, 397).
* `Papers.arxiv_2408_14113.fastFieldPoly128`: the concrete degree-128 polynomial
  `α¹²⁸ + α⁷ + α² + α + 1` over `ZMod 2` (lines 235, 398).

## Main results

* `Papers.arxiv_2408_14113.parseN_length_fst`, `parseN_length_snd`, `parseN_append`:
  exact length and concatenation specification of `parse_n`.
* `Papers.arxiv_2408_14113.bitStringEquivAdjoinRoot_zero`,
  `bitStringEquivAdjoinRoot_binN_one`, `card_adjoinRoot_zmod_two`,
  `adjoinRootEquivGaloisField`: identification of `AdjoinRoot ψ` with `GF(2^n)`.
* `Papers.arxiv_2408_14113.irreducible_fastFieldPoly128`,
  `isField_adjoinRoot_fastFieldPoly128`: unconditional proof under standard Lean axioms that
  `α¹²⁸ + α⁷ + α² + α + 1` is irreducible over `GF(2)` and defines the finite field `GF(2¹²⁸)`.
-/

public section

namespace Papers.arxiv_2408_14113

open Polynomial

/-! ### Binary string notation and parsing (Section 2, lines 198–207) -/

/-- The `n`-bit binary representation `bin_n(i)` of a natural number `i` as a `Cslib.BitString n`,
with coordinate `k : Fin n` storing bit `k` of `i` (`i.testBit k`). Under standard big-endian
display, `binN n 0 = 0^n` and `binN n 1 = 0^{n-1}1` (`main.tex` lines 203, 230–231). -/
def binN (n i : ℕ) : Cslib.BitString n :=
  fun k => i.testBit k.val

/-- Coordinate evaluation of `binN`. -/
theorem binN_apply (n i : ℕ) (k : Fin n) : binN n i k = i.testBit k.val := by
  unfold binN
  rfl

/-- For `i < 2 ^ n`, `binN n i` coincides with `(Cslib.BitString.equivFin n).symm ⟨i, hi⟩`. -/
theorem binN_eq_equivFin_symm {n i : ℕ} (hi : i < 2 ^ n) :
    binN n i = (Cslib.BitString.equivFin n).symm ⟨i, hi⟩ := by
  funext k
  rw [binN_apply, Cslib.BitString.equivFin_symm_apply]

/-- `binN n 0` is the all-zero `n`-bit string `0^n`. -/
@[simp]
theorem binN_zero (n : ℕ) : binN n 0 = 0 := by
  funext k
  rw [binN_apply]
  change Nat.testBit 0 k.val = false
  simp

/-- For `0 < n`, `binN n 1` has a single `true` bit at index `0` (`0^{n-1}1`). -/
theorem binN_one_apply (n : ℕ) (k : Fin n) : binN n 1 k = decide (k.val = 0) := by
  rw [binN_apply]
  cases hk : k.val with
  | zero => simp
  | succ m =>
    have : (1 : ℕ).testBit (m + 1) = false := by
      rw [Nat.testBit_succ]
      simp
    simp [this]

/-- `binN n` is injective on `{0, …, 2^n - 1}`. -/
theorem binN_injective_on {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : binN n i = binN n j) : i = j := by
  rw [binN_eq_equivFin_symm hi, binN_eq_equivFin_symm hj] at h
  exact congrArg Fin.val ((Cslib.BitString.equivFin n).symm.injective h)

/-- `binN n` maps bitwise XOR of natural numbers to XOR (`+`) in `Cslib.BitString n`. -/
theorem binN_xor (n i j : ℕ) : binN n (i ^^^ j) = binN n i + binN n j := by
  funext k
  rw [binN_apply]
  change (i ^^^ j).testBit k.val = xor (binN n i k) (binN n j k)
  rw [binN_apply, binN_apply]
  exact Nat.testBit_xor i j k.val

/-- The parsing operator `parse_n(Y)` (`main.tex` lines 204–206), splitting a binary string `Y`
into its first `n` bits, its next `n` bits, and the remaining suffix. -/
def parseN (n : ℕ) (Y : List Bool) : List Bool × List Bool × List Bool :=
  (Y.take n, (Y.drop n).take n, Y.drop (2 * n))

/-- The first component of `parseN n Y` has length `n` whenever `2 * n ≤ Y.length`. -/
theorem parseN_length_fst {n : ℕ} {Y : List Bool} (h : 2 * n ≤ Y.length) :
    (parseN n Y).1.length = n := by
  simp only [parseN, List.length_take]
  omega

/-- The second component of `parseN n Y` has length `n` whenever `2 * n ≤ Y.length`. -/
theorem parseN_length_snd {n : ℕ} {Y : List Bool} (h : 2 * n ≤ Y.length) :
    (parseN n Y).2.1.length = n := by
  simp only [parseN, List.length_take, List.length_drop]
  omega

/-- Concatenating the three components of `parseN n Y` recovers `Y` identically. -/
theorem parseN_append (n : ℕ) (Y : List Bool) :
    (parseN n Y).1 ++ (parseN n Y).2.1 ++ (parseN n Y).2.2 = Y := by
  simp only [parseN, List.append_assoc]
  have h2 : 2 * n = n + n := by omega
  rw [h2, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- `parseN n` inverts three-way concatenation when the first two chunks have length `n`. -/
theorem parseN_concat {n : ℕ} {Y₁ Y₂ Y₃ : List Bool}
    (h₁ : Y₁.length = n) (h₂ : Y₂.length = n) :
    parseN n (Y₁ ++ Y₂ ++ Y₃) = (Y₁, Y₂, Y₃) := by
  have hlen12 : (Y₁ ++ Y₂).length = 2 * n := by simp [h₁, h₂]; omega
  unfold parseN
  apply Prod.ext
  · simp only [List.append_assoc, List.take_left' h₁]
  · apply Prod.ext
    · simp only [List.append_assoc, List.drop_left' h₁, List.take_left' h₂]
    · simp only [List.drop_left' hlen12]

/-! ### Finite field `GF(2^n)` representation and doubling (Section 2.1, lines 226–235) -/

/-- The additive isomorphism between `Bool` (with XOR as `+`) and `ZMod 2`. -/
def boolAddEquivZModTwo : Bool ≃+ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by
    fin_cases z
    · rfl
    · rfl
  map_add' a b := by cases a <;> cases b <;> rfl

/-- Explicit additive equivalence between `n`-bit strings `Cslib.BitString n` (under XOR `+`)
and `AdjoinRoot ψ` for any monic polynomial `ψ : (ZMod 2)[X]` of degree `n`
(`main.tex` lines 227–231). -/
noncomputable def bitStringEquivAdjoinRoot {n : ℕ} {ψ : (ZMod 2)[X]}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) :
    Cslib.BitString n ≃+ AdjoinRoot ψ :=
  let eCoord : Cslib.BitString n ≃+ (Fin n → ZMod 2) :=
    AddEquiv.piCongrRight (fun _ => boolAddEquivZModTwo)
  let eCast : (Fin n → ZMod 2) ≃+ (Fin ψ.natDegree → ZMod 2) :=
    { toFun := fun f i => f (Fin.cast hdeg i)
      invFun := fun g j => g (Fin.cast hdeg.symm j)
      left_inv := fun f => by funext j; simp
      right_inv := fun g => by funext i; simp
      map_add' := fun _ _ => rfl }
  let eFinsupp : (Fin ψ.natDegree → ZMod 2) ≃+ (Fin ψ.natDegree →₀ ZMod 2) :=
    Finsupp.addEquivFunOnFinite.symm
  let eBasis : (Fin ψ.natDegree →₀ ZMod 2) ≃+ AdjoinRoot ψ :=
    (AdjoinRoot.powerBasisAux' hψ).repr.symm.toAddEquiv
  ((eCoord.trans eCast).trans eFinsupp).trans eBasis

/-- Explicit polynomial-representative formula for `bitStringEquivAdjoinRoot`. -/
theorem bitStringEquivAdjoinRoot_apply {n : ℕ} {ψ : (ZMod 2)[X]}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) (x : Cslib.BitString n) :
    bitStringEquivAdjoinRoot hψ hdeg x =
      AdjoinRoot.mk ψ
        (∑ i : Fin ψ.natDegree,
          Polynomial.monomial i.val (if x (Fin.cast hdeg i) then (1 : ZMod 2) else 0)) := by
  change (AdjoinRoot.powerBasisAux' hψ).repr.symm _ = _
  rw [AdjoinRoot.powerBasisAux'_repr_symm_apply hψ]
  rfl

/-- `bitStringEquivAdjoinRoot` maps `0^n` (`binN n 0`) to `0` (`main.tex` line 230). -/
@[simp]
theorem bitStringEquivAdjoinRoot_zero {n : ℕ} {ψ : (ZMod 2)[X]}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) :
    bitStringEquivAdjoinRoot hψ hdeg 0 = 0 :=
  map_zero _

/-- `bitStringEquivAdjoinRoot` maps `0^{n-1}1` (`binN n 1`) to the multiplicative identity `1`
whenever `0 < n` (`main.tex` line 231). -/
theorem bitStringEquivAdjoinRoot_binN_one {n : ℕ} {ψ : (ZMod 2)[X]}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) (hn : 0 < n) :
    bitStringEquivAdjoinRoot hψ hdeg (binN n 1) = 1 := by
  rw [bitStringEquivAdjoinRoot_apply]
  have hpos : 0 < ψ.natDegree := hdeg ▸ hn
  let i0 : Fin ψ.natDegree := ⟨0, hpos⟩
  have hsum :
      (∑ i : Fin ψ.natDegree,
        Polynomial.monomial i.val
          (if binN n 1 (Fin.cast hdeg i) then (1 : ZMod 2) else 0)) = 1 := by
    rw [Finset.sum_eq_single i0]
    · rw [binN_one_apply]
      simp [i0]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [binN_one_apply]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  rw [hsum, map_one]

/-- Every element of `AdjoinRoot ψ` over `ZMod 2` is self-inverse under addition (`x + x = 0`). -/
@[simp]
theorem add_self_adjoinRoot_zmod_two (ψ : (ZMod 2)[X]) (x : AdjoinRoot ψ) : x + x = 0 := by
  have htwo : (2 : AdjoinRoot ψ) = 0 := by
    have h0 : (2 : ZMod 2) = 0 := by decide
    simpa [map_ofNat] using congrArg (AdjoinRoot.of ψ) h0
  calc x + x = (2 : AdjoinRoot ψ) * x := by ring
    _ = 0 := by rw [htwo, zero_mul]

/-- `AdjoinRoot ψ` over `ZMod 2` has characteristic `2` whenever `ψ` is monic of positive
degree. -/
theorem charP_adjoinRoot_zmod_two {ψ : (ZMod 2)[X]} (hψ : ψ.Monic) (hdeg : 0 < ψ.natDegree) :
    CharP (AdjoinRoot ψ) 2 := by
  have hnt : Nontrivial (AdjoinRoot ψ) :=
    (AdjoinRoot.nontrivial_iff_of_monic hψ).2 (by
      rw [Polynomial.degree_eq_natDegree hψ.ne_zero]
      exact_mod_cast hdeg)
  have hinj : Function.Injective (algebraMap (ZMod 2) (AdjoinRoot ψ)) :=
    (algebraMap (ZMod 2) (AdjoinRoot ψ)).injective
  exact (RingHom.charP_iff_charP (algebraMap (ZMod 2) (AdjoinRoot ψ)) 2).mp (ZMod.charP 2)

/-- `AdjoinRoot ψ` has cardinality `2 ^ n` for any monic polynomial `ψ : (ZMod 2)[X]` of degree
`n`. -/
theorem card_adjoinRoot_zmod_two {n : ℕ} {ψ : (ZMod 2)[X]}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) :
    Nat.card (AdjoinRoot ψ) = 2 ^ n := by
  rw [← Nat.card_congr (bitStringEquivAdjoinRoot hψ hdeg).toEquiv, Nat.card_eq_fintype_card,
    Cslib.BitString.card]

/-- When `ψ : (ZMod 2)[X]` is monic and irreducible of degree `n`, `AdjoinRoot ψ` is
`ZMod 2`-algebra isomorphic to `GaloisField 2 n` (`GF(2^n)`). -/
noncomputable def adjoinRootEquivGaloisField {n : ℕ} {ψ : (ZMod 2)[X]}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) [Fact (Irreducible ψ)] :
    AdjoinRoot ψ ≃ₐ[ZMod 2] GaloisField 2 n :=
  GaloisField.algEquivGaloisField 2 n (card_adjoinRoot_zmod_two hψ hdeg)

/-- The field doubling map `X(α) ↦ α · X(α) mod ψ(α)` on `AdjoinRoot ψ`
(`main.tex` lines 233–234, 397). -/
noncomputable def fieldDouble (ψ : (ZMod 2)[X]) (x : AdjoinRoot ψ) : AdjoinRoot ψ :=
  AdjoinRoot.root ψ * x

/-- Doubling is additive (`2 · (x ⊕ y) = 2 · x ⊕ 2 · y`). -/
theorem fieldDouble_add (ψ : (ZMod 2)[X]) (x y : AdjoinRoot ψ) :
    fieldDouble ψ (x + y) = fieldDouble ψ x + fieldDouble ψ y :=
  mul_add _ _ _

/-- Doubling zero gives zero. -/
@[simp]
theorem fieldDouble_zero (ψ : (ZMod 2)[X]) : fieldDouble ψ 0 = 0 :=
  mul_zero _

/-- Iterating doubling `k` times multiplies by `α ^ k`. -/
theorem fieldDouble_iterate (ψ : (ZMod 2)[X]) (k : ℕ) (x : AdjoinRoot ψ) :
    (fieldDouble ψ)^[k] x = AdjoinRoot.root ψ ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, fieldDouble]
    ring

/-! ### Concrete `n = 128` polynomial `ψ(α) = α¹²⁸ + α⁷ + α² + α + 1` (lines 235, 398) -/

/-- The concrete degree-128 polynomial `ψ(α) = α¹²⁸ + α⁷ + α² + α + 1` over `GF(2)` used for
`n = 128` (AES block size) in both FAST and AEZ (`main.tex` lines 235, 398). -/
noncomputable def fastFieldPoly128 : (ZMod 2)[X] :=
  X ^ 128 + X ^ 7 + X ^ 2 + X + 1

private theorem natDegree_fastFieldPoly128_tail_lt :
    (X ^ 7 + X ^ 2 + X + (1 : (ZMod 2)[X])).natDegree < 128 := by
  have h1 : (X ^ 7 + X ^ 2 + X + (1 : (ZMod 2)[X])).natDegree ≤
      max (X ^ 7 + X ^ 2 + X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
    natDegree_add_le _ _
  have h2 : (X ^ 7 + X ^ 2 + X : (ZMod 2)[X]).natDegree ≤
      max (X ^ 7 + X ^ 2 : (ZMod 2)[X]).natDegree (X : (ZMod 2)[X]).natDegree :=
    natDegree_add_le _ _
  have h3 : (X ^ 7 + X ^ 2 : (ZMod 2)[X]).natDegree ≤
      max (X ^ 7 : (ZMod 2)[X]).natDegree (X ^ 2 : (ZMod 2)[X]).natDegree :=
    natDegree_add_le _ _
  simp only [natDegree_one, natDegree_X, natDegree_X_pow] at h1 h2 h3
  omega

/-- `fastFieldPoly128` has degree `128`. -/
theorem fastFieldPoly128_natDegree : fastFieldPoly128.natDegree = 128 := by
  have htail : (X ^ 7 + X ^ 2 + X + (1 : (ZMod 2)[X])).natDegree <
      (X ^ 128 : (ZMod 2)[X]).natDegree := by
    simpa [natDegree_X_pow] using natDegree_fastFieldPoly128_tail_lt
  have hrew : fastFieldPoly128 =
      X ^ 128 + (X ^ 7 + X ^ 2 + X + (1 : (ZMod 2)[X])) := by
    simp only [fastFieldPoly128]
    ring
  rw [hrew, natDegree_add_eq_left_of_natDegree_lt htail, natDegree_X_pow]

/-- `fastFieldPoly128` is monic. -/
theorem fastFieldPoly128_monic : fastFieldPoly128.Monic := by
  have htail : (X ^ 7 + X ^ 2 + X + (1 : (ZMod 2)[X])).degree <
      (X ^ 128 : (ZMod 2)[X]).degree :=
    degree_lt_degree (by simpa [natDegree_X_pow] using natDegree_fastFieldPoly128_tail_lt)
  have hrew : fastFieldPoly128 =
      X ^ 128 + (X ^ 7 + X ^ 2 + X + (1 : (ZMod 2)[X])) := by
    simp only [fastFieldPoly128]
    ring
  rw [hrew]
  exact (monic_X_pow 128).add_of_left htail

/-! #### Kernel-verified irreducibility of `fastFieldPoly128` via Kronecker substitution -/

private noncomputable abbrev α128 : AdjoinRoot fastFieldPoly128 :=
  AdjoinRoot.root fastFieldPoly128

private theorem α128_pow_128 :
    α128 ^ 128 = α128 ^ 7 + α128 ^ 2 + α128 + 1 := by
  have h0 : AdjoinRoot.mk fastFieldPoly128 fastFieldPoly128 = 0 := AdjoinRoot.mk_self
  have h1 : α128 ^ 128 + α128 ^ 7 + α128 ^ 2 + α128 + 1 = 0 := by
    have hmk : AdjoinRoot.mk fastFieldPoly128 (X ^ 128 + X ^ 7 + X ^ 2 + X + 1) = 0 := h0
    simpa only [α128, map_add, map_pow, map_one, AdjoinRoot.mk_X] using hmk
  have h2 := add_self_adjoinRoot_zmod_two fastFieldPoly128 (α128 ^ 7 + α128 ^ 2 + α128 + 1)
  calc α128 ^ 128
      = (α128 ^ 128 + α128 ^ 7 + α128 ^ 2 + α128 + 1) +
          (α128 ^ 7 + α128 ^ 2 + α128 + 1) := by
        have : α128 ^ 128 + α128 ^ 7 + α128 ^ 2 + α128 + 1 +
            (α128 ^ 7 + α128 ^ 2 + α128 + 1) =
            α128 ^ 128 + ((α128 ^ 7 + α128 ^ 2 + α128 + 1) +
              (α128 ^ 7 + α128 ^ 2 + α128 + 1)) := by ring
        rw [this, h2, add_zero]
    _ = α128 ^ 7 + α128 ^ 2 + α128 + 1 := by rw [h1, zero_add]

private theorem add_sq_adjoinRoot_128 (u v : AdjoinRoot fastFieldPoly128) :
    (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
  have h2 : (2 : AdjoinRoot fastFieldPoly128) * u * v = 0 := by
    have := add_self_adjoinRoot_zmod_two fastFieldPoly128 (u * v)
    calc (2 : AdjoinRoot fastFieldPoly128) * u * v = u * v + u * v := by ring
      _ = 0 := this
  calc (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * u * v := by ring
    _ = u ^ 2 + v ^ 2 := by rw [h2, add_zero]

private noncomputable def evalα : ℕ[X] →+* AdjoinRoot fastFieldPoly128 :=
  Polynomial.eval₂RingHom (Nat.castRingHom (AdjoinRoot fastFieldPoly128)) α128

private theorem evalα_C (n : ℕ) : evalα (C n) = (n : AdjoinRoot fastFieldPoly128) := by
  simp [evalα]

private theorem evalα_X : evalα X = α128 := by
  simp [evalα]

private theorem two_eq_zero_adjoinRoot_128 : (2 : AdjoinRoot fastFieldPoly128) = 0 := by
  have h := add_self_adjoinRoot_zmod_two fastFieldPoly128 1
  simpa [one_add_one_eq_two] using h

private noncomputable def psiNat128 : ℕ[X] :=
  X ^ 128 + X ^ 7 + X ^ 2 + X + 1

private theorem evalα_psiNat128 : evalα psiNat128 = 0 := by
  simp only [psiNat128, map_add, map_pow, map_one, evalα_X]
  rw [α128_pow_128]
  have h := add_self_adjoinRoot_zmod_two fastFieldPoly128 (α128 ^ 7 + α128 ^ 2 + α128 + 1)
  calc α128 ^ 7 + α128 ^ 2 + α128 + 1 + α128 ^ 7 + α128 ^ 2 + α128 + 1
      = (α128 ^ 7 + α128 ^ 2 + α128 + 1) + (α128 ^ 7 + α128 ^ 2 + α128 + 1) := by ring
    _ = 0 := h

private theorem eval_eq_zero_iff_nat {B : ℕ} (hB : 0 < B) {p : ℕ[X]}
    (h : p.eval B = 0) : p = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hne
  have hle : p.coeff i * B ^ i ≤ p.eval B := by
    rw [eval_eq_sum, Polynomial.sum]
    refine Finset.single_le_sum (f := fun j => p.coeff j * B ^ j) (fun _ _ => Nat.zero_le _) ?_
    exact mem_support_iff.mpr hne
  have hpos : 0 < p.coeff i * B ^ i := Nat.mul_pos (Nat.pos_of_ne_zero hne) (pow_pos hB i)
  omega

/-- Kronecker substitution injectivity: two polynomials in `ℕ[X]` whose coefficients are all
strictly less than `B > 1` are equal whenever they evaluate to the same natural number at `B`. -/
private theorem poly_eq_of_eval_eq {B : ℕ} (hB : 1 < B) {p q : ℕ[X]}
    (hp : ∀ i, p.coeff i < B) (hq : ∀ i, q.coeff i < B)
    (heval : p.eval B = q.eval B) : p = q := by
  induction hval : p.eval B using Nat.strong_induction_on generalizing p q with
  | ind v ih =>
    have hp_decomp := Polynomial.X_mul_divX_add p
    have hq_decomp := Polynomial.X_mul_divX_add q
    have hp_ev : p.eval B = B * p.divX.eval B + p.coeff 0 := by
      have := congrArg (Polynomial.eval B) hp_decomp
      simpa only [eval_add, eval_mul, eval_X, eval_C] using this.symm
    have hq_ev : q.eval B = B * q.divX.eval B + q.coeff 0 := by
      have := congrArg (Polynomial.eval B) hq_decomp
      simpa only [eval_add, eval_mul, eval_X, eval_C] using this.symm
    have hc0 : p.coeff 0 = q.coeff 0 := by
      have hmod := congrArg (· % B) heval
      rw [hp_ev, hq_ev, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] at hmod
      exact hmod
    have hdiv_ev : p.divX.eval B = q.divX.eval B := by
      have hdiv := congrArg (· / B) heval
      rw [hp_ev, hq_ev, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (hp 0), Nat.div_eq_of_lt (hq 0), add_zero, add_zero] at hdiv
      exact hdiv
    have hdiv_eq : p.divX = q.divX := by
      by_cases hz : p.divX.eval B = 0
      · have hp0 : p.divX = 0 := eval_eq_zero_iff_nat (by omega) hz
        have hq0 : q.divX = 0 := eval_eq_zero_iff_nat (by omega) (hdiv_ev.symm.trans hz)
        exact hp0.trans hq0.symm
      · have hlt : p.divX.eval B < v := by
          have h1 : p.divX.eval B < B * p.divX.eval B :=
            (lt_mul_iff_one_lt_left (Nat.pos_of_ne_zero hz)).mpr hB
          omega
        exact ih (p.divX.eval B) hlt
          (fun i => by simpa [Polynomial.coeff_divX] using hp (i + 1))
          (fun i => by simpa [Polynomial.coeff_divX] using hq (i + 1))
          hdiv_ev rfl
    rw [← hp_decomp, ← hq_decomp, hc0, hdiv_eq]

private noncomputable def polyBase (B : ℕ) : ℕ → ℕ → ℕ[X]
  | 0, w => C w
  | d + 1, w =>
    let S := B ^ (2 ^ d)
    polyBase B d (w % S) + X ^ (2 ^ d) * polyBase B d (w / S)

private theorem eval_polyBase (B d w : ℕ) : (polyBase B d w).eval B = w := by
  induction d generalizing w with
  | zero => simp [polyBase]
  | succ d ih =>
    simp only [polyBase, eval_add, eval_mul, eval_pow, eval_X, ih]
    exact Nat.mod_add_div w (B ^ (2 ^ d))

private def digitsLt (B bound : ℕ) : ℕ → ℕ → Bool
  | 0, w => Nat.blt w bound
  | d + 1, w =>
    let S := B ^ (2 ^ d)
    digitsLt B bound d (w % S) && digitsLt B bound d (w / S)

private theorem coeff_polyBase_of_digitsLt {B bound : ℕ} (hbound : 0 < bound) (d w : ℕ)
    (h : digitsLt B bound d w = true) :
    (∀ i, (polyBase B d w).coeff i < bound) ∧
      (∀ i, 2 ^ d ≤ i → (polyBase B d w).coeff i = 0) := by
  induction d generalizing w with
  | zero =>
    simp only [digitsLt, Nat.blt_eq] at h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simpa [polyBase] using h
      | succ _ => simpa [polyBase] using hbound
    · simp only [polyBase, coeff_C]
      have : i ≠ 0 := by omega
      simp [this]
  | succ d ih =>
    simp only [digitsLt, Bool.and_eq_true] at h
    have ⟨hLlt, hL0⟩ := ih (w % B ^ (2 ^ d)) h.1
    have ⟨hRlt, hR0⟩ := ih (w / B ^ (2 ^ d)) h.2
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · simp only [polyBase, coeff_add, coeff_X_pow_mul']
      by_cases hlt : i < 2 ^ d
      · have hnot : ¬ (2 ^ d ≤ i) := by omega
        simp only [hnot, ↓reduceIte, add_zero]
        exact hLlt i
      · have hge : 2 ^ d ≤ i := by omega
        simp only [hge, ↓reduceIte, hL0 i hge, zero_add]
        exact hRlt (i - 2 ^ d)
    · simp only [polyBase, coeff_add, coeff_X_pow_mul']
      have hge1 : 2 ^ d ≤ i := by rw [pow_succ'] at hi; omega
      have hge2 : 2 ^ d ≤ i - 2 ^ d := by rw [pow_succ'] at hi; omega
      simp only [hge1, ↓reduceIte, hL0 i hge1, hR0 (i - 2 ^ d) hge2, add_zero]

private noncomputable def binPolyD : ℕ → ℕ → ℕ[X]
  | 0, n => C (n % 2)
  | d + 1, n =>
    let half := 2 ^ d
    binPolyD d (n % 2 ^ half) + X ^ half * binPolyD d (n / 2 ^ half)

private noncomputable def binPolySqD : ℕ → ℕ → ℕ[X]
  | 0, n => C (n % 2)
  | d + 1, n =>
    let half := 2 ^ d
    binPolySqD d (n % 2 ^ half) + X ^ (2 ^ (d + 1)) * binPolySqD d (n / 2 ^ half)

private def liftBase (B : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n % 2
  | d + 1, n =>
    let half := 2 ^ d
    liftBase B d (n % 2 ^ half) + B ^ half * liftBase B d (n / 2 ^ half)

private theorem eval_binPolyD (B d n : ℕ) : (binPolyD d n).eval B = liftBase B d n := by
  induction d generalizing n with
  | zero => simp [binPolyD, liftBase]
  | succ d ih =>
    simp only [binPolyD, liftBase, eval_add, eval_mul, eval_pow, eval_X, ih]

private theorem eval_binPolySqD (B d n : ℕ) : (binPolySqD d n).eval B = liftBase (B ^ 2) d n := by
  induction d generalizing n with
  | zero => simp [binPolySqD, liftBase]
  | succ d ih =>
    simp only [binPolySqD, liftBase, eval_add, eval_mul, eval_pow, eval_X, ih]
    have hpow : (B ^ 2) ^ (2 ^ d) = B ^ (2 ^ (d + 1)) := by
      rw [← pow_mul, pow_succ']
    rw [hpow]

private theorem evalα_binPolySqD (d n : ℕ) :
    evalα (binPolySqD d n) = (evalα (binPolyD d n)) ^ 2 := by
  induction d generalizing n with
  | zero =>
    simp only [binPolySqD, binPolyD, evalα_C]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ d ih =>
    simp only [binPolySqD, binPolyD, map_add, map_mul, map_pow, evalα_X, ih,
      add_sq_adjoinRoot_128, mul_pow]
    have hpow : (α128 ^ (2 ^ d)) ^ 2 = α128 ^ (2 ^ (d + 1)) := by
      rw [← pow_mul, pow_succ]
    rw [hpow]

private theorem coeff_binPolyD (d n : ℕ) :
    (∀ i, (binPolyD d n).coeff i ≤ 1) ∧
      (∀ i, 2 ^ d ≤ i → (binPolyD d n).coeff i = 0) := by
  induction d generalizing n with
  | zero =>
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simp [binPolyD]; omega
      | succ _ => simp [binPolyD]
    · simp only [binPolyD, coeff_C]
      have : i ≠ 0 := by omega
      simp [this]
  | succ d ih =>
    have ⟨hLle, hL0⟩ := ih (n % 2 ^ (2 ^ d))
    have ⟨hRle, hR0⟩ := ih (n / 2 ^ (2 ^ d))
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · simp only [binPolyD, coeff_add, coeff_X_pow_mul']
      by_cases hlt : i < 2 ^ d
      · have hnot : ¬ (2 ^ d ≤ i) := by omega
        simp only [hnot, ↓reduceIte, add_zero]
        exact hLle i
      · have hge : 2 ^ d ≤ i := by omega
        simp only [hge, ↓reduceIte, hL0 i hge, zero_add]
        exact hRle (i - 2 ^ d)
    · simp only [binPolyD, coeff_add, coeff_X_pow_mul']
      have hge1 : 2 ^ d ≤ i := by rw [pow_succ'] at hi; omega
      have hge2 : 2 ^ d ≤ i - 2 ^ d := by rw [pow_succ'] at hi; omega
      simp only [hge1, ↓reduceIte, hL0 i hge1, hR0 (i - 2 ^ d) hge2, add_zero]

private theorem coeff_binPolySqD (d n : ℕ) :
    (∀ i, (binPolySqD d n).coeff i ≤ 1) ∧
      (∀ i, 2 ^ (d + 1) ≤ i → (binPolySqD d n).coeff i = 0) := by
  induction d generalizing n with
  | zero =>
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simp [binPolySqD]; omega
      | succ _ => simp [binPolySqD]
    · simp only [binPolySqD, coeff_C]
      have : i ≠ 0 := by omega
      simp [this]
  | succ d ih =>
    have ⟨hLle, hL0⟩ := ih (n % 2 ^ (2 ^ d))
    have ⟨hRle, hR0⟩ := ih (n / 2 ^ (2 ^ d))
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · simp only [binPolySqD, coeff_add, coeff_X_pow_mul']
      by_cases hlt : i < 2 ^ (d + 1)
      · have hnot : ¬ (2 ^ (d + 1) ≤ i) := by omega
        simp only [hnot, ↓reduceIte, add_zero]
        exact hLle i
      · have hge : 2 ^ (d + 1) ≤ i := by omega
        simp only [hge, ↓reduceIte, hL0 i hge, zero_add]
        exact hRle (i - 2 ^ (d + 1))
    · simp only [binPolySqD, coeff_add, coeff_X_pow_mul']
      have hge1 : 2 ^ (d + 1) ≤ i := by rw [pow_succ'] at hi; omega
      have hge2 : 2 ^ (d + 1) ≤ i - 2 ^ (d + 1) := by rw [pow_succ'] at hi; omega
      simp only [hge1, ↓reduceIte, hL0 i hge1, hR0 (i - 2 ^ (d + 1)) hge2, add_zero]

private theorem coeff_mul_psiNat128_le {p : ℕ[X]} (hp : ∀ i, p.coeff i ≤ 1) (i : ℕ) :
    (p * psiNat128).coeff i ≤ 5 := by
  have hexp : p * psiNat128 =
      p * X ^ 128 + p * X ^ 7 + p * X ^ 2 + p * X ^ 1 + p := by
    simp only [psiNat128, pow_one]
    ring
  rw [hexp]
  have hterm : ∀ k : ℕ, (p * X ^ k).coeff i ≤ 1 := fun k => by
    rw [coeff_mul_X_pow']
    split_ifs
    · exact hp _
    · omega
  simp only [coeff_add]
  have h128 := hterm 128
  have h7 := hterm 7
  have h2 := hterm 2
  have h1 := hterm 1
  have h0 := hp i
  omega

private theorem coeff_mul_binPolyD_le (a b i : ℕ) :
    (binPolyD 7 a * binPolyD 7 b).coeff i ≤ 128 := by
  have ⟨hale, ha0⟩ := coeff_binPolyD 7 a
  have ⟨hble, _⟩ := coeff_binPolyD 7 b
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (binPolyD 7 a).coeff j * (binPolyD 7 b).coeff k)]
  have hle_filter :
      (∑ j ∈ Finset.range (i + 1), (binPolyD 7 a).coeff j * (binPolyD 7 b).coeff (i - j)) =
        ∑ j ∈ (Finset.range (i + 1)).filter (· < 128),
          (binPolyD 7 a).coeff j * (binPolyD 7 b).coeff (i - j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    simp only [Finset.mem_filter, hj, true_and, not_lt] at hnot
    have hz : (binPolyD 7 a).coeff j = 0 := ha0 j (by norm_num; exact hnot)
    simp [hz]
  rw [hle_filter]
  calc (∑ j ∈ (Finset.range (i + 1)).filter (· < 128),
          (binPolyD 7 a).coeff j * (binPolyD 7 b).coeff (i - j))
      ≤ ∑ _j ∈ (Finset.range (i + 1)).filter (· < 128), 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := hale j
        have h2 := hble (i - j)
        exact Nat.mul_le_mul h1 h2
    _ = ((Finset.range (i + 1)).filter (· < 128)).card := by simp
    _ ≤ (Finset.range 128).card := by
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2
    _ = 128 := Finset.card_range 128

private theorem evalα_binPolyD_zero (d : ℕ) : evalα (binPolyD d 0) = 0 := by
  induction d with
  | zero => simp [binPolyD]
  | succ d ih => simp [binPolyD, ih]

private theorem evalα_binPolyD_two : evalα (binPolyD 7 2) = α128 := by
  have h1 : evalα (binPolyD 1 2) = α128 := by
    simp [binPolyD, evalα_X]
  have h : ∀ d : ℕ, evalα (binPolyD (d + 1) 2) = α128 := by
    intro d
    induction d with
    | zero => exact h1
    | succ d ih =>
      have hexp : 2 ≤ 2 ^ (d + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow : 2 < 2 ^ (2 ^ (d + 1)) := by
        calc 2 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 ^ (d + 1)) := Nat.pow_le_pow_right (by omega) hexp
      conv_lhs => rw [binPolyD]
      simp only [Nat.mod_eq_of_lt hpow, Nat.div_eq_of_lt hpow,
        map_add, map_mul, evalα_binPolyD_zero, mul_zero, add_zero, ih]
  exact h 6

private def spread2 : ℕ → ℕ → ℕ
  | 0, n => n % 2
  | d + 1, n =>
    let half := 2 ^ d
    spread2 d (n % 2 ^ half) + 4 ^ half * spread2 d (n / 2 ^ half)

private def psi8 : ℕ := 8 ^ 128 + 8 ^ 7 + 8 ^ 2 + 8 + 1

private def sqQuot (a : ℕ) : ℕ :=
  let hi := a / 2 ^ 64
  let bit0 := (hi % 2 + hi / 2 ^ 63) % 2
  bit0 + 4 * spread2 6 (hi / 2) + 2 * spread2 2 (hi / 2 ^ 61)

private def checkSqStep (a b : ℕ) : Bool :=
  let q := sqQuot a
  let L := liftBase 64 7 a + liftBase 8 7 q * psi8
  let B := liftBase 8 7 b
  Nat.ble B L && Nat.beq ((L - B) % 2) 0 && digitsLt 8 4 8 ((L - B) / 2)

private theorem evalα_sq_of_checkSqStep {a b : ℕ} (h : checkSqStep a b = true) :
    evalα (binPolyD 7 b) = (evalα (binPolyD 7 a)) ^ 2 := by
  simp only [checkSqStep, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨hBL, hmod⟩, hdig⟩
  let q := sqQuot a
  let Lval := liftBase 64 7 a + liftBase 8 7 q * psi8
  let Bval := liftBase 8 7 b
  let w := (Lval - Bval) / 2
  change Bval ≤ Lval at hBL
  change (Lval - Bval) % 2 = 0 at hmod
  have hpolyL : (binPolySqD 7 a + binPolyD 7 q * psiNat128).eval 8 = Lval := by
    simp only [Lval, psi8, psiNat128, eval_add, eval_mul, eval_pow, eval_X, eval_one,
      eval_binPolySqD, eval_binPolyD]
    norm_num
  have hpolyR : (binPolyD 7 b + C 2 * polyBase 8 8 w).eval 8 = Lval := by
    simp only [eval_add, eval_mul, eval_C, eval_binPolyD, eval_polyBase]
    change Bval + 2 * w = Lval
    omega
  have hL_lt : ∀ i, (binPolySqD 7 a + binPolyD 7 q * psiNat128).coeff i < 8 := fun i => by
    rw [coeff_add]
    have h1 := (coeff_binPolySqD 7 a).1 i
    have h2 := coeff_mul_psiNat128_le (coeff_binPolyD 7 q).1 i
    omega
  have hR_lt : ∀ i, (binPolyD 7 b + C 2 * polyBase 8 8 w).coeff i < 8 := fun i => by
    rw [coeff_add, coeff_C_mul]
    have h1 := (coeff_binPolyD 7 b).1 i
    have h2 := (coeff_polyBase_of_digitsLt (by omega : 0 < 4) 8 w hdig).1 i
    omega
  have heq : binPolySqD 7 a + binPolyD 7 q * psiNat128 = binPolyD 7 b + C 2 * polyBase 8 8 w :=
    poly_eq_of_eval_eq (by omega) hL_lt hR_lt (hpolyL.trans hpolyR.symm)
  have heval := congrArg evalα heq
  simp only [map_add, map_mul, evalα_binPolySqD, evalα_psiNat128, mul_zero, add_zero, evalα_C,
    Nat.cast_ofNat, two_eq_zero_adjoinRoot_128, zero_mul] at heval
  exact heval.symm

private def checkSqChain : List ℕ → Bool
  | a :: b :: rest => checkSqStep a b && checkSqChain (b :: rest)
  | _ => true

private theorem eval_of_checkSqChain :
    ∀ (l : List ℕ) (a b : ℕ),
      l.head? = some a → l.getLast? = some b → checkSqChain l = true →
      evalα (binPolyD 7 b) = (evalα (binPolyD 7 a)) ^ (2 ^ (l.length - 1))
  | [], _, _, hhead, _, _ => by simp at hhead
  | [x], a, b, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    simp
  | x :: y :: rest, a, b, hhead, hlast, hchk => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [checkSqChain, Bool.and_eq_true] at hchk
    have hstep : evalα (binPolyD 7 y) = (evalα (binPolyD 7 x)) ^ 2 :=
      evalα_sq_of_checkSqStep hchk.1
    have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
    have ih := eval_of_checkSqChain (y :: rest) y b rfl hlast' hchk.2
    rw [ih, hstep, ← pow_mul, ← pow_succ']
    simp

private def sqC0 : List ℕ := [
  0x2, 0x4, 0x10, 0x100, 0x10000, 0x100000000, 0x10000000000000000, 0x87, 0x4015]
private def sqC1 : List ℕ := [
  0x4015, 0x10000111, 0x100000000010101, 0x10000000000000000000100010001,
  0x87000000010000000100000001, 0x21caea0000000000000086, 0x21cae93f7cfc8,
  0x4015044544105551550555040, 0x1001001111110961118fe6196978ef70]
private def sqC2 : List ℕ := [
  0x1001001111110961118fe6196978ef70, 0x860140d2541486c693c692c775187987,
  0x8b69509b312d6501ea618e11df04ea1e, 0xb715594eb7756558cad0352d30b311b4,
  0x1afdeffd35e5fde54e1a6f865fe82b9, 0x11b4a30358935542218289f09c0659ed,
  0x83a513579eda579397b14587eebe264d, 0x83ad91f69582bddf38d15180f9de45ad,
  0xc7f8a41756ad614d1a97936b620f481d]
private def sqC3 : List ℕ := [
  0xc7f8a41756ad614d1a97936b620f481d, 0xbb844bf6957599a6e94bf5687ccf4c39,
  0x2c3bd83d0661350d5aadb3837634c244, 0x24f6fc2353c7f2321f726995c3f33829,
  0x150e344316f35f82a5b7efc52c5e9c53, 0xcbe66ebbc72d228a891738c79d5ad319,
  0xd331a77342cf2867fbb824714f38f6c2, 0x60dcdee4d2f1fc9262609e6968de22b0,
  0x782d0a995dd3b01821777af80695052a]
private def sqC4 : List ℕ := [
  0x782d0a995dd3b01821777af80695052a, 0xcec3202236b9330fde0a74a95b11a7b2,
  0xcad1b2dd09125a5f800a7b44dd8e7a70, 0xd3f537e04c700e277016c540c190dd74,
  0x20b022e1c1d1bc0809bbaa007aff17a4, 0x1c621e475a73acaea5ea62f173a564de,
  0xeaab3a58b8a02fe2c1d3ada9e183a6f8, 0xdffeae5cfc8592a22ee29c077314ee0d,
  0x1854548bb6f4de8e1794c9c6116bca12]
private def sqC5 : List ℕ := [
  0x1854548bb6f4de8e1794c9c6116bca12, 0xa7ddbe68af10b36c5046371c4cc9eaa8,
  0xc7c20e0075b34cb3e77bd7620dd51099, 0xeed7a7597ab9140ee385088258930c85,
  0xd3807dd9d6a39649d9bf3b428f207eec, 0x64fb855fc75b066a7d1adaba58301148,
  0x710a093e99bb9946aba3d15b0b675aaa, 0xafc267d97044a1c866216c6f770b3b1e,
  0xe316b61772920218fe1d7816d9eb81fd]
private def sqC6 : List ℕ := [
  0xe316b61772920218fe1d7816d9eb81fd, 0xfbcf8c1e442c8cf5b87c1159421de6c0,
  0x4d328e5ae8b1bde5687634c0bd8f66a6, 0x4d758c29eeb484f7c8b21bf16608e4db,
  0x97da6d2e8f7686d939b53119c4b7496, 0x60488351c7403436ccbb31a458da0423,
  0x3c5814a4c792b3beaba321469362905f, 0xf6fd92c58b52c44dfbcf513b18b860f7,
  0x740252435434bd93e213b075ac781973]
private def sqC7 : List ℕ := [
  0x740252435434bd93e213b075ac781973, 0xb7740311b0146782bb228613735755a8,
  0x14a4e774428f86a14e059e6f77db9735, 0x9f07d44ae7b5f72d6728ba4f8b5ad996,
  0x783e0e827a3c43a2e68d429870a86444, 0x9ed6f0fd3b898356dddef6f866a8cb3a,
  0x3dd46c137e3f5775ac6ea52692d6e84f, 0xf64e2b2e01a1818581aae137a9a1f2ac,
  0x61651fea6b5832b944e598a795a299f6]
private def sqC8 : List ℕ := [
  0x61651fea6b5832b944e598a795a299f6, 0x7c9d30e6ed40cbc30e4292c6d87e2a65,
  0xc2c57e31da2ff653d47f657d9736a3bc, 0xe325ada8d4bf8eff55cb32146561a494,
  0xbf884491f010fcf92b42640baf97546a, 0x744ff1cc6c4147e96f55c63e138b0f6a,
  0xf72d4a117bba9cee44bd30ca7a959c35, 0x31f9706e56dcd7c9dd3c39ec2fcb97ec,
  0xcafd0f1dee4b13f4f9104edc7cd7c419]
private def sqC9 : List ℕ := [
  0xcafd0f1dee4b13f4f9104edc7cd7c419, 0xc6b603373b7fff4c92f4024ed5a0366e,
  0xfb4b047c029d81bde9408400053759bb, 0x5c12435b486ac2b0022c6b03d1e52223,
  0xdeb4814466d6d45600cb1be4b63b5b3d, 0x1c8f0314c1ca2c6a235138002e3dec62,
  0xaa94fa2a07db8f59b4fa968f61ea5bd8, 0xbaed1a1f49ca7f891ec3403efa66966e,
  0x79a3d532b4dca977042a87c2811ee47a]
private def sqC10 : List ℕ := [
  0x79a3d532b4dca977042a87c2811ee47a, 0xca74daf67fe0c93b13581fc7a95df199,
  0x92d3f21915a271738441bd78c444ed45, 0x52525b16c4db307dfc4ce06bfdce9ed,
  0x59a044e544805b9900ed08440dda5eba, 0xd6648859781bb4ef7800914cc52e273b,
  0x28266451a0c9c61d9ad1a02c574e9631, 0x7c8647672078f3f4cd3c813afb78aa38,
  0x92c0cf343ae063ad494fdfab6df42306]
private def sqC11 : List ℕ := [
  0x92c0cf343ae063ad494fdfab6df42306, 0x5574a07cca7cd737aca6f91a6abde544,
  0xbbada747894bc3dd879287c869f885c3, 0x386db41096f62a8af50e0632f2a35f5b,
  0xefdb4540536482251843656b2ea8f397, 0x864204566cee644df1c52011971b40b3,
  0x9f65220d0c78fc67048e86e374780c55, 0x6c3124a15e087d323caadfab02ea679d,
  0x40e2dfc1450698cadca8758ed620dd7b]
private def sqC12 : List ℕ := [
  0x40e2dfc1450698cadca8758ed620dd7b, 0x217bea750913f0db29e30e4d37b882a1,
  0x18cc9c758f82f3a62452c0f06b2d5154, 0xa2f988953ebab6d6ff4fc66638b9c77c,
  0x8b621a33b1f55be1b5cf3dbe01503955, 0xa6403e49a18fdcec5bad32ffd131adf1,
  0xc7213453b5a004318da7ee035acac1d8, 0xfab85890c72cf5bd42908c445873de98,
  0x18fb3bc896b15739aba9209e72802626]
private def sqC13 : List ℕ := [
  0x18fb3bc896b15739aba9209e72802626, 0xe2ae4c18bc72d0b5584b1b8ff9fdbe53,
  0xbf7fe7e158f5e6b627fbbc64727757a3, 0x74349545e390b89fc3ef36c9b75a0400,
  0xb377c7044aeb289debaf56677af1691d, 0xdd4a597abff1c6d46b3da5829a07e0f,
  0x390a7a5685925c88fb31442bbbee4562, 0xef0226d7d8c4f9088d931140ce80f4ca,
  0xc77a431b17442dc246bdf85b5f5764d5]
private def sqC14 : List ℕ := [
  0xc77a431b17442dc246bdf85b5f5764d5, 0xaaf58d8527dbb51e9cb66967210ef752,
  0xbea766c2fd57dce012c3142c06e2acc1, 0x718b86e46755b667022ba9c65acbed68,
  0xeba2e73f8e06f46e77a7af910537779d, 0x9a6d9a22e2bcf10bebbd0f52366f13ac,
  0x30930047648b0f33ab2b66ce2a82776c, 0xdf6441de141c2ab56015a35f3e3c8cc5,
  0x821656934ab0df98a24abe27faf17b9]
private def sqC15 : List ℕ := [
  0x821656934ab0df98a24abe27faf17b9, 0x6186189d20b819418606bb0e28094f06,
  0x2cb2ca78e3a46e6118637a81b61a75a5, 0x34d34d3086928aeaebacd53e52b72998,
  0xc71c71c308249e75db490028e7b6cf92, 0xebaebefbebaeb6db75d751453cf3b6ac,
  0x9a69a69a618618618a28a28a1451455a, 0x24924924924924926db6db6db6db6da4,
  0x2]

private theorem sqC0_ok : checkSqChain sqC0 = true := rfl
private theorem sqC1_ok : checkSqChain sqC1 = true := rfl
private theorem sqC2_ok : checkSqChain sqC2 = true := rfl
private theorem sqC3_ok : checkSqChain sqC3 = true := rfl
private theorem sqC4_ok : checkSqChain sqC4 = true := rfl
private theorem sqC5_ok : checkSqChain sqC5 = true := rfl
private theorem sqC6_ok : checkSqChain sqC6 = true := rfl
private theorem sqC7_ok : checkSqChain sqC7 = true := rfl
private theorem sqC8_ok : checkSqChain sqC8 = true := rfl
private theorem sqC9_ok : checkSqChain sqC9 = true := rfl
private theorem sqC10_ok : checkSqChain sqC10 = true := rfl
private theorem sqC11_ok : checkSqChain sqC11 = true := rfl
private theorem sqC12_ok : checkSqChain sqC12 = true := rfl
private theorem sqC13_ok : checkSqChain sqC13 = true := rfl
private theorem sqC14_ok : checkSqChain sqC14 = true := rfl
private theorem sqC15_ok : checkSqChain sqC15 = true := rfl

private theorem eval_of_sqChunk8 (l : List ℕ) (a b : ℕ)
    (hlen : l.length = 9) (hhead : l.head? = some a) (hlast : l.getLast? = some b)
    (hok : checkSqChain l = true) :
    evalα (binPolyD 7 b) = (evalα (binPolyD 7 a)) ^ (2 ^ 8) := by
  simpa [hlen] using eval_of_checkSqChain l a b hhead hlast hok

private theorem eval_t64_eq :
    evalα (binPolyD 7 0x61651fea6b5832b944e598a795a299f6) = α128 ^ (2 ^ 64) := by
  have h0 := eval_of_sqChunk8 sqC0 0x2 0x4015 rfl rfl rfl sqC0_ok
  have h1 := eval_of_sqChunk8 sqC1 0x4015
    0x1001001111110961118fe6196978ef70 rfl rfl rfl sqC1_ok
  have h2 := eval_of_sqChunk8 sqC2 0x1001001111110961118fe6196978ef70
    0xc7f8a41756ad614d1a97936b620f481d rfl rfl rfl sqC2_ok
  have h3 := eval_of_sqChunk8 sqC3 0xc7f8a41756ad614d1a97936b620f481d
    0x782d0a995dd3b01821777af80695052a rfl rfl rfl sqC3_ok
  have h4 := eval_of_sqChunk8 sqC4 0x782d0a995dd3b01821777af80695052a
    0x1854548bb6f4de8e1794c9c6116bca12 rfl rfl rfl sqC4_ok
  have h5 := eval_of_sqChunk8 sqC5 0x1854548bb6f4de8e1794c9c6116bca12
    0xe316b61772920218fe1d7816d9eb81fd rfl rfl rfl sqC5_ok
  have h6 := eval_of_sqChunk8 sqC6 0xe316b61772920218fe1d7816d9eb81fd
    0x740252435434bd93e213b075ac781973 rfl rfl rfl sqC6_ok
  have h7 := eval_of_sqChunk8 sqC7 0x740252435434bd93e213b075ac781973
    0x61651fea6b5832b944e598a795a299f6 rfl rfl rfl sqC7_ok
  rw [evalα_binPolyD_two] at h0
  rw [h7, h6, h5, h4, h3, h2, h1, h0]
  simp only [← pow_mul, ← pow_add]

private theorem α128_pow_two_pow_128 : α128 ^ (2 ^ 128) = α128 := by
  have h8 := eval_of_sqChunk8 sqC8 0x61651fea6b5832b944e598a795a299f6
    0xcafd0f1dee4b13f4f9104edc7cd7c419 rfl rfl rfl sqC8_ok
  have h9 := eval_of_sqChunk8 sqC9 0xcafd0f1dee4b13f4f9104edc7cd7c419
    0x79a3d532b4dca977042a87c2811ee47a rfl rfl rfl sqC9_ok
  have h10 := eval_of_sqChunk8 sqC10 0x79a3d532b4dca977042a87c2811ee47a
    0x92c0cf343ae063ad494fdfab6df42306 rfl rfl rfl sqC10_ok
  have h11 := eval_of_sqChunk8 sqC11 0x92c0cf343ae063ad494fdfab6df42306
    0x40e2dfc1450698cadca8758ed620dd7b rfl rfl rfl sqC11_ok
  have h12 := eval_of_sqChunk8 sqC12 0x40e2dfc1450698cadca8758ed620dd7b
    0x18fb3bc896b15739aba9209e72802626 rfl rfl rfl sqC12_ok
  have h13 := eval_of_sqChunk8 sqC13 0x18fb3bc896b15739aba9209e72802626
    0xc77a431b17442dc246bdf85b5f5764d5 rfl rfl rfl sqC13_ok
  have h14 := eval_of_sqChunk8 sqC14 0xc77a431b17442dc246bdf85b5f5764d5
    0x821656934ab0df98a24abe27faf17b9 rfl rfl rfl sqC14_ok
  have h15 := eval_of_sqChunk8 sqC15 0x821656934ab0df98a24abe27faf17b9
    0x2 rfl rfl rfl sqC15_ok
  rw [evalα_binPolyD_two] at h15
  rw [eval_t64_eq] at h8
  rw [h14, h13, h12, h11, h10, h9, h8] at h15
  simp only [← pow_mul, ← pow_add] at h15
  exact h15.symm

private def psi256 : ℕ := 256 ^ 128 + 256 ^ 7 + 256 ^ 2 + 256 + 1

private def checkInv256 (u d q : ℕ) : Bool :=
  let L := liftBase 256 7 u * liftBase 256 7 d + liftBase 256 7 q * psi256
  Nat.ble 1 L && Nat.beq ((L - 1) % 2) 0 && digitsLt 256 128 8 ((L - 1) / 2)

private theorem inv_cert_ok :
    checkInv256 0x9e4af928ddbc838a41a8cafd2c95b018
      0x61651fea6b5832b944e598a795a299f4
      0x34f319a5fb685836214ec51f73e3547b = true := rfl

private theorem diff64_add_two_ok :
    liftBase 8 7 0x61651fea6b5832b944e598a795a299f4 + liftBase 8 7 2 =
      liftBase 8 7 0x61651fea6b5832b944e598a795a299f6 := rfl

private theorem isUnit_α128_pow_two_pow_64_sub :
    IsUnit (α128 ^ (2 ^ 64) - α128) := by
  let d64 := 0x61651fea6b5832b944e598a795a299f4
  let t64 := 0x61651fea6b5832b944e598a795a299f6
  let u := 0x9e4af928ddbc838a41a8cafd2c95b018
  let q := 0x34f319a5fb685836214ec51f73e3547b
  have hdiff_poly : binPolyD 7 d64 + binPolyD 7 2 = binPolyD 7 t64 := by
    refine poly_eq_of_eval_eq (B := 8) (by omega) ?_ ?_ ?_
    · intro i
      rw [coeff_add]
      have h1 := (coeff_binPolyD 7 d64).1 i
      have h2 := (coeff_binPolyD 7 2).1 i
      omega
    · intro i
      have h1 := (coeff_binPolyD 7 t64).1 i
      omega
    · simp only [eval_add, eval_binPolyD]
      exact diff64_add_two_ok
  have hdiff_eval : evalα (binPolyD 7 d64) = α128 ^ (2 ^ 64) + α128 := by
    have hsum := congrArg evalα hdiff_poly
    simp only [map_add, evalα_binPolyD_two] at hsum
    have ht64 : evalα (binPolyD 7 t64) = α128 ^ (2 ^ 64) := eval_t64_eq
    calc evalα (binPolyD 7 d64)
        = evalα (binPolyD 7 d64) + (α128 + α128) := by
          rw [add_self_adjoinRoot_zmod_two, add_zero]
      _ = (evalα (binPolyD 7 d64) + α128) + α128 := by ring
      _ = α128 ^ (2 ^ 64) + α128 := by rw [hsum, ht64]
  have hchk := inv_cert_ok
  simp only [checkInv256, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨h1L, hmod⟩, hdig⟩
  let Lval := liftBase 256 7 u * liftBase 256 7 d64 + liftBase 256 7 q * psi256
  let w := (Lval - 1) / 2
  change 1 ≤ Lval at h1L
  change (Lval - 1) % 2 = 0 at hmod
  have hpolyL : (binPolyD 7 u * binPolyD 7 d64 + binPolyD 7 q * psiNat128).eval 256 = Lval := by
    simp only [Lval, psi256, psiNat128, eval_add, eval_mul, eval_pow, eval_X, eval_one,
      eval_binPolyD]
  have hpolyR : ((1 : ℕ[X]) + C 2 * polyBase 256 8 w).eval 256 = Lval := by
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_polyBase]
    change 1 + 2 * w = Lval
    omega
  have hL_lt : ∀ i, (binPolyD 7 u * binPolyD 7 d64 + binPolyD 7 q * psiNat128).coeff i < 256 :=
    fun i => by
      rw [coeff_add]
      have h1 := coeff_mul_binPolyD_le u d64 i
      have h2 := coeff_mul_psiNat128_le (coeff_binPolyD 7 q).1 i
      omega
  have hR_lt : ∀ i, ((1 : ℕ[X]) + C 2 * polyBase 256 8 w).coeff i < 256 := fun i => by
    rw [coeff_add, coeff_C_mul]
    have h1 : (1 : ℕ[X]).coeff i ≤ 1 := by
      rw [coeff_one]
      split_ifs <;> omega
    have h2 := (coeff_polyBase_of_digitsLt (by omega : 0 < 128) 8 w hdig).1 i
    omega
  have heq : binPolyD 7 u * binPolyD 7 d64 + binPolyD 7 q * psiNat128 =
      1 + C 2 * polyBase 256 8 w :=
    poly_eq_of_eval_eq (by omega) hL_lt hR_lt (hpolyL.trans hpolyR.symm)
  have heval := congrArg evalα heq
  simp only [map_add, map_mul, map_one, evalα_psiNat128, mul_zero, add_zero, evalα_C,
    Nat.cast_ofNat, two_eq_zero_adjoinRoot_128, zero_mul] at heval
  rw [hdiff_eval] at heval
  have hsub : α128 ^ (2 ^ 64) - α128 = α128 ^ (2 ^ 64) + α128 := by
    rw [sub_eq_add_neg]
    have hneg : -α128 = α128 := neg_eq_of_add_eq_zero_right (add_self_adjoinRoot_zmod_two _ α128)
    rw [hneg]
  rw [hsub]
  exact isUnit_iff_exists_inv.mpr ⟨evalα (binPolyD 7 u), by rw [mul_comm]; exact heval⟩

private theorem isCoprime_frob64_fastFieldPoly128 :
    IsCoprime (X ^ (2 ^ 64) - X : (ZMod 2)[X]) fastFieldPoly128 := by
  obtain ⟨u, hu⟩ := isUnit_α128_pow_two_pow_64_sub
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (g := fastFieldPoly128) (↑u⁻¹)
  have hmk : AdjoinRoot.mk fastFieldPoly128 (p * (X ^ (2 ^ 64) - X) - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hp, map_sub, map_pow, AdjoinRoot.mk_X]
    change (↑u⁻¹ : AdjoinRoot fastFieldPoly128) * (α128 ^ (2 ^ 64) - α128) - 1 = 0
    rw [← hu]
    simp
  rw [AdjoinRoot.mk_eq_zero] at hmk
  obtain ⟨q, hq⟩ := hmk
  refine ⟨p, -q, ?_⟩
  calc p * (X ^ (2 ^ 64) - X) + -q * fastFieldPoly128
      = (p * (X ^ (2 ^ 64) - X) - fastFieldPoly128 * q) := by ring
    _ = 1 := by rw [← hq]; ring

private theorem fastFieldPoly128_dvd_frob128 :
    fastFieldPoly128 ∣ (X ^ (2 ^ 128) - X : (ZMod 2)[X]) := by
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr α128_pow_two_pow_128

/-- Rabin's irreducibility test for a monic polynomial of degree `2^k` over `ZMod 2`:
if `f ∣ X^(2^(2^k)) - X` and `IsCoprime (X^(2^(2^(k-1))) - X) f`, then `f` is irreducible. -/
private theorem irreducible_of_rabin_pow_two {f : (ZMod 2)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hf_monic : f.Monic) (hf_deg : f.natDegree = 2 ^ k)
    (hdvd : f ∣ X ^ (2 ^ (2 ^ k)) - X)
    (hcop : IsCoprime (X ^ (2 ^ (2 ^ (k - 1))) - X) f) :
    Irreducible f := by
  have hf_pos : 0 < f.natDegree := by rw [hf_deg]; positivity
  obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf_pos
  have hg_pos : 0 < g.natDegree := hg_irr.natDegree_pos
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  have hg_monic : g.Monic := by
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_irr.ne_zero
    have hc : g.leadingCoeff = 0 ∨ g.leadingCoeff = 1 := by
      generalize g.leadingCoeff = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with h | h
    · exact absurd h hlc
    · exact h
  have hcardK : Nat.card K = 2 ^ g.natDegree := card_adjoinRoot_zmod_two hg_monic rfl
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hcardK]; positivity)
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hfcardK : Fintype.card K = 2 ^ g.natDegree := by
    rw [← Nat.card_eq_fintype_card, hcardK]
  have hroot_frob : (AdjoinRoot.root g) ^ (2 ^ (2 ^ k)) = AdjoinRoot.root g := by
    have hgdvd : g ∣ X ^ (2 ^ (2 ^ k)) - X := dvd_trans hg_dvd hdvd
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X] at hgdvd
    exact sub_eq_zero.mp hgdvd
  have : CharP K 2 := charP_adjoinRoot_zmod_two hg_monic hg_pos
  have hfrob_fix : ∀ y : K, y ^ (2 ^ (2 ^ k)) = y := by
    intro y
    refine AdjoinRoot.induction_on g y fun p => ?_
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_pow_char_pow, hp, hq]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_pow, AdjoinRoot.mk_C, map_pow,
        AdjoinRoot.mk_X, pow_right_comm, hroot_frob]
      have ha : (AdjoinRoot.of g a) ^ (2 ^ (2 ^ k)) = AdjoinRoot.of g a := by
        rw [← map_pow]
        congr 1
        fin_cases a
        · exact zero_pow (by positivity)
        · exact one_pow _
      rw [ha]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hordζ : orderOf ζ = 2 ^ g.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units,
      hfcardK]
  have hζpow : ζ ^ (2 ^ (2 ^ k) - 1) = 1 := by
    apply Units.ext
    have hpos2k : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
    have hmul : (ζ : K) ^ (2 ^ (2 ^ k) - 1) * (ζ : K) = (ζ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos2k]
      exact hfrob_fix (ζ : K)
    exact mul_right_cancel₀ ζ.ne_zero (by simpa using hmul)
  have hdvd_mersenne : 2 ^ g.natDegree - 1 ∣ 2 ^ (2 ^ k) - 1 := by
    rw [← hordζ]
    exact orderOf_dvd_of_pow_eq_one hζpow
  have hdvd_deg : g.natDegree ∣ 2 ^ k := by
    exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (by omega : 1 < 2)).mp hdvd_mersenne
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_deg
  by_cases hjk : j = k
  · have hdeg_eq : g.natDegree = f.natDegree := by rw [hj_eq, hjk, hf_deg]
    obtain ⟨q, hq⟩ := hg_dvd
    have hq_ne : q ≠ 0 := fun h => hf_monic.ne_zero (by rw [hq, h, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have := Polynomial.natDegree_mul hg_irr.ne_zero hq_ne
      rw [← hq, hdeg_eq] at this
      omega
    have hq_monic : q.Monic := by
      have hlc : (g * q).leadingCoeff = g.leadingCoeff * q.leadingCoeff :=
        Polynomial.leadingCoeff_mul g q
      rw [← hq, hf_monic.leadingCoeff, hg_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_one, mul_one]
    exact hg_irr
  · have hj_lt : j ≤ k - 1 := by omega
    have hg_dvd_half : g.natDegree ∣ 2 ^ (k - 1) := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow 2 hj_lt
    obtain ⟨m, hm⟩ := hg_dvd_half
    have hroot_half : (AdjoinRoot.root g) ^ (2 ^ (2 ^ (k - 1))) = AdjoinRoot.root g := by
      have hsub1 : (AdjoinRoot.root g) ^ (2 ^ g.natDegree) = AdjoinRoot.root g := by
        by_cases hr : AdjoinRoot.root g = 0
        · rw [hr, zero_pow (by positivity)]
        · have h1 := FiniteField.pow_card_sub_one_eq_one (AdjoinRoot.root g) hr
          rw [hfcardK] at h1
          have hpos2d : 1 ≤ 2 ^ g.natDegree := Nat.one_le_two_pow
          calc (AdjoinRoot.root g) ^ (2 ^ g.natDegree)
              = (AdjoinRoot.root g) ^ (2 ^ g.natDegree - 1) * AdjoinRoot.root g := by
                rw [← pow_succ, Nat.sub_add_cancel hpos2d]
            _ = AdjoinRoot.root g := by rw [h1, one_mul]
      have hiter : ∀ t : ℕ, (AdjoinRoot.root g) ^ (2 ^ (g.natDegree * t)) = AdjoinRoot.root g := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.mul_succ, pow_add, pow_mul, iht, hsub1]
      rw [hm]
      exact hiter m
    have hg_dvd_frob : g ∣ X ^ (2 ^ (2 ^ (k - 1))) - X := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
      exact sub_eq_zero.mpr hroot_half
    have hg_unit : IsUnit g := hcop.isUnit_of_dvd' hg_dvd_frob hg_dvd
    exact absurd hg_unit hg_irr.not_isUnit

/-- The paper's degree-128 polynomial `ψ(α) = α¹²⁸ + α⁷ + α² + α + 1` (`main.tex` lines 235, 398)
is irreducible over `GF(2) = ZMod 2`. -/
theorem irreducible_fastFieldPoly128 : Irreducible fastFieldPoly128 :=
  irreducible_of_rabin_pow_two (k := 7) (by omega) fastFieldPoly128_monic
    fastFieldPoly128_natDegree fastFieldPoly128_dvd_frob128 isCoprime_frob64_fastFieldPoly128

/-- `AdjoinRoot fastFieldPoly128` is a field (`GF(2¹²⁸)`). -/
theorem isField_adjoinRoot_fastFieldPoly128 : IsField (AdjoinRoot fastFieldPoly128) :=
  AdjoinRoot.isField_iff_irreducible.mpr irreducible_fastFieldPoly128

end Papers.arxiv_2408_14113
