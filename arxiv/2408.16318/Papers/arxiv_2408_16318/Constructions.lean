module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas, Christoph Koutschan,
   Arne Winterhof, "Quaternary Legendre pairs II", arXiv:2408.16318,
   https://arxiv.org/abs/2408.16318v2, DOI: https://doi.org/10.1016/j.disc.2025.114501. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.LegendrePair
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2408_16318.EvenLength
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit Quaternary Legendre Pair Constructions of Lengths 30, 32, and 34

Formalization of the explicit quaternary Legendre pair constructions in Sections 5.2, 5.3, and
5.4 of Kotsireas, Koutschan, and Winterhof, *Quaternary Legendre pairs II* (`arXiv:2408.16318v2`),
together with the Jedwab–Pender Legendre-symbol construction of length `30`, its inequivalence to
both length-`30` pairs in Section 5.2, and the normalized length-`32` disproof of the individual
integrality reading of `PSD(B, 12), PSD(B, 28)` in Section 5.3, under standard Lean axioms.

## Main declarations

- `seqA30First`, `seqB30First`, `isBalancedQuaternaryLegendrePair_seq30First`,
  `psd_half_seq30First`, `seqA30Second`, `seqB30Second`,
  `isBalancedQuaternaryLegendrePair_seq30Second`, `psd_half_seq30Second`: balanced length-`30`
  pairs realizing `(PSD(A, 15), PSD(B, 15)) = (4, 58)` and `(36, 26)`.
- `seqA30JedwabPender`, `seqB30JedwabPender`, `isQuaternaryLegendrePair_seq30JedwabPender`,
  `mem_binaryAlphabet_seqA30JedwabPender`, `seqSum_seq30JedwabPender`, `IsEquivalentSeq`,
  `IsEquivalentPair`, `inequivalent_seq30JedwabPender`: Jedwab–Pender length-`30` pair via
  `legendreSym 61` and its inequivalence to both Section 5.2 pairs.
- `seqA32First`, `seqB32First`, `isBalancedQuaternaryLegendrePair_seq32First`,
  `psd_half_seq32First`, `seqA32Second`, `seqB32Second`,
  `isBalancedQuaternaryLegendrePair_seq32Second`, `psd_half_seq32Second`: balanced length-`32`
  pairs realizing `(PSD(A, 16), PSD(B, 16)) = (32, 34)` and `(64, 2)`.
- `normSeqA32`, `normSeqB32`, `erratum_psd_twelve_twenty_eight_not_int`: normalized balanced
  length-`32` counterexample with `PSD(B, 12) = 58 + 4√2 ∉ ℤ`, `PSD(B, 28) = 58 - 4√2 ∉ ℤ`, and
  `PSD(B, 12) * PSD(B, 28) = 56^2 + 14^2`.
- `seqA34`, `seqB34`, `isBalancedQuaternaryLegendrePair_seq34`, `evenSubseqSum_seq34`,
  `psd_half_seq34`: balanced length-`34` pair with `(α₀, β₀) = (-3i, -1 - 2i)` and
  `(PSD(A, 17), PSD(B, 17)) = (36, 34)`.

## Source correspondence

- `main.tex`:
  - Section 1 (`main.tex:105`) and Section 5.2 (`main.tex:612-636`): `seqA30First`,
    `seqB30First`, `isBalancedQuaternaryLegendrePair_seq30First`, `psd_half_seq30First`,
    `seqA30Second`, `seqB30Second`, `isBalancedQuaternaryLegendrePair_seq30Second`,
    `psd_half_seq30Second`, `seqA30JedwabPender`, `seqB30JedwabPender`,
    `isQuaternaryLegendrePair_seq30JedwabPender`, `mem_binaryAlphabet_seqA30JedwabPender`,
    `seqSum_seq30JedwabPender`, `inequivalent_seq30JedwabPender`.
  - Section 5.3 (`main.tex:652, 664-681`): `seqA32First`, `seqB32First`,
    `isBalancedQuaternaryLegendrePair_seq32First`, `psd_half_seq32First`, `seqA32Second`,
    `seqB32Second`, `isBalancedQuaternaryLegendrePair_seq32Second`, `psd_half_seq32Second`,
    `normSeqA32`, `normSeqB32`, `erratum_psd_twelve_twenty_eight_not_int`.
  - Section 5.4 (`main.tex:692-703`): `seqA34`, `seqB34`,
    `isBalancedQuaternaryLegendrePair_seq34`, `evenSubseqSum_seq34`, `psd_half_seq34`.

## Formalization Notes

- Section 5.3 (`main.tex:652`) lists `\PSD(B,12),\PSD(B,28)` with a separating comma inside a
  display of quantities asserted to be integers that are sums of two squares, where the product
  `\PSD(B,12)\PSD(B,28)` is intended (parallel to `\PSD(A,12)\PSD(A,28)` on `main.tex:651`).
  Disproved under the literal two-entry reading on `(normSeqA32, normSeqB32)` in
  `erratum_psd_twelve_twenty_eight_not_int`, which also proves the repaired product identity
  `psd normSeqB32 12 * psd normSeqB32 28 = 56 ^ 2 + 14 ^ 2`.
-/

public section

namespace Papers.arxiv_2408_16318

open LegendrePair

/-! ### Gaussian-integer verification helpers -/

private abbrev CodeSeq (ℓ : ℕ) : Type := Fin ℓ → ℤ × ℤ
private abbrev c1 : ℤ × ℤ := (1, 0)
private abbrev cm1 : ℤ × ℤ := (-1, 0)
private abbrev cI : ℤ × ℤ := (0, 1)
private abbrev cmI : ℤ × ℤ := (0, -1)

private def decodeCode (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
private def decodeSeq {ℓ : ℕ} (c : CodeSeq ℓ) : Fin ℓ → ℂ := fun j ↦ decodeCode (c j)
private def addPair (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
private def mulConjPair (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 + z.2 * w.2, z.2 * w.1 - z.1 * w.2)
private def isQuatCode (z : ℤ × ℤ) : Bool :=
  decide (z.1 ^ 2 + z.2 ^ 2 = 1 ∧ (z.1 = 0 ∨ z.2 = 0))
private def codeSum {ℓ : ℕ} (c : CodeSeq ℓ) : ℤ × ℤ :=
  (∑ j : Fin ℓ, (c j).1, ∑ j : Fin ℓ, (c j).2)
private def codeEvenSum {ℓ : ℕ} (c : CodeSeq ℓ) : ℤ × ℤ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val), (c j).1,
    ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val), (c j).2)
private def codePaf {ℓ : ℕ} (c : CodeSeq ℓ) (s : ℕ) : ℤ × ℤ :=
  (∑ j : Fin ℓ, (mulConjPair (c j) (c ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩)).1,
    ∑ j : Fin ℓ, (mulConjPair (c j) (c ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩)).2)

private lemma decodeCode_one : decodeCode c1 = 1 := by simp [decodeCode]
private lemma decodeCode_neg_one : decodeCode cm1 = -1 := by simp [decodeCode]
private lemma decodeCode_I : decodeCode cI = Complex.I := by simp [decodeCode]
private lemma decodeCode_neg_I : decodeCode cmI = -Complex.I := by simp [decodeCode]
private lemma decodeSeq_vecEmpty : decodeSeq (Matrix.vecEmpty : CodeSeq 0) = Matrix.vecEmpty := by
  funext j; exact Fin.elim0 j
private lemma decodeSeq_vecCons {n : ℕ} (z : ℤ × ℤ) (tl : CodeSeq n) :
    decodeSeq (Matrix.vecCons z tl) = Matrix.vecCons (decodeCode z) (decodeSeq tl) := by
  funext j; refine Fin.cases rfl (fun _ ↦ rfl) j

private lemma decodeCode_add (z w : ℤ × ℤ) :
    decodeCode (addPair z w) = decodeCode z + decodeCode w := by
  simp only [decodeCode, addPair, Int.cast_add]; ring

private lemma decodeCode_mulConj (z w : ℤ × ℤ) :
    decodeCode z * star (decodeCode w) = decodeCode (mulConjPair z w) := by
  have hw : star (decodeCode w) = (w.1 : ℂ) - (w.2 : ℂ) * Complex.I := by
    simp [decodeCode, sub_eq_add_neg]
  rw [hw]; simp only [decodeCode, mulConjPair, Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring_nf; rw [Complex.I_sq]; ring

private lemma mem_quaternaryAlphabet_decodeCode {z : ℤ × ℤ} (hz : isQuatCode z = true) :
    decodeCode z ∈ quaternaryAlphabet := by
  rw [isQuatCode, decide_eq_true_eq] at hz
  rcases hz with ⟨hsq, hx0 | hy0⟩
  · rw [hx0] at hsq
    rcases sq_eq_one_iff.mp (by omega : z.2 ^ 2 = 1) with hy | hy <;>
      simp [mem_quaternaryAlphabet_iff, decodeCode, hx0, hy]
  · rw [hy0] at hsq
    rcases sq_eq_one_iff.mp (by omega : z.1 ^ 2 = 1) with hx | hx <;>
      simp [mem_quaternaryAlphabet_iff, decodeCode, hx, hy0]

private lemma sum_decodeCode {ι : Type*} (S : Finset ι) (f : ι → ℤ × ℤ) :
    ∑ j ∈ S, decodeCode (f j) = decodeCode (∑ j ∈ S, (f j).1, ∑ j ∈ S, (f j).2) := by
  simp only [decodeCode, Int.cast_sum, Finset.sum_add_distrib, Finset.sum_mul]

private lemma seqSum_decodeSeq {ℓ : ℕ} (c : CodeSeq ℓ) :
    seqSum (decodeSeq c) = decodeCode (codeSum c) := by
  rw [seqSum_def]; exact sum_decodeCode Finset.univ c

private lemma evenSubseqSum_decodeSeq {ℓ : ℕ} (c : CodeSeq ℓ) :
    evenSubseqSum (decodeSeq c) = decodeCode (codeEvenSum c) := by
  rw [evenSubseqSum_def]; exact sum_decodeCode _ c

private lemma paf_decodeSeq {ℓ : ℕ} (c : CodeSeq ℓ) (s : ℕ) :
    paf (decodeSeq c) s = decodeCode (codePaf c s) := by
  rw [paf_def]
  have hterm : ∀ j : Fin ℓ,
      decodeSeq c j * star (decodeSeq c ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩) =
        decodeCode (mulConjPair (c j) (c ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩)) :=
    fun j ↦ decodeCode_mulConj _ _
  simp_rw [hterm]; exact sum_decodeCode Finset.univ _

private lemma isQuaternaryLegendrePair_decodeSeq {ℓ : ℕ} {cA cB : CodeSeq ℓ}
    (hA : ∀ j : Fin ℓ, isQuatCode (cA j) = true)
    (hB : ∀ j : Fin ℓ, isQuatCode (cB j) = true)
    (hpaf : ∀ s : Fin (ℓ / 2 + 1), 1 ≤ s.val →
      addPair (codePaf cA s.val) (codePaf cB s.val) = (-2, 0)) :
    IsQuaternaryLegendrePair (decodeSeq cA) (decodeSeq cB) := by
  refine isQuaternaryLegendrePair_iff.mpr ⟨fun j ↦ mem_quaternaryAlphabet_decodeCode (hA j),
    fun j ↦ mem_quaternaryAlphabet_decodeCode (hB j), isLegendrePair_iff.mpr ?_⟩
  intro s hs1 hs2
  rw [paf_decodeSeq, paf_decodeSeq, ← decodeCode_add]
  have h := hpaf ⟨s, Nat.lt_succ_of_le hs2⟩ hs1
  dsimp only at h; rw [h]; simp [decodeCode]

private lemma isBalancedQuaternaryLegendrePair_decodeSeq {ℓ : ℕ} {cA cB : CodeSeq ℓ}
    (hA : ∀ j : Fin ℓ, isQuatCode (cA j) = true)
    (hB : ∀ j : Fin ℓ, isQuatCode (cB j) = true)
    (hpaf : ∀ s : Fin (ℓ / 2 + 1), 1 ≤ s.val →
      addPair (codePaf cA s.val) (codePaf cB s.val) = (-2, 0))
    (hsumA : codeSum cA = (0, 0)) (hsumB : codeSum cB = (1, 1)) :
    IsBalancedQuaternaryLegendrePair (decodeSeq cA) (decodeSeq cB) := by
  refine isBalancedQuaternaryLegendrePair_iff.mpr
    ⟨isQuaternaryLegendrePair_decodeSeq hA hB hpaf, ?_, ?_⟩
  · rw [seqSum_decodeSeq, hsumA]; simp [decodeCode]
  · rw [seqSum_decodeSeq, hsumB]; simp [decodeCode]

private lemma norm_sq_decodeCode (z : ℤ × ℤ) :
    ‖decodeCode z‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have h : decodeCode z = ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ := by apply Complex.ext <;> simp [decodeCode]
  rw [h, Complex.normSq_mk]; ring

private def codeHalfPsdPair {ℓ : ℕ} (cA cB : CodeSeq ℓ) : ℤ × ℤ :=
  (4 * ((codeEvenSum cA).1 ^ 2 + (codeEvenSum cA).2 ^ 2),
    (2 * (codeEvenSum cB).1 - 1) ^ 2 + (2 * (codeEvenSum cB).2 - 1) ^ 2)

private lemma psd_half_pair_decodeSeq {ℓ s : ℕ} {cA cB : CodeSeq ℓ}
    (hℓ : 0 < ℓ) (hEven : Even ℓ) (hs : s = ℓ / 2)
    (hBal : IsBalancedQuaternaryLegendrePair (decodeSeq cA) (decodeSeq cB))
    {pA pB : ℤ} (hp : codeHalfPsdPair cA cB = (pA, pB)) :
    (psd (decodeSeq cA) s, psd (decodeSeq cB) s) = ((pA : ℝ), (pB : ℝ)) := by
  subst hs
  have hp1 := congrArg Prod.fst hp
  have hp2 := congrArg Prod.snd hp
  dsimp only [codeHalfPsdPair] at hp1 hp2
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [(psd_half_A_eq hℓ hEven hBal.seqSum_left).1, evenSubseqSum_decodeSeq, norm_sq_decodeCode]
    exact_mod_cast hp1
  · dsimp only
    rw [(psd_half_B_eq hℓ hEven hBal.seqSum_right).1, evenSubseqSum_decodeSeq]
    have h : 2 * decodeCode (codeEvenSum cB) - 1 - Complex.I =
        decodeCode (2 * (codeEvenSum cB).1 - 1, 2 * (codeEvenSum cB).2 - 1) := by
      simp only [decodeCode, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]; ring
    rw [h, norm_sq_decodeCode]
    exact_mod_cast hp2

/-! ### Explicit constructions of length 30 and the Jedwab–Pender pair -/

/-- First explicit balanced quaternary Legendre sequence `A` of length `30`. -/
def seqA30First : Fin 30 → ℂ :=
  ![-1, Complex.I, -Complex.I, 1, -Complex.I, Complex.I, -Complex.I, -Complex.I, -Complex.I,
    Complex.I, Complex.I, -Complex.I, 1, -1, -Complex.I, Complex.I, Complex.I, 1, -Complex.I,
    -Complex.I, -Complex.I, -Complex.I, Complex.I, Complex.I, Complex.I, -1, Complex.I,
    Complex.I, Complex.I, -Complex.I]

/-- Unapplied definitional expansion of `seqA30First`. -/
theorem seqA30First_def :
    seqA30First =
      ![-1, Complex.I, -Complex.I, 1, -Complex.I, Complex.I, -Complex.I, -Complex.I, -Complex.I,
        Complex.I, Complex.I, -Complex.I, 1, -1, -Complex.I, Complex.I, Complex.I, 1, -Complex.I,
        -Complex.I, -Complex.I, -Complex.I, Complex.I, Complex.I, Complex.I, -1, Complex.I,
        Complex.I, Complex.I, -Complex.I] := by rfl

/-- First explicit balanced quaternary Legendre sequence `B` of length `30`. -/
def seqB30First : Fin 30 → ℂ :=
  ![-1, 1, -Complex.I, -Complex.I, Complex.I, -Complex.I, -Complex.I, Complex.I, -Complex.I, -1,
    Complex.I, 1, Complex.I, 1, Complex.I, Complex.I, -1, -Complex.I, Complex.I, -Complex.I,
    Complex.I, 1, Complex.I, 1, Complex.I, -1, -Complex.I, -Complex.I, 1, -1]

/-- Unapplied definitional expansion of `seqB30First`. -/
theorem seqB30First_def :
    seqB30First =
      ![-1, 1, -Complex.I, -Complex.I, Complex.I, -Complex.I, -Complex.I, Complex.I, -Complex.I,
        -1, Complex.I, 1, Complex.I, 1, Complex.I, Complex.I, -1, -Complex.I, Complex.I,
        -Complex.I, Complex.I, 1, Complex.I, 1, Complex.I, -1, -Complex.I, -Complex.I, 1, -1] := by
  rfl

private def codeA30First : CodeSeq 30 :=
  ![cm1, cI, cmI, c1, cmI, cI, cmI, cmI, cmI, cI, cI, cmI, c1, cm1, cmI,
    cI, cI, c1, cmI, cmI, cmI, cmI, cI, cI, cI, cm1, cI, cI, cI, cmI]
private def codeB30First : CodeSeq 30 :=
  ![cm1, c1, cmI, cmI, cI, cmI, cmI, cI, cmI, cm1, cI, c1, cI, c1, cI,
    cI, cm1, cmI, cI, cmI, cI, c1, cI, c1, cI, cm1, cmI, cmI, c1, cm1]
private lemma seqA30First_eq_decode : seqA30First = decodeSeq codeA30First := by
  simp only [seqA30First_def, codeA30First, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]
private lemma seqB30First_eq_decode : seqB30First = decodeSeq codeB30First := by
  simp only [seqB30First_def, codeB30First, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]

/-- `(seqA30First, seqB30First)` is a balanced quaternary Legendre pair of length `30`. -/
theorem isBalancedQuaternaryLegendrePair_seq30First :
    IsBalancedQuaternaryLegendrePair seqA30First seqB30First := by
  rw [seqA30First_eq_decode, seqB30First_eq_decode]
  exact isBalancedQuaternaryLegendrePair_decodeSeq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Half-frequency power spectral densities `(psd seqA30First 15, psd seqB30First 15) = (4, 58)`. -/
theorem psd_half_seq30First :
    (psd seqA30First 15, psd seqB30First 15) = (4, 58) := by
  have hbal := isBalancedQuaternaryLegendrePair_seq30First
  rw [seqA30First_eq_decode, seqB30First_eq_decode] at hbal ⊢
  exact_mod_cast psd_half_pair_decodeSeq (by decide) (by decide) (by decide) hbal (by decide)

/-- Second explicit balanced quaternary Legendre sequence `A` of length `30`. -/
def seqA30Second : Fin 30 → ℂ :=
  ![-Complex.I, -Complex.I, -1, Complex.I, -1, 1, Complex.I, -1, Complex.I, 1, 1, Complex.I,
    Complex.I, Complex.I, -1, Complex.I, -Complex.I, -1, -Complex.I, 1, 1, -Complex.I, -1,
    -Complex.I, -1, 1, Complex.I, -Complex.I, -Complex.I, 1]

/-- Unapplied definitional expansion of `seqA30Second`. -/
theorem seqA30Second_def :
    seqA30Second =
      ![-Complex.I, -Complex.I, -1, Complex.I, -1, 1, Complex.I, -1, Complex.I, 1, 1, Complex.I,
        Complex.I, Complex.I, -1, Complex.I, -Complex.I, -1, -Complex.I, 1, 1, -Complex.I, -1,
        -Complex.I, -1, 1, Complex.I, -Complex.I, -Complex.I, 1] := by rfl

/-- Second explicit balanced quaternary Legendre sequence `B` of length `30`. -/
def seqB30Second : Fin 30 → ℂ :=
  ![-1, -Complex.I, Complex.I, 1, -1, -1, Complex.I, -Complex.I, 1, 1, 1, -Complex.I, Complex.I,
    -1, -1, 1, Complex.I, -Complex.I, -1, -1, 1, Complex.I, -Complex.I, 1, Complex.I, 1,
    -Complex.I, Complex.I, 1, -1]

/-- Unapplied definitional expansion of `seqB30Second`. -/
theorem seqB30Second_def :
    seqB30Second =
      ![-1, -Complex.I, Complex.I, 1, -1, -1, Complex.I, -Complex.I, 1, 1, 1, -Complex.I,
        Complex.I, -1, -1, 1, Complex.I, -Complex.I, -1, -1, 1, Complex.I, -Complex.I, 1,
        Complex.I, 1, -Complex.I, Complex.I, 1, -1] := by rfl

private def codeA30Second : CodeSeq 30 :=
  ![cmI, cmI, cm1, cI, cm1, c1, cI, cm1, cI, c1, c1, cI, cI, cI, cm1,
    cI, cmI, cm1, cmI, c1, c1, cmI, cm1, cmI, cm1, c1, cI, cmI, cmI, c1]
private def codeB30Second : CodeSeq 30 :=
  ![cm1, cmI, cI, c1, cm1, cm1, cI, cmI, c1, c1, c1, cmI, cI, cm1, cm1,
    c1, cI, cmI, cm1, cm1, c1, cI, cmI, c1, cI, c1, cmI, cI, c1, cm1]
private lemma seqA30Second_eq_decode : seqA30Second = decodeSeq codeA30Second := by
  simp only [seqA30Second_def, codeA30Second, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]
private lemma seqB30Second_eq_decode : seqB30Second = decodeSeq codeB30Second := by
  simp only [seqB30Second_def, codeB30Second, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]

/-- `(seqA30Second, seqB30Second)` is a balanced quaternary Legendre pair of length `30`. -/
theorem isBalancedQuaternaryLegendrePair_seq30Second :
    IsBalancedQuaternaryLegendrePair seqA30Second seqB30Second := by
  rw [seqA30Second_eq_decode, seqB30Second_eq_decode]
  exact isBalancedQuaternaryLegendrePair_decodeSeq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Half-frequency power spectral densities
`(psd seqA30Second 15, psd seqB30Second 15) = (36, 26)`. -/
theorem psd_half_seq30Second :
    (psd seqA30Second 15, psd seqB30Second 15) = (36, 26) := by
  have hbal := isBalancedQuaternaryLegendrePair_seq30Second
  rw [seqA30Second_eq_decode, seqB30Second_eq_decode] at hbal ⊢
  exact_mod_cast psd_half_pair_decodeSeq (by decide) (by decide) (by decide) hbal (by decide)

/-- Scoped primality certificate `Nat.Prime 61` for the Legendre symbol modulo `61`. -/
scoped instance instFactPrime61 : Fact (Nat.Prime 61) := ⟨by norm_num⟩

/-- First sequence of the Jedwab–Pender length-`30` quaternary Legendre pair, defined via the
Legendre symbol modulo `61` at `2 * 4 ^ j - 1`. -/
noncomputable def seqA30JedwabPender (j : Fin 30) : ℂ :=
  ((legendreSym 61 (2 * 4 ^ j.val - 1) : ℤ) : ℂ)

/-- Unapplied definitional expansion of `seqA30JedwabPender`. -/
theorem seqA30JedwabPender_def :
    seqA30JedwabPender = fun j : Fin 30 ↦ ((legendreSym 61 (2 * 4 ^ j.val - 1) : ℤ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `seqA30JedwabPender`. -/
@[simp]
theorem seqA30JedwabPender_apply (j : Fin 30) :
    seqA30JedwabPender j = ((legendreSym 61 (2 * 4 ^ j.val - 1) : ℤ) : ℂ) := by rfl

/-- Second sequence of the Jedwab–Pender length-`30` quaternary Legendre pair, equal to `I` at
`j = 0` and the Legendre symbol modulo `61` at `4 ^ j - 1` for `j ≥ 1`. -/
noncomputable def seqB30JedwabPender (j : Fin 30) : ℂ :=
  if j.val = 0 then Complex.I else ((legendreSym 61 (4 ^ j.val - 1) : ℤ) : ℂ)

/-- Unapplied definitional expansion of `seqB30JedwabPender`. -/
theorem seqB30JedwabPender_def :
    seqB30JedwabPender = fun j : Fin 30 ↦
      if j.val = 0 then Complex.I else ((legendreSym 61 (4 ^ j.val - 1) : ℤ) : ℂ) := by rfl

/-- Pointwise evaluation of `seqB30JedwabPender`. -/
@[simp]
theorem seqB30JedwabPender_apply (j : Fin 30) :
    seqB30JedwabPender j =
      if j.val = 0 then Complex.I else ((legendreSym 61 (4 ^ j.val - 1) : ℤ) : ℂ) := by rfl

private def leg61Sign (x : ZMod 61) : ℤ := if x ^ 30 = 1 then 1 else -1

private lemma legendreSym_61_eq_leg61Sign {a : ℤ}
    (h : (a : ZMod 61) ^ 30 = 1 ∨ (a : ZMod 61) ^ 30 = -1) :
    legendreSym 61 a = leg61Sign (a : ZMod 61) := by
  have ha0 : (a : ZMod 61) ≠ 0 := by intro h0; rw [h0] at h; revert h; decide
  have hpm := legendreSym.eq_one_or_neg_one (p := 61) ha0
  have hpow : (legendreSym 61 a : ZMod 61) = (a : ZMod 61) ^ 30 := by
    simpa using legendreSym.eq_pow (p := 61) a
  have h1ne : (1 : ZMod 61) ≠ (-1 : ZMod 61) := by decide
  rcases hpm with h1 | hm1
  · rw [h1, Int.cast_one] at hpow; simp [leg61Sign, ← hpow, h1]
  · rw [hm1, Int.cast_neg, Int.cast_one] at hpow
    have hnot1 : (a : ZMod 61) ^ 30 ≠ 1 := by rw [← hpow]; exact h1ne.symm
    simp [leg61Sign, hnot1, hm1]

private def codeA30JP : CodeSeq 30 :=
  fun j ↦ (leg61Sign (2 * (4 : ZMod 61) ^ j.val - 1), 0)
private def codeB30JP : CodeSeq 30 :=
  fun j ↦ if j.val = 0 then (0, 1) else (leg61Sign ((4 : ZMod 61) ^ j.val - 1), 0)

private lemma seqA30JedwabPender_eq_decode : seqA30JedwabPender = decodeSeq codeA30JP := by
  have heuler : ∀ j : Fin 30,
      (2 * (4 : ZMod 61) ^ j.val - 1) ^ 30 = 1 ∨
        (2 * (4 : ZMod 61) ^ j.val - 1) ^ 30 = -1 := by decide
  funext j
  have hcast : ((2 * 4 ^ j.val - 1 : ℤ) : ZMod 61) = 2 * (4 : ZMod 61) ^ j.val - 1 := by
    push_cast; rfl
  have hleg := legendreSym_61_eq_leg61Sign (a := 2 * 4 ^ j.val - 1) (by rw [hcast]; exact heuler j)
  rw [seqA30JedwabPender_apply, hleg, hcast]; simp [decodeSeq, decodeCode, codeA30JP]

private lemma seqB30JedwabPender_eq_decode : seqB30JedwabPender = decodeSeq codeB30JP := by
  have heuler : ∀ j : Fin 30, j.val ≠ 0 →
      ((4 : ZMod 61) ^ j.val - 1) ^ 30 = 1 ∨
        ((4 : ZMod 61) ^ j.val - 1) ^ 30 = -1 := by decide
  funext j
  by_cases hj : j.val = 0
  · simp [seqB30JedwabPender_apply, decodeSeq, decodeCode, codeB30JP, hj]
  · have hcast : ((4 ^ j.val - 1 : ℤ) : ZMod 61) = (4 : ZMod 61) ^ j.val - 1 := by
      push_cast; rfl
    have hleg := legendreSym_61_eq_leg61Sign (a := 4 ^ j.val - 1)
      (by rw [hcast]; exact heuler j hj)
    simp [seqB30JedwabPender_apply, decodeSeq, decodeCode, codeB30JP, hj, hleg, hcast]

/-- The Jedwab–Pender pair `(seqA30JedwabPender, seqB30JedwabPender)` is a quaternary Legendre pair
of length `30`. -/
theorem isQuaternaryLegendrePair_seq30JedwabPender :
    IsQuaternaryLegendrePair seqA30JedwabPender seqB30JedwabPender := by
  rw [seqA30JedwabPender_eq_decode, seqB30JedwabPender_eq_decode]
  exact isQuaternaryLegendrePair_decodeSeq (by decide) (by decide) (by decide)

/-- Every entry of `seqA30JedwabPender` belongs to the binary alphabet `{-1, 1}`. -/
theorem mem_binaryAlphabet_seqA30JedwabPender :
    ∀ j : Fin 30, seqA30JedwabPender j ∈ binaryAlphabet := by
  intro j; rw [seqA30JedwabPender_eq_decode]
  change decodeCode (codeA30JP j) ∈ binaryAlphabet
  simp only [codeA30JP, leg61Sign]; split_ifs <;> simp [mem_binaryAlphabet_iff, decodeCode]

/-- Entry sums of the Jedwab–Pender length-`30` pair:
`seqSum seqA30JedwabPender = 0` and `seqSum seqB30JedwabPender = -1 + I`. -/
theorem seqSum_seq30JedwabPender :
    seqSum seqA30JedwabPender = 0 ∧ seqSum seqB30JedwabPender = -1 + Complex.I := by
  rw [seqA30JedwabPender_eq_decode, seqB30JedwabPender_eq_decode, seqSum_decodeSeq,
    seqSum_decodeSeq]
  have hA : codeSum codeA30JP = (0, 0) := by decide
  have hB : codeSum codeB30JP = (-1, 1) := by decide
  rw [hA, hB]; simp [decodeCode]

/-- Two sequences of length `ℓ` are equivalent up to unimodular scalar multiplication, cyclic
shift, and optional entrywise complex conjugation. -/
def IsEquivalentSeq {ℓ : ℕ} (X Y : Fin ℓ → ℂ) : Prop :=
  ∃ (u : ℂ) (t : ℕ), ‖u‖ = 1 ∧ (X = u • periodicShift Y t ∨ X = u • periodicShift (star Y) t)

/-- Unapplied definitional expansion of `IsEquivalentSeq`. -/
theorem isEquivalentSeq_def {ℓ : ℕ} (X Y : Fin ℓ → ℂ) :
    IsEquivalentSeq X Y =
      (∃ (u : ℂ) (t : ℕ), ‖u‖ = 1 ∧
        (X = u • periodicShift Y t ∨ X = u • periodicShift (star Y) t)) := by rfl

/-- Characterization of `IsEquivalentSeq`. -/
@[simp, grind =]
theorem isEquivalentSeq_iff {ℓ : ℕ} {X Y : Fin ℓ → ℂ} :
    IsEquivalentSeq X Y ↔
      ∃ (u : ℂ) (t : ℕ), ‖u‖ = 1 ∧
        (X = u • periodicShift Y t ∨ X = u • periodicShift (star Y) t) := by rfl

/-- Reflexivity of `IsEquivalentSeq`. -/
theorem IsEquivalentSeq.refl {ℓ : ℕ} (X : Fin ℓ → ℂ) : IsEquivalentSeq X X :=
  isEquivalentSeq_iff.mpr ⟨1, 0, norm_one, Or.inl (by rw [periodicShift_zero, one_smul])⟩

/-- Two sequence pairs of length `ℓ` are equivalent up to independent unimodular scalar
multiplications, cyclic shifts, entrywise complex conjugations, and swapping the two sequences. -/
def IsEquivalentPair {ℓ : ℕ} (A₁ B₁ A₂ B₂ : Fin ℓ → ℂ) : Prop :=
  (IsEquivalentSeq A₁ A₂ ∧ IsEquivalentSeq B₁ B₂) ∨
    (IsEquivalentSeq A₁ B₂ ∧ IsEquivalentSeq B₁ A₂)

/-- Unapplied definitional expansion of `IsEquivalentPair`. -/
theorem isEquivalentPair_def {ℓ : ℕ} (A₁ B₁ A₂ B₂ : Fin ℓ → ℂ) :
    IsEquivalentPair A₁ B₁ A₂ B₂ =
      ((IsEquivalentSeq A₁ A₂ ∧ IsEquivalentSeq B₁ B₂) ∨
        (IsEquivalentSeq A₁ B₂ ∧ IsEquivalentSeq B₁ A₂)) := by rfl

/-- Characterization of `IsEquivalentPair`. -/
@[simp, grind =]
theorem isEquivalentPair_iff {ℓ : ℕ} {A₁ B₁ A₂ B₂ : Fin ℓ → ℂ} :
    IsEquivalentPair A₁ B₁ A₂ B₂ ↔
      (IsEquivalentSeq A₁ A₂ ∧ IsEquivalentSeq B₁ B₂) ∨
        (IsEquivalentSeq A₁ B₂ ∧ IsEquivalentSeq B₁ A₂) := by rfl

/-- Reflexivity of `IsEquivalentPair`. -/
theorem IsEquivalentPair.refl {ℓ : ℕ} (A B : Fin ℓ → ℂ) : IsEquivalentPair A B A B :=
  isEquivalentPair_iff.mpr (Or.inl ⟨.refl A, .refl B⟩)

/-- Periodic autocorrelation magnitudes `‖paf · s‖` are invariant under `IsEquivalentSeq`. -/
theorem IsEquivalentSeq.norm_paf_eq {ℓ : ℕ} {X Y : Fin ℓ → ℂ} (h : IsEquivalentSeq X Y)
    (s : ℕ) : ‖paf X s‖ = ‖paf Y s‖ := by
  obtain ⟨u, t, hu, rfl | rfl⟩ := isEquivalentSeq_iff.mp h
  · rw [paf_smul_of_norm_eq_one hu, paf_periodicShift]
  · rw [paf_smul_of_norm_eq_one hu, paf_periodicShift, paf_conj, norm_star]

private lemma norm_decodeCode_ne_six {z : ℤ × ℤ} (h : z.1 ^ 2 + z.2 ^ 2 ≠ 36) :
    ‖decodeCode z‖ ≠ 6 := by
  intro heq
  have hsq : ‖decodeCode z‖ ^ 2 = 36 := by rw [heq]; norm_num
  rw [norm_sq_decodeCode] at hsq; exact h (by exact_mod_cast hsq)

/-- Lag-`5` autocorrelation norm separation and inequivalence of `(seqA30JedwabPender,
seqB30JedwabPender)` to both `(seqA30First, seqB30First)` and `(seqA30Second, seqB30Second)` under
unimodular scalar multiplications, cyclic shifts, complex conjugations, and pair-swapping. -/
theorem inequivalent_seq30JedwabPender :
    ‖paf seqA30JedwabPender 5‖ = 6 ∧
      ‖paf seqA30First 5‖ ≠ 6 ∧ ‖paf seqB30First 5‖ ≠ 6 ∧
      ‖paf seqA30Second 5‖ ≠ 6 ∧ ‖paf seqB30Second 5‖ ≠ 6 ∧
      ¬ IsEquivalentPair seqA30JedwabPender seqB30JedwabPender seqA30First seqB30First ∧
      ¬ IsEquivalentPair seqA30JedwabPender seqB30JedwabPender seqA30Second seqB30Second := by
  have hJP : ‖paf seqA30JedwabPender 5‖ = 6 := by
    rw [seqA30JedwabPender_eq_decode, paf_decodeSeq]
    have hc : codePaf codeA30JP 5 = (6, 0) := by decide
    rw [hc]; simp [decodeCode]
  have hA1 : ‖paf seqA30First 5‖ ≠ 6 := by
    rw [seqA30First_eq_decode, paf_decodeSeq]; exact norm_decodeCode_ne_six (by decide)
  have hB1 : ‖paf seqB30First 5‖ ≠ 6 := by
    rw [seqB30First_eq_decode, paf_decodeSeq]; exact norm_decodeCode_ne_six (by decide)
  have hA2 : ‖paf seqA30Second 5‖ ≠ 6 := by
    rw [seqA30Second_eq_decode, paf_decodeSeq]; exact norm_decodeCode_ne_six (by decide)
  have hB2 : ‖paf seqB30Second 5‖ ≠ 6 := by
    rw [seqB30Second_eq_decode, paf_decodeSeq]; exact norm_decodeCode_ne_six (by decide)
  refine ⟨hJP, hA1, hB1, hA2, hB2, fun heqv ↦ ?_, fun heqv ↦ ?_⟩
  · rcases isEquivalentPair_iff.mp heqv with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hA1 ((heq.norm_paf_eq 5).symm.trans hJP)
    · exact hB1 ((heq.norm_paf_eq 5).symm.trans hJP)
  · rcases isEquivalentPair_iff.mp heqv with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hA2 ((heq.norm_paf_eq 5).symm.trans hJP)
    · exact hB2 ((heq.norm_paf_eq 5).symm.trans hJP)

/-! ### Explicit constructions of length 32 and non-integrality at frequencies 12 and 28 -/

/-- First explicit balanced quaternary Legendre sequence `A` of length `32`. -/
def seqA32First : Fin 32 → ℂ :=
  ![-1, -Complex.I, -Complex.I, -1, Complex.I, Complex.I, -1, -1, Complex.I, Complex.I, Complex.I,
    1, -Complex.I, -Complex.I, Complex.I, Complex.I, -Complex.I, Complex.I, -Complex.I, -Complex.I,
    -Complex.I, -Complex.I, -Complex.I, 1, Complex.I, 1, -Complex.I, 1, Complex.I, Complex.I,
    -Complex.I, Complex.I]

/-- Unapplied definitional expansion of `seqA32First`. -/
theorem seqA32First_def :
    seqA32First =
      ![-1, -Complex.I, -Complex.I, -1, Complex.I, Complex.I, -1, -1, Complex.I, Complex.I,
        Complex.I, 1, -Complex.I, -Complex.I, Complex.I, Complex.I, -Complex.I, Complex.I,
        -Complex.I, -Complex.I, -Complex.I, -Complex.I, -Complex.I, 1, Complex.I, 1, -Complex.I,
        1, Complex.I, Complex.I, -Complex.I, Complex.I] := by rfl

/-- First explicit balanced quaternary Legendre sequence `B` of length `32`. -/
def seqB32First : Fin 32 → ℂ :=
  ![-1, Complex.I, -Complex.I, 1, Complex.I, -Complex.I, Complex.I, -Complex.I, -Complex.I,
    Complex.I, -Complex.I, -Complex.I, Complex.I, Complex.I, Complex.I, -Complex.I, Complex.I,
    -Complex.I, -1, 1, Complex.I, -1, Complex.I, -Complex.I, Complex.I, 1, -Complex.I, -Complex.I,
    -Complex.I, Complex.I, 1, Complex.I]

/-- Unapplied definitional expansion of `seqB32First`. -/
theorem seqB32First_def :
    seqB32First =
      ![-1, Complex.I, -Complex.I, 1, Complex.I, -Complex.I, Complex.I, -Complex.I, -Complex.I,
        Complex.I, -Complex.I, -Complex.I, Complex.I, Complex.I, Complex.I, -Complex.I, Complex.I,
        -Complex.I, -1, 1, Complex.I, -1, Complex.I, -Complex.I, Complex.I, 1, -Complex.I,
        -Complex.I, -Complex.I, Complex.I, 1, Complex.I] := by rfl

private def codeA32First : CodeSeq 32 :=
  ![cm1, cmI, cmI, cm1, cI, cI, cm1, cm1, cI, cI, cI, c1, cmI, cmI, cI, cI,
    cmI, cI, cmI, cmI, cmI, cmI, cmI, c1, cI, c1, cmI, c1, cI, cI, cmI, cI]
private def codeB32First : CodeSeq 32 :=
  ![cm1, cI, cmI, c1, cI, cmI, cI, cmI, cmI, cI, cmI, cmI, cI, cI, cI, cmI,
    cI, cmI, cm1, c1, cI, cm1, cI, cmI, cI, c1, cmI, cmI, cmI, cI, c1, cI]
private lemma seqA32First_eq_decode : seqA32First = decodeSeq codeA32First := by
  simp only [seqA32First_def, codeA32First, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]
private lemma seqB32First_eq_decode : seqB32First = decodeSeq codeB32First := by
  simp only [seqB32First_def, codeB32First, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]

/-- `(seqA32First, seqB32First)` is a balanced quaternary Legendre pair of length `32`. -/
theorem isBalancedQuaternaryLegendrePair_seq32First :
    IsBalancedQuaternaryLegendrePair seqA32First seqB32First := by
  rw [seqA32First_eq_decode, seqB32First_eq_decode]
  exact isBalancedQuaternaryLegendrePair_decodeSeq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Half-frequency power spectral densities
`(psd seqA32First 16, psd seqB32First 16) = (32, 34)`. -/
theorem psd_half_seq32First :
    (psd seqA32First 16, psd seqB32First 16) = (32, 34) := by
  have hbal := isBalancedQuaternaryLegendrePair_seq32First
  rw [seqA32First_eq_decode, seqB32First_eq_decode] at hbal ⊢
  exact_mod_cast psd_half_pair_decodeSeq (by decide) (by decide) (by decide) hbal (by decide)

/-- Second explicit balanced quaternary Legendre sequence `A` of length `32`. -/
def seqA32Second : Fin 32 → ℂ :=
  ![1, -Complex.I, Complex.I, Complex.I, -1, Complex.I, Complex.I, 1, 1, -Complex.I, -1,
    Complex.I, -1, -Complex.I, 1, 1, -1, Complex.I, -Complex.I, 1, -1, 1, -1, 1, Complex.I,
    -Complex.I, -1, Complex.I, -Complex.I, -1, -Complex.I, -Complex.I]

/-- Unapplied definitional expansion of `seqA32Second`. -/
theorem seqA32Second_def :
    seqA32Second =
      ![1, -Complex.I, Complex.I, Complex.I, -1, Complex.I, Complex.I, 1, 1, -Complex.I, -1,
        Complex.I, -1, -Complex.I, 1, 1, -1, Complex.I, -Complex.I, 1, -1, 1, -1, 1, Complex.I,
        -Complex.I, -1, Complex.I, -Complex.I, -1, -Complex.I, -Complex.I] := by rfl

/-- Second explicit balanced quaternary Legendre sequence `B` of length `32`. -/
def seqB32Second : Fin 32 → ℂ :=
  ![Complex.I, 1, 1, 1, Complex.I, 1, 1, -1, -Complex.I, -1, Complex.I, -1, -1, 1, Complex.I,
    -Complex.I, -Complex.I, -1, -1, 1, -Complex.I, -1, -Complex.I, Complex.I, -Complex.I, 1,
    Complex.I, Complex.I, -1, -1, 1, 1]

/-- Unapplied definitional expansion of `seqB32Second`. -/
theorem seqB32Second_def :
    seqB32Second =
      ![Complex.I, 1, 1, 1, Complex.I, 1, 1, -1, -Complex.I, -1, Complex.I, -1, -1, 1, Complex.I,
        -Complex.I, -Complex.I, -1, -1, 1, -Complex.I, -1, -Complex.I, Complex.I, -Complex.I, 1,
        Complex.I, Complex.I, -1, -1, 1, 1] := by rfl

private def codeA32Second : CodeSeq 32 :=
  ![c1, cmI, cI, cI, cm1, cI, cI, c1, c1, cmI, cm1, cI, cm1, cmI, c1, c1,
    cm1, cI, cmI, c1, cm1, c1, cm1, c1, cI, cmI, cm1, cI, cmI, cm1, cmI, cmI]
private def codeB32Second : CodeSeq 32 :=
  ![cI, c1, c1, c1, cI, c1, c1, cm1, cmI, cm1, cI, cm1, cm1, c1, cI, cmI,
    cmI, cm1, cm1, c1, cmI, cm1, cmI, cI, cmI, c1, cI, cI, cm1, cm1, c1, c1]
private lemma seqA32Second_eq_decode : seqA32Second = decodeSeq codeA32Second := by
  simp only [seqA32Second_def, codeA32Second, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]
private lemma seqB32Second_eq_decode : seqB32Second = decodeSeq codeB32Second := by
  simp only [seqB32Second_def, codeB32Second, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]

/-- `(seqA32Second, seqB32Second)` is a balanced quaternary Legendre pair of length `32`. -/
theorem isBalancedQuaternaryLegendrePair_seq32Second :
    IsBalancedQuaternaryLegendrePair seqA32Second seqB32Second := by
  rw [seqA32Second_eq_decode, seqB32Second_eq_decode]
  exact isBalancedQuaternaryLegendrePair_decodeSeq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Half-frequency power spectral densities
`(psd seqA32Second 16, psd seqB32Second 16) = (64, 2)`. -/
theorem psd_half_seq32Second :
    (psd seqA32Second 16, psd seqB32Second 16) = (64, 2) := by
  have hbal := isBalancedQuaternaryLegendrePair_seq32Second
  rw [seqA32Second_eq_decode, seqB32Second_eq_decode] at hbal ⊢
  exact_mod_cast psd_half_pair_decodeSeq (by decide) (by decide) (by decide) hbal (by decide)

/-- Normalized length-`32` first sequence shifted so that `normSeqA32 0 = 1`. -/
def normSeqA32 : Fin 32 → ℂ := periodicShift seqA32First 11

/-- Unapplied definitional expansion of `normSeqA32`. -/
theorem normSeqA32_def : normSeqA32 = periodicShift seqA32First 11 := by rfl

/-- Pointwise evaluation of `normSeqA32`. -/
@[simp]
theorem normSeqA32_apply (j : Fin 32) : normSeqA32 j = periodicShift seqA32First 11 j := by rfl

/-- Normalized length-`32` second sequence shifted so that `normSeqB32 0 = 1`. -/
def normSeqB32 : Fin 32 → ℂ := periodicShift seqB32First 3

/-- Unapplied definitional expansion of `normSeqB32`. -/
theorem normSeqB32_def : normSeqB32 = periodicShift seqB32First 3 := by rfl

/-- Pointwise evaluation of `normSeqB32`. -/
@[simp]
theorem normSeqB32_apply (j : Fin 32) : normSeqB32 j = periodicShift seqB32First 3 j := by rfl

private lemma psd_periodicShift_eq {ℓ : ℕ} (A : Fin ℓ → ℂ) (t s : ℕ) :
    psd (periodicShift A t) s = psd A s := by
  apply Complex.ofReal_injective
  rw [psd_eq_sum_star_paf, psd_eq_sum_star_paf]; simp only [paf_periodicShift]

private lemma seqSum_periodicShift_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (A : Fin ℓ → ℂ) (t : ℕ) :
    seqSum (periodicShift A t) = seqSum A := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  let shiftFin : Fin ℓ := ⟨t % ℓ, Nat.mod_lt t hℓ⟩
  have hshift : ∀ j : Fin ℓ, periodicShift A t j = A (j + shiftFin) := by
    intro j; rw [periodicShift_apply]; congr 1; ext; simp [shiftFin, Fin.val_add, Nat.add_mod]
  rw [seqSum_def, seqSum_def]; simp_rw [hshift]
  exact Equiv.sum_comp (Equiv.addRight shiftFin) A

private lemma isBalancedQuaternaryLegendrePair_periodicShift {ℓ : ℕ} (hℓ : 0 < ℓ)
    {A B : Fin ℓ → ℂ} (hAB : IsBalancedQuaternaryLegendrePair A B) (s t : ℕ) :
    IsBalancedQuaternaryLegendrePair (periodicShift A s) (periodicShift B t) := by
  obtain ⟨hLP, hsumA, hsumB⟩ := isBalancedQuaternaryLegendrePair_iff.mp hAB
  obtain ⟨hA, hB, hpaf⟩ := isQuaternaryLegendrePair_iff.mp hLP
  refine isBalancedQuaternaryLegendrePair_iff.mpr ⟨isQuaternaryLegendrePair_iff.mpr
    ⟨fun j ↦ by rw [periodicShift_apply]; exact hA _,
     fun j ↦ by rw [periodicShift_apply]; exact hB _,
     isLegendrePair_iff.mpr fun k hk1 hk2 ↦ ?_⟩, ?_, ?_⟩
  · rw [paf_periodicShift, paf_periodicShift]; exact isLegendrePair_iff.mp hpaf k hk1 hk2
  · rw [seqSum_periodicShift_eq hℓ, hsumA]
  · rw [seqSum_periodicShift_eq hℓ, hsumB]

private def octSplit (z : ℤ × ℤ) (r : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match r % 8 with
  | 0 => (z, (0, 0))
  | 1 => ((0, 0), z)
  | 2 => ((-z.2, z.1), (0, 0))
  | 3 => ((0, 0), (-z.2, z.1))
  | 4 => ((-z.1, -z.2), (0, 0))
  | 5 => ((0, 0), (-z.1, -z.2))
  | 6 => ((z.2, -z.1), (0, 0))
  | _ => ((0, 0), (z.2, -z.1))

private def dftOct0 (c : CodeSeq 32) (m : ℕ) : ℤ × ℤ :=
  (∑ j : Fin 32, (octSplit (c j) (j.val * m)).1.1,
    ∑ j : Fin 32, (octSplit (c j) (j.val * m)).1.2)
private def dftOct1 (c : CodeSeq 32) (m : ℕ) : ℤ × ℤ :=
  (∑ j : Fin 32, (octSplit (c j) (j.val * m)).2.1,
    ∑ j : Fin 32, (octSplit (c j) (j.val * m)).2.2)

private lemma primRoot_eight_eq :
    primRoot 8 =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [primRoot_def]
  have hexp : (2 : ℂ) * Real.pi * Complex.I / (8 : ℕ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

private lemma decodeCode_mul_primRoot_eight_fin (z : ℤ × ℤ) (r : Fin 8) :
    decodeCode z * primRoot 8 ^ r.val =
      decodeCode (octSplit z r.val).1 + decodeCode (octSplit z r.val).2 * primRoot 8 := by
  have hζ2 : primRoot 8 ^ 2 = Complex.I :=
    primRoot_pow_quarter (by decide : 0 < 8) (by decide : 4 ∣ 8)
  fin_cases r
  · simp [octSplit, decodeCode]
  · simp [octSplit, decodeCode]
  · change decodeCode z * primRoot 8 ^ 2 = _
    rw [hζ2]; simp only [octSplit, decodeCode, Int.cast_neg, Int.cast_zero]
    ring_nf; rw [Complex.I_sq]; ring
  · change decodeCode z * primRoot 8 ^ 3 = _
    rw [(by ring : primRoot 8 ^ 3 = primRoot 8 ^ 2 * primRoot 8), hζ2]
    simp only [octSplit, decodeCode, Int.cast_neg, Int.cast_zero]
    ring_nf; rw [Complex.I_sq]; ring
  · change decodeCode z * primRoot 8 ^ 4 = _
    rw [(by ring : primRoot 8 ^ 4 = (primRoot 8 ^ 2) ^ 2), hζ2, Complex.I_sq]
    simp only [octSplit, decodeCode, Int.cast_neg, Int.cast_zero]; ring
  · change decodeCode z * primRoot 8 ^ 5 = _
    rw [(by ring : primRoot 8 ^ 5 = (primRoot 8 ^ 2) ^ 2 * primRoot 8), hζ2, Complex.I_sq]
    simp only [octSplit, decodeCode, Int.cast_neg, Int.cast_zero]; ring
  · change decodeCode z * primRoot 8 ^ 6 = _
    rw [(by ring : primRoot 8 ^ 6 = (primRoot 8 ^ 2) ^ 2 * primRoot 8 ^ 2), hζ2, Complex.I_sq]
    simp only [octSplit, decodeCode, Int.cast_neg, Int.cast_zero]
    ring_nf; rw [Complex.I_sq]; ring
  · change decodeCode z * primRoot 8 ^ 7 = _
    rw [(by ring : primRoot 8 ^ 7 = (primRoot 8 ^ 2) ^ 2 * primRoot 8 ^ 2 * primRoot 8), hζ2,
      Complex.I_sq]
    simp only [octSplit, decodeCode, Int.cast_neg, Int.cast_zero]
    ring_nf; rw [Complex.I_sq]; ring

private lemma decodeCode_mul_primRoot_eight_pow (z : ℤ × ℤ) (n : ℕ) :
    decodeCode z * primRoot 8 ^ n =
      decodeCode (octSplit z n).1 + decodeCode (octSplit z n).2 * primRoot 8 := by
  have hmod : primRoot 8 ^ n = primRoot 8 ^ (n % 8) := by
    conv_lhs => rw [← Nat.div_add_mod n 8]
    rw [pow_add, pow_mul, primRoot_pow_eq_one 8, one_pow, one_mul]
  have hsplit : octSplit z n = octSplit z (n % 8) := by simp [octSplit]
  rw [hmod, hsplit]; exact decodeCode_mul_primRoot_eight_fin z ⟨n % 8, Nat.mod_lt n (by decide)⟩

private lemma dft_decodeSeq_32_four_mul (c : CodeSeq 32) (m : ℕ) :
    dft (decodeSeq c) (4 * m) =
      decodeCode (dftOct0 c m) + decodeCode (dftOct1 c m) * primRoot 8 := by
  rw [dft_def, dftWith_def]
  have hroot : primRoot 32 ^ 4 = primRoot 8 := primRoot_mul_pow 8 (by decide : 0 < 4)
  have hterm : ∀ j : Fin 32,
      decodeSeq c j * primRoot 32 ^ (j.val * (4 * m)) =
        decodeCode (octSplit (c j) (j.val * m)).1 +
          decodeCode (octSplit (c j) (j.val * m)).2 * primRoot 8 := by
    intro j
    have hpow : primRoot 32 ^ (j.val * (4 * m)) = primRoot 8 ^ (j.val * m) := by
      rw [(by ring : j.val * (4 * m) = 4 * (j.val * m)), pow_mul, hroot]
    rw [hpow]; exact decodeCode_mul_primRoot_eight_pow (c j) (j.val * m)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_decodeCode, sum_decodeCode, dftOct0, dftOct1]

private lemma norm_sq_ofReal_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have h : (x : ℂ) + (y : ℂ) * Complex.I = ⟨x, y⟩ := by apply Complex.ext <;> simp
  rw [h, Complex.normSq_mk]; ring

private lemma psd_decodeSeq_32_diag (c : CodeSeq 32) (m : ℕ) (a : ℤ)
    (hc0 : dftOct0 c m = (-7, 1)) (hc1 : dftOct1 c m = (a, a)) :
    psd (decodeSeq c) (4 * m) = 50 + 2 * (a : ℝ) * Real.sqrt 2 + 2 * (a : ℝ) ^ 2 := by
  rw [psd_eq_norm_dft_sq, dft_decodeSeq_32_four_mul, hc0, hc1, primRoot_eight_eq]
  have hlin : decodeCode (-7, 1) + decodeCode (a, a) *
      (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) =
      ((-7 : ℝ) : ℂ) + ((1 + (a : ℝ) * Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    simp only [decodeCode, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hlin, norm_sq_ofReal_add_mul_I]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (-7 : ℝ) ^ 2 + (1 + (a : ℝ) * Real.sqrt 2) ^ 2
      = 50 + 2 * (a : ℝ) * Real.sqrt 2 + (a : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
    _ = 50 + 2 * (a : ℝ) * Real.sqrt 2 + 2 * (a : ℝ) ^ 2 := by rw [hsq2]; ring

/-- On the normalized balanced quaternary Legendre pair `(normSeqA32, normSeqB32)` of length `32`
(`normSeqA32 0 = 1`, `normSeqB32 0 = 1`), `psd normSeqB32 12 = 58 + 4√2` and
`psd normSeqB32 28 = 58 - 4√2` are both non-integral, while their product equals
`56 ^ 2 + 14 ^ 2 = 3332`. -/
theorem erratum_psd_twelve_twenty_eight_not_int :
    IsBalancedQuaternaryLegendrePair normSeqA32 normSeqB32 ∧
      normSeqA32 0 = 1 ∧
      normSeqB32 0 = 1 ∧
      psd normSeqB32 12 = 58 + 4 * Real.sqrt 2 ∧
      psd normSeqB32 28 = 58 - 4 * Real.sqrt 2 ∧
      (∀ m : ℤ, psd normSeqB32 12 ≠ (m : ℝ)) ∧
      (∀ m : ℤ, psd normSeqB32 28 ≠ (m : ℝ)) ∧
      psd normSeqB32 12 * psd normSeqB32 28 = ((56 ^ 2 + 14 ^ 2 : ℕ) : ℝ) := by
  have hbal : IsBalancedQuaternaryLegendrePair normSeqA32 normSeqB32 :=
    isBalancedQuaternaryLegendrePair_periodicShift (by decide : 0 < 32)
      isBalancedQuaternaryLegendrePair_seq32First 11 3
  have hA0 : normSeqA32 0 = 1 := by
    rw [normSeqA32_apply, periodicShift_apply, seqA32First_eq_decode]
    have hc : codeA32First ⟨(0 + 11) % 32, by decide⟩ = c1 := by decide
    change decodeCode (codeA32First ⟨(0 + 11) % 32, by decide⟩) = 1
    rw [hc, decodeCode_one]
  have hB0 : normSeqB32 0 = 1 := by
    rw [normSeqB32_apply, periodicShift_apply, seqB32First_eq_decode]
    have hc : codeB32First ⟨(0 + 3) % 32, by decide⟩ = c1 := by decide
    change decodeCode (codeB32First ⟨(0 + 3) % 32, by decide⟩) = 1
    rw [hc, decodeCode_one]
  have hpsd12 : psd normSeqB32 12 = 58 + 4 * Real.sqrt 2 := by
    rw [normSeqB32_def, psd_periodicShift_eq, seqB32First_eq_decode]
    have h := psd_decodeSeq_32_diag codeB32First 3 2 (by decide) (by decide)
    change psd (decodeSeq codeB32First) (4 * 3) = _; rw [h]; push_cast; ring
  have hpsd28 : psd normSeqB32 28 = 58 - 4 * Real.sqrt 2 := by
    rw [normSeqB32_def, psd_periodicShift_eq, seqB32First_eq_decode]
    have h := psd_decodeSeq_32_diag codeB32First 7 (-2) (by decide) (by decide)
    change psd (decodeSeq codeB32First) (4 * 7) = _; rw [h]; push_cast; ring
  have hprod : psd normSeqB32 12 * psd normSeqB32 28 = ((56 ^ 2 + 14 ^ 2 : ℕ) : ℝ) := by
    rw [hpsd12, hpsd28]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (58 + 4 * Real.sqrt 2) * (58 - 4 * Real.sqrt 2)
        = 58 ^ 2 - 16 * Real.sqrt 2 ^ 2 := by ring
      _ = ((56 ^ 2 + 14 ^ 2 : ℕ) : ℝ) := by rw [hsq2]; norm_num
  refine ⟨hbal, hA0, hB0, hpsd12, hpsd28, fun m h ↦ ?_, fun m h ↦ ?_, hprod⟩
  · rw [hpsd12] at h
    exact irrational_sqrt_two.ne_rat (((m - 58 : ℤ) : ℚ) / 4) (by push_cast; linarith)
  · rw [hpsd28] at h
    exact irrational_sqrt_two.ne_rat (((58 - m : ℤ) : ℚ) / 4) (by push_cast; linarith)

/-! ### Explicit construction of length 34 -/

/-- Explicit balanced quaternary Legendre sequence `A` of length `34`. -/
def seqA34 : Fin 34 → ℂ :=
  ![-1, Complex.I, -1, -1, -Complex.I, 1, 1, Complex.I, 1, Complex.I, -Complex.I, -Complex.I,
    Complex.I, -Complex.I, -Complex.I, -Complex.I, -Complex.I, -1, 1, 1, Complex.I, -Complex.I,
    -Complex.I, Complex.I, -Complex.I, Complex.I, -Complex.I, Complex.I, Complex.I, Complex.I,
    -1, Complex.I, Complex.I, -Complex.I]

/-- Unapplied definitional expansion of `seqA34`. -/
theorem seqA34_def :
    seqA34 =
      ![-1, Complex.I, -1, -1, -Complex.I, 1, 1, Complex.I, 1, Complex.I, -Complex.I, -Complex.I,
        Complex.I, -Complex.I, -Complex.I, -Complex.I, -Complex.I, -1, 1, 1, Complex.I,
        -Complex.I, -Complex.I, Complex.I, -Complex.I, Complex.I, -Complex.I, Complex.I,
        Complex.I, Complex.I, -1, Complex.I, Complex.I, -Complex.I] := by rfl

/-- Explicit balanced quaternary Legendre sequence `B` of length `34`. -/
def seqB34 : Fin 34 → ℂ :=
  ![-1, -Complex.I, -1, Complex.I, 1, Complex.I, Complex.I, -Complex.I, -1, -Complex.I,
    Complex.I, 1, 1, -Complex.I, -Complex.I, Complex.I, -1, Complex.I, -Complex.I, 1, Complex.I,
    Complex.I, -Complex.I, -1, Complex.I, Complex.I, -Complex.I, Complex.I, -Complex.I, 1, 1,
    -Complex.I, -Complex.I, Complex.I]

/-- Unapplied definitional expansion of `seqB34`. -/
theorem seqB34_def :
    seqB34 =
      ![-1, -Complex.I, -1, Complex.I, 1, Complex.I, Complex.I, -Complex.I, -1, -Complex.I,
        Complex.I, 1, 1, -Complex.I, -Complex.I, Complex.I, -1, Complex.I, -Complex.I, 1,
        Complex.I, Complex.I, -Complex.I, -1, Complex.I, Complex.I, -Complex.I, Complex.I,
        -Complex.I, 1, 1, -Complex.I, -Complex.I, Complex.I] := by rfl

private def codeA34 : CodeSeq 34 :=
  ![cm1, cI, cm1, cm1, cmI, c1, c1, cI, c1, cI, cmI, cmI, cI, cmI, cmI, cmI, cmI,
    cm1, c1, c1, cI, cmI, cmI, cI, cmI, cI, cmI, cI, cI, cI, cm1, cI, cI, cmI]
private def codeB34 : CodeSeq 34 :=
  ![cm1, cmI, cm1, cI, c1, cI, cI, cmI, cm1, cmI, cI, c1, c1, cmI, cmI, cI, cm1,
    cI, cmI, c1, cI, cI, cmI, cm1, cI, cI, cmI, cI, cmI, c1, c1, cmI, cmI, cI]
private lemma seqA34_eq_decode : seqA34 = decodeSeq codeA34 := by
  simp only [seqA34_def, codeA34, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]
private lemma seqB34_eq_decode : seqB34 = decodeSeq codeB34 := by
  simp only [seqB34_def, codeB34, decodeSeq_vecCons, decodeSeq_vecEmpty,
    decodeCode_one, decodeCode_neg_one, decodeCode_I, decodeCode_neg_I]

/-- `(seqA34, seqB34)` is a balanced quaternary Legendre pair of length `34`. -/
theorem isBalancedQuaternaryLegendrePair_seq34 :
    IsBalancedQuaternaryLegendrePair seqA34 seqB34 := by
  rw [seqA34_eq_decode, seqB34_eq_decode]
  exact isBalancedQuaternaryLegendrePair_decodeSeq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Even-indexed subsequence sums `(evenSubseqSum seqA34, evenSubseqSum seqB34) =
(-3 * I, -1 - 2 * I)`. -/
theorem evenSubseqSum_seq34 :
    (evenSubseqSum seqA34, evenSubseqSum seqB34) = (-3 * Complex.I, -1 - 2 * Complex.I) := by
  rw [seqA34_eq_decode, seqB34_eq_decode, evenSubseqSum_decodeSeq, evenSubseqSum_decodeSeq]
  have hevA : codeEvenSum codeA34 = (0, -3) := by decide
  have hevB : codeEvenSum codeB34 = (-1, -2) := by decide
  rw [hevA, hevB]
  exact Prod.ext (by simp [decodeCode]) (by simp [decodeCode]; ring)

/-- Half-frequency power spectral densities `(psd seqA34 17, psd seqB34 17) = (36, 34)`. -/
theorem psd_half_seq34 :
    (psd seqA34 17, psd seqB34 17) = (36, 34) := by
  have hbal := isBalancedQuaternaryLegendrePair_seq34
  rw [seqA34_eq_decode, seqB34_eq_decode] at hbal ⊢
  exact_mod_cast psd_half_pair_decodeSeq (by decide) (by decide) (by decide) hbal (by decide)

end Papers.arxiv_2408_16318
