module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Jedwab, Thomas Pender, "Two
   constructions of quaternary Legendre pairs of even length", arXiv:2408.08472,
   https://arxiv.org/abs/2408.08472, DOI: https://doi.org/10.5070/c65265417. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LegendrePair.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import «Papers».arxiv_2408_08472.GoethalsSeidelMatrices

import Mathlib.RingTheory.AdjoinRoot

/-!
# Goethals–Seidel Complementary Ternary Sequences from Quadratic Extensions

Formalization of the Goethals–Seidel construction of symmetric complementary ternary sequences of
length $(1 + q) / 2$ for prime powers $q \equiv 1 \pmod{4}$ via the commuting $2 \times 2$
operators $V, W$ over $\mathrm{GF}(q)$ (`Papers.«arxiv-2408.08472».GoethalsSeidelMatrices`),
together with the $q = 25$ length-$13$ worked example (`arXiv:2408.08472`):

1. **Goethals–Seidel sequences (`gsSeqA`, `gsSeqB`, `isTernarySeq_gsSeqA`,
   `isTernarySeq_gsSeqB`, `isSymmetricSeq_gsSeqA`, `isSymmetricSeq_gsSeqB`,
   `gsSeqA_zero_eq_zero`, `gsSeqA_ne_zero`, `gsSeqB_ne_zero`,
   `isComplementaryPair_gsSeq`)**: symmetry, ternary alphabet, unique zero at $a_0$, and zero
   periodic autocorrelation sum via projective slope bijection onto $\mathrm{GF}(q)$.
2. **Prime-power existence (`res_gs_of_isPrimePow`)**: construction of a quadratic extension
   $\mathrm{GF}(q^2) / \mathrm{GF}(q)$ for every prime power $q \equiv 1 \pmod{4}$ yielding
   symmetric complementary ternary sequences of length $(1 + q) / 2$.
3. **Length-$13$ worked example (`exGSSeqA`, `exGSSeqB`, `ex_gs_sequences`)**: explicit
   symmetric complementary ternary sequences of length $13$ for $q = 25$.

## Source correspondence

`main.tex` (Section 4.2, `\label{subsec:gs}`, lines 636–1000):
- `\eqref{eq: GS sequences}` & `\label{res:gs}` (lines 642–646, 717–822): `gsSeqA`, `gsSeqB`,
  `isTernarySeq_gsSeqA`, `isTernarySeq_gsSeqB`, `isSymmetricSeq_gsSeqA`,
  `isSymmetricSeq_gsSeqB`, `gsSeqA_zero_eq_zero`, `gsSeqA_ne_zero`, `gsSeqB_ne_zero`,
  `isComplementaryPair_gsSeq`, `res_gs_of_isPrimePow`.
- `\label{ex: GS sequences}` (lines 824–965): `exGSSeqA`, `exGSSeqB`, `ex_gs_sequences`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08472

open scoped Matrix

private lemma ringChar_ne_two_of_odd {K : Type*} [Field K] [Fintype K]
    (hq : Odd (Fintype.card K)) : ringChar K ≠ 2 := by
  rw [ne_eq, FiniteField.even_card_iff_char_two]
  obtain ⟨m, hm⟩ := hq
  omega

private def colDet {R : Type*} [CommRing R] (u v : Fin 2 → R) : R :=
  (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then u i else v i).det

private lemma colDet_eq {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    colDet u v = u 0 * v 1 - v 0 * u 1 := by
  simp [colDet, Matrix.det_fin_two]

private lemma colDet_smul_right {R : Type*} [CommRing R] (u v : Fin 2 → R) (c : R) :
    colDet u (c • v) = c * colDet u v := by
  simp only [colDet_eq, Pi.smul_apply, smul_eq_mul]
  ring

private lemma colDet_mulVec_mulVec {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) :
    colDet (M *ᵥ u) (M *ᵥ v) = M.det * colDet u v := by
  simp only [colDet_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-! ### 3. Goethals–Seidel Sequences `\eqref{eq: GS sequences}` and Result `\label{res:gs}` -/

section Sequences

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]

variable (K E) in
/-- The first Goethals–Seidel sequence `a : Fin ((1 + q) / 2) → ℂ` defined by
$a_k = \chi(\det(x, V^k x))$ where $x = (1, 0)^{\mathsf{T}}$ and $\chi$ is the quadratic
character of `K`. -/
noncomputable def gsSeqA (g : Eˣ) : Fin ((1 + Fintype.card K) / 2) → ℂ :=
  fun k ↦ (quadraticChar K
    ((Matrix.of fun i (j : Fin 2) ↦
      if j = 0 then (![1, 0] : Fin 2 → K) i
      else (gsMatV K E g ^ k.val *ᵥ (![1, 0] : Fin 2 → K)) i).det) : ℂ)

variable (K E) in
/-- The second Goethals–Seidel sequence `b : Fin ((1 + q) / 2) → ℂ` defined by
$b_k = \chi(\det(x, V^k W x))$ where $x = (1, 0)^{\mathsf{T}}$ and $\chi$ is the quadratic
character of `K`. -/
noncomputable def gsSeqB (g : Eˣ) : Fin ((1 + Fintype.card K) / 2) → ℂ :=
  fun k ↦ (quadraticChar K
    ((Matrix.of fun i (j : Fin 2) ↦
      if j = 0 then (![1, 0] : Fin 2 → K) i
      else ((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) i).det) : ℂ)
private lemma isTernarySeq_intCast_quadraticChar (f : Fin ((1 + Fintype.card K) / 2) → K) :
    Combinatorics.IsTernarySeq
      (fun k : Fin ((1 + Fintype.card K) / 2) ↦ (quadraticChar K (f k) : ℂ)) := by
  intro k
  by_cases hfk : f k = 0
  · right; left; simp [hfk]
  · rcases quadraticChar_dichotomy hfk with h1 | hm1
    · left; simp [h1]
    · right; right; simp [hm1]

omit [Algebra.IsQuadraticExtension K E] in
variable (K) in
/-- The sequence `gsSeqA K E g` is ternary (`{1, 0, -1}`). -/
theorem isTernarySeq_gsSeqA (g : Eˣ) : Combinatorics.IsTernarySeq (gsSeqA K E g) :=
  isTernarySeq_intCast_quadraticChar _

omit [Algebra.IsQuadraticExtension K E] in
variable (K) in
/-- The sequence `gsSeqB K E g` is ternary (`{1, 0, -1}`). -/
theorem isTernarySeq_gsSeqB (g : Eˣ) : Combinatorics.IsTernarySeq (gsSeqB K E g) :=
  isTernarySeq_intCast_quadraticChar _
private lemma quadraticChar_neg_one_of_mod_four_eq_one (hq1 : Fintype.card K % 4 = 1) :
    quadraticChar K (-1 : K) = 1 := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hK : ringChar K ≠ 2 := ringChar_ne_two_of_odd hq
  have hneg1_ne : (-1 : K) ≠ 0 := by simp
  rw [quadraticChar_one_iff_isSquare hneg1_ne, FiniteField.isSquare_iff hK hneg1_ne]
  have heven : Fintype.card K / 2 = 2 * (Fintype.card K / 4) := by omega
  rw [heven, pow_mul, neg_one_sq, one_pow]

omit [DecidableEq K] in
private lemma gsMatV_neg_zpow_apply (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    gsMatVZPow K E g (-k) =
      Matrix.of fun i (j : Fin 2) ↦
        match i, j with
        | 0, 0 => (gsMatVZPow K E g k) 0 0
        | 0, 1 => -((gsMatVZPow K E g k) 0 1)
        | 1, 0 => -((gsMatVZPow K E g k) 1 0)
        | 1, 1 => (gsMatVZPow K E g k) 1 1 := by
  ext i j
  apply (algebraMap K E).injective
  have h1 := congrFun (congrFun (gsMatV_zpow (K := K) hq hg (-k)) i) j
  have h2 := congrFun (congrFun (gsMatV_zpow (K := K) hq hg k) i) j
  have he1 : -k * ((Fintype.card K : ℤ) - 1) = k * (1 - (Fintype.card K : ℤ)) := by ring
  have he2 : -k * (1 - (Fintype.card K : ℤ)) = k * ((Fintype.card K : ℤ) - 1) := by ring
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      map_neg] at h1 h2 ⊢ <;>
    rw [h1, h2, he1, he2]
  · rw [add_comm]
  · ring
  · ring
  · rw [add_comm]

variable (K) in
/-- When `q ≡ 1 (mod 4)`, `gsSeqA K E g` is symmetric (`a (-k) = a k`). -/
theorem isSymmetricSeq_gsSeqA (hq1 : Fintype.card K % 4 = 1) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    Combinatorics.IsSymmetricSeq (gsSeqA K E g) := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  rw [Combinatorics.isSymmetricSeq_iff_nat]
  intro k hk
  let N := (1 + Fintype.card K) / 2
  have hsub : ((N - k.val : ℕ) : ℤ) = (N : ℤ) - (k.val : ℤ) := Nat.cast_sub k.isLt.le
  have hVpow : gsMatV K E g ^ (N - k.val) = -(gsMatVZPow K E g (-(k.val : ℤ))) := by
    rw [← gsMatVZPow_natCast, hsub, sub_eq_add_neg,
      ← gsMatVZPow_add (K := K) hq hg (N : ℤ) (-(k.val : ℤ)), gsMatVZPow_natCast,
      gsMatV_pow_half (K := K) hq hg, neg_one_mul]
  have hneg := gsMatV_neg_zpow_apply (K := K) hq hg (k.val : ℤ)
  have hentry : (gsMatV K E g ^ (N - k.val) *ᵥ (![1, 0] : Fin 2 → K)) 1 =
      (gsMatV K E g ^ k.val *ᵥ (![1, 0] : Fin 2 → K)) 1 := by
    rw [hVpow, hneg]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gsMatVZPow_natCast]
  simp only [gsSeqA, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_zero, sub_zero]
  rw [hentry]

variable (K) in
/-- When `q ≡ 1 (mod 4)`, `gsSeqB K E g` is symmetric (`b (-k) = b k`). -/
theorem isSymmetricSeq_gsSeqB (hq1 : Fintype.card K % 4 = 1) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    Combinatorics.IsSymmetricSeq (gsSeqB K E g) := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  rw [Combinatorics.isSymmetricSeq_iff_nat]
  intro k hk
  let N := (1 + Fintype.card K) / 2
  have hsub : ((N - k.val : ℕ) : ℤ) = (N : ℤ) - (k.val : ℤ) := Nat.cast_sub k.isLt.le
  have hVpow : gsMatV K E g ^ (N - k.val) = -(gsMatVZPow K E g (-(k.val : ℤ))) := by
    rw [← gsMatVZPow_natCast, hsub, sub_eq_add_neg,
      ← gsMatVZPow_add (K := K) hq hg (N : ℤ) (-(k.val : ℤ)), gsMatVZPow_natCast,
      gsMatV_pow_half (K := K) hq hg, neg_one_mul]
  have hneg := gsMatV_neg_zpow_apply (K := K) hq hg (k.val : ℤ)
  have hentry : ((gsMatV K E g ^ (N - k.val) * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) 1 =
      -(((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) 1) := by
    rw [hVpow, Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply, hneg]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, gsMatW,
      gsMatVZPow_natCast]
  simp only [gsSeqB, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_zero, sub_zero]
  rw [hentry, show -((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) 1 =
    (-1 : K) * ((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) 1 by ring,
    map_mul, quadraticChar_neg_one_of_mod_four_eq_one hq1, one_mul]

omit [Algebra.IsQuadraticExtension K E] in
variable (K) in
/-- The initial entry `gsSeqA K E g 0` equals `0`. -/
theorem gsSeqA_zero_eq_zero (_hq : Odd (Fintype.card K)) (g : Eˣ)
    [NeZero ((1 + Fintype.card K) / 2)] :
    gsSeqA K E g 0 = 0 := by
  simp [gsSeqA, Matrix.det_fin_two]

variable (K) in
/-- When `q ≡ 1 (mod 4)`, every non-initial entry `gsSeqA K E g k` (`k.val ≠ 0`) is nonzero. -/
theorem gsSeqA_ne_zero (hq1 : Fintype.card K % 4 = 1) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : Fin ((1 + Fintype.card K) / 2))
    (hk : k.val ≠ 0) :
    gsSeqA K E g k ≠ 0 := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have h2N : (1 + Fintype.card K) / 2 < 1 + Fintype.card K := by obtain ⟨m, hm⟩ := hq; omega
  have hposN : 0 < (1 + Fintype.card K) / 2 := by obtain ⟨m, hm⟩ := hq; omega
  simp only [gsSeqA, ne_eq, Int.cast_eq_zero, quadraticChar_eq_zero_iff]
  intro hdet
  have h1 : (gsMatV K E g ^ k.val *ᵥ (![1, 0] : Fin 2 → K)) 1 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  let ik : Fin (1 + Fintype.card K) := ⟨k.val, lt_trans k.isLt h2N⟩
  have heq : gsVec K E g ik =
      ((gsMatV K E g ^ k.val *ᵥ (![1, 0] : Fin 2 → K)) 0) • gsVec K E g 0 := by
    ext i
    fin_cases i
    · simp [gsVec, ik, k.isLt, hposN]
    · simp [gsVec, ik, k.isLt, hposN, h1]
  have hik0 := gs_no2scalar_of_mod_four_eq_one (K := K) hq1 hg heq
  exact hk (congrArg Fin.val hik0)

variable (K) in
/-- When `q ≡ 1 (mod 4)`, every entry `gsSeqB K E g k` is nonzero. -/
theorem gsSeqB_ne_zero (hq1 : Fintype.card K % 4 = 1) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : Fin ((1 + Fintype.card K) / 2)) :
    gsSeqB K E g k ≠ 0 := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hsum : (1 + Fintype.card K) / 2 + (1 + Fintype.card K) / 2 = 1 + Fintype.card K := by
    obtain ⟨m, hm⟩ := hq; omega
  have hposN : 0 < (1 + Fintype.card K) / 2 := by obtain ⟨m, hm⟩ := hq; omega
  simp only [gsSeqB, ne_eq, Int.cast_eq_zero, quadraticChar_eq_zero_iff]
  intro hdet
  have h1 : ((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) 1 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  let ik : Fin (1 + Fintype.card K) := ⟨(1 + Fintype.card K) / 2 + k.val, by omega⟩
  have hnotlt : ¬ ik.val < (1 + Fintype.card K) / 2 := by simp [ik]
  have hsub : ik.val - (1 + Fintype.card K) / 2 = k.val := by simp [ik]
  have heq : gsVec K E g ik =
      (((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) 0) • gsVec K E g 0 := by
    ext i
    fin_cases i
    · simp [gsVec, ik, hnotlt, hsub, hposN]
    · simp [gsVec, ik, hnotlt, hsub, hposN, h1]
  have hik0 := gs_no2scalar_of_mod_four_eq_one (K := K) hq1 hg heq
  have hval := congrArg Fin.val hik0
  simp [ik] at hval

variable (K) in
/-- **Complementarity of Goethals–Seidel sequences**: when `q ≡ 1 (mod 4)`, `(gsSeqA K E g,
gsSeqB K E g)` is a periodic complementary pair (`R_a(u) + R_b(u) = 0` for all `u.val ≠ 0`). -/
theorem isComplementaryPair_gsSeq (hq1 : Fintype.card K % 4 = 1) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    Combinatorics.IsComplementaryPair (gsSeqA K E g) (gsSeqB K E g) := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hK : ringChar K ≠ 2 := ringChar_ne_two_of_odd hq
  have hneg1 : quadraticChar K (-1 : K) = 1 := quadraticChar_neg_one_of_mod_four_eq_one hq1
  set N := (1 + Fintype.card K) / 2
  have h2N : N + N = 1 + Fintype.card K := by obtain ⟨m, hm⟩ := hq; omega
  have hVhalf : gsMatV K E g ^ N = -1 := gsMatV_pow_half (K := K) hq hg
  rw [Combinatorics.isComplementaryPair_iff]
  intro u hu
  let x : Fin 2 → K := ![1, 0]
  have hstep (k : Fin N) (M : Matrix (Fin 2) (Fin 2) K) :
      quadraticChar K (colDet x ((gsMatV K E g ^ (k + u).val * M) *ᵥ x)) =
        quadraticChar K (colDet (gsMatVZPow K E g (-(u.val : ℤ)) *ᵥ x)
          ((gsMatV K E g ^ k.val * M) *ᵥ x)) := by
    have hVku : quadraticChar K (colDet x ((gsMatV K E g ^ (k + u).val * M) *ᵥ x)) =
        quadraticChar K (colDet x ((gsMatV K E g ^ (k.val + u.val) * M) *ᵥ x)) := by
      rw [Fin.val_add]
      by_cases hlt : k.val + u.val < N
      · rw [Nat.mod_eq_of_lt hlt]
      · have hlt2 : k.val + u.val - N < N := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
        have hpow_sub : gsMatV K E g ^ (k.val + u.val) =
            -(gsMatV K E g ^ (k.val + u.val - N)) := by
          have heq : k.val + u.val = N + (k.val + u.val - N) := by omega
          conv_lhs => rw [heq, pow_add, hVhalf, neg_one_mul]
        rw [hpow_sub, Matrix.neg_mul, Matrix.neg_mulVec,
          show -((gsMatV K E g ^ (k.val + u.val - N) * M) *ᵥ x) =
            (-1 : K) • ((gsMatV K E g ^ (k.val + u.val - N) * M) *ᵥ x) by ext i; simp,
          colDet_smul_right, map_mul, hneg1, one_mul]
    rw [hVku]
    have hdet_inv : (gsMatVZPow K E g (-(u.val : ℤ))).det = 1 :=
      det_gsMatVZPow (K := K) hq hg (-(u.val : ℤ))
    have hmul : gsMatVZPow K E g (-(u.val : ℤ)) *ᵥ ((gsMatV K E g ^ (k.val + u.val) * M) *ᵥ x) =
        (gsMatV K E g ^ k.val * M) *ᵥ x := by
      rw [Matrix.mulVec_mulVec, ← gsMatVZPow_natCast, ← Matrix.mul_assoc,
        gsMatVZPow_add (K := K) hq hg]
      have hexp : -(u.val : ℤ) + ((k.val + u.val : ℕ) : ℤ) = (k.val : ℤ) := by push_cast; ring
      rw [hexp, gsMatVZPow_natCast]
    have hcd := colDet_mulVec_mulVec (gsMatVZPow K E g (-(u.val : ℤ))) x
      ((gsMatV K E g ^ (k.val + u.val) * M) *ᵥ x)
    rw [hdet_inv, one_mul, hmul] at hcd
    rw [hcd]
  have hsum_int : (∑ k : Fin N,
      (quadraticChar K (colDet x (gsMatV K E g ^ k.val *ᵥ x)) *
          quadraticChar K (colDet x (gsMatV K E g ^ (k + u).val *ᵥ x)) +
        quadraticChar K (colDet x ((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ x)) *
          quadraticChar K (colDet x ((gsMatV K E g ^ (k + u).val * gsMatW K E g) *ᵥ x)))) = 0 := by
    have hcongr : ∀ k : Fin N,
        quadraticChar K (colDet x (gsMatV K E g ^ k.val *ᵥ x)) *
            quadraticChar K (colDet x (gsMatV K E g ^ (k + u).val *ᵥ x)) +
          quadraticChar K (colDet x ((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ x)) *
            quadraticChar K (colDet x ((gsMatV K E g ^ (k + u).val * gsMatW K E g) *ᵥ x)) =
        quadraticChar K (colDet x (gsVec K E g ⟨k.val, by omega⟩)) *
            quadraticChar K (colDet (gsMatVZPow K E g (-(u.val : ℤ)) *ᵥ x)
              (gsVec K E g ⟨k.val, by omega⟩)) +
          quadraticChar K (colDet x (gsVec K E g ⟨N + k.val, by omega⟩)) *
            quadraticChar K (colDet (gsMatVZPow K E g (-(u.val : ℤ)) *ᵥ x)
              (gsVec K E g ⟨N + k.val, by omega⟩)) := by
      intro k
      have hs1 := hstep k 1
      have hsW := hstep k (gsMatW K E g)
      simp only [Matrix.mul_one] at hs1
      rw [hs1, hsW]
      have hvec1 : gsVec K E g ⟨k.val, by omega⟩ = gsMatV K E g ^ k.val *ᵥ x := by
        simp [gsVec, N, k.isLt, x]
      have hvec2 : gsVec K E g ⟨N + k.val, by omega⟩ =
          (gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ x := by
        have hnotlt : ¬ N + k.val < N := by omega
        simp [gsVec, N, hnotlt, x]
      rw [hvec1, hvec2]
    simp_rw [hcongr]
    let f : Fin (1 + Fintype.card K) → ℤ := fun j ↦
      quadraticChar K (colDet x (gsVec K E g j)) *
        quadraticChar K (colDet (gsMatVZPow K E g (-(u.val : ℤ)) *ᵥ x) (gsVec K E g j))
    have hsplit : (∑ k : Fin N, (f ⟨k.val, by omega⟩ + f ⟨N + k.val, by omega⟩)) =
        ∑ j : Fin (1 + Fintype.card K), f j := by
      rw [Finset.sum_add_distrib]
      let e : Fin N ⊕ Fin N ≃ Fin (1 + Fintype.card K) :=
        finSumFinEquiv.trans (finCongr h2N)
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finCongr_apply]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [hsplit,
      ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (1 + Fintype.card K)))]
    have hposN : 0 < N := by omega
    have hf0 : f 0 = 0 := by
      have hv0 : gsVec K E g 0 = x := by simp [gsVec, N, hposN, x]
      simp [f, hv0, colDet_eq]
    rw [hf0, zero_add]
    have hbeta_ne : ∀ j : Fin (1 + Fintype.card K), j ≠ 0 → gsVec K E g j 1 ≠ 0 := by
      intro j hj h0
      have heq : gsVec K E g j = (gsVec K E g j 0) • gsVec K E g 0 := by
        ext i
        fin_cases i
        · simp [gsVec, N, hposN]
        · simpa [gsVec, N, hposN] using h0
      exact hj (gs_no2scalar_of_mod_four_eq_one (K := K) hq1 hg heq)
    let J := {j : Fin (1 + Fintype.card K) // j ≠ 0}
    let γ : J → K := fun j ↦ gsVec K E g j.1 0 / gsVec K E g j.1 1
    have hγ_inj : Function.Injective γ := by
      intro j₁ j₂ hγ
      have hb₁ : gsVec K E g j₁.1 1 ≠ 0 := hbeta_ne j₁.1 j₁.2
      have hb₂ : gsVec K E g j₂.1 1 ≠ 0 := hbeta_ne j₂.1 j₂.2
      have ha_eq : gsVec K E g j₁.1 0 =
          (gsVec K E g j₁.1 1 / gsVec K E g j₂.1 1) * gsVec K E g j₂.1 0 := by
        have hmul := congrArg (· * gsVec K E g j₁.1 1) hγ
        simp only [γ] at hmul
        rw [div_mul_cancel₀ _ hb₁] at hmul
        rw [hmul]
        field_simp
      have hvec_eq : gsVec K E g j₁.1 =
          (gsVec K E g j₁.1 1 / gsVec K E g j₂.1 1) • gsVec K E g j₂.1 := by
        ext i
        fin_cases i
        · exact ha_eq
        · simp [div_mul_cancel₀ _ hb₂]
      exact Subtype.ext (gs_no2scalar_of_mod_four_eq_one (K := K) hq1 hg hvec_eq)
    have hcardJ : Fintype.card J = Fintype.card K := by
      simp [J, Fintype.card_subtype_compl, Fintype.card_unique]
    have hγ_bij : Function.Bijective γ :=
      (Fintype.bijective_iff_injective_and_card γ).mpr ⟨hγ_inj, hcardJ⟩
    let v : Fin 2 → K := gsMatVZPow K E g (-(u.val : ℤ)) *ᵥ x
    have hv1 : v 1 ≠ 0 := by
      have hsub_lt : N - u.val < N := by omega
      have hsub_pos : 0 < N - u.val := by omega
      have hVneg : gsMatVZPow K E g (-(u.val : ℤ)) = -(gsMatV K E g ^ (N - u.val)) := by
        have h1 : (-(gsMatV K E g ^ (N - u.val))) * gsMatV K E g ^ u.val = 1 := by
          rw [Matrix.neg_mul, ← pow_add, show N - u.val + u.val = N by omega, hVhalf, neg_neg]
        have h2 : gsMatVZPow K E g (-(u.val : ℤ)) * gsMatV K E g ^ u.val = 1 := by
          rw [← gsMatVZPow_natCast, gsMatVZPow_add (K := K) hq hg, neg_add_cancel,
            gsMatVZPow_zero (K := K) hq hg]
        have h2' : gsMatV K E g ^ u.val * gsMatVZPow K E g (-(u.val : ℤ)) = 1 := by
          rw [← gsMatVZPow_natCast, gsMatVZPow_add (K := K) hq hg, add_neg_cancel,
            gsMatVZPow_zero (K := K) hq hg]
        have h3 := congrArg (· * gsMatVZPow K E g (-(u.val : ℤ))) (h2.trans h1.symm)
        rwa [h2, one_mul, Matrix.mul_assoc, h2', Matrix.mul_one] at h3
      let j₀ : Fin (1 + Fintype.card K) := ⟨N - u.val, by omega⟩
      have hj₀_ne : j₀ ≠ 0 := Fin.ne_of_val_ne (by simp [j₀]; omega)
      have hv_eq : v = -(gsVec K E g j₀) := by
        simp [v, hVneg, gsVec, N, j₀, hsub_lt, x, Matrix.neg_mulVec]
      rw [hv_eq, Pi.neg_apply, neg_ne_zero]
      exact hbeta_ne j₀ hj₀_ne
    have hsum_J : ∑ j ∈ Finset.univ.erase (0 : Fin (1 + Fintype.card K)), f j =
        ∑ j : J, f j.1 := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : Fin (1 + Fintype.card K))) f]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ ?_) _ _ (fun _ ↦ rfl)
      simp
    rw [hsum_J]
    have hsub_eq : ∑ j : J, f j.1 = ∑ j : J, quadraticChar K (v 0 - v 1 * γ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hb : gsVec K E g j.1 1 ≠ 0 := hbeta_ne j.1 j.2
      have ha_eq : gsVec K E g j.1 0 = γ j * gsVec K E g j.1 1 := (div_mul_cancel₀ _ hb).symm
      have hcd1 : colDet x (gsVec K E g j.1) = gsVec K E g j.1 1 := by
        simp [colDet_eq, x]
      have hcd2 : colDet v (gsVec K E g j.1) = gsVec K E g j.1 1 * (v 0 - v 1 * γ j) := by
        simp only [colDet_eq, ha_eq]
        ring
      dsimp only [f, v]
      rw [hcd1, hcd2, ← map_mul (quadraticChar K),
        show gsVec K E g j.1 1 * (gsVec K E g j.1 1 * (v 0 - v 1 * γ j)) =
          gsVec K E g j.1 1 ^ 2 * (v 0 - v 1 * γ j) by ring,
        map_mul (quadraticChar K), quadraticChar_sq_one' hb, one_mul]
    rw [hsub_eq]
    have haff_bij : Function.Bijective (fun y : K ↦ v 0 - v 1 * y) := by
      refine ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ⟨(v 0 - z) / v 1, by field_simp; ring⟩⟩
      have hmul : v 1 * y₁ = v 1 * y₂ := by linear_combination -hy
      exact mul_left_cancel₀ hv1 hmul
    rw [Fintype.sum_bijective (fun j : J ↦ v 0 - v 1 * γ j) (haff_bij.comp hγ_bij)
      _ (quadraticChar K) (fun _ ↦ rfl)]
    exact quadraticChar_sum_zero hK
  have hcast : Combinatorics.periodicAutocorr (gsSeqA K E g) u +
      Combinatorics.periodicAutocorr (gsSeqB K E g) u =
      (((∑ k : Fin N,
        (quadraticChar K (colDet x (gsMatV K E g ^ k.val *ᵥ x)) *
            quadraticChar K (colDet x (gsMatV K E g ^ (k + u).val *ᵥ x)) +
          quadraticChar K (colDet x ((gsMatV K E g ^ k.val * gsMatW K E g) *ᵥ x)) *
            quadraticChar K
              (colDet x ((gsMatV K E g ^ (k + u).val * gsMatW K E g) *ᵥ x)))) : ℤ) : ℂ) := by
    simp only [Combinatorics.periodicAutocorr_eq_sum, gsSeqA, gsSeqB, star_intCast]
    rw [← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [colDet, x, Int.cast_add, Int.cast_mul]
  rw [hcast, hsum_int, Int.cast_zero]

end Sequences

section Result4
private lemma irreducible_X_sq_sub_C {K : Type*} [Field K] {d : K} (hd : ¬ IsSquare d) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C d) := by
  classical
  set f : Polynomial K := Polynomial.X ^ 2 - Polynomial.C d
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C d (by norm_num)
  have hf_deg : f.natDegree = 2 := by simp [f]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := by rintro rfl; simp [hf_monic.ne_zero] at hab
    have hb0 : b ≠ 0 := by rintro rfl; simp [hf_monic.ne_zero] at hab
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hf_deg]
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, Polynomial.isUnit_C]
      have hc0 : a.coeff 0 ≠ 0 := by
        intro hc
        apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, hc, map_zero]
      exact Ne.isUnit hc0
    · by_cases hb_deg : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, Polynomial.isUnit_C]
        have hc0 : b.coeff 0 ≠ 0 := by
          intro hc
          apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, hc, map_zero]
        exact Ne.isUnit hc0
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
        have ha1_ne : a.coeff 1 ≠ 0 := by
          rw [← ha1]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : K := -(a.coeff 0) / a.coeff 1
        have har : a.eval r = 0 := by
          rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          field_simp
          ring
        have hfr : f.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
        simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hfr
        exact hd ⟨r, by linear_combination hfr.symm⟩
private lemma isSymmetricSeq_comp_finCast {N M : ℕ} [NeZero N] [NeZero M] (h : M = N)
    {a : Fin N → ℂ} (ha : Combinatorics.IsSymmetricSeq a) :
    Combinatorics.IsSymmetricSeq (a ∘ Fin.cast h) := by
  intro k hk
  have hneg : Fin.cast h (-k) = -Fin.cast h k := by ext; simp [Fin.val_neg, h]
  simp only [Function.comp_apply, hneg]
  exact ha (Fin.cast h k) (by simpa using hk)
private lemma isComplementaryPair_comp_finCast {N M : ℕ} [NeZero M] (h : M = N)
    {a b : Fin N → ℂ} (hab : Combinatorics.IsComplementaryPair a b) :
    Combinatorics.IsComplementaryPair (a ∘ Fin.cast h) (b ∘ Fin.cast h) := by
  rw [Combinatorics.isComplementaryPair_iff] at hab ⊢
  intro u hu
  have hu' : (Fin.cast h u).val ≠ 0 := by simpa using hu
  have hsum := hab (Fin.cast h u) hu'
  simp only [Combinatorics.periodicAutocorr_eq_sum, Function.comp_apply] at hsum ⊢
  have hadd : ∀ k : Fin M, Fin.cast h (k + u) = Fin.cast h k + Fin.cast h u := by
    intro k
    ext
    simp [Fin.val_add, h]
  simp_rw [hadd]
  rw [← Finset.sum_add_distrib] at hsum ⊢
  exact (Equiv.sum_comp (finCongr h) (fun x ↦
    a x * star (a (x + Fin.cast h u)) + b x * star (b (x + Fin.cast h u)))).trans hsum

/-- **Result (`\label{res:gs}`)**: for every prime power `q` with `q ≡ 1 (mod 4)`, there exists a
pair of symmetric complementary ternary sequences `(a, b)` of length `(1 + q) / 2` for which the
only zero element of the two sequences is `a 0`. -/
theorem res_gs_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) (hq1 : q % 4 = 1)
    [NeZero ((1 + q) / 2)] :
    ∃ a b : Fin ((1 + q) / 2) → ℂ,
      Combinatorics.IsTernarySeq a ∧
      Combinatorics.IsTernarySeq b ∧
      Combinatorics.IsSymmetricSeq a ∧
      Combinatorics.IsSymmetricSeq b ∧
      Combinatorics.IsComplementaryPair a b ∧
      a 0 = 0 ∧
      (∀ k : Fin ((1 + q) / 2), k.val ≠ 0 → a k ≠ 0) ∧
      (∀ k : Fin ((1 + q) / 2), b k ≠ 0) := by
  rcases hq with ⟨p, n, hp, hn, rfl⟩
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let K := GaloisField p n
  have : Fintype K := Fintype.ofFinite K
  classical
  have hcardK : Fintype.card K = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  have hq1K : Fintype.card K % 4 = 1 := by rw [hcardK]; exact hq1
  have hoddK : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hcharK : ringChar K ≠ 2 := ringChar_ne_two_of_odd hoddK
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := K) hcharK
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C d)) := ⟨irreducible_X_sq_sub_C hd⟩
  let E := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C d)
  have : Algebra.IsQuadraticExtension K E := by
    refine ⟨?_⟩
    have hpb := (AdjoinRoot.powerBasis (f := Polynomial.X ^ 2 - Polynomial.C d)
      (Polynomial.monic_X_pow_sub_C d (by norm_num)).ne_zero).finrank
    simpa [E] using hpb
  have : Finite E := Module.finite_of_finite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hlen : (1 + p ^ n) / 2 = (1 + Fintype.card K) / 2 := by rw [hcardK]
  have : NeZero ((1 + p ^ n) / 2) := ⟨by omega⟩
  have : NeZero ((1 + Fintype.card K) / 2) := ⟨by obtain ⟨m, hm⟩ := hoddK; omega⟩
  refine ⟨gsSeqA K E g ∘ Fin.cast hlen, gsSeqB K E g ∘ Fin.cast hlen, ?_, ?_,
    isSymmetricSeq_comp_finCast hlen (isSymmetricSeq_gsSeqA K hq1K hg),
    isSymmetricSeq_comp_finCast hlen (isSymmetricSeq_gsSeqB K hq1K hg),
    isComplementaryPair_comp_finCast hlen (isComplementaryPair_gsSeq K hq1K hg),
    ?_, ?_, ?_⟩
  · intro k; exact isTernarySeq_gsSeqA K g (Fin.cast hlen k)
  · intro k; exact isTernarySeq_gsSeqB K g (Fin.cast hlen k)
  · simpa using gsSeqA_zero_eq_zero K hoddK g
  · intro k hk
    exact gsSeqA_ne_zero K hq1K hg (Fin.cast hlen k) (by simpa using hk)
  · intro k
    exact gsSeqB_ne_zero K hq1K hg (Fin.cast hlen k)

end Result4

/-! ### 4. Example `\label{ex: GS sequences}` (`q = 25`, length `13`) -/

section Example5

/-- Integer vector `(0, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1)` for `exGSSeqA`. -/
def exGSSeqAInt : Fin 13 → ℤ := ![0, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1]

/-- Integer vector `(1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1)` for `exGSSeqB`. -/
def exGSSeqBInt : Fin 13 → ℤ := ![1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1]

/-- The first length-`13` Goethals–Seidel sequence `(0, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1)`
for `q = 25`. -/
def exGSSeqA : Fin 13 → ℂ := (Int.cast : ℤ → ℂ) ∘ exGSSeqAInt

/-- The second length-`13` Goethals–Seidel sequence
`(1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1)` for `q = 25`. -/
def exGSSeqB : Fin 13 → ℂ := (Int.cast : ℤ → ℂ) ∘ exGSSeqBInt

/-- **Example (`\label{ex: GS sequences}`)**: the length-`13` sequences `exGSSeqA` and `exGSSeqB`
(`q = 25`) are symmetric, ternary, and complementary, with `exGSSeqA 0 = 0` as their unique zero
element. -/
theorem ex_gs_sequences :
    Combinatorics.IsSymmetricSeq exGSSeqA ∧
      Combinatorics.IsSymmetricSeq exGSSeqB ∧
      Combinatorics.IsTernarySeq exGSSeqA ∧
      Combinatorics.IsTernarySeq exGSSeqB ∧
      Combinatorics.IsComplementaryPair exGSSeqA exGSSeqB ∧
      exGSSeqA 0 = 0 ∧
      (∀ k : Fin 13, k.val ≠ 0 → exGSSeqA k ≠ 0) ∧
      (∀ k : Fin 13, exGSSeqB k ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; exact congrArg (Int.cast : ℤ → ℂ) (by revert k hk; decide : exGSSeqAInt (-k) = _)
  · intro k hk; exact congrArg (Int.cast : ℤ → ℂ) (by revert k hk; decide : exGSSeqBInt (-k) = _)
  · intro k
    rcases (by revert k; decide : exGSSeqAInt k = 1 ∨ exGSSeqAInt k = 0 ∨ exGSSeqAInt k = -1) with
      h | h | h <;> simp [exGSSeqA, h]
  · intro k
    rcases (by revert k; decide : exGSSeqBInt k = 1 ∨ exGSSeqBInt k = 0 ∨ exGSSeqBInt k = -1) with
      h | h | h <;> simp [exGSSeqB, h]
  · exact (Combinatorics.isComplementaryPair_comp_intCast exGSSeqAInt exGSSeqBInt).mpr (by decide)
  · simp [exGSSeqA, exGSSeqAInt]
  · intro k hk; simpa [exGSSeqA] using (by revert k hk; decide : exGSSeqAInt k ≠ 0)
  · intro k; simpa [exGSSeqB] using (by revert k; decide : exGSSeqBInt k ≠ 0)

end Example5

end Papers.arxiv_2408_08472
