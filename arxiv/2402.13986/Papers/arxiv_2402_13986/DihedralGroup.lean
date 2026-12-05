module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "WEAK
   $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$", arXiv:2402.13986,
   https://arxiv.org/abs/2402.13986, DOI: https://doi.org/10.1007/s10468-024-10309-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13986.DihedralSpan
public import Papers.arxiv_2402_13986.Preliminaries

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.List.Sort

/-!
# Linear Independence and Basis of Weak $D_n$-Identities (Lemma 14 & Theorem 15)

This module completes Section 3 ("The dihedral groups") of Códamo and Koshlukov
(`arXiv:2402.13986v1`), proving the remaining group-algebra annihilation and central-idempotent
properties, linear independence of normal-form monomials over generic traceless matrices
(`\label{Lema11}`), and the finite basis theorem for weak $D_n$-polynomial identities ($n \ge 3$)
of the pair $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$:

1. **Group-algebra operator properties and central idempotents
   (`groupAlgebraRep_dihedralRefl_mul_rotIdem_eq_zero`, `dihedralCentralIdemPlus`,
   `dihedralCentralIdemMinus`, `dihedralEvenDecomp_item_c_not_idempotent`,
   `dihedralEvenDecomp_item_d_not_central`)**: annihilation of $\mathfrak{sl}_2(\mathbb{C})$ by
   $h e_i$ for $i \notin \{0, 1, -1\}$, central orthogonal idempotent relations for
   $\frac{1}{2}(1 \pm h) e_0$ (all $n \ge 3$) and $\frac{1}{2}(1 \pm h) e_m$ ($n = 2m$), and
   counterexamples at $n = 4$ to the printed formulas $\frac{1}{2}(1 - h)(1 + e_0)$ and
   $\frac{1}{2}(1 + h)(1 - e_0)$.
2. **Normal-form combinatorics and skeleton recovery (`dihedralPosVars`, `dihedralNegVars`,
   `DihedralNormalMonomial.targetEntry`, `DihedralNormalMonomial.multideg`)**: proves that for
   every `IsDihedralValidOffWord w`, both variable index lists `dihedralPosVars w` (tracking
   $c_k$) and `dihedralNegVars w` (tracking $b_k$) are sorted, and that `targetEntry` and
   `multideg` uniquely determine `m : DihedralNormalMonomial`.
3. **Generic traceless matrix evaluation and `\label{Lema11}`
   (`finsupp_dihedralNormalBasis_eq_zero_of_mem_weakGTIdeal`)**: evaluates every normal-form
   monomial on `genericSl2Mat` under `genericSl2Aut (dihedralPGLAction n ω hω)` and proves that no
   nontrivial linear combination is a weak $D_n$-identity.
4. **Main basis theorems (`weakGTIdeal_dihedralPGLAction_eq_span`,
   `weakGTIdeal_eq_span_dihedral`)**: proves that `dihedralWeakBasis n ω` generates the full weak
   $D_n$-ideal of
   $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ for every faithful action
   $\varphi : D_n \to \mathrm{PGL}_2(\mathbb{C})$ ($n \ge 3$).

## Source correspondence

- Section 3 (`main.tex`, lines 258–280, 359–477,
  `arXiv:2402.13986v1`): Lemma 14 (`finsupp_dihedralNormalBasis_eq_zero_of_mem_weakGTIdeal`)
  and Theorem 15 (`weakGTIdeal_dihedralPGLAction_eq_span`,
  `weakGTIdeal_eq_span_dihedral`).
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Group-Algebra Annihilation and Degree-1 Central Idempotents -/

section DihedralAlgebraFacts

private def finEquivZModGroup (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun j := (j : ZMod n)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_cast_of_lt j.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma dihedralRotIdem_eq_zmod_sum (n : ℕ) [NeZero n] (ω : ℂ) (i : ZMod n) :
    dihedralRotIdem n ω i =
      (n : ℂ)⁻¹ • ∑ z : ZMod n, (ω⁻¹) ^ (i.val * z.val) •
        MonoidAlgebra.single (DihedralGroup.r z) (1 : ℂ) := by
  rw [dihedralRotIdem_def]
  congr 1
  refine Fintype.sum_equiv (finEquivZModGroup n) _ _ fun j ↦ ?_
  have hj : ((finEquivZModGroup n) j).val = j.val := ZMod.val_cast_of_lt j.isLt
  rw [hj]
  rfl

private lemma zmod_val_add_mul_pow {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1)
    (a b : ZMod n) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  have hdiv : a.val + b.val = (a + b).val + n * ((a.val + b.val) / n) := by
    rw [ZMod.val_add]; exact (Nat.mod_add_div (a.val + b.val) n).symm
  rw [← pow_add, hdiv, pow_add, pow_mul, hζ, one_pow, mul_one]

private lemma dihedralRotIdem_neg_one_val_mul {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (i j : ZMod n) :
    (ω⁻¹) ^ (i.val * (-j).val) = (ω⁻¹) ^ ((-i).val * j.val) := by
  have hω_ne : ω ≠ 0 := hω.ne_zero NeZero.out
  have h1 : (ω⁻¹) ^ (i.val * (-j).val) = ω ^ (i.val * j.val) := by
    have hz : ((ω⁻¹) ^ i.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
    have hmul : (ω⁻¹) ^ (i.val * (-j).val) * (ω⁻¹) ^ (i.val * j.val) = 1 := by
      rw [pow_mul, pow_mul, ← zmod_val_add_mul_pow hz (-j) j, neg_add_cancel, ZMod.val_zero,
        pow_zero]
    apply mul_right_cancel₀ (b := (ω⁻¹) ^ (i.val * j.val))
      (by rw [pow_mul]; exact pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hω_ne)))
    rw [hmul, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow]
  have h2 : (ω⁻¹) ^ ((-i).val * j.val) = ω ^ (i.val * j.val) := by
    have hz : ((ω⁻¹) ^ j.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
    have hmul : (ω⁻¹) ^ ((-i).val * j.val) * (ω⁻¹) ^ (i.val * j.val) = 1 := by
      rw [mul_comm (-i).val j.val, pow_mul, mul_comm i.val j.val, pow_mul,
        ← zmod_val_add_mul_pow hz (-i) i, neg_add_cancel, ZMod.val_zero, pow_zero]
    apply mul_right_cancel₀ (b := (ω⁻¹) ^ (i.val * j.val))
      (by rw [pow_mul]; exact pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hω_ne)))
    rw [hmul, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow]
  exact h1.trans h2.symm

/-- For $n \ge 3$, $h e_i$ annihilates $\mathfrak{sl}_2(\mathbb{C})$ whenever
$i \notin \{0, 1, -1\}$. -/
theorem groupAlgebraRep_dihedralRefl_mul_rotIdem_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (ω : ℂ) (hω : IsPrimitiveRoot ω n) {i : ZMod n} (hi0 : i ≠ 0) (hi1 : i ≠ 1)
    (hi_neg1 : i ≠ -1) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    Algebra.groupAlgebraRep (dihedralCanonicalAut n ω hω)
      (dihedralReflElem n * dihedralRotIdem n ω i) X = 0 := by
  rw [Algebra.groupAlgebraRep_mul_apply,
    groupAlgebraRep_dihedralRotIdem_eq_zero hn ω hω hi0 hi1 hi_neg1 hX, map_zero]

/-- Rotation element $r_k \in \mathbb{C}D_n$ scales $e_i$ by $\omega^{ik}$. -/
theorem single_r_mul_dihedralRotIdem {n : ℕ} [NeZero n] {ω : ℂ} (hω : IsPrimitiveRoot ω n)
    (k i : ZMod n) :
    MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) * dihedralRotIdem n ω i =
      (ω ^ (i.val * k.val)) • dihedralRotIdem n ω i := by
  have hω_ne : ω ≠ 0 := hω.ne_zero NeZero.out
  have hz : ((ω⁻¹) ^ i.val) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
  rw [dihedralRotIdem_eq_zmod_sum, mul_smul_comm, smul_comm (ω ^ (i.val * k.val))]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft k) _ _ fun j ↦ ?_
  change MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) *
      ((ω⁻¹) ^ (i.val * j.val) • MonoidAlgebra.single (DihedralGroup.r j) (1 : ℂ)) =
    ω ^ (i.val * k.val) •
      ((ω⁻¹) ^ (i.val * (k + j).val) • MonoidAlgebra.single (DihedralGroup.r (k + j)) (1 : ℂ))
  simp only [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, DihedralGroup.r_mul_r,
    smul_smul]
  congr 1
  rw [pow_mul, pow_mul (ω⁻¹), zmod_val_add_mul_pow hz k j, ← pow_mul (ω⁻¹) i.val k.val,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, one_mul]

/-- Commutation of rotation elements with $e_i$. -/
theorem single_r_comm_dihedralRotIdem (n : ℕ) [NeZero n] (ω : ℂ) (k i : ZMod n) :
    MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) * dihedralRotIdem n ω i =
      dihedralRotIdem n ω i * MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) := by
  rw [dihedralRotIdem_eq_zmod_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [MonoidAlgebra.single_mul_single, DihedralGroup.r_mul_r, add_comm]

/-- Conjugation by $h = sr_0$ reverses the rotation idempotent index: $h e_i = e_{-i} h$. -/
theorem dihedralReflElem_mul_dihedralRotIdem {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (i : ZMod n) :
    dihedralReflElem n * dihedralRotIdem n ω i =
      dihedralRotIdem n ω (-i) * dihedralReflElem n := by
  simp_rw [dihedralRotIdem_eq_zmod_sum]
  rw [dihedralReflElem_def, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun j ↦ ?_
  change MonoidAlgebra.single (DihedralGroup.sr 0) (1 : ℂ) *
      ((ω⁻¹) ^ (i.val * j.val) • MonoidAlgebra.single (DihedralGroup.r j) (1 : ℂ)) =
    ((ω⁻¹) ^ ((-i).val * (-j).val) • MonoidAlgebra.single (DihedralGroup.r (-j)) (1 : ℂ)) *
      MonoidAlgebra.single (DihedralGroup.sr 0) (1 : ℂ)
  simp only [mul_smul_comm, smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul,
    DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub, neg_neg]
  have hpow := (dihedralRotIdem_neg_one_val_mul hω (-i) j).symm
  rw [neg_neg] at hpow
  rw [hpow]

/-- Orthogonality of rotation idempotents $e_i e_j = \delta_{ij} e_i$ in $\mathbb{C}D_n$. -/
theorem dihedralRotIdem_mul_dihedralRotIdem {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (i j : ZMod n) :
    dihedralRotIdem n ω i * dihedralRotIdem n ω j =
      if i = j then dihedralRotIdem n ω i else 0 := by
  have hinv_n : (ω⁻¹) ^ n = 1 := by rw [inv_pow, hω.pow_eq_one, inv_one]
  conv_lhs => rw [dihedralRotIdem_eq_zmod_sum, smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ k : ZMod n,
      ((ω⁻¹) ^ (i.val * k.val) • MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ)) *
        dihedralRotIdem n ω j =
      ((ω⁻¹) ^ (i.val * k.val) * ω ^ (j.val * k.val)) • dihedralRotIdem n ω j := fun k ↦ by
    rw [smul_mul_assoc, single_r_mul_dihedralRotIdem hω k j, smul_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  have hcoeff : ∑ k : ZMod n, (ω⁻¹) ^ (i.val * k.val) * ω ^ (j.val * k.val) =
      if i = j then (n : ℂ) else 0 := by
    have hω_ne : ω ≠ 0 := hω.ne_zero NeZero.out
    have hrew : ∀ k : ZMod n, (ω⁻¹) ^ (i.val * k.val) * ω ^ (j.val * k.val) =
        ((ω⁻¹) ^ (i - j).val) ^ k.val := fun k ↦ by
      have h1 : (ω⁻¹) ^ (i - j).val = (ω⁻¹) ^ i.val * ω ^ j.val := by
        have hsum := zmod_val_add_mul_pow hinv_n (i - j) j
        rw [sub_add_cancel] at hsum
        apply mul_right_cancel₀ (pow_ne_zero j.val (inv_ne_zero hω_ne))
        rw [← hsum, mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, mul_one]
      rw [h1, mul_pow, ← pow_mul (ω⁻¹) i.val k.val, ← pow_mul ω j.val k.val,
        pow_mul ω j.val k.val]
    simp_rw [hrew]
    split_ifs with hij
    · subst hij; simp [ZMod.val_zero]
    · have hne_sub : i - j ≠ 0 := sub_ne_zero.mpr hij
      let ζ : ℂ := (ω⁻¹) ^ (i - j).val
      have hζn : ζ ^ n = 1 := by
        dsimp [ζ]; rw [← pow_mul, mul_comm, pow_mul, hinv_n, one_pow]
      have hζ1 : ζ ≠ 1 := fun h1 ↦ by
        dsimp [ζ] at h1
        rw [inv_pow, inv_eq_one, hω.pow_eq_one_iff_dvd] at h1
        exact hne_sub ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h1 (i - j).val_lt))
      have hsum_range : ∑ k : ZMod n, ζ ^ k.val = ∑ m ∈ Finset.range n, ζ ^ m := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Fintype.sum_equiv (finEquivZModGroup n).symm _ _ fun k ↦ by simp [finEquivZModGroup]
      have htele : ∀ m : ℕ, (ζ - 1) * ∑ r ∈ Finset.range m, ζ ^ r = ζ ^ m - 1 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
      have hmul0 : (ζ - 1) * ∑ r ∈ Finset.range n, ζ ^ r = 0 := by
        rw [htele, hζn, sub_self]
      rw [hsum_range]
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζ1)
  rw [hcoeff]
  split_ifs with hij
  · subst hij
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr NeZero.out), one_smul]
  · simp

/-- The degree-1 central element $\frac{1}{2}(1 + h) e_i \in \mathbb{C} D_n$. -/
@[expose] noncomputable def dihedralCentralIdemPlus (n : ℕ) (ω : ℂ) (i : ZMod n) :
    MonoidAlgebra ℂ (DihedralGroup n) :=
  ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n)) *
    dihedralRotIdem n ω i

/-- Defining formula for `dihedralCentralIdemPlus`. -/
theorem dihedralCentralIdemPlus_def (n : ℕ) (ω : ℂ) (i : ZMod n) :
    dihedralCentralIdemPlus n ω i =
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n)) *
        dihedralRotIdem n ω i := rfl

/-- The degree-1 central element $\frac{1}{2}(1 - h) e_i \in \mathbb{C} D_n$. -/
@[expose] noncomputable def dihedralCentralIdemMinus (n : ℕ) (ω : ℂ) (i : ZMod n) :
    MonoidAlgebra ℂ (DihedralGroup n) :=
  ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n)) *
    dihedralRotIdem n ω i

/-- Defining formula for `dihedralCentralIdemMinus`. -/
theorem dihedralCentralIdemMinus_def (n : ℕ) (ω : ℂ) (i : ZMod n) :
    dihedralCentralIdemMinus n ω i =
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n)) *
        dihedralRotIdem n ω i := rfl

/-- The element $\frac{1}{2}(1 + h) \in \mathbb{C} D_n$ squares to itself. -/
theorem dihedralHalfOneAddRefl_sq (n : ℕ) :
    ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n)) *
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n)) =
      (2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n) := by
  have hsq : dihedralReflElem n * dihedralReflElem n = 1 := by
    rw [dihedralReflElem_def, MonoidAlgebra.single_mul_single, DihedralGroup.sr_mul_sr, sub_self,
      mul_one]
    rfl
  rw [smul_mul_smul_comm, mul_add, add_mul, add_mul]
  simp only [one_mul, mul_one, hsq]
  have h14 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
  calc ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n +
        (dihedralReflElem n + 1))
      = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
          ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n) := by module
    _ = (2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n) := by rw [h14]

/-- The element $\frac{1}{2}(1 - h) \in \mathbb{C} D_n$ squares to itself. -/
theorem dihedralHalfOneSubRefl_sq (n : ℕ) :
    ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n)) *
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n)) =
      (2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n) := by
  have hsq : dihedralReflElem n * dihedralReflElem n = 1 := by
    rw [dihedralReflElem_def, MonoidAlgebra.single_mul_single, DihedralGroup.sr_mul_sr, sub_self,
      mul_one]
    rfl
  rw [smul_mul_smul_comm, mul_sub, sub_mul, sub_mul]
  simp only [one_mul, mul_one, hsq]
  have h14 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
  calc ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n -
        (dihedralReflElem n - 1))
      = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
          ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n) := by module
    _ = (2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n) := by rw [h14]

/-- The elements $\frac{1}{2}(1 + h)$ and $\frac{1}{2}(1 - h)$ in $\mathbb{C} D_n$ are
orthogonal. -/
theorem dihedralHalfRefl_orthogonal (n : ℕ) :
    ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n)) *
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n)) = 0 := by
  have hsq : dihedralReflElem n * dihedralReflElem n = 1 := by
    rw [dihedralReflElem_def, MonoidAlgebra.single_mul_single, DihedralGroup.sr_mul_sr, sub_self,
      mul_one]
    rfl
  rw [smul_mul_smul_comm, mul_sub, add_mul, add_mul]
  simp only [one_mul, mul_one, hsq]
  have h0 : (1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n -
      (dihedralReflElem n + 1) = 0 := by abel
  rw [h0, smul_zero]

/-- Whenever $i = -i$ in $\mathbb{Z}/n\mathbb{Z}$ (namely $i = 0$, and $i = m$ when $n = 2m$),
$\frac{1}{2}(1 + h) e_i$ is an idempotent in $\mathbb{C} D_n$. -/
theorem dihedralCentralIdemPlus_isIdempotentElem_half {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {i : ZMod n} (hi : i = -i) :
    IsIdempotentElem (dihedralCentralIdemPlus n ω i) := by
  have hcomm : dihedralRotIdem n ω i *
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n)) =
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) + dihedralReflElem n)) *
        dihedralRotIdem n ω i := by
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul,
      dihedralReflElem_mul_dihedralRotIdem hω, ← hi]
  rw [IsIdempotentElem, dihedralCentralIdemPlus_def, mul_assoc, ← mul_assoc (dihedralRotIdem n ω i),
    hcomm, mul_assoc, dihedralRotIdem_mul_dihedralRotIdem hω, ite_eq_left rfl,
    ← mul_assoc, dihedralHalfOneAddRefl_sq]

/-- Whenever $i = -i$ in $\mathbb{Z}/n\mathbb{Z}$, $\frac{1}{2}(1 - h) e_i$ is an idempotent in
$\mathbb{C} D_n$. -/
theorem dihedralCentralIdemMinus_isIdempotentElem_half {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {i : ZMod n} (hi : i = -i) :
    IsIdempotentElem (dihedralCentralIdemMinus n ω i) := by
  have hcomm : dihedralRotIdem n ω i *
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n)) =
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup n)) - dihedralReflElem n)) *
        dihedralRotIdem n ω i := by
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul,
      dihedralReflElem_mul_dihedralRotIdem hω, ← hi]
  rw [IsIdempotentElem, dihedralCentralIdemMinus_def, mul_assoc,
    ← mul_assoc (dihedralRotIdem n ω i), hcomm, mul_assoc,
    dihedralRotIdem_mul_dihedralRotIdem hω, ite_eq_left rfl, ← mul_assoc,
    dihedralHalfOneSubRefl_sq]

/-- When $i = -i$ in $\mathbb{Z}/n\mathbb{Z}$, $\frac{1}{2}(1 + h) e_i$ and
$\frac{1}{2}(1 - h) e_i$ are central in $\mathbb{C} D_n$. -/
theorem dihedralCentralIdem_central_of_eq_neg {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {i : ZMod n} (hi : i = -i)
    (x : MonoidAlgebra ℂ (DihedralGroup n)) :
    x * dihedralCentralIdemPlus n ω i = dihedralCentralIdemPlus n ω i * x ∧
    x * dihedralCentralIdemMinus n ω i = dihedralCentralIdemMinus n ω i * x := by
  have hω_inv : ∀ k : ZMod n, ω ^ (i.val * (-k).val) = ω ^ (i.val * k.val) := fun k ↦ by
    have h1 := dihedralRotIdem_neg_one_val_mul hω i k
    rw [← hi] at h1
    have hinv_eq : ((ω⁻¹) ^ (i.val * (-k).val))⁻¹ = ((ω⁻¹) ^ (i.val * k.val))⁻¹ :=
      congrArg Inv.inv h1
    simpa [inv_pow] using hinv_eq
  have hre : ∀ k : ZMod n,
      MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) * dihedralReflElem n *
        dihedralRotIdem n ω i =
      dihedralReflElem n * MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) *
        dihedralRotIdem n ω i := fun k ↦ by
    have hleft : MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) * dihedralReflElem n =
        dihedralReflElem n * MonoidAlgebra.single (DihedralGroup.r (-k)) (1 : ℂ) := by
      rw [dihedralReflElem_def, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_add, zero_sub]
    rw [hleft, mul_assoc, mul_assoc, single_r_mul_dihedralRotIdem hω (-k) i,
      single_r_mul_dihedralRotIdem hω k i, hω_inv k]
  have hrk_comm : ∀ s : ℂ, ∀ k : ZMod n,
      MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) *
        (((2 : ℂ)⁻¹ • (1 + s • dihedralReflElem n)) * dihedralRotIdem n ω i) =
      (((2 : ℂ)⁻¹ • (1 + s • dihedralReflElem n)) * dihedralRotIdem n ω i) *
        MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) := fun s k ↦ by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [add_mul, one_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc _ (dihedralReflElem n), hre k, single_r_comm_dihedralRotIdem,
      mul_assoc (dihedralReflElem n), single_r_comm_dihedralRotIdem, ← mul_assoc]
  have hsq : dihedralReflElem n * dihedralReflElem n = 1 := by
    rw [dihedralReflElem_def, MonoidAlgebra.single_mul_single, DihedralGroup.sr_mul_sr, sub_self,
      mul_one]; rfl
  have he_h : dihedralReflElem n * dihedralRotIdem n ω i =
      dihedralRotIdem n ω i * dihedralReflElem n := by
    rw [dihedralReflElem_mul_dihedralRotIdem hω, ← hi]
  have h1_comm : ∀ s : ℂ,
      dihedralReflElem n * (((2 : ℂ)⁻¹ • (1 + s • dihedralReflElem n)) * dihedralRotIdem n ω i) =
      (((2 : ℂ)⁻¹ • (1 + s • dihedralReflElem n)) * dihedralRotIdem n ω i) *
        dihedralReflElem n := fun s ↦ by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    congr 1
    have hL : dihedralReflElem n * ((1 + s • dihedralReflElem n) * dihedralRotIdem n ω i) =
        dihedralRotIdem n ω i * dihedralReflElem n + s • dihedralRotIdem n ω i := by
      rw [add_mul, one_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hsq, one_mul,
        he_h]
    have hR : ((1 + s • dihedralReflElem n) * dihedralRotIdem n ω i) * dihedralReflElem n =
        dihedralRotIdem n ω i * dihedralReflElem n + s • dihedralRotIdem n ω i := by
      rw [add_mul, one_mul, add_mul, smul_mul_assoc, smul_mul_assoc, he_h, mul_assoc, hsq,
        mul_one]
    exact hL.trans hR.symm
  have hrk_p : ∀ k : ZMod n, MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) *
      dihedralCentralIdemPlus n ω i =
      dihedralCentralIdemPlus n ω i * MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) :=
    fun k ↦ by simpa [dihedralCentralIdemPlus_def] using hrk_comm 1 k
  have hrk_m : ∀ k : ZMod n, MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) *
      dihedralCentralIdemMinus n ω i =
      dihedralCentralIdemMinus n ω i * MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) :=
    fun k ↦ by simpa [dihedralCentralIdemMinus_def, sub_eq_add_neg, neg_smul] using hrk_comm (-1) k
  have h1_p : dihedralReflElem n * dihedralCentralIdemPlus n ω i =
      dihedralCentralIdemPlus n ω i * dihedralReflElem n := by
    simpa [dihedralCentralIdemPlus_def] using h1_comm 1
  have h1_m : dihedralReflElem n * dihedralCentralIdemMinus n ω i =
      dihedralCentralIdemMinus n ω i * dihedralReflElem n := by
    simpa [dihedralCentralIdemMinus_def, sub_eq_add_neg, neg_smul] using h1_comm (-1)
  have hgen : ∀ g : DihedralGroup n,
      MonoidAlgebra.single g (1 : ℂ) * dihedralCentralIdemPlus n ω i =
        dihedralCentralIdemPlus n ω i * MonoidAlgebra.single g (1 : ℂ) ∧
      MonoidAlgebra.single g (1 : ℂ) * dihedralCentralIdemMinus n ω i =
        dihedralCentralIdemMinus n ω i * MonoidAlgebra.single g (1 : ℂ) := fun g ↦ by
    cases g with
    | r k => exact ⟨hrk_p k, hrk_m k⟩
    | sr k =>
      have hsr_eq : MonoidAlgebra.single (DihedralGroup.sr k) (1 : ℂ) =
          dihedralReflElem n * MonoidAlgebra.single (DihedralGroup.r k) (1 : ℂ) := by
        rw [dihedralReflElem_def, MonoidAlgebra.single_mul_single, one_mul, DihedralGroup.sr_mul_r,
          zero_add]
      rw [hsr_eq]
      exact ⟨by rw [mul_assoc, hrk_p k, ← mul_assoc, h1_p, mul_assoc],
             by rw [mul_assoc, hrk_m k, ← mul_assoc, h1_m, mul_assoc]⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [add_mul, mul_add, add_mul, mul_add, ha.1, hb.1, ha.2, hb.2]; exact ⟨rfl, rfl⟩
  | single g r =>
    have hg := hgen g
    have hsing : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) := by simp
    rw [hsing]
    exact ⟨by rw [smul_mul_assoc, mul_smul_comm, hg.1],
           by rw [smul_mul_assoc, mul_smul_comm, hg.2]⟩

private lemma dihedralRotIdem_zero_eq (n : ℕ) (ω : ℂ) :
    dihedralRotIdem n ω 0 =
      (n : ℂ)⁻¹ • ∑ j : Fin n, MonoidAlgebra.single (DihedralGroup.r (j : ZMod n)) (1 : ℂ) := by
  rw [dihedralRotIdem_def]
  simp [ZMod.val_zero]

/-- **Counterexample for Section 3 (`main.tex` line 264)**: in $\mathbb{C} D_4$, the printed
expression $\frac{1}{2}(1 - h)(1 + e_0)$ is not an idempotent. -/
theorem dihedralEvenDecomp_item_c_not_idempotent (ω : ℂ) :
    let p : MonoidAlgebra ℂ (DihedralGroup 4) :=
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup 4)) - dihedralReflElem 4)) *
        (1 + dihedralRotIdem 4 ω 0)
    p * p ≠ p := by
  intro p
  let χ : DihedralGroup 4 →* ℂ :=
    { toFun := fun g ↦ match g with | .r _ => 1 | .sr _ => -1
      map_one' := rfl
      map_mul' := by
        intro g₁ g₂
        cases g₁ <;> cases g₂ <;> simp }
  let ε : MonoidAlgebra ℂ (DihedralGroup 4) →ₐ[ℂ] ℂ :=
    MonoidAlgebra.lift ℂ ℂ (DihedralGroup 4) χ
  have hε_1 : ε 1 = 1 := map_one ε
  have hε_h : ε (dihedralReflElem 4) = -1 := by
    rw [dihedralReflElem_def]
    dsimp [ε]
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  have hε_r : ∀ z : ZMod 4,
      ε (MonoidAlgebra.single (DihedralGroup.r z) (1 : ℂ)) = 1 := fun z ↦ by
    dsimp [ε]
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  have hε_e0 : ε (dihedralRotIdem 4 ω 0) = 1 := by
    rw [dihedralRotIdem_zero_eq, map_smul, map_sum]
    simp_rw [hε_r]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hε_p : ε p = 2 := by
    rw [map_mul, map_smul, map_sub, map_add, hε_1, hε_h, hε_e0]
    norm_num
  intro hpp
  have h := congrArg ε hpp
  rw [map_mul, hε_p] at h
  norm_num at h

/-- **Counterexample for Section 3 (`main.tex` line 265)**: in $\mathbb{C} D_4$, the printed
expression $\frac{1}{2}(1 + h)(1 - e_0)$ does not commute with $r_1$ and therefore does not
generate a copy of $\mathbb{C}$ as a two-sided ideal. -/
theorem dihedralEvenDecomp_item_d_not_central (ω : ℂ) :
    let q : MonoidAlgebra ℂ (DihedralGroup 4) :=
      ((2 : ℂ)⁻¹ • ((1 : MonoidAlgebra ℂ (DihedralGroup 4)) + dihedralReflElem 4)) *
        (1 - dihedralRotIdem 4 ω 0)
    MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 4)) (1 : ℂ) * q ≠
      q * MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 4)) (1 : ℂ) := by
  intro q hcomm
  have hcoeff := congrArg (fun f : MonoidAlgebra ℂ (DihedralGroup 4) ↦
    f.coeff (DihedralGroup.sr 1)) hcomm
  simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
    one_mul, mul_one] at hcoeff
  have hg1 : (DihedralGroup.r (1 : ZMod 4))⁻¹ * DihedralGroup.sr 1 = .sr 2 := by decide
  have hg2 : DihedralGroup.sr (1 : ZMod 4) * (DihedralGroup.r 1)⁻¹ = .sr 0 := by decide
  rw [hg1, hg2] at hcoeff
  have hq_exp : q = (2 : ℂ)⁻¹ • ((1 - dihedralRotIdem 4 ω 0) +
      dihedralReflElem 4 * (1 - dihedralRotIdem 4 ω 0)) := by
    dsimp [q]
    rw [smul_mul_assoc, add_mul, one_mul]
  have he0_eq : dihedralRotIdem 4 ω 0 = (4 : ℂ)⁻¹ •
      (MonoidAlgebra.single (DihedralGroup.r (0 : ZMod 4)) (1 : ℂ) +
       MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 4)) 1 +
       MonoidAlgebra.single (DihedralGroup.r (2 : ZMod 4)) 1 +
       MonoidAlgebra.single (DihedralGroup.r (3 : ZMod 4)) 1) := by
    rw [dihedralRotIdem_zero_eq, Fin.sum_univ_four]
    simp [add_assoc]
  have hd_coeff : ∀ g : DihedralGroup 4, (1 - dihedralRotIdem 4 ω 0).coeff g =
      (if (1 : DihedralGroup 4) = g then 1 else 0) -
        (4 : ℂ)⁻¹ *
          ((if DihedralGroup.r (0 : ZMod 4) = g then 1 else 0) +
           (if DihedralGroup.r (1 : ZMod 4) = g then 1 else 0) +
           (if DihedralGroup.r (2 : ZMod 4) = g then 1 else 0) +
           (if DihedralGroup.r (3 : ZMod 4) = g then 1 else 0)) := fun g ↦ by
    rw [he0_eq, MonoidAlgebra.one_def, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_add]
    simp only [Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
  have hne_1_sr2 : (1 : DihedralGroup 4) ≠ .sr 2 := by decide
  have hne_1_sr0 : (1 : DihedralGroup 4) ≠ .sr 0 := by decide
  have hne_1_r2 : (1 : DihedralGroup 4) ≠ .r 2 := by decide
  have hne_sr2 : ∀ z : ZMod 4, DihedralGroup.r z ≠ .sr 2 := by decide
  have hne_sr0 : ∀ z : ZMod 4, DihedralGroup.r z ≠ .sr 0 := by decide
  have hd_sr2 : (1 - dihedralRotIdem 4 ω 0).coeff (.sr 2) = 0 := by
    rw [hd_coeff, ite_eq_right hne_1_sr2, ite_eq_right (hne_sr2 0), ite_eq_right (hne_sr2 1),
      ite_eq_right (hne_sr2 2), ite_eq_right (hne_sr2 3)]
    norm_num
  have hd_sr0 : (1 - dihedralRotIdem 4 ω 0).coeff (.sr 0) = 0 := by
    rw [hd_coeff, ite_eq_right hne_1_sr0, ite_eq_right (hne_sr0 0), ite_eq_right (hne_sr0 1),
      ite_eq_right (hne_sr0 2), ite_eq_right (hne_sr0 3)]
    norm_num
  have hd_r2 : (1 - dihedralRotIdem 4 ω 0).coeff (.r 2) = -(4 : ℂ)⁻¹ := by
    rw [hd_coeff, ite_eq_right hne_1_r2,
      ite_eq_right (by decide : DihedralGroup.r (0 : ZMod 4) ≠ .r 2),
      ite_eq_right (by decide : DihedralGroup.r (1 : ZMod 4) ≠ .r 2),
      ite_eq_left rfl,
      ite_eq_right (by decide : DihedralGroup.r (3 : ZMod 4) ≠ .r 2)]
    norm_num
  have hd_r0 : (1 - dihedralRotIdem 4 ω 0).coeff (.r 0) = 1 - (4 : ℂ)⁻¹ := by
    have h1r0 : (1 : DihedralGroup 4) = DihedralGroup.r (0 : ZMod 4) := rfl
    rw [hd_coeff, ite_eq_left h1r0, ite_eq_left rfl,
      ite_eq_right (by decide : DihedralGroup.r (1 : ZMod 4) ≠ .r 0),
      ite_eq_right (by decide : DihedralGroup.r (2 : ZMod 4) ≠ .r 0),
      ite_eq_right (by decide : DihedralGroup.r (3 : ZMod 4) ≠ .r 0)]
    norm_num
  have hinv_sr2 : (DihedralGroup.sr (0 : ZMod 4))⁻¹ * .sr 2 = .r 2 := by decide
  have hinv_sr0 : (DihedralGroup.sr (0 : ZMod 4))⁻¹ * .sr 0 = .r 0 := by decide
  rw [hq_exp, dihedralReflElem_def] at hcoeff
  simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single_mul_apply, one_mul, hinv_sr2, hinv_sr0, hd_sr2, hd_sr0,
    hd_r2, hd_r0, smul_eq_mul, zero_add] at hcoeff
  norm_num at hcoeff

end DihedralAlgebraFacts

/-! ### 2. Normal-Form Variable Sorting and Monomial Recovery -/

section DihedralNormalRecovery

/-- List of variable indices occurring with sign `.pos` ($e_1$ or $h e_1$, matching $c_k$) in
an off-diagonal word. -/
@[expose] def dihedralPosVars (w : List DihedralOffLetter) : List ℕ :=
  (w.filter fun l ↦ decide (l.2.1 = .pos)).map fun l ↦ l.2.2

/-- Definitional formula for `dihedralPosVars`. -/
theorem dihedralPosVars_def (w : List DihedralOffLetter) :
    dihedralPosVars w = (w.filter fun l ↦ decide (l.2.1 = .pos)).map fun l ↦ l.2.2 := rfl

@[simp, grind =]
theorem dihedralPosVars_nil : dihedralPosVars [] = [] := rfl

@[simp, grind =]
theorem dihedralPosVars_cons (l : DihedralOffLetter) (ws : List DihedralOffLetter) :
    dihedralPosVars (l :: ws) =
      if l.2.1 = .pos then l.2.2 :: dihedralPosVars ws else dihedralPosVars ws := by
  simp only [dihedralPosVars_def, List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp

/-- List of variable indices occurring with sign `.neg` ($e_{-1}$ or $h e_{-1}$, matching $b_k$)
in an off-diagonal word. -/
@[expose] def dihedralNegVars (w : List DihedralOffLetter) : List ℕ :=
  (w.filter fun l ↦ decide (l.2.1 = .neg)).map fun l ↦ l.2.2

/-- Definitional formula for `dihedralNegVars`. -/
theorem dihedralNegVars_def (w : List DihedralOffLetter) :
    dihedralNegVars w = (w.filter fun l ↦ decide (l.2.1 = .neg)).map fun l ↦ l.2.2 := rfl

@[simp, grind =]
theorem dihedralNegVars_nil : dihedralNegVars [] = [] := rfl

@[simp, grind =]
theorem dihedralNegVars_cons (l : DihedralOffLetter) (ws : List DihedralOffLetter) :
    dihedralNegVars (l :: ws) =
      if l.2.1 = .neg then l.2.2 :: dihedralNegVars ws else dihedralNegVars ws := by
  simp only [dihedralNegVars_def, List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp

private def dihedralSignVars (s : DihedralSign) (w : List DihedralOffLetter) : List ℕ :=
  (w.filter fun l ↦ decide (l.2.1 = s)).map fun l ↦ l.2.2

private lemma mem_dihedralSignVars {s : DihedralSign} {w : List DihedralOffLetter} {y : ℕ}
    (hy : y ∈ dihedralSignVars s w) : ∃ l ∈ w, l.2.1 = s ∧ l.2.2 = y := by
  rw [dihedralSignVars, List.mem_map] at hy
  rcases hy with ⟨l, hl, rfl⟩
  rw [List.mem_filter, decide_eq_true_eq] at hl
  exact ⟨l, hl.1, hl.2, rfl⟩

private lemma isDihedralValidOffWord_tail {l : DihedralOffLetter}
    {ws : List DihedralOffLetter} (hw : IsDihedralValidOffWord (l :: ws)) :
    IsDihedralValidOffWord ws := by
  rw [isDihedralValidOffWord_def] at hw ⊢
  rcases hw with ⟨hb1, hb2, hb3, hb4, hb5⟩
  exact ⟨fun l₁ hl₁ l₂ hl₂ ↦ hb1 l₁ (List.mem_cons_of_mem _ hl₁) l₂ (List.mem_cons_of_mem _ hl₂),
    (List.pairwise_cons.mp hb2).2, hb3.tail, (List.pairwise_cons.mp hb4).2, hb5.tail⟩

private lemma valid_true_head_all_sign :
    ∀ {ws : List DihedralOffLetter} {s : DihedralSign} {x : ℕ},
      IsDihedralValidOffWord ((true, s, x) :: ws) →
      ∀ l ∈ ws, l.2.1 = s
  | ws, s, x, hw, l, hl => by
    rw [isDihedralValidOffWord_def] at hw
    rcases hw with ⟨hb1, hb2, _, _, _⟩
    cases hb : l.1
    · by_contra hne
      have hs' : l.2.1 = s.opp := by
        cases hs1 : s <;> cases hs2 : l.2.1 <;> simp_all
      exact (List.pairwise_cons.mp hb2).1 l hl ⟨rfl, hb, hs'⟩
    · exact (hb1 (true, s, x) List.mem_cons_self l (List.mem_cons_of_mem _ hl) rfl hb).symm

private lemma valid_false_true_le :
    ∀ {ws : List DihedralOffLetter} {s : DihedralSign} {x : ℕ} {l₂ : DihedralOffLetter},
      IsDihedralValidOffWord ((false, s, x) :: ws) →
      l₂ ∈ ws → l₂.1 = true → l₂.2.1 = s → x ≤ l₂.2.2
  | [], _, _, _, _, hl₂, _, _ => nomatch hl₂
  | (true, sm, ym) :: ms, s, x, l₂, hw, hl₂, hlt, hls => by
    have hw' := hw
    rw [isDihedralValidOffWord_def] at hw'
    rcases hw' with ⟨_, _, hb3, _, hb5⟩
    have hstep : DihedralStepB3 (false, s) (true, sm) := (List.isChain_cons_cons.mp hb3).1
    rw [dihedralStepB3_false_iff] at hstep
    have hsm : sm = s := by
      rcases hstep with ⟨habs, _⟩ | ⟨_, hsm⟩
      · cases habs
      · exact hsm
    subst hsm
    have hxy : x ≤ ym := (List.isChain_cons_cons.mp hb5).1 rfl
    rcases List.mem_cons.mp hl₂ with rfl | hms
    · exact hxy
    · have htail := isDihedralValidOffWord_tail hw
      rw [isDihedralValidOffWord_def] at htail
      exact le_trans hxy ((List.pairwise_cons.mp htail.2.2.2.1).1 l₂ hms hlt.symm hls.symm)
  | (false, sm, ym) :: [], _, _, _, _, hl₂, hlt, _ => by
    rcases List.mem_singleton.mp hl₂ with rfl
    cases hlt
  | (false, sm, ym) :: (bk, sk, yk) :: ks, s, x, l₂, hw, hl₂, hlt, hls => by
    have hw' := hw
    rw [isDihedralValidOffWord_def] at hw'
    rcases hw' with ⟨hb1, _, hb3, hb4, _⟩
    have hstep₁ : DihedralStepB3 (false, s) (false, sm) := (List.isChain_cons_cons.mp hb3).1
    rw [dihedralStepB3_false_iff] at hstep₁
    have hsm : sm = s.opp := by
      rcases hstep₁ with ⟨_, hsm⟩ | ⟨habs, _⟩
      · exact hsm
      · cases habs
    subst hsm
    rcases List.mem_cons.mp hl₂ with rfl | htl
    · cases hlt
    · cases bk
      · have hstep₂ : DihedralStepB3 (false, s.opp) (false, sk) :=
          (List.isChain_cons_cons.mp hb3.tail).1
        rw [dihedralStepB3_false_iff] at hstep₂
        have hsk : sk = s := by
          rcases hstep₂ with ⟨_, hsk⟩ | ⟨habs, _⟩
          · simpa [DihedralSign.opp_opp] using hsk
          · cases habs
        subst sk
        have hxy : x ≤ yk := (List.pairwise_cons.mp hb4).1 (false, s, yk)
          (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
        rcases List.mem_cons.mp htl with rfl | hks
        · cases hlt
        · have htail2 := isDihedralValidOffWord_tail (isDihedralValidOffWord_tail hw)
          exact le_trans hxy (valid_false_true_le htail2 hks hlt hls)
      · have hstep₂ : DihedralStepB3 (false, s.opp) (true, sk) :=
          (List.isChain_cons_cons.mp hb3.tail).1
        rw [dihedralStepB3_false_iff] at hstep₂
        have hsk : sk = s.opp := by
          rcases hstep₂ with ⟨habs, _⟩ | ⟨_, hsk⟩
          · cases habs
          · exact hsk
        have hmemk : (true, sk, yk) ∈ (false, s, x) :: (false, s.opp, ym) ::
            (true, sk, yk) :: ks :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hmem2 : l₂ ∈ (false, s, x) :: (false, s.opp, ym) :: (true, sk, yk) :: ks :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)
        have heq := hb1 (true, sk, yk) hmemk l₂ hmem2 rfl hlt
        rw [hsk, hls] at heq
        cases s <;> simp at heq

private lemma valid_pairwise_same_sign_le :
    ∀ {w : List DihedralOffLetter},
      IsDihedralValidOffWord w →
      w.Pairwise (fun l₁ l₂ ↦ l₁.2.1 = l₂.2.1 → l₁.2.2 ≤ l₂.2.2)
  | [], _ => .nil
  | l₁ :: ws, hw => by
    refine List.pairwise_cons.mpr ⟨fun l₂ hl₂ hs ↦ ?_,
      valid_pairwise_same_sign_le (isDihedralValidOffWord_tail hw)⟩
    have hw' := hw
    rw [isDihedralValidOffWord_def] at hw'
    rcases hw' with ⟨_, _, hb3, hb4, hb5⟩
    cases hb₁ : l₁.1 <;> cases hb₂ : l₂.1
    · exact (List.pairwise_cons.mp hb4).1 l₂ hl₂ (hb₁.trans hb₂.symm) hs
    · rcases l₁ with ⟨b₁, s₁, x₁⟩; cases hb₁
      exact valid_false_true_le hw hl₂ hb₂ hs.symm
    · rcases l₁ with ⟨b₁, s₁, x₁⟩; cases hb₁
      cases ws with
      | nil => simp at hl₂
      | cons m ms =>
        have hstep : DihedralStepB3 (true, s₁) (m.1, m.2.1) := (List.isChain_cons_cons.mp hb3).1
        rw [dihedralStepB3_true_iff] at hstep
        rcases hstep with ⟨hm_f, hm_s⟩
        have hxm : x₁ ≤ m.2.2 := (List.isChain_cons_cons.mp hb5).1 hm_s.symm
        rcases List.mem_cons.mp hl₂ with rfl | hms
        · exact hxm
        · have hw_tail := isDihedralValidOffWord_tail hw
          rw [isDihedralValidOffWord_def] at hw_tail
          have hml2 : m.2.2 ≤ l₂.2.2 :=
            (List.pairwise_cons.mp hw_tail.2.2.2.1).1 l₂ hms (hm_f.trans hb₂.symm)
              (hm_s.trans hs)
          exact le_trans hxm hml2
    · exact (List.pairwise_cons.mp hb4).1 l₂ hl₂ (hb₁.trans hb₂.symm) hs

private lemma dihedralSignVars_sorted (s : DihedralSign) :
    ∀ {w : List DihedralOffLetter},
      IsDihedralValidOffWord w → (dihedralSignVars s w).Pairwise (· ≤ ·)
  | [], _ => by simp [dihedralSignVars]
  | l :: ws, hw => by
    have ih := dihedralSignVars_sorted s (isDihedralValidOffWord_tail hw)
    have hpair := List.pairwise_cons.mp (valid_pairwise_same_sign_le hw)
    by_cases hs : l.2.1 = s
    · have heq : dihedralSignVars s (l :: ws) = l.2.2 :: dihedralSignVars s ws := by
        simp [dihedralSignVars, hs]
      rw [heq]
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih⟩
      obtain ⟨m, hm, hms, rfl⟩ := mem_dihedralSignVars hy
      exact hpair.1 m hm (hs.trans hms.symm)
    · have heq : dihedralSignVars s (l :: ws) = dihedralSignVars s ws := by
        simp [dihedralSignVars, hs]
      rw [heq]
      exact ih

/-- For every valid dihedral off-diagonal word `w`, the `.pos`-variable index list
`dihedralPosVars w` is sorted (`Pairwise (· ≤ ·)`). -/
theorem dihedralPosVars_sorted {w : List DihedralOffLetter} (hw : IsDihedralValidOffWord w) :
    (dihedralPosVars w).Pairwise (· ≤ ·) :=
  dihedralSignVars_sorted .pos hw

/-- For every valid dihedral off-diagonal word `w`, the `.neg`-variable index list
`dihedralNegVars w` is sorted (`Pairwise (· ≤ ·)`). -/
theorem dihedralNegVars_sorted {w : List DihedralOffLetter} (hw : IsDihedralValidOffWord w) :
    (dihedralNegVars w).Pairwise (· ≤ ·) :=
  dihedralSignVars_sorted .neg hw

/-- Source row index in `Fin 2` of the elementary matrix realized by `l : DihedralOffLetter` on
generic traceless matrices. -/
@[expose] def dihedralLetterRow (l : DihedralOffLetter) : Fin 2 :=
  match l.1, l.2.1 with
  | false, .pos => 1
  | false, .neg => 0
  | true, .pos => 0
  | true, .neg => 1

/-- Target column index in `Fin 2` of the elementary matrix realized by `l : DihedralOffLetter` on
generic traceless matrices. -/
@[expose] def dihedralLetterCol (l : DihedralOffLetter) : Fin 2 :=
  match l.1, l.2.1 with
  | false, .pos => 0
  | false, .neg => 1
  | true, .pos => 1
  | true, .neg => 0

/-- Generic polynomial coordinate (`1` for $b_k$, `2` for $c_k$) matching
`l : DihedralOffLetter`. -/
@[expose] def dihedralLetterCoord (l : DihedralOffLetter) : Fin 3 :=
  match l.2.1 with
  | .pos => 2
  | .neg => 1

private lemma letterCol_eq_letterRow_of_dihedralStepB3 {l₁ l₂ : DihedralOffLetter}
    (h : DihedralStepB3 (l₁.1, l₁.2.1) (l₂.1, l₂.2.1)) :
    dihedralLetterCol l₁ = dihedralLetterRow l₂ := by
  rcases l₁ with ⟨_ | _, _ | _, _⟩ <;> rcases l₂ with ⟨_ | _, _ | _, _⟩
  all_goals
    try (rw [dihedralStepB3_false_iff] at h)
    try (rw [dihedralStepB3_true_iff] at h)
    simp_all [dihedralLetterCol, dihedralLetterRow]

/-- Distinguishing matrix entry `(r, c)` of `m.toPoly n ω` evaluated on generic traceless matrices.
-/
@[expose] def DihedralNormalMonomial.targetEntry (m : DihedralNormalMonomial) : Fin 2 × Fin 2 :=
  match m.offs with
  | [] => (0, 0)
  | l :: ws =>
      (dihedralLetterRow l, dihedralLetterCol ((l :: ws).getLast (List.cons_ne_nil l ws)))

/-- Definitional formula for `DihedralNormalMonomial.targetEntry`. -/
theorem DihedralNormalMonomial.targetEntry_def (m : DihedralNormalMonomial) :
    m.targetEntry =
      match m.offs with
      | [] => (0, 0)
      | l :: ws =>
          (dihedralLetterRow l, dihedralLetterCol ((l :: ws).getLast (List.cons_ne_nil l ws))) :=
  rfl

/-- Total multidegree of `m : DihedralNormalMonomial` in variable slots `0` ($a_k$), `1` ($b_k$),
and `2` ($c_k$). -/
@[expose] noncomputable def DihedralNormalMonomial.multideg (m : DihedralNormalMonomial) :
    Fin 3 × ℕ →₀ ℕ :=
  listMultideg 0 m.evens + listMultideg 2 (dihedralPosVars m.offs) +
    listMultideg 1 (dihedralNegVars m.offs)

/-- Definitional formula for `DihedralNormalMonomial.multideg`. -/
theorem DihedralNormalMonomial.multideg_def (m : DihedralNormalMonomial) :
    m.multideg =
      listMultideg 0 m.evens + listMultideg 2 (dihedralPosVars m.offs) +
        listMultideg 1 (dihedralNegVars m.offs) := rfl

private lemma listMultideg_apply_same (slot : Fin 3) (l : List ℕ) (k : ℕ) :
    listMultideg slot l (slot, k) = l.count k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [listMultideg_cons, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, true_and,
      ih, List.count_cons]
    by_cases h : a = k
    · subst h; simp [add_comm]
    · simp [h]

private lemma listMultideg_apply_other {slot slot' : Fin 3} (h : slot ≠ slot') (l : List ℕ)
    (k : ℕ) : listMultideg slot l (slot', k) = 0 := by
  induction l with
  | nil => simp
  | cons a as ih => simp [listMultideg_cons, h, ih]

private lemma sorted_eq_of_listMultideg_eq (slot : Fin 3) {l₁ l₂ : List ℕ}
    (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·))
    (h : ∀ k, listMultideg slot l₁ (slot, k) = listMultideg slot l₂ (slot, k)) :
    l₁ = l₂ :=
  (List.perm_iff_count.mpr fun k ↦ by
    simpa [listMultideg_apply_same] using h k).eq_of_pairwise' hs₁ hs₂

private lemma dihedralNegVars_eq_nil_of_true_pos {x : ℕ} {ws : List DihedralOffLetter}
    (hw : IsDihedralValidOffWord ((true, .pos, x) :: ws)) :
    dihedralNegVars ((true, .pos, x) :: ws) = [] := by
  rw [dihedralNegVars_cons, ite_eq_right (fun h ↦ by cases h), dihedralNegVars_def,
    List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro l hl
  have hs := valid_true_head_all_sign hw l hl
  simp [hs]

private lemma dihedralPosVars_eq_nil_of_true_neg {x : ℕ} {ws : List DihedralOffLetter}
    (hw : IsDihedralValidOffWord ((true, .neg, x) :: ws)) :
    dihedralPosVars ((true, .neg, x) :: ws) = [] := by
  rw [dihedralPosVars_cons, ite_eq_right (fun h ↦ by cases h), dihedralPosVars_def,
    List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro l hl
  have hs := valid_true_head_all_sign hw l hl
  simp [hs]

private lemma dihedralOffWord_eq_nil_of_vars_nil :
    ∀ {w : List DihedralOffLetter},
      dihedralPosVars w = [] → dihedralNegVars w = [] → w = []
  | [], _, _ => rfl
  | l :: ws, hp, hn => by
    rcases l with ⟨b, s, x⟩
    cases s
    · simp at hp
    · simp at hn

private lemma dihedralValidOffWord_eq_of_row_pos_neg :
    ∀ {w₁ w₂ : List DihedralOffLetter},
      IsDihedralValidOffWord w₁ → IsDihedralValidOffWord w₂ →
      dihedralPosVars w₁ = dihedralPosVars w₂ →
      dihedralNegVars w₁ = dihedralNegVars w₂ →
      (∀ l₁ l₂ ws₁ ws₂, w₁ = l₁ :: ws₁ → w₂ = l₂ :: ws₂ →
        dihedralLetterRow l₁ = dihedralLetterRow l₂) →
      w₁ = w₂
  | [], [], _, _, _, _, _ => rfl
  | [], l₂ :: ws₂, _, _, hp, hn, _ =>
    absurd (dihedralOffWord_eq_nil_of_vars_nil hp.symm hn.symm) (List.cons_ne_nil l₂ ws₂)
  | l₁ :: ws₁, [], _, _, hp, hn, _ =>
    absurd (dihedralOffWord_eq_nil_of_vars_nil hp hn) (List.cons_ne_nil l₁ ws₁)
  | l₁ :: ws₁, l₂ :: ws₂, hw₁, hw₂, hp, hn, hrow => by
    have hr := hrow l₁ l₂ ws₁ ws₂ rfl rfl
    have htag : l₁.1 = l₂.1 ∧ l₁.2.1 = l₂.2.1 := by
      rcases l₁ with ⟨_ | _, _ | _, x₁⟩ <;> rcases l₂ with ⟨_ | _, _ | _, x₂⟩
      · exact ⟨rfl, rfl⟩
      · simp [dihedralLetterRow] at hr
      · simp [dihedralLetterRow] at hr
      · have hp1 : dihedralPosVars ((false, .pos, x₁) :: ws₁) = [] :=
          hp.trans (dihedralPosVars_eq_nil_of_true_neg hw₂)
        simp at hp1
      · simp [dihedralLetterRow] at hr
      · exact ⟨rfl, rfl⟩
      · have hn1 : dihedralNegVars ((false, .neg, x₁) :: ws₁) = [] :=
          hn.trans (dihedralNegVars_eq_nil_of_true_pos hw₂)
        simp at hn1
      · simp [dihedralLetterRow] at hr
      · simp [dihedralLetterRow] at hr
      · have hn2 : dihedralNegVars ((false, .neg, x₂) :: ws₂) = [] :=
          hn.symm.trans (dihedralNegVars_eq_nil_of_true_pos hw₁)
        simp at hn2
      · exact ⟨rfl, rfl⟩
      · simp [dihedralLetterRow] at hr
      · have hp2 : dihedralPosVars ((false, .pos, x₂) :: ws₂) = [] :=
          hp.symm.trans (dihedralPosVars_eq_nil_of_true_neg hw₁)
        simp at hp2
      · simp [dihedralLetterRow] at hr
      · simp [dihedralLetterRow] at hr
      · exact ⟨rfl, rfl⟩
    have hhead : l₁ = l₂ ∧ dihedralPosVars ws₁ = dihedralPosVars ws₂ ∧
        dihedralNegVars ws₁ = dihedralNegVars ws₂ := by
      rcases l₁ with ⟨b₁, s₁, x₁⟩; rcases l₂ with ⟨b₂, s₂, x₂⟩
      rcases htag with ⟨hb, hs⟩; subst hb; subst hs
      cases s₁
      · rw [dihedralPosVars_cons, dihedralPosVars_cons, ite_eq_left rfl, ite_eq_left rfl,
          List.cons.injEq] at hp
        rw [dihedralNegVars_cons, dihedralNegVars_cons,
          ite_eq_right (fun h ↦ by cases h), ite_eq_right (fun h ↦ by cases h)] at hn
        exact ⟨Prod.ext rfl (Prod.ext rfl hp.1), hp.2, hn⟩
      · rw [dihedralPosVars_cons, dihedralPosVars_cons,
          ite_eq_right (fun h ↦ by cases h), ite_eq_right (fun h ↦ by cases h)] at hp
        rw [dihedralNegVars_cons, dihedralNegVars_cons, ite_eq_left rfl, ite_eq_left rfl,
          List.cons.injEq] at hn
        exact ⟨Prod.ext rfl (Prod.ext rfl hn.1), hp, hn.2⟩
    rcases hhead with ⟨rfl, hps, hns⟩
    congr 1
    refine dihedralValidOffWord_eq_of_row_pos_neg (isDihedralValidOffWord_tail hw₁)
      (isDihedralValidOffWord_tail hw₂) hps hns fun k₁ k₂ ks₁ ks₂ hw₁_eq hw₂_eq ↦ ?_
    have hw₁' := hw₁; have hw₂' := hw₂
    rw [isDihedralValidOffWord_def] at hw₁' hw₂'
    have hs₁ : DihedralStepB3 (l₁.1, l₁.2.1) (k₁.1, k₁.2.1) := by
      rw [hw₁_eq] at hw₁'; exact (List.isChain_cons_cons.mp hw₁'.2.2.1).1
    have hs₂ : DihedralStepB3 (l₁.1, l₁.2.1) (k₂.1, k₂.2.1) := by
      rw [hw₂_eq] at hw₂'; exact (List.isChain_cons_cons.mp hw₂'.2.2.1).1
    exact (letterCol_eq_letterRow_of_dihedralStepB3 hs₁).symm.trans
      (letterCol_eq_letterRow_of_dihedralStepB3 hs₂)

private lemma dihedralNormalMonomial_eq_of_targetEntry_and_multideg
    {m₁ m₂ : DihedralNormalMonomial} (ht : m₁.targetEntry = m₂.targetEntry)
    (hm : m₁.multideg = m₂.multideg) : m₁ = m₂ := by
  have hev : m₁.evens = m₂.evens :=
    sorted_eq_of_listMultideg_eq 0 m₁.evens_sorted m₂.evens_sorted fun k ↦ by
      have hk := DFunLike.congr_fun hm (0, k)
      simpa [DihedralNormalMonomial.multideg_def, listMultideg_apply_other] using hk
  have hpos : dihedralPosVars m₁.offs = dihedralPosVars m₂.offs :=
    sorted_eq_of_listMultideg_eq 2 (dihedralPosVars_sorted m₁.offs_valid)
      (dihedralPosVars_sorted m₂.offs_valid) fun k ↦ by
        have hk := DFunLike.congr_fun hm (2, k)
        simpa [DihedralNormalMonomial.multideg_def, listMultideg_apply_other] using hk
  have hneg : dihedralNegVars m₁.offs = dihedralNegVars m₂.offs :=
    sorted_eq_of_listMultideg_eq 1 (dihedralNegVars_sorted m₁.offs_valid)
      (dihedralNegVars_sorted m₂.offs_valid) fun k ↦ by
        have hk := DFunLike.congr_fun hm (1, k)
        simpa [DihedralNormalMonomial.multideg_def, listMultideg_apply_other] using hk
  have hoffs : m₁.offs = m₂.offs :=
    dihedralValidOffWord_eq_of_row_pos_neg m₁.offs_valid m₂.offs_valid hpos hneg
      fun l₁ l₂ ws₁ ws₂ h₁ h₂ ↦ by
        have ht' := ht
        rw [DihedralNormalMonomial.targetEntry_def, DihedralNormalMonomial.targetEntry_def,
          h₁, h₂] at ht'
        exact congrArg Prod.fst ht'
  exact DihedralNormalMonomial.ext hev hoffs

end DihedralNormalRecovery

/-! ### 3. Generic Traceless Matrix Evaluation and `\label{Lema11}` -/

section DihedralGenericEval

private noncomputable def mvE (r c : Fin 2) (p : MvPolynomial (Fin 3 × ℕ) ℂ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) :=
  Matrix.of fun i j ↦ if i = r ∧ j = c then p else 0

private lemma mvE_apply (r c i j : Fin 2) (p : MvPolynomial (Fin 3 × ℕ) ℂ) :
    mvE r c p i j = if i = r ∧ j = c then p else 0 := rfl

private lemma mvE_mul_mvE (r₁ c₁ r₂ c₂ : Fin 2) (p q : MvPolynomial (Fin 3 × ℕ) ℂ) :
    mvE r₁ c₁ p * mvE r₂ c₂ q = if c₁ = r₂ then mvE r₁ c₂ (p * q) else 0 := by
  fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [mvE, Matrix.mul_apply])

private lemma diagonal_mul_mvE (p q : MvPolynomial (Fin 3 × ℕ) ℂ) (r c : Fin 2)
    (s : MvPolynomial (Fin 3 × ℕ) ℂ) :
    Matrix.diagonal ![p, q] * mvE r c s =
      mvE r c ((if r = 0 then p else q) * s) := by
  fin_cases r <;> fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [mvE, Matrix.mul_apply])

private noncomputable def dihedralAevalMat (x : Fin 3 × ℕ → ℂ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toRingHom := (MvPolynomial.aeval x).toRingHom.mapMatrix
  commutes' c := by
    refine Matrix.ext fun r s ↦ ?_
    by_cases h : r = s <;> simp [Matrix.algebraMap_eq_diagonal, h]

private lemma dihedralAevalMat_genericSl2Aut {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ))
    (x : Fin 3 × ℕ → ℂ) (g : G) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :
    dihedralAevalMat x (genericSl2Aut φ g M) = (pglConjHom.comp φ) g (dihedralAevalMat x M) := by
  rw [genericSl2Aut_apply, MonoidHom.comp_apply]
  induction φ g using ProjGenLinGroup.induction_on with | mk B =>
  rw [pglGenericConjHom_mk_apply, pglConjHom_mk_apply]
  ext r s
  simp [dihedralAevalMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma dihedralAevalMat_comp_liftG {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ))
    (x : Fin 3 × ℕ → ℂ) :
    (dihedralAevalMat x).comp (FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat) =
      FreeAlgebra.liftG ℂ (pglConjHom.comp φ) (fun i ↦ dihedralAevalMat x (genericSl2Mat i)) := by
  apply FreeAlgebra.hom_ext; funext ⟨i, g⟩
  simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.liftG_ι]
  exact dihedralAevalMat_genericSl2Aut φ x g (genericSl2Mat i)

private noncomputable abbrev dihedralGenEv (n : ℕ) [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    FreeAlgebra ℂ (ℕ × DihedralGroup n) →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) :=
  FreeAlgebra.liftG ℂ (genericSl2Aut (dihedralPGLAction n ω hω)) genericSl2Mat

private lemma genEv_point_eval {n : ℕ} [NeZero n] {ω : ℂ} (hω : IsPrimitiveRoot ω n)
    (x : Fin 3 × ℕ → ℂ) (f : FreeAlgebra ℂ (ℕ × DihedralGroup n)) :
    dihedralAevalMat x (dihedralGenEv n hω f) =
      FreeAlgebra.liftG ℂ (dihedralCanonicalAut n ω hω)
        (fun k ↦ Matrix.of ![![x (0, k), x (1, k)], ![x (2, k), -x (0, k)]]) f := by
  have hcomp := DFunLike.congr_fun (dihedralAevalMat_comp_liftG (dihedralPGLAction n ω hω) x) f
  simp only [AlgHom.comp_apply] at hcomp
  have hmat : (fun i ↦ dihedralAevalMat x (genericSl2Mat i)) =
      fun k ↦ Matrix.of ![![x (0, k), x (1, k)], ![x (2, k), -x (0, k)]] := by
    funext k; ext r s; fin_cases r <;> fin_cases s <;> simp [dihedralAevalMat]
  rwa [hmat] at hcomp

private lemma genEv_dihedralE_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (k : ℕ) :
    dihedralGenEv n hω (dihedralE n ω 0 k) =
      Matrix.diagonal ![MvPolynomial.X (0, k), -MvPolynomial.X (0, k)] := by
  have h10 : (0 : ZMod n) ≠ 1 := by
    have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero.symm
  have hm10 : (0 : ZMod n) ≠ -1 := by
    have : Fact (1 < n) := ⟨by omega⟩; exact (neg_ne_zero.mpr one_ne_zero).symm
  refine Matrix.ext fun r s ↦ ?_
  apply MvPolynomial.funext; intro x
  let v : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun j ↦ Matrix.of ![![x (0, j), x (1, j)], ![x (2, j), -x (0, j)]]
  have hrhs : FreeAlgebra.liftG ℂ (dihedralCanonicalAut n ω hω) v (dihedralE n ω 0 k) =
      Matrix.diagonal ![x (0, k), -x (0, k)] := by
    rw [liftG_dihedralE, groupAlgebraRep_dihedralRotIdem_sl2 hn ω hω]
    ext a b; fin_cases a <;> fin_cases b <;> simp [h10, hm10]
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M r s)
    ((genEv_point_eval hω x (dihedralE n ω 0 k)).trans hrhs)
  fin_cases r <;> fin_cases s <;> simpa [dihedralAevalMat] using h0

private lemma genEv_dihedralOffLetterPoly {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (l : DihedralOffLetter) :
    dihedralGenEv n hω (dihedralOffLetterPoly n ω l) =
      mvE (dihedralLetterRow l) (dihedralLetterCol l)
        (MvPolynomial.X (dihedralLetterCoord l, l.2.2)) := by
  have h10 : (1 : ZMod n) ≠ 0 := by have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero
  have hm10 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr h10
  have h1m1 : (1 : ZMod n) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      have ha := congrArg (· + (1 : ZMod n)) h
      rw [neg_add_cancel] at ha
      rw [Nat.cast_two, show (2 : ZMod n) = (1 : ZMod n) + 1 by norm_num]; exact ha
    exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)) (by omega)
  have hm11 : (-1 : ZMod n) ≠ 1 := h1m1.symm
  refine Matrix.ext fun r s ↦ ?_
  apply MvPolynomial.funext; intro x
  let v : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun j ↦ Matrix.of ![![x (0, j), x (1, j)], ![x (2, j), -x (0, j)]]
  rcases l with ⟨_ | _, _ | _, k⟩
  · have hrhs : FreeAlgebra.liftG ℂ (dihedralCanonicalAut n ω hω) v
        (dihedralOffLetterPoly n ω (false, .pos, k)) =
        Matrix.of ![![0, 0], ![x (2, k), 0]] := by
      rw [dihedralOffLetterPoly_mk, dihedralSignedOp_false, DihedralSign.toZMod_pos,
        liftG_dihedralE, groupAlgebraRep_dihedralRotIdem_sl2 hn ω hω]
      ext a b; fin_cases a <;> fin_cases b <;> simp [h10, h1m1]
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M r s)
      ((genEv_point_eval hω x (dihedralOffLetterPoly n ω (false, .pos, k))).trans hrhs)
    fin_cases r <;> fin_cases s <;>
      simpa [dihedralAevalMat, mvE, dihedralLetterRow, dihedralLetterCol,
        dihedralLetterCoord] using h0
  · have hrhs : FreeAlgebra.liftG ℂ (dihedralCanonicalAut n ω hω) v
        (dihedralOffLetterPoly n ω (false, .neg, k)) =
        Matrix.of ![![0, x (1, k)], ![0, 0]] := by
      rw [dihedralOffLetterPoly_mk, dihedralSignedOp_false, DihedralSign.toZMod_neg,
        liftG_dihedralE, groupAlgebraRep_dihedralRotIdem_sl2 hn ω hω]
      ext a b; fin_cases a <;> fin_cases b <;> simp [hm10, hm11]
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M r s)
      ((genEv_point_eval hω x (dihedralOffLetterPoly n ω (false, .neg, k))).trans hrhs)
    fin_cases r <;> fin_cases s <;>
      simpa [dihedralAevalMat, mvE, dihedralLetterRow, dihedralLetterCol,
        dihedralLetterCoord] using h0
  · have hrhs : FreeAlgebra.liftG ℂ (dihedralCanonicalAut n ω hω) v
        (dihedralOffLetterPoly n ω (true, .pos, k)) =
        Matrix.of ![![0, x (2, k)], ![0, 0]] := by
      rw [dihedralOffLetterPoly_mk, dihedralSignedOp_true, DihedralSign.toZMod_pos,
        liftG_dihedralHE, groupAlgebraRep_dihedralRefl_mul_rotIdem_sl2 hn ω hω]
      ext a b; fin_cases a <;> fin_cases b <;> simp [h10, h1m1]
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M r s)
      ((genEv_point_eval hω x (dihedralOffLetterPoly n ω (true, .pos, k))).trans hrhs)
    fin_cases r <;> fin_cases s <;>
      simpa [dihedralAevalMat, mvE, dihedralLetterRow, dihedralLetterCol,
        dihedralLetterCoord] using h0
  · have hrhs : FreeAlgebra.liftG ℂ (dihedralCanonicalAut n ω hω) v
        (dihedralOffLetterPoly n ω (true, .neg, k)) =
        Matrix.of ![![0, 0], ![x (1, k), 0]] := by
      rw [dihedralOffLetterPoly_mk, dihedralSignedOp_true, DihedralSign.toZMod_neg,
        liftG_dihedralHE, groupAlgebraRep_dihedralRefl_mul_rotIdem_sl2 hn ω hω]
      ext a b; fin_cases a <;> fin_cases b <;> simp [hm10, hm11]
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M r s)
      ((genEv_point_eval hω x (dihedralOffLetterPoly n ω (true, .neg, k))).trans hrhs)
    fin_cases r <;> fin_cases s <;>
      simpa [dihedralAevalMat, mvE, dihedralLetterRow, dihedralLetterCol,
        dihedralLetterCoord] using h0

private lemma genEv_dihedralEvenWordPoly {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (evens : List ℕ) :
    dihedralGenEv n hω (dihedralEvenWordPoly n ω evens) =
      Matrix.diagonal ![MvPolynomial.monomial (listMultideg 0 evens) (1 : ℂ),
        MvPolynomial.monomial (listMultideg 0 evens) ((-1 : ℂ) ^ evens.length)] := by
  induction evens with
  | nil =>
    simp only [dihedralEvenWordPoly_nil, map_one, listMultideg_nil, List.length_nil, pow_zero,
      MvPolynomial.monomial_zero']
    ext r s; fin_cases r <;> fin_cases s <;> simp
  | cons a as ih =>
    rw [dihedralEvenWordPoly_cons, map_mul, genEv_dihedralE_zero hn hω a, ih,
      Matrix.diagonal_mul_diagonal]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [listMultideg_cons, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, pow_succ']

private lemma genEv_dihedralOffWordPoly_of_ne_nil {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ∀ (w : List DihedralOffLetter) (hne : w ≠ []),
      IsDihedralValidOffWord w →
      dihedralGenEv n hω (dihedralOffWordPoly n ω w) =
        mvE (dihedralLetterRow (w.head hne)) (dihedralLetterCol (w.getLast hne))
          (MvPolynomial.monomial
            (listMultideg 2 (dihedralPosVars w) + listMultideg 1 (dihedralNegVars w)) (1 : ℂ))
  | [], hne, _ => absurd rfl hne
  | [l], _, _ => by
    rw [dihedralOffWordPoly_cons, dihedralOffWordPoly_nil, mul_one,
      genEv_dihedralOffLetterPoly hn hω]
    rcases l with ⟨b, _ | _, k⟩
    · simp [dihedralLetterCoord, MvPolynomial.X]
    · simp [dihedralLetterCoord, MvPolynomial.X]
  | l₁ :: l₂ :: ws, _, hw => by
    have ih := genEv_dihedralOffWordPoly_of_ne_nil hn hω (l₂ :: ws) (List.cons_ne_nil _ _)
      (isDihedralValidOffWord_tail hw)
    have hstep : DihedralStepB3 (l₁.1, l₁.2.1) (l₂.1, l₂.2.1) := by
      rw [isDihedralValidOffWord_def] at hw
      exact (List.isChain_cons_cons.mp hw.2.2.1).1
    have hcr := letterCol_eq_letterRow_of_dihedralStepB3 hstep
    rw [dihedralOffWordPoly_cons, map_mul, genEv_dihedralOffLetterPoly hn hω, ih, mvE_mul_mvE,
      List.head_cons, ite_eq_left hcr, List.head_cons,
      List.getLast_cons (List.cons_ne_nil l₂ ws)]
    congr 1
    rcases l₁ with ⟨b₁, _ | _, k₁⟩
    · simp [dihedralLetterCoord, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc]
    · simp [dihedralLetterCoord, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      abel

private lemma genEv_toPoly_of_offs_eq_nil {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {u : DihedralNormalMonomial} (hnil : u.offs = []) :
    dihedralGenEv n hω (u.toPoly n ω) =
      Matrix.diagonal ![MvPolynomial.monomial u.multideg (1 : ℂ),
        MvPolynomial.monomial u.multideg ((-1 : ℂ) ^ u.evens.length)] := by
  simp [DihedralNormalMonomial.toPoly_def, DihedralNormalMonomial.multideg_def, hnil,
    genEv_dihedralEvenWordPoly hn hω]

private lemma genEv_toPoly_of_offs_ne_nil {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {u : DihedralNormalMonomial} (hne : u.offs ≠ []) :
    dihedralGenEv n hω (u.toPoly n ω) =
      mvE u.targetEntry.1 u.targetEntry.2
        (MvPolynomial.monomial u.multideg
          (if u.targetEntry.1 = 0 then (1 : ℂ) else (-1 : ℂ) ^ u.evens.length)) := by
  cases h : u.offs with
  | nil => exact absurd h hne
  | cons l ws =>
    rw [DihedralNormalMonomial.toPoly_def, map_mul, genEv_dihedralEvenWordPoly hn hω, h,
      genEv_dihedralOffWordPoly_of_ne_nil hn hω (l :: ws) (List.cons_ne_nil _ _)
        (h ▸ u.offs_valid),
      diagonal_mul_mvE]
    have hte : u.targetEntry =
        (dihedralLetterRow l, dihedralLetterCol ((l :: ws).getLast (List.cons_ne_nil l ws))) := by
      rw [DihedralNormalMonomial.targetEntry_def, h]
    rw [hte, List.head_cons]
    congr 1
    split_ifs <;>
      simp [DihedralNormalMonomial.multideg_def, h, MvPolynomial.monomial_mul_monomial, add_assoc]

private lemma multideg_ne_of_offs_nil {u v : DihedralNormalMonomial}
    (hu : u.offs = []) (hv : v.offs ≠ []) : u.multideg ≠ v.multideg := by
  intro hm
  have hex : dihedralPosVars v.offs ≠ [] ∨ dihedralNegVars v.offs ≠ [] := by
    cases h : v.offs with
    | nil => exact absurd h hv
    | cons l ws =>
      rcases l with ⟨b, _ | _, k⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
  rcases hex with hp | hn_ne
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hp
    have hcnt : 0 < (dihedralPosVars v.offs).count k := List.count_pos_iff.mpr hk
    have h2 := DFunLike.congr_fun hm (2, k)
    simp only [DihedralNormalMonomial.multideg_def, hu, dihedralPosVars_nil,
      dihedralNegVars_nil, listMultideg_nil, add_zero, Finsupp.add_apply,
      listMultideg_apply_other (by decide : (0 : Fin 3) ≠ 2),
      listMultideg_apply_other (by decide : (1 : Fin 3) ≠ 2), zero_add,
      listMultideg_apply_same] at h2
    omega
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hn_ne
    have hcnt : 0 < (dihedralNegVars v.offs).count k := List.count_pos_iff.mpr hk
    have h1 := DFunLike.congr_fun hm (1, k)
    simp only [DihedralNormalMonomial.multideg_def, hu, dihedralPosVars_nil,
      dihedralNegVars_nil, listMultideg_nil, add_zero, Finsupp.add_apply,
      listMultideg_apply_other (by decide : (0 : Fin 3) ≠ 1),
      listMultideg_apply_other (by decide : (2 : Fin 3) ≠ 1), zero_add,
      listMultideg_apply_same] at h1
    omega

private lemma coeff_genEv_toPoly_targetEntry_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (m : DihedralNormalMonomial) :
    ((dihedralGenEv n hω (m.toPoly n ω)) m.targetEntry.1 m.targetEntry.2).coeff m.multideg =
      if m.targetEntry.1 = 0 then (1 : ℂ) else (-1 : ℂ) ^ m.evens.length := by
  by_cases hnil : m.offs = []
  · have ht0 : m.targetEntry = (0, 0) := by
      rw [DihedralNormalMonomial.targetEntry_def, hnil]
    rw [genEv_toPoly_of_offs_eq_nil hn hω hnil, ht0]
    simp [MvPolynomial.coeff_monomial]
  · rw [genEv_toPoly_of_offs_ne_nil hn hω hnil, mvE_apply, ite_eq_left ⟨rfl, rfl⟩,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

private lemma coeff_genEv_toPoly_targetEntry_of_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {m m₀ : DihedralNormalMonomial} (hmm : m ≠ m₀) :
    ((dihedralGenEv n hω (m.toPoly n ω)) m₀.targetEntry.1 m₀.targetEntry.2).coeff m₀.multideg =
      0 := by
  by_cases hnil_m : m.offs = []
  · have hne_deg : m.multideg ≠ m₀.multideg := by
      by_cases hnil_m0 : m₀.offs = []
      · exact fun hm ↦ hmm (dihedralNormalMonomial_eq_of_targetEntry_and_multideg
          (by simp [DihedralNormalMonomial.targetEntry_def, hnil_m, hnil_m0]) hm)
      · exact multideg_ne_of_offs_nil hnil_m hnil_m0
    rw [genEv_toPoly_of_offs_eq_nil hn hω hnil_m]
    rcases m₀.targetEntry with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> simp [MvPolynomial.coeff_monomial, hne_deg]
  · rw [genEv_toPoly_of_offs_ne_nil hn hω hnil_m, mvE_apply]
    by_cases ht : m₀.targetEntry.1 = m.targetEntry.1 ∧ m₀.targetEntry.2 = m.targetEntry.2
    · rw [ite_eq_left ht]
      have hne_deg : m.multideg ≠ m₀.multideg := by
        by_cases hnil_m0 : m₀.offs = []
        · exact (multideg_ne_of_offs_nil hnil_m0 hnil_m).symm
        · exact fun hm ↦ hmm (dihedralNormalMonomial_eq_of_targetEntry_and_multideg
            (Prod.ext ht.1.symm ht.2.symm) hm)
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne_deg]
    · rw [ite_eq_right ht, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma toPoly_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    Function.Injective (DihedralNormalMonomial.toPoly n ω) := by
  intro m₁ m₂ heq
  by_contra hne
  have h1 := coeff_genEv_toPoly_targetEntry_self hn hω m₁
  have h2 := coeff_genEv_toPoly_targetEntry_of_ne hn hω (Ne.symm hne) (m₀ := m₁)
  rw [heq] at h1
  rw [h1] at h2
  split_ifs at h2
  · exact one_ne_zero h2
  · exact pow_ne_zero m₁.evens.length (by norm_num : (-1 : ℂ) ≠ 0) h2

/-- **Linear independence of normal-form monomials** (`\label{Lema11}`): for $n \ge 3$ and any
primitive $n$-th root of unity $\omega \in \mathbb{C}$, no nontrivial $\mathbb{C}$-linear
combination of `dihedralNormalBasis n ω` is a weak $D_n$-identity of
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ under `dihedralCanonicalAut n ω hω`. -/
theorem finsupp_dihedralNormalBasis_eq_zero_of_mem_weakGTIdeal {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (ω : ℂ) (hω : IsPrimitiveRoot ω n) (c : dihedralNormalBasis n ω →₀ ℂ)
    (hc : (∑ b ∈ c.support, c b • b.1) ∈
      Algebra.weakGTIdeal ℂ ℕ (dihedralCanonicalAut n ω hω)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    c = 0 := by
  classical
  have hgen : dihedralGenEv n hω (∑ b ∈ c.support, c b • b.1) = 0 :=
    (liftG_genericSl2Mat_eq_zero_iff_mem_weakGTIdeal (dihedralPGLAction n ω hω) _).mpr hc
  ext b₀
  rw [Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨m₀, hm₀⟩ := b₀.2
  have hcoeff0 :
      ((dihedralGenEv n hω (∑ b ∈ c.support, c b • b.1))
        m₀.targetEntry.1 m₀.targetEntry.2).coeff m₀.multideg = 0 := by
    rw [hgen]; simp
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff0
  have hterm : ∀ b ∈ c.support,
      c b * ((dihedralGenEv n hω b.1) m₀.targetEntry.1 m₀.targetEntry.2).coeff m₀.multideg =
        if b = b₀ then
          c b₀ * (if m₀.targetEntry.1 = 0 then (1 : ℂ) else (-1 : ℂ) ^ m₀.evens.length)
        else 0 := by
    intro b _
    obtain ⟨m, hm⟩ := b.2
    have hbm : b = b₀ ↔ m = m₀ :=
      ⟨fun h ↦ toPoly_injective hn hω (hm.trans (congrArg Subtype.val h) |>.trans hm₀.symm),
       fun h ↦ Subtype.ext (hm.symm.trans (h ▸ hm₀))⟩
    by_cases hb : b = b₀
    · subst hb
      have hmm : m = m₀ := hbm.mp rfl
      subst hmm
      rw [← hm, coeff_genEv_toPoly_targetEntry_self hn hω m, ite_eq_left rfl]
    · have hmm : m ≠ m₀ := fun h ↦ hb (hbm.mpr h)
      rw [← hm, coeff_genEv_toPoly_targetEntry_of_ne hn hω hmm, mul_zero, ite_eq_right hb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff0
  by_cases hmem : b₀ ∈ c.support
  · simp only [hmem, ↓reduceIte, mul_eq_zero] at hcoeff0
    refine hcoeff0.resolve_right ?_
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (by norm_num)
  · exact Finsupp.notMem_support_iff.mp hmem

end DihedralGenericEval

/-! ### 4. Main Basis Theorems for Section 3 (Theorem 15) -/

section DihedralMainTheorems

/-- **Basis of weak $D_n$-identities for the canonical dihedral action** ($n \ge 3$): for any
primitive $n$-th root of unity $\omega \in \mathbb{C}$, the ten relation families in
`dihedralWeakBasis n ω` form a basis of the weak $D_n$-polynomial identities of
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ under `dihedralCanonicalAut n ω hω`. -/
theorem weakGTIdeal_dihedralPGLAction_eq_span {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ω : ℂ)
    (hω : IsPrimitiveRoot ω n) :
    Algebra.weakGTIdeal ℂ ℕ (dihedralCanonicalAut n ω hω)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
      FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) :=
  Algebra.weakGTIdeal_eq_weakGTIdealSpan_of_submodule_span
    (isGInvariantLieSubalgebra_dihedralCanonicalAut n ω hω)
    (dihedralWeakBasis_subset_weakGTIdeal hn ω hω)
    (span_quotient_dihedralNormalBasis_eq_top hn ω hω)
    (finsupp_dihedralNormalBasis_eq_zero_of_mem_weakGTIdeal hn ω hω)

/-- **Basis of weak $D_n$-identities for any faithful dihedral action** ($n \ge 3$, Theorem 15):
for every injective homomorphism $\varphi : D_n \to \mathrm{PGL}_2(\mathbb{C})$ with $n \ge 3$,
there exists a primitive $n$-th root of unity $\omega \in \mathbb{C}$ such that
`dihedralWeakBasis n ω` forms a basis of the weak $D_n$-polynomial identities of
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ under $\varphi$. -/
theorem weakGTIdeal_eq_span_dihedral {n : ℕ} (hn : 3 ≤ n) {φ : DihedralGroup n →* PGL(2, ℂ)}
    (hφ : Function.Injective φ) :
    have : NeZero n := ⟨by omega⟩
    ∃ (ω : ℂ) (_ : IsPrimitiveRoot ω n),
      Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨B, ω, hω, hB⟩ := exists_conj_eq_dihedralPGLAction hn hφ
  exact ⟨ω, hω,
    (weakGTIdeal_pglConjHom_eq_of_conj B hB).trans
      (weakGTIdeal_dihedralPGLAction_eq_span hn ω hω)⟩

end DihedralMainTheorems

end Papers.arxiv_2402_13986
