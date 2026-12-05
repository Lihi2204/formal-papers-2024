module

/- Source paper attribution (adapted work):
   Adapted from: Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   "X-matrices", arXiv:2403.17962, https://arxiv.org/abs/2403.17962.
   Copyright (c) 2024 Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.FieldTheory.IsRealClosed.Polynomial
public import Papers.arxiv_2403_17962.Bisymmetric

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# X-Companion Matrices

This module formalizes Subsection 6.1 (`Companion Matrices in X-form`) of `XMatrices240219.tex`
(`arXiv:2403.17962`):

1. **Standard companion matrix vs. X-matrices**: reuses `Matrix.companion` and
   `Matrix.charpoly_companion`, records that standard Frobenius companion matrices fail to be
   X-matrices for `n ≥ 3` (`Matrix.not_isXMatrix_companion_X_pow`), and shows that over an
   algebraically closed field every monic polynomial is realized by a diagonal X-matrix
   (`Matrix.exists_diagonal_charpoly_eq_of_isAlgClosed`).
2. **Rational odd-degree obstruction**: every odd-size X-matrix has its center entry as a root of
   its characteristic polynomial (`Matrix.IsXMatrix.isRoot_charpoly_center_of_odd`), so irreducible
   odd-degree polynomials without roots in `K` (such as `X^3 - 2 ∈ ℚ[X]`) have no X-companion
   matrix (`Matrix.not_exists_isXMatrix_charpoly_eq_X_pow_three_sub_two`).
3. **Real X-companion matrices (Theorem and Remark)**: over any real closed field `R` (and in
   particular over `ℝ`), every monic polynomial of degree `n` is the characteristic polynomial of
   an `n × n` X-matrix — both in the hybrid diagonal-plus-`2 × 2`-companion form
   (`Matrix.exists_isXMatrix_charpoly_eq_of_isRealClosed`,
   `Matrix.exists_real_isXMatrix_charpoly_eq`) and in the repaired full-companion X-form with `0`
   upper-left diagonal and `1` lower-left anti-diagonal
   (`Matrix.exists_xCompanionBlock_charpoly_eq_of_isRealClosed`).
4. **Bi-symmetric failure over `ℝ`**: bi-symmetric real X-matrices always have split characteristic
   polynomial (`Matrix.IsXMatrix.charpoly_eq_prod_bisymmetricEigenval`), so for `n ≥ 2` no
   bi-symmetric X-matrix realizes `X ^ (n - 2) * (X ^ 2 + 1)`
   (`Matrix.not_exists_bisymmetric_isXMatrix_charpoly_eq`).

## Main declarations

- `Matrix.not_isXMatrix_companion_X_pow`, `Matrix.exists_diagonal_charpoly_eq_of_isAlgClosed`.
- `Matrix.IsXMatrix.isRoot_charpoly_center_of_odd`,
  `Matrix.not_isRoot_rat_X_pow_three_sub_two`, `Matrix.irreducible_rat_X_pow_three_sub_two`,
  `Matrix.not_exists_isXMatrix_charpoly_eq_X_pow_three_sub_two`.
- `Matrix.xCompanionHybrid`, `Matrix.isXMatrix_xCompanionHybrid`,
  `Matrix.charpoly_xCompanionHybrid_even`, `Matrix.charpoly_xCompanionHybrid_odd`,
  `Matrix.xCompanionBlock`, `Matrix.xCompanionBlock_top_left_diag_eq_zero`,
  `Matrix.xCompanionBlock_bot_left_anti_eq_one`.
- `Matrix.exists_isXMatrix_charpoly_eq_of_isRealClosed`,
  `Matrix.exists_real_isXMatrix_charpoly_eq`,
  `Matrix.exists_xCompanionBlock_charpoly_eq_of_isRealClosed`.
- `Matrix.IsXMatrix.charpoly_eq_prod_bisymmetricEigenval`,
  `Matrix.not_exists_bisymmetric_isXMatrix_charpoly_eq`,
  `Matrix.not_exists_bisymmetric_isXMatrix_fin_two_charpoly_eq`.

## Source correspondence

- `XMatrices240219.tex`, Subsection 6.1 (`Companion Matrices in
  X-form`, `arXiv:2403.17962`):
  - Standard companion matrix `C` with `χ_C = f`: `Matrix.companion`, `Matrix.charpoly_companion`
    (`PaperLib.Algebra.HypergeometricGroupsDynamics.CompanionMatrix`), and
    `Matrix.not_isXMatrix_companion_X_pow`.
  - Algebraically closed diagonal case: `Matrix.exists_diagonal_charpoly_eq_of_isAlgClosed`.
  - Rational counterexample `t^3 - 2 ∈ ℚ[t]`:
    `Matrix.IsXMatrix.isRoot_charpoly_center_of_odd`,
    `Matrix.not_isRoot_rat_X_pow_three_sub_two`, `Matrix.irreducible_rat_X_pow_three_sub_two`,
    `Matrix.not_exists_isXMatrix_charpoly_eq_X_pow_three_sub_two`.
  - Theorem (`∃` X-companion matrix for every monic polynomial in `ℝ[t]`):
    `Matrix.exists_isXMatrix_charpoly_eq_of_isRealClosed`,
    `Matrix.exists_real_isXMatrix_charpoly_eq`.
  - Remark (alternative X-companion matrix with zero and anti-identity left blocks):
    `Matrix.xCompanionBlock`, `Matrix.xCompanionBlock_top_left_diag_eq_zero`,
    `Matrix.xCompanionBlock_bot_left_anti_eq_one`,
    `Matrix.exists_xCompanionBlock_charpoly_eq_of_isRealClosed`.
  - Bi-symmetric X-matrices cannot realize all monic polynomials over `ℝ`:
    `Matrix.IsXMatrix.charpoly_eq_prod_bisymmetricEigenval`,
    `Matrix.not_exists_bisymmetric_isXMatrix_charpoly_eq`,
    `Matrix.not_exists_bisymmetric_isXMatrix_fin_two_charpoly_eq`.

## Formalization Notes

- Subsection 6.1 (`XMatrices240219.tex`, lines 779–784 and 816–829): the `2 × 2` companion block
  `[[0, -β_j], [1, -γ_j]]` has characteristic polynomial `t^2 + γ_j t + β_j` rather than
  `t^2 + β_j t + γ_j` (and similarly `[[0, -α_1 α_k], [1, α_1 + α_k]]` has diagonal `-γ_j` at
  lower right, requiring `β_j` and `γ_j` to be swapped). Formalized with the repaired `2 × 2`
  block `[[0, -γ], [1, -β]]` in `Matrix.xCompanionHybrid` and `Matrix.xCompanionBlock`
  (with counterexample in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Matrix

open Polynomial
open PaperLib.Matrix (companion companion_apply)

section StandardAndAlgClosed

/-- For `n ≥ 3` over a nontrivial ring, the standard Frobenius companion matrix
`Matrix.companion n (X ^ n)` is not an X-matrix. -/
theorem not_isXMatrix_companion_X_pow {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (hn : 3 ≤ n) :
    ¬ (companion n (X ^ n : R[X])).IsXMatrix := by
  intro hX
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  have h10 : i₁ ≠ i₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₁, i₀] at hv
    omega
  have hrev : i₀ ≠ i₁.rev := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev, i₀, i₁] at hv
    omega
  have hz := hX.apply_eq_zero h10 hrev
  have hval : companion n (X ^ n : R[X]) i₁ i₀ = 1 := by
    rw [companion_apply]
    have hlt : i₀.val + 1 < n := by dsimp [i₀]; omega
    have heq : i₁.val = i₀.val + 1 := rfl
    simp [hlt, heq]
  rw [hval] at hz
  exact one_ne_zero hz

/-- Over an algebraically closed field `K`, every monic polynomial `f : K[X]` of degree `n` is the
characteristic polynomial of an `n × n` diagonal matrix (in particular, an X-matrix). -/
theorem exists_diagonal_charpoly_eq_of_isAlgClosed {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    ∃ d : Fin n → K, (diagonal d).IsXMatrix ∧ (diagonal d).charpoly = f := by
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.toList.length = n := by
    rw [Multiset.length_toList, hsplits.natDegree_eq_card_roots.symm, hdeg]
  let e : Fin n ≃ Fin f.roots.toList.length := finCongr hcard.symm
  let d : Fin n → K := fun i ↦ f.roots.toList[e i]
  refine ⟨d, isXMatrix_diagonal d, ?_⟩
  rw [charpoly_diagonal]
  have hprod : (∏ i : Fin n, (X - C (d i))) =
      ∏ j : Fin f.roots.toList.length, (X - C (f.roots.toList[j])) :=
    Fintype.prod_equiv e _ _ fun _ ↦ rfl
  have hofFn : List.ofFn (fun j : Fin f.roots.toList.length ↦ X - C f.roots.toList[j]) =
      f.roots.toList.map fun r ↦ X - C r := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  have hlist : (List.map (fun r ↦ X - C r) f.roots.toList).prod =
      (f.roots.map (fun r ↦ X - C r)).prod := by
    rw [← Multiset.prod_coe]
    congr 1
    rw [← Multiset.map_coe, Multiset.coe_toList]
  rw [hprod, ← Fin.prod_ofFn, hofFn, hlist, ← hsplits.eq_prod_roots_of_monic hf]

end StandardAndAlgClosed

section RationalCounterexample

/-- For odd `n`, the center entry `A ⟨n / 2, _⟩ ⟨n / 2, _⟩` of any X-matrix `A` over a commutative
ring is a root of `A.charpoly`. -/
theorem IsXMatrix.isRoot_charpoly_center_of_odd {n : ℕ} (hn : Odd n) {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) :
    A.charpoly.IsRoot
      (A ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
        ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩) := by
  rw [IsRoot.def, hA.charpoly_eq_odd hn, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]

/-- The polynomial `X ^ 3 - C 2 : ℚ[X]` has no rational roots. -/
theorem not_isRoot_rat_X_pow_three_sub_two (q : ℚ) :
    ¬ (X ^ 3 - C (2 : ℚ)).IsRoot q := by
  intro hq
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
  have hnum_den : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [← hq_eq, div_pow, div_eq_iff (pow_ne_zero 3 hden_ne)] at hq
    linear_combination hq
  have hz : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum_den
  have h2_num : (2 : ℤ) ∣ q.num := by
    have hprime : Prime (2 : ℤ) := Int.prime_two
    have hdvd : (2 : ℤ) ∣ q.num ^ 3 := ⟨(q.den : ℤ) ^ 3, hz⟩
    exact hprime.dvd_of_dvd_pow hdvd
  obtain ⟨k, hk⟩ := h2_num
  have hk3 : 4 * k ^ 3 = (q.den : ℤ) ^ 3 := by
    have h1 : (2 * k) ^ 3 = 2 * (q.den : ℤ) ^ 3 := by rw [← hk, hz]
    linarith
  have h2_den : (2 : ℤ) ∣ (q.den : ℤ) := by
    have hprime : Prime (2 : ℤ) := Int.prime_two
    have hdvd : (2 : ℤ) ∣ (q.den : ℤ) ^ 3 := ⟨2 * k ^ 3, by linarith⟩
    exact hprime.dvd_of_dvd_pow hdvd
  have h2_nat_num : 2 ∣ q.num.natAbs := by
    obtain ⟨m, hm⟩ := h2_den
    have hdvd_z : (2 : ℤ) ∣ q.num := ⟨k, hk⟩
    exact Int.natCast_dvd.mp hdvd_z
  have h2_nat_den : 2 ∣ q.den := by exact_mod_cast h2_den
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2_nat_num h2_nat_den
  rw [q.reduced] at hgcd
  omega

/-- The polynomial `X ^ 3 - C 2 : ℚ[X]` is irreducible over `ℚ`. -/
theorem irreducible_rat_X_pow_three_sub_two :
    Irreducible (X ^ 3 - C (2 : ℚ)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ not_isRoot_rat_X_pow_three_sub_two
  have hdeg : (X ^ 3 - C (2 : ℚ)).natDegree = 3 := by compute_degree!
  rw [Finset.mem_Icc, hdeg]
  decide

/-- An odd-degree monic polynomial over a field `K` with no roots in `K` cannot be the
characteristic polynomial of any X-matrix over `K`. -/
theorem not_exists_isXMatrix_charpoly_eq_of_odd_of_forall_not_isRoot {n : ℕ} (hn : Odd n)
    {K : Type*} [Field K] {f : K[X]} (hf : ∀ x : K, ¬ f.IsRoot x) :
    ¬ ∃ A : Matrix (Fin n) (Fin n) K, A.IsXMatrix ∧ A.charpoly = f := by
  rintro ⟨A, hX, hchar⟩
  have hroot := hX.isRoot_charpoly_center_of_odd hn
  rw [hchar] at hroot
  exact hf _ hroot

/-- There exists no `3 × 3` X-matrix over `ℚ` whose characteristic polynomial equals `X ^ 3 - 2`. -/
theorem not_exists_isXMatrix_charpoly_eq_X_pow_three_sub_two :
    ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℚ, A.IsXMatrix ∧ A.charpoly = X ^ 3 - C (2 : ℚ) :=
  not_exists_isXMatrix_charpoly_eq_of_odd_of_forall_not_isRoot (by decide : Odd 3)
    not_isRoot_rat_X_pow_three_sub_two

end RationalCounterexample

section RealXCompanion

/-- Hybrid X-companion matrix of order `n` over a ring `R`, placing `2 × 2` companion blocks
`[[0, -(c p)], [1, -(b p)]]` on outer pairs `p < k`, diagonal linear blocks `diag(r₁ p, r₂ p)` on
inner pairs `k ≤ p`, and `center` at the central entry when `n` is odd. -/
def xCompanionHybrid {R : Type*} [Zero R] [One R] [Neg R] (n k : ℕ)
    (b c r₁ r₂ : Fin (n / 2) → R) (center : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hi : i.val < n / 2 then
      let p : Fin (n / 2) := ⟨i.val, hi⟩
      if p.val < k then
        if j = i then 0 else if j = i.rev then -(c p) else 0
      else
        if j = i then r₁ p else 0
    else if hrev : i.rev.val < n / 2 then
      let p : Fin (n / 2) := ⟨i.rev.val, hrev⟩
      if p.val < k then
        if j = i.rev then 1 else if j = i then -(b p) else 0
      else
        if j = i then r₂ p else 0
    else
      if j = i then center else 0

/-- Definitional unfolding of `Matrix.xCompanionHybrid`. -/
theorem xCompanionHybrid_def {R : Type*} [Zero R] [One R] [Neg R] (n k : ℕ)
    (b c r₁ r₂ : Fin (n / 2) → R) (center : R) :
    xCompanionHybrid n k b c r₁ r₂ center = Matrix.of fun i j ↦
      if hi : i.val < n / 2 then
        let p : Fin (n / 2) := ⟨i.val, hi⟩
        if p.val < k then
          if j = i then 0 else if j = i.rev then -(c p) else 0
        else
          if j = i then r₁ p else 0
      else if hrev : i.rev.val < n / 2 then
        let p : Fin (n / 2) := ⟨i.rev.val, hrev⟩
        if p.val < k then
          if j = i.rev then 1 else if j = i then -(b p) else 0
        else
          if j = i then r₂ p else 0
      else
        if j = i then center else 0 :=
  rfl

/-- Every `Matrix.xCompanionHybrid` is an X-matrix. -/
theorem isXMatrix_xCompanionHybrid {R : Type*} [Zero R] [One R] [Neg R] (n k : ℕ)
    (b c r₁ r₂ : Fin (n / 2) → R) (center : R) :
    (xCompanionHybrid n k b c r₁ r₂ center).IsXMatrix := by
  intro i j hij hrev
  dsimp only [xCompanionHybrid, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp_all [Ne.symm hij]

private lemma xCompanionHybrid_pair_entries {R : Type*} [Zero R] [One R] [Neg R] (n k : ℕ)
    (b c r₁ r₂ : Fin (n / 2) → R) (center : R) (p : Fin (n / 2)) :
    let A := xCompanionHybrid n k b c r₁ r₂ center
    let q := xMatrixPairIdx p
    A q q = (if p.val < k then 0 else r₁ p) ∧
      A q q.rev = (if p.val < k then -(c p) else 0) ∧
      A q.rev q = (if p.val < k then 1 else 0) ∧
      A q.rev q.rev = (if p.val < k then -(b p) else r₂ p) := by
  intro A q
  have hlt : q.val < n / 2 := p.isLt
  have hqp : (⟨q.val, hlt⟩ : Fin (n / 2)) = p := Fin.ext (val_xMatrixPairIdx p)
  have hrev_not_lt : ¬ q.rev.val < n / 2 := by
    simp only [q, Fin.val_rev, val_xMatrixPairIdx]
    omega
  have hrev_rev_lt : q.rev.rev.val < n / 2 := by
    simpa only [Fin.rev_rev] using hlt
  have hq_val : q.val = p.val := val_xMatrixPairIdx p
  have hq_ne : q ≠ q.rev := xMatrixPairIdx_ne_rev p
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A, xCompanionHybrid, Matrix.of_apply]
    rw [dite_eq_left hlt]
    simp only [hq_val, ↓reduceIte]
  · dsimp only [A, xCompanionHybrid, Matrix.of_apply]
    rw [dite_eq_left hlt]
    simp only [hq_val, hq_ne.symm, ↓reduceIte]
  · dsimp only [A, xCompanionHybrid, Matrix.of_apply]
    rw [dite_eq_right hrev_not_lt, dite_eq_left hrev_rev_lt]
    simp only [Fin.rev_rev, hq_val, hq_ne, ↓reduceIte]
  · dsimp only [A, xCompanionHybrid, Matrix.of_apply]
    rw [dite_eq_right hrev_not_lt, dite_eq_left hrev_rev_lt]
    simp only [Fin.rev_rev, hq_val, hq_ne.symm, ↓reduceIte]

private lemma xCompanionHybrid_center_entry {R : Type*} [Zero R] [One R] [Neg R] {n : ℕ}
    (hn : Odd n) (k : ℕ) (b c r₁ r₂ : Fin (n / 2) → R) (center : R) :
    let idx : Fin n := ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
    xCompanionHybrid n k b c r₁ r₂ center idx idx = center := by
  intro idx
  have h1 : ¬ idx.val < n / 2 := by dsimp [idx]; omega
  have h2 : ¬ idx.rev.val < n / 2 := by
    simp only [Fin.val_rev, idx]
    have ⟨m, hm⟩ := hn
    omega
  dsimp only [xCompanionHybrid, Matrix.of_apply]
  rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left rfl]

private lemma xCompanionHybrid_block_charpoly {R : Type*} [CommRing R] (n k : ℕ)
    (b c r₁ r₂ : Fin (n / 2) → R) (center : R) (p : Fin (n / 2)) :
    let A := xCompanionHybrid n k b c r₁ r₂ center
    let q := xMatrixPairIdx p
    (X - C (A q q)) * (X - C (A q.rev q.rev)) - C (A q q.rev * A q.rev q) =
      if p.val < k then X ^ 2 + C (b p) * X + C (c p)
      else (X - C (r₁ p)) * (X - C (r₂ p)) := by
  intro A q
  dsimp only [A, q]
  obtain ⟨h11, h12, h21, h22⟩ := xCompanionHybrid_pair_entries n k b c r₁ r₂ center p
  rw [h11, h12, h21, h22]
  split_ifs
  · simp only [C_0, sub_zero, mul_one, C_neg, sub_neg_eq_add]
    ring
  · simp

/-- Characteristic polynomial of `xCompanionHybrid` for even `n`. -/
theorem charpoly_xCompanionHybrid_even {R : Type*} [CommRing R] {n : ℕ} (hn : Even n) (k : ℕ)
    (b c r₁ r₂ : Fin (n / 2) → R) (center : R) :
    (xCompanionHybrid n k b c r₁ r₂ center).charpoly =
      ∏ p : Fin (n / 2),
        (if p.val < k then X ^ 2 + C (b p) * X + C (c p)
         else (X - C (r₁ p)) * (X - C (r₂ p))) := by
  rw [(isXMatrix_xCompanionHybrid n k b c r₁ r₂ center).charpoly_eq_even hn]
  refine Finset.prod_congr rfl fun p _ ↦ xCompanionHybrid_block_charpoly n k b c r₁ r₂ center p

/-- Characteristic polynomial of `xCompanionHybrid` for odd `n`. -/
theorem charpoly_xCompanionHybrid_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) (k : ℕ)
    (b c r₁ r₂ : Fin (n / 2) → R) (center : R) :
    (xCompanionHybrid n k b c r₁ r₂ center).charpoly =
      (∏ p : Fin (n / 2),
        (if p.val < k then X ^ 2 + C (b p) * X + C (c p)
         else (X - C (r₁ p)) * (X - C (r₂ p)))) * (X - C center) := by
  rw [(isXMatrix_xCompanionHybrid n k b c r₁ r₂ center).charpoly_eq_odd hn,
    xCompanionHybrid_center_entry hn]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ xCompanionHybrid_block_charpoly n k b c r₁ r₂ center p

/-- Full block X-companion matrix (Remark form), whose off-center `2 × 2` blocks are all in
companion form `[[0, -(c p)], [1, -(b p)]]`. -/
def xCompanionBlock {R : Type*} [Zero R] [One R] [Neg R] (n : ℕ)
    (b c : Fin (n / 2) → R) (center : R) : Matrix (Fin n) (Fin n) R :=
  xCompanionHybrid n (n / 2) b c 0 0 center

/-- Definitional unfolding of `Matrix.xCompanionBlock`. -/
theorem xCompanionBlock_def {R : Type*} [Zero R] [One R] [Neg R] (n : ℕ)
    (b c : Fin (n / 2) → R) (center : R) :
    xCompanionBlock n b c center = xCompanionHybrid n (n / 2) b c 0 0 center :=
  rfl

/-- Every `Matrix.xCompanionBlock` is an X-matrix. -/
theorem isXMatrix_xCompanionBlock {R : Type*} [Zero R] [One R] [Neg R] (n : ℕ)
    (b c : Fin (n / 2) → R) (center : R) :
    (xCompanionBlock n b c center).IsXMatrix :=
  isXMatrix_xCompanionHybrid n (n / 2) b c 0 0 center

/-- The upper-left diagonal entries (`i.val < n / 2`) of `Matrix.xCompanionBlock` vanish. -/
theorem xCompanionBlock_top_left_diag_eq_zero {R : Type*} [Zero R] [One R] [Neg R] (n : ℕ)
    (b c : Fin (n / 2) → R) (center : R) (p : Fin (n / 2)) :
    xCompanionBlock n b c center (xMatrixPairIdx p) (xMatrixPairIdx p) = 0 := by
  have h := (xCompanionHybrid_pair_entries n (n / 2) b c 0 0 center p).1
  simpa [xCompanionBlock_def, p.isLt] using h

/-- The lower-left anti-diagonal entries (`i.val < n / 2`) of `Matrix.xCompanionBlock` equal `1`. -/
theorem xCompanionBlock_bot_left_anti_eq_one {R : Type*} [Zero R] [One R] [Neg R] (n : ℕ)
    (b c : Fin (n / 2) → R) (center : R) (p : Fin (n / 2)) :
    xCompanionBlock n b c center (xMatrixPairIdx p).rev (xMatrixPairIdx p) = 1 := by
  have h := (xCompanionHybrid_pair_entries n (n / 2) b c 0 0 center p).2.2.1
  simpa [xCompanionBlock_def, p.isLt] using h

/-- Characteristic polynomial of `Matrix.xCompanionBlock` for even `n`. -/
theorem charpoly_xCompanionBlock_even {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    (b c : Fin (n / 2) → R) (center : R) :
    (xCompanionBlock n b c center).charpoly =
      ∏ p : Fin (n / 2), (X ^ 2 + C (b p) * X + C (c p)) := by
  rw [xCompanionBlock_def, charpoly_xCompanionHybrid_even hn]
  refine Finset.prod_congr rfl fun p _ ↦ ite_eq_left p.isLt

/-- Characteristic polynomial of `Matrix.xCompanionBlock` for odd `n`. -/
theorem charpoly_xCompanionBlock_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    (b c : Fin (n / 2) → R) (center : R) :
    (xCompanionBlock n b c center).charpoly =
      (∏ p : Fin (n / 2), (X ^ 2 + C (b p) * X + C (c p))) * (X - C center) := by
  rw [xCompanionBlock_def, charpoly_xCompanionHybrid_odd hn]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ite_eq_left p.isLt

private lemma prod_paired_linear_eq_list_prod {R : Type*} [CommRing R] :
    ∀ (t : ℕ) (l : List R) (hl : l.length = 2 * t),
      (∏ j : Fin t, (X - C l[2 * j.val]) * (X - C l[2 * j.val + 1])) =
        (l.map fun r ↦ X - C r).prod
  | 0, [], _ => by simp
  | 0, _ :: _, hl => by simp at hl
  | t + 1, a :: b :: rest, hl => by
    have hrest : rest.length = 2 * t := by simp at hl; omega
    rw [Fin.prod_univ_succ, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      ← mul_assoc]
    refine congr_arg₂ (· * ·) rfl ?_
    have ih := prod_paired_linear_eq_list_prod t rest hrest
    convert ih using 2 with j
    have h1 : 2 * (j.succ : ℕ) = (2 * j.val).succ.succ := by
      simp [Fin.val_succ]; omega
    simp only [h1, List.getElem_cons_succ]
  | _ + 1, [], hl => by simp at hl
  | _ + 1, [_], hl => by simp only [List.length_singleton] at hl; omega

private lemma monic_quadratic_eq_X_sq_add_coeff {R : Type*} [Field R] {q : R[X]}
    (hm : q.Monic) (hdeg : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext k
  rcases Nat.lt_trichotomy k 2 with hk | rfl | hk
  · interval_cases k
    · simp
    · simp
  · have h2 : q.coeff 2 = 1 := by simpa only [Monic.def, leadingCoeff, hdeg] using hm
    simp [h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k)]
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      ite_eq_right hk.ne', ite_eq_right (by omega : 1 ≠ k), ite_eq_right (by omega : k ≠ 0)]
    ring

private lemma realClosed_decomposition_lists {R : Type*} [Field R] [IsRealClosed R] {n : ℕ}
    {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    ∃ (k t : ℕ) (l₁ : List R) (l₂ : List R[X]),
      l₂.length = k ∧
      (∀ q ∈ l₂, q.Monic ∧ q.natDegree = 2) ∧
      ((Even n ∧ l₁.length = 2 * t ∧ k + t = n / 2 ∧
          f = l₂.prod * (l₁.map fun r ↦ X - C r).prod) ∨
       (Odd n ∧ l₁.length = 2 * t + 1 ∧ k + t = n / 2 ∧
          ∃ c : R, l₁ = l₁.take (2 * t) ++ [c] ∧
            f = l₂.prod * ((l₁.take (2 * t)).map fun r ↦ X - C r).prod * (X - C c))) := by
  obtain ⟨Q, hQ, hf_eq⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hf.ne_zero
  rw [hf.leadingCoeff, C_1, one_mul] at hf_eq
  have hQ_monic : Q.prod.Monic := by
    simpa using monic_multiset_prod_of_monic Q id fun q hq ↦ (hQ q hq).1
  have hl_monic : (f.roots.map fun r ↦ X - C r).prod.Monic := monic_multisetProd_X_sub_C f.roots
  have hdeg_Q : Q.prod.natDegree = 2 * Q.card := by
    rw [natDegree_multiset_prod_of_monic (t := Q) fun q hq ↦ (hQ q hq).1]
    have hmap : Q.map natDegree = Multiset.replicate Q.card 2 := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun d hd ↦ ?_⟩
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
      exact (hQ q hq).2.2
    rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hdeg_f : n = f.roots.card + 2 * Q.card := by
    rw [← hdeg]
    conv_lhs => rw [hf_eq]
    rw [natDegree_mul hl_monic.ne_zero hQ_monic.ne_zero, natDegree_multiset_prod_X_sub_C_eq_card,
      hdeg_Q]
  have hprod_l₁ : (f.roots.toList.map fun r ↦ X - C r).prod =
      (f.roots.map fun r ↦ X - C r).prod := by
    rw [← Multiset.prod_coe]
    congr 1
    rw [← Multiset.map_coe, Multiset.coe_toList]
  have hprod_l₂ : Q.toList.prod = Q.prod := by
    rw [← Multiset.prod_coe, Multiset.coe_toList]
  have hl₂_prop : ∀ q ∈ Q.toList, q.Monic ∧ q.natDegree = 2 := fun q hq ↦ by
    have hq' := hQ q (Multiset.mem_toList.mp hq)
    exact ⟨hq'.1, hq'.2.2⟩
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have ⟨m, hm⟩ := hn_even
    have hk_le : Q.card ≤ n / 2 := by omega
    let t : ℕ := n / 2 - Q.card
    refine ⟨Q.card, t, f.roots.toList, Q.toList, Multiset.length_toList _, hl₂_prop,
      Or.inl ⟨hn_even, ?_, by omega, ?_⟩⟩
    · rw [Multiset.length_toList]; omega
    · conv_lhs => rw [hf_eq, mul_comm]
      rw [hprod_l₁, hprod_l₂]
  · have ⟨m, hm⟩ := hn_odd
    have hk_le : Q.card ≤ n / 2 := by omega
    let t : ℕ := n / 2 - Q.card
    have hlen1 : f.roots.toList.length = 2 * t + 1 := by
      rw [Multiset.length_toList]; omega
    let c : R := f.roots.toList[2 * t]'(by omega)
    have htake : f.roots.toList = f.roots.toList.take (2 * t) ++ [c] := by
      have hlen_take : (f.roots.toList.take (2 * t)).length = 2 * t := by
        rw [List.length_take, hlen1]
        omega
      apply List.ext_getElem
      · simp [hlen1]
      · intro i hi1 hi2
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by rw [hlen1] at hi1; exact hi1)) with hlt | heq
        · rw [List.getElem_append_left (by rw [hlen_take]; exact hlt), List.getElem_take]
        · subst heq
          rw [List.getElem_append_right (by rw [hlen_take])]
          simp [hlen_take, c]
    refine ⟨Q.card, t, f.roots.toList, Q.toList, Multiset.length_toList _, hl₂_prop,
      Or.inr ⟨hn_odd, hlen1, by omega, c, htake, ?_⟩⟩
    have hsplit : (f.roots.toList.map fun r ↦ X - C r).prod =
        ((f.roots.toList.take (2 * t)).map fun r ↦ X - C r).prod * (X - C c) := by
      conv_lhs => rw [htake]
      simp
    conv_lhs => rw [hf_eq, mul_comm]
    rw [hprod_l₂, ← hprod_l₁, hsplit, mul_assoc]

private lemma prod_fin_split_add {α : Type*} [CommMonoid α] (k t m : ℕ) (hkt : k + t = m)
    (F : Fin m → α) :
    (∏ p : Fin m, F p) =
      (∏ i : Fin k, F ⟨i.val, by omega⟩) * (∏ j : Fin t, F ⟨k + j.val, by omega⟩) := by
  let e : Fin (k + t) ≃ Fin m := finCongr hkt
  rw [← Fintype.prod_equiv e (fun i ↦ F (e i)) F fun _ ↦ rfl, Fin.prod_univ_add]
  rfl

private lemma list_prod_of_fin {α : Type*} [CommMonoid α] (k : ℕ) (l : List α) (hl : l.length = k) :
    (∏ i : Fin k, l[i.val]'(by omega)) = l.prod := by
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    simp

/-- Over any real closed field `R`, every monic polynomial `f : R[X]` of degree `n` is realized as
the characteristic polynomial of an `n × n` X-matrix in hybrid block form. -/
theorem exists_isXMatrix_charpoly_eq_of_isRealClosed {n : ℕ} {R : Type*} [Field R] [IsRealClosed R]
    {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    ∃ A : Matrix (Fin n) (Fin n) R, A.IsXMatrix ∧ A.charpoly = f := by
  classical
  obtain ⟨k, t, l₁, l₂, hl₂, hQ, hcases⟩ := realClosed_decomposition_lists hf hdeg
  rcases hcases with ⟨hn_even, hl₁, hkt, hf_eq⟩ | ⟨hn_odd, hl₁, hkt, center, _, hf_eq⟩
  · let b : Fin (n / 2) → R := fun p ↦ if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 1 else 0
    let c : Fin (n / 2) → R := fun p ↦ if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 0 else 0
    let r₁ : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then 0 else l₁[2 * (p.val - k)]'(by omega)
    let r₂ : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then 0 else l₁[2 * (p.val - k) + 1]'(by omega)
    refine ⟨xCompanionHybrid n k b c r₁ r₂ 0,
      isXMatrix_xCompanionHybrid n k b c r₁ r₂ 0, ?_⟩
    rw [charpoly_xCompanionHybrid_even hn_even, prod_fin_split_add k t (n / 2) hkt]
    have hleft : (∏ i : Fin k, if i.val < k then X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
        C (c ⟨i.val, by omega⟩) else (X - C (r₁ ⟨i.val, by omega⟩)) *
          (X - C (r₂ ⟨i.val, by omega⟩))) = l₂.prod := by
      have h1 : (∏ i : Fin k, if i.val < k then X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
          C (c ⟨i.val, by omega⟩) else (X - C (r₁ ⟨i.val, by omega⟩)) *
            (X - C (r₂ ⟨i.val, by omega⟩))) =
          ∏ i : Fin k, l₂[i.val]'(by omega) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : i.val < k := i.isLt
        rw [ite_eq_left hi]
        dsimp only [b, c]
        rw [dite_eq_left hi, dite_eq_left hi]
        have hq := hQ (l₂[i.val]'(by omega)) (List.getElem_mem _)
        exact (monic_quadratic_eq_X_sq_add_coeff hq.1 hq.2).symm
      rw [h1, list_prod_of_fin k l₂ hl₂]
    have hright : (∏ j : Fin t, if k + j.val < k then
        X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X + C (c ⟨k + j.val, by omega⟩)
        else (X - C (r₁ ⟨k + j.val, by omega⟩)) * (X - C (r₂ ⟨k + j.val, by omega⟩))) =
        (l₁.map fun r ↦ X - C r).prod := by
      have h1 : (∏ j : Fin t, if k + j.val < k then
          X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X + C (c ⟨k + j.val, by omega⟩)
          else (X - C (r₁ ⟨k + j.val, by omega⟩)) * (X - C (r₂ ⟨k + j.val, by omega⟩))) =
          ∏ j : Fin t, (X - C (l₁[2 * j.val]'(by omega))) *
            (X - C (l₁[2 * j.val + 1]'(by omega))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : ¬ k + j.val < k := by omega
        rw [ite_eq_right hj]
        dsimp only [r₁, r₂]
        rw [dite_eq_right hj, dite_eq_right hj]
        simp
      rw [h1]
      exact prod_paired_linear_eq_list_prod t l₁ hl₁
    rw [hleft, hright, hf_eq]
  · let b : Fin (n / 2) → R := fun p ↦ if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 1 else 0
    let c : Fin (n / 2) → R := fun p ↦ if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 0 else 0
    let r₁ : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then 0 else l₁[2 * (p.val - k)]'(by omega)
    let r₂ : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then 0 else l₁[2 * (p.val - k) + 1]'(by omega)
    refine ⟨xCompanionHybrid n k b c r₁ r₂ center,
      isXMatrix_xCompanionHybrid n k b c r₁ r₂ center, ?_⟩
    rw [charpoly_xCompanionHybrid_odd hn_odd, prod_fin_split_add k t (n / 2) hkt]
    have hleft : (∏ i : Fin k, if i.val < k then X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
        C (c ⟨i.val, by omega⟩) else (X - C (r₁ ⟨i.val, by omega⟩)) *
          (X - C (r₂ ⟨i.val, by omega⟩))) = l₂.prod := by
      have h1 : (∏ i : Fin k, if i.val < k then X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
          C (c ⟨i.val, by omega⟩) else (X - C (r₁ ⟨i.val, by omega⟩)) *
            (X - C (r₂ ⟨i.val, by omega⟩))) =
          ∏ i : Fin k, l₂[i.val]'(by omega) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : i.val < k := i.isLt
        rw [ite_eq_left hi]
        dsimp only [b, c]
        rw [dite_eq_left hi, dite_eq_left hi]
        have hq := hQ (l₂[i.val]'(by omega)) (List.getElem_mem _)
        exact (monic_quadratic_eq_X_sq_add_coeff hq.1 hq.2).symm
      rw [h1, list_prod_of_fin k l₂ hl₂]
    have htake_len : (l₁.take (2 * t)).length = 2 * t := by
      rw [List.length_take, hl₁]
      omega
    have hright : (∏ j : Fin t, if k + j.val < k then
        X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X + C (c ⟨k + j.val, by omega⟩)
        else (X - C (r₁ ⟨k + j.val, by omega⟩)) * (X - C (r₂ ⟨k + j.val, by omega⟩))) =
        ((l₁.take (2 * t)).map fun r ↦ X - C r).prod := by
      have h1 : (∏ j : Fin t, if k + j.val < k then
          X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X + C (c ⟨k + j.val, by omega⟩)
          else (X - C (r₁ ⟨k + j.val, by omega⟩)) * (X - C (r₂ ⟨k + j.val, by omega⟩))) =
          ∏ j : Fin t, (X - C ((l₁.take (2 * t))[2 * j.val]'(by omega))) *
            (X - C ((l₁.take (2 * t))[2 * j.val + 1]'(by omega))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : ¬ k + j.val < k := by omega
        rw [ite_eq_right hj]
        dsimp only [r₁, r₂]
        rw [dite_eq_right hj, dite_eq_right hj]
        simp [List.getElem_take]
      rw [h1]
      exact prod_paired_linear_eq_list_prod t (l₁.take (2 * t)) htake_len
    rw [hleft, hright, hf_eq]

/-- Over `ℝ`, every monic polynomial `f : ℝ[X]` of degree `n` is the characteristic polynomial of
an `n × n` real X-matrix. -/
theorem exists_real_isXMatrix_charpoly_eq {n : ℕ} {f : ℝ[X]} (hf : f.Monic)
    (hdeg : f.natDegree = n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsXMatrix ∧ A.charpoly = f :=
  exists_isXMatrix_charpoly_eq_of_isRealClosed hf hdeg

/-- Repaired alternative X-companion theorem: over any real closed field `R` (and hence `ℝ`), every
monic polynomial of degree `n` is realized by an X-matrix `Matrix.xCompanionBlock` with `0` on the
upper-left main diagonal (`i < n / 2`) and `1` on the lower-left anti-diagonal. -/
theorem exists_xCompanionBlock_charpoly_eq_of_isRealClosed {n : ℕ} {R : Type*} [Field R]
    [IsRealClosed R] {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    ∃ (b c : Fin (n / 2) → R) (center : R),
      (xCompanionBlock n b c center).IsXMatrix ∧
        (xCompanionBlock n b c center).charpoly = f := by
  classical
  obtain ⟨k, t, l₁, l₂, hl₂, hQ, hcases⟩ := realClosed_decomposition_lists hf hdeg
  rcases hcases with ⟨hn_even, hl₁, hkt, hf_eq⟩ | ⟨hn_odd, hl₁, hkt, center, _, hf_eq⟩
  · let b : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 1
      else -(l₁[2 * (p.val - k)]'(by omega) + l₁[2 * (p.val - k) + 1]'(by omega))
    let c : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 0
      else l₁[2 * (p.val - k)]'(by omega) * l₁[2 * (p.val - k) + 1]'(by omega)
    refine ⟨b, c, 0, isXMatrix_xCompanionBlock n b c 0, ?_⟩
    rw [charpoly_xCompanionBlock_even hn_even, prod_fin_split_add k t (n / 2) hkt]
    have hleft : (∏ i : Fin k, (X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
        C (c ⟨i.val, by omega⟩))) = l₂.prod := by
      have h1 : (∏ i : Fin k, (X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
          C (c ⟨i.val, by omega⟩))) = ∏ i : Fin k, l₂[i.val]'(by omega) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : i.val < k := i.isLt
        dsimp only [b, c]
        rw [dite_eq_left hi, dite_eq_left hi]
        have hq := hQ (l₂[i.val]'(by omega)) (List.getElem_mem _)
        exact (monic_quadratic_eq_X_sq_add_coeff hq.1 hq.2).symm
      rw [h1, list_prod_of_fin k l₂ hl₂]
    have hright : (∏ j : Fin t, (X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X +
        C (c ⟨k + j.val, by omega⟩))) = (l₁.map fun r ↦ X - C r).prod := by
      have h1 : (∏ j : Fin t, (X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X +
          C (c ⟨k + j.val, by omega⟩))) =
          ∏ j : Fin t, (X - C (l₁[2 * j.val]'(by omega))) *
            (X - C (l₁[2 * j.val + 1]'(by omega))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : ¬ k + j.val < k := by omega
        dsimp only [b, c]
        rw [dite_eq_right hj, dite_eq_right hj]
        simp only [Nat.add_sub_cancel_left, C_neg, C_add, C_mul]
        ring
      rw [h1]
      exact prod_paired_linear_eq_list_prod t l₁ hl₁
    rw [hleft, hright, hf_eq]
  · let b : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 1
      else -(l₁[2 * (p.val - k)]'(by omega) + l₁[2 * (p.val - k) + 1]'(by omega))
    let c : Fin (n / 2) → R := fun p ↦
      if hp : p.val < k then (l₂[p.val]'(by omega)).coeff 0
      else l₁[2 * (p.val - k)]'(by omega) * l₁[2 * (p.val - k) + 1]'(by omega)
    refine ⟨b, c, center, isXMatrix_xCompanionBlock n b c center, ?_⟩
    rw [charpoly_xCompanionBlock_odd hn_odd, prod_fin_split_add k t (n / 2) hkt]
    have hleft : (∏ i : Fin k, (X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
        C (c ⟨i.val, by omega⟩))) = l₂.prod := by
      have h1 : (∏ i : Fin k, (X ^ 2 + C (b ⟨i.val, by omega⟩) * X +
          C (c ⟨i.val, by omega⟩))) = ∏ i : Fin k, l₂[i.val]'(by omega) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : i.val < k := i.isLt
        dsimp only [b, c]
        rw [dite_eq_left hi, dite_eq_left hi]
        have hq := hQ (l₂[i.val]'(by omega)) (List.getElem_mem _)
        exact (monic_quadratic_eq_X_sq_add_coeff hq.1 hq.2).symm
      rw [h1, list_prod_of_fin k l₂ hl₂]
    have htake_len : (l₁.take (2 * t)).length = 2 * t := by
      rw [List.length_take, hl₁]
      omega
    have hright : (∏ j : Fin t, (X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X +
        C (c ⟨k + j.val, by omega⟩))) = ((l₁.take (2 * t)).map fun r ↦ X - C r).prod := by
      have h1 : (∏ j : Fin t, (X ^ 2 + C (b ⟨k + j.val, by omega⟩) * X +
          C (c ⟨k + j.val, by omega⟩))) =
          ∏ j : Fin t, (X - C ((l₁.take (2 * t))[2 * j.val]'(by omega))) *
            (X - C ((l₁.take (2 * t))[2 * j.val + 1]'(by omega))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : ¬ k + j.val < k := by omega
        dsimp only [b, c]
        rw [dite_eq_right hj, dite_eq_right hj]
        simp only [Nat.add_sub_cancel_left, List.getElem_take, C_neg, C_add, C_mul]
        ring
      rw [h1]
      exact prod_paired_linear_eq_list_prod t (l₁.take (2 * t)) htake_len
    rw [hleft, hright, hf_eq]

end RealXCompanion

section BisymmetricObstruction

/-- Over any field `K` with `(2 : K) ≠ 0`, the characteristic polynomial of any bi-symmetric
X-matrix `A` splits completely into linear factors over `K`. -/
theorem IsXMatrix.charpoly_eq_prod_bisymmetricEigenval {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {A : Matrix (Fin n) (Fin n) K}
    (hX : A.IsXMatrix) (hB : A.IsBisymmetric) :
    A.charpoly = ∏ i : Fin n, (X - C (bisymmetricEigenval A i)) := by
  have hu : IsUnit (bisymmetricEigenMatrix n K) := isUnit_bisymmetricEigenMatrix h2
  let Cmat : (Matrix (Fin n) (Fin n) K)ˣ := hu.unit
  have hconj : ((Cmat⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) * A *
      (Cmat : Matrix (Fin n) (Fin n) K) = diagonal (bisymmetricEigenval A) := by
    have hmul_inv : ((Cmat⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
        bisymmetricEigenMatrix n K = 1 := by
      have hc : (Cmat : Matrix (Fin n) (Fin n) K) = bisymmetricEigenMatrix n K := hu.unit_spec
      rw [← hc, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv : ((Cmat⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
        (bisymmetricEigenMatrix n K)⁻¹ :=
      (Matrix.inv_eq_left_inv hmul_inv).symm
    rw [hinv]
    exact conj_bisymmetricEigenMatrix_eq_diagonal h2 hX hB
  have hchar : (diagonal (bisymmetricEigenval A)).charpoly = A.charpoly := by
    rw [← hconj]
    simpa [Matrix.mul_assoc] using Matrix.charpoly_units_conj' Cmat A
  rw [← hchar, charpoly_diagonal]

/-- For `n ≥ 2`, no real bi-symmetric X-matrix has characteristic polynomial
`X ^ (n - 2) * (X ^ 2 + 1)`. -/
theorem not_exists_bisymmetric_isXMatrix_charpoly_eq {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsXMatrix ∧ A.IsBisymmetric ∧
        A.charpoly = X ^ (n - 2) * (X ^ 2 + 1) := by
  rintro ⟨A, hX, hB, hchar⟩
  rw [hX.charpoly_eq_prod_bisymmetricEigenval (two_ne_zero : (2 : ℝ) ≠ 0) hB] at hchar
  have hroot_zero : ∀ i : Fin n, bisymmetricEigenval A i = 0 := by
    intro i
    have heval := congrArg (eval (bisymmetricEigenval A i)) hchar
    simp only [eval_prod, eval_sub, eval_X, eval_C, eval_mul, eval_pow, eval_add, eval_one] at heval
    have hlhs : (∏ j : Fin n, (bisymmetricEigenval A i - bisymmetricEigenval A j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hlhs, eq_comm, mul_eq_zero] at heval
    rcases heval with hpow | hsq
    · exact eq_zero_of_pow_eq_zero hpow
    · exfalso
      nlinarith [sq_nonneg (bisymmetricEigenval A i)]
  have hchar_pow : (∏ i : Fin n, (X - C (bisymmetricEigenval A i))) = X ^ n := by
    simp [hroot_zero]
  rw [hchar_pow] at hchar
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (n - 2)) hchar
  have hne_idx : n - 2 ≠ n := by omega
  rw [coeff_X_pow, ite_eq_right hne_idx] at hcoeff
  have hmul_coeff : (X ^ (n - 2) * (X ^ 2 + 1) : ℝ[X]).coeff (n - 2) = 1 := by
    rw [mul_add, mul_one, ← pow_add, show (n - 2) + 2 = n by omega, coeff_add, coeff_X_pow,
      coeff_X_pow, ite_eq_right hne_idx, ite_eq_left rfl, zero_add]
  rw [hmul_coeff] at hcoeff
  exact zero_ne_one hcoeff

/-- In dimension `2`, no real bi-symmetric X-matrix has characteristic polynomial `X ^ 2 + 1`. -/
theorem not_exists_bisymmetric_isXMatrix_fin_two_charpoly_eq :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsXMatrix ∧ A.IsBisymmetric ∧
        A.charpoly = X ^ 2 + 1 := by
  simpa using not_exists_bisymmetric_isXMatrix_charpoly_eq (n := 2) le_rfl

end BisymmetricObstruction

end Matrix
