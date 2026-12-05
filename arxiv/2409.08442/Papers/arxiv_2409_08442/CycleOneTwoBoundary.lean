module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Notes on $2D$
   $\mathbb F_p$-Selberg integrals", arXiv:2409.08442 (v1), https://arxiv.org/abs/2409.08442.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08442.PreliminariesAndRecursion
public import Papers.arxiv_2409_08442.CyclesOneOneAndTwoTwo

import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.BetaIntegral
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Edge Reductions and Boundary $[1, 2]_p$ Integrals

This module establishes degree-edge Beta-integral reductions, the $a = p - 1$ divisibility
reduction, reflection identities on $[1, 2]_p$, and the boundary classification `lem_12` for
$\bar S(a, b, c; 1, 2)$ ($\delta \le 0$) in Alexander Varchenko, *Notes on $2D$
$\mathbb{F}_p$-Selberg integrals* (`arXiv:2409.08442v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_08442.selbergInt2D_edge_eq`,
  `Papers.arxiv_2409_08442.fpSelberg2D_edge_eq_beta`: degree-edge reduction when
  $a + b + 2c = l_2 p - 1$ over $\mathbb{Z}$ and $\mathbb{F}_p$.
* `Papers.arxiv_2409_08442.fpSelberg2D_prime_sub_one_two`: $x_1^{p-1}$ divisibility reduction
  $\bar S(p - 1, b, c; 1, 2) = \int_{[2]_p} x_2^{2c + p - 1} (1 - x_2)^b\,dx_2$.
* `Papers.arxiv_2409_08442.lem_12_i`, `Papers.arxiv_2409_08442.lem_12_ii`,
  `Papers.arxiv_2409_08442.lem_12_iii`, `Papers.arxiv_2409_08442.lem_12_iii_left`,
  `Papers.arxiv_2409_08442.lem_12_iii_right`, `Papers.arxiv_2409_08442.lem_12`,
  `Papers.arxiv_2409_08442.cor_lem_12`: boundary classification on $\delta \le 0$ for $[1, 2]_p$.

## Source correspondence

* `main.tex`:
  - Section 3.5 (`[1, 2]_p`),
    `\label{S12**}`: `lem_12_i`, `lem_12_ii`, `lem_12_iii`, `lem_12_iii_left`,
    `lem_12_iii_right`, `lem_12`, `cor_lem_12`.

## Formalization Notes

* In `main.tex`, the sign in front of the rational factorial formula for
  $\bar S(a, b, c; 1, 2)$ when $\delta = 0$, $a + b \ge p - 1$, and $a + c \ge p$ is printed with a
  leading minus sign, whereas the exact value carries a plus sign; `lem_12_iii_right` and
  `lem_12` prove the sharp corrected plus-sign formula.
-/

@[expose] public section

namespace Papers.arxiv_2409_08442

open scoped Nat
open PaperLib

section Helpers

/-- Cast of a natural number strictly between `k * p` and `(k + 1) * p` is nonzero mod `p`. -/
theorem zmod_natCast_ne_zero_of_mul_lt {p k n : ℕ} [hp : Fact p.Prime]
    (hlo : k * p < n) (hhi : n < (k + 1) * p) : ((n : ℕ) : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨m, rfl⟩ := h0
  rcases le_or_gt m k with hmk | hkm
  · have hmul : m * p ≤ k * p := Nat.mul_le_mul_right p hmk
    rw [Nat.mul_comm m p] at hmul
    omega
  · have hmul : (k + 1) * p ≤ m * p := Nat.mul_le_mul_right p hkm
    rw [Nat.mul_comm m p] at hmul
    omega

/-- Descending product of `k` residues modulo `p` lying in `[m * p, (m + 1) * p)`. -/
theorem prod_Icc_cast_sub_mul_prime {p : ℕ} [hp : Fact p.Prime]
    {a k m : ℕ} (hlo : m * p + k ≤ a) (hhi : a < (m + 1) * p) :
    (∏ i ∈ Finset.Icc 1 k, ((a + 1 - i : ℕ) : ZMod p)) =
      (((a - m * p)! : ℕ) : ZMod p) / (((a - k - m * p)! : ℕ) : ZMod p) := by
  have hp1 : (m + 1) * p = m * p + p := by ring
  rw [hp1] at hhi
  have hshift :
      (∏ i ∈ Finset.Icc 1 k, ((a + 1 - i : ℕ) : ZMod p)) =
        ∏ i ∈ Finset.Icc 1 k, ((((a - m * p) + 1 - i : ℕ) : ZMod p)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hsum : a + 1 - i = m * p + (a - m * p + 1 - i) := by omega
    rw [hsum, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  rw [hshift, ZMod.prod_Icc_cast_sub_eq_factorial_div (by omega) (by omega)]
  have hsub : a - m * p - k = a - k - m * p := by omega
  rw [hsub]

/-- Ascending product of `k` residues modulo `p` lying in `[m * p, (m + 1) * p)`. -/
theorem prod_Icc_cast_add_mul_prime {p : ℕ} [hp : Fact p.Prime]
    {a k m : ℕ} (hlo : m * p ≤ a) (hhi : a + k < (m + 1) * p) :
    (∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p)) =
      (((a + k - m * p)! : ℕ) : ZMod p) / (((a - m * p)! : ℕ) : ZMod p) := by
  have hp1 : (m + 1) * p = m * p + p := by ring
  rw [hp1] at hhi
  have hshift :
      (∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p)) =
        ∏ i ∈ Finset.Icc 1 k, ((((a - m * p) + i : ℕ) : ZMod p)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsum : a + i = m * p + ((a - m * p) + i) := by omega
    rw [hsum, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  rw [hshift]
  have hres := ZMod.prod_Icc_cast_add_eq_factorial_div (p := p) (a := a - m * p) (k := k) (by omega)
  have hsub : a - m * p + k = a + k - m * p := by omega
  rwa [hsub] at hres

/-- Odd prime power of `-1` in `ZMod p`. -/
theorem zmod_neg_one_pow_prime_odd (p : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2) :
    (-1 : ZMod p) ^ p = -1 :=
  (hp.out.eq_two_or_odd'.resolve_left hp_odd).neg_one_pow

/-- Self-inverse property of powers of `-1`. -/
private theorem zmod_neg_one_pow_eq_self_inv {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((-1 : ZMod p) ^ k)⁻¹ = (-1 : ZMod p) ^ k := by
  refine inv_eq_of_mul_eq_one_left (a := (-1 : ZMod p) ^ k) ?_
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Powers of `-1` with the same parity exponent are equal in `ZMod p`. -/
theorem zmod_neg_one_pow_eq_of_mod_two {p : ℕ} {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : ZMod p) ^ m = (-1 : ZMod p) ^ n := by
  rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, h]
  simp [pow_add, pow_mul]

/-- Inverse of `(a + b + 1 - p)!` in `ZMod p` via complement with `(2c - 1)!`. -/
private lemma inv_factorial_add_sub_prime {p a b c : ℕ} [hp : Fact p.Prime]
    (hδ : a + b + 2 * c + 1 = 2 * p) (hc0 : 0 < c) (h2cp : 2 * c < p) :
    ((((a + b + 1 - p)! : ℕ) : ZMod p))⁻¹ =
      (-1 : ZMod p) ^ (a + b + 2 - p) * (((2 * c - 1)! : ℕ) : ZMod p) := by
  have hcomp :
      (((a + b + 1 - p)! : ℕ) : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (a + b + 2 - p) := by
    have h := ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p) (a := a + b + 1 - p)
      (b := 2 * c - 1) (by omega)
    have hexp : a + b + 1 - p + 1 = a + b + 2 - p := by omega
    rwa [hexp] at h
  have hd_ne : (((a + b + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hinv_d : ((((a + b + 1 - p)! : ℕ) : ZMod p))⁻¹ =
      (((2 * c - 1)! : ℕ) : ZMod p) / (-1 : ZMod p) ^ (a + b + 2 - p) := by
    rw [eq_div_iff (pow_ne_zero _ (by norm_num : (-1 : ZMod p) ≠ 0)), ← hcomp,
      inv_mul_cancel_left₀ hd_ne]
  rw [hinv_d, div_eq_mul_inv, zmod_neg_one_pow_eq_self_inv, mul_comm]

private theorem coeff_eval_X_zero_mul_X_one_pow {R : Type*} [CommSemiring R]
    (P : Polynomial R) (k e₁ e₂ : ℕ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) P *
        MvPolynomial.X 1 ^ k).coeff
        (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂] i)) =
      if k = e₂ then P.coeff e₁ else 0 := by
  classical
  have hP :
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) P =
        ∑ d ∈ P.support, MvPolynomial.monomial (Finsupp.single (0 : Fin 2) d) (P.coeff d) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X,
      MvPolynomial.C_mul_X_pow_eq_monomial]
  have hX1 :
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ k =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) k) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hP, hX1, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hm :
      ∀ d,
        (Finsupp.single (0 : Fin 2) d + Finsupp.single (1 : Fin 2) k =
          Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂] i)) ↔
          (d = e₁ ∧ k = e₂) := by
    intro d
    constructor
    · intro h
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h
      have h1 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) h
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0 h1
      exact ⟨by simpa using h0, by simpa using h1⟩
    · rintro ⟨rfl, rfl⟩
      ext i
      fin_cases i <;> simp
  simp_rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  by_cases hke : k = e₂
  · rw [ite_eq_left hke]
    by_cases he₁ : e₁ ∈ P.support
    · rw [Finset.sum_eq_single e₁]
      · rw [ite_eq_left ((hm e₁).mpr ⟨rfl, hke⟩)]
      · intro d _ hd
        exact ite_eq_right fun h ↦ hd ((hm d).mp h).1
      · intro h
        exact False.elim (h he₁)
    · have hp0 : P.coeff e₁ = 0 := Polynomial.notMem_support_iff.mp he₁
      rw [hp0]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      exact ite_eq_right fun h ↦ he₁ (by rw [← ((hm d).mp h).1]; exact hd)
  · rw [ite_eq_right hke]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    exact ite_eq_right fun h ↦ hke ((hm d).mp h).2

private theorem coeff_eval_X_one_mul_X_zero_pow {R : Type*} [CommSemiring R]
    (P : Polynomial R) (k e₁ e₂ : ℕ) :
    (MvPolynomial.X 0 ^ k *
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) P).coeff
        (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂] i)) =
      if k = e₁ then P.coeff e₂ else 0 := by
  classical
  have hQ :
      (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 2) R) *
          Polynomial.aeval (MvPolynomial.X 1) P =
        MvPolynomial.renameEquiv R (Equiv.swap 0 1)
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) P *
            MvPolynomial.X 1 ^ k) := by
    rw [MvPolynomial.renameEquiv_apply, map_mul, map_pow, MvPolynomial.rename_X,
      Equiv.swap_apply_right, mul_comm]
    congr 1
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.rename_C, Polynomial.aeval_X, MvPolynomial.rename_X, Equiv.swap_apply_left]
  rw [hQ, MvPolynomial.renameEquiv_apply]
  have hmap :
      Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
          (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₂, e₁] i)) =
        Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂] i) := by
    ext i
    rw [← (Equiv.swap (0 : Fin 2) 1).apply_symm_apply i,
      Finsupp.mapDomain_apply_of_injective (Equiv.injective _)]
    fin_cases i <;> simp
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]
  exact coeff_eval_X_zero_mul_X_one_pow P k e₂ e₁

private theorem degreeOf_X_pow_self_le {R : Type*} [CommRing R] (i : Fin 2) (k : ℕ) :
    ((MvPolynomial.X i : MvPolynomial (Fin 2) R) ^ k).degreeOf i ≤ k := by
  refine le_trans (MvPolynomial.degreeOf_pow_le _ _ _) ?_
  by_cases hnt : Nontrivial R
  · rw [MvPolynomial.degreeOf_X_self, mul_one]
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have hz : (MvPolynomial.X i : MvPolynomial (Fin 2) R) = 0 := Subsingleton.elim _ _
    rw [hz]
    cases k with
    | zero => simp
    | succ k => simp

private theorem degreeOf_neg_self {σ R : Type*} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (-P).degreeOf i = P.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  have hsupp : (-P).support = P.support := by
    ext m
    simp
  rw [hsupp]

private theorem degreeOf_one_X_zero_poly {R : Type*} [CommRing R] (a b : ℕ) :
    (MvPolynomial.X 0 ^ a *
      (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ b).degreeOf 1 = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
  rw [MvPolynomial.degreeOf_X_pow_of_ne a (by decide : (1 : Fin 2) ≠ 0), zero_add]
  have h10 : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) R).degreeOf 1 = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.degreeOf_add_le 1 _ _) ?_
    rw [degreeOf_neg_self, MvPolynomial.degreeOf_one,
      MvPolynomial.degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact max_le le_rfl le_rfl
  exact le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (by rw [h10, mul_zero])

private theorem degreeOf_one_X_sub_X_pow_sub_X_pow {R : Type*} [CommRing R] (m : ℕ) :
    ((MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ m -
        (-1 : R) ^ m • MvPolynomial.X 1 ^ m).degreeOf 1 < m ∨ m = 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · right; rfl
  · left
    have hpow :
        (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ m =
          ∑ k ∈ Finset.range (m + 1),
            ((m.choose k : ℕ) : MvPolynomial (Fin 2) R) *
              MvPolynomial.X 0 ^ (m - k) * (-MvPolynomial.X 1) ^ k := by
      rw [sub_eq_add_neg, add_comm (MvPolynomial.X 0) (-MvPolynomial.X 1), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hlast :
        ((m.choose m : ℕ) : MvPolynomial (Fin 2) R) *
            MvPolynomial.X 0 ^ (m - m) * (-MvPolynomial.X 1) ^ m =
          (-1 : R) ^ m • MvPolynomial.X 1 ^ m := by
      rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_mul,
        neg_eq_neg_one_mul, mul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      simp
    rw [hpow, Finset.sum_range_succ, hlast, add_sub_cancel_right]
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le 1 _ _) ?_
    rw [Finset.sup_lt_iff hm0]
    intro k hk
    rw [Finset.mem_range] at hk
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have h1 :
        (((m.choose k : ℕ) : MvPolynomial (Fin 2) R) *
          MvPolynomial.X 0 ^ (m - k)).degreeOf 1 = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      rw [← MvPolynomial.C_eq_natCast, MvPolynomial.degreeOf_C,
        MvPolynomial.degreeOf_X_pow_of_ne (m - k) (by decide : (1 : Fin 2) ≠ 0)]
    rw [h1, zero_add, neg_eq_neg_one_mul, mul_pow]
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have hneg : ((-1 : MvPolynomial (Fin 2) R) ^ k).degreeOf 1 = 0 := by
      have hc : (-1 : MvPolynomial (Fin 2) R) ^ k = MvPolynomial.C ((-1 : R) ^ k) := by simp
      rw [hc, MvPolynomial.degreeOf_C]
    rw [hneg, zero_add]
    exact lt_of_le_of_lt (degreeOf_X_pow_self_le 1 k) hk

private theorem degreeOf_diff_edge_lt {R : Type*} [CommRing R]
    (p a b c l₂ : ℕ) (hpos_top : 0 < l₂ * p - 1) (hdeg : a + b + 2 * c = l₂ * p - 1) :
    (MvPolynomial.selbergMasterPoly (R := R) 2 a b c -
        (-1 : R) ^ b •
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)
              (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial R) ^ b) *
            MvPolynomial.X 1 ^ (l₂ * p - 1))).degreeOf 1 < l₂ * p - 1 := by
  classical
  let P₀ : MvPolynomial (Fin 2) R := MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0) ^ b
  let V : MvPolynomial (Fin 2) R := (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * c)
  have h1m_eq :
      (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b -
          (-1 : R) ^ b • MvPolynomial.X 1 ^ b =
        ∑ k ∈ Finset.range b,
          MvPolynomial.C ((-1 : R) ^ k * ((b.choose k : ℕ) : R)) * MvPolynomial.X 1 ^ k := by
    have hexp :
        (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b =
          ∑ k ∈ Finset.range (b + 1),
            MvPolynomial.C ((-1 : R) ^ k * ((b.choose k : ℕ) : R)) * MvPolynomial.X 1 ^ k := by
      rw [sub_eq_add_neg, add_comm 1 (-MvPolynomial.X 1), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← MvPolynomial.C_eq_natCast]
      have hneg : (-1 : MvPolynomial (Fin 2) R) ^ k = MvPolynomial.C ((-1 : R) ^ k) := by simp
      rw [hneg, mul_right_comm, ← map_mul]
    rw [hexp, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, add_sub_cancel_right]
  have h1m_deg :
      ((1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b -
          (-1 : R) ^ b • MvPolynomial.X 1 ^ b).degreeOf 1 < b ∨ b = 0 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · right; rfl
    · left
      rw [h1m_eq]
      refine lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le 1 _ _) ?_
      rw [Finset.sup_lt_iff hb0]
      intro k hk
      rw [Finset.mem_range] at hk
      refine lt_of_le_of_lt (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      exact lt_of_le_of_lt (degreeOf_X_pow_self_le 1 k) hk
  have hV_even : ((-1 : R) ^ (2 * c) : R) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have hdiff_eq :
      MvPolynomial.selbergMasterPoly (R := R) 2 a b c -
          (-1 : R) ^ b •
            (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)
                (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial R) ^ b) *
              MvPolynomial.X 1 ^ (l₂ * p - 1)) =
        P₀ * ((V - (-1 : R) ^ (2 * c) • MvPolynomial.X 1 ^ (2 * c)) *
            (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b) +
          MvPolynomial.X 1 ^ (2 * c + a) *
            ((1 - MvPolynomial.X 1) ^ b - (-1 : R) ^ b • MvPolynomial.X 1 ^ b)) := by
    have haeval :
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)
            (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial R) ^ b) = P₀ := by
      simp [P₀]
    rw [MvPolynomial.selbergMasterPoly_two, haeval, hV_even, one_smul]
    change V * (P₀ * (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b)) -
        (-1 : R) ^ b • (P₀ * MvPolynomial.X 1 ^ (l₂ * p - 1)) = _
    rw [← hdeg, pow_add, pow_add (MvPolynomial.X 1) a b, pow_add (MvPolynomial.X 1) (2 * c) a,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [show MvPolynomial.C ((-1 : R) ^ b) *
          (P₀ * (MvPolynomial.X 1 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 1 ^ (2 * c))) =
        P₀ * (MvPolynomial.X 1 ^ (2 * c) * MvPolynomial.X 1 ^ a *
          ((-1 : R) ^ b • MvPolynomial.X 1 ^ b)) by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring]
    ring
  have hV_deg :
      (V - (-1 : R) ^ (2 * c) • MvPolynomial.X 1 ^ (2 * c)).degreeOf 1 < 2 * c ∨ c = 0 := by
    rcases degreeOf_one_X_sub_X_pow_sub_X_pow (R := R) (2 * c) with hlt | hz
    · exact Or.inl hlt
    · exact Or.inr (by omega)
  have hX1b_deg :
      (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b).degreeOf 1 ≤
        a + b := by
    refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have ha_le : (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) R).degreeOf 1 ≤ a :=
      degreeOf_X_pow_self_le 1 a
    have h11 : (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R).degreeOf 1 ≤ 1 := by
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.degreeOf_add_le 1 _ _) ?_
      rw [degreeOf_neg_self, MvPolynomial.degreeOf_one]
      have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R).degreeOf 1 ≤ 1 := by
        simpa using degreeOf_X_pow_self_le (R := R) 1 1
      exact max_le (Nat.zero_le 1) hx1
    have hpow_le :
        ((1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b).degreeOf 1 ≤ b := by
      have h := le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (Nat.mul_le_mul_left b h11)
      simpa using h
    exact add_le_add ha_le hpow_le
  rw [hdiff_eq]
  refine lt_of_le_of_lt (MvPolynomial.degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_one_X_zero_poly, zero_add]
  refine lt_of_le_of_lt (MvPolynomial.degreeOf_add_le _ _ _) ?_
  refine max_lt ?_ ?_
  · rcases hV_deg with hV_lt | rfl
    · refine lt_of_le_of_lt (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      omega
    · simp [V, hpos_top]
  · rcases h1m_deg with hb_lt | rfl
    · refine lt_of_le_of_lt (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      have hpow_le := degreeOf_X_pow_self_le (R := R) 1 (2 * c + a)
      omega
    · simp [sub_self, hpos_top]

/-- Exact integer edge reduction when $a + b + 2c = l_2 p - 1$:
$S(a, b, c; l_1, l_2) = (-1)^b \int_{[l_1]_p} x^a (1 - x)^b\,dx$ in $\mathbb{Z}$. -/
theorem selbergInt2D_edge_eq (p a b c l₁ l₂ : ℕ)
    (hdeg : a + b + 2 * c = l₂ * p - 1) :
    selbergInt2D p a b c l₁ l₂ =
      (-1 : ℤ) ^ b *
        Polynomial.fpIntegral p l₁ (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial ℤ) ^ b) := by
  rcases Nat.eq_zero_or_pos (l₂ * p - 1) with hz_top | hpos_top
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha0 hb0 hc0
    rw [selbergInt2D_def, selbergMasterPoly2D_def, MvPolynomial.selbergMasterPoly_two]
    simp only [mul_zero, pow_zero, mul_one, one_mul, MvPolynomial.fpIntegral_def,
      MvPolynomial.coeff_one, Polynomial.fpIntegral_def, Polynomial.coeff_one]
    have hm_zero :
        0 = Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![l₁, l₂] i * p - 1) ↔
          0 = l₁ * p - 1 := by
      constructor
      · intro h
        have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h
        simpa using h0
      · intro hl1
        ext i
        fin_cases i
        · simpa using hl1
        · simpa using hz_top.symm
    by_cases hl1 : 0 = l₁ * p - 1
    · rw [ite_eq_left (hm_zero.mpr hl1), ite_eq_left hl1.symm]
    · rw [ite_eq_right (mt hm_zero.mp hl1), ite_eq_right (fun h ↦ hl1 h.symm)]
  · let Q : MvPolynomial (Fin 2) ℤ :=
      (-1 : ℤ) ^ b •
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
            (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial ℤ) ^ b) *
          MvPolynomial.X 1 ^ (l₂ * p - 1))
    have hsub0 : MvPolynomial.fpIntegral p ![l₁, l₂] (selbergMasterPoly2D a b c - Q) = 0 := by
      refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt p ![l₁, l₂] (i := 1) ?_
      change (MvPolynomial.selbergMasterPoly (R := ℤ) 2 a b c - Q).degreeOf 1 < l₂ * p - 1
      exact degreeOf_diff_edge_lt p a b c l₂ hpos_top hdeg
    rw [MvPolynomial.fpIntegral_sub, sub_eq_zero] at hsub0
    rw [selbergInt2D_def, hsub0]
    change MvPolynomial.fpIntegral p ![l₁, l₂] Q = _
    rw [MvPolynomial.fpIntegral_smul, smul_eq_mul, MvPolynomial.fpIntegral_def]
    have hfin :
        (fun i : Fin 2 ↦ ![l₁, l₂] i * p - 1) =
          fun i : Fin 2 ↦ ![l₁ * p - 1, l₂ * p - 1] i := by
      ext i
      fin_cases i <;> rfl
    rw [hfin]
    congr 1
    rw [coeff_eval_X_zero_mul_X_one_pow (R := ℤ)
        (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial ℤ) ^ b)
        (l₂ * p - 1) (l₁ * p - 1) (l₂ * p - 1),
      ite_eq_left rfl, Polynomial.fpIntegral_def]

/-- Reduction of $\bar S(a, b, c; l_1, l_2)$ at the degree edge $a + b + 2c = l_2 p - 1$:
$\bar S(a, b, c; l_1, l_2) = (-1)^b \int_{[l_1]_p} x^a (1 - x)^b\,dx$ in `ZMod p`. -/
theorem fpSelberg2D_edge_eq_beta (p a b c l₁ l₂ : ℕ)
    (hdeg : a + b + 2 * c = l₂ * p - 1) :
    fpSelberg2D p a b c l₁ l₂ =
      (-1 : ZMod p) ^ b *
        Polynomial.fpIntegral p l₁
          (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial (ZMod p)) ^ b) := by
  rw [fpSelberg2D_def, selbergInt2D_edge_eq p a b c l₁ l₂ hdeg]
  push_cast
  congr 1
  rw [Polynomial.fpIntegral_def, Polynomial.fpIntegral_def]
  change ((Int.castRingHom (ZMod p))
      (((Polynomial.X ^ a * (1 - Polynomial.X : Polynomial ℤ) ^ b)).coeff (l₁ * p - 1))) = _
  rw [← Polynomial.coeff_map]
  simp

private theorem coeff_one_sub_X_mul_pow_div_prime (p b c : ℕ) (hp : 1 ≤ p) :
    ∃ Q : MvPolynomial (Fin 2) (ZMod p),
      MvPolynomial.selbergMasterPoly (R := ZMod p) 2 (p - 1) b c =
        MvPolynomial.X 0 ^ (p - 1) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p))
              (Polynomial.X ^ (2 * c + p - 1) *
                (1 - Polynomial.X : Polynomial (ZMod p)) ^ b) +
          MvPolynomial.X 0 ^ p * Q := by
  classical
  have h1 :
      ∃ Q₁ : MvPolynomial (Fin 2) (ZMod p),
        (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (2 * c) =
          MvPolynomial.X 1 ^ (2 * c) + MvPolynomial.X 0 * Q₁ := by
    have heven : (-MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (2 * c) =
        MvPolynomial.X 1 ^ (2 * c) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_mul (-1 : MvPolynomial (Fin 2) (ZMod p)), neg_one_sq,
        one_pow, one_mul]
    obtain ⟨Q₁, hQ₁⟩ :=
      sub_dvd_pow_sub_pow (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p))
        (-MvPolynomial.X 1) (2 * c)
    have hsub :
        (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) -
          (-MvPolynomial.X 1) = MvPolynomial.X 0 := by ring
    rw [hsub, heven] at hQ₁
    refine ⟨Q₁, ?_⟩
    linear_combination hQ₁
  have h2 :
      ∃ Q₂ : MvPolynomial (Fin 2) (ZMod p),
        (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ b =
          1 + MvPolynomial.X 0 * Q₂ := by
    obtain ⟨Q₂, hQ₂⟩ :=
      sub_dvd_pow_sub_pow (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) 1 b
    have hsub : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) - 1 = -MvPolynomial.X 0 := by
      ring
    rw [one_pow, hsub] at hQ₂
    refine ⟨-Q₂, ?_⟩
    linear_combination hQ₂
  obtain ⟨Q₁, hQ₁⟩ := h1
  obtain ⟨Q₂, hQ₂⟩ := h2
  refine ⟨(Q₁ * (1 + MvPolynomial.X 0 * Q₂) + MvPolynomial.X 1 ^ (2 * c) * Q₂) *
      (MvPolynomial.X 1 ^ (p - 1) * (1 - MvPolynomial.X 1) ^ b), ?_⟩
  have hp_split : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ p =
      MvPolynomial.X 0 ^ (p - 1) * MvPolynomial.X 0 := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have haeval :
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p))
          (Polynomial.X ^ (2 * c + p - 1) * (1 - Polynomial.X : Polynomial (ZMod p)) ^ b) =
        MvPolynomial.X 1 ^ (2 * c) * (MvPolynomial.X 1 ^ (p - 1) * (1 - MvPolynomial.X 1) ^ b) := by
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X]
    have hexp : 2 * c + p - 1 = 2 * c + (p - 1) := by omega
    rw [hexp, pow_add]
    ring
  rw [MvPolynomial.selbergMasterPoly_two, hQ₁, hQ₂, haeval, hp_split]
  ring

/-- Congruence reduction at $a = p - 1$ for $[1, 2]_p$:
$\bar S(p - 1, b, c; 1, 2) = \int_{[2]_p} x_2^{2c + p - 1} (1 - x_2)^b\,dx_2$. -/
theorem fpSelberg2D_prime_sub_one_two (p b c : ℕ) (hp : 1 ≤ p) :
    fpSelberg2D p (p - 1) b c 1 2 =
      Polynomial.fpIntegral p 2
        (Polynomial.X ^ (2 * c + p - 1) * (1 - Polynomial.X : Polynomial (ZMod p)) ^ b) := by
  classical
  obtain ⟨Q, hQ⟩ := coeff_one_sub_X_mul_pow_div_prime p b c hp
  rw [fpSelberg2D_eq_fpIntegral, hQ, MvPolynomial.fpIntegral_add]
  have hmain :
      MvPolynomial.fpIntegral p ![1, 2]
          (MvPolynomial.X 0 ^ (p - 1) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p))
              (Polynomial.X ^ (2 * c + p - 1) *
                (1 - Polynomial.X : Polynomial (ZMod p)) ^ b)) =
        Polynomial.fpIntegral p 2
          (Polynomial.X ^ (2 * c + p - 1) * (1 - Polynomial.X : Polynomial (ZMod p)) ^ b) := by
    rw [MvPolynomial.fpIntegral_def, Polynomial.fpIntegral_def]
    have hfin :
        (fun i : Fin 2 ↦ ![1, 2] i * p - 1) =
          fun i : Fin 2 ↦ ![p - 1, 2 * p - 1] i := by
      ext i
      fin_cases i <;> simp
    rw [hfin, coeff_eval_X_one_mul_X_zero_pow (R := ZMod p)
        (Polynomial.X ^ (2 * c + p - 1) * (1 - Polynomial.X : Polynomial (ZMod p)) ^ b)
        (p - 1) (p - 1) (2 * p - 1),
      ite_eq_left rfl]
  have hrem : MvPolynomial.fpIntegral p ![1, 2] (MvPolynomial.X 0 ^ p * Q) = 0 := by
    rw [MvPolynomial.fpIntegral_def, ← MvPolynomial.notMem_support_iff]
    intro hm
    have hm' := MvPolynomial.support_mul _ _ hm
    rw [Finset.mem_add] at hm'
    obtain ⟨m₁, hm₁, m₂, _, heq⟩ := hm'
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial] at hm₁
    have hm1_eq : m₁ = Finsupp.single 0 p := by
      by_cases h1 : (1 : ZMod p) = 0
      · simp [h1] at hm₁
      · simpa [h1] using hm₁
    have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) heq
    have hval :
        (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![1, 2] i * p - 1)) 0 =
          m₁ 0 + m₂ 0 := by
      simpa [Finsupp.add_apply] using h0.symm
    have hleft :
        (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![1, 2] i * p - 1)) 0 = p - 1 := by
      change (![1, 2] : Fin 2 → ℕ) 0 * p - 1 = p - 1
      simp
    rw [hleft, hm1_eq, Finsupp.single_eq_same] at hval
    omega
  rw [hmain, hrem, add_zero]

private lemma choose_add_mul_prime_mod_zero (p q r k : ℕ) [hp : Fact p.Prime]
    (hr : r < p) (hk : k < p) (hrk : r < k) :
    (((q * p + r).choose k : ℕ) : ZMod p) = 0 := by
  have hmod := ZMod.choose_prime_mul_add_modEq p q r k hr hk
  rw [Nat.choose_eq_zero_of_lt hrk] at hmod
  exact (ZMod.natCast_eq_zero_iff _ _).mpr
    (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod))

private theorem fpIntegral_one_one_sub_X_pow_lt_three_prime (p d : ℕ) [hp : Fact p.Prime]
    (hd : d < 3 * p - 1) :
    Polynomial.fpIntegral p 1 ((1 - Polynomial.X : Polynomial (ZMod p)) ^ d) =
      if d = p - 1 ∨ d = 2 * p - 1 then 1 else 0 := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hneg : (-1 : ZMod p) ^ (p - 1) = 1 := by
    rcases hp.out.eq_two_or_odd' with rfl | hodd
    · rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two]
      exact ZMod.natCast_self 2
    · exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
  rw [Polynomial.fpIntegral_def, one_mul, Polynomial.coeff_one_sub_X_pow, hneg, one_mul]
  by_cases h1 : d = p - 1
  · subst h1
    simp [Nat.choose_self]
  · by_cases h2 : d = 2 * p - 1
    · subst h2
      rw [ite_eq_left (Or.inr rfl)]
      have hmod := ZMod.choose_prime_mul_add_modEq p 1 (p - 1) (p - 1) (by omega) (by omega)
      have heq : 1 * p + (p - 1) = 2 * p - 1 := by omega
      rw [heq, Nat.choose_self] at hmod
      have hcast : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) = 1 := by
        rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
        exact hmod
      exact hcast
    · rw [ite_eq_right (by tauto)]
      rcases lt_or_ge d p with hdp | hpd
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · rcases lt_or_ge d (2 * p) with hd2p | h2pd
        · have h := choose_add_mul_prime_mod_zero p 1 (d - p) (p - 1)
            (by omega) (by omega) (by omega)
          have heq : 1 * p + (d - p) = d := by omega
          rwa [heq] at h
        · have h := choose_add_mul_prime_mod_zero p 2 (d - 2 * p) (p - 1)
            (by omega) (by omega) (by omega)
          have heq : 2 * p + (d - 2 * p) = d := by omega
          rwa [heq] at h

private theorem fpIntegral_two_one_sub_X_pow_lt_three_prime (p d : ℕ) [hp : Fact p.Prime]
    (hd : d < 3 * p - 1) :
    Polynomial.fpIntegral p 2 ((1 - Polynomial.X : Polynomial (ZMod p)) ^ d) =
      if d = 2 * p - 1 then -1 else 0 := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hneg : (-1 : ZMod p) ^ (2 * p - 1) = -1 := by
    rcases hp.out.eq_two_or_odd' with rfl | hodd
    · simp
    · have hodd2 : Odd (2 * p - 1) := by
        rw [Nat.odd_iff]
        omega
      exact hodd2.neg_one_pow
  rw [Polynomial.fpIntegral_def, Polynomial.coeff_one_sub_X_pow, hneg]
  by_cases hd2 : d = 2 * p - 1
  · subst hd2
    simp [Nat.choose_self]
  · rw [ite_eq_right hd2]
    rcases lt_or_ge d (2 * p - 1) with hlt | hgt
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    · have hge2p : 2 * p ≤ d := by omega
      have hmod_nat :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := d) (k := 2 * p - 1) (p := p)
      have hdk : d % p = d - 2 * p := by
        have h : d = 2 * p + (d - 2 * p) := by omega
        conv_lhs => rw [h]
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hkp : (2 * p - 1) % p = p - 1 := by
        have h : 2 * p - 1 = 1 * p + (p - 1) := by omega
        conv_lhs => rw [h]
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hcz : (d % p).choose ((2 * p - 1) % p) = 0 := by
        rw [hdk, hkp]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz, zero_mul] at hmod_nat
      have hcast : ((d.choose (2 * p - 1) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr
          (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod_nat))
      rw [hcast, mul_zero]

/-- Reflection identity on $[1, 2]_p$ under $x_i \mapsto 1 - x_i$ below coordinate degree
$3p - 1$: $\bar S(a, b, c; 1, 2) = -\bar S(b, a, c; 1, 2) - \bar S(b, a, c; 2, 2)$. -/
theorem fpSelberg2D_one_two_symm_sub_one (p a b c : ℕ) [hp : Fact p.Prime]
    (hdeg : a + b + 2 * c < 3 * p - 1) :
    fpSelberg2D p a b c 1 2 = -fpSelberg2D p b a c 1 2 - fpSelberg2D p b a c 2 2 := by
  classical
  let P : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.selbergMasterPoly 2 b a c
  have hP_deg0 : P.degreeOf 0 < 3 * p - 1 :=
    lt_of_le_of_lt (MvPolynomial.degreeOf_selbergMasterPoly_le 2 b a c 0)
      (by simpa [Nat.add_comm] using hdeg)
  have hP_deg1 : P.degreeOf 1 < 3 * p - 1 :=
    lt_of_le_of_lt (MvPolynomial.degreeOf_selbergMasterPoly_le 2 b a c 1)
      (by simpa [Nat.add_comm] using hdeg)
  have hrefl :
      MvPolynomial.aeval
          (fun i : Fin 2 ↦ (1 - MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod p))) P =
        MvPolynomial.selbergMasterPoly 2 a b c :=
    MvPolynomial.aeval_one_sub_selbergMasterPoly 2 b a c
  rw [fpSelberg2D_eq_fpIntegral, ← hrefl]
  have hP_sum :
      P = ∑ m ∈ P.support,
        MvPolynomial.C (P.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  conv_lhs => rw [hP_sum]
  rw [map_sum, MvPolynomial.fpIntegral_sum]
  have hp1 : 1 ≤ p := hp.out.pos
  have hterm : ∀ m ∈ P.support,
      MvPolynomial.fpIntegral p ![1, 2]
        (MvPolynomial.aeval (fun i : Fin 2 ↦ (1 - MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod p)))
          (MvPolynomial.C (P.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1))) =
        (if m 0 = p - 1 ∧ m 1 = 2 * p - 1 then -P.coeff m else 0) +
          (if m 0 = 2 * p - 1 ∧ m 1 = 2 * p - 1 then -P.coeff m else 0) := by
    intro m hm
    have hm0 : m 0 < 3 * p - 1 :=
      lt_of_le_of_lt (MvPolynomial.le_degreeOf_of_mem_support 0 hm) hP_deg0
    have hm1 : m 1 < 3 * p - 1 :=
      lt_of_le_of_lt (MvPolynomial.le_degreeOf_of_mem_support 1 hm) hP_deg1
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.fpIntegral_C_mul]
    have hsep :
        (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ m 0 *
            (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ m 1 =
          Polynomial.aeval (MvPolynomial.X 0)
              ((1 - Polynomial.X : Polynomial (ZMod p)) ^ m 0) *
            Polynomial.aeval (MvPolynomial.X 1)
              ((1 - Polynomial.X : Polynomial (ZMod p)) ^ m 1) := by
      simp [map_pow, map_sub, map_one, Polynomial.aeval_X]
    rw [hsep, MvPolynomial.fpIntegral_finTwo_mul_eval_X,
      fpIntegral_one_one_sub_X_pow_lt_three_prime p (m 0) hm0,
      fpIntegral_two_one_sub_X_pow_lt_three_prime p (m 1) hm1]
    have hne : p - 1 ≠ 2 * p - 1 := by omega
    by_cases h1 : m 0 = p - 1
    · have h2 : m 0 ≠ 2 * p - 1 := fun heq ↦ hne (h1.symm.trans heq)
      by_cases h3 : m 1 = 2 * p - 1
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h3, ite_eq_left ⟨h1, h3⟩,
          ite_eq_right (fun h ↦ h2 h.1)]
        ring
      · rw [ite_eq_left (Or.inl h1), ite_eq_right h3, ite_eq_right (fun h ↦ h3 h.2),
          ite_eq_right (fun h ↦ h3 h.2)]
        ring
    · by_cases h2 : m 0 = 2 * p - 1
      · by_cases h3 : m 1 = 2 * p - 1
        · rw [ite_eq_left (Or.inr h2), ite_eq_left h3, ite_eq_right (fun h ↦ h1 h.1),
            ite_eq_left ⟨h2, h3⟩]
          ring
        · rw [ite_eq_left (Or.inr h2), ite_eq_right h3, ite_eq_right (fun h ↦ h3 h.2),
            ite_eq_right (fun h ↦ h3 h.2)]
          ring
      · by_cases h3 : m 1 = 2 * p - 1
        · rw [ite_eq_right (by tauto), ite_eq_left h3, ite_eq_right (fun h ↦ h1 h.1),
            ite_eq_right (fun h ↦ h2 h.1)]
          ring
        · rw [ite_eq_right (by tauto), ite_eq_right h3, ite_eq_right (fun h ↦ h3 h.2),
            ite_eq_right (fun h ↦ h3 h.2)]
          ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  let m12 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![1, 2] i * p - 1)
  let m22 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![2, 2] i * p - 1)
  have hm_eq12 : ∀ m : Fin 2 →₀ ℕ, (m 0 = p - 1 ∧ m 1 = 2 * p - 1) ↔ m = m12 := by
    intro m
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · simpa [m12, one_mul] using h0
      · simpa [m12] using h1
    · rintro rfl
      exact ⟨by simp [m12, one_mul], by simp [m12]⟩
  have hm_eq22 : ∀ m : Fin 2 →₀ ℕ, (m 0 = 2 * p - 1 ∧ m 1 = 2 * p - 1) ↔ m = m22 := by
    intro m
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i <;> simpa [m22]
    · rintro rfl
      exact ⟨by simp [m22], by simp [m22]⟩
  have hsum12 :
      (∑ m ∈ P.support, if m 0 = p - 1 ∧ m 1 = 2 * p - 1 then -P.coeff m else 0) =
        -fpSelberg2D p b a c 1 2 := by
    simp_rw [hm_eq12]
    rw [fpSelberg2D_eq_fpIntegral, MvPolynomial.fpIntegral_def]
    change (∑ m ∈ P.support, if m = m12 then -P.coeff m else 0) = -P.coeff m12
    by_cases hm : m12 ∈ P.support
    · rw [Finset.sum_eq_single m12 (fun m _ hne ↦ ite_eq_right hne)
        (fun h ↦ False.elim (h hm)), ite_eq_left rfl]
    · rw [MvPolynomial.notMem_support_iff.mp hm, neg_zero]
      exact Finset.sum_eq_zero fun m hm' ↦ ite_eq_right (fun h ↦ hm (by subst h; exact hm'))
  have hsum22 :
      (∑ m ∈ P.support, if m 0 = 2 * p - 1 ∧ m 1 = 2 * p - 1 then -P.coeff m else 0) =
        -fpSelberg2D p b a c 2 2 := by
    simp_rw [hm_eq22]
    rw [fpSelberg2D_eq_fpIntegral, MvPolynomial.fpIntegral_def]
    change (∑ m ∈ P.support, if m = m22 then -P.coeff m else 0) = -P.coeff m22
    by_cases hm : m22 ∈ P.support
    · rw [Finset.sum_eq_single m22 (fun m _ hne ↦ ite_eq_right hne)
        (fun h ↦ False.elim (h hm)), ite_eq_left rfl]
    · rw [MvPolynomial.notMem_support_iff.mp hm, neg_zero]
      exact Finset.sum_eq_zero fun m hm' ↦ ite_eq_right (fun h ↦ hm (by subst h; exact hm'))
  rw [hsum12, hsum22, sub_eq_add_neg]

end Helpers

section CycleOneTwoBoundary

/-- Part (i) of the boundary lemma for $[1, 2]_p$: when $\delta < 0$, i.e.
$a + b + 2c + 1 < 2p$, we have $S(a, b, c; 1, 2) = 0$. -/
theorem lem_12_i (p a b c : ℕ)
    (hδ : a + b + 2 * c + 1 < 2 * p) :
    selbergInt2D p a b c 1 2 = 0 := by
  rw [selbergInt2D_def, selbergMasterPoly2D_def]
  refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt p ![1, 2] (i := 1) ?_
  refine lt_of_le_of_lt (MvPolynomial.degreeOf_selbergMasterPoly_le (R := ℤ) 2 a b c 1) ?_
  change a + b + (2 * 2 - 2) * c < ![1, 2] (1 : Fin 2) * p - 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

/-- Reduced modulo-`p` form of `lem_12_i`: when $a + b + 2c + 1 < 2p$,
$\bar S(a, b, c; 1, 2) = 0$. -/
theorem fpSelberg2D_one_two_eq_zero_of_delta_neg (p a b c : ℕ)
    (hδ : a + b + 2 * c + 1 < 2 * p) :
    fpSelberg2D p a b c 1 2 = 0 := by
  rw [fpSelberg2D_def, lem_12_i p a b c hδ, Int.cast_zero]

/-- Part (ii) of the boundary lemma for $[1, 2]_p$: when $\delta = 0$ and $a + b < p - 1$,
$S(a, b, c; 1, 2) = 0$. -/
theorem lem_12_ii (p a b c : ℕ)
    (hδ : a + b + 2 * c + 1 = 2 * p) (hab : a + b < p - 1) :
    selbergInt2D p a b c 1 2 = 0 := by
  rw [selbergInt2D_edge_eq p a b c 1 2 (by omega),
    Polynomial.fpIntegral_X_pow_one_sub_pow_eq_zero_of_add_lt p 1 a b (by simpa using hab),
    mul_zero]

/-- Explicit closed form $\bar S(a, b, c; 1, 2) = (-1)^{b+1} \frac{a!\,b!}{(a + b - p + 1)!}$
when $a, b < p$, $\delta = 0$, and $a + b \ge p - 1$. -/
theorem lem_12_iii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p)
    (hδ : a + b + 2 * c + 1 = 2 * p) (hab : p - 1 ≤ a + b) :
    fpSelberg2D p a b c 1 2 =
      (-1 : ZMod p) ^ (b + 1) *
        (((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) / (((a + b + 1 - p)! : ℕ) : ZMod p)) := by
  rw [fpSelberg2D_edge_eq_beta p a b c 1 2 (by omega), ← Polynomial.fpBetaIntegral_def,
    Polynomial.fpBetaIntegral_eq p a b hap hbp hab, pow_succ]
  ring

/-- First factorial evaluation on the boundary $0 < a < p$, $b < p$, $0 < c$, $\delta = 0$,
$a + b \ge p - 1$, $b + c \ge p$:
$\bar S(a, b, c; 1, 2) = -\frac{(2c-1)!}{(c-1)!}
\frac{a!(a+c)!b!(b+c-p)!}{(a+b+c-p+1)!(a+b+2c-2p+1)!}$. -/
theorem lem_12_iii_left (p a b c : ℕ) [hp : Fact p.Prime]
    (ha0 : 0 < a) (hap : a < p) (hbp : b < p) (hc0 : 0 < c)
    (hδ : a + b + 2 * c + 1 = 2 * p) (hab : p - 1 ≤ a + b) (hbc : p ≤ b + c) :
    fpSelberg2D p a b c 1 2 =
      -((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
        ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have hp_pos : 0 < p := hp.out.pos
  obtain ⟨k, hk⟩ := hp.out.eq_two_or_odd'.resolve_left hp_odd
  have h2cp : 2 * c < p := by omega
  have hac_lt : a + c < p := by omega
  rw [lem_12_iii p a b c hap hbp hδ hab]
  have hcomp2 :
      (((a + b + c + 1 - p)! : ℕ) : ZMod p) * (((c - 1)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ c := by
    rw [mul_comm]
    have h := ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p) (a := c - 1)
      (b := a + b + c + 1 - p) (by omega)
    have hc_sub : c - 1 + 1 = c := Nat.sub_add_cancel hc0
    rwa [hc_sub] at h
  have hcomp3 :
      (((a + c)! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (a + c + 1) :=
    ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p) (a := a + c) (b := b + c - p) (by omega)
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have h0_eq : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) = 1 := by
    have hz : a + b + 2 * c + 1 - 2 * p = 0 := by omega
    simp [hz]
  have hinv1 := inv_factorial_add_sub_prime hδ hc0 h2cp
  have hinv2 : ((((a + b + c + 1 - p)! : ℕ) : ZMod p))⁻¹ =
      (-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p) := by
    have hinv_d : ((((a + b + c + 1 - p)! : ℕ) : ZMod p))⁻¹ =
        (((c - 1)! : ℕ) : ZMod p) / (-1 : ZMod p) ^ c := by
      rw [eq_div_iff (pow_ne_zero _ (by norm_num : (-1 : ZMod p) ≠ 0)), ← hcomp2,
        inv_mul_cancel_left₀ hd2_ne]
    rw [hinv_d, div_eq_mul_inv, zmod_neg_one_pow_eq_self_inv, mul_comm]
  have hsign :
      (-1 : ZMod p) ^ (b + 1) * (-1 : ZMod p) ^ (a + b + 2 - p) =
        -((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ (a + c + 1)) := by
    have hppow : (-1 : ZMod p) ^ p = -1 := zmod_neg_one_pow_prime_odd p hp_odd
    have hneg : (-1 : ZMod p) ^ (b + 1) * (-1 : ZMod p) ^ (a + b + 2 - p) * (-1 : ZMod p) ^ p =
        (-1 : ZMod p) ^ c * (-1 : ZMod p) ^ (a + c + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact zmod_neg_one_pow_eq_of_mod_two (by omega)
    rw [hppow] at hneg
    linear_combination -hneg
  rw [h0_eq, mul_one, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hinv1, hinv2]
  have hcancel_c : (((c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹ = 1 :=
    mul_inv_cancel₀ hc1_ne
  calc
    (-1 : ZMod p) ^ (b + 1) *
        (((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ (a + b + 2 - p) * (((2 * c - 1)! : ℕ) : ZMod p)))
      = ((-1 : ZMod p) ^ (b + 1) * (-1 : ZMod p) ^ (a + b + 2 - p)) *
          ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) := by ring
    _ = -((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ (a + c + 1)) *
          ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) := by
          rw [hsign]
    _ = -((((2 * c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) *
          (((a ! : ℕ) : ZMod p) * (-1 : ZMod p) ^ (a + c + 1) * ((b ! : ℕ) : ZMod p) *
            ((-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p))) := by
          have hr :
              -((((2 * c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) *
                  (((a ! : ℕ) : ZMod p) * (-1 : ZMod p) ^ (a + c + 1) * ((b ! : ℕ) : ZMod p) *
                    ((-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p))) =
                -((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ (a + c + 1)) *
                  ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) *
                  ((((c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) := by ring
          rw [hr, hcancel_c, mul_one]
    _ = -((((2 * c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) *
          (((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
            (((b + c - p)! : ℕ) : ZMod p) *
            ((-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p))) := by
          rw [← hcomp3]; ring

/-- Second factorial evaluation on the boundary $a < p$, $0 < b < p$, $0 < c$, $\delta = 0$,
$a + b \ge p - 1$, $a + c \ge p$:
$\bar S(a, b, c; 1, 2) = +\frac{(2c-1)!}{(c-1)!}
\frac{a!(a+c-p)!b!(b+c)!}{(a+b+c-p+1)!(a+b+2c-2p+1)!}$
(correcting the printed leading minus sign in the source preprint). -/
theorem lem_12_iii_right (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c)
    (hδ : a + b + 2 * c + 1 = 2 * p) (hab : p - 1 ≤ a + b) (hac : p ≤ a + c) :
    fpSelberg2D p a b c 1 2 =
      ((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
        ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have hp_pos : 0 < p := hp.out.pos
  obtain ⟨k, hk⟩ := hp.out.eq_two_or_odd'.resolve_left hp_odd
  have h2cp : 2 * c < p := by omega
  have hbc_lt : b + c < p := by omega
  rw [lem_12_iii p a b c hap hbp hδ hab]
  have hcomp2 :
      (((a + b + c + 1 - p)! : ℕ) : ZMod p) * (((c - 1)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ c := by
    rw [mul_comm]
    have h := ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p) (a := c - 1)
      (b := a + b + c + 1 - p) (by omega)
    have hc_sub : c - 1 + 1 = c := Nat.sub_add_cancel hc0
    rwa [hc_sub] at h
  have hcomp3 :
      (((a + c - p)! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (b + c + 1) := by
    rw [mul_comm]
    exact ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p) (a := b + c) (b := a + c - p)
      (by omega)
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have h0_eq : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) = 1 := by
    have hz : a + b + 2 * c + 1 - 2 * p = 0 := by omega
    simp [hz]
  have hinv1 := inv_factorial_add_sub_prime hδ hc0 h2cp
  have hinv2 : ((((a + b + c + 1 - p)! : ℕ) : ZMod p))⁻¹ =
      (-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p) := by
    have hinv_d : ((((a + b + c + 1 - p)! : ℕ) : ZMod p))⁻¹ =
        (((c - 1)! : ℕ) : ZMod p) / (-1 : ZMod p) ^ c := by
      rw [eq_div_iff (pow_ne_zero _ (by norm_num : (-1 : ZMod p) ≠ 0)), ← hcomp2,
        inv_mul_cancel_left₀ hd2_ne]
    rw [hinv_d, div_eq_mul_inv, zmod_neg_one_pow_eq_self_inv, mul_comm]
  have hsign :
      (-1 : ZMod p) ^ (b + 1) * (-1 : ZMod p) ^ (a + b + 2 - p) =
        (-1 : ZMod p) ^ c * (-1 : ZMod p) ^ (b + c + 1) := by
    rw [← pow_add, ← pow_add]
    exact zmod_neg_one_pow_eq_of_mod_two (by omega)
  rw [h0_eq, mul_one, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hinv1, hinv2]
  have hcancel_c : (((c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹ = 1 :=
    mul_inv_cancel₀ hc1_ne
  calc
    (-1 : ZMod p) ^ (b + 1) *
        (((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ (a + b + 2 - p) * (((2 * c - 1)! : ℕ) : ZMod p)))
      = ((-1 : ZMod p) ^ (b + 1) * (-1 : ZMod p) ^ (a + b + 2 - p)) *
          ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) := by ring
    _ = ((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ (b + c + 1)) *
          ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) := by
          rw [hsign]
    _ = ((((2 * c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) *
          (((a ! : ℕ) : ZMod p) * (-1 : ZMod p) ^ (b + c + 1) * ((b ! : ℕ) : ZMod p) *
            ((-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p))) := by
          have hr :
              ((((2 * c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) *
                  (((a ! : ℕ) : ZMod p) * (-1 : ZMod p) ^ (b + c + 1) * ((b ! : ℕ) : ZMod p) *
                    ((-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p))) =
                ((-1 : ZMod p) ^ c * (-1 : ZMod p) ^ (b + c + 1)) *
                  ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) *
                  ((((c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) := by ring
          rw [hr, hcancel_c, mul_one]
    _ = ((((2 * c - 1)! : ℕ) : ZMod p) * ((((c - 1)! : ℕ) : ZMod p))⁻¹) *
          (((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
            (((b + c)! : ℕ) : ZMod p) *
            ((-1 : ZMod p) ^ c * (((c - 1)! : ℕ) : ZMod p))) := by
          rw [← hcomp3]; ring

/-- Complete boundary classification for $[1, 2]_p$ when $\delta \le 0$, $0 < a < p$, $0 < b < p$,
and $0 < c$, combining vanishing for $\delta < 0$ and $(\delta = 0, a + b < p - 1)$ with the
closed factorial evaluations at $(\delta = 0, a + b \ge p - 1)$. -/
theorem lem_12 (p a b c : ℕ) [hp : Fact p.Prime]
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c) :
    (a + b + 2 * c + 1 < 2 * p → selbergInt2D p a b c 1 2 = 0) ∧
    (a + b + 2 * c + 1 = 2 * p → a + b < p - 1 → selbergInt2D p a b c 1 2 = 0) ∧
    (a + b + 2 * c + 1 = 2 * p → p - 1 ≤ a + b →
      fpSelberg2D p a b c 1 2 =
        (-1 : ZMod p) ^ (b + 1) *
          (((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) / (((a + b + 1 - p)! : ℕ) : ZMod p)) ∧
      (p ≤ b + c →
        fpSelberg2D p a b c 1 2 =
          -((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
            ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
              ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
                (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
      (p ≤ a + c →
        fpSelberg2D p a b c 1 2 =
          ((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
            ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
              ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
                (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))))) :=
  ⟨fun hlt ↦ lem_12_i p a b c hlt,
   fun hδ hab ↦ lem_12_ii p a b c hδ hab,
   fun hδ hab ↦
     ⟨lem_12_iii p a b c hap hbp hδ hab,
      fun hbc ↦ lem_12_iii_left p a b c ha0 hap hbp hc0 hδ hab hbc,
      fun hac ↦ lem_12_iii_right p a b c hap hb0 hbp hc0 hδ hab hac⟩⟩

/-- If $a + c < p$ and $b + c \le p - 1$, then $a + b + 2c + 1 < 2p$ ($\delta < 0$) and
$\bar S(a, b, c; 1, 2) = 0$. -/
theorem cor_lem_12 (p a b c : ℕ)
    (hac : a + c < p) (hbc : b + c ≤ p - 1) :
    a + b + 2 * c + 1 < 2 * p ∧ fpSelberg2D p a b c 1 2 = 0 := by
  have hδ : a + b + 2 * c + 1 < 2 * p := by omega
  exact ⟨hδ, fpSelberg2D_one_two_eq_zero_of_delta_neg p a b c hδ⟩

end CycleOneTwoBoundary

end Papers.arxiv_2409_08442
