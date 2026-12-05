module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushi Harashita, Yuya Yamamoto, "The
   multiplicity-one theorem for the superspeciality of curves of genus two", arXiv:2409.13212,
   https://arxiv.org/abs/2409.13212. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2409_13212.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lauricella Hypergeometric Series, Differential System, and Coefficient Recurrences

This module establishes the coefficient formulas for the Lauricella partial differential operators
$\mathcal{D}_\ell$ and $\mathcal{D}_{\ell, m}$ on formal power series and polynomials, proves
that the three-variable Lauricella hypergeometric series $F_D(a, b_1, b_2, b_3, c; z)$ is
annihilated by this system and uniquely determined by its constant term in characteristic zero,
and derives the rational recurrence and interchanging relations for the truncated hypergeometric
coefficients $A^{(i,j)}_{n_1, n_2, n_3}$.

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `thm:main1`, `eq:main`, `eq:main2` (`Proof_ver.tex:374-418`): `lauricellaCoeff_add_single`,
  `lauricellaSeries_annihilated_by_op`, `lauricellaSeries_annihilated_by_auxOp`,
  `lauricellaSeries_complex_op`, `lauricellaSeries_complex_auxOp`.
- `rem:StandardRelation`, `eq:StandardRelation` (`Proof_ver.tex:420-446`):
  `coeff_lauricellaOpPS`, `coeff_lauricellaAuxOpPS`, `coeff_lauricellaOp`,
  `coeff_lauricellaAuxOp`, `lauricellaOpPS_eq_zero_recurrence`, `lauricellaOpPS_eq_zero_unique`.
- `lem:recurrence_relations`, `eq:ALinterchanging`, `eq:ALinterchanging2`
  (`Proof_ver.tex:905-966`): `truncCoeffQ_add_single`, `truncCoeffQ_add_single_mul`,
  `truncCoeffQ_j0_eq`, `truncCoeffQ_j0_mul`, `truncCoeffQ_j1_add_single`,
  `truncCoeffQ_j1_add_single_mul`, `truncCoeffQ_cross_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13212

open Finsupp

section PowerSeriesOps

open MvPowerSeries in
private theorem pderiv_comm {σ R : Type*} [CommSemiring R] (k ℓ : σ)
    (F : MvPowerSeries σ R) : pderiv k (pderiv ℓ F) = pderiv ℓ (pderiv k F) := by
  ext n
  by_cases h : k = ℓ
  · subst h; rfl
  · simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne' h,
      Finsupp.single_eq_of_ne h, add_zero]
    rw [add_right_comm n (Finsupp.single ℓ 1) (Finsupp.single k 1)]
    ring

private theorem single_le_of_ne_zero {σ : Type*} {n : σ →₀ ℕ} {k : σ} (h : n k ≠ 0) :
    Finsupp.single k 1 ≤ n := fun j ↦ by
  by_cases hj : j = k
  · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr h
  · simp [Finsupp.single_eq_of_ne hj]

private theorem eq_zero_of_not_single_le {σ : Type*} {n : σ →₀ ℕ} {k : σ}
    (h : ¬Finsupp.single k 1 ≤ n) : n k = 0 :=
  by_contra fun hne ↦ h (single_le_of_ne_zero hne)

open MvPowerSeries in
private theorem coeff_X_mul_pderiv_self {σ R : Type*} [CommSemiring R] (k : σ)
    (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X k * pderiv k F) = (n k : R) * coeff n F := by
  rw [X, coeff_monomial_mul]
  split_ifs with h
  · have h1 : 1 ≤ n k := by simpa using h k
    rw [one_mul, coeff_pderiv, tsub_add_cancel_of_le h, Finsupp.tsub_apply,
      Finsupp.single_eq_same]
    have hcast : ((n k - 1 : ℕ) : R) + 1 = (n k : R) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h1]
    rw [hcast, mul_comm]
  · simp [eq_zero_of_not_single_le h]

open MvPowerSeries in
private theorem coeff_X_mul_pderiv_pderiv {σ R : Type*} [CommSemiring R] (k ℓ : σ)
    (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X k * pderiv ℓ (pderiv k F)) =
      (n k : R) * ((n ℓ : R) + 1) * coeff (n + Finsupp.single ℓ 1) F := by
  rw [pderiv_comm ℓ k F, coeff_X_mul_pderiv_self, coeff_pderiv]
  ring

open MvPowerSeries in
private theorem coeff_X_one_sub_X_pderiv_self {σ R : Type*} [CommRing R] (ℓ : σ)
    (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X ℓ * (1 - X ℓ) * pderiv ℓ (pderiv ℓ F)) =
      (n ℓ : R) * ((n ℓ : R) + 1) * coeff (n + Finsupp.single ℓ 1) F -
        (n ℓ : R) * ((n ℓ : R) - 1) * coeff n F := by
  have h1 : X ℓ * (1 - X ℓ) * pderiv ℓ (pderiv ℓ F) =
      X ℓ * pderiv ℓ (pderiv ℓ F) - X ℓ * (X ℓ * pderiv ℓ (pderiv ℓ F)) := by ring
  rw [h1, map_sub, coeff_X_mul_pderiv_pderiv]
  congr 1
  nth_rw 1 [X]
  rw [coeff_monomial_mul]
  split_ifs with h
  · have hle : 1 ≤ n ℓ := by simpa using h ℓ
    rw [one_mul, coeff_X_mul_pderiv_self, coeff_pderiv, tsub_add_cancel_of_le h,
      Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hle, Nat.cast_one]
    ring
  · simp [eq_zero_of_not_single_le h]

open MvPowerSeries in
private theorem coeff_X_one_sub_X_pderiv_ne {σ R : Type*} [CommRing R] {k ℓ : σ}
    (hkl : k ≠ ℓ) (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X k * (1 - X ℓ) * pderiv ℓ (pderiv k F)) =
      (n k : R) * ((n ℓ : R) + 1) * coeff (n + Finsupp.single ℓ 1) F -
        (n k : R) * (n ℓ : R) * coeff n F := by
  have h1 : X k * (1 - X ℓ) * pderiv ℓ (pderiv k F) =
      X k * pderiv ℓ (pderiv k F) - X k * (X ℓ * pderiv ℓ (pderiv k F)) := by ring
  rw [h1, map_sub, coeff_X_mul_pderiv_pderiv]
  congr 1
  nth_rw 1 [X]
  rw [coeff_monomial_mul]
  split_ifs with h
  · have hle : 1 ≤ n k := by simpa using h k
    rw [one_mul, coeff_X_mul_pderiv_self, coeff_pderiv, tsub_add_cancel_of_le h,
      Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' hkl, Nat.sub_zero, Nat.cast_sub hle, Nat.cast_one]
    ring
  · simp [eq_zero_of_not_single_le h]

open MvPowerSeries in
private theorem lauricellaOpPS_eq {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3) (w : MvPowerSeries (Fin 3) R) :
    lauricellaOpPS a b c ℓ w =
      X ℓ * (1 - X ℓ) * pderiv ℓ (pderiv ℓ w) +
        ∑ k ∈ Finset.univ.erase ℓ, X k * (1 - X ℓ) * pderiv ℓ (pderiv k w) +
        (C c - C (a + b ℓ + 1) * X ℓ) * pderiv ℓ w -
        ∑ k ∈ Finset.univ.erase ℓ, C (b ℓ) * X k * pderiv k w -
        C (a * b ℓ) * w :=
  rfl

open MvPowerSeries in
private theorem lauricellaAuxOpPS_eq {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3) (w : MvPowerSeries (Fin 3) R) :
    lauricellaAuxOpPS b ℓ m w =
      (X ℓ - X m) * pderiv ℓ (pderiv m w) + C (b ℓ) * pderiv m w - C (b m) * pderiv ℓ w :=
  rfl

/-- Coefficient formula for the Lauricella partial differential operator $\mathcal{D}_\ell$
acting on an arbitrary formal power series in three variables over a commutative ring. -/
theorem coeff_lauricellaOpPS {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3)
    (F : MvPowerSeries (Fin 3) R) (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff n (lauricellaOpPS a b c ℓ F) =
      ((n ℓ : R) + 1) * (c + (multiDeg n : R)) * MvPowerSeries.coeff (n + Finsupp.single ℓ 1) F -
        (b ℓ + (n ℓ : R)) * (a + (multiDeg n : R)) * MvPowerSeries.coeff n F := by
  rw [lauricellaOpPS_eq, map_sub, map_sub, map_add, map_add, map_sum, map_sum,
    coeff_X_one_sub_X_pderiv_self, sub_mul, map_sub, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_pderiv, mul_assoc (MvPowerSeries.C (a + b ℓ + 1)),
    MvPowerSeries.coeff_C_mul, coeff_X_mul_pderiv_self, MvPowerSeries.coeff_C_mul]
  have hterm2 : ∀ k ∈ Finset.univ.erase ℓ,
      MvPowerSeries.coeff n
        (MvPowerSeries.C (b ℓ) * MvPowerSeries.X k * MvPowerSeries.pderiv k F) =
      b ℓ * ((n k : R) * MvPowerSeries.coeff n F) := fun k _ ↦ by
    rw [mul_assoc, MvPowerSeries.coeff_C_mul, coeff_X_mul_pderiv_self]
  rw [Finset.sum_congr rfl hterm2,
    Finset.sum_congr rfl fun k hk ↦
      coeff_X_one_sub_X_pderiv_ne (Finset.ne_of_mem_erase hk) F n,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hdeg : ∑ k ∈ Finset.univ.erase ℓ, (n k : R) = (multiDeg n : R) - (n ℓ : R) := by
    have h := Finset.add_sum_erase Finset.univ (fun k : Fin 3 ↦ (n k : R)) (Finset.mem_univ ℓ)
    rw [← Nat.cast_sum (s := Finset.univ), ← multiDeg_eq_sum] at h
    exact eq_sub_of_add_eq' h
  rw [hdeg]
  ring

/-- Coefficient formula for the auxiliary Lauricella differential operator $\mathcal{D}_{\ell, m}$
acting on an arbitrary formal power series in three variables over a commutative ring. -/
theorem coeff_lauricellaAuxOpPS {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3)
    (F : MvPowerSeries (Fin 3) R) (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff n (lauricellaAuxOpPS b ℓ m F) =
      ((b ℓ + (n ℓ : R)) * ((n m : R) + 1)) * MvPowerSeries.coeff (n + Finsupp.single m 1) F -
        ((b m + (n m : R)) * ((n ℓ : R) + 1)) *
          MvPowerSeries.coeff (n + Finsupp.single ℓ 1) F := by
  rw [lauricellaAuxOpPS_eq, sub_mul]
  nth_rw 1 [pderiv_comm ℓ m F]
  rw [map_sub, map_add, map_sub, coeff_X_mul_pderiv_pderiv, coeff_X_mul_pderiv_pderiv,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
  ring

/-- Coefficient formula for the Lauricella partial differential operator $\mathcal{D}_\ell$
acting on a three-variable polynomial over a commutative ring. -/
theorem coeff_lauricellaOp {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3)
    (f : MvPolynomial (Fin 3) R) (n : Fin 3 →₀ ℕ) :
    (lauricellaOp a b c ℓ f).coeff n =
      ((n ℓ : R) + 1) * (c + (multiDeg n : R)) * f.coeff (n + Finsupp.single ℓ 1) -
        (b ℓ + (n ℓ : R)) * (a + (multiDeg n : R)) * f.coeff n := by
  rw [← MvPolynomial.coeff_coe, coe_lauricellaOp, coeff_lauricellaOpPS,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_coe]

/-- Coefficient formula for the auxiliary Lauricella differential operator $\mathcal{D}_{\ell, m}$
acting on a three-variable polynomial over a commutative ring. -/
theorem coeff_lauricellaAuxOp {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3)
    (f : MvPolynomial (Fin 3) R) (n : Fin 3 →₀ ℕ) :
    (lauricellaAuxOp b ℓ m f).coeff n =
      ((b ℓ + (n ℓ : R)) * ((n m : R) + 1)) * f.coeff (n + Finsupp.single m 1) -
        ((b m + (n m : R)) * ((n ℓ : R) + 1)) * f.coeff (n + Finsupp.single ℓ 1) := by
  rw [← MvPolynomial.coeff_coe, coe_lauricellaAuxOp, coeff_lauricellaAuxOpPS,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_coe]

end PowerSeriesOps

section LauricellaTheorem

private theorem cast_add_one_ne_zero {K : Type*} [Semiring K] [CharZero K] (m : ℕ) :
    (m : K) + 1 ≠ 0 := by
  rw [← Nat.cast_add_one]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)

private theorem poch_ne_zero {K : Type*} [Field K] {x : K} (hx : ∀ m : ℕ, x + m ≠ 0) (d : ℕ) :
    poch x d ≠ 0 := by
  induction d with
  | zero => simp
  | succ k ih => rw [poch_succ]; exact mul_ne_zero ih (hx k)

private theorem prod_poch_add_single {R : Type*} [CommSemiring R]
    (b : Fin 3 → R) (ℓ : Fin 3) (n : Fin 3 →₀ ℕ) :
    (∏ k : Fin 3, poch (b k) ((n + Finsupp.single ℓ 1 : Fin 3 →₀ ℕ) k)) =
      (b ℓ + (n ℓ : R)) * ∏ k : Fin 3, poch (b k) (n k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ poch (b k) (n k)) (Finset.mem_univ ℓ)]
  have hrest :
      ∏ k ∈ Finset.univ.erase ℓ, poch (b k) ((n + Finsupp.single ℓ 1 : Fin 3 →₀ ℕ) k) =
        ∏ k ∈ Finset.univ.erase ℓ, poch (b k) (n k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, poch_succ]
  ring

/-- The constant-term coefficient of the Lauricella series is `1`. -/
@[simp]
theorem lauricellaCoeff_zero {K : Type*} [Field K] (a : K) (b : Fin 3 → K) (c : K) :
    lauricellaCoeff a b c 0 = 1 := by
  simp [lauricellaCoeff_def]

/-- Standard one-step recurrence for the Lauricella hypergeometric coefficients
$A_{n_1, n_2, n_3}$. -/
theorem lauricellaCoeff_add_single {K : Type*} [Field K] [CharZero K]
    (a : K) (b : Fin 3 → K) (c : K) (hc : ∀ m : ℕ, c + m ≠ 0)
    (ℓ : Fin 3) (n : Fin 3 →₀ ℕ) :
    lauricellaCoeff a b c (n + Finsupp.single ℓ 1) =
      ((b ℓ + (n ℓ : K)) * (a + (multiDeg n : K))) /
        (((n ℓ : K) + 1) * (c + (multiDeg n : K))) * lauricellaCoeff a b c n := by
  have h1 : ∀ m : ℕ, (1 : K) + (m : K) ≠ 0 := fun m ↦ by
    rw [add_comm]; exact cast_add_one_ne_zero m
  have hpc : poch c (multiDeg n) ≠ 0 := poch_ne_zero hc (multiDeg n)
  have hp1 : (∏ k : Fin 3, poch (1 : K) (n k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ poch_ne_zero h1 (n k)
  have hnl : (n ℓ : K) + 1 ≠ 0 := cast_add_one_ne_zero (n ℓ)
  have hcm : c + (multiDeg n : K) ≠ 0 := hc (multiDeg n)
  have hpb := prod_poch_add_single b ℓ n
  have hpone := prod_poch_add_single (fun _ : Fin 3 ↦ (1 : K)) ℓ n
  simp only [lauricellaCoeff_def, multiDeg_add, multiDeg_single, poch_succ, hpb, hpone]
  field_simp [hpc, hp1, hnl, hcm, h1 (n ℓ)]
  ring

/-- The Lauricella hypergeometric series $F_D(a, b_1, b_2, b_3, c; z)$ is annihilated by each
partial differential operator $\mathcal{D}_\ell$. -/
theorem lauricellaSeries_annihilated_by_op {K : Type*} [Field K] [CharZero K]
    (a : K) (b : Fin 3 → K) (c : K) (hc : ∀ m : ℕ, c + m ≠ 0) (ℓ : Fin 3) :
    lauricellaOpPS a b c ℓ (lauricellaSeries a b c) = 0 := by
  ext n
  rw [map_zero, coeff_lauricellaOpPS, coeff_lauricellaSeries, coeff_lauricellaSeries,
    lauricellaCoeff_add_single a b c hc ℓ n]
  have hnl : (n ℓ : K) + 1 ≠ 0 := cast_add_one_ne_zero (n ℓ)
  have hcm : c + (multiDeg n : K) ≠ 0 := hc (multiDeg n)
  field_simp [hnl, hcm]
  ring

/-- The Lauricella hypergeometric series $F_D(a, b_1, b_2, b_3, c; z)$ is annihilated by every
auxiliary partial differential operator $\mathcal{D}_{\ell, m}$. -/
theorem lauricellaSeries_annihilated_by_auxOp {K : Type*} [Field K] [CharZero K]
    (a : K) (b : Fin 3 → K) (c : K) (hc : ∀ m : ℕ, c + m ≠ 0) (ℓ m : Fin 3) :
    lauricellaAuxOpPS b ℓ m (lauricellaSeries a b c) = 0 := by
  ext n
  rw [map_zero, coeff_lauricellaAuxOpPS, coeff_lauricellaSeries, coeff_lauricellaSeries,
    lauricellaCoeff_add_single a b c hc m n, lauricellaCoeff_add_single a b c hc ℓ n]
  have hnl : (n ℓ : K) + 1 ≠ 0 := cast_add_one_ne_zero (n ℓ)
  have hnm : (n m : K) + 1 ≠ 0 := cast_add_one_ne_zero (n m)
  have hcm : c + (multiDeg n : K) ≠ 0 := hc (multiDeg n)
  field_simp [hnl, hnm, hcm]
  ring

/-- Specialization of the main Lauricella differential equations $\mathcal{D}_\ell w = 0$ over
$\mathbb{C}$ under the condition $-c \notin \mathbb{Z}_{\ge 0}$. -/
theorem lauricellaSeries_complex_op (a : ℂ) (b : Fin 3 → ℂ) (c : ℂ)
    (hc : ∀ m : ℕ, -c ≠ (m : ℂ)) (ℓ : Fin 3) :
    lauricellaOpPS a b c ℓ (lauricellaSeries a b c) = 0 :=
  lauricellaSeries_annihilated_by_op a b c (fun m hm ↦ hc m (by linear_combination -hm)) ℓ

/-- Specialization of the auxiliary differential equations $\mathcal{D}_{\ell, m} w = 0$ over
$\mathbb{C}$ under the condition $-c \notin \mathbb{Z}_{\ge 0}$. -/
theorem lauricellaSeries_complex_auxOp (a : ℂ) (b : Fin 3 → ℂ) (c : ℂ)
    (hc : ∀ m : ℕ, -c ≠ (m : ℂ)) (ℓ m : Fin 3) :
    lauricellaAuxOpPS b ℓ m (lauricellaSeries a b c) = 0 :=
  lauricellaSeries_annihilated_by_auxOp a b c (fun k hk ↦ hc k (by linear_combination -hk)) ℓ m

/-- In characteristic zero with $c + m \ne 0$ for all $m \in \mathbb{N}$, any formal power series
solution of $\mathcal{D}_\ell F = 0$ satisfies the standard recurrence relation. -/
theorem lauricellaOpPS_eq_zero_recurrence {K : Type*} [Field K] [CharZero K]
    (a : K) (b : Fin 3 → K) (c : K) (hc : ∀ m : ℕ, c + m ≠ 0)
    (ℓ : Fin 3) (F : MvPowerSeries (Fin 3) K) (hF : lauricellaOpPS a b c ℓ F = 0)
    (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff (n + Finsupp.single ℓ 1) F =
      ((b ℓ + (n ℓ : K)) * (a + (multiDeg n : K))) /
        (((n ℓ : K) + 1) * (c + (multiDeg n : K))) * MvPowerSeries.coeff n F := by
  have hcoeff := congrArg (MvPowerSeries.coeff n) hF
  rw [map_zero, coeff_lauricellaOpPS, sub_eq_zero] at hcoeff
  have hnl : (n ℓ : K) + 1 ≠ 0 := cast_add_one_ne_zero (n ℓ)
  have hcm : c + (multiDeg n : K) ≠ 0 := hc (multiDeg n)
  apply mul_left_cancel₀ (mul_ne_zero hnl hcm)
  rw [hcoeff]
  field_simp [hnl, hcm]

/-- In characteristic zero with $c + m \ne 0$ for all $m \in \mathbb{N}$, a formal power series
annihilated by $\mathcal{D}_1, \mathcal{D}_2, \mathcal{D}_3$ is uniquely determined by its
constant term as a scalar multiple of the Lauricella hypergeometric series. -/
theorem lauricellaOpPS_eq_zero_unique {K : Type*} [Field K] [CharZero K]
    (a : K) (b : Fin 3 → K) (c : K) (hc : ∀ m : ℕ, c + m ≠ 0)
    (F : MvPowerSeries (Fin 3) K) (hF : ∀ ℓ : Fin 3, lauricellaOpPS a b c ℓ F = 0) :
    F = MvPowerSeries.C (MvPowerSeries.constantCoeff F) * lauricellaSeries a b c := by
  suffices h : ∀ d : ℕ, ∀ n : Fin 3 →₀ ℕ, multiDeg n = d →
      MvPowerSeries.coeff n F = MvPowerSeries.constantCoeff F * lauricellaCoeff a b c n by
    ext n
    rw [MvPowerSeries.coeff_C_mul, coeff_lauricellaSeries]
    exact h (multiDeg n) n rfl
  intro d
  induction d with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by
      ext k
      rw [multiDeg_eq_sum, Fin.sum_univ_three] at hn
      fin_cases k <;> simp <;> omega
    subst hn0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, lauricellaCoeff_zero, mul_one]
  | succ d ih =>
    intro n hn
    have hex : ∃ ℓ : Fin 3, n ℓ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : multiDeg n = 0 := by
        rw [multiDeg_eq_sum, Fin.sum_univ_three, hall 0, hall 1, hall 2]
      omega
    obtain ⟨ℓ, hℓ⟩ := hex
    set m : Fin 3 →₀ ℕ := n - Finsupp.single ℓ 1
    have hmn : m + Finsupp.single ℓ 1 = n := tsub_add_cancel_of_le (single_le_of_ne_zero hℓ)
    have hmd : multiDeg m = d := by
      have hadd := congrArg multiDeg hmn
      rw [multiDeg_add, multiDeg_single, hn] at hadd
      omega
    rw [← hmn, lauricellaOpPS_eq_zero_recurrence a b c hc ℓ F (hF ℓ) m,
      lauricellaCoeff_add_single a b c hc ℓ m, ih m hmd]
    ring

end LauricellaTheorem

section TruncCoeffRecurrences

private theorem truncParamB_eq : truncParamB = (1 : ℚ) / 2 :=
  rfl

private theorem truncParamC_add_nat_ne_zero (j : Fin 2) (m : ℕ) :
    truncParamC j + (m : ℚ) ≠ 0 := by
  fin_cases j
  · change truncParamC 0 + (m : ℚ) ≠ 0; rw [truncParamC_zero]; positivity
  · change truncParamC 1 + (m : ℚ) ≠ 0; rw [truncParamC_one]; positivity

/-- Standard recurrence relation for the rational truncated Lauricella coefficients
$A^{(i,j)}_{n_1, n_2, n_3}$ in each coordinate. -/
theorem truncCoeffQ_add_single (i j : Fin 2) (k : Fin 3) (n : Fin 3 →₀ ℕ) :
    truncCoeffQ i j (n + Finsupp.single k 1) =
      ((truncParamA j + (multiDeg n : ℚ)) * (truncParamB + (n k : ℚ))) /
        ((truncParamC j + (multiDeg n : ℚ)) * (1 + (n k : ℚ))) * truncCoeffQ i j n := by
  rw [truncCoeffQ_def, truncCoeffQ_def,
    lauricellaCoeff_add_single (truncParamA j) (fun _ ↦ truncParamB) (truncParamC j)
      (truncParamC_add_nat_ne_zero j) k n]
  ring

/-- Denominator-cleared standard recurrence relation for $A^{(i,j)}_{n_1, n_2, n_3}$. -/
theorem truncCoeffQ_add_single_mul (i j : Fin 2) (k : Fin 3) (n : Fin 3 →₀ ℕ) :
    ((n k : ℚ) + 1) * (truncParamC j + (multiDeg n : ℚ)) *
        truncCoeffQ i j (n + Finsupp.single k 1) =
      (truncParamB + (n k : ℚ)) * (truncParamA j + (multiDeg n : ℚ)) * truncCoeffQ i j n := by
  rw [truncCoeffQ_add_single]
  have h1 : (1 : ℚ) + (n k : ℚ) ≠ 0 := by positivity
  have h2 : truncParamC j + (multiDeg n : ℚ) ≠ 0 := truncParamC_add_nat_ne_zero j (multiDeg n)
  field_simp [h1, h2]
  ring

private theorem poch_shift_one (x : ℚ) (d : ℕ) :
    x * poch (x + 1) d = poch x d * (x + d) := by
  rw [← poch_succ_left, poch_succ]

/-- Interchanging relation expressing $A^{(i,1)}_{n_1, n_2, n_3}$ in terms of
$A^{(i,2)}_{n_1, n_2, n_3}$ at the same multi-index. -/
theorem truncCoeffQ_j0_eq (i : Fin 2) (n : Fin 3 →₀ ℕ) :
    truncCoeffQ i 0 n =
      ((1 + 2 * (multiDeg n : ℚ)) / (1 + (multiDeg n : ℚ))) * truncCoeffQ i 1 n := by
  have ha : poch (3 / 2 : ℚ) (multiDeg n) =
      poch (1 / 2 : ℚ) (multiDeg n) * (1 + 2 * (multiDeg n : ℚ)) := by
    have h := poch_shift_one (1 / 2 : ℚ) (multiDeg n)
    have h32 : (1 / 2 : ℚ) + 1 = 3 / 2 := by norm_num
    rw [h32] at h; linarith
  have hc : poch (2 : ℚ) (multiDeg n) =
      poch (1 : ℚ) (multiDeg n) * (1 + (multiDeg n : ℚ)) := by
    have h := poch_shift_one (1 : ℚ) (multiDeg n)
    have h2 : (1 : ℚ) + 1 = 2 := by norm_num
    rw [h2, one_mul] at h; exact h
  have h1 : poch (1 : ℚ) (multiDeg n) ≠ 0 := by
    rw [poch_one]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp1 : (∏ k : Fin 3, poch (1 : ℚ) (n k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [poch_one]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd : (1 : ℚ) + (multiDeg n : ℚ) ≠ 0 := by positivity
  simp only [truncCoeffQ_def, lauricellaCoeff_def, truncParamA_zero, truncParamA_one,
    truncParamC_zero, truncParamC_one, ha, hc]
  field_simp [h1, hp1, hd]

/-- Denominator-cleared interchanging relation between $A^{(i,1)}_{n_1, n_2, n_3}$ and
$A^{(i,2)}_{n_1, n_2, n_3}$. -/
theorem truncCoeffQ_j0_mul (i : Fin 2) (n : Fin 3 →₀ ℕ) :
    (1 + (multiDeg n : ℚ)) * truncCoeffQ i 0 n =
      (1 + 2 * (multiDeg n : ℚ)) * truncCoeffQ i 1 n := by
  rw [truncCoeffQ_j0_eq]
  have hd : (1 : ℚ) + (multiDeg n : ℚ) ≠ 0 := by positivity
  field_simp [hd]

/-- Shifted interchanging relation expressing $A^{(i,2)}_{n + e_k}$ in terms of $A^{(i,1)}_n$
in any coordinate $k$. -/
theorem truncCoeffQ_j1_add_single (i : Fin 2) (k : Fin 3) (n : Fin 3 →₀ ℕ) :
    truncCoeffQ i 1 (n + Finsupp.single k 1) =
      ((1 / 2 + (n k : ℚ)) / (2 * (1 + (n k : ℚ)))) * truncCoeffQ i 0 n := by
  rw [truncCoeffQ_add_single i 1 k n, truncCoeffQ_j0_eq i n]
  simp only [truncParamA_one, truncParamB_eq, truncParamC_one]
  have hd : (1 : ℚ) + (multiDeg n : ℚ) ≠ 0 := by positivity
  have hk : (1 : ℚ) + (n k : ℚ) ≠ 0 := by positivity
  field_simp [hd, hk]

/-- Denominator-cleared shifted interchanging relation between $A^{(i,2)}_{n + e_k}$ and
$A^{(i,1)}_n$. -/
theorem truncCoeffQ_j1_add_single_mul (i : Fin 2) (k : Fin 3) (n : Fin 3 →₀ ℕ) :
    2 * (1 + (n k : ℚ)) * truncCoeffQ i 1 (n + Finsupp.single k 1) =
      (1 / 2 + (n k : ℚ)) * truncCoeffQ i 0 n := by
  rw [truncCoeffQ_j1_add_single]
  have hk : (1 : ℚ) + (n k : ℚ) ≠ 0 := by positivity
  field_simp [hk]

/-- Cross-coordinate identity relating $A^{(i,j)}_{n + e_m}$ and $A^{(i,j)}_{n + e_\ell}$. -/
theorem truncCoeffQ_cross_mul (i j : Fin 2) (ℓ m : Fin 3) (n : Fin 3 →₀ ℕ) :
    ((1 / 2 : ℚ) + (n ℓ : ℚ)) * ((n m : ℚ) + 1) * truncCoeffQ i j (n + Finsupp.single m 1) =
      ((n ℓ : ℚ) + 1) * ((1 / 2 : ℚ) + (n m : ℚ)) * truncCoeffQ i j (n + Finsupp.single ℓ 1) := by
  rw [truncCoeffQ_add_single i j m n, truncCoeffQ_add_single i j ℓ n]
  simp only [truncParamB_eq]
  have hℓ : (1 : ℚ) + (n ℓ : ℚ) ≠ 0 := by positivity
  have hm : (1 : ℚ) + (n m : ℚ) ≠ 0 := by positivity
  have hc : truncParamC j + (multiDeg n : ℚ) ≠ 0 := truncParamC_add_nat_ne_zero j (multiDeg n)
  field_simp [hℓ, hm, hc]
  ring

end TruncCoeffRecurrences

end Papers.arxiv_2409_13212
