module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Symmetric Polynomial Identities and Egge's Stirling Identities

This module formalizes the Section 6 symmetric polynomial preliminaries of Eli Bagno and David
Garber, *Combinatorics of $q,r$-analogues of Stirling numbers of type $B$* (`arXiv:2401.08365`),
together with Egge's type-$A$ Stirling orthogonality and power-sum identities (Theorems 3.16 and
3.17 in Egge's book), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08365.multiset_esymm_cons`,
  `Papers.arxiv_2401_08365.multiset_hsymm_cons`,
  `Papers.arxiv_2401_08365.eval_esymm_eq_multiset_esymm`,
  `Papers.arxiv_2401_08365.multiset_esymm_map_fin_succ`,
  `Papers.arxiv_2401_08365.multiset_hsymm_map_fin_succ`,
  `Papers.arxiv_2401_08365.eval_esymm_fin_succ`,
  `Papers.arxiv_2401_08365.eval_hsymm_fin_succ`,
  `Papers.arxiv_2401_08365.eval_esymm_fin_tail`,
  `Papers.arxiv_2401_08365.eval_hsymm_fin_tail`:
  recurrence relations for the elementary and complete homogeneous symmetric polynomials on
  multisets and `Fin (n + 1)` variable tuples.
- `Papers.arxiv_2401_08365.sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm`,
  `Papers.arxiv_2401_08365.sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm_fin`:
  the standard `e`--`h` convolution identity `∑ j, (-1)^j e_j h_{m-j} = 0` for `m ≥ 1`.
- `Papers.arxiv_2401_08365.multiset_sum_Icc_neg_one_pow_mul_esymm_mul_hsymm`,
  `Papers.arxiv_2401_08365.eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm`,
  `Papers.arxiv_2401_08365.eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm_fin`:
  the weighted convolution identity expressing `p_m` in terms of `e_j` and `h_{m-j}` for `m ≥ 1`.
- `Papers.arxiv_2401_08365.esymm_one_to_n_eq_stirlingFirst`,
  `Papers.arxiv_2401_08365.hsymm_one_to_n_eq_stirlingSecond`,
  `Papers.arxiv_2401_08365.egge_thm_3_16`,
  `Papers.arxiv_2401_08365.egge_thm_3_17`:
  specializations of `e_k` and `h_k` at `[1, 2, ..., n]` to unsigned Stirling numbers of the
  first and second kinds, and Egge's orthogonality and power-sum theorems.

## Source correspondence

- `main.tex`, lines 1266–1279: Egge
  Theorems 3.16 and 3.17.
- `main.tex`, lines 1306–1308:
  recurrence relations for $e_k$ and $h_k$.
- `main.tex`, lines 1315–1324: convolution and weighted convolution identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08365

/-! ### Complete homogeneous symmetric functions on multisets -/

/-- The `k`th complete homogeneous symmetric function evaluated on a multiset `s`, defined as the
`k`th coefficient of the generating function `∏ a ∈ s, ∑ n, a ^ n X ^ n`. -/
noncomputable def _root_.Multiset.hsymm {R : Type*} [CommSemiring R] (s : Multiset R) (k : ℕ) :
    R :=
  PowerSeries.coeff k ((s.map fun a ↦ PowerSeries.mk fun n ↦ a ^ n).prod)

private theorem _root_.Multiset.mk_hsymm_eq_prod_mk_pow {R : Type*} [CommSemiring R]
    (s : Multiset R) :
    PowerSeries.mk (fun k ↦ s.hsymm k) =
      (s.map fun a ↦ PowerSeries.mk fun k ↦ a ^ k).prod := by
  ext k
  exact PowerSeries.coeff_mk k _

@[simp]
theorem _root_.Multiset.hsymm_zero {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.hsymm 0 = 1 := by
  rw [Multiset.hsymm, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_multiset_prod,
    Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
  simp

@[simp]
theorem _root_.Multiset.hsymm_empty_succ {R : Type*} [CommSemiring R] (k : ℕ) :
    (0 : Multiset R).hsymm (k + 1) = 0 := by
  simp [Multiset.hsymm]

@[simp]
theorem _root_.Multiset.hsymm_singleton {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    ({a} : Multiset R).hsymm k = a ^ k := by
  simp [Multiset.hsymm]

private theorem mk_pow_eq_one_add {R : Type*} [CommSemiring R] (a : R) :
    PowerSeries.mk (fun n ↦ a ^ n) =
      1 + PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun n ↦ a ^ n) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero n h)), zero_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, pow_succ']

theorem _root_.Multiset.hsymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).hsymm (k + 1) = s.hsymm (k + 1) + a * (a ::ₘ s).hsymm k := by
  have h :
      PowerSeries.mk (fun n ↦ (a ::ₘ s).hsymm n) =
        PowerSeries.mk (fun n ↦ s.hsymm n) +
          PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun n ↦ (a ::ₘ s).hsymm n) := by
    rw [Multiset.mk_hsymm_eq_prod_mk_pow, Multiset.mk_hsymm_eq_prod_mk_pow,
      Multiset.map_cons, Multiset.prod_cons]
    conv_lhs => rw [mk_pow_eq_one_add a]
    rw [add_mul, one_mul, mul_assoc]
  have hc := congrArg (PowerSeries.coeff (k + 1)) h
  simpa only [PowerSeries.coeff_mk, map_add, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul] using hc

theorem _root_.Multiset.map_hsymm {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (s : Multiset R) (k : ℕ) :
    (s.map φ).hsymm k = φ (s.hsymm k) := by
  have h :
      PowerSeries.mk (fun n ↦ (s.map φ).hsymm n) =
        (PowerSeries.mk (fun n ↦ s.hsymm n)).map φ := by
    rw [Multiset.mk_hsymm_eq_prod_mk_pow, Multiset.mk_hsymm_eq_prod_mk_pow,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ ?_)
    ext n
    simp
  have hc := congrArg (PowerSeries.coeff k) h
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_map] using hc

theorem _root_.MvPolynomial.eval_hsymm_eq_multiset_hsymm {R : Type*} [CommSemiring R]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → R) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.hsymm σ R k) = (Finset.univ.val.map x).hsymm k := by
  have h := congrArg (PowerSeries.coeff k)
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (σ := σ) (R := R) (S := R) x)
  rw [PowerSeries.coeff_mk, MvPolynomial.aeval_eq_eval] at h
  rw [h, Multiset.hsymm, Multiset.map_map]
  rfl

private theorem _root_.Multiset.mk_esymm_eq_prod_one_add_X {R : Type*} [CommSemiring R]
    (s : Multiset R) :
    PowerSeries.mk (fun n ↦ s.esymm n) =
      (s.map fun a ↦ 1 + PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_mk, Multiset.esymm_of_card_lt (by simp)]
      simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_mk, Multiset.esymm_cons, add_mul, one_mul, map_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]

private theorem _root_.Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X {R : Type*}
    [CommRing R] (s : Multiset R) :
    PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) =
      (s.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_mk, Multiset.esymm_of_card_lt (by simp), mul_zero]
      simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_mk, Multiset.esymm_cons, sub_mul, one_mul, map_sub, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, pow_succ']
      ring

private theorem _root_.Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one {R : Type*}
    [CommRing R] (s : Multiset R) :
    PowerSeries.mk (fun k ↦ s.hsymm k) * PowerSeries.mk (fun k ↦ (-1 : R) ^ k * s.esymm k) =
      1 := by
  rw [Multiset.mk_hsymm_eq_prod_mk_pow, Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    calc
      (PowerSeries.mk (fun k ↦ a ^ k) * (s.map fun b ↦ PowerSeries.mk fun k ↦ b ^ k).prod) *
          ((1 - PowerSeries.C a * PowerSeries.X) *
            (s.map fun b ↦ 1 - PowerSeries.C b * PowerSeries.X).prod)
        = (PowerSeries.mk (fun k ↦ a ^ k) * (1 - PowerSeries.C a * PowerSeries.X)) *
            ((s.map fun b ↦ PowerSeries.mk fun k ↦ b ^ k).prod *
              (s.map fun b ↦ 1 - PowerSeries.C b * PowerSeries.X).prod) := by ring
      _ = 1 := by
        rw [TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a, ih, mul_one]

private theorem _root_.Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm {R : Type*}
    [CommRing R] (s : Multiset R) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * s.esymm j * s.hsymm (m - j) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have h := congrArg (PowerSeries.coeff m)
    (mul_comm (PowerSeries.mk fun k ↦ s.hsymm k)
      (PowerSeries.mk fun k ↦ (-1 : R) ^ k * s.esymm k) ▸
      Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one s)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hm0 h0)] at h
  simpa only [PowerSeries.coeff_mk] using h

/-! ### Recurrence relations for elementary and complete homogeneous symmetric polynomials -/

private theorem map_univ_fin_succ {R : Type*} (n : ℕ) (x : Fin (n + 1) → R) :
    Finset.univ.val.map x = x (Fin.last n) ::ₘ Finset.univ.val.map (Fin.init x) := by
  rw [Fin.univ_succAbove n (Fin.last n), Finset.cons_val, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  congr 2
  funext i
  simp [Fin.succAbove_last, Fin.init]

private theorem map_univ_fin_succ_zero {R : Type*} (n : ℕ) (x : Fin (n + 1) → R) :
    Finset.univ.val.map x = x 0 ::ₘ Finset.univ.val.map (Fin.tail x) := by
  rw [Fin.univ_succAbove n 0, Finset.cons_val, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  congr 2

/-- Adjoining an element `a` to a multiset `s` satisfies
`(a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k`. -/
theorem multiset_esymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k :=
  Multiset.esymm_cons a s k

/-- Adjoining an element `a` to a multiset `s` satisfies
`(a ::ₘ s).hsymm (k + 1) = s.hsymm (k + 1) + a * (a ::ₘ s).hsymm k`. -/
theorem multiset_hsymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).hsymm (k + 1) = s.hsymm (k + 1) + a * (a ::ₘ s).hsymm k :=
  Multiset.hsymm_cons a s k

/-- Evaluating `MvPolynomial.esymm` at `x : σ → R` equals `Multiset.esymm` on the multiset of
values `Finset.univ.val.map x`. -/
theorem eval_esymm_eq_multiset_esymm {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (x : σ → R) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm σ R k) = (Finset.univ.val.map x).esymm k := by
  simpa only [MvPolynomial.aeval_eq_eval] using
    MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := σ) (R := R) (S := R) k x

/-- Multiset form of the `Fin (n + 1)` recurrence for `Multiset.esymm`. -/
theorem multiset_esymm_map_fin_succ {R : Type*} [CommSemiring R] (n k : ℕ)
    (x : Fin (n + 1) → R) :
    (Finset.univ.val.map x).esymm (k + 1) =
      (Finset.univ.val.map (Fin.init x)).esymm (k + 1) +
        x (Fin.last n) * (Finset.univ.val.map (Fin.init x)).esymm k := by
  rw [map_univ_fin_succ, multiset_esymm_cons]

/-- Multiset form of the `Fin (n + 1)` recurrence for `Multiset.hsymm`. -/
theorem multiset_hsymm_map_fin_succ {R : Type*} [CommSemiring R] (n k : ℕ)
    (x : Fin (n + 1) → R) :
    (Finset.univ.val.map x).hsymm (k + 1) =
      (Finset.univ.val.map (Fin.init x)).hsymm (k + 1) +
        x (Fin.last n) * (Finset.univ.val.map x).hsymm k := by
  conv_lhs => rw [map_univ_fin_succ, multiset_hsymm_cons]
  rw [← map_univ_fin_succ]

/-- Recurrence relation for the elementary symmetric polynomial `e_{k+1}(x_0, ..., x_n)`:
`e_{k+1}(x) = e_{k+1}(Fin.init x) + x_n * e_k(Fin.init x)`. -/
theorem eval_esymm_fin_succ {R : Type*} [CommSemiring R] (n k : ℕ) (x : Fin (n + 1) → R) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin (n + 1)) R (k + 1)) =
      MvPolynomial.eval (Fin.init x) (MvPolynomial.esymm (Fin n) R (k + 1)) +
        x (Fin.last n) * MvPolynomial.eval (Fin.init x) (MvPolynomial.esymm (Fin n) R k) := by
  simp only [eval_esymm_eq_multiset_esymm]
  exact multiset_esymm_map_fin_succ n k x

/-- Recurrence relation for the complete homogeneous symmetric polynomial
`h_{k+1}(x_0, ..., x_n)`: `h_{k+1}(x) = h_{k+1}(Fin.init x) + x_n * h_k(x)`. -/
theorem eval_hsymm_fin_succ {R : Type*} [CommSemiring R] (n k : ℕ) (x : Fin (n + 1) → R) :
    MvPolynomial.eval x (MvPolynomial.hsymm (Fin (n + 1)) R (k + 1)) =
      MvPolynomial.eval (Fin.init x) (MvPolynomial.hsymm (Fin n) R (k + 1)) +
        x (Fin.last n) * MvPolynomial.eval x (MvPolynomial.hsymm (Fin (n + 1)) R k) := by
  simp only [MvPolynomial.eval_hsymm_eq_multiset_hsymm]
  exact multiset_hsymm_map_fin_succ n k x

/-- Head-tail (`0` and `Fin.succ`) recurrence for `MvPolynomial.esymm`:
`e_{k+1}(x) = e_{k+1}(Fin.tail x) + x_0 * e_k(Fin.tail x)`. -/
theorem eval_esymm_fin_tail {R : Type*} [CommSemiring R] (n k : ℕ) (x : Fin (n + 1) → R) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin (n + 1)) R (k + 1)) =
      MvPolynomial.eval (Fin.tail x) (MvPolynomial.esymm (Fin n) R (k + 1)) +
        x 0 * MvPolynomial.eval (Fin.tail x) (MvPolynomial.esymm (Fin n) R k) := by
  simp only [eval_esymm_eq_multiset_esymm]
  rw [map_univ_fin_succ_zero, multiset_esymm_cons]

/-- Head-tail (`0` and `Fin.succ`) recurrence for `MvPolynomial.hsymm`:
`h_{k+1}(x) = h_{k+1}(Fin.tail x) + x_0 * h_k(x)`. -/
theorem eval_hsymm_fin_tail {R : Type*} [CommSemiring R] (n k : ℕ) (x : Fin (n + 1) → R) :
    MvPolynomial.eval x (MvPolynomial.hsymm (Fin (n + 1)) R (k + 1)) =
      MvPolynomial.eval (Fin.tail x) (MvPolynomial.hsymm (Fin n) R (k + 1)) +
        x 0 * MvPolynomial.eval x (MvPolynomial.hsymm (Fin (n + 1)) R k) := by
  simp only [MvPolynomial.eval_hsymm_eq_multiset_hsymm]
  conv_lhs => rw [map_univ_fin_succ_zero, multiset_hsymm_cons]
  rw [← map_univ_fin_succ_zero]

/-! ### Convolution and weighted convolution identities -/

/-- The convolution identity between `e_j` and `h_{m-j}`: for `1 ≤ m`,
`∑ j ∈ range (m + 1), (-1)^j * e_j(x) * h_{m-j}(x) = 0`. -/
theorem sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm {R : Type*} [CommRing R]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → R) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : R) ^ j * MvPolynomial.eval x (MvPolynomial.esymm σ R j) *
        MvPolynomial.eval x (MvPolynomial.hsymm σ R (m - j)) = 0 := by
  simp only [eval_esymm_eq_multiset_esymm, MvPolynomial.eval_hsymm_eq_multiset_hsymm]
  exact Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm (Finset.univ.val.map x) hm

/-- `Fin n` specialization of the `e`--`h` convolution identity. -/
theorem sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm_fin {R : Type*} [CommRing R]
    (n : ℕ) (x : Fin n → R) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : R) ^ j * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) *
        MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) R (m - j)) = 0 :=
  sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm x hm

private noncomputable def negEsymmSeries {R : Type*} [CommRing R] (s : Multiset R) :
    PowerSeries R :=
  PowerSeries.mk (fun k ↦ (-1 : R) ^ k * s.esymm k)

private noncomputable def hsymmSeries {R : Type*} [CommRing R] (s : Multiset R) :
    PowerSeries R :=
  PowerSeries.mk (fun k ↦ s.hsymm k)

private theorem one_sub_C_mul_X_mul_mk_pow {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k ↦ a ^ k) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero n h)),
      pow_succ', sub_self]

private theorem coeff_neg_X_mul_deriv_negEsymmSeries_zero {R : Type*} [CommRing R]
    (s : Multiset R) :
    PowerSeries.coeff 0
        (-(PowerSeries.X * PowerSeries.derivative (negEsymmSeries s))) = 0 := by
  simp

private theorem coeff_neg_X_mul_deriv_negEsymmSeries_succ {R : Type*} [CommRing R]
    (s : Multiset R) (k : ℕ) :
    PowerSeries.coeff (k + 1)
        (-(PowerSeries.X * PowerSeries.derivative (negEsymmSeries s))) =
      (-1 : R) ^ k * ((k + 1 : ℕ) : R) * s.esymm (k + 1) := by
  rw [map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
  simp only [negEsymmSeries, PowerSeries.coeff_mk, pow_succ']
  push_cast
  ring

private theorem neg_X_mul_deriv_negEsymmSeries_mul_hsymmSeries {R : Type*} [CommRing R]
    (s : Multiset R) :
    -(PowerSeries.X * PowerSeries.derivative (negEsymmSeries s)) * hsymmSeries s =
      PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else (s.map (· ^ m)).sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : negEsymmSeries (0 : Multiset R) = 1 := by
      rw [negEsymmSeries, Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X]
      simp
    rw [h0, PowerSeries.derivative_one, mul_zero, neg_zero, zero_mul]
    ext m
    cases m <;> simp
  | cons a s ih =>
    have hP : negEsymmSeries (a ::ₘ s) =
        (1 - PowerSeries.C a * PowerSeries.X) * negEsymmSeries s := by
      simp only [negEsymmSeries, Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X,
        Multiset.map_cons, Multiset.prod_cons]
    have hH : hsymmSeries (a ::ₘ s) = PowerSeries.mk (fun k ↦ a ^ k) * hsymmSeries s := by
      simp only [hsymmSeries, Multiset.mk_hsymm_eq_prod_mk_pow, Multiset.map_cons,
        Multiset.prod_cons]
    have hPH : negEsymmSeries s * hsymmSeries s = 1 := by
      rw [mul_comm]
      exact Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one s
    have hderiv_lin :
        PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X) = -PowerSeries.C a := by
      rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
        PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
        mul_one, mul_zero, add_zero]
    have hderiv :
        PowerSeries.derivative (negEsymmSeries (a ::ₘ s)) =
          (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.derivative (negEsymmSeries s) -
            PowerSeries.C a * negEsymmSeries s := by
      rw [hP, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hderiv_lin]
      ring
    have hstep :
        -(PowerSeries.X * PowerSeries.derivative (negEsymmSeries (a ::ₘ s))) *
            hsymmSeries (a ::ₘ s) =
          -(PowerSeries.X * PowerSeries.derivative (negEsymmSeries s)) * hsymmSeries s +
            PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k) := by
      rw [hderiv, hH]
      calc
        -(PowerSeries.X *
              ((1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.derivative (negEsymmSeries s) -
                PowerSeries.C a * negEsymmSeries s)) *
            (PowerSeries.mk (fun k ↦ a ^ k) * hsymmSeries s)
          = -(PowerSeries.X * PowerSeries.derivative (negEsymmSeries s)) * hsymmSeries s *
                ((1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k ↦ a ^ k)) +
              PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k) *
                (negEsymmSeries s * hsymmSeries s) := by ring
        _ = -(PowerSeries.X * PowerSeries.derivative (negEsymmSeries s)) * hsymmSeries s +
              PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k) := by
            rw [one_sub_C_mul_X_mul_mk_pow a, hPH, mul_one, mul_one]
    rw [hstep, ih]
    ext m
    cases m with
    | zero => simp
    | succ m =>
      rw [map_add, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Multiset.map_cons, Multiset.sum_cons, pow_succ']
      ring

/-- Weighted convolution identity for `Multiset.esymm` and `Multiset.hsymm`: for `1 ≤ m`,
`(s.map (· ^ m)).sum = ∑ j ∈ Finset.Icc 1 m, (-1)^(j - 1) * j * s.esymm j * s.hsymm (m - j)`. -/
theorem multiset_sum_Icc_neg_one_pow_mul_esymm_mul_hsymm {R : Type*} [CommRing R]
    (s : Multiset R) {m : ℕ} (hm : 1 ≤ m) :
    (s.map (· ^ m)).sum =
      ∑ j ∈ Finset.Icc 1 m, (-1 : R) ^ (j - 1) * (j : R) * s.esymm j * s.hsymm (m - j) := by
  have hm0 : m ≠ 0 := by omega
  have hcoeff := congrArg (PowerSeries.coeff m)
    (neg_X_mul_deriv_negEsymmSeries_mul_hsymmSeries s)
  rw [PowerSeries.coeff_mk, ite_eq_right hm0, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), coeff_neg_X_mul_deriv_negEsymmSeries_zero,
    zero_mul, zero_add, zero_add, Nat.succ_eq_add_one,
    Finset.Ico_add_one_right_eq_Icc] at hcoeff
  refine hcoeff.symm.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [coeff_neg_X_mul_deriv_negEsymmSeries_succ]
  simp only [hsymmSeries, PowerSeries.coeff_mk, Nat.add_sub_cancel]

/-- Weighted convolution identity for `MvPolynomial.psum`: for `1 ≤ m`,
`p_m(x) = ∑ j ∈ Finset.Icc 1 m, (-1)^(j - 1) * j * e_j(x) * h_{m-j}(x)`. -/
theorem eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm {R : Type*} [CommRing R]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → R) {m : ℕ} (hm : 1 ≤ m) :
    MvPolynomial.eval x (MvPolynomial.psum σ R m) =
      ∑ j ∈ Finset.Icc 1 m,
        (-1 : R) ^ (j - 1) * (j : R) *
          MvPolynomial.eval x (MvPolynomial.esymm σ R j) *
          MvPolynomial.eval x (MvPolynomial.hsymm σ R (m - j)) := by
  have hpsum :
      MvPolynomial.eval x (MvPolynomial.psum σ R m) =
        ((Finset.univ.val.map x).map (· ^ m)).sum := by
    rw [MvPolynomial.psum, map_sum, Finset.sum_eq_multiset_sum, Multiset.map_map]
    simp
  rw [hpsum, multiset_sum_Icc_neg_one_pow_mul_esymm_mul_hsymm (Finset.univ.val.map x) hm]
  simp only [eval_esymm_eq_multiset_esymm, MvPolynomial.eval_hsymm_eq_multiset_hsymm]

/-- `Fin n` specialization of the weighted convolution identity for `MvPolynomial.psum`. -/
theorem eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm_fin {R : Type*} [CommRing R]
    (n : ℕ) (x : Fin n → R) {m : ℕ} (hm : 1 ≤ m) :
    MvPolynomial.eval x (MvPolynomial.psum (Fin n) R m) =
      ∑ j ∈ Finset.Icc 1 m,
        (-1 : R) ^ (j - 1) * (j : R) *
          MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) *
          MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) R (m - j)) :=
  eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm x hm

/-! ### `[1, 2, ..., n]` specializations and Egge's Theorems 3.16 and 3.17 -/

private theorem multiset_map_esymm {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (s : Multiset R) (k : ℕ) :
    (s.map φ).esymm k = φ (s.esymm k) := by
  have h :
      PowerSeries.mk (fun n ↦ (s.map φ).esymm n) =
        (PowerSeries.mk (fun n ↦ s.esymm n)).map φ := by
    rw [Multiset.mk_esymm_eq_prod_one_add_X, Multiset.mk_esymm_eq_prod_one_add_X,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ ↦ ?_)
    simp
  have hcoeff := congrArg (PowerSeries.coeff k) h
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_map] using hcoeff

/-- Specializing `Multiset.esymm` at the multiset `[1, 2, ..., n]` yields the unsigned Stirling
number of the first kind `Nat.stirlingFirst (n + 1) (n + 1 - k)`. -/
theorem esymm_one_to_n_eq_stirlingFirst (n k : ℕ) :
    (Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℕ) + 1)).esymm k =
      Nat.stirlingFirst (n + 1) (n + 1 - k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.stirlingFirst_self]
    | succ k =>
      have hcard : (Finset.univ.val.map (fun i : Fin 0 ↦ (i.1 : ℕ) + 1)).card < k + 1 := by simp
      rw [Multiset.esymm_of_card_lt hcard]
      simp
  | succ n ih =>
    cases k with
    | zero => simp [Nat.stirlingFirst_self]
    | succ k =>
      have hrec := multiset_esymm_map_fin_succ (R := ℕ) n k (fun i : Fin (n + 1) ↦ (i.1 : ℕ) + 1)
      have hinit : Fin.init (fun i : Fin (n + 1) ↦ (i.1 : ℕ) + 1) =
          fun i : Fin n ↦ (i.1 : ℕ) + 1 := rfl
      have hlast : (Fin.last n).1 + 1 = n + 1 := rfl
      rw [hinit, hlast, ih (k + 1), ih k] at hrec
      rw [hrec]
      rcases le_or_gt k n with hkn | hnk
      · have h1 : n + 1 - k = n - k + 1 := by omega
        have h2 : n + 1 - (k + 1) = n - k := by omega
        have h3 : n + 1 + 1 - (k + 1) = n - k + 1 := by omega
        rw [h1, h2, h3]
        conv_rhs => rw [Nat.stirlingFirst_succ_succ]
        rw [add_comm]
      · have h1 : n + 1 - k = 0 := by omega
        have h2 : n + 1 - (k + 1) = 0 := by omega
        have h3 : n + 1 + 1 - (k + 1) = 0 := by omega
        rw [h1, h2, h3, Nat.stirlingFirst_succ_zero, Nat.stirlingFirst_succ_zero, mul_zero,
          add_zero]

/-- Specializing `Multiset.hsymm` at the multiset `[1, 2, ..., n]` yields the Stirling number of
the second kind `Nat.stirlingSecond (n + k) n`. -/
theorem hsymm_one_to_n_eq_stirlingSecond (n k : ℕ) :
    (Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℕ) + 1)).hsymm k =
      Nat.stirlingSecond (n + k) n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ihn =>
    induction k with
    | zero => simp [Nat.stirlingSecond_self]
    | succ k ihk =>
      have hrec := multiset_hsymm_map_fin_succ (R := ℕ) n k (fun i : Fin (n + 1) ↦ (i.1 : ℕ) + 1)
      have hinit : Fin.init (fun i : Fin (n + 1) ↦ (i.1 : ℕ) + 1) =
          fun i : Fin n ↦ (i.1 : ℕ) + 1 := rfl
      have hlast : (Fin.last n).1 + 1 = n + 1 := rfl
      rw [hinit, hlast, ihn (k + 1), ihk] at hrec
      have h1 : n + (k + 1) = n + k + 1 := by omega
      have h2 : n + 1 + k = n + k + 1 := by omega
      have h3 : n + 1 + (k + 1) = n + k + 1 + 1 := by omega
      rw [hrec, h1, h2, h3]
      conv_rhs => rw [Nat.stirlingSecond_succ_succ]
      rw [add_comm]

private theorem esymm_one_to_n_int (n k : ℕ) :
    (Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℤ) + 1)).esymm k =
      (Nat.stirlingFirst (n + 1) (n + 1 - k) : ℤ) := by
  have hmap :
      Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℤ) + 1) =
        (Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℕ) + 1)).map (Nat.castRingHom ℤ) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp
  rw [hmap, multiset_map_esymm, esymm_one_to_n_eq_stirlingFirst]
  rfl

private theorem hsymm_one_to_n_int (n k : ℕ) :
    (Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℤ) + 1)).hsymm k =
      (Nat.stirlingSecond (n + k) n : ℤ) := by
  have hmap :
      Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℤ) + 1) =
        (Finset.univ.val.map (fun i : Fin n ↦ (i.1 : ℕ) + 1)).map (Nat.castRingHom ℤ) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp
  rw [hmap, Multiset.map_hsymm, hsymm_one_to_n_eq_stirlingSecond]
  rfl

/-- Egge Theorem 3.16 (Stirling orthogonality): for `1 ≤ n` and `1 ≤ m`,
`∑ j ∈ range (m + 1), (-1)^j * s(n + 1, n + 1 - j) * S(n + m - j, n) = 0`. -/
theorem egge_thm_3_16 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ j * (Nat.stirlingFirst (n + 1) (n + 1 - j) : ℤ) *
        (Nat.stirlingSecond (n + m - j) n : ℤ) = 0 := by
  have hconv := sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm_fin n
    (fun i : Fin n ↦ (i.1 : ℤ) + 1) hm
  simp only [eval_esymm_eq_multiset_esymm, MvPolynomial.eval_hsymm_eq_multiset_hsymm,
    esymm_one_to_n_int, hsymm_one_to_n_int] at hconv
  refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_) hconv
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + m - j = n + (m - j) := by omega
  rw [hsub]

/-- Egge Theorem 3.17 (Faulhaber power sum via Stirling numbers): for `1 ≤ n` and `1 ≤ m`,
`∑ i ∈ Icc 1 n, i^m = ∑ j ∈ Icc 1 m, (-1)^(j - 1) * j * s(n + 1, n + 1 - j) * S(n + m - j, n)`. -/
theorem egge_thm_3_17 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℤ) ^ m =
      ∑ j ∈ Finset.Icc 1 m,
        (-1 : ℤ) ^ (j - 1) * (j : ℤ) * (Nat.stirlingFirst (n + 1) (n + 1 - j) : ℤ) *
          (Nat.stirlingSecond (n + m - j) n : ℤ) := by
  have hpsum := eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm_fin n
    (fun i : Fin n ↦ (i.1 : ℤ) + 1) hm
  simp only [eval_esymm_eq_multiset_esymm, MvPolynomial.eval_hsymm_eq_multiset_hsymm,
    esymm_one_to_n_int, hsymm_one_to_n_int] at hpsum
  have hlhs :
      MvPolynomial.eval (fun i : Fin n ↦ (i.1 : ℤ) + 1) (MvPolynomial.psum (Fin n) ℤ m) =
        ∑ i ∈ Finset.Icc 1 n, (i : ℤ) ^ m := by
    rw [MvPolynomial.psum, map_sum]
    simp only [map_pow, MvPolynomial.eval_X]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i : ℤ) + 1) ^ m), ← Nat.Ico_zero_eq_range]
    have hshift :
        ∑ i ∈ Finset.Ico 0 n, ((i : ℤ) + 1) ^ m =
          ∑ i ∈ Finset.Ico 0 n, ((1 + i : ℕ) : ℤ) ^ m := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hshift, Finset.sum_Ico_add (fun i : ℕ ↦ (i : ℤ) ^ m) 0 n 1, zero_add,
      Finset.Ico_add_one_right_eq_Icc]
  rw [← hlhs, hpsum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hsub : n + m - j = n + (m - j) := by omega
  rw [hsub]

end Papers.arxiv_2401_08365
