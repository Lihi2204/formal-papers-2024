module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia,
   "$s$-Modular, $s$-congruent and $s$-duplicate partitions", arXiv:2408.13589v3,
   https://arxiv.org/abs/2408.13589v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2408_13589.Defs

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Tactic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Sylvester's Identity, Alladi's Theorem, and Trivariate `s`-Duplicate Generating Functions

Formalization of Sylvester's identity (`\label{eqSylvester}`), Alladi's partition identity
(Theorem 1, `\label{thm1}`), Alladi's `q`-series identity (`\label{eqAlladi}`), the trivariate
generating function for `s`-duplicate partitions, and the analysis of Theorem 10
(`\label{podgen}`): verified proof at `s = 4` and disproof under standard Lean axioms for
all even `s \ge 6` from `arXiv:2408.13589` (Nadji--Moussa, 2024).

## Main declarations

* `sylvesterTerm`, `hasSum_sylvesterTerm`, `tsum_sylvesterTerm_eq_tprod`,
  `pentagonalSeries_eq_tsum_sylvesterTerm`: Sylvester's identity (`\label{eqSylvester}`,
  `paper.tex:240`) over arbitrary commutative rings and Hausdorff topological commutative rings.
* `IsDiffAtLeastThree`, `diffAtLeastThreePartitions`, `nuThree`,
  `alladi_sylvester_partition_eq`, `alladi_sylvester_n5_witness`: Theorem 1 (`\label{thm1}`,
  `paper.tex:270`) and its `n = 5` concrete witness.
* `sDuplicateTrivariateSeries`, `sDuplicateTrivariateSeriesEval11`,
  `coeff_sDuplicateTrivariateSeries_eq_sum_trivariateCount`,
  `sDuplicateTrivariateSeries_mul_denom`, `hasProd_sDuplicateTrivariateSeries`,
  `sDuplicateTrivariateSeries_eq_tprod`: trivariate generating series of `s`-duplicate
  partitions and its infinite product (`paper.tex:1023`).
* `alladiTerm`, `eqAlladi_mul`, `eqAlladi`, `sDuplicateTrivariateSeries_four_eq_alladi`:
  Alladi's identity (`\label{eqAlladi}`, `paper.tex:255, 259`) and its `s = 4` specialization.
* `podgenAk`, `podgenTerm`, `podgenLiteralRHS`, `podgenLiteralRHSEval11`,
  `thm_10_podgen_four`, `thm_10_podgen_coeff_three_ne`, `thm_10_podgen_disproof`,
  `thm_10_podgen_bivariate_disproof`, `thm_10_standing_nonvacuity`: verification of Theorem 10
  (`\label{podgen}`, `paper.tex:1027`) at `s = 4` and standard-Lean-axioms refutation for all
  even `s \ge 6` at `q^3` (`D_s(3) = 2` vs `1`), together with standing-hypotheses non-vacuity.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.13589`, `CC BY 4.0`):
equations `\label{eqSylvester}` (`paper.tex:240`), `\label{eqAlladi}` (`paper.tex:255, 259`),
Theorem 1 (`\label{thm1}`, `paper.tex:270`), trivariate generating function (`paper.tex:1023`),
and Theorem 10 (`\label{podgen}`, `paper.tex:1027-1137`).

## Formalization notes

Theorem 10 (`\label{podgen}`, `paper.tex:1027-1036`) asserts a closed series formula for the
trivariate generating function of `s`-duplicate partitions for every even `s \ge 4`. While true
at `s = 4` (`thm_10_podgen_four`), the formula is false for every even `s \ge 6`: at `q^3`
(`z = b = 1`), `D_s(3) = 2` whereas the literal RHS coefficient is `1` (`thm_10_podgen_disproof`).
In addition, the `s = 4` display at `paper.tex:1126-1135` writes `(-zq^2; q^2)_k` and
`(-bq^2; q)_{k-1}` in place of `(zq^2; q^2)_k` and `(-bq; q^2)_{k-1}`.
-/

public section

open PowerSeries (X C coeff_mk coeff_one coeff_mul coeff_X_pow coeff_X_pow_mul' coeff_C_mul
  coeff_map coeff_zero_eq_constantCoeff isUnit_iff_constantCoeff)
open QAnalogue (qPochhammer qPochhammer_zero qPochhammer_one qPochhammer_succ_left
  qPochhammer_succ_right qPochhammer_def)
open Ring (inverse)
open Finset (mem_filter mem_univ mem_range mem_Icc mem_Ico mem_antidiagonal mem_insert
  mem_singleton mem_product mem_sigma mem_sdiff mem_biUnion sum_congr prod_congr prod_const
  prod_mul_distrib sum_range_succ sum_range_one prod_range_succ prod_range_succ' prod_range_one
  sum_const prod_ite prod_const_one)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2408_13589

private abbrev MP2 (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

/-! ### Private Helpers -/

private theorem ite_tt {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_ff {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private theorem dvd_coeff_zero {R : Type*} [CommSemiring R] {a : R⟦X⟧} {m k : ℕ}
    (h : X ^ m ∣ a) (hk : k < m) : a.coeff k = 0 := by
  obtain ⟨q, rfl⟩ := h; rw [coeff_X_pow_mul', ite_ff (by omega)]
private theorem dvd_sub_coeff_eq {R : Type*} [CommRing R] {a b : R⟦X⟧} {m : ℕ}
    (h : X ^ m ∣ a - b) {k : ℕ} (hk : k < m) : a.coeff k = b.coeff k :=
  sub_eq_zero.mp (map_sub (PowerSeries.coeff k) a b ▸ dvd_coeff_zero h hk)
private theorem hasSum_dvd {R : Type*} [CommSemiring R] [TopologicalSpace R] {f : ℕ → R⟦X⟧}
    (hf : ∀ k, X ^ k ∣ f k) :
    HasSum f (PowerSeries.mk fun d ↦ (∑ k ∈ Finset.range (d + 1), f k).coeff d) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    dvd_coeff_zero (hf k) (by simp only [mem_range, not_lt] at hk; omega)
private theorem coeff_mul_congr {R : Type*} [CommSemiring R] {f f' g g' : R⟦X⟧} {d : ℕ}
    (hf : ∀ i ≤ d, f.coeff i = f'.coeff i) (hg : ∀ j ≤ d, g.coeff j = g'.coeff j) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [coeff_mul, coeff_mul]; exact sum_congr rfl fun x hx ↦ by
    have := mem_antidiagonal.mp hx; rw [hf x.1 (by omega), hg x.2 (by omega)]
private theorem coeff_prod_eq {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d < n → X ^ (d + 1) ∣ f n - 1) {d N : ℕ} (hN : d + 1 ≤ N) :
    (∏ n ∈ Finset.range N, f n).coeff d = (∏ n ∈ Finset.range (d + 1), f n).coeff d := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [prod_range_succ, ← ih]; exact dvd_sub_coeff_eq
      (by rw [← mul_sub_one]; exact dvd_mul_of_dvd_right (hf d k hk) _) (by omega)
private theorem coeff_mk_prod {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d < n → X ^ (d + 1) ∣ f n - 1) {i d : ℕ} (hi : i ≤ d) :
    (PowerSeries.mk fun r ↦ (∏ n ∈ Finset.range (r + 1), f n).coeff r).coeff i =
      (∏ n ∈ Finset.range (d + 1), f n).coeff i :=
  (coeff_mk i _).trans (coeff_prod_eq f hf (by omega)).symm
private theorem dvd_prod_sub_mk {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d < n → X ^ (d + 1) ∣ f n - 1) {d : ℕ} {s : Finset ℕ}
    (hs : Finset.range (d + 1) ⊆ s) : X ^ (d + 1) ∣ (∏ n ∈ s, f n) -
      PowerSeries.mk fun r ↦ (∏ n ∈ Finset.range (r + 1), f n).coeff r := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  have hdvd : X ^ (d + 1) ∣ (∏ n ∈ s, f n) - ∏ n ∈ Finset.range (d + 1), f n := by
    rw [← Finset.union_sdiff_of_subset hs, Finset.prod_union Finset.sdiff_disjoint.symm,
      ← mul_sub_one]
    exact dvd_mul_of_dvd_right (Finset.prod_induction _ (fun z ↦ X ^ (d + 1) ∣ z - 1)
      (fun a b ha hb ↦ (show a * b - 1 = (a - 1) * b + (b - 1) by ring) ▸
        dvd_add (dvd_mul_of_dvd_left ha _) hb) (by simp) fun n hn ↦
      hf d n (by simp only [mem_sdiff, mem_range, not_lt] at hn; exact hn.2)) _
  rw [map_sub, coeff_mk, dvd_sub_coeff_eq hdvd hk,
    coeff_prod_eq f hf (by omega : k + 1 ≤ d + 1), sub_self]
private theorem inv_eq_of_mul {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    inverse b = a := by
  rw [← one_mul (inverse b), ← h, mul_assoc, Ring.mul_inverse_cancel b (.of_mul_eq_one_right a h),
    mul_one]
private theorem eq_mul_inv {R : Type*} [CommRing R] {a num den : R} (hnum : a * den = num)
    (hu : IsUnit den) : a = num * inverse den := by
  rw [← hnum, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
private theorem mul_inv_cancel_eq {R : Type*} [CommRing R] {D u v a : R} (hu : IsUnit u)
    (hD : D = v * u) : D * (a * inverse u) = v * a := by
  rw [hD, mul_assoc, mul_left_comm u, Ring.mul_inverse_cancel _ hu, mul_one]
private theorem isUnit_qPoch {R : Type*} [CommRing R] {a q : R⟦X⟧} (ha : a.constantCoeff = 0)
    (k : ℕ) : IsUnit (qPochhammer a q k) :=
  isUnit_iff_constantCoeff.mpr <| by simp [qPochhammer_def, map_prod, ha]
private theorem isUnit_sub_X_pow {R : Type*} [CommRing R] (c : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) :
    IsUnit (1 - c * X ^ n) := isUnit_iff_constantCoeff.mpr (by simp [hn])
private theorem dvd_add_sub {R : Type*} [CommRing R] (a : R) {e k : ℕ} (h : k ≤ e) :
    X ^ k ∣ (1 + C a * X ^ e : R⟦X⟧) - 1 :=
  add_sub_cancel_left (1 : R⟦X⟧) _ ▸ dvd_mul_of_dvd_right (pow_dvd_pow X h) _
private theorem dvd_sub_sub {R : Type*} [CommRing R] (a : R) {e k : ℕ} (h : k ≤ e) :
    X ^ k ∣ (1 - C a * X ^ e : R⟦X⟧) - 1 := by
  simpa only [map_neg, neg_mul, ← sub_eq_add_neg] using dvd_add_sub (-a) h
private theorem hasProd_add_arith {R : Type*} [CommRing R] [TopologicalSpace R] (a : R) {p r : ℕ}
    (hp : 1 ≤ p) : HasProd (fun n : ℕ ↦ (1 + C a * X ^ (p * n + r) : R⟦X⟧)) (PowerSeries.mk fun d
      ↦ (∏ n ∈ Finset.range (d + 1), (1 + C a * X ^ (p * n + r) : R⟦X⟧)).coeff d) :=
  PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ _
    hn ↦ dvd_add_sub a (by simp only [mem_range, not_lt] at hn; nlinarith)
private theorem tprod_add_arith {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (a : R)
    {p r : ℕ} (hp : 1 ≤ p) : (∏' n : ℕ, (1 + C a * X ^ (p * n + r) : R⟦X⟧)) = PowerSeries.mk fun d
      ↦ (∏ n ∈ Finset.range (d + 1), (1 + C a * X ^ (p * n + r) : R⟦X⟧)).coeff d :=
  (hasProd_add_arith a hp).tprod_eq
private theorem tprod_sub_arith {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (a : R)
    {p r : ℕ} (hp : 1 ≤ p) : (∏' n : ℕ, (1 - C a * X ^ (p * n + r) : R⟦X⟧)) = PowerSeries.mk fun d
      ↦ (∏ n ∈ Finset.range (d + 1), (1 - C a * X ^ (p * n + r) : R⟦X⟧)).coeff d := by
  simpa only [map_neg, neg_mul, ← sub_eq_add_neg] using tprod_add_arith (-a) hp
private theorem isUnit_tprod_add {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (a : R)
    {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    IsUnit (∏' n : ℕ, (1 + C a * X ^ (p * n + r) : R⟦X⟧)) := by
  rw [tprod_add_arith a hp, isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_mk,
    Finset.range_one, Finset.prod_singleton]; simp [show r ≠ 0 by omega]
private theorem isUnit_tprod_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (a : R)
    {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    IsUnit (∏' n : ℕ, (1 - C a * X ^ (p * n + r) : R⟦X⟧)) := by
  simpa only [map_neg, neg_mul, ← sub_eq_add_neg] using isUnit_tprod_add (-a) hp hr
private theorem hasProd_filter {R : Type*} [CommRing R] [TopologicalSpace R] {m : ℕ} (hm : m ≠ 0)
    {g : ℕ → R⟦X⟧} {S : R⟦X⟧} (hg : HasProd (fun j ↦ g (m * (j + 1))) S) :
    HasProd (fun i : ℕ ↦ if m ∣ (i + 1) then g (i + 1) else 1) S := by
  let e : ℕ → ℕ := fun j ↦ m * j + (m - 1); have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm
  have he : Function.Injective e := fun _ _ h ↦ Nat.mul_left_cancel hmpos (Nat.add_right_cancel h)
  refine (he.hasProd_iff (a := S) (f := fun i : ℕ ↦ if m ∣ (i + 1) then g (i + 1) else 1)
    fun i hi ↦ ite_ff fun ⟨k, hk⟩ ↦ ?_).mp (hg.congr_fun fun j ↦ by
      have h1 : m * j + (m - 1) + 1 = m * (j + 1) := by rw [mul_add_one]; omega
      dsimp [e]; rw [h1, ite_tt (dvd_mul_right m _)])
  rcases k with _ | k'; · omega
  exact hi ⟨k', by dsimp [e]; rw [mul_add_one] at hk; omega⟩
private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n := ⟨l, fun ha ↦ hl _ (Multiset.mem_coe.mp ha), (Multiset.sum_coe l).trans hs⟩
private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ ↦ by omega) (Multiset.pairwise_sort _ _) h
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))
private theorem inv_qPoch_succ {R : Type*} [CommRing R] (r : ℕ) :
    inverse (qPochhammer (X : R⟦X⟧) X r) * inverse (1 - X ^ (r + 1)) =
      inverse (qPochhammer X X (r + 1)) := by
  have hu := isUnit_qPoch (a := (X : R⟦X⟧)) (q := X) (by simp) r
  have hv := one_mul (X ^ (r + 1) : R⟦X⟧) ▸ isUnit_sub_X_pow (1 : R⟦X⟧) (by omega)
  rw [qPochhammer_succ_right, ← pow_succ']; exact (inv_eq_of_mul (by rw [mul_mul_mul_comm,
    Ring.inverse_mul_cancel _ hu, Ring.inverse_mul_cancel _ hv, mul_one])).symm

/-! ### Sylvester's Identity -/

section Sylvester

/-- The `k`-th summand of Sylvester's identity (`\label{eqSylvester}`, `paper.tex:240`):
`1` at `k = 0` and
`b^k X^{k(3k-1)/2} (-bX; X)_{k-1} (1 + b X^{2k}) / (X; X)_k` for `k ≥ 1`. -/
@[expose] noncomputable def sylvesterTerm {R : Type*} [CommRing R] (b : R) (k : ℕ) : R⟦X⟧ :=
  if k = 0 then 1 else PowerSeries.C (b ^ k) * X ^ (k * (3 * k - 1) / 2) *
      QAnalogue.qPochhammer (-PowerSeries.C b * X) X (k - 1) *
      (1 + PowerSeries.C b * X ^ (2 * k)) * Ring.inverse (QAnalogue.qPochhammer X X k)

theorem sylvesterTerm_def {R : Type*} [CommRing R] (b : R) (k : ℕ) :
    sylvesterTerm b k = if k = 0 then 1 else PowerSeries.C (b ^ k) * X ^ (k * (3 * k - 1) / 2) *
        QAnalogue.qPochhammer (-PowerSeries.C b * X) X (k - 1) *
        (1 + PowerSeries.C b * X ^ (2 * k)) * Ring.inverse (QAnalogue.qPochhammer X X k) := rfl

@[simp]
theorem sylvesterTerm_zero {R : Type*} [CommRing R] (b : R) : sylvesterTerm b 0 = 1 := rfl

theorem sylvesterTerm_succ {R : Type*} [CommRing R] (b : R) (k : ℕ) :
    sylvesterTerm b (k + 1) = PowerSeries.C (b ^ (k + 1)) * X ^ ((k + 1) * (3 * k + 2) / 2) *
        QAnalogue.qPochhammer (-PowerSeries.C b * X) X k *
        (1 + PowerSeries.C b * X ^ (2 * (k + 1))) *
        Ring.inverse (QAnalogue.qPochhammer X X (k + 1)) := by
  simp [sylvesterTerm_def, show 3 * (k + 1) - 1 = 3 * k + 2 by omega]

private noncomputable def sylvSer {R : Type*} [CommRing R] (z : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  if k = 0 then 1 else z ^ k * X ^ (k * (3 * k - 1) / 2) *
    qPochhammer (-z * X) X (k - 1) * (1 + z * X ^ (2 * k)) * inverse (qPochhammer X X k)
private noncomputable def sylvA {R : Type*} [CommRing R] (z : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  z ^ k * X ^ (k * (3 * k - 1) / 2) * qPochhammer (-z * X) X (k - 1) *
    inverse (qPochhammer X X (k - 1))
private noncomputable def sylvB {R : Type*} [CommRing R] (z : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  z ^ k * X ^ (k * (3 * k + 1) / 2) * qPochhammer (-z * X) X k * inverse (qPochhammer X X k)
private theorem sylv_eq_ser {R : Type*} [CommRing R] (b : R) (k : ℕ) :
    sylvesterTerm b k = sylvSer (C b) k := by
  by_cases hk : k = 0 <;> simp [sylvesterTerm_def, sylvSer, hk]
private theorem sylv_exp_add (k : ℕ) : k * (3 * k - 1) / 2 + k = k * (3 * k + 1) / 2 := by
  rcases k with _ | m <;> [simp; (rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 2),
    show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; congr 1; ring)]
private theorem sylv_split {R : Type*} [CommRing R] (z : R⟦X⟧) {k : ℕ} (hk : 1 ≤ k) :
    sylvSer z k = sylvA z k + sylvB z k := by
  rcases k with _ | m; · omega
  have hu := isUnit_qPoch (a := (X : R⟦X⟧)) (q := X) (by simp)
  rw [sylvSer, sylvA, sylvB, ite_ff m.succ_ne_zero, Nat.add_sub_cancel]
  refine (hu (m + 1)).mul_left_cancel ?_; set Qs := qPochhammer (X : R⟦X⟧) X (m + 1)
  rw [mul_add Qs, mul_inv_cancel_eq (hu (m + 1)) (one_mul Qs).symm,
    mul_inv_cancel_eq (hu m) (by dsimp [Qs]; rw [qPochhammer_succ_right, ← pow_succ', mul_comm]),
    mul_inv_cancel_eq (hu (m + 1)) (one_mul Qs).symm, one_mul, one_mul,
    show 1 + z * X ^ (2 * (m + 1)) = (1 - X ^ (m + 1)) + X ^ (m + 1) * (1 + z * X ^ (m + 1)) by
      rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]; ring,
    ← show (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) - 1) / 2) * X ^ (m + 1) =
      X ^ ((m + 1) * (3 * (m + 1) + 1) / 2) by rw [← pow_add, sylv_exp_add],
    ← show qPochhammer (-z * X) X m * (1 + z * X ^ (m + 1)) = qPochhammer (-z * X) X (m + 1) by
      rw [qPochhammer_succ_right]; congr 1; rw [pow_succ']; ring]; ring
private theorem sylv_shift {R : Type*} [CommRing R] (z : R⟦X⟧) {k : ℕ} (hk : 1 ≤ k) :
    (1 + z * X) * sylvSer (z * X) k = sylvB z k + sylvA z (k + 1) := by
  have hp := (qPochhammer_succ_left (-z * X) X (k - 1)).symm
  rw [Nat.sub_add_cancel hk, show (1 : R⟦X⟧) - (-z * X) = 1 + z * X by ring,
    show (-z * X) * X = -(z * X) * X by ring] at hp
  have hexp : k * (3 * k + 1) / 2 + (2 * k + 1) = (k + 1) * (3 * (k + 1) - 1) / 2 := by
    rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 2), show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
    congr 1; ring
  rw [sylvSer, sylvB, sylvA, ite_ff (by omega), Nat.add_sub_cancel,
    ← show (X : R⟦X⟧) ^ (k * (3 * k + 1) / 2) * X ^ (2 * k + 1) =
      X ^ ((k + 1) * (3 * (k + 1) - 1) / 2) by rw [← pow_add, hexp],
    ← show (X : R⟦X⟧) ^ (k * (3 * k - 1) / 2) * X ^ k = X ^ (k * (3 * k + 1) / 2) by
      rw [← pow_add, sylv_exp_add], ← hp, mul_pow,
    show (z * X) * X ^ (2 * k) = z * X ^ (2 * k + 1) by rw [pow_succ']; ring, pow_succ]; ring
private theorem sylv_step {R : Type*} [CommRing R] (z : R⟦X⟧) {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.range (M + 1), sylvSer z k) =
      (1 + z * X) * (∑ k ∈ Finset.range M, sylvSer (z * X) k) + sylvB z M := by
  induction M, hM using Nat.le_induction with
  | base => rw [sum_range_succ, sum_range_one, sum_range_one,
      show sylvSer z 0 = 1 by simp [sylvSer], show sylvSer (z * X) 0 = 1 by simp [sylvSer],
      sylv_split z le_rfl, show sylvA z 1 = z * X by simp [sylvA, qPochhammer_zero]]; ring
  | succ m hm ih => rw [sum_range_succ, ih, sum_range_succ, mul_add, sylv_split z (by omega),
      sylv_shift z hm]; ring
private theorem dvd_sylv_partial_sub {R : Type*} [CommRing R] (N j : ℕ) (z : R⟦X⟧) :
    X ^ (N + 1 + j) ∣ (∑ k ∈ Finset.range (N + 1), sylvSer (z * X ^ j) k) -
      ∏ n ∈ Finset.range N, (1 + (z * X ^ j) * X ^ (n + 1)) := by
  induction N generalizing j with | zero => simp [sylvSer] | succ m ih =>
    have hsh : (z * X ^ j) * X = z * X ^ (j + 1) := by rw [pow_succ]; ring
    set P' := ∏ n ∈ Finset.range m, (1 + z * X ^ (j + 1) * X ^ (n + 1))
    set S' := ∑ k ∈ Finset.range (m + 1), sylvSer (z * X ^ (j + 1)) k
    have hprod : ∏ n ∈ Finset.range (m + 1), (1 + (z * X ^ j) * X ^ (n + 1)) =
        (1 + z * X ^ (j + 1)) * P' := by
      rw [prod_range_succ', mul_comm, pow_one, hsh]
      exact congrArg _ (prod_congr rfl fun n _ ↦ by rw [pow_succ', pow_succ]; ring)
    rw [sylv_step (z * X ^ j) (by omega), hsh, hprod,
      show (1 + z * X ^ (j + 1)) * S' + sylvB (z * X ^ j) (m + 1) - (1 + z * X ^ (j + 1)) * P' =
        (1 + z * X ^ (j + 1)) * (S' - P') + sylvB (z * X ^ j) (m + 1) by ring]
    have hexp : m + 2 + j ≤ j * (m + 1) + (m + 1) * (3 * (m + 1) + 1) / 2 := by
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        (by nlinarith : (m + 2) * 2 ≤ (m + 1) * (3 * (m + 1) + 1))
      have := Nat.le_mul_of_pos_right j (by omega : 0 < m + 1); omega
    refine dvd_add (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega)) (ih (j + 1))) _)
      (dvd_trans (pow_dvd_pow X hexp) (by rw [pow_add, sylvB, mul_pow, ← pow_mul]; exact
        ⟨z ^ (m + 1) * qPochhammer (-(z * X ^ j) * X) X (m + 1) *
          inverse (qPochhammer X X (m + 1)), by ring⟩))
private theorem dvd_sylvTerm {R : Type*} [CommRing R] (b : R) (k : ℕ) :
    X ^ k ∣ sylvesterTerm b k := by
  rcases k with _ | m; · simp
  rw [sylvesterTerm_succ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) ((Nat.le_div_iff_mul_le (by decide)).mpr
      (by nlinarith : (m + 1) * 2 ≤ (m + 1) * (3 * m + 2)))) _) _) _) _

/-- Finite-product vs partial-sum coefficient equality for Sylvester's identity (`paper.tex:240`).
-/
theorem coeff_prod_one_add_C_mul_eq_sum_sylvesterTerm {R : Type*} [CommRing R] (b : R) (d : ℕ) :
    (∏ i ∈ Finset.range (d + 1), (1 + PowerSeries.C b * X ^ (i + 1) : R⟦X⟧)).coeff d =
      (∑ k ∈ Finset.range (d + 1), sylvesterTerm b k).coeff d := by
  have hd := dvd_sylv_partial_sub (R := R) (d + 1) 0 (C b)
  simp only [pow_zero, mul_one, add_zero] at hd
  have hc := (dvd_sub_coeff_eq hd (k := d) (by omega)).symm
  have hz : (sylvSer (C b) (d + 1)).coeff d = 0 := dvd_coeff_zero
    ((sylv_eq_ser b (d + 1)) ▸ dvd_sylvTerm b (d + 1)) (by omega)
  rw [sum_range_succ, map_add, hz, add_zero] at hc
  exact hc.trans (congrArg (PowerSeries.coeff d) (sum_congr rfl fun k _ ↦
    (sylv_eq_ser b k).symm))

/-- `HasSum` form of Sylvester's identity (`\label{eqSylvester}`, `paper.tex:240`) against any
limit `g` satisfying `HasProd (fun n ↦ 1 + C b * X ^ (n + 1)) g` in a Hausdorff ring. -/
theorem hasSum_sylvesterTerm_of_hasProd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {b : R} {g : R⟦X⟧} (hg : HasProd (fun n : ℕ ↦ (1 + PowerSeries.C b * X ^ (n + 1))) g) :
    HasSum (sylvesterTerm b) g := by
  have hp := hasProd_add_arith (R := R) b (p := 1) (r := 1) le_rfl; simp only [one_mul] at hp
  rw [← hp.unique hg, show (PowerSeries.mk fun d ↦ (∏ n ∈ Finset.range (d + 1), (1 + C b * X ^
    (n + 1) : R⟦X⟧)).coeff d) = PowerSeries.mk fun d ↦ (∑ k ∈ Finset.range (d + 1),
      sylvesterTerm b k).coeff d from PowerSeries.ext fun d ↦ by
    simp [coeff_prod_one_add_C_mul_eq_sum_sylvesterTerm]]
  exact hasSum_dvd (dvd_sylvTerm b)

/-- **Sylvester's identity (`HasSum` form, `\label{eqSylvester}`, `paper.tex:240`)**:
over any Hausdorff topological commutative ring `R`, `sylvesterTerm b` sums to
`\prod' n : \mathbb{N}, (1 + C b * X ^ (n + 1))`. -/
theorem hasSum_sylvesterTerm {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (b : R) :
    HasSum (sylvesterTerm b) (∏' n : ℕ, (1 + PowerSeries.C b * X ^ (n + 1) : R⟦X⟧)) := by
  have hp := hasProd_add_arith (R := R) b (p := 1) (r := 1) le_rfl
  simp only [one_mul] at hp; exact hasSum_sylvesterTerm_of_hasProd (hp.tprod_eq ▸ hp)

/-- **Sylvester's identity (`\label{eqSylvester}`, `paper.tex:240`)**:
over any Hausdorff topological commutative ring `R`,
`\prod_{n \ge 1} (1 + b q^n) = 1 + \sum_{k \ge 1} b^k q^{(3k^2-k)/2} (-bq; q)_{k-1}
(1 + b q^{2k}) / (q; q)_k`. -/
theorem tsum_sylvesterTerm_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (b : R) :
    (∏' n : ℕ, (1 + PowerSeries.C b * X ^ (n + 1) : R⟦X⟧)) = ∑' k : ℕ, sylvesterTerm b k :=
  (hasSum_sylvesterTerm b).tsum_eq.symm

/-- Polynomial-variable specialization (`b = Polynomial.X`) of Sylvester's identity. -/
theorem tsum_sylvesterTerm_polyX_eq_tprod (R : Type*) [CommRing R]
    [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)] :
    (∏' n : ℕ, (1 + PowerSeries.C (Polynomial.X : Polynomial R) * X ^ (n + 1))) =
      ∑' k : ℕ, sylvesterTerm (Polynomial.X : Polynomial R) k :=
  tsum_sylvesterTerm_eq_tprod (Polynomial.X : Polynomial R)

/-- Euler's pentagonal series (`b = -1` specialization of Sylvester's identity). -/
theorem pentagonalSeries_eq_tsum_sylvesterTerm {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] : PowerSeries.pentagonalSeries R = ∑' k : ℕ, sylvesterTerm (-1 : R) k := by
  rw [← tsum_sylvesterTerm_eq_tprod (-1 : R),
    ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow (R := R)]
  congr 1; ext n; simp [sub_eq_add_neg]

end Sylvester

/-! ### Theorem 1: Alladi's Partition Identity -/

section Theorem1Alladi

/-- `IsDiffAtLeastThree p` holds when adjacent parts of `p.parts.sort (· ≥ ·)` differ by at
least `3`. -/
@[expose] def IsDiffAtLeastThree {n : ℕ} (p : Nat.Partition n) : Prop :=
  let l := p.parts.sort (· ≥ ·); ∀ (i : ℕ) (_hi : i + 1 < l.length), l[i] ≥ l[i + 1] + 3

theorem isDiffAtLeastThree_def {n : ℕ} (p : Nat.Partition n) : IsDiffAtLeastThree p ↔
      ∀ (i : ℕ) (_hi : i + 1 < (p.parts.sort (· ≥ ·)).length),
        (p.parts.sort (· ≥ ·))[i] ≥ (p.parts.sort (· ≥ ·))[i + 1] + 3 := Iff.rfl

instance instDecidableIsDiffAtLeastThree {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsDiffAtLeastThree p) :=
  decidable_of_iff (∀ i : Fin ((p.parts.sort (· ≥ ·)).length - 1),
    (p.parts.sort (· ≥ ·))[i.1] ≥ (p.parts.sort (· ≥ ·))[i.1 + 1] + 3)
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

/-- The finite set of partitions of `n` into parts differing by at least `3`. -/
@[expose] def diffAtLeastThreePartitions (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsDiffAtLeastThree

theorem diffAtLeastThreePartitions_def (n : ℕ) :
    diffAtLeastThreePartitions n = Finset.univ.filter IsDiffAtLeastThree := rfl

@[simp] theorem mem_diffAtLeastThreePartitions {n : ℕ} {p : Nat.Partition n} :
    p ∈ diffAtLeastThreePartitions n ↔ IsDiffAtLeastThree p := by
  simp [diffAtLeastThreePartitions_def]

/-- Alladi's `\nu_3(p)` statistic: number of consecutive indices `i` in `p.parts.sort (· ≥ ·)`
with `l[i] - l[i + 1] > 3`, including `1` if the smallest part is `≥ 3`. -/
@[expose] def nuThree {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let l := p.parts.sort (· ≥ ·)
  (Finset.univ.filter fun i : Fin (l.length - 1) ↦ l[i.1] > l[i.1 + 1] + 3).card +
    if ∃ a ∈ l.getLast?, 3 ≤ a then 1 else 0

theorem nuThree_def {n : ℕ} (p : Nat.Partition n) : nuThree p =
      (Finset.univ.filter fun i : Fin ((p.parts.sort (· ≥ ·)).length - 1) ↦
          (p.parts.sort (· ≥ ·))[i.1] > (p.parts.sort (· ≥ ·))[i.1 + 1] + 3).card +
        if ∃ a ∈ (p.parts.sort (· ≥ ·)).getLast?, 3 ≤ a then 1 else 0 := rfl

@[simp] theorem nuThree_zero (p : Nat.Partition 0) : nuThree p = 0 := by simp [nuThree_def]

private theorem coeff_distinctsWeighted_prod {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    (∏ i ∈ Finset.range (n + 1), (1 + PowerSeries.C c * X ^ (i + 1) : R⟦X⟧)).coeff n =
      ∑ p ∈ Nat.Partition.distincts n, c ^ p.parts.card := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun _ m ↦ if m = 1 then c else 0
  have hp2 := hasProd_add_arith (R := R) c (p := 1) (r := 1) le_rfl; simp only [one_mul] at hp2
  rw [show (∏ i ∈ Finset.range (n + 1), (1 + C c * X ^ (i + 1) : R⟦X⟧)).coeff n =
      (Nat.Partition.genFun w).coeff n by
    rw [((Nat.Partition.hasProd_genFun w).congr_fun (g := fun i : ℕ ↦
      (1 + C c * X ^ (i + 1) : R⟦X⟧)) fun i ↦ by
        rw [tsum_eq_single 0 fun j hj ↦ by simp [w, hj]]; simp [w, PowerSeries.smul_eq_C_mul]
      ).unique hp2, coeff_mk], Nat.Partition.coeff_genFun, Nat.Partition.distincts,
    Finset.sum_filter]; refine sum_congr rfl fun p _ ↦ ?_
  simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  split_ifs with hnod
  · rw [prod_congr rfl fun a ha ↦ show w a (p.parts.count a) = c from by
        have := Multiset.nodup_iff_count_le_one.mp hnod a
        have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
        simp [w, show p.parts.count a = 1 by omega],
      prod_const, Multiset.toFinset_card_of_nodup hnod]
  · obtain ⟨a, ha⟩ := by simpa [Multiset.nodup_iff_count_le_one] using hnod
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr
      (Multiset.count_pos.mp (by omega : 0 < p.parts.count a))) (ite_ff (by omega))
private theorem coeff_prod_fin_mk_aux {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) (H : Fin k → R⟦X⟧)
    (w : Fin k → ℕ → R)
    (hH : ∀ j d, (H j).coeff d = if (j.1 + 1) ∣ d then w j (d / (j.1 + 1)) else 0)
    {n : ℕ} (hn : n ≤ N) :
    (∏ j : Fin k, H j).coeff n = ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin (N + 1) ↦
        (∑ j : Fin k, (j.1 + 1) * (g j).1) = n), ∏ j : Fin k, w j (g j).1 := by
  rw [PowerSeries.coeff_prod, ← Finset.sum_filter_of_ne (p := fun l : Fin k →₀ ℕ ↦
      ∀ j, (j.1 + 1) ∣ l j) fun l _ hne ↦ by
    by_contra h; push Not at h; obtain ⟨j, hj⟩ := h
    exact hne (Finset.prod_eq_zero (mem_univ j) (by rw [hH, ite_ff hj]))]
  refine (Finset.sum_bij (fun g _ ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (j.1 + 1) * (g j).1)
    (fun g hg ↦ mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨(mem_filter.mp hg).2,
      Finset.subset_univ _⟩, fun j ↦ dvd_mul_right _ _⟩)
    (fun _ _ _ _ h ↦ funext fun j ↦ Fin.ext (Nat.mul_left_cancel (Nat.succ_pos j.1)
      (by simpa using DFunLike.congr_fun h j))) (fun l hl ↦ ?_) fun _ _ ↦ prod_congr rfl
    fun j _ ↦ by simp [hH, Nat.mul_div_cancel_left _ (Nat.succ_pos j.1)]).symm
  obtain ⟨hl1, hl2⟩ := mem_filter.mp hl; have hsum := (Finset.mem_finsuppAntidiag.mp hl1).1
  exact ⟨fun j ↦ ⟨l j / (j.1 + 1), Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans (hsum ▸ hn)))⟩,
    mem_filter.mpr ⟨mem_univ _, (sum_congr rfl fun j _ ↦ Nat.mul_div_cancel' (hl2 j)).trans
      hsum⟩, Finsupp.ext fun j ↦ Nat.mul_div_cancel' (hl2 j)⟩
private theorem sum_filter_le_eq_add {k : ℕ} (f : Fin k → ℕ) (i : ℕ) (hi : i < k) :
    (∑ j : Fin k with i ≤ j.1, f j) = f ⟨i, hi⟩ + ∑ j : Fin k with i + 1 ≤ j.1, f j := by
  rw [show Finset.univ.filter (fun j : Fin k ↦ i ≤ j.1) = insert ⟨i, hi⟩
    (Finset.univ.filter (fun j : Fin k ↦ i + 1 ≤ j.1)) by ext j; simp [Fin.ext_iff]; omega,
    Finset.sum_insert (by simp)]
private theorem gapSum_eq_sum_gapList {k : ℕ} (g : Fin k → ℕ) :
    (List.ofFn fun i : Fin k ↦ 3 * (k - 1 - i.1) + 1 + ∑ j : Fin k with i.1 ≤ j.1, g j).sum =
      k * (3 * k - 1) / 2 + ∑ j : Fin k, (j.1 + 1) * g j := by
  have h2 : 2 * ∑ i ∈ Finset.range k, (3 * i + 1) = k * (3 * k - 1) := by
    cases k with | zero => simp | succ m =>
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; clear g
      induction m with | zero => simp | succ p ih => rw [sum_range_succ, mul_add, ih]; ring
  rw [List.sum_ofFn, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i ↦ 3 * (k - 1 - i)
    + 1), Finset.sum_range_reflect (fun i ↦ 3 * i + 1) k, ← h2, Nat.mul_div_cancel_left _
    (by decide), show ∑ x : Fin k, ∑ j : Fin k with x.1 ≤ j.1, g j =
      ∑ j : Fin k, (j.1 + 1) * g j by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]; exact sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_filter, sum_const, smul_eq_mul, ← Fin.card_Iic]; congr 2; ext; simp]
private theorem gap_bij_card_and_nu {R : Type*} [CommRing R] (c : R) {n k : ℕ} (hk : 1 ≤ k) :
    (∑ p ∈ (diffAtLeastThreePartitions n).filter (fun p ↦ p.parts.card = k),
        (1 + c) ^ nuThree p) = ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin (n + 1) ↦
          k * (3 * k - 1) / 2 + (∑ j : Fin k, (j.1 + 1) * (g j).1) = n),
        (∏ i : Fin (k - 1), if 1 ≤ (g ⟨i.1, by omega⟩).1 then (1 + c) else 1) *
          (if 2 ≤ (g ⟨k - 1, by omega⟩).1 then (1 + c) else 1) := by
  let S_g := Finset.univ.filter (fun g : Fin k → Fin (n + 1) ↦
    k * (3 * k - 1) / 2 + (∑ j : Fin k, (j.1 + 1) * (g j).1) = n)
  let gl : (Fin k → Fin (n + 1)) → List ℕ := fun g ↦
    List.ofFn fun i : Fin k ↦ 3 * (k - 1 - i.1) + 1 + ∑ j : Fin k with i.1 ≤ j.1, (g j).1
  let mkPart : (g : Fin k → Fin (n + 1)) → g ∈ S_g → Nat.Partition n := fun g hg ↦
    ofList n (gl g) (fun _ ha ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; omega)
      ((gapSum_eq_sum_gapList (fun j ↦ (g j).1)).trans (mem_filter.mp hg).2)
  have hmk_sort g (hg : g ∈ S_g) : (mkPart g hg).parts.sort (· ≥ ·) = gl g :=
    sort_coe_of_pairwise (List.pairwise_iff_getElem.mpr fun i₁ i₂ h₁ h₂ hlt ↦ by
      simp only [gl, List.length_ofFn, List.getElem_ofFn] at h₁ h₂ ⊢
      have := Finset.sum_le_sum_of_subset (f := fun j : Fin k ↦ (g j).1) (s := Finset.univ.filter
        fun j : Fin k ↦ i₂ ≤ j.1) (t := Finset.univ.filter fun j : Fin k ↦ i₁ ≤ j.1)
        fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩; omega)
  have hlast_f : (Finset.univ.filter fun j : Fin k ↦ k - 1 ≤ j.1) = {⟨k - 1, by omega⟩} := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
  refine (Finset.sum_bij (fun g hg ↦ mkPart g hg) (fun g hg ↦ mem_filter.mpr
    ⟨mem_diffAtLeastThreePartitions.mpr fun i hi ↦ by
      simp only [hmk_sort g hg, List.length_ofFn, List.getElem_ofFn, gl] at hi ⊢
      rw [sum_filter_le_eq_add _ i (by omega)]; omega,
      by simp [mkPart, ofList, gl]⟩) ?_ ?_ ?_).symm
  · intro g₁ hg₁ g₂ hg₂ heq
    have hget i (hi : i < k) : 3 * (k - 1 - i) + 1 + (∑ x : Fin k with i ≤ x.1, (g₁ x).1) =
        3 * (k - 1 - i) + 1 + (∑ x : Fin k with i ≤ x.1, (g₂ x).1) := by
      have h := (List.ext_getElem_iff.mp ((hmk_sort g₁ hg₁).symm.trans
        ((congrArg (·.parts.sort (· ≥ ·)) heq).trans (hmk_sort g₂ hg₂)))).2 i
        (by simp [gl, hi]) (by simp [gl, hi])
      simp only [gl, List.getElem_ofFn] at h; exact h
    ext j; rcases lt_or_eq_of_le (show j.1 ≤ k - 1 by omega) with hj | hj
    · have h0 := hget j.1 j.2; have h1 := hget (j.1 + 1) (by omega)
      rw [sum_filter_le_eq_add _ j.1 j.2, sum_filter_le_eq_add _ j.1 j.2] at h0
      simp only [Fin.eta] at h0; omega
    · have h0 := hget (k - 1) (by omega); simp only [hlast_f, Finset.sum_singleton] at h0
      rw [show j = ⟨k - 1, by omega⟩ from Fin.ext hj]; omega
  · intro p hp; obtain ⟨hdiff, hcard⟩ := mem_filter.mp hp
    rw [mem_diffAtLeastThreePartitions, isDiffAtLeastThree_def] at hdiff
    let l := p.parts.sort (· ≥ ·); have hlen : l.length = k := by simp [l, hcard]
    let a : ℕ → ℕ := fun i ↦ l[i]?.getD 0
    have ha_get i (hi : i < k) : a i = l[i]'(hlen ▸ hi) := by
      simp [a, List.getElem?_eq_getElem (hlen ▸ hi)]
    have hale i (hi : i < k) : a i ≤ n :=
      ha_get i hi ▸ p.sum_sort_parts ▸ List.le_sum_of_mem (List.getElem_mem _)
    let g : Fin k → Fin (n + 1) := fun i ↦
      ⟨if i.1 + 1 < k then a i.1 - a (i.1 + 1) - 3 else a (k - 1) - 1, by
        split_ifs <;> [have := hale i.1 i.2; have := hale (k - 1) (by omega)] <;> omega⟩
    have hrec d (hd : d < k) : 3 * d + 1 + ∑ j : Fin k with k - 1 - d ≤ j.1, (g j).1 =
        a (k - 1 - d) := by
      induction d with
      | zero =>
        simp only [Nat.sub_zero, Nat.mul_zero, zero_add, hlast_f, Finset.sum_singleton, g,
          ite_ff (by omega : ¬ k - 1 + 1 < k), ha_get (k - 1) (by omega)]
        have := p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp
          (List.getElem_mem (show k - 1 < l.length by omega))); omega
      | succ d' ih =>
        set m := k - 1 - (d' + 1); have ih' := ih (by omega)
        have h3 : a m ≥ a (k - 1 - d') + 3 := by
          rw [ha_get _ (by omega), ha_get _ (by omega)]
          simpa [show m + 1 = k - 1 - d' by omega] using hdiff m (by rw [hlen]; omega)
        have hgd : (g ⟨m, by omega⟩).1 = a m - a (k - 1 - d') - 3 := by
          dsimp [g]; rw [ite_tt (by omega : m + 1 < k), show m + 1 = k - 1 - d' by omega]
        rw [sum_filter_le_eq_add _ m (by omega), show m + 1 = k - 1 - d' by omega]; omega
    have hl_eq : l = gl g := List.ext_getElem (by simp [gl, hlen]) fun i _ _ ↦ by
      have hd := hrec (k - 1 - i) (by omega)
      rw [show k - 1 - (k - 1 - i) = i by omega, ha_get i (by omega)] at hd
      simp only [gl, List.getElem_ofFn]; omega
    have hg_mem : g ∈ S_g := mem_filter.mpr ⟨mem_univ _, (gapSum_eq_sum_gapList
      (fun j ↦ (g j).1)).symm.trans ((congrArg List.sum hl_eq.symm).trans p.sum_sort_parts)⟩
    exact ⟨g, hg_mem, Nat.Partition.sort_parts_injective ((hmk_sort g hg_mem).trans hl_eq.symm)⟩
  · intro g hg; let l := (mkPart g hg).parts.sort (· ≥ ·); have hsort : l = gl g := hmk_sort g hg
    have hlen : l.length = k := by rw [hsort, List.length_ofFn]
    have hl_get i (hi : i < k) : l[i]'(hlen ▸ hi) =
        3 * (k - 1 - i) + 1 + ∑ j : Fin k with i ≤ j.1, (g j).1 := by
      rw [List.getElem_of_eq hsort, List.getElem_ofFn]
    have hiff i (hi : i < k - 1) : l[i]'(hlen ▸ by omega) >
        l[i + 1]'(hlen ▸ by omega) + 3 ↔ 1 ≤ (g ⟨i, by omega⟩).1 := by
      rw [hl_get i (by omega), hl_get (i + 1) (by omega), sum_filter_le_eq_add _ i (by omega)]
      omega
    have hcard_nu : (Finset.univ.filter fun i : Fin (l.length - 1) ↦
          l[i.1] > l[i.1 + 1] + 3).card =
        (Finset.univ.filter fun i : Fin (k - 1) ↦ 1 ≤ (g ⟨i.1, by omega⟩).1).card :=
      Finset.card_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,
        (hiff i.1 (by omega)).mp (mem_filter.mp hi).2⟩) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        fun j hj ↦ ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _,
          (hiff j.1 j.2).mpr (mem_filter.mp hj).2⟩, rfl⟩
    have hlast_nu : l.getLast? = some (1 + (g ⟨k - 1, by omega⟩).1) := by
      rw [hsort, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [gl]; omega)]
      simp only [gl, List.length_ofFn, List.getElem_ofFn, Nat.sub_self, Nat.mul_zero, zero_add,
        hlast_f, Finset.sum_singleton]
    rw [nuThree_def, hcard_nu, hlast_nu, pow_add, prod_ite, prod_const_one, mul_one, prod_const]
    congr 1; split_ifs with h1 h2 <;> simp_all <;> omega
private theorem coeff_add_inv_sub {R : Type*} [CommRing R] (c : R) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (d : ℕ) :
    ((1 + PowerSeries.C c * X ^ (a * b) : R⟦X⟧) * Ring.inverse (1 - X ^ b)).coeff d =
      if b ∣ d then (if a * b ≤ d then 1 + c else 1) else 0 := by
  let P : R⟦X⟧ := PowerSeries.mk fun r ↦ if b ∣ r then (if a * b ≤ r then 1 + c else 1) else 0
  have hmul : (1 - X ^ b) * P = 1 + C c * X ^ (a * b) := by
    ext r; simp only [sub_mul, one_mul, map_sub, map_add, coeff_one, coeff_X_pow_mul',
      coeff_C_mul, coeff_X_pow, P, coeff_mk]; by_cases hd : b ∣ r
    · obtain ⟨t, rfl⟩ := hd
      have h1 (u) : a * b ≤ b * u ↔ a ≤ u := mul_comm a b ▸ Nat.mul_le_mul_left_iff hb
      have h2 : b * t = a * b ↔ t = a := mul_comm a b ▸ mul_right_inj' (by omega)
      rcases t with _ | u
      · simp [show ¬ b ≤ 0 by omega, show a ≠ 0 by omega, show b ≠ 0 by omega]
      · simp only [dvd_mul_right, ↓reduceIte, Nat.le_mul_of_pos_right b (Nat.succ_pos u),
          show b * (u + 1) - b = b * u by rw [Nat.mul_add_one, Nat.add_sub_cancel], h1, h2,
          show b * (u + 1) ≠ 0 by positivity]
        by_cases h : u + 1 = a; · subst h; simp
        · simp [h, show a ≤ u ↔ a ≤ u + 1 by omega]
    · simp only [hd, ↓reduceIte, show r ≠ 0 from fun h ↦ hd (h ▸ dvd_zero b),
        show r ≠ a * b from fun h ↦ hd ⟨a, by rw [h, mul_comm]⟩]
      by_cases hbr : b ≤ r
      · rw [ite_tt hbr, ite_ff fun h ↦ hd (Nat.sub_add_cancel hbr ▸ Nat.dvd_add h (dvd_refl b))]
        simp
      · simp [hbr]
  rw [← eq_mul_inv (by rw [mul_comm, hmul])
    (one_mul (X ^ b : R⟦X⟧) ▸ isUnit_sub_X_pow 1 (by omega))]; simp [P]
private theorem coeff_sylvesterTerm_eq_sum_filter {R : Type*} [CommRing R] (c : R) (n k : ℕ)
    (hk : 1 ≤ k) : (sylvesterTerm c k).coeff n =
      ∑ p ∈ (diffAtLeastThreePartitions n).filter (fun p ↦ p.parts.card = k),
        c ^ p.parts.card * (1 + c) ^ nuThree p := by
  rcases k with _ | r; · omega
  rw [sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2]), ← Finset.mul_sum,
    gap_bij_card_and_nu c hk]
  rcases lt_or_ge n ((r + 1) * (3 * (r + 1) - 1) / 2) with hlt | hle
  · rw [Finset.filter_eq_empty_iff.mpr fun g _ ↦ by omega, Finset.sum_empty, mul_zero,
      sylvesterTerm_def, ite_ff (Nat.succ_ne_zero r)]
    exact dvd_coeff_zero (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) hlt
  · let a : Fin (r + 1) → ℕ := fun j ↦ if j.1 + 1 < r + 1 then 1 else 2
    let H : Fin (r + 1) → R⟦X⟧ := fun j ↦
      (1 + C c * X ^ (a j * (j.1 + 1))) * inverse (1 - X ^ (j.1 + 1))
    let w : Fin (r + 1) → ℕ → R := fun j t ↦ if a j ≤ t then 1 + c else 1
    have hH_coeff j d : (H j).coeff d = if (j.1 + 1) ∣ d then w j (d / (j.1 + 1)) else 0 := by
      rw [show H j = (1 + C c * X ^ (a j * (j.1 + 1))) * inverse (1 - X ^ (j.1 + 1)) from rfl,
        coeff_add_inv_sub c (by dsimp [a]; split_ifs <;> omega) (Nat.succ_pos j.1)]
      simp only [w, Nat.le_div_iff_mul_le (Nat.succ_pos j.1)]
    have hinv_prod q : (∏ i ∈ Finset.range q, inverse (1 - X ^ (i + 1) : R⟦X⟧)) =
        inverse (qPochhammer (X : R⟦X⟧) X q) := by
      induction q with | zero => simp [qPochhammer_zero] | succ q ih =>
        rw [prod_range_succ, ih, inv_qPoch_succ]
    have hH_prod : sylvesterTerm c (r + 1) =
        C (c ^ (r + 1)) * X ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * ∏ j : Fin (r + 1), H j := by
      have hF : (∏ i : Fin r, H i.castSucc) =
          qPochhammer (-C c * X) X r * inverse (qPochhammer X X r) := by
        rw [prod_congr rfl fun i _ ↦ (by simp [H, a] :
            H i.castSucc = (1 + C c * X ^ (i.1 + 1)) * inverse (1 - X ^ (i.1 + 1))),
          prod_mul_distrib, Fin.prod_univ_eq_prod_range (fun i ↦ (1 + C c * X ^ (i + 1) : R⟦X⟧)),
          Fin.prod_univ_eq_prod_range (fun i ↦ inverse (1 - X ^ (i + 1) : R⟦X⟧)),
          qPochhammer_def, hinv_prod r]
        exact congrArg (· * _) (prod_congr rfl fun i _ ↦ by rw [pow_succ']; ring)
      rw [Fin.prod_univ_castSucc, hF]; dsimp only [H]
      rw [show a (Fin.last r) = 2 by simp [a], Fin.val_last,
        mul_assoc (qPochhammer (-C c * X) X r), mul_left_comm (inverse (qPochhammer X X r)),
        inv_qPoch_succ r, sylvesterTerm_def, ite_ff (Nat.succ_ne_zero r), Nat.add_sub_cancel]
      ring
    rw [hH_prod, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_tt hle,
      coeff_prod_fin_mk_aux (r + 1) H w hH_coeff (Nat.sub_le n _)]; congr 1
    refine sum_congr (by ext g; simp only [mem_filter, mem_univ, true_and]; omega) fun g _ ↦ ?_
    simp only [Nat.add_sub_cancel]; rw [Fin.prod_univ_castSucc]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ by
        simp only [w, a, Fin.val_castSucc, Nat.add_lt_add_iff_right, i.isLt, ↓reduceIte]; rfl)
      (by simp only [w, a, Fin.val_last, lt_self_iff_false, ↓reduceIte]; rfl)

/-- **Theorem 1 (`\label{thm1}`, `paper.tex:270`, Alladi's partition theorem)**:
for every `n : ℕ` and any element `c` of a commutative ring `R`,
`\sum_{p \in \mathrm{distincts}(n)} c^{|p|} =
\sum_{p \in D_3(n)} c^{|p|} (1 + c)^{\nu_3(p)}`. -/
theorem alladi_sylvester_partition_eq {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    (∑ p ∈ Nat.Partition.distincts n, c ^ p.parts.card) =
      ∑ p ∈ diffAtLeastThreePartitions n, c ^ p.parts.card * (1 + c) ^ nuThree p := by
  rw [← coeff_distinctsWeighted_prod, coeff_prod_one_add_C_mul_eq_sum_sylvesterTerm, map_sum]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [show diffAtLeastThreePartitions 0 = {default} by
      ext p; simp [Subsingleton.elim p default, isDiffAtLeastThree_def]]
  · rw [Finset.sum_range_eq_add_Ico _ (by omega), sylvesterTerm_zero, coeff_one, ite_ff hn0,
      zero_add, sum_congr rfl fun k hk ↦ coeff_sylvesterTerm_eq_sum_filter c n k (mem_Ico.mp
        hk).1, ← Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)]
    congr 1; ext p; simp only [mem_biUnion, mem_Ico, mem_filter]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨p.parts.card, ⟨Nat.pos_of_ne_zero fun h0 ↦
      hn0 (by simpa [Multiset.card_eq_zero.mp h0] using p.parts_sum.symm),
      Nat.lt_succ_of_le p.card_parts_le⟩, hp, rfl⟩⟩

/-- Natural-number version of Theorem 1 (`\label{thm1}`, `paper.tex:270`). -/
theorem alladi_sylvester_partition_eq_nat (c n : ℕ) :
    (∑ p ∈ Nat.Partition.distincts n, c ^ p.parts.card) =
      ∑ p ∈ diffAtLeastThreePartitions n, c ^ p.parts.card * (1 + c) ^ nuThree p := by
  exact_mod_cast alladi_sylvester_partition_eq (c : ℤ) n

/-- Concrete `n = 5` witness for Theorem 1 (`\label{thm1}`):
both sides equal `c + 2 c^2`. -/
theorem alladi_sylvester_n5_witness {R : Type*} [CommRing R] (c : R) :
    (∑ p ∈ Nat.Partition.distincts 5, c ^ p.parts.card) = c + 2 * c ^ 2 ∧
      (∑ p ∈ diffAtLeastThreePartitions 5, c ^ p.parts.card * (1 + c) ^ nuThree p) =
        c + 2 * c ^ 2 := by
  have himg_dist : (Nat.Partition.distincts 5).image (·.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2]} := by
    ext w; simp only [Finset.mem_image, Nat.Partition.distincts, mem_filter, mem_univ, true_and,
      mem_insert, mem_singleton]
    refine ⟨fun ⟨p, hnod, hp⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> exact
      ⟨ofList 5 _ (by decide) rfl, (by decide), sort_coe_of_pairwise (by decide)⟩⟩
    subst hp
    have hfail a : 1 < ((p.parts.sort (· ≥ ·) : Multiset ℕ)).count a → False := fun hc ↦
      absurd (Multiset.sort_eq p.parts (· ≥ ·) ▸ hc)
        (not_lt_of_ge (Multiset.nodup_iff_count_le_one.mp hnod a))
    rcases Nat.Partition.sort_parts_five p with h | h | h | h | h | h | h <;>
      first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) |
        exact absurd (by rw [h]; decide) (hfail 1) | exact absurd (by rw [h]; decide) (hfail 2)
  have hlhs : ∑ p ∈ Nat.Partition.distincts 5, c ^ p.parts.card = c + 2 * c ^ 2 := by
    rw [← sum_congr rfl fun p _ ↦ congrArg (c ^ ·) (Multiset.length_sort (· ≥ ·)),
      ← Finset.sum_image (f := (c ^ ·.length))
        (fun _ _ _ _ h ↦ Nat.Partition.sort_parts_injective h), himg_dist]; simp; ring
  exact ⟨hlhs, (alladi_sylvester_partition_eq c 5).symm.trans hlhs⟩

end Theorem1Alladi

/-! ### Trivariate Generating Series of `s`-Duplicate Partitions -/

section TrivariateSeries

/-- The trivariate generating series `\sum_{n \ge 0} \sum_{p \in D_s(n)} z^{|p|} b^{l(p)} q^n`
in `(MvPolynomial (Fin 2) R)⟦X⟧`, where `z = MvPolynomial.X 0` tracks the total number of parts
and `b = MvPolynomial.X 1` tracks the number of parts indivisible by `s / 2`. -/
@[expose] noncomputable def sDuplicateTrivariateSeries (R : Type*) [CommSemiring R] (s : ℕ) :
    (MvPolynomial (Fin 2) R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p ∈ sDuplicatePartitions s n,
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ p.parts.card *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (p.parts.filter fun a ↦ ¬ (s / 2) ∣ a).card

theorem sDuplicateTrivariateSeries_def (R : Type*) [CommSemiring R] (s : ℕ) :
    sDuplicateTrivariateSeries R s = PowerSeries.mk fun n ↦ ∑ p ∈ sDuplicatePartitions s n,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ p.parts.card *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^
          (p.parts.filter fun a ↦ ¬ (s / 2) ∣ a).card := rfl

@[simp, grind =]
theorem coeff_sDuplicateTrivariateSeries (R : Type*) [CommSemiring R] (s n : ℕ) :
    (sDuplicateTrivariateSeries R s).coeff n = ∑ p ∈ sDuplicatePartitions s n,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ p.parts.card *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^
          (p.parts.filter fun a ↦ ¬ (s / 2) ∣ a).card := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_sDuplicateTrivariateSeries (R : Type*) [CommSemiring R] (s : ℕ) :
    (sDuplicateTrivariateSeries R s).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_sDuplicateTrivariateSeries,
    show sDuplicatePartitions s 0 = {default} by ext p; simp [Subsingleton.elim p default]]; simp

/-- Coefficient of `q^n` in `sDuplicateTrivariateSeries R s` expanded explicitly in terms of the
trivariate partition counts `sDuplicateTrivariateCount s n r l`. -/
theorem coeff_sDuplicateTrivariateSeries_eq_sum_trivariateCount (R : Type*) [CommSemiring R]
    (s n : ℕ) : (sDuplicateTrivariateSeries R s).coeff n =
      ∑ r ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        (sDuplicateTrivariateCount s n r l : MvPolynomial (Fin 2) R) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ r *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ l := by
  rw [coeff_sDuplicateTrivariateSeries, show sDuplicatePartitions s n = (Finset.range (n + 1) ×ˢ
      Finset.range (n + 1)).biUnion (fun rl ↦ sDuplicateTrivariatePartitions s n rl.1 rl.2) by
    ext p; simp only [mem_biUnion, mem_product, mem_range, mem_sDuplicateTrivariatePartitions,
      mem_sDuplicatePartitions]
    exact ⟨fun hp ↦ ⟨(_, _), ⟨Nat.lt_succ_of_le p.card_parts_le, Nat.lt_succ_of_le
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans p.card_parts_le)⟩, hp, rfl, rfl⟩,
      fun ⟨_, _, h, _, _⟩ ↦ h⟩, Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
    fun p h1 h2 ↦ hne (by rw [mem_sDuplicateTrivariatePartitions] at h1 h2; ext <;> omega),
    Finset.sum_product]; exact sum_congr rfl fun r _ ↦ sum_congr rfl fun l _ ↦ by
    rw [sum_congr rfl fun p hp ↦ by
        obtain ⟨_, h1, h2⟩ := mem_sDuplicateTrivariatePartitions.mp hp; rw [h1, h2],
      sum_const, nsmul_eq_mul, sDuplicateTrivariateCount_def, mul_assoc]

/-- Evaluation of `sDuplicateTrivariateSeries R s` at `z = 1, b = 1` in `R⟦X⟧`. -/
@[expose] noncomputable def sDuplicateTrivariateSeriesEval11 (R : Type*) [CommSemiring R]
    (s : ℕ) : R⟦X⟧ :=
  PowerSeries.map (MvPolynomial.eval fun _ ↦ (1 : R)) (sDuplicateTrivariateSeries R s)

theorem sDuplicateTrivariateSeriesEval11_def (R : Type*) [CommSemiring R] (s : ℕ) :
    sDuplicateTrivariateSeriesEval11 R s =
      PowerSeries.map (MvPolynomial.eval fun _ ↦ (1 : R)) (sDuplicateTrivariateSeries R s) := rfl

@[simp, grind =]
theorem coeff_sDuplicateTrivariateSeriesEval11 (R : Type*) [CommSemiring R] (s n : ℕ) :
    (sDuplicateTrivariateSeriesEval11 R s).coeff n = (sDuplicateCount s n : R) := by
  rw [sDuplicateTrivariateSeriesEval11_def, coeff_map, coeff_sDuplicateTrivariateSeries, map_sum]
  simp [sDuplicateCount_def]

private theorem sDuplicateTrivariateSeries_eq_genFun (R : Type*) [CommRing R] (s : ℕ) :
    sDuplicateTrivariateSeries R s = Nat.Partition.genFun (fun a c ↦
      if (s / 2) ∣ a then (MvPolynomial.X 0 : MP2 R) ^ c else if c = 1 then
        (MvPolynomial.X 0 : MP2 R) * MvPolynomial.X 1 else 0) :=
  PowerSeries.ext fun n ↦ by
    let z : MP2 R := MvPolynomial.X 0; let b : MP2 R := MvPolynomial.X 1
    let w := fun a c ↦ if (s / 2) ∣ a then z ^ c else if c = 1 then z * b else 0
    rw [coeff_sDuplicateTrivariateSeries, Nat.Partition.coeff_genFun w n,
      sDuplicatePartitions_def, Finset.sum_filter]; refine sum_congr rfl fun p _ ↦ ?_
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    split_ifs with hdup
    · have hnod : (p.parts.filter fun a ↦ ¬ (s / 2) ∣ a).Nodup :=
        Multiset.nodup_iff_count_le_one.mpr fun a ↦ by
          rw [Multiset.count_filter]; split_ifs with ha2; · omega
          exact if ha1 : a ∈ p.parts then (isSDuplicate_iff_count_le_one s).mp hdup a ha1 ha2
            else by simp [ha1]
      rw [prod_congr rfl (fun a ha ↦ show w a (p.parts.count a) =
          z ^ p.parts.count a * (if ¬ (s / 2) ∣ a then b else 1) from by
        by_cases hd : (s / 2) ∣ a; · simp [w, hd]
        · have := (isSDuplicate_iff_count_le_one s).mp hdup a (Multiset.mem_toFinset.mp ha) hd
          have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
          simp [w, hd, show p.parts.count a = 1 by omega]), prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq, prod_ite, prod_const_one,
        mul_one, prod_const, ← Multiset.toFinset_card_of_nodup hnod]; congr 3; ext a; simp
    · rw [isSDuplicate_iff_count_le_one] at hdup; push Not at hdup
      obtain ⟨a, hap, hnd, _⟩ := hdup
      exact (Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hap)
        (by dsimp [w]; simp [hnd, show p.parts.count a ≠ 1 by omega])).symm
private theorem hasProd_genFun_sDup {A : Type*} [CommRing A] [TopologicalSpace A]
    [DiscreteTopology A] (z b : A) (m : ℕ) :
    HasProd (fun i : ℕ ↦ if m ∣ (i + 1) then inverse (1 - C z * X ^ (i + 1))
      else 1 + C (z * b) * X ^ (i + 1))
      (Nat.Partition.genFun (fun a c ↦ if m ∣ a then z ^ c else if c = 1 then z * b else 0)) := by
  let w : ℕ → ℕ → A := fun a c ↦ if m ∣ a then z ^ c else if c = 1 then z * b else 0
  refine (Nat.Partition.hasProd_genFun w).congr_fun fun i ↦ ?_; by_cases hi : m ∣ (i + 1)
  · have hy0 : (C z * X ^ (i + 1) : A⟦X⟧).constantCoeff = 0 := by simp
    rw [ite_tt hi, show 1 + ∑' j : ℕ, w (i + 1) (j + 1) • (X : A⟦X⟧) ^ ((i + 1) * (j + 1)) =
        ∑' k : ℕ, (C z * X ^ (i + 1)) ^ k by
      rw [(PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy0).tsum_eq_zero_add,
        pow_zero]; exact congrArg (1 + ·) (tsum_congr fun j ↦ by
        dsimp [w]; rw [ite_tt hi, PowerSeries.smul_eq_C_mul, map_pow, mul_pow, ← pow_mul])]
    exact inv_eq_of_mul
      (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy0)
  · rw [ite_ff hi, tsum_eq_single 0 fun j hj ↦ by simp [w, hi, hj]]
    simp [w, hi, PowerSeries.smul_eq_C_mul]
private theorem sDup_mul_mk_eq (R : Type*) [CommRing R] {s : ℕ} (hs : 2 ≤ s) :
    sDuplicateTrivariateSeries R s *
        ((PowerSeries.mk fun d ↦ (∏ n ∈ Finset.range (d + 1), (1 + C (MvPolynomial.X 0 *
            MvPolynomial.X 1 : MP2 R) * X ^ ((s / 2) * (n + 1)))).coeff d) *
          (PowerSeries.mk fun d ↦ (∏ n ∈ Finset.range (d + 1),
            (1 - C (MvPolynomial.X 0 : MP2 R) * X ^ ((s / 2) * (n + 1)))).coeff d)) =
      PowerSeries.mk fun d ↦ (∏ n ∈ Finset.range (d + 1),
        (1 + C (MvPolynomial.X 0 * MvPolynomial.X 1 : MP2 R) * X ^ (n + 1))).coeff d := by
  let _ : TopologicalSpace (MP2 R) := ⊥; have _ : DiscreteTopology (MP2 R) := ⟨rfl⟩
  let z : MP2 R := MvPolynomial.X 0; let b : MP2 R := MvPolynomial.X 1
  have hm : 1 ≤ s / 2 := by omega
  have hp1 := hasProd_add_arith (z * b) hm (r := s / 2)
  have hp2 := hasProd_add_arith (-z) hm (r := s / 2)
  have hpn := hasProd_add_arith (z * b) (p := 1) (r := 1) le_rfl
  simp only [← mul_add_one, map_neg, neg_mul, ← sub_eq_add_neg, one_mul] at hp1 hp2 hpn
  rw [sDuplicateTrivariateSeries_eq_genFun, ← mul_assoc]
  refine (((hasProd_genFun_sDup z b (s / 2)).mul (hasProd_filter (by omega) (g := fun k ↦
    (1 + C (z * b) * X ^ k : (MP2 R)⟦X⟧)) hp1)).mul (hasProd_filter (by omega) (g := fun k ↦
      (1 - C z * X ^ k : (MP2 R)⟦X⟧)) hp2)).congr_fun (fun i ↦ ?_) |>.unique hpn
  by_cases hi : s / 2 ∣ (i + 1)
  · simp only [hi, ↓reduceIte]; rw [mul_assoc, mul_left_comm (inverse _),
      Ring.inverse_mul_cancel _ (isUnit_sub_X_pow (C z : (MP2 R)⟦X⟧) i.succ_ne_zero), mul_one]
  · simp [hi]

/-- **Infinite-product `HasProd` formula for `sDuplicateTrivariateSeries R s`**
(`paper.tex:1023`): for `2 ≤ s`, `sDuplicateTrivariateSeries R s` is the `HasProd` limit of
`\prod_{n \ge 1} (1 + z b q^n) / ((1 + z b q^{s n / 2}) (1 - z q^{s n / 2}))`. -/
theorem hasProd_sDuplicateTrivariateSeries (R : Type*) [CommRing R]
    [TopologicalSpace (MvPolynomial (Fin 2) R)] {s : ℕ} (hs : 2 ≤ s) : HasProd (fun n : ℕ ↦
        (1 + PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) *
            X ^ (n + 1)) *
          Ring.inverse ((1 + PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 :
              MvPolynomial (Fin 2) R) * X ^ ((s / 2) * (n + 1))) *
            (1 - PowerSeries.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) *
              X ^ ((s / 2) * (n + 1))))) (sDuplicateTrivariateSeries R s) := by
  let z : MP2 R := MvPolynomial.X 0; let b : MP2 R := MvPolynomial.X 1; let m := s / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  let num : ℕ → (MP2 R)⟦X⟧ := fun n ↦ 1 + C (z * b) * X ^ (n + 1)
  let d1 : ℕ → (MP2 R)⟦X⟧ := fun n ↦ 1 + C (z * b) * X ^ (m * (n + 1))
  let d2 : ℕ → (MP2 R)⟦X⟧ := fun n ↦ 1 - C z * X ^ (m * (n + 1))
  let P1 := PowerSeries.mk fun r ↦ (∏ n ∈ Finset.range (r + 1), d1 n).coeff r
  let P2 := PowerSeries.mk fun r ↦ (∏ n ∈ Finset.range (r + 1), d2 n).coeff r
  have hu : IsUnit (P1 * P2) := (isUnit_iff_constantCoeff.mpr (by simp [P1, d1,
    Nat.ne_of_gt hm])).mul (isUnit_iff_constantCoeff.mpr (by simp [P2, d2, Nat.ne_of_gt hm]))
  refine (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ Filter.atTop _).mpr fun d ↦
    tendsto_nhds_of_eventually_eq
      (Filter.eventually_atTop.mpr ⟨Finset.range (d + 1), fun t ht ↦ ?_⟩)
  set Q1 := ∏ n ∈ t, d1 n; set Q2 := ∏ n ∈ t, d2 n
  set T := ∏ n ∈ t, num n * inverse (d1 n * d2 n)
  have hterm : T * (Q1 * Q2) = ∏ n ∈ t, num n := by
    dsimp [T, Q1, Q2]; rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun n _ ↦ by
      rw [mul_assoc, Ring.inverse_mul_cancel _ ((isUnit_iff_constantCoeff.mpr (by
        simp [d1, Nat.ne_of_gt hm])).mul (isUnit_sub_X_pow (C z)
        (Nat.mul_ne_zero (Nat.ne_of_gt hm) n.succ_ne_zero))), mul_one]
  have hd_prod : X ^ (d + 1) ∣ P1 * P2 - Q1 * Q2 :=
    (show P1 * P2 - Q1 * Q2 = P1 * (P2 - Q2) + (P1 - Q1) * Q2 by ring) ▸ dvd_add
      (dvd_mul_of_dvd_right (dvd_sub_comm.mp (dvd_prod_sub_mk d2
        (fun _ _ _ ↦ dvd_sub_sub z (by nlinarith)) ht)) _)
      (dvd_mul_of_dvd_left (dvd_sub_comm.mp (dvd_prod_sub_mk d1
        (fun _ _ _ ↦ dvd_add_sub (z * b) (by nlinarith)) ht)) _)
  have hd_sub := dvd_mul_of_dvd_left (show X ^ (d + 1) ∣
      (T - sDuplicateTrivariateSeries R s) * (P1 * P2) by
    rw [show (T - sDuplicateTrivariateSeries R s) * (P1 * P2) = T * (P1 * P2 - Q1 * Q2) +
      ((∏ n ∈ t, num n) - PowerSeries.mk fun r ↦ (∏ n ∈ Finset.range (r + 1), num n).coeff r)
      by rw [← hterm, ← sDup_mul_mk_eq R hs]; ring]
    exact dvd_add (dvd_mul_of_dvd_right hd_prod _)
      (dvd_prod_sub_mk num (fun _ _ _ ↦ dvd_add_sub (z * b) (by omega)) ht)) (inverse (P1 * P2))
  rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one] at hd_sub
  exact dvd_sub_coeff_eq hd_sub (Nat.lt_succ_self d)

/-- **Denominator-free infinite product identity (`paper.tex:1023`)**: over a Hausdorff ring
`MvPolynomial (Fin 2) R`, for `2 ≤ s`,
`sDuplicateTrivariateSeries R s * (-z b q^{s/2}; q^{s/2})_\infty (z q^{s/2}; q^{s/2})_\infty =
(-z b q; q)_\infty`. -/
theorem sDuplicateTrivariateSeries_mul_denom (R : Type*) [CommRing R]
    [TopologicalSpace (MvPolynomial (Fin 2) R)] [T2Space (MvPolynomial (Fin 2) R)]
    {s : ℕ} (hs : 2 ≤ s) : sDuplicateTrivariateSeries R s *
        ((∏' n : ℕ, (1 + PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) R) * X ^ ((s / 2) * (n + 1)))) *
          (∏' n : ℕ, (1 - PowerSeries.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) *
            X ^ ((s / 2) * (n + 1))))) =
      ∏' n : ℕ, (1 + PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) R) * X ^ (n + 1)) := by
  have hm : 1 ≤ s / 2 := by omega
  have h1 := tprod_add_arith (MvPolynomial.X 0 * MvPolynomial.X 1 : MP2 R) hm (r := s / 2)
  have h2 := tprod_sub_arith (MvPolynomial.X 0 : MP2 R) hm (r := s / 2)
  have hnum := tprod_add_arith (MvPolynomial.X 0 * MvPolynomial.X 1 : MP2 R) (p := 1) (r := 1)
    le_rfl
  simp_rw [← mul_add_one] at h1 h2; simp only [one_mul] at hnum; rw [h1, h2, hnum]
  exact sDup_mul_mk_eq R hs

/-- **Trivariate `tprod` formula (`paper.tex:1023`)**: over a Hausdorff ring
`MvPolynomial (Fin 2) R`, for `2 ≤ s`,
`sDuplicateTrivariateSeries R s = (-z b q; q)_\infty * ((-z b q^{s/2}; q^{s/2})_\infty
(z q^{s/2}; q^{s/2})_\infty)^{-1}`. -/
theorem sDuplicateTrivariateSeries_eq_tprod (R : Type*) [CommRing R]
    [TopologicalSpace (MvPolynomial (Fin 2) R)] [T2Space (MvPolynomial (Fin 2) R)]
    {s : ℕ} (hs : 2 ≤ s) : sDuplicateTrivariateSeries R s =
      (∏' n : ℕ, (1 + PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) R) * X ^ (n + 1))) *
        Ring.inverse ((∏' n : ℕ, (1 + PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) R) * X ^ ((s / 2) * (n + 1)))) *
          (∏' n : ℕ, (1 - PowerSeries.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) *
            X ^ ((s / 2) * (n + 1))))) := by
  have hm : 1 ≤ s / 2 := by omega
  refine eq_mul_inv (sDuplicateTrivariateSeries_mul_denom R hs) (IsUnit.mul
    (by simpa only [mul_add_one] using
      (isUnit_tprod_add (MvPolynomial.X 0 * MvPolynomial.X 1 : MP2 R) hm hm))
    (by simpa only [mul_add_one] using (isUnit_tprod_sub (MvPolynomial.X 0 : MP2 R) hm hm)))

end TrivariateSeries

/-! ### Alladi's Identity (`\label{eqAlladi}`) and the `s = 4` Case -/

section AlladiIdentity

/-- The `k`-th summand in Alladi's polynomial-numerator identity (`\label{eqAlladi}`,
`paper.tex:255, 259`): `1` at `k = 0` and
`X^{2k^2 - 1} (-b X; X^2)_{k-1} (\prod_{j=0}^{k-2} (c + b X^{2j+1})) (b + c X)
(1 + b X^{4k - 1}) / ((c X^2; X^2)_k (X^2; X^2)_k)` for `k ≥ 1`. -/
@[expose] noncomputable def alladiTerm {R : Type*} [CommRing R] (b c : R) (k : ℕ) : R⟦X⟧ :=
  if k = 0 then 1
  else X ^ (2 * k ^ 2 - 1) * QAnalogue.qPochhammer (-PowerSeries.C b * X) (X ^ 2) (k - 1) *
      (∏ j ∈ Finset.range (k - 1), (PowerSeries.C c + PowerSeries.C b * X ^ (2 * j + 1))) *
      (PowerSeries.C b + PowerSeries.C c * X) * (1 + PowerSeries.C b * X ^ (4 * k - 1)) *
      Ring.inverse (QAnalogue.qPochhammer (PowerSeries.C c * X ^ 2) (X ^ 2) k *
        QAnalogue.qPochhammer (X ^ 2) (X ^ 2) k)

theorem alladiTerm_def {R : Type*} [CommRing R] (b c : R) (k : ℕ) :
    alladiTerm b c k = if k = 0 then 1
      else X ^ (2 * k ^ 2 - 1) * QAnalogue.qPochhammer (-PowerSeries.C b * X) (X ^ 2) (k - 1) *
          (∏ j ∈ Finset.range (k - 1), (PowerSeries.C c + PowerSeries.C b * X ^ (2 * j + 1))) *
          (PowerSeries.C b + PowerSeries.C c * X) * (1 + PowerSeries.C b * X ^ (4 * k - 1)) *
          Ring.inverse (QAnalogue.qPochhammer (PowerSeries.C c * X ^ 2) (X ^ 2) k *
            QAnalogue.qPochhammer (X ^ 2) (X ^ 2) k) := rfl

@[simp]
theorem alladiTerm_zero {R : Type*} [CommRing R] (b c : R) : alladiTerm b c 0 = 1 := rfl

private noncomputable def alSer {R : Type*} [CommRing R] (b c : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  if k = 0 then 1 else X ^ (2 * k ^ 2 - 1) * qPochhammer (-b * X) (X ^ 2) (k - 1) *
    (∏ j ∈ Finset.range (k - 1), (c + b * X ^ (2 * j + 1))) * (b + c * X) *
    (1 + b * X ^ (4 * k - 1)) *
    inverse (qPochhammer (c * X ^ 2) (X ^ 2) k * qPochhammer (X ^ 2) (X ^ 2) k)
private noncomputable def alA {R : Type*} [CommRing R] (b c : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  X ^ (2 * k ^ 2 - 1) * qPochhammer (-b * X) (X ^ 2) (k - 1) *
    (∏ j ∈ Finset.range (k - 1), (c + b * X ^ (2 * j + 1))) * (b + c * X) *
    inverse (qPochhammer (c * X ^ 4) (X ^ 2) (k - 1) * qPochhammer (X ^ 2) (X ^ 2) (k - 1))
private noncomputable def alB {R : Type*} [CommRing R] (b c : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  X ^ (2 * k ^ 2 + 2 * k - 1) * qPochhammer (-b * X) (X ^ 2) k *
    (∏ j ∈ Finset.range (k - 1), (c + b * X ^ (2 * j + 1))) * (b + c * X) *
    inverse (qPochhammer (c * X ^ 4) (X ^ 2) (k - 1) * qPochhammer (X ^ 2) (X ^ 2) k)
private theorem al_split {R : Type*} [CommRing R] (b c : R⟦X⟧) {k : ℕ} (hk : 1 ≤ k) :
    (1 - c * X ^ 2) * alSer b c k = alA b c k + alB b c k := by
  rcases k with _ | m; · omega
  have hu_c4 := isUnit_qPoch (a := c * X ^ 4) (q := X ^ 2) (by simp) m
  have hu_x2 := isUnit_qPoch (a := (X ^ 2 : R⟦X⟧)) (q := X ^ 2) (by simp)
  have huD := (isUnit_qPoch (a := c * X ^ 2) (q := X ^ 2) (by simp) (m + 1)).mul (hu_x2 (m + 1))
  have hc_eq : qPochhammer (c * X ^ 2) (X ^ 2) (m + 1) =
      (1 - c * X ^ 2) * qPochhammer (c * X ^ 4) (X ^ 2) m := by
    rw [qPochhammer_succ_left, show c * X ^ 2 * X ^ 2 = c * X ^ 4 by ring]
  rw [alSer, alA, alB, ite_ff m.succ_ne_zero, Nat.add_sub_cancel]; refine huD.mul_left_cancel ?_
  set D := qPochhammer (c * X ^ 2) (X ^ 2) (m + 1) * qPochhammer (X ^ 2) (X ^ 2) (m + 1)
  rw [mul_add D, mul_inv_cancel_eq (hu_c4.mul (hu_x2 m)) (show D = (1 - c * X ^ 2) *
      (1 - X ^ (2 * m + 2)) * (qPochhammer (c * X ^ 4) (X ^ 2) m * qPochhammer (X ^ 2) (X ^ 2) m)
      by dsimp [D]; rw [hc_eq, qPochhammer_succ_right (X ^ 2 : R⟦X⟧), ← pow_mul, ← pow_add,
        show 2 + 2 * m = 2 * m + 2 by omega]; ring),
    mul_inv_cancel_eq (hu_c4.mul (hu_x2 (m + 1))) (show D = (1 - c * X ^ 2) *
      (qPochhammer (c * X ^ 4) (X ^ 2) m * qPochhammer (X ^ 2) (X ^ 2) (m + 1)) by
        dsimp [D]; rw [hc_eq]; ring),
    mul_left_comm D (1 - c * X ^ 2), mul_inv_cancel_eq huD (one_mul D).symm, one_mul,
    show 1 + b * X ^ (4 * (m + 1) - 1) = (1 - X ^ (2 * m + 2)) +
      X ^ (2 * m + 2) * (1 + b * X ^ (2 * m + 1)) by
      rw [show 4 * (m + 1) - 1 = (2 * m + 2) + (2 * m + 1) by omega, pow_add]; ring,
    ← show (X : R⟦X⟧) ^ (2 * (m + 1) ^ 2 - 1) * X ^ (2 * m + 2) =
      X ^ (2 * (m + 1) ^ 2 + 2 * (m + 1) - 1) by
      have := Nat.one_le_pow 2 (m + 1) (by omega); rw [← pow_add]; congr 1; omega,
    ← show qPochhammer (-b * X) (X ^ 2) m * (1 + b * X ^ (2 * m + 1)) =
      qPochhammer (-b * X) (X ^ 2) (m + 1) by
        rw [qPochhammer_succ_right]; congr 1
        rw [← pow_mul, show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_one]; ring]; ring
private theorem al_shift {R : Type*} [CommRing R] (b c : R⟦X⟧) {k : ℕ} (hk : 1 ≤ k) :
    (1 + b * X) * alSer (b * X ^ 2) (c * X ^ 2) k = alB b c k + alA b c (k + 1) := by
  rcases k with _ | m; · omega
  have hu_c4 := isUnit_qPoch (a := c * X ^ 4) (q := X ^ 2) (by simp)
  have hu_x2s := isUnit_qPoch (a := (X ^ 2 : R⟦X⟧)) (q := X ^ 2) (by simp) (m + 1)
  have hprod_sh : ∏ j ∈ Finset.range m, (c * X ^ 2 + (b * X ^ 2) * X ^ (2 * j + 1)) =
      X ^ (2 * m) * ∏ j ∈ Finset.range m, (c + b * X ^ (2 * j + 1)) := by
    simp_rw [show ∀ j, c * X ^ 2 + b * X ^ 2 * X ^ (2 * j + 1) = X ^ 2 * (c + b * X ^ (2 * j + 1))
      by intro j; ring]; rw [prod_mul_distrib, prod_const, Finset.card_range, ← pow_mul]
  have hexp1 : (X : R⟦X⟧) ^ (2 * (m + 1) ^ 2 - 1) * X ^ (2 * m) * X ^ 2 =
      X ^ (2 * (m + 1) ^ 2 + 2 * (m + 1) - 1) := by
    have := Nat.one_le_pow 2 (m + 1) (by omega); rw [← pow_add, ← pow_add]; congr 1; omega
  have hexp2 : (X : R⟦X⟧) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1) - 1) * X ^ (2 * m + 4) =
      X ^ (2 * (m + 2) ^ 2 - 1) := by
    rw [← pow_add]; congr 1; zify [show 1 ≤ 2 * (m + 1) ^ 2 + 2 * (m + 1) by nlinarith,
      show 1 ≤ 2 * (m + 2) ^ 2 by nlinarith]; ring
  rw [alSer, alB, alA, ite_ff m.succ_ne_zero, show m + 1 - 1 = m by omega,
    show m + 1 + 1 - 1 = m + 1 by omega, show c * X ^ 2 * X ^ 2 = c * X ^ 4 by ring]
  refine ((hu_c4 (m + 1)).mul hu_x2s).mul_left_cancel ?_
  set DA := qPochhammer (c * X ^ 4) (X ^ 2) (m + 1) * qPochhammer (X ^ 2) (X ^ 2) (m + 1)
  have hnum_eq : (1 + b * X) * (X ^ (2 * (m + 1) ^ 2 - 1) * qPochhammer (-(b * X ^ 2) * X)
      (X ^ 2) m * (∏ j ∈ Finset.range m, (c * X ^ 2 + b * X ^ 2 * X ^ (2 * j + 1))) *
      (b * X ^ 2 + c * X ^ 2 * X)) = X ^ (2 * (m + 1) ^ 2 + 2 * (m + 1) - 1) *
      qPochhammer (-b * X) (X ^ 2) (m + 1) * (∏ j ∈ Finset.range m, (c + b * X ^ (2 * j + 1))) *
      (b + c * X) := by
    have hp := qPochhammer_succ_left (-b * X) (X ^ 2) m
    rw [show (1 : R⟦X⟧) - (-b * X) = 1 + b * X by ring,
      show (-b * X) * X ^ 2 = -(b * X ^ 2) * X by ring] at hp
    rw [hprod_sh, show b * X ^ 2 + c * X ^ 2 * X = X ^ 2 * (b + c * X) by ring, ← hexp1, hp]
    ring
  rw [mul_add DA, mul_inv_cancel_eq ((hu_c4 m).mul hu_x2s) (show DA = (1 - c * X ^ (2 * m + 4)) *
      (qPochhammer (c * X ^ 4) (X ^ 2) m * qPochhammer (X ^ 2) (X ^ 2) (m + 1)) by
      dsimp [DA]; rw [qPochhammer_succ_right (c * X ^ 4), ← pow_mul, mul_assoc c, ← pow_add,
        show 4 + 2 * m = 2 * m + 4 by omega]; ring),
    mul_inv_cancel_eq ((hu_c4 (m + 1)).mul hu_x2s) (one_mul DA).symm, one_mul, prod_range_succ,
    ← hexp2, mul_left_comm DA (1 + b * X), mul_inv_cancel_eq ((hu_c4 (m + 1)).mul hu_x2s)
      (one_mul DA).symm, one_mul, ← mul_assoc (1 + b * X), hnum_eq,
    show 1 + (b * X ^ 2) * X ^ (4 * (m + 1) - 1) = (1 - c * X ^ (2 * m + 4)) +
      X ^ (2 * m + 4) * (c + b * X ^ (2 * m + 1)) by
      rw [mul_assoc, ← pow_add, show 2 + (4 * (m + 1) - 1) = (2 * m + 4) + (2 * m + 1) by omega,
        pow_add]; ring]; ring
private theorem al_step {R : Type*} [CommRing R] (b c : R⟦X⟧) {M : ℕ} (hM : 1 ≤ M) :
    (1 - c * X ^ 2) * (∑ k ∈ Finset.range (M + 1), alSer b c k) =
      (1 + b * X) * (∑ k ∈ Finset.range M, alSer (b * X ^ 2) (c * X ^ 2) k) + alB b c M := by
  induction M, hM using Nat.le_induction with
  | base => rw [sum_range_succ, sum_range_one, sum_range_one,
      show alSer b c 0 = 1 by simp [alSer], show alSer (b * X ^ 2) (c * X ^ 2) 0 = 1 by simp
        [alSer], mul_add, mul_one, mul_one, al_split b c le_rfl,
      show alA b c 1 = b * X + c * X ^ 2 by simp [alA, qPochhammer_zero]; ring]; ring
  | succ m hm ih => rw [sum_range_succ, mul_add, ih, sum_range_succ, mul_add,
      al_split b c (by omega), al_shift b c hm]; ring
private theorem dvd_al_partial_sub {R : Type*} [CommRing R] (N j : ℕ) (b c : R⟦X⟧) :
    X ^ (2 * N + 1 + 2 * j) ∣
      (∏ n ∈ Finset.range N, (1 - (c * X ^ (2 * j)) * X ^ (2 * n + 2))) *
          (∑ k ∈ Finset.range (N + 1), alSer (b * X ^ (2 * j)) (c * X ^ (2 * j)) k) -
        ∏ n ∈ Finset.range N, (1 + (b * X ^ (2 * j)) * X ^ (2 * n + 1)) := by
  induction N generalizing j with | zero => simp [alSer] | succ m ih =>
    have hsh : ∀ u : R⟦X⟧, u * X ^ (2 * j) * X ^ 2 = u * X ^ (2 * (j + 1)) := fun u ↦ by
      rw [mul_assoc, ← pow_add, show 2 * j + 2 = 2 * (j + 1) by omega]
    set Pd := ∏ n ∈ Finset.range m, (1 - (c * X ^ (2 * (j + 1))) * X ^ (2 * n + 2))
    set Pn := ∏ n ∈ Finset.range m, (1 + (b * X ^ (2 * (j + 1))) * X ^ (2 * n + 1))
    set S' := ∑ k ∈ Finset.range (m + 1), alSer (b * X ^ (2 * (j + 1))) (c * X ^ (2 * (j + 1))) k
    have hPden : ∏ n ∈ Finset.range (m + 1), (1 - (c * X ^ (2 * j)) * X ^ (2 * n + 2)) =
        (1 - (c * X ^ (2 * j)) * X ^ 2) * Pd := by
      rw [prod_range_succ', mul_comm, mul_zero, zero_add]; exact congrArg _ (prod_congr rfl fun n
        _ ↦ by rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by omega, pow_add, ← mul_assoc, hsh c])
    have hPnum : ∏ n ∈ Finset.range (m + 1), (1 + (b * X ^ (2 * j)) * X ^ (2 * n + 1)) =
        (1 + (b * X ^ (2 * j)) * X) * Pn := by
      rw [prod_range_succ', mul_comm, mul_zero, zero_add, pow_one]
      exact congrArg _ (prod_congr rfl fun n _ ↦ by
        rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add, ← mul_assoc, hsh b])
    rw [hPden, hPnum, mul_assoc (1 - (c * X ^ (2 * j)) * X ^ 2),
      mul_left_comm (1 - (c * X ^ (2 * j)) * X ^ 2), al_step (b * X ^ (2 * j)) (c * X ^ (2 * j))
        (by omega), hsh b, hsh c,
      show Pd * ((1 + b * X ^ (2 * j) * X) * S' + alB (b * X ^ (2 * j)) (c * X ^ (2 * j))
          (m + 1)) - (1 + b * X ^ (2 * j) * X) * Pn = (1 + b * X ^ (2 * j) * X) *
        (Pd * S' - Pn) + Pd * alB (b * X ^ (2 * j)) (c * X ^ (2 * j)) (m + 1) by ring]
    have hprod_dvd : X ^ (2 * j * m) ∣
        ∏ r ∈ Finset.range m, (c * X ^ (2 * j) + b * X ^ (2 * j) * X ^ (2 * r + 1)) :=
      (by rw [prod_const, Finset.card_range, ← pow_mul] :
        (X : R⟦X⟧) ^ (2 * j * m) = ∏ _r ∈ Finset.range m, X ^ (2 * j)) ▸
        Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ ⟨c + b * X ^ (2 * r + 1), by ring⟩
    have hih : X ^ (2 * (m + 1) + 1 + 2 * j) ∣ Pd * S' - Pn := by
      simpa only [show 2 * m + 1 + 2 * (j + 1) = 2 * (m + 1) + 1 + 2 * j by omega]
        using (ih (j + 1))
    have hm2 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) _
    refine dvd_add (dvd_mul_of_dvd_right hih _) ?_; rw [alB, Nat.add_sub_cancel]
    refine dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega : 2 * (m + 1) + 1 + 2 * j ≤
      (2 * (m + 1) ^ 2 + 2 * (m + 1) - 1) + 2 * j * m + 2 * j)) ?_) _
    rw [pow_add, pow_add]; exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _)
      hprod_dvd) ⟨b + c * X, by ring⟩) _
private theorem dvd_alTerm {R : Type*} [CommRing R] (b c : R) (k : ℕ) :
    X ^ k ∣ alladiTerm b c k := by
  rcases k with _ | m; · simp
  have : 2 * (m + 1) ^ 2 ≥ m + 2 := by nlinarith
  rw [alladiTerm_def, ite_ff (by omega), Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by omega)) _) _) _) _) _

/-- **Denominator-free form of Alladi's identity (`\label{eqAlladi}`, `paper.tex:255, 259`)**:
over any Hausdorff topological commutative ring `R`,
`(\prod_{n \ge 1} (1 - c q^{2n})) \sum_{k \ge 0} \mathrm{alladiTerm}(b, c, k) =
\prod_{n \ge 0} (1 + b q^{2n+1})`. -/
theorem eqAlladi_mul {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (b c : R) :
    (∏' n : ℕ, (1 - PowerSeries.C c * X ^ (2 * n + 2) : R⟦X⟧)) * (∑' k : ℕ, alladiTerm b c k) =
      ∏' n : ℕ, (1 + PowerSeries.C b * X ^ (2 * n + 1) : R⟦X⟧) := by
  rw [tprod_sub_arith c (p := 2) (r := 2) (by decide), tprod_add_arith b (p := 2) (r := 1)
    (by decide), (hasSum_dvd (dvd_alTerm b c)).tsum_eq, PowerSeries.ext_iff]; intro d
  rw [coeff_mk, coeff_mul_congr (f' := ∏ n ∈ Finset.range (d + 1),
      (1 - C c * X ^ (2 * n + 2) : R⟦X⟧)) (g' := ∑ k ∈ Finset.range (d + 2), alSer (C b) (C c) k)
    (fun i hi ↦ coeff_mk_prod _ (fun _ _ _ ↦ dvd_sub_sub c (by omega)) hi) fun j hj ↦ by
      simp_rw [show ∀ k, alSer (C b) (C c) k = alladiTerm b c k from fun k ↦ by
        by_cases hk : k = 0 <;> simp [alSer, alladiTerm_def, hk]]
      rw [coeff_mk, ← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ d + 2), map_add,
        show (∑ k ∈ Finset.Ico (j + 1) (d + 2), alladiTerm b c k).coeff j = 0 by
          rw [map_sum]; exact Finset.sum_eq_zero fun k hk ↦ dvd_coeff_zero (dvd_alTerm b c k)
            (by simp only [mem_Ico] at hk; omega), add_zero]]
  exact dvd_sub_coeff_eq (by simpa using dvd_al_partial_sub (R := R) (d + 1) 0 (C b) (C c))
    (k := d) (by omega)

/-- **Alladi's `q`-series identity (`\label{eqAlladi}`, `paper.tex:255, 259`)**:
over any Hausdorff topological commutative ring `R`,
`\sum_{k \ge 0} \mathrm{alladiTerm}(b, c, k) =
(\prod_{n \ge 0} (1 + b q^{2n+1})) (\prod_{n \ge 1} (1 - c q^{2n}))^{-1}`. -/
theorem eqAlladi {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (b c : R) :
    (∑' k : ℕ, alladiTerm b c k) = (∏' n : ℕ, (1 + PowerSeries.C b * X ^ (2 * n + 1) : R⟦X⟧)) *
        Ring.inverse (∏' n : ℕ, (1 - PowerSeries.C c * X ^ (2 * n + 2) : R⟦X⟧)) :=
  eq_mul_inv (by rw [mul_comm]; exact eqAlladi_mul b c)
    (isUnit_tprod_sub c (p := 2) (r := 2) (by decide) (by decide))

/-- **The `s = 4` trivariate generating series equals Alladi's series**:
`sDuplicateTrivariateSeries R 4 = \sum_{k \ge 0} \mathrm{alladiTerm}(z b, z, k)`. -/
theorem sDuplicateTrivariateSeries_four_eq_alladi (R : Type*) [CommRing R]
    [TopologicalSpace (MvPolynomial (Fin 2) R)] [T2Space (MvPolynomial (Fin 2) R)] :
    sDuplicateTrivariateSeries R 4 = ∑' k : ℕ, alladiTerm
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) (MvPolynomial.X 0) k := by
  let z : MP2 R := MvPolynomial.X 0; let b : MP2 R := MvPolynomial.X 1
  have htwo : ∀ M, (∏ n ∈ Finset.range (2 * M), (1 + C (z * b) * X ^ (n + 1) : (MP2 R)⟦X⟧)) =
      (∏ n ∈ Finset.range M, (1 + C (z * b) * X ^ (2 * n + 1))) *
        ∏ n ∈ Finset.range M, (1 + C (z * b) * X ^ (2 * (n + 1))) := fun M ↦ by
    induction M with | zero => simp | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, prod_range_succ, prod_range_succ, ih,
        prod_range_succ, prod_range_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]; ring
  have hsplit : (∏' n : ℕ, (1 + C (z * b) * X ^ (n + 1) : (MP2 R)⟦X⟧)) =
      (∏' n : ℕ, (1 + C (z * b) * X ^ (2 * n + 1))) *
        ∏' n : ℕ, (1 + C (z * b) * X ^ (2 * (n + 1))) := by
    have h1 := tprod_add_arith (z * b) (p := 1) (r := 1) le_rfl
    have h2 := tprod_add_arith (z * b) (p := 2) (r := 1) (by decide)
    have h3 := tprod_add_arith (z * b) (p := 2) (r := 2) (by decide)
    simp only [one_mul] at h1; simp only [show ∀ n, 2 * n + 2 = 2 * (n + 1) by intro; ring] at h3
    rw [h1, h2, h3, PowerSeries.ext_iff]; intro d
    rw [coeff_mk, coeff_mul_congr (fun i hi ↦ coeff_mk_prod _ (fun _ _ _ ↦ dvd_add_sub (z * b)
        (by omega)) hi) (fun j hj ↦ coeff_mk_prod _ (fun _ _ _ ↦ dvd_add_sub (z * b) (by omega))
        hj), ← htwo]
    exact (coeff_prod_eq _ (fun _ _ _ ↦ dvd_add_sub (z * b) (by omega))
      (by omega : d + 1 ≤ 2 * (d + 1))).symm
  refine ((isUnit_tprod_add (z * b) (p := 2) (r := 2) (by decide) (by decide)).mul
    (isUnit_tprod_sub z (p := 2) (r := 2) (by decide) (by decide))).mul_right_cancel ?_
  have hmul_sd := sDuplicateTrivariateSeries_mul_denom R (by decide : 2 ≤ 4)
  have hal_eq := eqAlladi_mul (R := MP2 R) (z * b) z
  simp only [show 4 / 2 = 2 by decide, show ∀ n, 2 * n + 2 = 2 * (n + 1) by intro; ring]
    at hmul_sd hal_eq ⊢; rw [hmul_sd, hsplit, ← hal_eq]; ring

end AlladiIdentity

/-! ### Theorem 10 (`\label{podgen}`): `s = 4` Verification & Disproof for Even `s ≥ 6` -/

section Theorem10Podgen

/-- The `A_k(q)` prefactor in Theorem 10 (`\label{podgen}`, `paper.tex:1035`). -/
@[expose] noncomputable def podgenAk (R : Type*) [CommRing R] (s k : ℕ) :
    (MvPolynomial (Fin 2) R)⟦X⟧ :=
  let z : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let b : MvPolynomial (Fin 2) R := MvPolynomial.X 1; (∏ j ∈ Finset.range (s / 2 - 1),
      QAnalogue.qPochhammer (-PowerSeries.C (z * b) * X ^ (j + 1)) (X ^ (s / 2)) (k - 1)) *
    (∏ j ∈ Finset.range (s / 2 - 1),
      QAnalogue.qPochhammer (-PowerSeries.C b * X ^ (j + 1)) (X ^ (s / 2)) (k - 1)) *
    Ring.inverse (QAnalogue.qPochhammer (PowerSeries.C z * X ^ (s / 2)) (X ^ (s / 2)) k *
      QAnalogue.qPochhammer (X ^ (s / 2)) (X ^ (s / 2)) k)

theorem podgenAk_def (R : Type*) [CommRing R] (s k : ℕ) : podgenAk R s k =
      (∏ j ∈ Finset.range (s / 2 - 1),
        QAnalogue.qPochhammer (-PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) R) * X ^ (j + 1)) (X ^ (s / 2)) (k - 1)) *
      (∏ j ∈ Finset.range (s / 2 - 1),
        QAnalogue.qPochhammer (-PowerSeries.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) *
          X ^ (j + 1)) (X ^ (s / 2)) (k - 1)) *
      Ring.inverse (QAnalogue.qPochhammer (PowerSeries.C (MvPolynomial.X 0 :
        MvPolynomial (Fin 2) R) * X ^ (s / 2)) (X ^ (s / 2)) k *
        QAnalogue.qPochhammer (X ^ (s / 2)) (X ^ (s / 2)) k) := rfl

/-- The `k`-th summand of the literal RHS of Theorem 10 (`\label{podgen}`, `paper.tex:1029-1031`):
`1` at `k = 0` and
`A_k(q) (z^k q^{s k^2/2} (-z b q^{s(k-1)/2 + 1}; q)_{s/2 - 1} (-b q^{s(k-1)/2 + 1}; q)_{s/2 - 1}
+ (1 - z q^{sk/2})(1 - q^{sk/2}) \sum_{i=1}^{s/2 - 1} b z^k q^{s k^2/2 - i})` for `k ≥ 1`. -/
@[expose] noncomputable def podgenTerm (R : Type*) [CommRing R] (s k : ℕ) :
    (MvPolynomial (Fin 2) R)⟦X⟧ :=
  let z : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let b : MvPolynomial (Fin 2) R := MvPolynomial.X 1; if k = 0 then 1 else podgenAk R s k *
      (PowerSeries.C (z ^ k) * X ^ (s * k ^ 2 / 2) *
          QAnalogue.qPochhammer (-PowerSeries.C (z * b) * X ^ (s * (k - 1) / 2 + 1))
            X (s / 2 - 1) *
          QAnalogue.qPochhammer (-PowerSeries.C b * X ^ (s * (k - 1) / 2 + 1)) X (s / 2 - 1) +
        (1 - PowerSeries.C z * X ^ (s * k / 2)) * (1 - X ^ (s * k / 2)) *
          ∑ i ∈ Finset.Icc 1 (s / 2 - 1), PowerSeries.C (b * z ^ k) * X ^ (s * k ^ 2 / 2 - i))

theorem podgenTerm_def (R : Type*) [CommRing R] (s k : ℕ) : podgenTerm R s k =
      let z : MvPolynomial (Fin 2) R := MvPolynomial.X 0
      let b : MvPolynomial (Fin 2) R := MvPolynomial.X 1; if k = 0 then 1 else podgenAk R s k *
          (PowerSeries.C (z ^ k) * X ^ (s * k ^ 2 / 2) *
              QAnalogue.qPochhammer (-PowerSeries.C (z * b) * X ^ (s * (k - 1) / 2 + 1)) X
                (s / 2 - 1) *
              QAnalogue.qPochhammer (-PowerSeries.C b * X ^ (s * (k - 1) / 2 + 1)) X (s / 2 - 1) +
            (1 - PowerSeries.C z * X ^ (s * k / 2)) * (1 - X ^ (s * k / 2)) *
              ∑ i ∈ Finset.Icc 1 (s / 2 - 1),
                PowerSeries.C (b * z ^ k) * X ^ (s * k ^ 2 / 2 - i)) := rfl

@[simp] theorem podgenTerm_zero (R : Type*) [CommRing R] (s : ℕ) : podgenTerm R s 0 = 1 := rfl

/-- The formal power series defined by summing the literal Theorem 10 RHS (`\label{podgen}`,
`paper.tex:1029-1031`). -/
@[expose] noncomputable def podgenLiteralRHS (R : Type*) [CommRing R] (s : ℕ) :
    (MvPolynomial (Fin 2) R)⟦X⟧ :=
  PowerSeries.mk fun d ↦ (∑ k ∈ Finset.range (d + 1), podgenTerm R s k).coeff d

theorem podgenLiteralRHS_def (R : Type*) [CommRing R] (s : ℕ) : podgenLiteralRHS R s =
      PowerSeries.mk fun d ↦ (∑ k ∈ Finset.range (d + 1), podgenTerm R s k).coeff d := rfl

/-- Evaluation of `podgenLiteralRHS R s` at `z = 1, b = 1` in `R⟦X⟧`. -/
@[expose] noncomputable def podgenLiteralRHSEval11 (R : Type*) [CommRing R] (s : ℕ) : R⟦X⟧ :=
  PowerSeries.map (MvPolynomial.eval fun _ ↦ (1 : R)) (podgenLiteralRHS R s)

theorem podgenLiteralRHSEval11_def (R : Type*) [CommRing R] (s : ℕ) : podgenLiteralRHSEval11 R s =
      PowerSeries.map (MvPolynomial.eval fun _ ↦ (1 : R)) (podgenLiteralRHS R s) := rfl

private theorem dvd_min_podgen (R : Type*) [CommRing R] {s : ℕ} (hs_even : Even s) (hs4 : 4 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) : X ^ ((s / 2) * k ^ 2 - (s / 2 - 1)) ∣ podgenTerm R s k := by
  obtain ⟨m, rfl⟩ := hs_even
  rw [podgenTerm_def, ite_ff (by omega), show (m + m) / 2 = m by omega,
    show (m + m) * k ^ 2 / 2 = m * k ^ 2 by rw [← two_mul, mul_assoc]; omega]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.sub_le _ _)) _) _) _)
    (dvd_mul_of_dvd_right (Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by have := (mem_Icc.mp hi).2; omega)) _) _)) _

/-- `X ^ k` divides `podgenTerm R s k` whenever `s ≥ 4` is even. -/
theorem X_pow_dvd_podgenTerm (R : Type*) [CommRing R] {s : ℕ} (hs_even : Even s) (hs4 : 4 ≤ s)
    (k : ℕ) : X ^ k ∣ podgenTerm R s k := by
  rcases k with _ | m; · simp
  have hq : 2 ≤ s / 2 := by omega
  have : m + s / 2 ≤ (s / 2) * (m + 1) ^ 2 := by rw [add_sq]; nlinarith
  exact dvd_trans (pow_dvd_pow X (by omega : m + 1 ≤ (s / 2) * (m + 1) ^ 2 - (s / 2 - 1)))
    (dvd_min_podgen R hs_even hs4 (by omega))

/-- `podgenTerm R s` is summable to `podgenLiteralRHS R s` for even `s ≥ 4`. -/
theorem hasSum_podgenTerm (R : Type*) [CommRing R] [TopologicalSpace (MvPolynomial (Fin 2) R)]
    {s : ℕ} (hs_even : Even s) (hs4 : 4 ≤ s) : HasSum (podgenTerm R s) (podgenLiteralRHS R s) :=
  hasSum_dvd (X_pow_dvd_podgenTerm R hs_even hs4)

/-- `podgenLiteralRHS R s = \sum_{k \ge 0} \mathrm{podgenTerm}(R, s, k)` in Hausdorff topology. -/
theorem podgenLiteralRHS_eq_tsum (R : Type*) [CommRing R]
    [TopologicalSpace (MvPolynomial (Fin 2) R)] [T2Space (MvPolynomial (Fin 2) R)]
    {s : ℕ} (hs_even : Even s) (hs4 : 4 ≤ s) :
    podgenLiteralRHS R s = ∑' k : ℕ, podgenTerm R s k :=
  (hasSum_podgenTerm R hs_even hs4).tsum_eq.symm

private theorem podgenTerm_four_eq_alladiTerm (R : Type*) [CommRing R] (k : ℕ) :
    podgenTerm R 4 k = alladiTerm (MvPolynomial.X 0 * MvPolynomial.X 1 : MP2 R)
      (MvPolynomial.X 0) k := by
  rcases k with _ | m; · simp
  rw [podgenTerm_def, alladiTerm_def, podgenAk_def]; dsimp only
  set z : MP2 R := MvPolynomial.X 0; set b : MP2 R := MvPolynomial.X 1
  have hprod_b : ∏ j ∈ Finset.range m, (C z + C (z * b) * X ^ (2 * j + 1)) =
      C (z ^ m) * qPochhammer (-C b * X) (X ^ 2) m := by
    rw [qPochhammer_def, map_pow, show (C z : (MP2 R)⟦X⟧) ^ m = ∏ _ ∈ Finset.range m, C z by
        simp, ← prod_mul_distrib]; exact prod_congr rfl fun j _ ↦ by
      rw [map_mul, ← pow_mul, show 2 * j + 1 = 1 + 2 * j by omega, pow_add, pow_one]; ring
  have hsplit : (C (z * b) + C z * X) * (1 + C (z * b) * X ^ (4 * (m + 1) - 1)) = C z *
      (X * (1 + C (z * b) * X ^ (2 * m + 1)) * (1 + C b * X ^ (2 * m + 1)) +
        (1 - C z * X ^ (2 * m + 2)) * (1 - X ^ (2 * m + 2)) * C b) := by
    rw [show (X : (MP2 R)⟦X⟧) ^ (4 * (m + 1) - 1) = X ^ (2 * m + 1) * (X * X ^ (2 * m + 1)) by
        rw [← pow_succ', ← pow_add]; congr 1; omega,
      show (X : (MP2 R)⟦X⟧) ^ (2 * m + 2) = X * X ^ (2 * m + 1) by rw [← pow_succ'], map_mul]
    ring
  rw [ite_ff m.succ_ne_zero, ite_ff m.succ_ne_zero, Nat.add_sub_cancel, show 4 / 2 = 2 by decide,
    show 2 - 1 = 1 by decide, prod_range_one, prod_range_one, zero_add, pow_one,
    show 4 * m / 2 + 1 = 2 * m + 1 by omega, show 4 * (m + 1) / 2 = 2 * m + 2 by omega,
    show 4 * (m + 1) ^ 2 / 2 = 2 * (m + 1) ^ 2 by omega, Finset.Icc_self, Finset.sum_singleton,
    show (X : (MP2 R)⟦X⟧) ^ (2 * (m + 1) ^ 2) = X ^ (2 * (m + 1) ^ 2 - 1) * X by
      have := Nat.one_le_pow 2 (m + 1) (by omega); rw [← pow_succ, Nat.sub_add_cancel (by omega)],
    hprod_b, show C (z ^ (m + 1)) = C (z ^ m) * C z by rw [pow_succ, map_mul],
    show C (b * z ^ (m + 1)) = C (z ^ m) * C z * C b by rw [pow_succ, map_mul, map_mul]; ring,
    qPochhammer_one, qPochhammer_one, mul_assoc _ (C (z * b) + C z * X), hsplit]; ring

/-- **Theorem 10 (`\label{podgen}`, `paper.tex:1027`) holds at `s = 4`**. -/
theorem thm_10_podgen_four (R : Type*) [CommRing R] :
    sDuplicateTrivariateSeries R 4 = podgenLiteralRHS R 4 := by
  let _ : TopologicalSpace (MP2 R) := ⊥; have _ : DiscreteTopology (MP2 R) := ⟨rfl⟩
  rw [sDuplicateTrivariateSeries_four_eq_alladi R, (hasSum_dvd (dvd_alTerm _ _)).tsum_eq,
    podgenLiteralRHS_def, PowerSeries.ext_iff]; intro d; simp only [coeff_mk]
  exact congrArg (PowerSeries.coeff d) (sum_congr rfl fun k _ ↦
    (podgenTerm_four_eq_alladiTerm R k).symm)

/-- **`tsum` form of Theorem 10 at `s = 4`**. -/
theorem thm_10_podgen_four_tsum (R : Type*) [CommRing R]
    [TopologicalSpace (MvPolynomial (Fin 2) R)] [T2Space (MvPolynomial (Fin 2) R)] :
    sDuplicateTrivariateSeries R 4 = ∑' k : ℕ, podgenTerm R 4 k := by
  rw [thm_10_podgen_four R, podgenLiteralRHS_eq_tsum R (by decide : Even 4) (by decide)]

/-- For every even `s ≥ 6`, `D_s(3) = 2` (realized by `[3]` and `[2, 1]`). -/
theorem sDuplicateCount_three_of_even_six_le {s : ℕ} (hs_even : Even s) (hs6 : 6 ≤ s) :
    sDuplicateCount s 3 = 2 := by
  have hm : 3 ≤ s / 2 := by obtain ⟨m, rfl⟩ := hs_even; omega
  have himg : (sDuplicatePartitions s 3).image (·.parts.sort (· ≥ ·)) = {[3], [2, 1]} := by
    ext w; simp only [Finset.mem_image, mem_sDuplicatePartitions, mem_insert, mem_singleton]
    refine ⟨fun ⟨p, hdup, hp⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> exact
      ⟨ofList 3 _ (by decide) rfl, (isSDuplicate_iff_count_le_one s).mpr fun a ha hnd ↦ by
        clear hnd; simp only [ofList, Multiset.mem_coe, Multiset.coe_count] at ha ⊢
        revert a ha; decide, sort_coe_of_pairwise (by decide)⟩⟩
    subst hp; have h3 : p.parts.sort (· ≥ ·) = [3] ∨ p.parts.sort (· ≥ ·) = [2, 1] ∨
        p.parts.sort (· ≥ ·) = [1, 1, 1] := by
      have hs := Multiset.pairwise_sort p.parts (· ≥ ·); have hsum := p.sum_sort_parts
      have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
      generalize p.parts.sort (· ≥ ·) = q at hs hp hsum ⊢
      rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
    rcases h3 with h | h | h <;> [exact Or.inl h; exact Or.inr h; skip]
    have hp_eq : p.parts = ([1, 1, 1] : Multiset ℕ) :=
      (Multiset.sort_eq p.parts (· ≥ ·)).symm.trans (congrArg ((↑) : List ℕ → Multiset ℕ) h)
    have hle := (isSDuplicate_iff_count_le_one s).mp hdup 1 (by rw [hp_eq]; simp)
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [hp_eq] at hle; exfalso; revert hle; decide
  rw [sDuplicateCount_def, ← Finset.card_image_of_injOn
    (fun _ _ _ _ h ↦ Nat.Partition.sort_parts_injective h), himg]; decide

/-- For every even `s ≥ 6`, the `q^3` coefficient of `sDuplicateTrivariateSeriesEval11 R s`
is `2`. -/
theorem coeff_sDuplicateTrivariateSeriesEval11_three (R : Type*) [CommRing R] {s : ℕ}
    (hs_even : Even s) (hs6 : 6 ≤ s) :
    (sDuplicateTrivariateSeriesEval11 R s).coeff 3 = (2 : R) := by
  rw [coeff_sDuplicateTrivariateSeriesEval11, sDuplicateCount_three_of_even_six_le hs_even hs6]
  norm_num

private theorem podgenTerm_one_eq (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : (MP2 R)⟦X⟧, S.constantCoeff = MvPolynomial.X 0 ∧
      podgenTerm R (m + m) 1 = X ^ m * S + ∑ i ∈ Finset.Icc 1 (m - 1),
        C (MvPolynomial.X 1 * MvPolynomial.X 0 : MP2 R) * X ^ (m - i) := by
  let z : MP2 R := MvPolynomial.X 0; let b : MP2 R := MvPolynomial.X 1
  let Iv : (MP2 R)⟦X⟧ := inverse ((1 - C z * X ^ m) * (1 - X ^ m))
  have hu : IsUnit ((1 - C z * X ^ m) * (1 - X ^ m) : (MP2 R)⟦X⟧) :=
    isUnit_iff_constantCoeff.mpr (by simp [zero_pow (by omega : m ≠ 0)])
  refine ⟨C z * Iv * qPochhammer (-C (z * b) * X) X (m - 1) * qPochhammer (-C b * X) X (m - 1),
    ?_, ?_⟩
  · have hinv : Iv.constantCoeff = 1 := by
      simpa [zero_pow (by omega : m ≠ 0)] using
        congrArg PowerSeries.constantCoeff (Ring.inverse_mul_cancel _ hu)
    simp [z, hinv, qPochhammer_def, map_prod]
  · rw [podgenTerm_def]; dsimp only; rw [ite_ff one_ne_zero, show podgenAk R (m + m) 1 = Iv by
        rw [podgenAk_def, show (m + m) / 2 = m by omega, Nat.sub_self]; simp; rfl,
      show (m + m) / 2 = m by omega, show (m + m) * 1 ^ 2 / 2 = m by rw [one_pow, mul_one]; omega,
      show (m + m) * (1 - 1) / 2 + 1 = 1 by simp, show (m + m) * 1 / 2 = m by rw [mul_one]; omega,
      pow_one, pow_one, mul_add]
    exact congrArg₂ (· + ·) (by ring) (by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul])

/-- For every even `s ≥ 6`, the `q^3` coefficient of `podgenLiteralRHSEval11 R s` is `1`. -/
theorem coeff_podgenLiteralRHSEval11_three (R : Type*) [CommRing R] {s : ℕ}
    (hs_even : Even s) (hs6 : 6 ≤ s) : (podgenLiteralRHSEval11 R s).coeff 3 = (1 : R) := by
  obtain ⟨m, rfl⟩ := hs_even; have hm3 : 3 ≤ m := by omega
  have hk2 : ∀ k, 2 ≤ k → X ^ 4 ∣ podgenTerm R (m + m) k := fun k hk ↦ by
    have : 4 * m ≤ m * k ^ 2 := mul_comm 4 m ▸ Nat.mul_le_mul_left m (by rw [sq]; nlinarith)
    have hd := dvd_min_podgen R ⟨m, rfl⟩ (by omega) (by omega : 1 ≤ k)
    rw [show (m + m) / 2 = m by omega] at hd; exact dvd_trans (pow_dvd_pow X (by omega)) hd
  have hrhs3 : (podgenLiteralRHS R (m + m)).coeff 3 = (podgenTerm R (m + m) 1).coeff 3 := by
    rw [podgenLiteralRHS_def, coeff_mk, map_sum, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_one, podgenTerm_zero, coeff_one, ite_ff (by decide), dvd_coeff_zero (hk2 2 le_rfl)
        (by decide), dvd_coeff_zero (hk2 3 (by decide)) (by decide), zero_add, add_zero, add_zero]
  rw [podgenLiteralRHSEval11_def, coeff_map, hrhs3, ← coeff_map]
  obtain ⟨S, hS_cc, hp1⟩ := podgenTerm_one_eq R (by omega : 1 ≤ m)
  set φ : MP2 R →+* R := MvPolynomial.eval fun _ ↦ (1 : R)
  have hterm : ∀ k, (PowerSeries.map φ (C (MvPolynomial.X 1 * MvPolynomial.X 0 : MP2 R) *
      X ^ k)).coeff 3 = if 3 = k then 1 else 0 := fun k ↦ by
    rw [map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      show φ (MvPolynomial.X 1 * MvPolynomial.X 0) = 1 by simp [φ], map_one, one_mul, coeff_X_pow]
  rw [hp1, map_add, map_mul, map_pow, PowerSeries.map_X, map_sum, map_add]
  rcases eq_or_lt_of_le hm3 with rfl | hm4
  · rw [coeff_X_pow_mul', ite_tt (by omega), Nat.sub_self, coeff_map, coeff_zero_eq_constantCoeff,
      hS_cc, map_sum, Finset.sum_eq_zero fun i hi ↦ by rw [mem_Icc] at hi; rw [hterm, ite_ff (by
        omega)]]; simp [φ]
  · rw [dvd_coeff_zero (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by omega : 4 ≤ m)) _)
        (by decide), zero_add, map_sum, Finset.sum_eq_single (m - 3) (fun i hi _ ↦ by
        rw [mem_Icc] at hi; rw [hterm, ite_ff (by omega)])
      fun hm' ↦ absurd (mem_Icc.mpr ⟨by omega, by omega⟩) hm', hterm, ite_tt (by omega)]

/-- **Pointwise Refutation of Theorem 10 (`\label{podgen}`, `paper.tex:1027-1036`)**:
for every even `s ≥ 6`, the `q^3` coefficient at `z = b = 1` disagrees (`2 ≠ 1`). -/
theorem thm_10_podgen_coeff_three_ne {s : ℕ} (hs_even : Even s) (hs6 : 6 ≤ s) :
    (sDuplicateTrivariateSeriesEval11 ℤ s).coeff 3 ≠ (podgenLiteralRHSEval11 ℤ s).coeff 3 := by
  rw [coeff_sDuplicateTrivariateSeriesEval11_three ℤ hs_even hs6,
    coeff_podgenLiteralRHSEval11_three ℤ hs_even hs6]; decide

/-- **Refutation of Theorem 10 (`\label{podgen}`, `paper.tex:1027-1036`, `z = b = 1`)**:
the literal Theorem 10 series formula fails for every even `s ≥ 6` (`D_s(3) = 2 ≠ 1` at `q^3`). -/
theorem thm_10_podgen_disproof : ¬ ∀ (s : ℕ), Even s → 4 ≤ s →
    sDuplicateTrivariateSeriesEval11 ℤ s = podgenLiteralRHSEval11 ℤ s := fun h ↦
  thm_10_podgen_coeff_three_ne (by decide : Even 6) (by decide : 6 ≤ 6)
    (congrArg (PowerSeries.coeff 3) (h 6 (by decide) (by decide)))

/-- **Refutation of Theorem 10 (`\label{podgen}`, `paper.tex:1027-1036`, full trivariate
series)**: the literal Theorem 10 series formula fails in `(MvPolynomial (Fin 2) ℤ)⟦X⟧`. -/
theorem thm_10_podgen_bivariate_disproof :
    ¬ ∀ (s : ℕ), Even s → 4 ≤ s → sDuplicateTrivariateSeries ℤ s = podgenLiteralRHS ℤ s :=
  fun h ↦ thm_10_podgen_disproof fun s hs4 hs_even ↦
    congrArg (PowerSeries.map (MvPolynomial.eval fun _ ↦ (1 : ℤ))) (h s hs4 hs_even)

/-- **Standing-hypotheses non-vacuity for Theorem 10 (`\label{podgen}`)**:
`s = 6` (`Even 6 ∧ 4 ≤ 6`) and `p = [2, 1]` (`IsSDuplicate 6 p`) jointly witness the standing
hypotheses and the strict separation `coeff 3 ≠ coeff 3`. -/
theorem thm_10_standing_nonvacuity :
    ∃ (s n : ℕ) (p : Nat.Partition n), Even s ∧ 4 ≤ s ∧ IsSDuplicate s p ∧
      (sDuplicateTrivariateSeriesEval11 ℤ s).coeff n ≠ (podgenLiteralRHSEval11 ℤ s).coeff n :=
  ⟨6, 3, ofList 3 [2, 1] (by decide) rfl, by decide, by decide,
    (isSDuplicate_iff_count_le_one 6).mpr fun a _ _ ↦ by revert a; decide,
    thm_10_podgen_coeff_three_ne (by decide) (by decide)⟩

end Theorem10Podgen

end Papers.arxiv_2408_13589

end
