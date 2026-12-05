module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09175.RationalLocalDegree

import PaperLib.Computability.Automata.Substitution
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Necessity and Base Sufficiency for Property A

Necessity of the degree equality `[F : k(π₀)] = [P.Completion : k((π))]` for Property A and
base sufficiency for `k`-linear spans of residue-basis lifts, together with supporting
series-convergence and periodic-annihilation lemmas (`arXiv:2404.09175v1`, Section 2).

## Main declarations

* `Papers.«arxiv-2404.09175».Place.not_hasPropertyA_of_finrank_gt`: if
  `π = P.completionEmbedding π₀` with `0 < P.ord π₀`, every element of `Γ` is rational, and
  `[P.Completion : k((π))] < [F : k(π₀)]`, then `(Γ, π)` does not have Property A.
* `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_range_basis`: if
  `[F : k(π₀)] = [P.Completion : k((π))]` and `α₀` reduces to a `k`-basis of `A / π₀ A`, then
  the `k`-linear span of `α₀` is a complete residue system with Property A.
* `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_linearIndependent_card_eq`: the
  `e * f`-element form where `α₀ : Fin ((P.ord π₀).toNat * P.degree) → P.integers` need only
  have `k`-linearly independent reductions modulo `π₀ A`.

## Source correspondence

* `arXiv:2404.09175v1`, Section 2, Lemma 2.1 (`\label{Necessity of A}`):
  `Papers.«arxiv-2404.09175».Place.not_hasPropertyA_of_finrank_gt`.
* `arXiv:2404.09175v1`, Section 2, Lemma 2.2 (`\label{sufficiency step i}`):
  `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_range_basis` and
  `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_linearIndependent_card_eq`.

## Formalization notes

None.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero IntermediateField

namespace Papers.arxiv_2404_09175

namespace Place

open TauCeti (Place IsFunctionField)

section Helpers

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {P : Place k F}

/-- Multiplying an integer `c` of `P.completionPlace` by `π ^ j` lands in the filtration of
index `j * ord π`. -/
lemma term_mem_filtration_rat {π c : P.Completion}
    (hc : c ∈ P.completionPlace.integers) (j : ℤ) :
    c * π ^ j ∈ P.completionPlace.filtration (j * P.completionPlace.ord π) := by
  have h2 := P.completionPlace.mem_filtration_ord (π ^ j)
  rw [P.completionPlace.ord_zpow] at h2
  simpa only [zero_add] using
    P.completionPlace.mul_mem_filtration (P.completionPlace.mem_filtration_zero_iff.mpr hc) h2

/-- Any element of `P.Completion` lying in `filtration (N * ord π)` for all `N : ℕ` (with
`0 < ord π`) is zero. -/
lemma eq_zero_of_forall_mem_filtration_rat {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0
  let N : ℕ := (P.completionPlace.ord z).toNat + 1
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have hN : P.completionPlace.ord z < (N : ℤ) := by dsimp [N]; omega
  have h1 : (N : ℤ) ≤ (N : ℤ) * P.completionPlace.ord π :=
    le_mul_of_one_le_right (Nat.cast_nonneg N) (by omega)
  omega

private lemma existsUnique_series_limit_rat {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {c : ℕ → P.Completion}
    (hc : ∀ n, c n ∈ P.completionPlace.integers) :
    ∃! y : P.Completion, ∀ N : ℕ, y - ∑ n ∈ Finset.range N, c n * π ^ (n : ℤ) ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
  let S : ℕ → P.Completion := fun N ↦ ∑ n ∈ Finset.range N, c n * π ^ (n : ℤ)
  have hdiff : ∀ ⦃N M : ℕ⦄, N ≤ M → S M - S N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := fun N M hNM ↦ by
    dsimp only [S]
    rw [← Finset.sum_Ico_eq_sub _ hNM]
    refine Submodule.sum_mem _ fun n hn ↦ ?_
    have hn1 : N ≤ n := (Finset.mem_Ico.mp hn).1
    refine P.completionPlace.filtration_antitone
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn1) hπ.le) ?_
    simpa only [zpow_natCast] using term_mem_filtration_rat (hc n) n
  obtain ⟨y, hy⟩ := P.exists_forall_sub_mem_completionPlace_filtration (fun N M hNM ↦
    P.completionPlace.filtration_antitone (le_mul_of_one_le_right (Nat.cast_nonneg N) (by omega))
      (hdiff hNM))
  have hto : ((P.completionPlace.ord π).toNat : ℤ) = P.completionPlace.ord π := by omega
  have hy_filt : ∀ N : ℕ, y - S N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := fun N ↦ by
    have hM_eq : ((N * (P.completionPlace.ord π).toNat : ℕ) : ℤ) =
        (N : ℤ) * P.completionPlace.ord π := by rw [Nat.cast_mul, hto]
    have h1 := hy (N * (P.completionPlace.ord π).toNat)
    rw [hM_eq] at h1
    convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).add_mem h1
      (hdiff (Nat.le_mul_of_pos_right N (Int.lt_toNat.mpr hπ))) using 1
    ring
  refine ⟨y, hy_filt, fun z hz ↦
    sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_rat hπ fun N ↦ ?_)⟩
  convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).sub_mem
    (hz N) (hy_filt N) using 1
  ring

/-- Partial-sum remainder membership in `filtration ((m + N) * ord π)` for a `(Γ, π)`-expansion
starting at index `m`. -/
lemma isExpansionFrom_sub_sum_mem {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : Γ ⊆ (P.completionPlace.integers : Set P.Completion))
    {m : ℤ} {x : P.Completion} {a : ℕ → P.Completion} (ha : IsExpansionFrom P Γ π m x a)
    (N : ℕ) : x - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) ∈
      P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) :=
  ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ).mp ha).2 N

private lemma series_mem_adjoin_of_eventuallyPeriodic {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {c : ℕ → P.Completion}
    (hc_int : ∀ n, c n ∈ P.completionPlace.integers)
    (hc_adj : ∀ n, c n ∈ IntermediateField.adjoin k ({π} : Set P.Completion))
    (hper : Function.IsEventuallyPeriodicSeq c) {x : P.Completion}
    (hx : ∀ N : ℕ, x - ∑ n ∈ Finset.range N, c n * π ^ (n : ℤ) ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    x ∈ IntermediateField.adjoin k ({π} : Set P.Completion) := by
  obtain ⟨N, L, hL, hperL⟩ := Function.isEventuallyPeriodicSeq_iff.mp hper
  let Kπ := IntermediateField.adjoin k ({π} : Set P.Completion)
  have hπ_mem : π ∈ Kπ := IntermediateField.subset_adjoin k _ (Set.mem_singleton π)
  have h1πL_ne : (1 - π ^ L : P.Completion) ≠ 0 := by
    intro h0
    have h1 : π ^ L = 1 := (sub_eq_zero.mp h0).symm
    have hord := congrArg P.completionPlace.ord h1
    rw [P.completionPlace.ord_pow, P.completionPlace.ord_one] at hord
    have : (L : ℤ) * P.completionPlace.ord π > 0 := mul_pos (Nat.cast_pos.mpr hL) hπ
    omega
  have h1πL_mem : (1 - π ^ L : P.Completion) ∈ Kπ :=
    Kπ.sub_mem Kπ.one_mem (Kπ.pow_mem hπ_mem L)
  let S_fin : P.Completion :=
    (∑ n ∈ Finset.range (N + L), c n * π ^ n) - π ^ L * ∑ n ∈ Finset.range N, c n * π ^ n
  have hS_fin_mem : S_fin ∈ Kπ :=
    Kπ.sub_mem (Kπ.sum_mem fun n _ ↦ Kπ.mul_mem (hc_adj n) (Kπ.pow_mem hπ_mem n))
      (Kπ.mul_mem (Kπ.pow_mem hπ_mem L)
        (Kπ.sum_mem fun n _ ↦ Kπ.mul_mem (hc_adj n) (Kπ.pow_mem hπ_mem n)))
  have heq : (1 - π ^ L) * x = S_fin := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_rat hπ fun M ↦ ?_)
    let M' := M + N + L
    have hM' := hx M'
    have h1πL_int : (1 - π ^ L : P.Completion) ∈ P.completionPlace.filtration 0 := by
      have hord_pow := P.completionPlace.mem_filtration_ord (π ^ L)
      rw [P.completionPlace.ord_pow] at hord_pow
      exact P.completionPlace.mem_filtration_zero_iff.mpr (sub_mem (one_mem _)
        (P.completionPlace.mem_filtration_zero_iff.mp (P.completionPlace.filtration_antitone
          (mul_nonneg (Nat.cast_nonneg L) hπ.le) hord_pow)))
    have hmul := P.completionPlace.mul_mem_filtration h1πL_int hM'
    rw [zero_add] at hmul
    have hsum_id : (1 - π ^ L) * ∑ n ∈ Finset.range M', c n * π ^ (n : ℤ) =
        S_fin - ∑ n ∈ Finset.Ico (M + N) M', c n * π ^ (n + L) := by
      have h1 : ∑ n ∈ Finset.range M', c n * π ^ (n : ℤ) =
          (∑ n ∈ Finset.range (N + L), c n * π ^ n) +
            ∑ n ∈ Finset.Ico (N + L) M', c n * π ^ n := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : N + L ≤ M')]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])
          (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])
      have h2 : π ^ L * ((∑ n ∈ Finset.range (N + L), c n * π ^ n) +
            ∑ n ∈ Finset.Ico (N + L) M', c n * π ^ n) =
          (π ^ L * ∑ n ∈ Finset.range N, c n * π ^ n) +
            ((∑ n ∈ Finset.Ico N (M + N), c n * π ^ (n + L)) +
              ∑ n ∈ Finset.Ico (M + N) M', c n * π ^ (n + L)) := by
        rw [← h1, show ∑ n ∈ Finset.range M', c n * π ^ (n : ℤ) =
            (∑ n ∈ Finset.range N, c n * π ^ n) + ∑ n ∈ Finset.Ico N M', c n * π ^ n by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ M')]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])
            (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_Ico_consecutive _ (by omega : N ≤ M + N) (by omega : M + N ≤ M')]
        have hsum1 : ∑ n ∈ Finset.Ico N (M + N), π ^ L * (c n * π ^ n) =
            ∑ n ∈ Finset.Ico N (M + N), c n * π ^ (n + L) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring
        have hsum2 : ∑ n ∈ Finset.Ico (M + N) M', π ^ L * (c n * π ^ n) =
            ∑ n ∈ Finset.Ico (M + N) M', c n * π ^ (n + L) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring
        rw [hsum1, hsum2]
      have hshift : ∑ n ∈ Finset.Ico (N + L) M', c n * π ^ n =
          ∑ n ∈ Finset.Ico N (M + N), c n * π ^ (n + L) := by
        have hM'_eq : M' = (M + N) + L := by omega
        rw [hM'_eq, ← Finset.sum_Ico_add']
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hperL n (Finset.mem_Ico.mp hn).1]
      rw [sub_mul, one_mul, h1, h2, hshift]
      dsimp only [S_fin]
      ring
    have htail : ∑ n ∈ Finset.Ico (M + N) M', c n * π ^ (n + L) ∈
        P.completionPlace.filtration ((M : ℤ) * P.completionPlace.ord π) := by
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hn_ge : M + N ≤ n := (Finset.mem_Ico.mp hn).1
      have htm := term_mem_filtration_rat (π := π) (hc_int n) ((n + L : ℕ) : ℤ)
      rw [zpow_natCast] at htm
      exact P.completionPlace.filtration_antitone
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hπ.le) htm
    have hM'_le : P.completionPlace.filtration ((M' : ℤ) * P.completionPlace.ord π) ≤
        P.completionPlace.filtration ((M : ℤ) * P.completionPlace.ord π) := by
      have hle_mm : M ≤ M' := by omega
      exact P.completionPlace.filtration_antitone
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_mm) hπ.le)
    have hsub_eq : (1 - π ^ L) * x - S_fin =
        ((1 - π ^ L) * x - (1 - π ^ L) * ∑ n ∈ Finset.range M', c n * π ^ (n : ℤ)) -
          ∑ n ∈ Finset.Ico (M + N) M', c n * π ^ (n + L) := by
      rw [hsum_id]
      ring
    rw [hsub_eq, ← mul_sub]
    exact (P.completionPlace.filtration _).sub_mem (hM'_le hmul) htail
  have hx_eq : x = (1 - π ^ L)⁻¹ * S_fin := by
    rw [← heq, ← mul_assoc, inv_mul_cancel₀ h1πL_ne, one_mul]
  rw [hx_eq]
  exact Kπ.mul_mem (Kπ.inv_mem h1πL_mem) hS_fin_mem

private lemma finite_quotient_span_of_ne_zero_rat {Fq : Type*} [Field Fq] [Finite Fq]
    {q : Fq[X]} (hq : q ≠ 0) : Finite (Fq[X] ⧸ Ideal.span {q}) := by
  by_cases hd0 : q.natDegree = 0
  · let c := q.coeff 0
    have hqC : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc : c ≠ 0 := fun h ↦ hq (by rw [hqC, h, map_zero])
    have : Subsingleton (Fq[X] ⧸ Ideal.span {q}) := by
      rw [Ideal.span_singleton_eq_top.mpr (isUnit_iff_exists_inv.mpr
        ⟨Polynomial.C c⁻¹, by rw [hqC, ← map_mul, mul_inv_cancel₀ hc, map_one]⟩)]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Finite.of_subsingleton
  let φ : (Fin q.natDegree → Fq) → Fq[X] ⧸ Ideal.span {q} := fun c ↦
    Ideal.Quotient.mk _ (∑ i : Fin q.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  refine Finite.of_surjective φ fun z ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmk : Ideal.Quotient.mk (Ideal.span {q}) r = Ideal.Quotient.mk (Ideal.span {q}) (r % q) := by
    rw [Ideal.Quotient.eq, sub_eq_of_eq_add (EuclideanDomain.div_add_mod r q).symm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton q))
  have hdeg : (r % q).natDegree < q.natDegree := by
    by_cases hr₀ : r % q = 0
    · simp [hr₀]; omega
    · have hlt := Polynomial.degree_mod_lt r hq
      rw [Polynomial.degree_eq_natDegree hq] at hlt
      exact (Polynomial.natDegree_lt_iff_degree_lt hr₀).mpr hlt
  refine ⟨fun i ↦ (r % q).coeff i, ?_⟩
  dsimp only [φ]
  rw [hmk, Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C ((r % q).coeff i) * Polynomial.X ^ i),
    ← Polynomial.as_sum_range_C_mul_X_pow' (r % q) hdeg]

private lemma exists_dvd_one_sub_X_pow_rat {Fq : Type*} [Field Fq] {q₀ : Fq[X]}
    (hfin : Finite (Fq[X] ⧸ Ideal.span {q₀})) (hq₀ : q₀.coeff 0 ≠ 0) :
    ∃ L > 0, q₀ ∣ (1 - Polynomial.X ^ L) := by
  let R := Fq[X] ⧸ Ideal.span {q₀}
  let u : R := Ideal.Quotient.mk _ Polynomial.X
  let v : R := Ideal.Quotient.mk _ (-Polynomial.C (q₀.coeff 0)⁻¹ * q₀.divX)
  have hq₀_eq : q₀ = Polynomial.C (q₀.coeff 0) + Polynomial.X * q₀.divX := by
    ext n; cases n <;> simp [Polynomial.coeff_divX]
  have huv : u * v = 1 := by
    have hid : 1 - Polynomial.X * (-Polynomial.C (q₀.coeff 0)⁻¹ * q₀.divX) =
        Polynomial.C (q₀.coeff 0)⁻¹ * (Polynomial.C (q₀.coeff 0) + Polynomial.X * q₀.divX) := by
      rw [mul_add, ← map_mul, inv_mul_cancel₀ hq₀, map_one]; ring
    rw [← hq₀_eq] at hid; rw [← sub_eq_zero]
    change Ideal.Quotient.mk (Ideal.span {q₀})
      (Polynomial.X * (-Polynomial.C (q₀.coeff 0)⁻¹ * q₀.divX) - 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub, hid]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton q₀))
  have key : ∀ {a b : ℕ}, a < b → u ^ a = u ^ b → ∃ L > 0, q₀ ∣ (1 - Polynomial.X ^ L) := by
    intro a b hlt heq; refine ⟨b - a, by omega, ?_⟩
    have hvu : v * u = 1 := mul_comm u v ▸ huv
    have h1 : (1 : R) = u ^ (b - a) := calc (1 : R) = (v * u) ^ a := by rw [hvu, one_pow]
      _ = v ^ a * u ^ b := by rw [mul_pow, heq]
      _ = v ^ a * (u ^ a * u ^ (b - a)) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      _ = (v * u) ^ a * u ^ (b - a) := by rw [← mul_assoc, mul_pow]
      _ = u ^ (b - a) := by rw [hvu, one_pow, one_mul]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (show
      Ideal.Quotient.mk (Ideal.span {q₀}) (1 - Polynomial.X ^ (b - a)) = 0 from sub_eq_zero.mpr h1))
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ u ^ n)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact key hlt heq
  · exact (hij rfl).elim
  · exact key hgt heq.symm

/-- Every rational formal power series over a finite field is cleared into a polynomial upon
multiplication by `1 - X ^ L` for some positive period `L`. -/
lemma exists_poly_mul_one_sub_X_pow_of_isRational {Fq : Type*} [Field Fq] [Finite Fq]
    {f : PowerSeries Fq} (hf : f.IsRational) :
    ∃ L > 0, ∃ r : Fq[X], (1 - PowerSeries.X ^ L : PowerSeries Fq) * f = (r : PowerSeries Fq) := by
  obtain ⟨p, q, hq, hmul⟩ := _root_.PowerSeries.isRational_def.mp hf
  let k : ℕ := q.natTrailingDegree
  have hdvd : Polynomial.X ^ k ∣ q :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨q₀, hq_eq⟩ := hdvd
  have hq₀_ne : q₀ ≠ 0 := by rintro rfl; simp [hq] at hq_eq
  have hq₀_coeff : q₀.coeff 0 ≠ 0 :=
    (by simpa [hq_eq] using Polynomial.coeff_X_pow_mul q₀ k 0 : q.coeff k = q₀.coeff 0) ▸
      Polynomial.trailingCoeff_ne_zero.mpr hq
  obtain ⟨L, hL, s, hs⟩ :=
    exists_dvd_one_sub_X_pow_rat (finite_quotient_span_of_ne_zero_rat hq₀_ne) hq₀_coeff
  have hp_lt : ∀ d < k, p.coeff d = 0 := fun d hd ↦ by
    have hc := congrArg (PowerSeries.coeff d) hmul
    rw [hq_eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hd), Polynomial.coeff_coe] at hc
    exact hc.symm
  let p₀ : Fq[X] := ∑ d ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff (k + d)) * Polynomial.X ^ d
  have hp₀_coeff : ∀ d : ℕ, p₀.coeff d = p.coeff (k + d) := fun d ↦ by
    change (Polynomial.lcoeff Fq d) p₀ = p.coeff (k + d)
    dsimp only [p₀]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hd : d < p.natDegree + 1
    · rw [Finset.sum_eq_single d (fun b _ hb ↦ ite_eq_right hb.symm)
        (fun hnd ↦ (hnd (Finset.mem_range.mpr hd)).elim), ite_eq_left rfl]
    · have hsum0 : ∑ b ∈ Finset.range (p.natDegree + 1),
          (if d = b then p.coeff (k + b) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ ite_eq_right (by have := Finset.mem_range.mp hb; omega)
      rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hp_eq : p = Polynomial.X ^ k * p₀ := by
    ext d; rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hdk
    · rw [hp₀_coeff, Nat.add_sub_cancel' hdk]
    · exact hp_lt d (not_le.mp hdk)
  have hq₀_mul : (q₀ : PowerSeries Fq) * f = (p₀ : PowerSeries Fq) := by
    ext d
    have hc := congrArg (PowerSeries.coeff (d + k)) hmul
    rw [hq_eq, hp_eq, Polynomial.coe_mul (R := Fq) (Polynomial.X ^ k) q₀,
      Polynomial.coe_mul (R := Fq) (Polynomial.X ^ k) p₀,
      Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul] at hc
    simpa [Polynomial.coeff_coe] using hc
  refine ⟨L, hL, s * p₀, ?_⟩
  have h1 : ((1 - Polynomial.X ^ L : Fq[X]) : PowerSeries Fq) =
      (1 - PowerSeries.X ^ L : PowerSeries Fq) := by push_cast; rfl
  rw [← h1, hs, Polynomial.coe_mul (R := Fq) q₀ s,
    mul_comm (q₀ : PowerSeries Fq) (s : PowerSeries Fq), mul_assoc, hq₀_mul, ← Polynomial.coe_mul]

private lemma isEventuallyPeriodicSeq_shift_iff {α : Type*} (k : ℕ) (a : ℕ → α) :
    Function.IsEventuallyPeriodicSeq (fun j ↦ a (k + j)) ↔ Function.IsEventuallyPeriodicSeq a := by
  simp only [Function.isEventuallyPeriodicSeq_iff]
  refine ⟨fun ⟨N, L, hL, h⟩ ↦ ⟨N + k, L, hL, fun n hn ↦ ?_⟩,
    fun ⟨N, L, hL, h⟩ ↦ ⟨N, L, hL, fun j hj ↦ ?_⟩⟩
  · have h1 := h (n - k) (by omega)
    have heq1 : k + (n - k + L) = n + L := by omega
    have heq2 : k + (n - k) = n := by omega
    rwa [heq1, heq2] at h1
  · have h1 := h (k + j) (by omega)
    have heq : k + j + L = k + (j + L) := by omega
    rwa [heq] at h1

private lemma isEventuallyPeriodicSeq_finset_sum {ι : Type*} (s : Finset ι)
    (c : ℕ → ι → P.Completion)
    (hc : ∀ i ∈ s, Function.IsEventuallyPeriodicSeq (fun n ↦ c n i)) :
    Function.IsEventuallyPeriodicSeq (fun n ↦ ∑ i ∈ s, c n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Function.isEventuallyPeriodicSeq_iff.mpr ⟨0, 1, one_pos, fun _ _ ↦ rfl⟩
  | insert i s hi ih =>
    have h1 := hc i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)
    obtain ⟨N₁, L₁, hL₁, hp₁⟩ := Function.isEventuallyPeriodicSeq_iff.mp h1
    obtain ⟨N₂, L₂, hL₂, hp₂⟩ := Function.isEventuallyPeriodicSeq_iff.mp h2
    refine Function.isEventuallyPeriodicSeq_iff.mpr
      ⟨max N₁ N₂, L₁ * L₂, Nat.mul_pos hL₁ hL₂, fun n hn ↦ ?_⟩
    simp only [Finset.sum_insert hi]
    have ha1 := Function.add_mul_eventually_period_eq (s := fun n ↦ c n i)
      hp₁ L₂ (le_trans (le_max_left N₁ N₂) hn)
    have ha2 := Function.add_mul_eventually_period_eq (s := fun n ↦ ∑ j ∈ s, c n j)
      hp₂ L₁ (le_trans (le_max_right N₁ N₂) hn)
    have hcomm : n + L₁ * L₂ = n + L₂ * L₁ := by ring
    rw [hcomm, ha1]
    rw [← hcomm, ha2]

end Helpers

section NecessityAndBaseSufficiency

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] (P : Place k F)

/-- Suppose `π = P.completionEmbedding π₀` with `0 < P.ord π₀` and every element of a complete
residue system `Γ` is rational. If `[P.Completion : k((π))] < [F : k(π₀)]`, then `(Γ, π)` does
not have Property A. -/
theorem not_hasPropertyA_of_finrank_gt (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    (hΓ : IsCompleteResidueSystem P Γ (P.completionEmbedding π₀))
    (hΓ_rat : ∀ γ ∈ Γ, IsRational P γ)
    (hgt : Module.finrank (laurentSubfield P (P.ord_completionEmbedding π₀ ▸ hπ₀))
      P.Completion < Module.finrank k⟮π₀⟯ F) :
    ¬ HasPropertyA P Γ (P.completionEmbedding π₀) := by
  intro hA
  classical
  let π : P.Completion := P.completionEmbedding π₀
  have hπ : 0 < P.completionPlace.ord π := by rwa [P.ord_completionEmbedding]
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hπ₀_ne : π₀ ≠ 0 := fun h ↦ by simp [h] at hπ₀
  have htr : Transcendental k π₀ := P.transcendental_of_ord_ne_zero hπ₀.ne'
  have : FiniteDimensional k⟮π₀⟯ F := hF.finiteDimensional_adjoin htr
  have := P.finiteDimensional_residueField hF
  have : FiniteDimensional k (IntegersModPi P π₀) :=
    P.finiteDimensional_quotient_filtration 0 (P.ord π₀)
  let bQ := Module.finBasis k (IntegersModPi P π₀)
  choose α₀ hα₀ using fun i ↦ residueMkIntegers_surjective π₀ (bQ i)
  have hliQ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i) := by
    simpa [hα₀] using bQ.linearIndependent
  have hli_ef : LinearIndependent k⟮π₀⟯ fun i ↦ (α₀ i : F) :=
    linearIndependent_adjoin_of_residue P hπ₀ hliQ
  let ef : ℕ := Module.finrank k (IntegersModPi P π₀)
  let h : ℕ := Module.finrank k⟮π₀⟯ F
  have hef_eq : ef = Module.finrank (laurentSubfield P hπ) P.Completion := by
    change Module.finrank k (IntegersModPi P π₀) =
      Module.finrank (laurentSubfield P hπ) P.Completion
    rw [finrank_laurentSubfield P hF hπ, P.ord_completionEmbedding,
      finrank_integersModPi P hF hπ₀]
  have hef_lt_h : ef < h := hef_eq ▸ hgt
  let b_ext := Module.Basis.extend hli_ef.linearIndepOn_id
  let _ : Fintype (hli_ef.linearIndepOn_id.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have hcard_ext : Fintype.card (hli_ef.linearIndepOn_id.extend (Set.subset_univ _)) = h := by
    rw [← Module.finrank_eq_card_basis b_ext]
  let e_idx : Fin h ≃ hli_ef.linearIndepOn_id.extend (Set.subset_univ _) :=
    (Fintype.equivFinOfCardEq hcard_ext).symm
  let emb_ef : Fin ef ↪ Fin h :=
    ⟨fun i ↦ e_idx.symm ⟨(α₀ i : F),
      hli_ef.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩,
      fun i j hij ↦ hli_ef.injective
        (congrArg (Subtype.val : hli_ef.linearIndepOn_id.extend (Set.subset_univ _) → F)
          (e_idx.symm.injective hij))⟩
  let pow_j : Fin h → ℕ := fun j ↦
    if ∃ i : Fin ef, emb_ef i = j then 0 else (-P.ord (b_ext (e_idx j))).toNat
  let β_val : Fin h → F := fun j ↦ π₀ ^ pow_j j * (b_ext (e_idx j) : F)
  have hβ_int : ∀ j : Fin h, β_val j ∈ P.integers := by
    intro j; dsimp only [β_val, pow_j]
    split_ifs with hex
    · obtain ⟨i, rfl⟩ := hex
      have heq : (b_ext (e_idx (emb_ef i)) : F) = (α₀ i : F) := by
        have hs : e_idx (emb_ef i) = ⟨(α₀ i : F),
            hli_ef.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩ := by
          dsimp only [emb_ef]; exact e_idx.apply_symm_apply _
        rw [hs, Module.Basis.extend_apply_self]
      rw [pow_zero, one_mul, heq]; exact (α₀ i).2
    · by_cases hbj : (b_ext (e_idx j) : F) = 0
      · simp [hbj]
      · rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (pow_ne_zero _ hπ₀_ne) hbj, P.ord_pow]
        have h1 : 1 ≤ P.ord π₀ := by omega
        nlinarith [Int.self_le_toNat (-P.ord (b_ext (e_idx j)))]
  let β₀ : Fin h → P.integers := fun j ↦ ⟨β_val j, hβ_int j⟩
  have hβ_li : LinearIndependent k⟮π₀⟯ β_val := by
    have hli1 : LinearIndependent k⟮π₀⟯ fun j : Fin h ↦ (b_ext (e_idx j) : F) :=
      b_ext.linearIndependent.comp e_idx e_idx.injective
    have hunit : ∀ j : Fin h, IsUnit (⟨π₀ ^ pow_j j,
        pow_mem (IntermediateField.mem_adjoin_simple_self k π₀) _⟩ : k⟮π₀⟯) := fun j ↦
      IsUnit.mk0 _ (fun h0 ↦ pow_ne_zero _ hπ₀_ne (congrArg Subtype.val h0))
    convert hli1.units_smul (fun j ↦ (hunit j).unit) using 1
    ext j; change β_val j = (hunit j).unit • (b_ext (e_idx j) : F)
    rw [Units.smul_def, Algebra.smul_def]; rfl
  have hβ_sp : ⊤ ≤ Submodule.span k⟮π₀⟯ (Set.range β_val) := by
    rw [← b_ext.span_eq, Submodule.span_le]; rintro _ ⟨s, rfl⟩
    let j : Fin h := e_idx.symm s
    have hjs : e_idx j = s := e_idx.apply_symm_apply s
    let u : k⟮π₀⟯ := ⟨π₀ ^ pow_j j, pow_mem (IntermediateField.mem_adjoin_simple_self k π₀) _⟩
    have hsm : u⁻¹ • β_val j = (b_ext s : F) := by
      change (π₀ ^ pow_j j)⁻¹ * (π₀ ^ pow_j j * (b_ext (e_idx j) : F)) = (b_ext s : F)
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hπ₀_ne), one_mul, hjs]
    rw [← hsm]
    exact Submodule.smul_mem _ u⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
  let bF : Module.Basis (Fin h) k⟮π₀⟯ F := Module.Basis.mk hβ_li hβ_sp
  have hβ_emb : ∀ i : Fin ef, β₀ (emb_ef i) = α₀ i := fun i ↦ by
    apply Subtype.ext
    change π₀ ^ pow_j (emb_ef i) * (b_ext (e_idx (emb_ef i)) : F) = (α₀ i : F)
    have hp0 : pow_j (emb_ef i) = 0 := ite_eq_left ⟨i, rfl⟩
    have heq : (b_ext (e_idx (emb_ef i)) : F) = (α₀ i : F) := by
      have hs : e_idx (emb_ef i) = ⟨(α₀ i : F),
          hli_ef.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩ := by
        dsimp only [emb_ef]; exact e_idx.apply_symm_apply _
      rw [hs, Module.Basis.extend_apply_self]
    rw [hp0, pow_zero, one_mul, heq]
  have hex_γF : ∀ γ ∈ Γ, ∃ γ₀ : F, P.completionEmbedding γ₀ = γ := fun γ hγ ↦
    Eq.mp (isRational_def P γ) (hΓ_rat γ hγ)
  choose γ_F hγ_F using hex_γF
  have hex_g : ∀ (γ : P.Completion) (hγ : γ ∈ Γ) (j : Fin h),
      ∃ g : LaurentSeries k, LaurentSeries.IsRational g ∧
        laurentPiEmbedding P hπ g = P.completionEmbedding (bF.repr (γ_F γ hγ) j).1 := by
    intro γ hγ j
    have hmem_adj : P.completionEmbedding (bF.repr (γ_F γ hγ) j).1 ∈
        IntermediateField.adjoin k ({π} : Set P.Completion) := by
      let M : IntermediateField k F :=
        ((IntermediateField.adjoin k ({π} : Set P.Completion)).toSubfield.comap
          P.completionEmbedding.toRingHom).toIntermediateField fun c ↦ by
            change P.completionEmbedding (algebraMap k F c) ∈
              IntermediateField.adjoin k ({π} : Set P.Completion)
            rw [P.completionEmbedding.commutes]
            exact (IntermediateField.adjoin k ({π} : Set P.Completion)).algebraMap_mem c
      have hπ₀M : π₀ ∈ M :=
        IntermediateField.subset_adjoin k ({π} : Set P.Completion) (Set.mem_singleton π)
      exact (IntermediateField.adjoin_simple_le_iff.mpr hπ₀M) (bF.repr (γ_F γ hγ) j).2
    obtain ⟨g, hg_rat, hg_eq⟩ := (bijOn_range_ratFunc_laurentPiEmbedding P hπ).surjOn hmem_adj
    exact ⟨g, Eq.mpr (LaurentSeries.isRational_def g) hg_rat, hg_eq⟩
  let g_coord : P.Completion → Fin h → LaurentSeries k := fun γ j ↦
    if hγ : γ ∈ Γ then (hex_g γ hγ j).choose else 0
  have hg_coord_eq : ∀ {γ : P.Completion} (hγ : γ ∈ Γ) (j : Fin h),
      laurentPiEmbedding P hπ (g_coord γ j) = P.completionEmbedding (bF.repr (γ_F γ hγ) j).1 := by
    intro γ hγ j; simp only [g_coord, dite_eq_left hγ]; exact (hex_g γ hγ j).choose_spec.2
  have hγ_expand : ∀ {γ : P.Completion} (hγ : γ ∈ Γ),
      γ = ∑ j : Fin h,
        laurentPiEmbedding P hπ (g_coord γ j) * P.completionEmbedding (β₀ j : F) := by
    intro γ hγ
    have hsumF : γ_F γ hγ = ∑ j : Fin h, (bF.repr (γ_F γ hγ) j).1 * (β₀ j : F) := by
      simpa [bF, Algebra.smul_def] using (bF.sum_repr (γ_F γ hγ)).symm
    conv_lhs => rw [← hγ_F γ hγ, hsumF, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, hg_coord_eq hγ j]
  have hΓ_fin : Γ.Finite := hΓ.finite hF hπ
  let Γ_finset : Finset P.Completion := hΓ_fin.toFinset
  let pairs : Finset (P.Completion × Fin h) :=
    (Γ_finset ×ˢ Finset.univ).filter fun p ↦ g_coord p.1 p.2 ≠ 0
  obtain ⟨γ₁, hγ₁_mem, hγ₁_nfilt⟩ :
      ∃ γ₁ ∈ Γ, γ₁ ∉ P.completionPlace.filtration (P.completionPlace.ord π) := by
    by_contra! hall
    have hsub : Γ ⊆ P.completionPlace.filtration (P.completionPlace.ord π) := fun γ hγ ↦ hall γ hγ
    have hcard_le : Γ.ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff hΓ_fin]
      intro a b ha hb
      obtain ⟨ua, hua, hda⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr (hsub ha)
      obtain ⟨ub, hub, hdb⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr (hsub hb)
      exact ((Eq.mp (isCompleteResidueSystem_def P Γ π) hΓ).2 0 (zero_mem _)).unique
        ⟨ha, -ua, neg_mem hua, by linear_combination -hda⟩
        ⟨hb, -ub, neg_mem hub, by linear_combination -hdb⟩
    have h2 := hΓ.two_le_ncard hF hπ
    omega
  have hpairs_ne : pairs.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ j : Fin h, g_coord γ₁ j = 0 := by
      intro j; by_contra hne
      have hmem : (γ₁, j) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hΓ_fin.mem_toFinset.mpr hγ₁_mem, Finset.mem_univ j⟩, hne⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hγ₁_0 : γ₁ = 0 := by
      rw [hγ_expand hγ₁_mem]; simp [hall0]
    exact hγ₁_nfilt (hγ₁_0 ▸ Submodule.zero_mem _)
  let m : ℤ := pairs.inf' hpairs_ne fun p ↦ (g_coord p.1 p.2).order
  have hm_le : ∀ {γ : P.Completion} (_ : γ ∈ Γ) (j : Fin h),
      g_coord γ j ≠ 0 → m ≤ (g_coord γ j).order := by
    intro γ hγ j hne
    have hmem_p : (γ, j) ∈ pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hΓ_fin.mem_toFinset.mpr hγ, Finset.mem_univ j⟩, hne⟩
    exact Finset.inf'_le (f := fun p : P.Completion × Fin h ↦ (g_coord p.1 p.2).order) hmem_p
  have hm_nonpos : m ≤ 0 := by
    by_contra hm_pos; push Not at hm_pos
    have hmem_filt : γ₁ ∈ P.completionPlace.filtration (P.completionPlace.ord π) := by
      rw [hγ_expand hγ₁_mem]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rcases eq_or_ne (g_coord γ₁ j) 0 with hj0 | hjne
      · simp [hj0]
      · have hord_ge : 1 ≤ (g_coord γ₁ j).order := by have := hm_le hγ₁_mem j hjne; omega
        have hmul_ord : P.completionPlace.ord π ≤
            P.completionPlace.ord (laurentPiEmbedding P hπ (g_coord γ₁ j)) := by
          rw [ord_laurentPiEmbedding P hπ]; nlinarith
        have h1 := (P.completionPlace.mem_filtration_iff_le_ord
          ((map_ne_zero_iff _ (laurentPiEmbedding P hπ).injective).mpr hjne)).mpr hmul_ord
        have h2 := P.completionPlace.mem_filtration_zero_iff.mpr
          (P.completionIntegersEmbedding (β₀ j)).2
        have hmul := P.completionPlace.mul_mem_filtration h1 h2
        simp only [add_zero, P.completionIntegersEmbedding_apply] at hmul
        exact hmul
    exact hγ₁_nfilt hmem_filt
  obtain ⟨⟨γ', j₀⟩, hp₀_mem, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hpairs_ne
    fun p ↦ (g_coord p.1 p.2).order
  have hγ'_mem : γ' ∈ Γ :=
    hΓ_fin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₀_mem).1).1
  have hg_j₀_ne : g_coord γ' j₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
  let b_coeff : Fin h → k := fun j ↦ (g_coord γ' j).coeff m
  have hb_j₀_ne : b_coeff j₀ ≠ 0 := by
    change (g_coord γ' j₀).coeff (pairs.inf' hpairs_ne fun p ↦ (g_coord p.1 p.2).order) ≠ 0
    rw [hp₀_eq]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hg_j₀_ne
  let Φ : (Fin h → k) →ₗ[k] IntegersModPi P π₀ :=
    { toFun := fun c ↦ ∑ j : Fin h, c j • residueMkIntegers P π₀ (β₀ j)
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    have hq_mem : q ∈ Submodule.span k (Set.range bQ) := bQ.span_eq ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hq_mem
    refine ⟨fun j ↦ ∑ i : Fin ef, if emb_ef i = j then c i else 0, ?_⟩
    change ∑ j : Fin h, (∑ i : Fin ef, if emb_ef i = j then c i else 0) •
        residueMkIntegers P π₀ (β₀ j) = q
    have hswap : ∑ j : Fin h, (∑ i : Fin ef, if emb_ef i = j then c i else 0) •
        residueMkIntegers P π₀ (β₀ j) =
        ∑ i : Fin ef, c i • residueMkIntegers P π₀ (β₀ (emb_ef i)) := by
      simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (emb_ef i) (fun j _ hj ↦ by simp [hj.symm])
        (fun hni ↦ (hni (Finset.mem_univ _)).elim)]
      simp
    rw [hswap]
    have hmatch : ∀ i : Fin ef, residueMkIntegers P π₀ (β₀ (emb_ef i)) = bQ i := fun i ↦ by
      rw [hβ_emb i, hα₀ i]
    simp_rw [hmatch]; exact hc
  have hker_pos : 0 < Module.finrank k (LinearMap.ker Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_fin_fun] at hrk
    change ef + Module.finrank k (LinearMap.ker Φ) = h at hrk
    omega
  have : Nontrivial (LinearMap.ker Φ) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨k₁, k₂, hk_ne⟩ := exists_pair_ne (LinearMap.ker Φ)
  let γ'_int : P.integers := ⟨γ_F γ' hγ'_mem, by
    rw [P.mem_integers_iff_ord_nonneg, ← P.ord_completionEmbedding, hγ_F γ' hγ'_mem]
    exact P.completionPlace.mem_integers_iff_ord_nonneg.mp (hΓ.subset_integers hγ'_mem)⟩
  obtain ⟨u₀, hu₀⟩ := hΦ_surj (residueMkIntegers P π₀ γ'_int)
  let x_coord : Fin h → k := if u₀ + k₁.1 = b_coeff then u₀ + k₂.1 else u₀ + k₁.1
  have hx_ne_b : x_coord ≠ b_coeff := by
    dsimp only [x_coord]; split_ifs with h1
    · intro h2; apply hk_ne; apply Subtype.ext
      exact add_left_cancel (h1.trans h2.symm)
    · exact h1
  have hΦ_x : Φ x_coord = residueMkIntegers P π₀ γ'_int := by
    dsimp only [x_coord]; split_ifs
    · rw [map_add, hu₀, LinearMap.mem_ker.mp k₂.2, add_zero]
    · rw [map_add, hu₀, LinearMap.mem_ker.mp k₁.2, add_zero]
  let x₀_int : P.integers := ∑ j : Fin h,
    ⟨algebraMap k F (x_coord j), P.algebraMap_mem_integers _⟩ * β₀ j
  let x : P.Completion := P.completionEmbedding x₀_int.1
  have hx_sub_γ' : x - γ' ∈ P.completionPlace.filtration (P.completionPlace.ord π) := by
    have hres_eq : residueMkIntegers P π₀ x₀_int = residueMkIntegers P π₀ γ'_int :=
      (residueMkIntegers_sum Finset.univ π₀ x_coord β₀).symm.trans hΦ_x
    have heQ : P.completionFiltrationQuotientEquiv 0 (P.ord π₀) (residueMkIntegers P π₀ x₀_int) =
        Submodule.Quotient.mk ⟨(P.completionIntegersEmbedding γ'_int).1,
          P.completionPlace.mem_filtration_zero_iff.mpr
            (P.completionIntegersEmbedding γ'_int).2⟩ := by
      rw [hres_eq, residueMkIntegers_apply, P.completionFiltrationQuotientEquiv_apply_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by
        simp [P.completionFiltrationMap_apply, P.completionIntegersEmbedding_apply]))
    have hfilt_C := sub_mem_filtration_of_quotientEquiv_residueMkIntegers heQ
    rw [P.completionIntegersEmbedding_apply] at hfilt_C
    have hγ'_val : P.completionEmbedding (γ'_int : F) = γ' := hγ_F γ' hγ'_mem
    rw [hγ'_val, ← P.ord_completionEmbedding] at hfilt_C
    exact hfilt_C
  let a : ℕ → P.Completion := expansionSeqFrom P Γ π 0 x
  have ha_exp : IsExpansionFrom P Γ π 0 x a := isExpansionFrom_expansionSeqFrom hπ hΓ
    (by simpa only [zero_mul, P.completionIntegersEmbedding_apply] using
      P.completionPlace.mem_filtration_zero_iff.mpr (P.completionIntegersEmbedding x₀_int).2)
  have ha_mem : ∀ n : ℕ, a n ∈ Γ :=
    ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers).mp ha_exp).1
  have ha0 : a 0 = γ' := by
    have h1 := isExpansionFrom_sub_sum_mem hπ hΓ.subset_integers ha_exp 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, zpow_zero,
      mul_one, Nat.cast_one] at h1
    rw [zero_add, one_mul] at h1
    have hdiff_a0 : a 0 - γ' ∈ P.completionPlace.filtration (P.completionPlace.ord π) := by
      convert (P.completionPlace.filtration _).sub_mem hx_sub_γ' h1 using 1; ring
    obtain ⟨u, hu, hdiff⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr hdiff_a0
    exact ((Eq.mp (isCompleteResidueSystem_def P Γ π) hΓ).2 (a 0)
      (hΓ.subset_integers (ha_mem 0))).unique
      ⟨ha_mem 0, 0, zero_mem _, by simp⟩ ⟨hγ'_mem, u, hu, hdiff⟩
  have ha_per : Function.IsEventuallyPeriodicSeq a :=
    ((hasPropertyA_iff_forall_isExpansionFrom hF hπ hΓ).mp hA x 0 a ha_exp).mp
      (Eq.mpr (isRational_def P x) ⟨x₀_int.1, rfl⟩)
  let g_shift : ℕ → Fin h → LaurentSeries k := fun n j ↦
    HahnSeries.single (-m) (1 : k) * g_coord (a n) j
  have hg_shift_ord : ∀ (n : ℕ) (j : Fin h), 0 ≤ (g_shift n j).order := by
    intro n j; dsimp only [g_shift]
    rcases eq_or_ne (g_coord (a n) j) 0 with hj0 | hjne
    · simp [hj0]
    · have hne1 : (HahnSeries.single (-m) (1 : k) : LaurentSeries k) ≠ 0 := by simp
      rw [HahnSeries.order_mul hne1 hjne, HahnSeries.order_single one_ne_zero]
      have := hm_le (ha_mem n) j hjne; omega
  have hc_shift_int : ∀ (n : ℕ) (j : Fin h),
      laurentPiEmbedding P hπ (g_shift n j) ∈ P.completionPlace.integers := by
    intro n j; rw [P.completionPlace.mem_integers_iff_ord_nonneg, ord_laurentPiEmbedding P hπ]
    exact mul_nonneg (hg_shift_ord n j) hπ.le
  have hc_shift_adj : ∀ (n : ℕ) (j : Fin h),
      laurentPiEmbedding P hπ (g_shift n j) ∈
        IntermediateField.adjoin k ({π} : Set P.Completion) := by
    intro n j
    let hKπ := IntermediateField.adjoin k ({π} : Set P.Completion)
    have hπ_mem : π ∈ hKπ := IntermediateField.subset_adjoin k _ (Set.mem_singleton π)
    have h1 : laurentPiEmbedding P hπ (g_shift n j) =
        π ^ (-m) * laurentPiEmbedding P hπ (g_coord (a n) j) := by
      dsimp only [g_shift]; simp only [map_mul, laurentPiEmbedding_single, RingHom.map_one, one_mul]
    rw [h1]
    refine hKπ.mul_mem (hKπ.toSubfield.zpow_mem hπ_mem (-m)) ?_
    rw [hg_coord_eq (ha_mem n) j]
    let M : IntermediateField k F :=
      (hKπ.toSubfield.comap P.completionEmbedding.toRingHom).toIntermediateField fun c ↦ by
        change P.completionEmbedding (algebraMap k F c) ∈ hKπ
        rw [P.completionEmbedding.commutes]; exact hKπ.algebraMap_mem c
    have hπ₀M : π₀ ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_singleton π)
    exact (IntermediateField.adjoin_simple_le_iff.mpr hπ₀M) (bF.repr (γ_F (a n) (ha_mem n)) j).2
  have hex_S' : ∀ j : Fin h, ∃ S' : P.Completion,
      S' ∈ IntermediateField.adjoin k ({π} : Set P.Completion) ∧
      ∀ N : ℕ, S' - ∑ n ∈ Finset.range N, laurentPiEmbedding P hπ (g_shift n j) * π ^ (n : ℤ) ∈
        P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
    intro j
    obtain ⟨S', hS'_filt, -⟩ := existsUnique_series_limit_rat hπ (fun n ↦ hc_shift_int n j)
    refine ⟨S', series_mem_adjoin_of_eventuallyPeriodic hπ (fun n ↦ hc_shift_int n j)
      (hc_shift_adj · j)
      (ha_per.comp fun y ↦ laurentPiEmbedding P hπ (HahnSeries.single (-m) 1 * g_coord y j))
      hS'_filt, hS'_filt⟩
  choose S' hS'_adj hS'_filt using hex_S'
  have hx_recon : π ^ (-m) * x = ∑ j : Fin h, S' j * P.completionEmbedding (β₀ j : F) := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_rat hπ fun N ↦ ?_)
    have hxN := isExpansionFrom_sub_sum_mem hπ hΓ.subset_integers ha_exp N
    rw [zero_add] at hxN
    have hπm := P.completionPlace.mem_filtration_ord (π ^ (-m))
    rw [P.completionPlace.ord_zpow] at hπm
    have hmul := P.completionPlace.mul_mem_filtration hπm hxN
    rw [show (-m) * P.completionPlace.ord π + (N : ℤ) * P.completionPlace.ord π =
      (N : ℤ) * P.completionPlace.ord π + (-m) * P.completionPlace.ord π by ring] at hmul
    have hm_nonneg : (0 : ℤ) ≤ -m := by omega
    have hanti : P.completionPlace.filtration
        ((N : ℤ) * P.completionPlace.ord π + (-m) * P.completionPlace.ord π) ≤
        P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) :=
      P.completionPlace.filtration_antitone (le_add_of_nonneg_right (mul_nonneg hm_nonneg hπ.le))
    have hterm_eq : π ^ (-m) * ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) =
        ∑ j : Fin h, (∑ n ∈ Finset.range N,
          laurentPiEmbedding P hπ (g_shift n j) * π ^ (n : ℤ)) *
          P.completionEmbedding (β₀ j : F) := by
      rw [Finset.mul_sum]
      have h1 : ∀ n ∈ Finset.range N, π ^ (-m) * (a n * π ^ (n : ℤ)) =
          ∑ j : Fin h, (laurentPiEmbedding P hπ (g_shift n j) * π ^ (n : ℤ)) *
            P.completionEmbedding (β₀ j : F) := fun n _ ↦ by
        rw [hγ_expand (ha_mem n), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [g_shift]
        simp only [map_mul, laurentPiEmbedding_single, RingHom.map_one, one_mul]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    have hdiff_j : (∑ j : Fin h, S' j * P.completionEmbedding (β₀ j : F)) -
        π ^ (-m) * ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) ∈
          P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
      rw [hterm_eq, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [← sub_mul]
      have hmj := P.completionPlace.mul_mem_filtration (hS'_filt j N)
        (P.completionPlace.mem_filtration_zero_iff.mpr (P.completionIntegersEmbedding (β₀ j)).2)
      rw [add_zero, P.completionIntegersEmbedding_apply] at hmj
      exact hmj
    have hcomb : π ^ (-m) * x - ∑ j : Fin h, S' j * P.completionEmbedding (β₀ j : F) =
        (π ^ (-m) * (x - ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ))) -
          ((∑ j : Fin h, S' j * P.completionEmbedding (β₀ j : F)) -
            π ^ (-m) * ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ)) := by
      rw [mul_sub]; ring
    rw [hcomb]
    simp only [zero_add] at hmul
    exact (P.completionPlace.filtration _).sub_mem (hanti hmul) hdiff_j
  have hex_S'F : ∀ j : Fin h, ∃ s : k⟮π₀⟯, P.completionEmbedding s.1 = S' j := by
    intro j
    have himg : IntermediateField.adjoin k ({π} : Set P.Completion) =
        (IntermediateField.adjoin k ({π₀} : Set F)).map P.completionEmbedding := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
    obtain ⟨s, hs_mem, hs_eq⟩ := himg ▸ hS'_adj j
    exact ⟨⟨s, hs_mem⟩, hs_eq⟩
  choose sF hsF using hex_S'F
  have hsF_eq : ∀ j : Fin h, (sF j).1 = π₀ ^ (-m) * algebraMap k F (x_coord j) := by
    have hF_eq : π₀ ^ (-m) * x₀_int.1 = ∑ j : Fin h, (sF j).1 * (β₀ j : F) := by
      apply P.completionEmbedding.injective
      rw [map_mul, map_zpow₀, map_sum]
      simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hsF]
      exact hx_recon
    have hx₀_exp : π₀ ^ (-m) * x₀_int.1 =
        ∑ j : Fin h, (π₀ ^ (-m) * algebraMap k F (x_coord j)) * (β₀ j : F) := by
      dsimp only [x₀_int]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hzero : ∑ j : Fin h,
        ((sF j - ⟨π₀ ^ (-m) * algebraMap k F (x_coord j),
          (k⟮π₀⟯).mul_mem
            ((k⟮π₀⟯).toSubfield.zpow_mem (IntermediateField.mem_adjoin_simple_self k π₀) (-m))
            ((k⟮π₀⟯).algebraMap_mem (x_coord j))⟩ : k⟮π₀⟯)) • (β₀ j : F) = 0 := by
      have hsub := sub_eq_zero.mpr (hF_eq.symm.trans hx₀_exp)
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((sF j).1 - π₀ ^ (-m) * algebraMap k F (x_coord j)) * (β₀ j : F) = _
      rw [sub_mul]
    have hzero' : ∑ j : Fin h,
        ((sF j - ⟨π₀ ^ (-m) * algebraMap k F (x_coord j),
          (k⟮π₀⟯).mul_mem
            ((k⟮π₀⟯).toSubfield.zpow_mem (IntermediateField.mem_adjoin_simple_self k π₀) (-m))
            ((k⟮π₀⟯).algebraMap_mem (x_coord j))⟩ : k⟮π₀⟯)) • bF j = 0 := by
      convert hzero using 2
      congr 1; exact Module.Basis.mk_apply _ _ _
    have hcoeff0 := Fintype.linearIndependent_iff.mp bF.linearIndependent _ hzero'
    intro j; exact sub_eq_zero.mp (congrArg Subtype.val (hcoeff0 j))
  have hmod_pi : ∀ j : Fin h,
      S' j - algebraMap k P.Completion (b_coeff j) ∈
        P.completionPlace.filtration (P.completionPlace.ord π) := by
    intro j
    have h1 := hS'_filt j 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zpow_zero,
      mul_one, Nat.cast_one] at h1
    rw [one_mul] at h1
    have hg0_eq : g_shift 0 j = HahnSeries.single (-m) 1 * g_coord γ' j := by
      dsimp only [g_shift]; rw [ha0]
    have hg0_split : laurentPiEmbedding P hπ (g_shift 0 j) -
        algebraMap k P.Completion (b_coeff j) ∈
          P.completionPlace.filtration (P.completionPlace.ord π) := by
      let h0 : PowerSeries k := PowerSeries.mk fun n : ℕ ↦ (g_coord γ' j).coeff (m + n)
      let h0_tail : PowerSeries k := PowerSeries.mk fun n : ℕ ↦ PowerSeries.coeff (n + 1) h0
      have h0_eq : g_shift 0 j = (h0 : LaurentSeries k) := by
        rw [hg0_eq]; ext z; rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
        split_ifs with hz
        · rcases eq_or_ne (g_coord γ' j) 0 with hj0 | hjne
          · simp [hj0]
          · exact HahnSeries.coeff_eq_zero_of_lt_order
              (lt_of_lt_of_le (by omega) (hm_le hγ'_mem j hjne))
        · have hnn : 0 ≤ z := not_lt.mp hz
          rw [PowerSeries.coeff_mk]
          congr 1; omega
      have hc0 : PowerSeries.constantCoeff h0 = b_coeff j := by simp [h0, b_coeff]
      have hdiv : h0 = PowerSeries.C (b_coeff j) + PowerSeries.X * h0_tail := by
        ext n; cases n <;> simp [h0_tail, hc0]
      rw [h0_eq, laurentPiEmbedding_coe_powerSeries, hdiv, map_add, map_mul,
        ← PowerSeries.algebraMap_eq, AlgHom.commutes, powerSeriesPiEmbedding_X, add_sub_cancel_left]
      have hmul := P.completionPlace.mul_mem_filtration (P.completionPlace.mem_filtration_ord π)
        (P.completionPlace.mem_filtration_zero_iff.mpr
          (powerSeriesPiEmbedding_mem_integers P hπ h0_tail))
      rwa [add_zero] at hmul
    convert (P.completionPlace.filtration _).add_mem h1 hg0_split using 1; ring
  have hS'_eq : ∀ j : Fin h, S' j = π ^ (-m) * algebraMap k P.Completion (x_coord j) := fun j ↦ by
    rw [← hsF j, hsF_eq j, map_mul, map_zpow₀, P.completionEmbedding.commutes]
  rcases lt_or_eq_of_le hm_nonpos with hm_lt | hm_eq
  · have hS'j₀_filt : S' j₀ ∈ P.completionPlace.filtration (P.completionPlace.ord π) := by
      rw [hS'_eq j₀]
      rcases eq_or_ne (x_coord j₀) 0 with hx0 | hxne
      · simp [hx0]
      · have hord : P.completionPlace.ord
            (π ^ (-m) * algebraMap k P.Completion (x_coord j₀)) =
            (-m) * P.completionPlace.ord π := by
          rw [P.completionPlace.ord_mul (zpow_ne_zero _ hπ0) ((map_ne_zero_iff _
            (algebraMap k P.Completion).injective).mpr hxne), P.completionPlace.ord_zpow,
            P.completionPlace.ord_algebraMap, add_zero]
        refine (P.completionPlace.mem_filtration_iff_le_ord
          (mul_ne_zero (zpow_ne_zero _ hπ0) ((map_ne_zero_iff _
            (algebraMap k P.Completion).injective).mpr hxne))).mpr ?_
        rw [hord]
        have hm1 : (1 : ℤ) ≤ -m := by omega
        exact le_mul_of_one_le_left hπ.le hm1
    have hbj₀_filt : algebraMap k P.Completion (b_coeff j₀) ∈
        P.completionPlace.filtration (P.completionPlace.ord π) := by
      convert (P.completionPlace.filtration _).sub_mem hS'j₀_filt (hmod_pi j₀) using 1; ring
    have hord_b := (P.completionPlace.mem_filtration_iff_le_ord
      ((map_ne_zero_iff _ (algebraMap k P.Completion).injective).mpr hb_j₀_ne)).mp hbj₀_filt
    rw [P.completionPlace.ord_algebraMap] at hord_b; omega
  · apply hx_ne_b; ext j
    have hdiff_j := hmod_pi j
    rw [hS'_eq j, hm_eq, neg_zero, zpow_zero, one_mul, ← map_sub] at hdiff_j
    by_contra hne
    have hord := (P.completionPlace.mem_filtration_iff_le_ord
      ((map_ne_zero_iff _ (algebraMap k P.Completion).injective).mpr (sub_ne_zero.mpr hne))).mp
      hdiff_j
    rw [P.completionPlace.ord_algebraMap] at hord; omega

/-- If `π = P.completionEmbedding π₀` with `0 < P.ord π₀`, `[F : k(π₀)] = [P.Completion : k((π))]`,
and `α₀ : ι → P.integers` reduces to a `k`-basis of `P.integers / π₀ P.integers`, then the
`k`-linear span `Γ` of `α₀` in `P.Completion` is a complete residue system modulo `π` with
Property A. -/
theorem hasPropertyA_of_range_basis (hF : IsFunctionField k F)
    {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    {ι : Type*} [Fintype ι] {α₀ : ι → P.integers}
    (hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i))
    (hsp₀ : Submodule.span k (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) = ⊤)
    (heq : Module.finrank k⟮π₀⟯ F =
      Module.finrank (laurentSubfield P (P.ord_completionEmbedding π₀ ▸ hπ₀)) P.Completion) :
    let Γ : Set P.Completion := Set.range fun c : ι → k ↦
      ∑ i : ι, algebraMap k P.Completion (c i) * P.completionEmbedding (α₀ i).1
    IsCompleteResidueSystem P Γ (P.completionEmbedding π₀) ∧
      HasPropertyA P Γ (P.completionEmbedding π₀) := by
  intro Γ
  classical
  let π : P.Completion := P.completionEmbedding π₀
  have hπ : 0 < P.completionPlace.ord π := by rwa [P.ord_completionEmbedding]
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  let α : ι → P.completionPlace.integers := fun i ↦ P.completionIntegersEmbedding (α₀ i)
  have hli_c : LinearIndependent k fun i ↦ residueMkCompletion P π (α i) :=
    linearIndependent_residueMkCompletion_of_integers P hπ₀ hli₀
  have hsp_c : Submodule.span k (Set.range fun i ↦ residueMkCompletion P π (α i)) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨u, rfl⟩ := residueMkCompletion_surjective π q
    let eQ := P.completionFiltrationQuotientEquiv 0 (P.ord π₀)
    obtain ⟨q₀, hq₀⟩ := eQ.surjective
      (Submodule.Quotient.mk ⟨u.1, P.completionPlace.mem_filtration_zero_iff.mpr u.2⟩)
    have hq₀_mem : q₀ ∈ Submodule.span k (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) :=
      hsp₀ ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hq₀_mem
    let s₀ : P.integers :=
      ∑ i : ι, ⟨algebraMap k F (c i), P.algebraMap_mem_integers _⟩ * α₀ i
    have heQ_s₀ : eQ (residueMkIntegers P π₀ s₀) =
        Submodule.Quotient.mk ⟨u.1, P.completionPlace.mem_filtration_zero_iff.mpr u.2⟩ := by
      rw [← hq₀, ← hc, residueMkIntegers_sum]
    have hdiff_s₀ : P.completionEmbedding (s₀ : F) - (u : P.Completion) ∈
        P.completionPlace.filtration (P.ord π₀) :=
      sub_mem_filtration_of_quotientEquiv_residueMkIntegers heQ_s₀
    have hsum_eq : ∑ i : ι, c i • residueMkCompletion P π (α i) =
        residueMkCompletion P π u := by
      rw [residueMkCompletion_sum]
      have hsub0 : residueMkCompletion P π
          ((∑ i : ι, ⟨algebraMap k P.Completion (c i),
            P.completionPlace.algebraMap_mem_integers _⟩ * α i) - u) = 0 := by
        rw [residueMkCompletion_eq_zero_iff P hπ, exists_mem_integers_mul_eq_iff_mem_filtration hπ]
        have hcoe_eq : ((∑ i : ι, ⟨algebraMap k P.Completion (c i),
            P.completionPlace.algebraMap_mem_integers _⟩ * α i : P.completionPlace.integers) :
            P.Completion) = P.completionEmbedding (s₀ : F) := by
          simp [s₀, α, map_sum, map_mul, P.completionEmbedding.commutes]
        change ((∑ i : ι, ⟨algebraMap k P.Completion (c i),
          P.completionPlace.algebraMap_mem_integers _⟩ * α i : P.completionPlace.integers) :
          P.Completion) - (u : P.Completion) ∈
          P.completionPlace.filtration (P.completionPlace.ord π)
        rw [hcoe_eq, P.ord_completionEmbedding]
        exact hdiff_s₀
      rw [residueMkCompletion_sub] at hsub0
      exact sub_eq_zero.mp hsub0
    rw [← hsum_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  let elem : (ι → k) → P.Completion := fun c ↦
    ∑ i : ι, algebraMap k P.Completion (c i) * (α i : P.Completion)
  have helem_eq : ∀ c : ι → k,
      elem c = ∑ i : ι, algebraMap k P.Completion (c i) * P.completionEmbedding (α₀ i).1 :=
    fun c ↦ by simp [elem, α, P.completionIntegersEmbedding_apply]
  have helem_mem : ∀ c : ι → k, elem c ∈ Γ := fun c ↦ ⟨c, (helem_eq c).symm⟩
  have helem_int : ∀ c : ι → k, elem c ∈ P.completionPlace.integers := fun c ↦
    P.completionPlace.mem_filtration_zero_iff.mp (Submodule.sum_mem _ fun i _ ↦
      P.completionPlace.mem_filtration_zero_iff.mpr
        (mul_mem (P.completionPlace.algebraMap_mem_integers _) (α i).2))
  have helem_inj : Function.Injective elem := by
    intro c₁ c₂ h12; ext i
    have h0 : elem (c₁ - c₂) = 0 := by
      dsimp only [elem]; simp_rw [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h12
    have hq0 : ∑ j : ι, (c₁ j - c₂ j) • residueMkCompletion P π (α j) = 0 := by
      have hq : ∑ j : ι, (c₁ j - c₂ j) • residueMkCompletion P π (α j) =
          residueMkCompletion P π ⟨elem (c₁ - c₂), helem_int _⟩ := by
        rw [residueMkCompletion_sum]; congr 1; apply Subtype.ext
        simp [elem]
      have hsub0 : (⟨elem (c₁ - c₂), helem_int _⟩ : P.completionPlace.integers) = 0 :=
        Subtype.ext h0
      rw [hq, hsub0, residueMkCompletion_zero]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_c _ hq0 i)
  have hzero_mem : (0 : P.Completion) ∈ Γ := ⟨0, by simp⟩
  have hΓ_crs : IsCompleteResidueSystem P Γ π := by
    rw [isCompleteResidueSystem_def]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨c, rfl⟩; dsimp only; rw [← helem_eq c]; exact helem_int c
    · have hmem : residueMkCompletion P π ⟨x, hx⟩ ∈
          Submodule.span k (Set.range fun i ↦ residueMkCompletion P π (α i)) :=
        hsp_c ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
      have hdiff0 : residueMkCompletion P π (⟨x, hx⟩ - ⟨elem c, helem_int c⟩) = 0 := by
        have hlin : residueMkCompletion P π ⟨elem c, helem_int c⟩ =
            ∑ i : ι, c i • residueMkCompletion P π (α i) := by
          rw [residueMkCompletion_sum]; congr 1; apply Subtype.ext
          simp [elem]
        rw [residueMkCompletion_sub, hlin, hc, sub_self]
      obtain ⟨u, hu, hdiff⟩ := (residueMkCompletion_eq_zero_iff P hπ _).mp hdiff0
      refine ⟨elem c, ⟨helem_mem c, u, hu, hdiff⟩, ?_⟩
      rintro _ ⟨⟨c', hc'⟩, u', hu', hdiff'⟩
      dsimp only at hc'
      rw [← helem_eq c'] at hc'
      subst hc'
      congr 1
      have hsub : residueMkCompletion P π ⟨elem (c' - c), helem_int _⟩ = 0 := by
        rw [residueMkCompletion_eq_zero_iff P hπ]
        refine ⟨u - u', sub_mem hu hu', ?_⟩
        change x - elem c = π * u at hdiff
        have hce : (⟨elem (c' - c), helem_int _⟩ : P.completionPlace.integers).1 =
            elem c' - elem c := by
          change elem (c' - c) = elem c' - elem c
          dsimp only [elem]; simp_rw [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
        rw [hce]; linear_combination hdiff - hdiff'
      have hq0 : ∑ i : ι, (c' i - c i) • residueMkCompletion P π (α i) = 0 := by
        rw [← hsub, residueMkCompletion_sum]; congr 1; apply Subtype.ext
        simp [elem]
      exact funext fun i ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_c _ hq0 i)
  have hΓ_crs_uniq := (Eq.mp (isCompleteResidueSystem_def P Γ π) hΓ_crs).2
  refine ⟨hΓ_crs, ?_⟩
  let bL : Module.Basis ι (laurentSubfield P hπ) P.Completion :=
    Module.Basis.mk (linearIndependent_laurentPiEmbedding P hπ hli_c)
      (span_laurentPiEmbedding_eq_top P hπ hsp_c).ge
  have hbL_apply : ∀ i : ι, bL i = (α i : P.Completion) := fun i ↦ Module.Basis.mk_apply _ _ i
  have htr : Transcendental k π₀ := P.transcendental_of_ord_ne_zero hπ₀.ne'
  have : FiniteDimensional k⟮π₀⟯ F := hF.finiteDimensional_adjoin htr
  have hli_F : LinearIndependent k⟮π₀⟯ fun i ↦ (α₀ i : F) :=
    linearIndependent_adjoin_of_residue P hπ₀ hli₀
  have hcard_F : Fintype.card ι = Module.finrank k⟮π₀⟯ F := by
    rw [heq, Module.finrank_eq_card_basis bL]
  have : Nonempty ι := Fintype.card_pos_iff.mp
    (by have := Module.finrank_pos (R := k⟮π₀⟯) (M := F); omega)
  let bF : Module.Basis ι k⟮π₀⟯ F :=
    Module.Basis.mk hli_F (hli_F.span_eq_top_of_card_eq_finrank hcard_F).ge
  have hbF_apply : ∀ i : ι, bF i = (α₀ i : F) := fun i ↦ Module.Basis.mk_apply _ _ i
  let Kπ := IntermediateField.adjoin k ({π} : Set P.Completion)
  have himg_Kπ : Kπ = (k⟮π₀⟯).map P.completionEmbedding := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  have hper_of_exp : ∀ (x : P.Completion) (m : ℤ) (a : ℕ → P.Completion),
      IsExpansionFrom P Γ π m x a →
        (Function.IsEventuallyPeriodicSeq (expansionSeq P Γ π x) ↔
          Function.IsEventuallyPeriodicSeq a) := by
    intro x m a ha_exp
    have ha_mem : ∀ n : ℕ, a n ∈ Γ :=
      ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ_crs.subset_integers).mp ha_exp).1
    by_cases hex_nz : ∃ n : ℕ, a n ≠ 0
    · let k₀ : ℕ := Nat.find hex_nz
      have hk₀_ne : a k₀ ≠ 0 := Nat.find_spec hex_nz
      have hk₀_lt : ∀ n < k₀, a n = 0 := fun n hn ↦ not_ne_iff.mp (Nat.find_min hex_nz hn)
      have hak₀_nfilt : a k₀ ∉ P.completionPlace.filtration (P.completionPlace.ord π) := by
        intro hfilt
        obtain ⟨u, hu, hdiff⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr hfilt
        exact hk₀_ne ((hΓ_crs_uniq 0 (zero_mem _)).unique
          ⟨ha_mem k₀, -u, neg_mem hu, by linear_combination -hdiff⟩
          ⟨hzero_mem, 0, zero_mem _, by simp⟩)
      have hshift_exp : IsExpansionFrom P Γ π (m + (k₀ : ℤ)) x (fun j ↦ a (k₀ + j)) := by
        rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ_crs.subset_integers]
        refine ⟨fun j ↦ ha_mem (k₀ + j), fun N ↦ ?_⟩
        have hpref : ∑ n ∈ Finset.range (k₀ + N), a n * π ^ (m + (n : ℤ)) =
            ∑ j ∈ Finset.range N, a (k₀ + j) * π ^ (m + (k₀ : ℤ) + (j : ℤ)) := by
          rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right k₀ N)]
          have h0 : ∑ n ∈ Finset.range k₀, a n * π ^ (m + (n : ℤ)) = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by rw [hk₀_lt n (Finset.mem_range.mp hn), zero_mul]
          rw [h0, zero_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2; push_cast; ring
        have hN := isExpansionFrom_sub_sum_mem hπ hΓ_crs.subset_integers ha_exp (k₀ + N)
        rw [hpref, show m + ((k₀ + N : ℕ) : ℤ) = m + (k₀ : ℤ) + (N : ℤ) by push_cast; ring] at hN
        exact hN
      have hx_ne : x ≠ 0 := by
        rintro rfl
        have h1 := isExpansionFrom_sub_sum_mem hπ hΓ_crs.subset_integers hshift_exp 1
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, zero_sub,
          Nat.cast_one] at h1
        have hpos : a k₀ * π ^ (m + (k₀ : ℤ)) ∈
            P.completionPlace.filtration ((m + (k₀ : ℤ) + 1) * P.completionPlace.ord π) := by
          simpa only [neg_neg] using
            (P.completionPlace.filtration ((m + (k₀ : ℤ) + 1) * P.completionPlace.ord π)).neg_mem h1
        have hmul := P.completionPlace.mul_mem_filtration hpos
          (P.completionPlace.mem_filtration_ord (π ^ (-(m + (k₀ : ℤ)))))
        rw [P.completionPlace.ord_zpow, mul_assoc (a k₀), ← zpow_add₀ hπ0, add_neg_cancel,
          zpow_zero, mul_one] at hmul
        have hord_eq : (m + (k₀ : ℤ) + 1) * P.completionPlace.ord π +
            -(m + (k₀ : ℤ)) * P.completionPlace.ord π = P.completionPlace.ord π := by ring
        rw [hord_eq] at hmul
        exact hak₀_nfilt hmul
      have hseq_eq : expansionSeq P Γ π x = fun j ↦ a (k₀ + j) :=
        ((expansionStart_and_expansionSeq_unique hπ hΓ_crs hx_ne).mp
          ⟨hshift_exp, hak₀_nfilt⟩).2.symm
      rw [hseq_eq]
      exact isEventuallyPeriodicSeq_shift_iff k₀ a
    · push Not at hex_nz
      have hx0 : x = 0 := by
        refine eq_zero_of_forall_mem_filtration_rat hπ fun N ↦ ?_
        have hN := isExpansionFrom_sub_sum_mem hπ hΓ_crs.subset_integers ha_exp (N + (-m).toNat)
        have hsum0 : ∑ n ∈ Finset.range (N + (-m).toNat), a n * π ^ (m + (n : ℤ)) = 0 :=
          Finset.sum_eq_zero fun n _ ↦ by rw [hex_nz n, zero_mul]
        rw [hsum0, sub_zero] at hN
        exact P.completionPlace.filtration_antitone
          (mul_le_mul_of_nonneg_right (by omega) hπ.le) hN
      have hseq0 : expansionSeq P Γ π x = 0 := by
        rw [hx0, expansionSeq_def, expansionStart_def, ite_eq_left rfl]
        symm
        refine eq_expansionSeqFrom_of_isExpansionFrom hπ hΓ_crs ?_
        rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ_crs.subset_integers]
        exact ⟨fun _ ↦ hzero_mem, fun N ↦ by simp⟩
      have ha0_eq : a = 0 := funext hex_nz
      rw [hseq0, ha0_eq]
  rw [hasPropertyA_iff_forall_isExpansionFrom hF hπ hΓ_crs]
  intro x m_in a_in ha_in
  rw [← hper_of_exp x m_in a_in ha_in]
  choose xi hxi using fun i : ι ↦ (mem_laurentSubfield_iff P hπ).mp (bL.repr x i).2
  let m : ℤ := if hne : (Finset.univ.filter fun i : ι ↦ xi i ≠ 0).Nonempty then
    (Finset.univ.filter fun i : ι ↦ xi i ≠ 0).inf' hne fun i ↦ (xi i).order else 0
  have hm_le : ∀ i : ι, ∀ n < m, (xi i).coeff n = 0 := by
    intro i n hn
    rcases eq_or_ne (xi i) 0 with h0 | hne_i
    · simp [h0]
    · have hmem : i ∈ Finset.univ.filter fun i : ι ↦ xi i ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
      have hne : (Finset.univ.filter fun i : ι ↦ xi i ≠ 0).Nonempty := ⟨i, hmem⟩
      have hle : m ≤ (xi i).order := by
        dsimp only [m]; rw [dite_eq_left hne]; exact Finset.inf'_le _ hmem
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hle)
  let c_seq : ℕ → ι → k := fun n i ↦ (xi i).coeff (m + n)
  let a : ℕ → P.Completion := fun n ↦ elem (c_seq n)
  have ha_exp : IsExpansionFrom P Γ π m x a := by
    rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ_crs.subset_integers]
    refine ⟨fun n ↦ helem_mem (c_seq n), fun N ↦ ?_⟩
    have hx_sum : x = ∑ i : ι, laurentPiEmbedding P hπ (xi i) * (α i : P.Completion) := by
      conv_lhs => rw [← bL.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hxi i, Algebra.smul_def, hbL_apply]; rfl
    have ha_sum : ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) =
        ∑ i : ι, (∑ n ∈ Finset.range N,
          algebraMap k P.Completion (c_seq n i) * π ^ (m + (n : ℤ))) * (α i : P.Completion) := by
      dsimp only [a, elem]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hx_sum, ha_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [← sub_mul]
    let tail_i : PowerSeries k := PowerSeries.mk fun r : ℕ ↦ (xi i).coeff (m + (N + r))
    have hxi_split : xi i =
        (∑ n ∈ Finset.range N, HahnSeries.single (m + (n : ℤ)) (c_seq n i)) +
          HahnSeries.single (m + (N : ℤ)) (1 : k) * (tail_i : LaurentSeries k) := by
      ext z; simp only [HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single,
        HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
      by_cases hz_lt : z < m + (N : ℤ)
      · have hneg : z - (m + (N : ℤ)) < 0 := sub_lt_zero.mpr hz_lt
        rw [ite_eq_left hneg, add_zero]
        by_cases hzm : z < m
        · rw [hm_le i z hzm, Finset.sum_eq_zero]; intro n _; rw [ite_eq_right (by omega)]
        · have hnn : 0 ≤ z - m := sub_nonneg.mpr (not_lt.mp hzm)
          let n₀ : ℕ := (z - m).toNat
          have hn₀_lt : n₀ < N := by dsimp [n₀]; omega
          have hn₀_eq : m + (n₀ : ℤ) = z := by dsimp [n₀]; omega
          symm
          refine Finset.sum_eq_single n₀ (fun n _ hne ↦ ite_eq_right (by omega))
            (fun hni ↦ (hni (Finset.mem_range.mpr hn₀_lt)).elim) |>.trans ?_
          rw [ite_eq_left hn₀_eq.symm]; dsimp only [c_seq]; rw [hn₀_eq]
      · have hnn : 0 ≤ z - (m + (N : ℤ)) := sub_nonneg.mpr (not_lt.mp hz_lt)
        rw [ite_eq_right (not_lt.mpr hnn), PowerSeries.coeff_mk,
          Int.natAbs_eq_iff.mpr (Or.inl (Int.ofNat_natAbs_of_nonneg hnn).symm)]
        conv_rhs =>
          lhs
          exact Finset.sum_eq_zero fun x hx ↦
            ite_eq_right (by have := Finset.mem_range.mp hx; omega)
        rw [zero_add]
        congr 1; rw [Int.ofNat_natAbs_of_nonneg hnn]; ring
    have hdiff_i : laurentPiEmbedding P hπ (xi i) -
        ∑ n ∈ Finset.range N, algebraMap k P.Completion (c_seq n i) * π ^ (m + (n : ℤ)) =
        powerSeriesPiEmbedding P hπ tail_i * π ^ (m + (N : ℤ)) := by
      conv_lhs => rw [hxi_split, map_add, map_sum, map_mul, laurentPiEmbedding_single,
        laurentPiEmbedding_coe_powerSeries, RingHom.map_one, one_mul]
      have hs : ∑ n ∈ Finset.range N,
          laurentPiEmbedding P hπ (HahnSeries.single (m + (n : ℤ)) (c_seq n i)) =
          ∑ n ∈ Finset.range N, algebraMap k P.Completion (c_seq n i) * π ^ (m + (n : ℤ)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [laurentPiEmbedding_single]
      rw [hs, add_sub_cancel_left, mul_comm]
    rw [hdiff_i, mul_assoc, mul_comm (π ^ (m + (N : ℤ)))]
    have hmul := P.completionPlace.mul_mem_filtration
      (term_mem_filtration_rat (π := π) (powerSeriesPiEmbedding_mem_integers P hπ tail_i)
        (m + (N : ℤ)))
      (P.completionPlace.mem_filtration_zero_iff.mpr (α i).2)
    rw [add_zero, mul_assoc, mul_comm (π ^ (m + (N : ℤ)))] at hmul
    exact hmul
  rw [hper_of_exp x m a ha_exp]
  have ha_coords_iff : Function.IsEventuallyPeriodicSeq a ↔
      ∀ i : ι, Function.IsEventuallyPeriodicSeq (fun n ↦ c_seq n i) := by
    constructor
    · intro ha_per i
      have hcomp := ha_per.comp fun y ↦ Function.invFun elem y i
      have hfun : ((fun y ↦ Function.invFun elem y i) ∘ a) = fun n ↦ c_seq n i := by
        ext n
        exact congrFun (Function.leftInverse_invFun helem_inj (c_seq n)) i
      rwa [hfun] at hcomp
    · intro hc_per
      exact isEventuallyPeriodicSeq_finset_sum Finset.univ
        (fun n i ↦ algebraMap k P.Completion (c_seq n i) * (α i : P.Completion))
        (fun i _ ↦ (hc_per i).comp fun u ↦ algebraMap k P.Completion u * (α i : P.Completion))
  rw [ha_coords_iff]
  have hrat_xi_iff : (∀ i : ι, Function.IsEventuallyPeriodicSeq (fun n ↦ c_seq n i)) ↔
      ∀ i : ι, LaurentSeries.IsRational (xi i) :=
    forall_congr' fun i ↦ (LaurentSeries.isRational_iff_isEventuallyPeriodicSeq_coeff_from
      (hm_le i)).symm
  rw [hrat_xi_iff]
  have hmem_Kπ_iff : (∀ i : ι, LaurentSeries.IsRational (xi i)) ↔
      ∀ i : ι, (bL.repr x i : P.Completion) ∈ Kπ :=
    forall_congr' fun i ↦ by
      rw [← hxi i, laurentPiEmbedding_mem_adjoin_iff P hπ]
  rw [hmem_Kπ_iff, isRational_def]
  constructor
  · rintro ⟨x₀, rfl⟩ i
    have hx₀_sum : x₀ = ∑ j : ι, (bF.repr x₀ j).1 * (α₀ j : F) := by
      conv_lhs => rw [← bF.sum_repr x₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, hbF_apply]; rfl
    have hzero : ∑ j : ι,
        (bL.repr (P.completionEmbedding x₀) j - ⟨P.completionEmbedding (bF.repr x₀ j).1, by
          let M : IntermediateField k F :=
            ((laurentSubfield P hπ).toSubfield.comap P.completionEmbedding.toRingHom
              ).toIntermediateField fun c ↦ by
                change P.completionEmbedding (algebraMap k F c) ∈ laurentSubfield P hπ
                rw [P.completionEmbedding.commutes]
                exact (laurentSubfield P hπ).algebraMap_mem c
          have hπ₀M : π₀ ∈ M := adjoin_le_laurentSubfield P hπ
            (IntermediateField.subset_adjoin k ({π} : Set P.Completion) (Set.mem_singleton π))
          exact (IntermediateField.adjoin_simple_le_iff.mpr hπ₀M) (bF.repr x₀ j).2⟩ :
          laurentSubfield P hπ) • bL j = 0 := by
      have hsub : P.completionEmbedding x₀ -
          ∑ j : ι, P.completionEmbedding (bF.repr x₀ j).1 * (α j : P.Completion) = 0 := by
        conv_lhs => lhs; rw [hx₀_sum, map_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [α, map_mul]
      conv_lhs at hsub => lhs; rw [← bL.sum_repr (P.completionEmbedding x₀)]
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul, Algebra.smul_def, Algebra.smul_def, hbL_apply]; rfl
    have hc0 := Fintype.linearIndependent_iff.mp bL.linearIndependent _ hzero i
    have hcoord_eq : (bL.repr (P.completionEmbedding x₀) i : P.Completion) =
        P.completionEmbedding (bF.repr x₀ i).1 :=
      sub_eq_zero.mp (congrArg Subtype.val hc0)
    rw [hcoord_eq]
    let M : IntermediateField k F :=
      (Kπ.toSubfield.comap P.completionEmbedding.toRingHom).toIntermediateField fun c ↦ by
        change P.completionEmbedding (algebraMap k F c) ∈ Kπ
        rw [P.completionEmbedding.commutes]; exact Kπ.algebraMap_mem c
    have hπ₀M : π₀ ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_singleton π)
    exact (IntermediateField.adjoin_simple_le_iff.mpr hπ₀M) (bF.repr x₀ i).2
  · intro hall
    have hex_s : ∀ i : ι, ∃ s : k⟮π₀⟯,
        P.completionEmbedding s.1 = (bL.repr x i : P.Completion) := by
      intro i
      obtain ⟨s, hs_mem, hs_eq⟩ := himg_Kπ ▸ hall i
      exact ⟨⟨s, hs_mem⟩, hs_eq⟩
    choose s hs using hex_s
    refine ⟨∑ i : ι, (s i).1 * (α₀ i : F), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← bL.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hs i, Algebra.smul_def, hbL_apply, P.completionIntegersEmbedding_apply]; rfl

/-- If `π = P.completionEmbedding π₀` with `0 < P.ord π₀`, `[F : k(π₀)] = [P.Completion : k((π))]`,
and `α₀ : Fin ((P.ord π₀).toNat * P.degree) → P.integers` has `k`-linearly independent reductions
modulo `π₀ P.integers`, then the `k`-linear span `Γ` of `α₀` in `P.Completion` is a complete
residue system modulo `π` with Property A. -/
theorem hasPropertyA_of_linearIndependent_card_eq (hF : IsFunctionField k F)
    {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    {α₀ : Fin ((P.ord π₀).toNat * P.degree) → P.integers}
    (hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i))
    (heq : Module.finrank k⟮π₀⟯ F =
      Module.finrank (laurentSubfield P (P.ord_completionEmbedding π₀ ▸ hπ₀)) P.Completion) :
    let Γ : Set P.Completion := Set.range fun c : Fin ((P.ord π₀).toNat * P.degree) → k ↦
      ∑ i, algebraMap k P.Completion (c i) * P.completionEmbedding (α₀ i).1
    IsCompleteResidueSystem P Γ (P.completionEmbedding π₀) ∧
      HasPropertyA P Γ (P.completionEmbedding π₀) := by
  have := P.finiteDimensional_residueField hF
  have : FiniteDimensional k (IntegersModPi P π₀) :=
    P.finiteDimensional_quotient_filtration 0 (P.ord π₀)
  have hpos : 0 < (P.ord π₀).toNat * P.degree :=
    Nat.mul_pos (Int.lt_toNat.mpr hπ₀) (P.one_le_degree_of_isFunctionField hF)
  have : Nonempty (Fin ((P.ord π₀).toNat * P.degree)) := Fin.pos_iff_nonempty.mp hpos
  have hsp₀ : Submodule.span k (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) = ⊤ :=
    hli₀.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_integersModPi P hF hπ₀])
  exact hasPropertyA_of_range_basis P hF hπ₀ hli₀ hsp₀ heq

end NecessityAndBaseSufficiency

end Place

end Papers.arxiv_2404_09175
