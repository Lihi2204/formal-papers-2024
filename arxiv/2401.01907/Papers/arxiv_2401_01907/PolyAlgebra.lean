module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, "On a version of the Problem B
   of Mahler involving derivatives", arXiv:2401.01907, https://arxiv.org/abs/2401.01907, DOI:
   https://doi.org/10.46298/cm.12784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01907.Defs
public import TauCeti.Analysis.Calculus.Deriv.Polynomial
public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.Analysis.Polynomial.Order
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Real Algebraic Polynomials, Preimage Finsets, and Multiplier Polynomials

This module develops polynomial algebra and basic sphere and norm bounds for the inductive
construction of entire functions with algebraic derivatives: polynomials with real algebraic
coefficients (`IsRealAlgPoly`), root-multiplicity preservation under iterated differentiation, the
finite preimage sets `preimageFinset`, the multiplier polynomials `nextMultiplierPoly`, and
positivity and avoidance bounds on complex spheres.

## Main definitions

* `Papers.arxiv_2401_01907.IsRealAlgPoly`: complex polynomials whose coefficients lie in
  `realAlgebraic`.
* `Papers.arxiv_2401_01907.preimageFinset`: the finite union `A_n` of preimages of
  `{algEnum 1, ..., algEnum (3 * n + 1)}` under `derivative^[j] f` for `0 ≤ j ≤ n`.
* `Papers.arxiv_2401_01907.nextMultiplierPoly`: the auxiliary multiplier polynomial `P_{n+1}`
  built from `P`, `(X - α_k)` for `2 ≤ k ≤ 3 * n + 1`, and `(X - y)^(deg f + n + 1)` for
  nonzero `y ∈ A_n`.
-/

public section

namespace Papers.arxiv_2401_01907

open Complex Polynomial Set

open scoped ComplexConjugate

/-! ### Polynomials with Real Algebraic Coefficients -/

/-- A complex polynomial has real algebraic coefficients (`P ∈ 𝔸[z]`). -/
def IsRealAlgPoly (P : ℂ[X]) : Prop :=
  ∀ k : ℕ, P.coeff k ∈ realAlgebraic

@[simp]
theorem isRealAlgPoly_iff {P : ℂ[X]} :
    IsRealAlgPoly P ↔ ∀ k : ℕ, P.coeff k ∈ realAlgebraic :=
  Iff.rfl

theorem isRealAlgPoly_coeff_mem_realAlgebraic {P : ℂ[X]} (hP : IsRealAlgPoly P) (k : ℕ) :
    P.coeff k ∈ realAlgebraic :=
  hP k

theorem isRealAlgPoly_coeff_mem_algebraicComplex {P : ℂ[X]} (hP : IsRealAlgPoly P) (k : ℕ) :
    P.coeff k ∈ algebraicComplex :=
  realAlgebraic_subset_algebraicComplex (hP k)

/-- A complex polynomial has real algebraic coefficients iff all its coefficients are algebraic
over `ℚ` and it is fixed under coefficientwise complex conjugation. -/
theorem isRealAlgPoly_iff_alg_and_map_conj {P : ℂ[X]} :
    IsRealAlgPoly P ↔
      (∀ k : ℕ, P.coeff k ∈ algebraicComplex) ∧ P.map (starRingEnd ℂ) = P := by
  simp only [isRealAlgPoly_iff, mem_realAlgebraic_iff, mem_algebraicComplex_iff]
  constructor
  · intro hP
    refine ⟨fun k ↦ (hP k).1, ?_⟩
    ext k
    rw [coeff_map]
    exact Complex.conj_eq_iff_im.mpr (hP k).2
  · rintro ⟨halg, hmap⟩ k
    refine ⟨halg k, ?_⟩
    have hk : starRingEnd ℂ (P.coeff k) = P.coeff k := by
      simpa [coeff_map] using congrArg (fun Q : ℂ[X] ↦ Q.coeff k) hmap
    exact Complex.conj_eq_iff_im.mp hk

theorem isRealAlgPoly_zero : IsRealAlgPoly 0 := by
  intro k
  simp

theorem isRealAlgPoly_one : IsRealAlgPoly 1 := by
  intro k
  rw [coeff_one]
  split_ifs <;> simp

theorem isRealAlgPoly_C_of_mem {a : ℂ} (ha : a ∈ realAlgebraic) : IsRealAlgPoly (C a) := by
  intro k
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact zero_mem_realAlgebraic

theorem isRealAlgPoly_C {a : ℂ} : IsRealAlgPoly (C a) ↔ a ∈ realAlgebraic :=
  ⟨fun h ↦ by simpa using h 0, isRealAlgPoly_C_of_mem⟩

theorem isRealAlgPoly_X : IsRealAlgPoly X := by
  intro k
  rw [coeff_X]
  split_ifs <;> simp

theorem isRealAlgPoly_neg {P : ℂ[X]} (hP : IsRealAlgPoly P) : IsRealAlgPoly (-P) := by
  intro k
  rw [coeff_neg]
  exact neg_mem_realAlgebraic (hP k)

theorem isRealAlgPoly_add {P Q : ℂ[X]} (hP : IsRealAlgPoly P) (hQ : IsRealAlgPoly Q) :
    IsRealAlgPoly (P + Q) := by
  intro k
  rw [coeff_add]
  exact add_mem_realAlgebraic (hP k) (hQ k)

theorem isRealAlgPoly_sub {P Q : ℂ[X]} (hP : IsRealAlgPoly P) (hQ : IsRealAlgPoly Q) :
    IsRealAlgPoly (P - Q) := by
  intro k
  rw [coeff_sub]
  exact sub_mem_realAlgebraic (hP k) (hQ k)

theorem isRealAlgPoly_mul {P Q : ℂ[X]} (hP : IsRealAlgPoly P) (hQ : IsRealAlgPoly Q) :
    IsRealAlgPoly (P * Q) := by
  classical
  intro k
  rw [coeff_mul]
  refine Finset.sum_induction (fun x : ℕ × ℕ ↦ P.coeff x.1 * Q.coeff x.2) (· ∈ realAlgebraic)
    (fun _ _ ha hb ↦ add_mem_realAlgebraic ha hb) zero_mem_realAlgebraic ?_
  intro x _
  exact mul_mem_realAlgebraic (hP x.1) (hQ x.2)

theorem isRealAlgPoly_pow {P : ℂ[X]} (hP : IsRealAlgPoly P) (n : ℕ) :
    IsRealAlgPoly (P ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isRealAlgPoly_one
  | succ n ih =>
    rw [pow_succ]
    exact isRealAlgPoly_mul ih hP

theorem isRealAlgPoly_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, IsRealAlgPoly (f i)) :
    IsRealAlgPoly (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsRealAlgPoly (fun _ _ ha hb ↦ isRealAlgPoly_mul ha hb)
    isRealAlgPoly_one hf

theorem isRealAlgPoly_derivative {P : ℂ[X]} (hP : IsRealAlgPoly P) :
    IsRealAlgPoly P.derivative := by
  intro k
  rw [coeff_derivative]
  have hnat : ((k : ℂ) + 1) ∈ realAlgebraic :=
    add_mem_realAlgebraic (by simpa using ratCast_mem_realAlgebraic k) one_mem_realAlgebraic
  exact mul_mem_realAlgebraic (hP (k + 1)) hnat

theorem isRealAlgPoly_derivative_iterate {P : ℂ[X]} (hP : IsRealAlgPoly P) (j : ℕ) :
    IsRealAlgPoly (derivative^[j] P) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact isRealAlgPoly_derivative ih

/-! ### Conjugation Symmetry and Linear Factor Products -/

/-- A polynomial fixed under coefficientwise complex conjugation commutes with conjugation on
evaluation. -/
theorem eval_conj_of_map_conj {P : ℂ[X]} (hP : P.map (starRingEnd ℂ) = P) (z : ℂ) :
    P.eval (conj z) = conj (P.eval z) := by
  have hev : (P.map (starRingEnd ℂ)).eval (conj z) = conj (P.eval z) := by
    rw [eval_map]
    exact P.eval₂_hom (starRingEnd ℂ) z
  rwa [hP] at hev

/-- A conjugation-invariant finite product of powers of linear factors `(X - C z) ^ e` is fixed
under coefficientwise complex conjugation. -/
theorem prod_X_sub_C_map_conj (S : Finset ℂ) (hS : ∀ z ∈ S, starRingEnd ℂ z ∈ S) (e : ℕ) :
    (∏ z ∈ S, (X - C z) ^ e).map (starRingEnd ℂ) = ∏ z ∈ S, (X - C z) ^ e := by
  rw [Polynomial.map_prod]
  refine Finset.prod_bij (fun z _ ↦ starRingEnd ℂ z) hS
    (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h)
    (fun z hz ↦ ⟨starRingEnd ℂ z, hS z hz, Complex.conj_conj z⟩) ?_
  intro z _
  simp [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

private lemma isAlgPoly_X_sub_C {z : ℂ} (hz : z ∈ algebraicComplex) (k : ℕ) :
    (X - C z).coeff k ∈ algebraicComplex := by
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs with h1 h0
  · omega
  · exact sub_mem_algebraicComplex one_mem_algebraicComplex zero_mem_algebraicComplex
  · exact sub_mem_algebraicComplex zero_mem_algebraicComplex hz
  · exact sub_mem_algebraicComplex zero_mem_algebraicComplex zero_mem_algebraicComplex

private lemma isAlgPoly_mul {P Q : ℂ[X]}
    (hP : ∀ k : ℕ, P.coeff k ∈ algebraicComplex)
    (hQ : ∀ k : ℕ, Q.coeff k ∈ algebraicComplex) (k : ℕ) :
    (P * Q).coeff k ∈ algebraicComplex := by
  classical
  rw [coeff_mul]
  refine Finset.sum_induction (fun x : ℕ × ℕ ↦ P.coeff x.1 * Q.coeff x.2) (· ∈ algebraicComplex)
    (fun _ _ ha hb ↦ add_mem_algebraicComplex ha hb) zero_mem_algebraicComplex ?_
  intro x _
  exact mul_mem_algebraicComplex (hP x.1) (hQ x.2)

private lemma isAlgPoly_pow {P : ℂ[X]}
    (hP : ∀ k : ℕ, P.coeff k ∈ algebraicComplex) (e : ℕ) (k : ℕ) :
    (P ^ e).coeff k ∈ algebraicComplex := by
  induction e generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ e ih =>
    rw [pow_succ]
    exact isAlgPoly_mul ih hP k

private lemma isAlgPoly_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, ∀ k : ℕ, (f i).coeff k ∈ algebraicComplex) (k : ℕ) :
    (∏ i ∈ s, f i).coeff k ∈ algebraicComplex := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isAlgPoly_mul (hf a (Finset.mem_insert_self a s))
      (fun m ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m) k

/-- A conjugation-invariant finite product of powers of linear factors `(X - C z) ^ e` over
algebraic points has real algebraic coefficients. -/
theorem prod_X_sub_C_isRealAlgPoly {S : Finset ℂ}
    (hS_conj : ∀ z ∈ S, starRingEnd ℂ z ∈ S)
    (hS_alg : (S : Set ℂ) ⊆ algebraicComplex) (e : ℕ) :
    IsRealAlgPoly (∏ z ∈ S, (X - C z) ^ e) := by
  rw [isRealAlgPoly_iff_alg_and_map_conj]
  refine ⟨?_, prod_X_sub_C_map_conj S hS_conj e⟩
  exact isAlgPoly_prod S (fun z ↦ (X - C z) ^ e)
    (fun z hz ↦ isAlgPoly_pow (isAlgPoly_X_sub_C (hS_alg hz)) e)

/-- The linear-factor product over `algEnum 2, ..., algEnum (3 * n + 1)` has real algebraic
coefficients. -/
theorem prod_Icc_algEnum_isRealAlgPoly (n : ℕ) (hn : 1 ≤ n) :
    IsRealAlgPoly (∏ k ∈ Finset.Icc 2 (3 * n + 1), (X - C (algEnum k))) := by
  classical
  set s := Finset.Icc 2 (3 * n + 1)
  have hinj : Set.InjOn algEnum (s : Set ℕ) :=
    algEnum_injOn.mono fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact Set.mem_Ici.mpr (by omega)
  have hprod : (∏ k ∈ s, (X - C (algEnum k) : ℂ[X])) =
      ∏ z ∈ s.image algEnum, (X - C z) ^ 1 := by
    simp only [pow_one]
    exact (Finset.prod_image (f := fun z : ℂ ↦ (X - C z : ℂ[X]))
      fun _ ha _ hb hab ↦ hinj ha hb hab).symm
  rw [hprod]
  refine prod_X_sub_C_isRealAlgPoly ?_ ?_ 1
  · intro z hz
    rw [Finset.mem_image] at hz ⊢
    rcases hz with ⟨k, hk, rfl⟩
    have hk' : k ∈ Finset.Icc 1 (3 * n + 1) := by
      rw [Finset.mem_Icc] at hk ⊢
      omega
    obtain ⟨j, hj, hconj⟩ := exists_mem_Icc_conj_algEnum hn hk'
    have hj2 : 2 ≤ j := by
      by_contra hjlt
      have hj1 : j = 1 := by
        rw [Finset.mem_Icc] at hj
        omega
      rw [hj1, algEnum_one] at hconj
      have h0 : algEnum k = 0 := (starRingEnd ℂ).injective (by simpa using hconj)
      exact algEnum_ne_zero_of_two_le (Finset.mem_Icc.mp hk).1 h0
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj2, (Finset.mem_Icc.mp hj).2⟩, hconj.symm⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨k, _, rfl⟩
    exact algEnum_mem_algebraicComplex k

/-! ### Divisibility, Iterated Derivatives, and Analytic Order -/

private lemma pow_dvd_derivative_of_pow_dvd {R : Type*} [CommRing R] {P : R[X]} {a : R}
    {k : ℕ} (hdvd : (X - C a) ^ (k + 1) ∣ P) : (X - C a) ^ k ∣ P.derivative := by
  rcases hdvd with ⟨H, rfl⟩
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, Nat.add_sub_cancel]
  refine dvd_add ?_ ?_
  · rw [mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [pow_succ, mul_assoc]
    exact dvd_mul_right _ _

/-- If `(X - C a) ^ m` divides `Q`, then `(X - C a) ^ (m - j)` divides `derivative^[j] Q`. -/
theorem pow_dvd_derivative_iterate_of_pow_dvd {R : Type*} [CommRing R] {Q : R[X]} {a : R}
    {m j : ℕ} (hdvd : (X - C a) ^ m ∣ Q) :
    (X - C a) ^ (m - j) ∣ derivative^[j] Q := by
  induction j with
  | zero => simpa using hdvd
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos (m - j) with h0 | hpos
    · have hsub : m - (j + 1) = 0 := by omega
      rw [hsub, pow_zero]
      exact one_dvd _
    · have hsucc : m - j = (m - (j + 1)) + 1 := by omega
      rw [hsucc] at ih
      exact pow_dvd_derivative_of_pow_dvd ih

/-- If `(X - C a) ^ (j + 1)` divides `Q`, then `a` is a root of `derivative^[j] Q`. -/
theorem derivative_iterate_eval_eq_zero_of_pow_dvd {R : Type*} [CommRing R] {Q : R[X]} {a : R}
    {j : ℕ} (hdvd : (X - C a) ^ (j + 1) ∣ Q) :
    (derivative^[j] Q).eval a = 0 := by
  have h1 : X - C a ∣ derivative^[j] Q := by
    have h : (X - C a) ^ (j + 1 - j) ∣ derivative^[j] Q :=
      pow_dvd_derivative_iterate_of_pow_dvd hdvd
    simpa [Nat.add_sub_cancel_left] using h
  exact dvd_iff_isRoot.mp h1

/-! ### Preimage Finset and Next Multiplier Polynomial -/

/-- Each formal derivative drops the natural degree of a complex polynomial by one. -/
theorem natDegree_derivative_iterate_eq (f : ℂ[X]) (j : ℕ) :
    (derivative^[j] f).natDegree = f.natDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', natDegree_derivative, ih]
    omega

/-- When `j < f.natDegree`, `derivative^[j] f - C a` is a nonzero polynomial. -/
theorem derivative_iterate_sub_C_ne_zero {f : ℂ[X]} {j : ℕ} (hj : j < f.natDegree) (a : ℂ) :
    derivative^[j] f - C a ≠ 0 := by
  intro h0
  have heq : derivative^[j] f = C a := sub_eq_zero.mp h0
  have hdeg := congrArg Polynomial.natDegree heq
  rw [natDegree_derivative_iterate_eq, natDegree_C] at hdeg
  omega

/-- The finite set `A_n` of all complex numbers `y` such that `(derivative^[j] f).eval y = α_i`
for some `0 ≤ j ≤ n` and `1 ≤ i ≤ 3 * n + 1`. -/
noncomputable def preimageFinset (f : ℂ[X]) (n : ℕ) : Finset ℂ := by
  classical
  exact (Finset.Icc 0 n).biUnion fun j ↦
    (Finset.Icc 1 (3 * n + 1)).biUnion fun i ↦
      (derivative^[j] f - C (algEnum i)).roots.toFinset

/-- Characterization of membership in `preimageFinset f n` when `n < f.natDegree`. -/
theorem mem_preimageFinset_iff {f : ℂ[X]} {n : ℕ} (hn : n < f.natDegree) {y : ℂ} :
    y ∈ preimageFinset f n ↔
      ∃ j ∈ Finset.Icc 0 n, ∃ i ∈ Finset.Icc 1 (3 * n + 1),
        (derivative^[j] f).eval y = algEnum i := by
  classical
  simp only [preimageFinset, Finset.mem_biUnion, Multiset.mem_toFinset]
  constructor
  · rintro ⟨j, hj, i, hi, hy⟩
    have hj_lt : j < f.natDegree := (Finset.mem_Icc.mp hj).2.trans_lt hn
    have hne := derivative_iterate_sub_C_ne_zero hj_lt (algEnum i)
    rw [mem_roots hne, IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hy
    exact ⟨j, hj, i, hi, hy⟩
  · rintro ⟨j, hj, i, hi, hev⟩
    have hj_lt : j < f.natDegree := (Finset.mem_Icc.mp hj).2.trans_lt hn
    have hne := derivative_iterate_sub_C_ne_zero hj_lt (algEnum i)
    refine ⟨j, hj, i, hi, ?_⟩
    rw [mem_roots hne, IsRoot.def, eval_sub, eval_C, sub_eq_zero]
    exact hev

theorem zero_mem_preimageFinset {f : ℂ[X]} {n : ℕ} (hn : n < f.natDegree)
    (hf0 : f.eval 0 = 0) : (0 : ℂ) ∈ preimageFinset f n := by
  rw [mem_preimageFinset_iff hn]
  exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩,
    1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa using hf0⟩

theorem preimageFinset_subset_algebraicComplex {f : ℂ[X]} {n : ℕ} (hf : IsRealAlgPoly f)
    (hn : n < f.natDegree) : (preimageFinset f n : Set ℂ) ⊆ algebraicComplex := by
  intro y hy
  rw [Finset.mem_coe, mem_preimageFinset_iff hn] at hy
  rcases hy with ⟨j, hj, i, -, hev⟩
  have hj_lt : j < f.natDegree := (Finset.mem_Icc.mp hj).2.trans_lt hn
  have hne := derivative_iterate_sub_C_ne_zero hj_lt (algEnum i)
  have hcoeff : ∀ k : ℕ, (derivative^[j] f - C (algEnum i)).coeff k ∈ algebraicComplex := by
    intro k
    rw [coeff_sub, coeff_C]
    refine sub_mem_algebraicComplex
      (isRealAlgPoly_coeff_mem_algebraicComplex (isRealAlgPoly_derivative_iterate hf j) k) ?_
    split_ifs
    · exact algEnum_mem_algebraicComplex i
    · exact zero_mem_algebraicComplex
  refine isAlgebraic_of_poly_eval_zero hne hcoeff ?_
  simp [hev]

theorem conj_mem_preimageFinset {f : ℂ[X]} {n : ℕ} (hn1 : 1 ≤ n) (hn : n < f.natDegree)
    (hf : IsRealAlgPoly f) {y : ℂ} (hy : y ∈ preimageFinset f n) :
    conj y ∈ preimageFinset f n := by
  rw [mem_preimageFinset_iff hn] at hy ⊢
  rcases hy with ⟨j, hj, i, hi, hev⟩
  obtain ⟨i', hi', hconj⟩ := exists_mem_Icc_conj_algEnum hn1 hi
  refine ⟨j, hj, i', hi', ?_⟩
  have hmap : (derivative^[j] f).map (starRingEnd ℂ) = derivative^[j] f :=
    (isRealAlgPoly_iff_alg_and_map_conj.mp (isRealAlgPoly_derivative_iterate hf j)).2
  rw [eval_conj_of_map_conj hmap y, hev, hconj]

/-- The inductive multiplier polynomial `P_{n+1}` extending `P_n`. -/
noncomputable def nextMultiplierPoly (f P : ℂ[X]) (n : ℕ) : ℂ[X] :=
  P * (∏ k ∈ Finset.Icc 2 (3 * n + 1), (X - C (algEnum k))) *
    ∏ y ∈ (preimageFinset f n).erase 0, (X - C y) ^ (f.natDegree + n + 1)

theorem nextMultiplierPoly_eq (f P : ℂ[X]) (n : ℕ) :
    nextMultiplierPoly f P n =
      P * (∏ k ∈ Finset.Icc 2 (3 * n + 1), (X - C (algEnum k))) *
        ∏ y ∈ (preimageFinset f n).erase 0, (X - C y) ^ (f.natDegree + n + 1) := by
  rfl

theorem dvd_nextMultiplierPoly (f P : ℂ[X]) (n : ℕ) :
    P ∣ nextMultiplierPoly f P n := by
  rw [nextMultiplierPoly_eq]
  exact dvd_mul_of_dvd_left (dvd_mul_right P _) _

theorem nextMultiplierPoly_isRealAlgPoly {f P : ℂ[X]} {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n < f.natDegree) (hf : IsRealAlgPoly f) (hP : IsRealAlgPoly P) :
    IsRealAlgPoly (nextMultiplierPoly f P n) := by
  rw [nextMultiplierPoly_eq]
  refine isRealAlgPoly_mul (isRealAlgPoly_mul hP (prod_Icc_algEnum_isRealAlgPoly n hn1)) ?_
  refine prod_X_sub_C_isRealAlgPoly ?_ ?_ (f.natDegree + n + 1)
  · intro y hy
    rw [Finset.mem_erase] at hy ⊢
    refine ⟨?_, conj_mem_preimageFinset hn1 hn hf hy.2⟩
    intro h0
    apply hy.1
    exact (starRingEnd ℂ).injective (by simpa using h0)
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_erase] at hy
    exact preimageFinset_subset_algebraicComplex hf hn hy.2

theorem nextMultiplierPoly_eval_zero_ne_zero (f : ℂ[X]) {P : ℂ[X]} (n : ℕ)
    (hP0 : P.eval 0 ≠ 0) : (nextMultiplierPoly f P n).eval 0 ≠ 0 := by
  rw [nextMultiplierPoly_eq, eval_mul, eval_mul, eval_prod, eval_prod]
  refine mul_ne_zero (mul_ne_zero hP0 ?_) ?_
  · rw [Finset.prod_ne_zero_iff]
    intro k hk
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact algEnum_ne_zero_of_two_le (Finset.mem_Icc.mp hk).1
  · rw [Finset.prod_ne_zero_iff]
    intro y hy
    simp only [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
    exact pow_ne_zero _ (neg_ne_zero.mpr (Finset.mem_erase.mp hy).1)

theorem nextMultiplierPoly_ne_zero (f : ℂ[X]) {P : ℂ[X]} (n : ℕ)
    (hP0 : P.eval 0 ≠ 0) : nextMultiplierPoly f P n ≠ 0 := by
  intro h
  apply nextMultiplierPoly_eval_zero_ne_zero f n hP0
  simp [h]

theorem pow_dvd_nextMultiplierPoly_of_mem_preimageFinset (f P : ℂ[X]) (n : ℕ)
    {y : ℂ} (hy : y ∈ preimageFinset f n) (hy0 : y ≠ 0) :
    (X - C y) ^ (f.natDegree + n + 1) ∣ nextMultiplierPoly f P n := by
  classical
  rw [nextMultiplierPoly_eq]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hy0, hy⟩)) _

theorem X_sub_algEnum_dvd_nextMultiplierPoly (f P : ℂ[X]) (n : ℕ)
    {i : ℕ} (hi : i ∈ Finset.Icc 2 (3 * n + 1)) :
    X - C (algEnum i) ∣ nextMultiplierPoly f P n := by
  rw [nextMultiplierPoly_eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _) _

/-! ### Sphere and `l1Norm` Polynomial Bounds -/

/-- A nonzero complex polynomial has strictly positive coefficient `l¹`-norm. -/
theorem l1Norm_pos_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : 0 < P.l1Norm :=
  lt_of_le_of_ne P.l1Norm_nonneg (Ne.symm (mt P.l1Norm_eq_zero_iff.mp hP))

/-- A complex polynomial that does not vanish on `Metric.sphere 0 R` admits a strictly positive
lower bound on that sphere. -/
theorem exists_pos_min_sphere_of_poly_ne_zero {P : ℂ[X]} (R : ℝ)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, P.eval z ≠ 0) :
    ∃ m > 0, ∀ z ∈ Metric.sphere (0 : ℂ) R, m ≤ ‖P.eval z‖ := by
  by_cases hne : (Metric.sphere (0 : ℂ) R).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn hne
      P.continuous.norm.continuousOn
    refine ⟨‖P.eval z₀‖, norm_pos_iff.mpr (hsph z₀ hz₀), fun z hz ↦ ?_⟩
    exact hmin hz
  · exact ⟨1, one_pos, fun z hz ↦ absurd ⟨z, hz⟩ hne⟩

/-- Every complex polynomial has a strictly positive upper bound on `Metric.sphere 0 R`. -/
theorem exists_pos_bound_sphere_poly (P : ℂ[X]) (R : ℝ) :
    ∃ M > 0, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖P.eval z‖ ≤ M := by
  refine ⟨P.l1Norm * max 1 R ^ P.natDegree + 1, ?_, fun z hz ↦ ?_⟩
  · have h1 : 0 ≤ P.l1Norm * max 1 R ^ P.natDegree := by
      have := P.l1Norm_nonneg
      positivity
    linarith
  · have hnorm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    calc
      ‖P.eval z‖ ≤ P.l1Norm * max 1 ‖z‖ ^ P.natDegree := P.norm_eval_le_l1Norm_mul z
      _ = P.l1Norm * max 1 R ^ P.natDegree := by rw [hnorm]
      _ ≤ P.l1Norm * max 1 R ^ P.natDegree + 1 := le_add_of_nonneg_right zero_le_one

/-- For any finite set `A : Finset ℂ` and `n : ℕ`, there is a radius `r ∈ (n + 1, n + 2)` such
that `Metric.sphere 0 r` is disjoint from `A`. -/
theorem exists_radius_avoiding_finset (A : Finset ℂ) (n : ℕ) :
    ∃ r : ℝ, (n + 1 : ℝ) < r ∧ r < (n + 2 : ℝ) ∧ ∀ y ∈ A, y ∉ Metric.sphere (0 : ℂ) r := by
  have hinf : (Set.Ioo (n + 1 : ℝ) (n + 2 : ℝ)).Infinite :=
    Set.Ioo_infinite (by linarith)
  obtain ⟨r, hr_mem, hr_not⟩ := hinf.exists_notMem_finset (A.image fun y : ℂ ↦ ‖y‖)
  refine ⟨r, hr_mem.1, hr_mem.2, fun y hy hysph ↦ hr_not ?_⟩
  exact Finset.mem_image.mpr ⟨y, hy, mem_sphere_zero_iff_norm.mp hysph⟩

end Papers.arxiv_2401_01907
