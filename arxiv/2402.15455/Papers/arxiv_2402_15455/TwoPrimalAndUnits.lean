module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2402_15455.Defs
import PaperLib.RingTheory.Idempotents.Peirce
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Polynomial Rings over `2`-Primal Rings, Central Closure, Matrix Rings, and Dedekind Finiteness

This module formalizes the first half of Section 3 of `arXiv:2402.15455v1` (*Rings with $u - 1$
quasinilpotent for each unit $u$*, by Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad
Moussavi), proved under standard Lean axioms:

1. **Polynomial rings over $2$-primal and reduced rings**:
   - The coefficientwise polynomial sets $I[X]$ (`idealPolynomialSet`) and $N(R)[X]$
     (`nilpotentPolynomialSet`), equality $N_*(R[X]) = N_*(R)[X]$ for arbitrary associative unital
     rings (`coe_primeRadical_polynomial`), and Chen's unit theorem for $R[X]$ over a $2$-primal
     ring $R$ (`isUnit_polynomial_iff_of_isTwoPrimal`).
   - Characterizations of $2$-primal rings via $QN(R[X]) = N_*(R)[X]$ and reduced rings via
     $QN(R[X]) = \{0\}$, the five-term radical chain
     $J(R[X]) = QN(R[X]) = N(R)[X] = N_*(R)[X] = N_*(R[X])$, and the equivalence of `IsUURing R`,
     `IsUQRing R[X]`, `IsUJRing R[X]`, and `IsUURing R[X]` for $2$-primal $R$.
2. **Central closure, unit-sum criterion, matrix obstruction, and Dedekind finiteness**:
   - Closure of $QN(R)$ under multiplication and addition with central elements, together with the
     concrete $M_2(\mathbb{Z})$ counterexample showing that centrality cannot be omitted and
     $QN(R)$ need not form a subring.
   - Characterization $U(R) + (U(R) \cap Z(R)) = QN(R)$ of UQ rings, non-UQ property of $M_n(S)$
     for nontrivial rings $S$ and $n \ge 2$, Dedekind finiteness of every UQ ring via matrix
     units, and symmetry $1 - a b \in QN(R) \iff 1 - b a \in QN(R)$.

## Main declarations

- `Papers.arxiv_2402_15455.idealPolynomialSet`,
  `Papers.arxiv_2402_15455.nilpotentPolynomialSet`: the sets $I[X]$ and $N(R)[X]$ in $R[X]$.
- `Papers.arxiv_2402_15455.coe_primeRadical_polynomial`: $N_*(R[X]) = N_*(R)[X]$ for any ring $R$.
- `Papers.arxiv_2402_15455.isUnit_polynomial_iff_of_isTwoPrimal`: Chen's unit theorem for $R[X]$
  over a $2$-primal ring $R$.
- `Papers.arxiv_2402_15455.isTwoPrimal_iff_quasinilpotentSet_polynomial_eq`,
  `Papers.arxiv_2402_15455.isReduced_iff_quasinilpotentSet_polynomial_eq_singleton_zero`:
  characterizations of $2$-primal and reduced rings via $QN(R[X])$.
- `Papers.arxiv_2402_15455.coe_jacobson_polynomial_eq_quasinilpotentSet`,
  `Papers.arxiv_2402_15455.quasinilpotentSet_polynomial_eq_nilpotentPolynomialSet`,
  `Papers.arxiv_2402_15455.nilpotentPolynomialSet_eq_idealPolynomialSet_primeRadical`,
  `Papers.arxiv_2402_15455.idealPolynomialSet_primeRadical_eq_coe_primeRadical_polynomial`,
  `Papers.arxiv_2402_15455.jacobson_and_radicals_polynomial_of_isTwoPrimal`: radical equalities
  for $R[X]$ over a $2$-primal ring.
- `Papers.arxiv_2402_15455.isUURing_polynomial_tfae_of_isTwoPrimal`: equivalence of
  `Ring.IsUURing R`, `IsUQRing R[X]`, `IsUJRing R[X]`, and `Ring.IsUURing R[X]` over a $2$-primal
  ring.
- `Papers.arxiv_2402_15455.isQuasinilpotent_mul_of_mem_center_right`,
  `Papers.arxiv_2402_15455.isQuasinilpotent_add_of_mem_center_right`: central product and sum
  closure for $QN(R)$.
- `Papers.arxiv_2402_15455.exists_quasinilpotent_mul_and_add_not_quasinilpotent_matrix_int`,
  `Papers.arxiv_2402_15455.not_exists_subring_coe_eq_quasinilpotentSet_matrix_int`: non-central
  counterexample on $M_2(\mathbb{Z})$.
- `Papers.arxiv_2402_15455.isUQRing_iff_unit_add_central_unit_eq`: characterization of UQ rings
  by $U(R) + (U(R) \cap Z(R)) = QN(R)$.
- `Papers.arxiv_2402_15455.not_isUQRing_matrix`: $M_n(S)$ is not a UQ ring for nontrivial $S$ and
  $n \ge 2$.
- `Papers.arxiv_2402_15455.isDedekindFiniteMonoid_of_isUQRing`: every UQ ring is Dedekind
  finite.
- `Papers.arxiv_2402_15455.isQuasinilpotent_one_sub_mul_comm`: symmetry
  $1 - a b \in QN(R) \iff 1 - b a \in QN(R)$ in any UQ ring.

## Source correspondence

- `main.tex` Section 3 (`arXiv:2402.15455v1`):
  - `\label{thm 2 primal}` (lines 397–414): `coe_primeRadical_polynomial`,
    `isUnit_polynomial_iff_of_isTwoPrimal`, `isTwoPrimal_iff_quasinilpotentSet_polynomial_eq`,
    `isReduced_iff_quasinilpotentSet_polynomial_eq_singleton_zero`.
  - `\label{cor 2 primal}` (lines 418–426): `coe_jacobson_polynomial_eq_quasinilpotentSet`,
    `quasinilpotentSet_polynomial_eq_nilpotentPolynomialSet`,
    `nilpotentPolynomialSet_eq_idealPolynomialSet_primeRadical`,
    `idealPolynomialSet_primeRadical_eq_coe_primeRadical_polynomial`,
    `jacobson_and_radicals_polynomial_of_isTwoPrimal`.
  - Unlabelled corollary (lines 428–448): `isUURing_polynomial_tfae_of_isTwoPrimal`,
    `isUQRing_polynomial_iff_isUURing`, `isUJRing_polynomial_iff_isUURing`,
    `isUURing_polynomial_iff_isUURing`.
  - `\label{close prod}` and subsequent counterexample (lines 452–466):
    `isQuasinilpotent_mul_of_mem_center_right`,
    `isQuasinilpotent_add_of_mem_center_right`,
    `isQuasinilpotent_single_zero_one_int`, `isQuasinilpotent_single_one_zero_int`,
    `not_isQuasinilpotent_single_mul_int`, `not_isQuasinilpotent_single_add_int`,
    `exists_quasinilpotent_mul_and_add_not_quasinilpotent_matrix_int`,
    `not_exists_subring_coe_eq_quasinilpotentSet_matrix_int`.
  - `\label{equ UQ}` (lines 470–476): `quasinilpotentSet_subset_unit_add_central_unit`,
    `isUQRing_iff_unit_add_central_unit_eq`.
  - `\label{matrix}` (lines 478–491): `not_isUQRing_matrix_fin_two`, `not_isUQRing_matrix`.
  - `\label{dedkind finite}` (lines 495–501): `isDedekindFiniteMonoid_of_isUQRing`.
  - Unlabelled corollary (lines 505–511): `isQuasinilpotent_one_sub_mul_comm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15455

open PaperLib
open scoped Polynomial Pointwise

/-! ### 1. Polynomial Rings over `2`-Primal and Reduced Rings -/

/-- For a left ideal $I$ of a ring $R$, the set $I[X]$ of polynomials in $R[X]$ all of whose
coefficients belong to $I$. -/
def idealPolynomialSet {R : Type*} [Ring R] (I : Ideal R) : Set R[X] :=
  {f : R[X] | ∀ n : ℕ, f.coeff n ∈ I}

theorem idealPolynomialSet_def {R : Type*} [Ring R] (I : Ideal R) :
    idealPolynomialSet I = {f : R[X] | ∀ n : ℕ, f.coeff n ∈ I} := by rfl

/-- The set $N(R)[X]$ of polynomials over a ring $R$ all of whose coefficients are nilpotent. -/
def nilpotentPolynomialSet (R : Type*) [Ring R] : Set R[X] :=
  {f : R[X] | ∀ n : ℕ, IsNilpotent (f.coeff n)}

theorem nilpotentPolynomialSet_def (R : Type*) [Ring R] :
    nilpotentPolynomialSet R = {f : R[X] | ∀ n : ℕ, IsNilpotent (f.coeff n)} := by rfl

section PolynomialPrimeRadical

variable {R : Type*} [Ring R]

@[simp]
theorem mem_idealPolynomialSet_iff {I : Ideal R} {f : R[X]} :
    f ∈ idealPolynomialSet I ↔ ∀ n : ℕ, f.coeff n ∈ I := by rfl

@[simp]
theorem mem_nilpotentPolynomialSet_iff {f : R[X]} :
    f ∈ nilpotentPolynomialSet R ↔ ∀ n : ℕ, IsNilpotent (f.coeff n) := by rfl

private def polyIdeal (I : Ideal R) : Ideal R[X] where
  carrier := idealPolynomialSet I
  zero_mem' n := by simp
  add_mem' {f g} hf hg n := Polynomial.coeff_add f g n ▸ I.add_mem (hf n) (hg n)
  smul_mem' g {f} hf n := by
    rw [smul_eq_mul, Polynomial.coeff_mul]
    exact Ideal.sum_mem I fun x _ ↦ I.mul_mem_left (g.coeff x.1) (hf x.2)

private theorem mem_polyIdeal_iff {I : Ideal R} {f : R[X]} :
    f ∈ polyIdeal I ↔ ∀ n : ℕ, f.coeff n ∈ I := by rfl

private theorem isTwoSided_polyIdeal (I : Ideal R) [I.IsTwoSided] :
    (polyIdeal I).IsTwoSided where
  mul_mem_of_left {f} g hf n := by
    rw [Polynomial.coeff_mul]
    exact Ideal.sum_mem I fun x _ ↦ I.mul_mem_right (g.coeff x.2) (hf x.1)

private theorem exists_max_coeff_notMem {I : Ideal R} {f : R[X]} (hf : f ∉ polyIdeal I) :
    ∃ d : ℕ, f.coeff d ∉ I ∧ ∀ i : ℕ, d < i → f.coeff i ∈ I := by
  classical
  rw [mem_polyIdeal_iff] at hf; push Not at hf; rcases hf with ⟨k, hk⟩
  let S : Finset ℕ := (Finset.range (f.natDegree + 1)).filter fun m ↦ f.coeff m ∉ I
  have hk_le : k ≤ f.natDegree := by
    by_contra! hlt; exact hk (Polynomial.coeff_eq_zero_of_natDegree_lt hlt ▸ I.zero_mem)
  have hS_ne : S.Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hk⟩⟩
  refine ⟨S.max' hS_ne, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, fun i hi ↦ ?_⟩
  by_cases hi_deg : i ≤ f.natDegree
  · by_contra hiI
    have hiS : i ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi_deg), hiI⟩
    exact absurd (Finset.le_max' S i hiS) (not_le_of_gt hi)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi_deg)]; exact I.zero_mem

private theorem isTwoSidedPrime_polyIdeal (P : Ideal R) [hP : P.IsTwoSidedPrime] :
    (polyIdeal P).IsTwoSidedPrime := by
  classical
  have hne : polyIdeal P ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R[X]) ∈ polyIdeal P := htop ▸ Submodule.mem_top
    exact hP.ne_top (P.eq_top_iff_one.mpr (by simpa using h1 0))
  rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
  refine ⟨isTwoSided_polyIdeal P, hne, fun f g hfg ↦ ?_⟩
  by_contra! hnot; rcases hnot with ⟨hf, hg⟩
  obtain ⟨d, hfd, hfd_gt⟩ := exists_max_coeff_notMem hf
  obtain ⟨e, hge, hge_gt⟩ := exists_max_coeff_notMem hg
  have hmccoy := (Ideal.isTwoSidedPrime_iff_forall_mul_mem.mp hP).2.2
  have hex_r : ∃ r : R, f.coeff d * r * g.coeff e ∉ P := by
    by_contra! hall; exact (hmccoy (f.coeff d) (g.coeff e) hall).elim hfd hge
  rcases hex_r with ⟨r, hr⟩
  have hmem : (f * Polynomial.C r * g).coeff (d + e) ∈ P := hfg (Polynomial.C r) (d + e)
  have hde_mem : (d, e) ∈ Finset.antidiagonal (d + e) := Finset.mem_antidiagonal.mpr rfl
  rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hde_mem, Polynomial.coeff_mul_C] at hmem
  have hrest : ∑ x ∈ (Finset.antidiagonal (d + e)).erase (d, e),
      (f * Polynomial.C r).coeff x.1 * g.coeff x.2 ∈ P := by
    refine Ideal.sum_mem P fun x hx ↦ ?_
    rw [Polynomial.coeff_mul_C]
    rcases Finset.mem_erase.mp hx with ⟨hne_de, hx_anti⟩
    have hsum : x.1 + x.2 = d + e := Finset.mem_antidiagonal.mp hx_anti
    by_cases hx1 : d < x.1
    · exact P.mul_mem_right _ (P.mul_mem_right r (hfd_gt x.1 hx1))
    · have hx2 : e < x.2 := by
        rcases eq_or_lt_of_le (le_of_not_gt hx1) with hx1_eq | hx1_lt
        · exact False.elim (hne_de (Prod.ext hx1_eq (by omega)))
        · omega
      exact P.mul_mem_left _ (hge_gt x.2 hx2)
  exact hr ((P.add_mem_iff_left hrest).mp hmem)

private theorem isTwoSidedPrime_comap_C (Q : Ideal R[X]) [hQ : Q.IsTwoSidedPrime] :
    (Q.comap Polynomial.C).IsTwoSidedPrime := by
  let P : Ideal R := Q.comap Polynomial.C
  have h2 : P.IsTwoSided := ⟨fun {a} b ha ↦ by
    change Polynomial.C (a * b) ∈ Q; rw [Polynomial.C_mul]; exact Q.mul_mem_right _ ha⟩
  have hne : P ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ P := htop ▸ Submodule.mem_top
    exact hQ.ne_top (Q.eq_top_iff_one.mpr (by simpa [P] using h1))
  rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
  refine ⟨h2, hne, fun a b hab ↦ ?_⟩
  refine (Ideal.isTwoSidedPrime_iff_forall_mul_mem.mp hQ).2.2 (Polynomial.C a) (Polynomial.C b)
    fun h ↦ ?_
  rw [Polynomial.as_sum_range_C_mul_X_pow h, Finset.mul_sum, Finset.sum_mul]
  refine Ideal.sum_mem Q fun k _ ↦ ?_
  have hterm : Polynomial.C a * (Polynomial.C (h.coeff k) * Polynomial.X ^ k) * Polynomial.C b =
      Polynomial.C (a * h.coeff k * b) * Polynomial.X ^ k := by
    rw [mul_assoc (Polynomial.C a), mul_assoc (Polynomial.C (h.coeff k)),
      ((Polynomial.commute_X (Polynomial.C b)).pow_left k).eq]
    simp only [← mul_assoc, ← Polynomial.C_mul]
  rw [hterm]
  exact Q.mul_mem_right (Polynomial.X ^ k) (hab (h.coeff k))

variable (R) in
/-- For any associative unital ring $R$, the Baer–McCoy prime radical of $R[X]$ consists precisely
of those polynomials whose coefficients lie in the prime radical $N_*(R)$, i.e.,
$N_*(R[X]) = N_*(R)[X]$. -/
theorem coe_primeRadical_polynomial :
    (Ring.primeRadical R[X] : Set R[X]) = idealPolynomialSet (Ring.primeRadical R) := by
  ext f; simp only [SetLike.mem_coe, mem_idealPolynomialSet_iff]
  refine ⟨fun hf n ↦ Ring.mem_primeRadical_iff.mpr fun P hP ↦
      Ring.mem_primeRadical_iff.mp hf (polyIdeal P) (isTwoSidedPrime_polyIdeal P) n,
    fun hf ↦ Ring.mem_primeRadical_iff.mpr fun Q hQ ↦ ?_⟩
  rw [Polynomial.as_sum_range_C_mul_X_pow f]
  exact Ideal.sum_mem Q fun k _ ↦ Q.mul_mem_right (Polynomial.X ^ k)
    (Ring.mem_primeRadical_iff.mp (hf k) (Q.comap Polynomial.C) (isTwoSidedPrime_comap_C Q))

private theorem primeRadical_le_jacobson (A : Type*) [Ring A] :
    Ring.primeRadical A ≤ Ring.jacobson A :=
  (Ring.primeRadical_le_upperNilradical A).trans (Ring.upperNilradical_le_jacobson A)

private theorem isUnit_coeff_zero_of_isUnit {f : R[X]} (hf : IsUnit f) : IsUnit (f.coeff 0) := by
  rcases hf with ⟨u, rfl⟩
  refine ⟨⟨(u : R[X]).coeff 0, (↑u⁻¹ : R[X]).coeff 0, ?_, ?_⟩, rfl⟩
  · rw [← Polynomial.mul_coeff_zero, Units.mul_inv]; simp
  · rw [← Polynomial.mul_coeff_zero, Units.inv_mul]; simp

private theorem coeff_eq_zero_of_isUnit_of_isReduced {S : Type*} [Ring S] [IsReduced S]
    {p : S[X]} (hp : IsUnit p) {n : ℕ} (hn : 1 ≤ n) : p.coeff n = 0 := by
  classical
  by_contra hpn; rcases hp with ⟨u, hup⟩
  let q : S[X] := ↑u⁻¹
  have hpq : p * q = 1 := by rw [← hup, Units.mul_inv]
  have hqp : q * p = 1 := by rw [← hup, Units.inv_mul]
  have hq0_mul_p0 : q.coeff 0 * p.coeff 0 = 1 := by
    simpa [Polynomial.mul_coeff_zero] using congr_arg (fun r : S[X] ↦ r.coeff 0) hqp
  have hp_ne : p ≠ 0 := fun h0 ↦ hpn (by simp [h0])
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hpq
    have h10 : (0 : S) = 1 := by simpa using congr_arg (fun r : S[X] ↦ r.coeff 0) hpq
    exact hpn (by rw [← mul_one (p.coeff n), ← h10, mul_zero])
  let d : ℕ := p.natDegree
  let e : ℕ := q.natDegree
  have hd_ge : 1 ≤ d := hn.trans (Polynomial.le_natDegree_of_ne_zero hpn)
  have hpd_ne : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hqe_ne : q.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  by_cases he0 : e = 0
  · have hde_pos : d + e ≠ 0 := by omega
    have hprod0 : (p * q).coeff (d + e) = 0 := by
      rw [hpq, Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hde_pos]
    rw [Polynomial.coeff_mul] at hprod0
    have hde_mem : (d, e) ∈ Finset.antidiagonal (d + e) := Finset.mem_antidiagonal.mpr rfl
    have hsum_single : (∑ x ∈ Finset.antidiagonal (d + e), p.coeff x.1 * q.coeff x.2) =
        p.coeff d * q.coeff e := by
      refine Finset.sum_eq_single (d, e) (fun x hx hne ↦ ?_) (fun h ↦ absurd hde_mem h)
      have hsum : x.1 + x.2 = d + e := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : d < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx1, zero_mul]
      · have hx2 : e < x.2 := by
          rcases eq_or_lt_of_le (le_of_not_gt hx1) with hx1_eq | hx1_lt
          · exact False.elim (hne (Prod.ext hx1_eq (by omega)))
          · omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
    rw [hsum_single, he0] at hprod0
    exact hpd_ne (by rw [← mul_one (p.coeff d), ← hq0_mul_p0, ← mul_assoc, hprod0, zero_mul])
  · have he_ge : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
    have hstep : ∀ m : ℕ, m ≤ d → p.coeff (d - m) * q.coeff e ^ (m + 1) = 0 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm_le
        have hpos : d - m + e ≠ 0 := by omega
        have hc0 : (p * q).coeff (d - m + e) = 0 := by
          rw [hpq, Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
        have hmul0 : (p * q).coeff (d - m + e) * q.coeff e ^ m = 0 := by rw [hc0, zero_mul]
        rw [Polynomial.coeff_mul, Finset.sum_mul] at hmul0
        have hmem_anti : (d - m, e) ∈ Finset.antidiagonal (d - m + e) :=
          Finset.mem_antidiagonal.mpr rfl
        have hsingle : (∑ x ∈ Finset.antidiagonal (d - m + e),
            p.coeff x.1 * q.coeff x.2 * q.coeff e ^ m) =
            p.coeff (d - m) * q.coeff e * q.coeff e ^ m := by
          refine Finset.sum_eq_single (d - m, e) (fun x hx hne ↦ ?_)
            (fun h ↦ absurd hmem_anti h)
          have hsum : x.1 + x.2 = d - m + e := Finset.mem_antidiagonal.mp hx
          by_cases hx1_gt : d < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx1_gt, zero_mul, zero_mul]
          · by_cases hx2_gt : e < x.2
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2_gt, mul_zero, zero_mul]
            · have hx1_gt_dm : d - m < x.1 := by
                rcases eq_or_lt_of_le (show d - m ≤ x.1 by omega) with h_eq | h_lt
                · exact False.elim (hne (Prod.ext h_eq.symm (by omega)))
                · exact h_lt
              let j : ℕ := d - x.1
              have hj_lt : j < m := by omega
              have hdj : d - j = x.1 := by omega
              have hij : p.coeff x.1 * q.coeff e ^ (j + 1) = 0 :=
                hdj ▸ ih j hj_lt (hj_lt.le.trans hm_le)
              have hins := Ring.IsSemicommutative.mul_zero_insert hij (q.coeff x.2)
              obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj_lt)
              rw [hr, pow_add, ← mul_assoc, hins, zero_mul]
        rwa [hsingle, mul_assoc, ← pow_succ'] at hmul0
    have hd_zero := Nat.sub_self d ▸ hstep d le_rfl
    have hpow_zero : q.coeff e ^ (d + 1) = 0 := by
      rw [← one_mul (q.coeff e ^ (d + 1)), ← hq0_mul_p0, mul_assoc, hd_zero, mul_zero]
    exact hqe_ne (IsReduced.eq_zero (q.coeff e) ⟨d + 1, hpow_zero⟩)

/-- Chen's unit theorem for polynomials over a $2$-primal ring: a polynomial $f \in R[X]$ is a
unit if and only if its constant coefficient $f_0$ is a unit in $R$ and every higher coefficient
$f_n$ ($n \ge 1$) is nilpotent in $R$. -/
theorem isUnit_polynomial_iff_of_isTwoPrimal [Ring.IsTwoPrimal R] {f : R[X]} :
    IsUnit f ↔ IsUnit (f.coeff 0) ∧ ∀ n : ℕ, 1 ≤ n → IsNilpotent (f.coeff n) := by
  constructor
  · intro hf
    refine ⟨isUnit_coeff_zero_of_isUnit hf, fun n hn ↦ ?_⟩
    let P : Ideal R := Ring.primeRadical R
    have : IsReduced (R ⧸ P) := Ring.isTwoPrimal_iff_isReduced_quotient.mp inferInstance
    let π : R →+* R ⧸ P := Ideal.Quotient.mk P
    have hcoeff0 : (f.map π).coeff n = 0 :=
      coeff_eq_zero_of_isUnit_of_isReduced (hf.map (Polynomial.mapRingHom π)) hn
    rw [Polynomial.coeff_map] at hcoeff0
    exact Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp
      ((Ideal.Quotient.eq_zero_iff_mem (I := P)).mp hcoeff0)
  · rintro ⟨hu0, hnil⟩
    let g : R[X] := f - Polynomial.C (f.coeff 0)
    have hg_mem : g ∈ idealPolynomialSet (Ring.primeRadical R) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [g]
      · have hgn : g.coeff n = f.coeff n := by simp [g, Polynomial.coeff_C, hn0]
        exact hgn ▸ Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent
          (hnil n (Nat.one_le_iff_ne_zero.mpr hn0))
    rw [← coe_primeRadical_polynomial R] at hg_mem
    rw [← add_sub_cancel (Polynomial.C (f.coeff 0)) f]
    exact isUnit_add_of_mem_jacobson (hu0.map Polynomial.C) (primeRadical_le_jacobson R[X] hg_mem)

/-- A ring $R$ is $2$-primal if and only if $QN(R[X]) = N_*(R)[X]$. -/
theorem isTwoPrimal_iff_quasinilpotentSet_polynomial_eq :
    Ring.IsTwoPrimal R ↔
      Ring.quasinilpotentSet R[X] = idealPolynomialSet (Ring.primeRadical R) := by
  constructor
  · intro h2
    ext f; simp only [Ring.mem_quasinilpotentSet_iff, mem_idealPolynomialSet_iff]
    refine ⟨fun hf n ↦ ?_, fun hf ↦ ?_⟩
    · have hu := Ring.isQuasinilpotent_iff_one_sub.mp hf Polynomial.X
        (Ring.mem_commutant_iff_commute.mpr (Polynomial.commute_X f).symm)
      have hnil := (isUnit_polynomial_iff_of_isTwoPrimal.mp hu).2 (n + 1) (Nat.le_add_left 1 n)
      have hcoeff : (1 - f * Polynomial.X).coeff (n + 1) = -f.coeff n := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
          Polynomial.coeff_mul_X, zero_sub]
      rw [hcoeff] at hnil
      exact h2.mem_primeRadical_of_isNilpotent (by simpa using hnil.neg)
    · have hf_rad : f ∈ Ring.primeRadical R[X] := by
        rwa [← SetLike.mem_coe, coe_primeRadical_polynomial]
      exact Ring.isQuasinilpotent_of_mem_jacobson (primeRadical_le_jacobson R[X] hf_rad)
  · intro hset
    refine ⟨fun {a} ha ↦ ?_⟩
    have hq : Polynomial.C a ∈ Ring.quasinilpotentSet R[X] :=
      Ring.mem_quasinilpotentSet_iff.mpr
        (Ring.isQuasinilpotent_of_isNilpotent (ha.map Polynomial.C))
    rw [hset] at hq; simpa using hq 0

/-- A ring $R$ is reduced if and only if $QN(R[X]) = \{0\}$. -/
theorem isReduced_iff_quasinilpotentSet_polynomial_eq_singleton_zero :
    IsReduced R ↔ Ring.quasinilpotentSet R[X] = {0} := by
  constructor
  · intro hred
    have : IsReduced R := hred
    rw [isTwoPrimal_iff_quasinilpotentSet_polynomial_eq.mp inferInstance]
    ext f; simp only [mem_idealPolynomialSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ?_, by rintro rfl _; simp⟩
    ext n
    rw [Polynomial.coeff_zero]
    exact IsReduced.eq_zero _ (Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp (hf n))
  · intro hset
    refine ⟨fun a ha ↦ ?_⟩
    have hq : Polynomial.C a ∈ Ring.quasinilpotentSet R[X] :=
      Ring.mem_quasinilpotentSet_iff.mpr
        (Ring.isQuasinilpotent_of_isNilpotent (ha.map Polynomial.C))
    rw [hset, Set.mem_singleton_iff] at hq
    simpa using congr_arg (fun g : R[X] ↦ g.coeff 0) hq

/-- Over a $2$-primal ring $R$, the Jacobson radical $J(R[X])$ coincides as a set with
$QN(R[X])$. -/
theorem coe_jacobson_polynomial_eq_quasinilpotentSet [Ring.IsTwoPrimal R] :
    (Ring.jacobson R[X] : Set R[X]) = Ring.quasinilpotentSet R[X] := by
  refine Set.Subset.antisymm (fun _ hf ↦ Ring.mem_quasinilpotentSet_iff.mpr
    (Ring.isQuasinilpotent_of_mem_jacobson hf)) ?_
  rw [isTwoPrimal_iff_quasinilpotentSet_polynomial_eq.mp inferInstance,
    ← coe_primeRadical_polynomial R]
  exact primeRadical_le_jacobson R[X]

/-- Over a $2$-primal ring $R$, $QN(R[X])$ equals the set $N(R)[X]$ of polynomials with nilpotent
coefficients. -/
theorem quasinilpotentSet_polynomial_eq_nilpotentPolynomialSet [Ring.IsTwoPrimal R] :
    Ring.quasinilpotentSet R[X] = nilpotentPolynomialSet R := by
  rw [isTwoPrimal_iff_quasinilpotentSet_polynomial_eq.mp inferInstance]
  ext f; simp only [mem_idealPolynomialSet_iff, mem_nilpotentPolynomialSet_iff,
    Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent]

/-- Over a $2$-primal ring $R$, $N(R)[X] = N_*(R)[X]$. -/
theorem nilpotentPolynomialSet_eq_idealPolynomialSet_primeRadical [Ring.IsTwoPrimal R] :
    nilpotentPolynomialSet R = idealPolynomialSet (Ring.primeRadical R) := by
  ext f; simp only [mem_nilpotentPolynomialSet_iff, mem_idealPolynomialSet_iff,
    Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent]

variable (R) in
/-- For any ring $R$, $N_*(R)[X] = N_*(R[X])$. -/
theorem idealPolynomialSet_primeRadical_eq_coe_primeRadical_polynomial :
    idealPolynomialSet (Ring.primeRadical R) = (Ring.primeRadical R[X] : Set R[X]) :=
  (coe_primeRadical_polynomial R).symm

/-- Full chain $J(R[X]) = QN(R[X]) = N(R)[X] = N_*(R)[X] = N_*(R[X])$ over a $2$-primal ring
$R$. -/
theorem jacobson_and_radicals_polynomial_of_isTwoPrimal [Ring.IsTwoPrimal R] :
    (Ring.jacobson R[X] : Set R[X]) = Ring.quasinilpotentSet R[X] ∧
      Ring.quasinilpotentSet R[X] = nilpotentPolynomialSet R ∧
      nilpotentPolynomialSet R = idealPolynomialSet (Ring.primeRadical R) ∧
      idealPolynomialSet (Ring.primeRadical R) = (Ring.primeRadical R[X] : Set R[X]) :=
  ⟨coe_jacobson_polynomial_eq_quasinilpotentSet,
    quasinilpotentSet_polynomial_eq_nilpotentPolynomialSet,
    nilpotentPolynomialSet_eq_idealPolynomialSet_primeRadical,
    idealPolynomialSet_primeRadical_eq_coe_primeRadical_polynomial R⟩

/-- Over a $2$-primal ring $R$, $R[X]$ is a UQ ring if and only if $R$ is a UU ring. -/
theorem isUQRing_polynomial_iff_isUURing [Ring.IsTwoPrimal R] :
    IsUQRing R[X] ↔ Ring.IsUURing R := by
  refine ⟨fun hUQ ↦ ⟨fun {u} hu ↦ ?_⟩, fun hUU ↦ ⟨fun {f} hf ↦ ?_⟩⟩
  · have hq : Polynomial.C u - 1 ∈ Ring.quasinilpotentSet R[X] :=
      Ring.mem_quasinilpotentSet_iff.mpr (hUQ.isQuasinilpotent_sub_one (hu.map Polynomial.C))
    rw [quasinilpotentSet_polynomial_eq_nilpotentPolynomialSet] at hq; simpa using hq 0
  · obtain ⟨hu0, hnil⟩ := isUnit_polynomial_iff_of_isTwoPrimal.mp hf
    have hmem : f - 1 ∈ nilpotentPolynomialSet R := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hUU.isNilpotent_sub_one_of_isUnit hu0
      · simpa [Polynomial.coeff_one, hn0] using hnil n (Nat.one_le_iff_ne_zero.mpr hn0)
    rwa [← quasinilpotentSet_polynomial_eq_nilpotentPolynomialSet,
      Ring.mem_quasinilpotentSet_iff] at hmem

/-- Over a $2$-primal ring $R$, $R[X]$ is a UJ ring if and only if $R$ is a UU ring. -/
theorem isUJRing_polynomial_iff_isUURing [Ring.IsTwoPrimal R] :
    IsUJRing R[X] ↔ Ring.IsUURing R := by
  rw [← isUQRing_polynomial_iff_isUURing, isUJRing_iff, isUQRing_iff]
  refine ⟨fun h f hf ↦ Ring.isQuasinilpotent_of_mem_jacobson (h hf), fun h f hf ↦ ?_⟩
  have hmem : f - 1 ∈ Ring.quasinilpotentSet R[X] := Ring.mem_quasinilpotentSet_iff.mpr (h hf)
  rwa [← coe_jacobson_polynomial_eq_quasinilpotentSet] at hmem

/-- Over a $2$-primal ring $R$, $R[X]$ is a UU ring if and only if $R$ is a UU ring. -/
theorem isUURing_polynomial_iff_isUURing [Ring.IsTwoPrimal R] :
    Ring.IsUURing R[X] ↔ Ring.IsUURing R := by
  refine ⟨fun hUU ↦ ?_, fun hUU ↦ ⟨fun {f} hf ↦ ?_⟩⟩
  · have : IsUQRing R[X] := isUQRing_of_isUURing
    exact isUQRing_polynomial_iff_isUURing.mp inferInstance
  · have : IsUQRing R[X] := isUQRing_polynomial_iff_isUURing.mpr hUU
    have hmem : f - 1 ∈ Ring.quasinilpotentSet R[X] :=
      Ring.mem_quasinilpotentSet_iff.mpr (IsUQRing.isQuasinilpotent_sub_one hf)
    rw [quasinilpotentSet_polynomial_eq_nilpotentPolynomialSet,
      nilpotentPolynomialSet_eq_idealPolynomialSet_primeRadical,
      ← coe_primeRadical_polynomial R] at hmem
    exact (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hmem).isNilpotent

/-- Over a $2$-primal ring $R$, the conditions `Ring.IsUURing R`, `IsUQRing R[X]`, `IsUJRing R[X]`,
and `Ring.IsUURing R[X]` are pairwise equivalent. -/
theorem isUURing_polynomial_tfae_of_isTwoPrimal [Ring.IsTwoPrimal R] :
    List.TFAE [Ring.IsUURing R, IsUQRing R[X], IsUJRing R[X], Ring.IsUURing R[X]] := by
  tfae_have 1 ↔ 2 := isUQRing_polynomial_iff_isUURing.symm
  tfae_have 3 ↔ 1 := isUJRing_polynomial_iff_isUURing
  tfae_have 4 ↔ 1 := isUURing_polynomial_iff_isUURing
  tfae_finish

end PolynomialPrimeRadical

/-! ### 2. Central Closure, Non-Central Counterexample, and Unit-Sum Characterization -/

section CenterAndUnitSum

variable {R : Type*} [Ring R]

/-- If $a \in QN(R)$ and $b \in Z(R)$, then $a b \in QN(R)$. -/
theorem isQuasinilpotent_mul_of_mem_center_right {a b : R}
    (ha : Ring.IsQuasinilpotent a) (hb : b ∈ Subring.center R) :
    Ring.IsQuasinilpotent (a * b) := by
  rw [Ring.isQuasinilpotent_iff_one_sub]; intro x hx
  have hx_eq : a * b * x = x * (a * b) := Ring.mem_commutant_iff.mp hx
  have hbx : x * b = b * x := Subring.mem_center_iff.mp hb x
  have hba : a * b = b * a := Subring.mem_center_iff.mp hb a
  have hcomm : b * x ∈ Ring.commutant a := by
    rw [Ring.mem_commutant_iff]
    calc
      a * (b * x) = (a * b) * x := (mul_assoc _ _ _).symm
      _ = x * (a * b) := hx_eq
      _ = x * (b * a) := by rw [hba]
      _ = (b * x) * a := by rw [← mul_assoc, hbx]
  simpa [mul_assoc] using Ring.isQuasinilpotent_iff_one_sub.mp ha (b * x) hcomm

/-- If $a, b \in QN(R)$ and $b \in Z(R)$, then $a + b \in QN(R)$. -/
theorem isQuasinilpotent_add_of_mem_center_right {a b : R}
    (ha : Ring.IsQuasinilpotent a) (hb : Ring.IsQuasinilpotent b) (hbc : b ∈ Subring.center R) :
    Ring.IsQuasinilpotent (a + b) := by
  rw [Ring.isQuasinilpotent_iff_one_sub]; intro x hx
  have hx_eq : (a + b) * x = x * (a + b) := Ring.mem_commutant_iff.mp hx
  have hxb : Commute x b := Subring.mem_center_iff.mp hbc x
  have hba_eq : a * b = b * a := Subring.mem_center_iff.mp hbc a
  have hxa : Commute x a := by
    rw [Commute, SemiconjBy]
    have h1 : x * a + x * b = a * x + b * x := by simpa [mul_add, add_mul] using hx_eq.symm
    exact add_right_cancel (hxb.eq ▸ h1)
  have hxb_comm : x ∈ Ring.commutant b := Ring.mem_commutant_iff_commute.mpr hxb.symm
  rcases Ring.isQuasinilpotent_iff_one_sub.mp hb x hxb_comm with ⟨u, hu⟩
  have hua : Commute (u : R) a :=
    hu ▸ (Commute.one_left a).sub_left ((Commute.symm hba_eq).mul_left hxa)
  have hunit1 := Ring.isQuasinilpotent_iff_one_sub.mp ha (x * ↑u⁻¹)
    (Ring.mem_commutant_iff_commute.mpr (hxa.mul_left hua.units_inv_left).symm)
  have hprod : (1 - a * (x * ↑u⁻¹)) * (u : R) = 1 - (a + b) * x := by
    calc
      (1 - a * (x * ↑u⁻¹)) * (u : R) = (u : R) - a * x * (↑u⁻¹ * (u : R)) := by noncomm_ring
      _ = (1 - b * x) - a * x := by rw [Units.inv_mul, mul_one, hu]
      _ = 1 - (a + b) * x := by noncomm_ring
  exact hprod ▸ hunit1.mul u.isUnit

/-- For every associative unital ring $R$, $QN(R) \subseteq U(R) + (U(R) \cap Z(R))$. -/
theorem quasinilpotentSet_subset_unit_add_central_unit :
    Ring.quasinilpotentSet R ⊆
      {u : R | IsUnit u} + ({u : R | IsUnit u} ∩ (Subring.center R : Set R)) := by
  intro q hq
  rw [Ring.mem_quasinilpotentSet_iff] at hq; rw [Set.mem_add]
  exact ⟨1 + q, isQuasinilpotent_isUnit_one_add hq, -1,
    ⟨isUnit_one.neg, neg_mem (one_mem (Subring.center R))⟩, by abel⟩

/-- A ring $R$ is a UQ ring if and only if $U(R) + (U(R) \cap Z(R)) = QN(R)$. -/
theorem isUQRing_iff_unit_add_central_unit_eq :
    IsUQRing R ↔
      {u : R | IsUnit u} + ({u : R | IsUnit u} ∩ (Subring.center R : Set R)) =
        Ring.quasinilpotentSet R := by
  constructor
  · intro hUQ
    have : IsUQRing R := hUQ
    apply Set.Subset.antisymm _ quasinilpotentSet_subset_unit_add_central_unit
    rintro _ ⟨u, hu, v, ⟨hv, hvc⟩, rfl⟩
    rw [Ring.mem_quasinilpotentSet_iff]
    have hsum := isQuasinilpotent_add_of_mem_center_right
      (IsUQRing.isQuasinilpotent_one_add hu)
      (IsUQRing.isQuasinilpotent_sub_one hv) (sub_mem hvc (one_mem (Subring.center R)))
    have heq : (1 + u) + (v - 1) = u + v := by abel
    rwa [heq] at hsum
  · intro hset
    refine ⟨fun {u} hu ↦ ?_⟩
    have hmem : u + (-1) ∈
        {w : R | IsUnit w} + ({w : R | IsUnit w} ∩ (Subring.center R : Set R)) :=
      Set.add_mem_add hu ⟨isUnit_one.neg, neg_mem (one_mem (Subring.center R))⟩
    rwa [← sub_eq_add_neg, hset, Ring.mem_quasinilpotentSet_iff] at hmem

end CenterAndUnitSum

section MatrixIntCounterexample

/-- The superdiagonal matrix unit $e_{12} \in M_2(\mathbb{Z})$ is quasinilpotent. -/
theorem isQuasinilpotent_single_zero_one_int :
    Ring.IsQuasinilpotent (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)) :=
  Ring.isQuasinilpotent_of_isNilpotent ⟨2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The subdiagonal matrix unit $e_{21} \in M_2(\mathbb{Z})$ is quasinilpotent. -/
theorem isQuasinilpotent_single_one_zero_int :
    Ring.IsQuasinilpotent (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) :=
  Ring.isQuasinilpotent_of_isNilpotent ⟨2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The product $e_{12} e_{21} = e_{11}$ in $M_2(\mathbb{Z})$ is not quasinilpotent. -/
theorem not_isQuasinilpotent_single_mul_int :
    ¬ Ring.IsQuasinilpotent
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) *
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) := by
  rw [Matrix.single_mul_single_same, mul_one]; intro hq
  have hidem : IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) := by
    rw [IsIdempotentElem, Matrix.single_mul_single_same, mul_one]
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0)
    (eq_zero_of_isQuasinilpotent_of_isIdempotentElem hq hidem)
  simp at h00

/-- The sum $e_{12} + e_{21}$ in $M_2(\mathbb{Z})$ is a unit of square $I_2$, hence is not
quasinilpotent. -/
theorem not_isQuasinilpotent_single_add_int :
    ¬ Ring.IsQuasinilpotent
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) +
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) := by
  let P : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) +
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)
  have hsq : P * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : IsUnit P := ⟨⟨P, P, hsq, hsq⟩, rfl⟩
  change ¬ Ring.IsQuasinilpotent P
  exact fun hq ↦ not_isUnit_of_isQuasinilpotent hq hu

/-- Concrete counterexample in $M_2(\mathbb{Z})$ showing that $QN(R)$ is closed under neither
multiplication nor addition without a centrality assumption. -/
theorem exists_quasinilpotent_mul_and_add_not_quasinilpotent_matrix_int :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℤ,
      Ring.IsQuasinilpotent a ∧ Ring.IsQuasinilpotent b ∧
        ¬ Ring.IsQuasinilpotent (a * b) ∧ ¬ Ring.IsQuasinilpotent (a + b) :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1,
    isQuasinilpotent_single_zero_one_int, isQuasinilpotent_single_one_zero_int,
    not_isQuasinilpotent_single_mul_int, not_isQuasinilpotent_single_add_int⟩

/-- The set $QN(M_2(\mathbb{Z}))$ is not the underlying set of a subring of $M_2(\mathbb{Z})$. -/
theorem not_exists_subring_coe_eq_quasinilpotentSet_matrix_int :
    ¬ ∃ S : Subring (Matrix (Fin 2) (Fin 2) ℤ),
      (S : Set (Matrix (Fin 2) (Fin 2) ℤ)) =
        Ring.quasinilpotentSet (Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨S, hS⟩
  have ha : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) ∈ S := by
    rw [← SetLike.mem_coe, hS, Ring.mem_quasinilpotentSet_iff]
    exact isQuasinilpotent_single_zero_one_int
  have hb : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) ∈ S := by
    rw [← SetLike.mem_coe, hS, Ring.mem_quasinilpotentSet_iff]
    exact isQuasinilpotent_single_one_zero_int
  have hab : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) +
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) ∈
      Ring.quasinilpotentSet (Matrix (Fin 2) (Fin 2) ℤ) := hS ▸ S.add_mem ha hb
  exact not_isQuasinilpotent_single_add_int (Ring.mem_quasinilpotentSet_iff.mp hab)

end MatrixIntCounterexample

/-! ### 3. Matrix Rings and Dedekind Finiteness of UQ Rings -/

section MatrixAndDedekindFinite

private theorem isUQRing_corner {A : Type*} [Ring A] [IsUQRing A] {e : A}
    (he : IsIdempotentElem e) : IsUQRing he.Corner := by
  rw [isUQRing_iff]; intro u hu; rw [Ring.isQuasinilpotent_iff_one_sub]; intro x hx
  rcases hu with ⟨v, rfl⟩
  let w : he.Corner := ↑v⁻¹
  have hvw : (v : he.Corner).1 * w.1 = e := by
    rw [← IsIdempotentElem.Corner.val_mul, Units.mul_inv, IsIdempotentElem.Corner.val_one]
  have hwv : w.1 * (v : he.Corner).1 = e := by
    rw [← IsIdempotentElem.Corner.val_mul, Units.inv_mul, IsIdempotentElem.Corner.val_one]
  have hv_r : (v : he.Corner).1 * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he.corner_val_mul, sub_self]
  have hv_l : (1 - e) * (v : he.Corner).1 = 0 := by
    rw [sub_mul, one_mul, he.mul_corner_val, sub_self]
  have hw_r : w.1 * (1 - e) = 0 := by rw [mul_sub, mul_one, he.corner_val_mul, sub_self]
  have hw_l : (1 - e) * w.1 = 0 := by rw [sub_mul, one_mul, he.mul_corner_val, sub_self]
  have h1e : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
  have huA : IsUnit ((v : he.Corner).1 + (1 - e)) := by
    refine ⟨⟨(v : he.Corner).1 + (1 - e), w.1 + (1 - e), ?_, ?_⟩, rfl⟩
    · calc
        ((v : he.Corner).1 + (1 - e)) * (w.1 + (1 - e))
            = (v : he.Corner).1 * w.1 + (v : he.Corner).1 * (1 - e) +
              (1 - e) * w.1 + (1 - e) * (1 - e) := by noncomm_ring
        _ = 1 := by rw [hvw, hv_r, hw_l, h1e, add_zero, add_zero, add_sub_cancel]
    · calc
        (w.1 + (1 - e)) * ((v : he.Corner).1 + (1 - e))
            = w.1 * (v : he.Corner).1 + w.1 * (1 - e) +
              (1 - e) * (v : he.Corner).1 + (1 - e) * (1 - e) := by noncomm_ring
        _ = 1 := by rw [hwv, hw_r, hv_l, h1e, add_zero, add_zero, add_sub_cancel]
  have hq : Ring.IsQuasinilpotent ((v : he.Corner).1 - e) := by
    have h := IsUQRing.isQuasinilpotent_sub_one huA
    rwa [show (v : he.Corner).1 + (1 - e) - 1 = (v : he.Corner).1 - e by abel] at h
  have hcomm : x.1 ∈ Ring.commutant ((v : he.Corner).1 - e) := by
    rw [Ring.mem_commutant_iff] at hx ⊢
    have hval := congr_arg (Subtype.val : he.Corner → A) hx
    simpa [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_sub,
      IsIdempotentElem.Corner.val_one] using hval
  rcases Ring.isQuasinilpotent_iff_one_sub.mp hq x.1 hcomm with ⟨z, hz⟩
  let c : he.Corner := ((v : he.Corner) - 1) * x
  have hc_val : c.1 = ((v : he.Corner).1 - e) * x.1 := by
    simp [c, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_sub,
      IsIdempotentElem.Corner.val_one]
  have he_z : e * (z : A) = (1 - c).1 := by
    rw [hz, ← hc_val, mul_sub, mul_one, he.mul_corner_val]
    simp [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_one]
  have hz_e : (z : A) * e = (1 - c).1 := by
    rw [hz, ← hc_val, sub_mul, one_mul, he.corner_val_mul]
    simp [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_one]
  refine ⟨⟨1 - c, he.compress ↑z⁻¹, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress]
    calc
      (1 - c).1 * (e * ↑z⁻¹ * e) = ((1 - c).1 * e) * ↑z⁻¹ * e := by noncomm_ring
      _ = (e * (z : A)) * ↑z⁻¹ * e := by rw [he.corner_val_mul, he_z]
      _ = e * ((z : A) * ↑z⁻¹) * e := by noncomm_ring
      _ = e := by rw [Units.mul_inv, mul_one, he.eq]
  · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress]
    calc
      (e * ↑z⁻¹ * e) * (1 - c).1 = e * ↑z⁻¹ * (e * (1 - c).1) := by noncomm_ring
      _ = e * ↑z⁻¹ * ((z : A) * e) := by rw [he.mul_corner_val, hz_e]
      _ = e * (↑z⁻¹ * (z : A)) * e := by noncomm_ring
      _ = e := by rw [Units.inv_mul, mul_one, he.eq]

/-- For any nontrivial ring $S$, the $2 \times 2$ matrix ring $M_2(S)$ is not a UQ ring. -/
theorem not_isUQRing_matrix_fin_two {S : Type*} [Ring S] [Nontrivial S] :
    ¬ IsUQRing (Matrix (Fin 2) (Fin 2) S) := by
  intro hUQ
  have : IsUQRing (Matrix (Fin 2) (Fin 2) S) := hUQ
  have h01S : (0 : S) ≠ 1 := zero_ne_one
  have : Nontrivial (Matrix (Fin 2) (Fin 2) S) :=
    ⟨⟨0, 1, fun h ↦ h01S (by simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) S ↦ M 0 0) h)⟩⟩
  let U : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 0 else 1
  let Uinv : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 1 else 0)
  have hU : IsUnit U := by
    refine ⟨⟨U, Uinv, ?_, ?_⟩, rfl⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two])
  let W : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 0 else -1
  have h1U : IsUnit (1 - U) := by
    refine ⟨⟨1 - U, W, ?_, ?_⟩, rfl⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp [U, W];
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
            Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, and_self, and_false, false_and,
            ↓reduceIte, zero_ne_one, one_ne_zero];
          noncomm_ring))
  exact not_isUnit_of_isQuasinilpotent (IsUQRing.isQuasinilpotent_one_sub hU) h1U

private def cornerMatrixFin2Equiv {S : Type*} [Ring S] {n : ℕ} (hn : 2 ≤ n)
    (e : Matrix (Fin n) (Fin n) S) (he : IsIdempotentElem e)
    (he_def : e = Matrix.diagonal fun k : Fin n ↦ if k.1 < 2 then 1 else 0) :
    he.Corner ≃+* Matrix (Fin 2) (Fin 2) S := by
  let emb : Fin 2 ↪ Fin n := ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hmem : ∀ M : Matrix (Fin n) (Fin n) S, M ∈ Subsemigroup.corner e ↔
      (∀ p q : Fin n, ¬ p.1 < 2 → M p q = 0) ∧ (∀ p q : Fin n, ¬ q.1 < 2 → M p q = 0) := by
    intro M; rw [Subsemigroup.mem_corner_iff he]
    refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun p q hp ↦ ?_, fun p q hq ↦ ?_⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
    · have hlp := congr_arg (fun X : Matrix (Fin n) (Fin n) S ↦ X p q) hl
      rw [he_def, Matrix.diagonal_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hp, zero_mul] at hlp
      exact hlp.symm
    · have hrq := congr_arg (fun X : Matrix (Fin n) (Fin n) S ↦ X p q) hr
      rw [he_def, Matrix.mul_diagonal, ite_eq_right_iff.mpr fun h ↦ absurd h hq, mul_zero] at hrq
      exact hrq.symm
    · refine ⟨?_, ?_⟩ <;> ext p q
      · rw [he_def, Matrix.diagonal_mul]; split_ifs with hp
        · exact one_mul (M p q)
        · rw [zero_mul, hl p q hp]
      · rw [he_def, Matrix.mul_diagonal]; split_ifs with hq
        · exact mul_one (M p q)
        · rw [mul_zero, hr p q hq]
  refine
    { toFun := fun M ↦ Matrix.of fun i j : Fin 2 ↦ M.1 (emb i) (emb j)
      invFun := fun N ↦ ⟨Matrix.of fun p q : Fin n ↦
        if hp : p.1 < 2 then if hq : q.1 < 2 then N ⟨p.1, hp⟩ ⟨q.1, hq⟩ else 0 else 0, by
        rw [hmem]; refine ⟨fun p q hp ↦ ?_, fun p q hq ↦ ?_⟩
        · simp only [Matrix.of_apply, dite_eq_right_iff.mpr fun h ↦ absurd h hp]
        · simp only [Matrix.of_apply]; split_ifs <;> rfl⟩
      left_inv := fun M ↦ by
        rcases (hmem M.1).mp M.2 with ⟨hl, hr⟩
        apply Subtype.ext; ext p q; simp only [Matrix.of_apply]
        split_ifs with hp hq
        · rfl
        · exact (hr p q hq).symm
        · exact (hl p q hp).symm
      right_inv := fun N ↦ by
        ext i j; simp only [Matrix.of_apply]
        split_ifs with hi hj
        · rfl
        · exact absurd j.2 hj
        · exact absurd i.2 hi
      map_mul' := fun M₁ M₂ ↦ by
        rcases (hmem M₁.1).mp M₁.2 with ⟨_, hr₁⟩
        ext i j; simp only [Matrix.of_apply, IsIdempotentElem.Corner.val_mul, Matrix.mul_apply]
        symm
        calc
          (∑ r : Fin 2, M₁.1 (emb i) (emb r) * M₂.1 (emb r) (emb j))
              = ∑ k ∈ Finset.image emb Finset.univ, M₁.1 (emb i) k * M₂.1 k (emb j) := by
                rw [Finset.sum_image (fun a _ b _ hab ↦ emb.injective hab)]
          _ = ∑ k : Fin n, M₁.1 (emb i) k * M₂.1 k (emb j) := by
                refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
                have hk_ge : ¬ k.1 < 2 := fun hk_lt ↦
                  hk_not (Finset.mem_image.mpr ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, rfl⟩)
                rw [hr₁ (emb i) k hk_ge, zero_mul]
      map_add' := fun _ _ ↦ by ext; rfl }

/-- For any nontrivial ring $S$ and any integer $n \ge 2$, the matrix ring $M_n(S)$ is not a UQ
ring. -/
theorem not_isUQRing_matrix {S : Type*} [Ring S] [Nontrivial S] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUQRing (Matrix (Fin n) (Fin n) S) := by
  intro hUQ
  have : IsUQRing (Matrix (Fin n) (Fin n) S) := hUQ
  let e : Matrix (Fin n) (Fin n) S := Matrix.diagonal fun k : Fin n ↦ if k.1 < 2 then 1 else 0
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]; congr 1; ext k; split_ifs <;> simp
  exact not_isUQRing_matrix_fin_two
    ((isUQRing_ringEquiv_iff (cornerMatrixFin2Equiv hn e he rfl)).mp (isUQRing_corner he))

/-- Every UQ ring is Dedekind finite (directly finite): $a b = 1$ implies $b a = 1$. -/
theorem isDedekindFiniteMonoid_of_isUQRing (R : Type*) [Ring R] [IsUQRing R] :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {a b} hab := by
    by_contra hba
    let p : R := 1 - b * a
    have hp_ne : p ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
    have hba_idem : IsIdempotentElem (b * a) := by
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc a b a, hab, one_mul]
    have hp_idem : IsIdempotentElem p := hba_idem.one_sub
    have hap : a * p = 0 := by dsimp [p]; rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
    have hpb : p * b = 0 := by dsimp [p]; rw [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]
    let L : Fin 2 → R := fun i ↦ if i = 0 then 1 else b
    let M : Fin 2 → R := fun j ↦ if j = 0 then 1 else a
    let E : Fin 2 → Fin 2 → R := fun i j ↦ L i * p * M j
    have hML : ∀ j m : Fin 2, p * (M j * L m) * p = if j = m then p else 0 := by
      intro j m
      fin_cases j <;> fin_cases m <;>
        simp only [L, M, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
          zero_ne_one, one_ne_zero, mul_one, one_mul]
      · exact hp_idem.eq
      · rw [hpb, zero_mul]
      · rw [mul_assoc, hap, mul_zero]
      · rw [hab, mul_one, hp_idem.eq]
    have hE_mul : ∀ i j m l : Fin 2, E i j * E m l = if j = m then E i l else 0 := by
      intro i j m l
      have hassoc : E i j * E m l = L i * (p * (M j * L m) * p) * M l := by dsimp [E]; noncomm_ring
      rw [hassoc, hML j m]; split_ifs
      · rfl
      · simp
    let e : R := E 0 0 + E 1 1
    have he : IsIdempotentElem e := by
      dsimp [e]
      rw [IsIdempotentElem, add_mul, mul_add, mul_add,
        hE_mul 0 0 0 0, hE_mul 0 0 1 1, hE_mul 1 1 0 0, hE_mul 1 1 1 1]
      simp
    have hE_mem : ∀ i j : Fin 2, E i j ∈ Subsemigroup.corner e := fun i j ↦ by
      rw [Subsemigroup.mem_corner_iff he]
      refine ⟨?_, ?_⟩
      · dsimp [e]; rw [add_mul, hE_mul 0 0 i j, hE_mul 1 1 i j]; fin_cases i <;> simp
      · dsimp [e]; rw [mul_add, hE_mul i j 0 0, hE_mul i j 1 1]; fin_cases j <;> simp
    let E' : Fin 2 → Fin 2 → he.Corner := fun i j ↦ ⟨E i j, hE_mem i j⟩
    have hE' : Ring.IsMatrixUnits E' := by
      rw [Ring.isMatrixUnits_iff]
      refine ⟨fun i j l ↦ Subtype.ext ?_, fun i j m l hjm ↦ Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [IsIdempotentElem.Corner.val_mul]; dsimp [E']
        rw [hE_mul i j j l, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_zero]; dsimp [E']
        rw [hE_mul i j m l, ite_eq_right_iff.mpr fun h ↦ absurd h hjm]
      · rw [Fin.sum_univ_two, IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one]
    have hE00_val : (E' 0 0).1 = p := by
      change L 0 * p * M 0 = p
      simp [L, M]
    have hNontriv : Nontrivial (hE'.isIdempotentElem_diag 0).Corner := by
      refine ⟨⟨0, 1, fun h01 ↦ hp_ne ?_⟩⟩
      have hval := congr_arg (fun z : (hE'.isIdempotentElem_diag 0).Corner ↦ z.1.1) h01
      rw [IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_one, hE00_val] at hval
      exact hval.symm
    have hM2 : IsUQRing (Matrix (Fin 2) (Fin 2) (hE'.isIdempotentElem_diag 0).Corner) :=
      (isUQRing_ringEquiv_iff (hE'.ringEquivMatrixCorner 0)).mp (isUQRing_corner he)
    exact @not_isUQRing_matrix_fin_two _ _ hNontriv hM2

/-- In any UQ ring $R$, $1 - a b \in QN(R)$ if and only if $1 - b a \in QN(R)$. -/
theorem isQuasinilpotent_one_sub_mul_comm {R : Type*} [Ring R] [IsUQRing R] {a b : R} :
    Ring.IsQuasinilpotent (1 - a * b) ↔ Ring.IsQuasinilpotent (1 - b * a) := by
  have : IsDedekindFiniteMonoid R := isDedekindFiniteMonoid_of_isUQRing R
  suffices ∀ x y : R, Ring.IsQuasinilpotent (1 - x * y) → Ring.IsQuasinilpotent (1 - y * x) from
    ⟨this a b, this b a⟩
  intro x y hxy
  rcases (show IsUnit (x * y) by
    simpa [sub_sub_cancel] using isQuasinilpotent_isUnit_one_sub hxy) with ⟨u, hu_eq⟩
  have hright : x * (y * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu_eq, Units.mul_inv]
  let v : Rˣ := ⟨x, y * ↑u⁻¹, hright, mul_eq_one_comm.mp hright⟩
  have hconj : Ring.IsQuasinilpotent (↑v⁻¹ * (1 - x * y) * (v : R)) :=
    isQuasinilpotent_conj_units v hxy
  have heq : ↑v⁻¹ * (1 - x * y) * (v : R) = 1 - y * x := by
    calc
      ↑v⁻¹ * (1 - x * y) * (v : R) = ↑v⁻¹ * (v : R) - (↑v⁻¹ * x) * y * (v : R) := by noncomm_ring
      _ = 1 - y * x := by rw [Units.inv_mul, one_mul]
  rwa [heq] at hconj

end MatrixAndDedekindFinite

end Papers.arxiv_2402_15455

end
